/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.UnitQuotient
public import TauCeti.NumberTheory.LFunctions.Theta.Decay
public import TauCeti.NumberTheory.LFunctions.Theta.GammaIntegral
public import TauCeti.NumberTheory.LFunctions.Theta.Inversion
public import TauCeti.NumberTheory.LFunctions.Theta.Mellin.Kernel
public import TauCeti.NumberTheory.LFunctions.Theta.Surface.Invariance

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Archimedean harmonic Gaussians and Fourier duality

This file develops the harmonic polynomial Gaussian kernels for general unitary Hecke characters
(Grössencharaktere) of a number field `K`:

1. **Harmonic polynomials and Gaussians on `mixedSpace K`**: for real parities
   `p : {w : InfinitePlace K // w.IsReal} → Bool` and complex angular frequencies
   `m : {w : InfinitePlace K // w.IsComplex} → ℤ`, we define the local and total harmonic degrees
   (`harmonicPlaceDeg`, `harmonicDeg`), the harmonic polynomial `harmonicPoly p m`, and the
   harmonic archimedean Gaussian `archGaussianHarmonic p m y x = harmonicPoly p m x *
   archGaussian y x`, together with its Schwartz-space realization `archGaussianHarmonicSchwartz`
   for strictly positive `y`.
2. **Fourier self-duality and scaling of `archGaussianHarmonic`**: using
   `SchwartzMap.lineDerivOp_fourier_eq` and the Wirtinger operators `∂_{e₁} ± i ∂_{e₂}` at complex
   places, we prove exact Fourier self-duality at `y = 1` (`mixedFourier_archGaussianHarmonic_one`)
   and general scaling at positive `y` (`mixedFourier_archGaussianHarmonic`).

The archimedean weights (`archWeight`), characters (`archChar`), Hecke Gamma factors, uniform
Gaussian domination, and `archHaar K` Gamma integrals built on top of `archGaussianHarmonic` are
developed in `GrossencharacterGamma`.

## References

* E. Hecke, *Eine neue Art von Zetafunktionen und ihre Beziehungen zur Verteilung der Primzahlen*,
  Math. Z. 1 (1918), 357–376; Math. Z. 6 (1920), 11–51.
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §§5–8.
-/

public noncomputable section

open Complex Filter MeasureTheory Set NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding TauCeti.NumberField.mixedEmbedding TauCeti.NumberField.Units
open scoped BigOperators ComplexConjugate ContDiff FourierTransform
  LineDeriv Real RealInnerProductSpace SchwartzMap Topology nonZeroDivisors

namespace TauCeti.LFunctions

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Harmonic polynomials and Gaussians on `mixedSpace K` -/

/-- The degree contributed by a single infinite place `w` for real parities `p` and complex
angular frequencies `m`. -/
def harmonicPlaceDeg
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (w : InfinitePlace K) : ℕ :=
  if hw : w.IsReal then if p ⟨w, hw⟩ then 1 else 0
  else (m ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp hw⟩).natAbs

omit [NumberField K] in
@[simp]
theorem harmonicPlaceDeg_isReal
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (w : {w : InfinitePlace K // w.IsReal}) :
    harmonicPlaceDeg p m w.1 = if p w then 1 else 0 := by
  simp [harmonicPlaceDeg, w.2]

omit [NumberField K] in
@[simp]
theorem harmonicPlaceDeg_isComplex
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (w : {w : InfinitePlace K // w.IsComplex}) :
    harmonicPlaceDeg p m w.1 = (m w).natAbs := by
  have hnr : ¬ w.1.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr w.2
  simp [harmonicPlaceDeg, hnr]

/-- The total homogeneous degree `∑ w, harmonicPlaceDeg p m w`. -/
def harmonicDeg
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) : ℕ :=
  ∑ w : InfinitePlace K, harmonicPlaceDeg p m w

theorem harmonicDeg_eq_sum_add_sum
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) :
    harmonicDeg p m =
      (∑ w : {w : InfinitePlace K // w.IsReal}, if p w then 1 else 0) +
        (∑ w : {w : InfinitePlace K // w.IsComplex}, (m w).natAbs) := by
  classical
  rw [harmonicDeg, InfinitePlace.sum_eq_sum_add_sum]
  congr 1
  · exact Finset.sum_congr rfl fun w _ ↦ harmonicPlaceDeg_isReal p m w
  · exact Finset.sum_congr rfl fun w _ ↦ harmonicPlaceDeg_isComplex p m w

/-- The harmonic monomial at a single complex place `w` with signed exponent `k : ℤ`:
`z ^ k.natAbs` when `0 ≤ k` and `(conj z) ^ k.natAbs` when `k < 0`. -/
private def complexHarmonicFactor (k : ℤ) (z : ℂ) : ℂ :=
  if 0 ≤ k then z ^ k.natAbs else (conj z) ^ k.natAbs

private theorem complexHarmonicFactor_zero (z : ℂ) :
    complexHarmonicFactor 0 z = 1 := by
  simp [complexHarmonicFactor]

private theorem complexHarmonicFactor_mul (k : ℤ) (z₁ z₂ : ℂ) :
    complexHarmonicFactor k (z₁ * z₂) =
      complexHarmonicFactor k z₁ * complexHarmonicFactor k z₂ := by
  unfold complexHarmonicFactor
  split_ifs
  · exact mul_pow z₁ z₂ k.natAbs
  · rw [map_mul, mul_pow]

private theorem complexHarmonicFactor_ofReal_mul (k : ℤ) (r : ℝ) (z : ℂ) :
    complexHarmonicFactor k ((r : ℂ) * z) =
      (r : ℂ) ^ k.natAbs * complexHarmonicFactor k z := by
  unfold complexHarmonicFactor
  split_ifs
  · exact mul_pow (r : ℂ) z k.natAbs
  · rw [map_mul, Complex.conj_ofReal, mul_pow]

private theorem norm_complexHarmonicFactor (k : ℤ) (z : ℂ) :
    ‖complexHarmonicFactor k z‖ = ‖z‖ ^ k.natAbs := by
  unfold complexHarmonicFactor
  split_ifs <;> simp

/-- The archimedean harmonic polynomial on `mixedSpace K` associated to real parities `p`
and complex angular frequencies `m`. -/
def harmonicPoly
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (x : mixedSpace K) : ℂ :=
  (∏ w : {w : InfinitePlace K // w.IsReal}, if p w then (x.1 w : ℂ) else 1) *
    (∏ w : {w : InfinitePlace K // w.IsComplex},
      if 0 ≤ m w then (x.2 w) ^ (m w).natAbs else (conj (x.2 w)) ^ (m w).natAbs)

theorem harmonicPoly_def
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (x : mixedSpace K) :
    harmonicPoly p m x =
      (∏ w : {w : InfinitePlace K // w.IsReal}, if p w then (x.1 w : ℂ) else 1) *
        (∏ w : {w : InfinitePlace K // w.IsComplex},
          if 0 ≤ m w then (x.2 w) ^ (m w).natAbs else (conj (x.2 w)) ^ (m w).natAbs) := (rfl)

private theorem harmonicPoly_eq_complexHarmonicFactor
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (x : mixedSpace K) :
    harmonicPoly p m x =
      (∏ w : {w : InfinitePlace K // w.IsReal}, if p w then (x.1 w : ℂ) else 1) *
        (∏ w : {w : InfinitePlace K // w.IsComplex}, complexHarmonicFactor (m w) (x.2 w)) := (rfl)

@[simp]
theorem harmonicPoly_zero_params (x : mixedSpace K) :
    harmonicPoly (fun _ ↦ false) (fun _ ↦ (0 : ℤ)) x = 1 := by
  simp [harmonicPoly_def]

theorem harmonicPoly_zero_of_pos
    {p : {w : InfinitePlace K // w.IsReal} → Bool}
    {m : {w : InfinitePlace K // w.IsComplex} → ℤ}
    (hdeg : 0 < harmonicDeg p m) :
    harmonicPoly p m 0 = 0 := by
  rw [harmonicDeg_eq_sum_add_sum] at hdeg
  rw [harmonicPoly_eq_complexHarmonicFactor]
  by_cases h1 : (∑ w : {w : InfinitePlace K // w.IsReal}, if p w then 1 else 0) ≠ 0
  · obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    have hpw : p w = true := by cases hp : p w <;> simp_all
    have hz : (∏ v : {w : InfinitePlace K // w.IsReal},
        if p v then ((0 : mixedSpace K).1 v : ℂ) else 1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ w) (by simp [hpw])
    rw [hz, zero_mul]
  · have h2 : (∑ w : {w : InfinitePlace K // w.IsComplex}, (m w).natAbs) ≠ 0 := by omega
    obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
    have hz : (∏ v : {w : InfinitePlace K // w.IsComplex},
        complexHarmonicFactor (m v) ((0 : mixedSpace K).2 v)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ w) (by
        simp only [Prod.snd_zero, Pi.zero_apply, complexHarmonicFactor]
        split_ifs <;> simp [zero_pow hw])
    rw [hz, mul_zero]

theorem harmonicPoly_mul
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (x y : mixedSpace K) :
    harmonicPoly p m (x * y) = harmonicPoly p m x * harmonicPoly p m y := by
  simp only [harmonicPoly_eq_complexHarmonicFactor, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply,
    complexHarmonicFactor_mul, Finset.prod_mul_distrib]
  have hreal :
      (∏ w : {w : InfinitePlace K // w.IsReal}, if p w then ((x.1 w * y.1 w : ℝ) : ℂ) else 1) =
        (∏ w : {w : InfinitePlace K // w.IsReal}, if p w then (x.1 w : ℂ) else 1) *
          (∏ w : {w : InfinitePlace K // w.IsReal}, if p w then (y.1 w : ℂ) else 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    cases p w <;> simp
  rw [hreal]
  ring

theorem harmonicPoly_mixedSpaceOfRealSpace
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (a : realSpace K) :
    harmonicPoly p m (mixedSpaceOfRealSpace a) =
      ∏ w : InfinitePlace K, (a w : ℂ) ^ harmonicPlaceDeg p m w := by
  rw [harmonicPoly_eq_complexHarmonicFactor, InfinitePlace.prod_eq_prod_mul_prod]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [harmonicPlaceDeg_isReal]
    cases p w <;> simp [mixedSpaceOfRealSpace_apply]
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [harmonicPlaceDeg_isComplex, complexHarmonicFactor]
    split_ifs <;> simp [mixedSpaceOfRealSpace_apply]

theorem norm_harmonicPoly
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (x : mixedSpace K) :
    ‖harmonicPoly p m x‖ = ∏ w : InfinitePlace K, normAtPlace w x ^ harmonicPlaceDeg p m w := by
  rw [harmonicPoly_eq_complexHarmonicFactor, norm_mul, norm_prod, norm_prod,
    InfinitePlace.prod_eq_prod_mul_prod]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [harmonicPlaceDeg_isReal, normAtPlace_apply_of_isReal w.2]
    cases p w <;> simp
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [harmonicPlaceDeg_isComplex, normAtPlace_apply_of_isComplex w.2, norm_complexHarmonicFactor]

theorem hasTemperateGrowth_harmonicPoly
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) :
    (harmonicPoly p m).HasTemperateGrowth := by
  have hreal : (fun x : mixedSpace K ↦
      ∏ w : {w : InfinitePlace K // w.IsReal},
        if p w then (x.1 w : ℂ) else 1).HasTemperateGrowth := by
    have hprod : ∀ S : Finset {w : InfinitePlace K // w.IsReal},
        (fun x : mixedSpace K ↦ ∏ w ∈ S, if p w then (x.1 w : ℂ) else 1).HasTemperateGrowth := by
      intro S
      induction S using Finset.induction with
      | empty =>
        exact Function.HasTemperateGrowth.const (1 : ℂ)
      | @insert w T hw ih =>
        have hfun : (fun x : mixedSpace K ↦ ∏ v ∈ insert w T, if p v then (x.1 v : ℂ) else 1) =
            (fun x : mixedSpace K ↦ (if p w then (x.1 w : ℂ) else 1) *
              ∏ v ∈ T, if p v then (x.1 v : ℂ) else 1) :=
          funext fun x ↦ Finset.prod_insert hw
        rw [hfun]
        cases hp : p w
        · simpa using ih
        · simp only [↓reduceIte]
          let L : mixedSpace K →L[ℝ] ℂ :=
            Complex.ofRealCLM.comp
              ((ContinuousLinearMap.proj w).comp (ContinuousLinearMap.fst ℝ _ _))
          exact L.hasTemperateGrowth.mul ih
    exact hprod Finset.univ
  have hcplx : (fun x : mixedSpace K ↦
      ∏ w : {w : InfinitePlace K // w.IsComplex},
        complexHarmonicFactor (m w) (x.2 w)).HasTemperateGrowth := by
    have hpow : ∀ (w : {w : InfinitePlace K // w.IsComplex}) (k : ℤ),
        (fun x : mixedSpace K ↦ complexHarmonicFactor k (x.2 w)).HasTemperateGrowth := by
      intro w k
      have hcoord : (fun x : mixedSpace K ↦
          if 0 ≤ k then x.2 w else conj (x.2 w)).HasTemperateGrowth := by
        split_ifs
        · let L : mixedSpace K →L[ℝ] ℂ :=
            (ContinuousLinearMap.proj w).comp (ContinuousLinearMap.snd ℝ _ _)
          exact L.hasTemperateGrowth
        · let L : mixedSpace K →L[ℝ] ℂ :=
            Complex.conjCLE.toContinuousLinearMap.comp
              ((ContinuousLinearMap.proj w).comp (ContinuousLinearMap.snd ℝ _ _))
          exact L.hasTemperateGrowth
      have hfun : (fun x : mixedSpace K ↦ complexHarmonicFactor k (x.2 w)) =
          fun x : mixedSpace K ↦ (if 0 ≤ k then x.2 w else conj (x.2 w)) ^ k.natAbs := by
        funext x
        simp only [complexHarmonicFactor]
        split_ifs <;> rfl
      rw [hfun]
      clear hfun
      induction k.natAbs with
      | zero =>
        exact Function.HasTemperateGrowth.const (1 : ℂ)
      | succ n ih =>
        have hstep : (fun x : mixedSpace K ↦ (if 0 ≤ k then x.2 w else conj (x.2 w)) ^ (n + 1)) =
            (fun x : mixedSpace K ↦ (if 0 ≤ k then x.2 w else conj (x.2 w)) *
              (if 0 ≤ k then x.2 w else conj (x.2 w)) ^ n) :=
          funext fun x ↦ pow_succ' _ n
        rw [hstep]
        exact hcoord.mul ih
    have hprod : ∀ S : Finset {w : InfinitePlace K // w.IsComplex},
        (fun x : mixedSpace K ↦
          ∏ w ∈ S, complexHarmonicFactor (m w) (x.2 w)).HasTemperateGrowth := by
      intro S
      induction S using Finset.induction with
      | empty =>
        exact Function.HasTemperateGrowth.const (1 : ℂ)
      | @insert w T hw ih =>
        have hfun : (fun x : mixedSpace K ↦
            ∏ v ∈ insert w T, complexHarmonicFactor (m v) (x.2 v)) =
            (fun x : mixedSpace K ↦ complexHarmonicFactor (m w) (x.2 w) *
              ∏ v ∈ T, complexHarmonicFactor (m v) (x.2 v)) :=
          funext fun x ↦ Finset.prod_insert hw
        rw [hfun]
        exact (hpow w (m w)).mul ih
    exact hprod Finset.univ
  exact hreal.mul hcplx

/-- The archimedean Gaussian multiplied by the harmonic polynomial `harmonicPoly p m`. -/
def archGaussianHarmonic
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (y : realSpace K) (x : mixedSpace K) : ℂ :=
  harmonicPoly p m x * archGaussian y x

theorem archGaussianHarmonic_apply
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (y : realSpace K) (x : mixedSpace K) :
    archGaussianHarmonic p m y x = harmonicPoly p m x * archGaussian y x := (rfl)

@[simp]
theorem archGaussianHarmonic_zero_params (y : realSpace K) (x : mixedSpace K) :
    archGaussianHarmonic (fun _ ↦ false) (fun _ ↦ (0 : ℤ)) y x = archGaussian y x := by
  simp [archGaussianHarmonic_apply]

/-- The harmonic archimedean Gaussian as a Schwartz function on `mixedSpace K`. -/
def archGaussianHarmonicSchwartz
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (y : realSpace K) (hy : ∀ w, 0 < y w) : 𝓢(mixedSpace K, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (harmonicPoly p m) (archGaussianSchwartz y hy)

@[simp]
theorem archGaussianHarmonicSchwartz_apply
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (y : realSpace K) (hy : ∀ w, 0 < y w) (x : mixedSpace K) :
    archGaussianHarmonicSchwartz p m y hy x = archGaussianHarmonic p m y x := by
  rw [archGaussianHarmonicSchwartz,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_harmonicPoly p m),
    smul_eq_mul, archGaussianSchwartz_apply, archGaussianHarmonic_apply]

/-! ### 2. Fourier transform of `archGaussianHarmonic` -/

private def realBasisVec (w : {w : InfinitePlace K // w.IsReal}) : euclidean.mixedSpace K :=
  (euclidean.toMixed K).symm (Pi.single w (1 : ℝ), 0)

private def complexBasisVecRe (w : {w : InfinitePlace K // w.IsComplex}) : euclidean.mixedSpace K :=
  (euclidean.toMixed K).symm (0, Pi.single w (1 : ℂ))

private def complexBasisVecIm (w : {w : InfinitePlace K // w.IsComplex}) : euclidean.mixedSpace K :=
  (euclidean.toMixed K).symm (0, Pi.single w Complex.I)

private theorem inner_realBasisVec (x : euclidean.mixedSpace K)
    (w : {w : InfinitePlace K // w.IsReal}) :
    ⟪x, realBasisVec w⟫ = (euclidean.toMixed K x).1 w := by
  classical
  rw [← mixedInner_toMixed, realBasisVec, ContinuousLinearEquiv.apply_symm_apply, mixedInner_def]
  simp [Pi.single_apply]

private theorem inner_complexBasisVecRe (x : euclidean.mixedSpace K)
    (w : {w : InfinitePlace K // w.IsComplex}) :
    ⟪x, complexBasisVecRe w⟫ = ((euclidean.toMixed K x).2 w).re := by
  rw [← mixedInner_toMixed, complexBasisVecRe, ContinuousLinearEquiv.apply_symm_apply,
    mixedInner_def]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single w]
  · simp
  · intro v _ hvw; simp [Pi.single_eq_of_ne hvw]
  · intro h; exact absurd (Finset.mem_univ w) h

private theorem inner_complexBasisVecIm (x : euclidean.mixedSpace K)
    (w : {w : InfinitePlace K // w.IsComplex}) :
    ⟪x, complexBasisVecIm w⟫ = ((euclidean.toMixed K x).2 w).im := by
  rw [← mixedInner_toMixed, complexBasisVecIm, ContinuousLinearEquiv.apply_symm_apply,
    mixedInner_def]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single w]
  · simp [Complex.conj_I]
  · intro v _ hvw; simp [Pi.single_eq_of_ne hvw]
  · intro h; exact absurd (Finset.mem_univ w) h

private def euclideanHarmonicGaussian
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) :
    𝓢(euclidean.mixedSpace K, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (euclidean.toMixed K)
    (archGaussianHarmonicSchwartz p m 1 fun _ ↦ zero_lt_one)

private theorem euclideanHarmonicGaussian_apply
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (x : euclidean.mixedSpace K) :
    euclideanHarmonicGaussian p m x =
      harmonicPoly p m (euclidean.toMixed K x) *
        Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) := by
  rw [euclideanHarmonicGaussian, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, archGaussianHarmonicSchwartz_apply, archGaussianHarmonic_apply,
    archGaussian_one, mixedInner_toMixed, real_inner_self_eq_norm_sq]
  push_cast
  ring_nf

private theorem hasDerivAt_gaussian_along (ξ e : euclidean.mixedSpace K) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * (‖ξ + t • e‖ : ℂ) ^ 2))
      (-(2 * (Real.pi : ℂ)) * (⟪ξ, e⟫ : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2)) 0 := by
  have hnorm (t : ℝ) : ‖ξ + t • e‖ ^ 2 = ‖ξ‖ ^ 2 + 2 * ⟪ξ, e⟫ * t + ‖e‖ ^ 2 * t ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, _root_.norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hfun : (fun t : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * (‖ξ + t • e‖ : ℂ) ^ 2)) =
      fun t : ℝ ↦ Complex.exp ((-(Real.pi : ℂ)) *
        ((‖ξ‖ ^ 2 + 2 * ⟪ξ, e⟫ * t + ‖e‖ ^ 2 * t ^ 2 : ℝ) : ℂ)) :=
    funext fun t ↦ by rw [← Complex.ofReal_pow, hnorm t]
  rw [hfun]
  have hq : HasDerivAt (fun t : ℝ ↦ ‖ξ‖ ^ 2 + 2 * ⟪ξ, e⟫ * t + ‖e‖ ^ 2 * t ^ 2)
      (2 * ⟪ξ, e⟫) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ ‖ξ‖ ^ 2 + 2 * ⟪ξ, e⟫ * t) (0 + 2 * ⟪ξ, e⟫ * 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (‖ξ‖ ^ 2)).add ((hasDerivAt_id (0 : ℝ)).const_mul (2 * ⟪ξ, e⟫))
    have h2 : HasDerivAt (fun t : ℝ ↦ ‖e‖ ^ 2 * t ^ 2) (‖e‖ ^ 2 * (2 * (0 : ℝ) ^ (2 - 1))) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖e‖ ^ 2)
    convert h1.add h2 using 1
    ring
  convert (hq.ofReal_comp.const_mul (-(Real.pi : ℂ))).cexp using 1
  simp only [mul_zero, add_zero, zero_pow two_ne_zero, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_pow]
  ring

private theorem deriv_linear_pow_mul_gaussian (ξ e : euclidean.mixedSpace K)
    (A a b : ℂ) (k : ℕ) :
    deriv (fun t : ℝ ↦ A * ((a + (t : ℂ) * b) ^ k *
        Complex.exp (-(Real.pi : ℂ) * (‖ξ + t • e‖ : ℂ) ^ 2))) 0 =
      A * ((k : ℂ) * a ^ (k - 1) * b * Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2) +
        a ^ k * (-(2 * (Real.pi : ℂ)) * (⟪ξ, e⟫ : ℂ) *
          Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2))) := by
  have hlin : HasDerivAt (fun t : ℝ ↦ a + (t : ℂ) * b) b 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * b) (1 * b) 0 :=
      (Complex.ofRealCLM.hasDerivAt).mul_const b
    have h2 : HasDerivAt (fun t : ℝ ↦ a + (t : ℂ) * b) (0 + 1 * b) 0 :=
      (hasDerivAt_const (0 : ℝ) a).fun_add h1
    simpa only [zero_add, one_mul] using h2
  have hpow : HasDerivAt (fun t : ℝ ↦ (a + (t : ℂ) * b) ^ k)
      ((k : ℂ) * a ^ (k - 1) * b) 0 := by
    simpa only [Complex.ofReal_zero, zero_mul, add_zero] using hlin.fun_pow k
  have hmul : HasDerivAt
      (fun t : ℝ ↦ (a + (t : ℂ) * b) ^ k *
        Complex.exp (-(Real.pi : ℂ) * (‖ξ + t • e‖ : ℂ) ^ 2))
      ((k : ℂ) * a ^ (k - 1) * b * Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2) +
        a ^ k * (-(2 * (Real.pi : ℂ)) * (⟪ξ, e⟫ : ℂ) *
          Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2))) 0 := by
    simpa only [Complex.ofReal_zero, zero_mul, add_zero, zero_smul] using
      hpow.fun_mul (hasDerivAt_gaussian_along ξ e)
  exact (hmul.const_mul A).deriv

private theorem lineDeriv_euclideanHarmonicGaussian_real
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (w : {w : InfinitePlace K // w.IsReal}) (hpw : p w = false)
    (ξ : euclidean.mixedSpace K) :
    ∂_{realBasisVec w} (euclideanHarmonicGaussian p m) ξ =
      (-(2 * (Real.pi : ℂ))) *
        euclideanHarmonicGaussian (Function.update p w true) m ξ := by
  classical
  set e := realBasisVec w
  rw [SchwartzMap.lineDerivOp_apply, lineDeriv]
  have hpoly (t : ℝ) :
      harmonicPoly p m (euclidean.toMixed K (ξ + t • e)) =
        harmonicPoly p m (euclidean.toMixed K ξ) := by
    rw [harmonicPoly_def, harmonicPoly_def]
    congr 1
    · refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hvw : v = w
      · subst hvw; simp [hpw]
      · simp [e, realBasisVec, map_add, map_smul, Pi.single_eq_of_ne hvw]
    · refine Finset.prod_congr rfl fun v _ ↦ ?_
      simp [e, realBasisVec, map_add, map_smul]
  have hfun : (fun t : ℝ ↦ euclideanHarmonicGaussian p m (ξ + t • e)) =
      fun t : ℝ ↦ harmonicPoly p m (euclidean.toMixed K ξ) *
        Complex.exp (-(Real.pi : ℂ) * (‖ξ + t • e‖ : ℂ) ^ 2) :=
    funext fun t ↦ by rw [euclideanHarmonicGaussian_apply, hpoly t]
  rw [hfun, ((hasDerivAt_gaussian_along ξ e).const_mul _).deriv, inner_realBasisVec,
    euclideanHarmonicGaussian_apply]
  have hupd : harmonicPoly (Function.update p w true) m (euclidean.toMixed K ξ) =
      ((euclidean.toMixed K ξ).1 w : ℂ) * harmonicPoly p m (euclidean.toMixed K ξ) := by
    rw [harmonicPoly_def, harmonicPoly_def, ← mul_assoc]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
    simp only [Function.update_self, ↓reduceIte, hpw, Bool.false_eq_true, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
  rw [hupd]
  ring

private theorem wirtinger_euclideanHarmonicGaussian_pos
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (w : {w : InfinitePlace K // w.IsComplex}) (hmw : 0 ≤ m w)
    (ξ : euclidean.mixedSpace K) :
    ∂_{complexBasisVecRe w} (euclideanHarmonicGaussian p m) ξ +
        Complex.I * ∂_{complexBasisVecIm w} (euclideanHarmonicGaussian p m) ξ =
      (-(2 * (Real.pi : ℂ))) *
        euclideanHarmonicGaussian p (Function.update m w (m w + 1)) ξ := by
  set e₁ := complexBasisVecRe w
  set e₂ := complexBasisVecIm w
  set z₀ : ℂ := (euclidean.toMixed K ξ).2 w
  set k : ℕ := (m w).natAbs
  set A : ℂ :=
    (∏ v : {v : InfinitePlace K // v.IsReal},
      if p v then ((euclidean.toMixed K ξ).1 v : ℂ) else 1) *
      (∏ v ∈ Finset.univ.erase w, complexHarmonicFactor (m v) ((euclidean.toMixed K ξ).2 v))
  have hpoly_eq (t : ℝ) (c : ℂ) (e : euclidean.mixedSpace K)
      (he : euclidean.toMixed K e = (0, Pi.single w c)) :
      harmonicPoly p m (euclidean.toMixed K (ξ + t • e)) = A * (z₀ + (t : ℂ) * c) ^ k := by
    rw [harmonicPoly_eq_complexHarmonicFactor,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
    have h1 : (∏ v : {v : InfinitePlace K // v.IsReal},
        if p v then ((euclidean.toMixed K (ξ + t • e)).1 v : ℂ) else 1) =
        ∏ v : {v : InfinitePlace K // v.IsReal},
          if p v then ((euclidean.toMixed K ξ).1 v : ℂ) else 1 :=
      Finset.prod_congr rfl fun v _ ↦ by simp [map_add, map_smul, he]
    have h2 : (∏ v ∈ Finset.univ.erase w,
        complexHarmonicFactor (m v) ((euclidean.toMixed K (ξ + t • e)).2 v)) =
        ∏ v ∈ Finset.univ.erase w, complexHarmonicFactor (m v) ((euclidean.toMixed K ξ).2 v) :=
      Finset.prod_congr rfl fun v hv ↦ by
        simp [map_add, map_smul, he, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hv)]
    have h3 : complexHarmonicFactor (m w) ((euclidean.toMixed K (ξ + t • e)).2 w) =
        (z₀ + (t : ℂ) * c) ^ k := by
      simp [complexHarmonicFactor, hmw, map_add, map_smul, he, z₀, k, Complex.real_smul]
    rw [h1, h2, h3]
    dsimp only [A]
    ring
  have hd_dir (c : ℂ) (e : euclidean.mixedSpace K)
      (he : euclidean.toMixed K e = (0, Pi.single w c)) :
      ∂_{e} (euclideanHarmonicGaussian p m) ξ =
        A * ((k : ℂ) * z₀ ^ (k - 1) * c * Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2) +
          z₀ ^ k * (-(2 * (Real.pi : ℂ)) * (⟪ξ, e⟫ : ℂ) *
            Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2))) := by
    rw [SchwartzMap.lineDerivOp_apply, lineDeriv]
    have hfun : (fun t : ℝ ↦ euclideanHarmonicGaussian p m (ξ + t • e)) =
        fun t : ℝ ↦ A * ((z₀ + (t : ℂ) * c) ^ k *
          Complex.exp (-(Real.pi : ℂ) * (‖ξ + t • e‖ : ℂ) ^ 2)) :=
      funext fun t ↦ by rw [euclideanHarmonicGaussian_apply, hpoly_eq t c e he, mul_assoc]
    rw [hfun]
    exact deriv_linear_pow_mul_gaussian ξ e A z₀ c k
  have hd1 := hd_dir 1 e₁ (ContinuousLinearEquiv.apply_symm_apply _ _)
  have hd2 := hd_dir Complex.I e₂ (ContinuousLinearEquiv.apply_symm_apply _ _)
  rw [hd1, hd2, inner_complexBasisVecRe, inner_complexBasisVecIm, euclideanHarmonicGaussian_apply]
  have hupd : harmonicPoly p (Function.update m w (m w + 1)) (euclidean.toMixed K ξ) =
      A * z₀ ^ (k + 1) := by
    rw [harmonicPoly_eq_complexHarmonicFactor,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
    have hrest : (∏ v ∈ Finset.univ.erase w,
        complexHarmonicFactor (Function.update m w (m w + 1) v) ((euclidean.toMixed K ξ).2 v)) =
        ∏ v ∈ Finset.univ.erase w, complexHarmonicFactor (m v) ((euclidean.toMixed K ξ).2 v) :=
      Finset.prod_congr rfl fun v hv ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
    have hmw1 : 0 ≤ m w + 1 := by omega
    have hnat : (m w + 1).natAbs = k + 1 := by omega
    rw [hrest, Function.update_self, complexHarmonicFactor, ite_eq_left hmw1, hnat]
    dsimp only [A, z₀]
    ring
  rw [hupd]
  have hz₀ : (z₀.re : ℂ) + Complex.I * (z₀.im : ℂ) = z₀ := by
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hI2 : (1 : ℂ) + Complex.I * Complex.I = 0 := by
    rw [Complex.I_mul_I]; ring
  rw [pow_succ]
  calc
    A * ((k : ℂ) * z₀ ^ (k - 1) * 1 * Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2) +
        z₀ ^ k * (-(2 * (Real.pi : ℂ)) * (z₀.re : ℂ) *
          Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2))) +
      Complex.I * (A * ((k : ℂ) * z₀ ^ (k - 1) * Complex.I *
          Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2) +
        z₀ ^ k * (-(2 * (Real.pi : ℂ)) * (z₀.im : ℂ) *
          Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2))))
      = A * (k : ℂ) * z₀ ^ (k - 1) * Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2) *
          (1 + Complex.I * Complex.I) +
        (-(2 * (Real.pi : ℂ))) * A * z₀ ^ k * ((z₀.re : ℂ) + Complex.I * (z₀.im : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2) := by ring
    _ = (-(2 * (Real.pi : ℂ))) * (A * (z₀ ^ k * z₀) *
          Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2)) := by
      rw [hI2, hz₀]; ring

private theorem wirtinger_euclideanHarmonicGaussian_neg
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (w : {w : InfinitePlace K // w.IsComplex}) (hmw : m w ≤ 0)
    (ξ : euclidean.mixedSpace K) :
    ∂_{complexBasisVecRe w} (euclideanHarmonicGaussian p m) ξ -
        Complex.I * ∂_{complexBasisVecIm w} (euclideanHarmonicGaussian p m) ξ =
      (-(2 * (Real.pi : ℂ))) *
        euclideanHarmonicGaussian p (Function.update m w (m w - 1)) ξ := by
  set e₁ := complexBasisVecRe w
  set e₂ := complexBasisVecIm w
  set z₀ : ℂ := (euclidean.toMixed K ξ).2 w
  set k : ℕ := (m w).natAbs
  set A : ℂ :=
    (∏ v : {v : InfinitePlace K // v.IsReal},
      if p v then ((euclidean.toMixed K ξ).1 v : ℂ) else 1) *
      (∏ v ∈ Finset.univ.erase w, complexHarmonicFactor (m v) ((euclidean.toMixed K ξ).2 v))
  have hpoly_eq (t : ℝ) (c : ℂ) (e : euclidean.mixedSpace K)
      (he : euclidean.toMixed K e = (0, Pi.single w c)) :
      harmonicPoly p m (euclidean.toMixed K (ξ + t • e)) =
        A * (conj z₀ + (t : ℂ) * conj c) ^ k := by
    rw [harmonicPoly_eq_complexHarmonicFactor,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
    have h1 : (∏ v : {v : InfinitePlace K // v.IsReal},
        if p v then ((euclidean.toMixed K (ξ + t • e)).1 v : ℂ) else 1) =
        ∏ v : {v : InfinitePlace K // v.IsReal},
          if p v then ((euclidean.toMixed K ξ).1 v : ℂ) else 1 :=
      Finset.prod_congr rfl fun v _ ↦ by simp [map_add, map_smul, he]
    have h2 : (∏ v ∈ Finset.univ.erase w,
        complexHarmonicFactor (m v) ((euclidean.toMixed K (ξ + t • e)).2 v)) =
        ∏ v ∈ Finset.univ.erase w, complexHarmonicFactor (m v) ((euclidean.toMixed K ξ).2 v) :=
      Finset.prod_congr rfl fun v hv ↦ by
        simp [map_add, map_smul, he, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hv)]
    have h3 : complexHarmonicFactor (m w) ((euclidean.toMixed K (ξ + t • e)).2 w) =
        (conj z₀ + (t : ℂ) * conj c) ^ k := by
      rcases lt_or_eq_of_le hmw with hlt | heq
      · have hnot : ¬ 0 ≤ m w := not_le.mpr hlt
        simp [complexHarmonicFactor, hnot, map_add, map_smul, he, z₀, k, Complex.real_smul]
      · simp [complexHarmonicFactor, heq, k]
    rw [h1, h2, h3]
    dsimp only [A]
    ring
  have hd_dir (c : ℂ) (e : euclidean.mixedSpace K)
      (he : euclidean.toMixed K e = (0, Pi.single w c)) :
      ∂_{e} (euclideanHarmonicGaussian p m) ξ =
        A * ((k : ℂ) * (conj z₀) ^ (k - 1) * conj c *
            Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2) +
          (conj z₀) ^ k * (-(2 * (Real.pi : ℂ)) * (⟪ξ, e⟫ : ℂ) *
            Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2))) := by
    rw [SchwartzMap.lineDerivOp_apply, lineDeriv]
    have hfun : (fun t : ℝ ↦ euclideanHarmonicGaussian p m (ξ + t • e)) =
        fun t : ℝ ↦ A * ((conj z₀ + (t : ℂ) * conj c) ^ k *
          Complex.exp (-(Real.pi : ℂ) * (‖ξ + t • e‖ : ℂ) ^ 2)) :=
      funext fun t ↦ by rw [euclideanHarmonicGaussian_apply, hpoly_eq t c e he, mul_assoc]
    rw [hfun]
    exact deriv_linear_pow_mul_gaussian ξ e A (conj z₀) (conj c) k
  have hd1 := hd_dir 1 e₁ (ContinuousLinearEquiv.apply_symm_apply _ _)
  have hd2 := hd_dir Complex.I e₂ (ContinuousLinearEquiv.apply_symm_apply _ _)
  rw [hd1, hd2, inner_complexBasisVecRe, inner_complexBasisVecIm, euclideanHarmonicGaussian_apply]
  have hupd : harmonicPoly p (Function.update m w (m w - 1)) (euclidean.toMixed K ξ) =
      A * (conj z₀) ^ (k + 1) := by
    rw [harmonicPoly_eq_complexHarmonicFactor,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
    have hrest : (∏ v ∈ Finset.univ.erase w,
        complexHarmonicFactor (Function.update m w (m w - 1) v) ((euclidean.toMixed K ξ).2 v)) =
        ∏ v ∈ Finset.univ.erase w, complexHarmonicFactor (m v) ((euclidean.toMixed K ξ).2 v) :=
      Finset.prod_congr rfl fun v hv ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
    have hmw1 : ¬ 0 ≤ m w - 1 := by omega
    have hnat : (m w - 1).natAbs = k + 1 := by omega
    rw [hrest, Function.update_self, complexHarmonicFactor, ite_eq_right (fun h ↦ absurd h hmw1),
      hnat]
    dsimp only [A, z₀]
    ring
  rw [hupd]
  have hcz₀ : (z₀.re : ℂ) - Complex.I * (z₀.im : ℂ) = conj z₀ := by
    apply Complex.ext <;> simp
  have hI2 : (1 : ℂ) - Complex.I * conj Complex.I = 0 := by
    simp [Complex.conj_I]
  rw [pow_succ, map_one]
  calc
    A * ((k : ℂ) * (conj z₀) ^ (k - 1) * 1 * Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2) +
        (conj z₀) ^ k * (-(2 * (Real.pi : ℂ)) * (z₀.re : ℂ) *
          Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2))) -
      Complex.I * (A * ((k : ℂ) * (conj z₀) ^ (k - 1) * conj Complex.I *
          Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2) +
        (conj z₀) ^ k * (-(2 * (Real.pi : ℂ)) * (z₀.im : ℂ) *
          Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2))))
      = A * (k : ℂ) * (conj z₀) ^ (k - 1) * Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2) *
          (1 - Complex.I * conj Complex.I) +
        (-(2 * (Real.pi : ℂ))) * A * (conj z₀) ^ k * ((z₀.re : ℂ) - Complex.I * (z₀.im : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2) := by ring
    _ = (-(2 * (Real.pi : ℂ))) * (A * ((conj z₀) ^ k * conj z₀) *
          Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2)) := by
      rw [hI2, hcz₀]; ring

private theorem fourier_euclideanHarmonicGaussian_step_real
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (w : {w : InfinitePlace K // w.IsReal}) (hpw : p w = false)
    (ih : 𝓕 (euclideanHarmonicGaussian p m) =
      (-Complex.I) ^ harmonicDeg p m • euclideanHarmonicGaussian p m) :
    𝓕 (euclideanHarmonicGaussian (Function.update p w true) m) =
      (-Complex.I) ^ harmonicDeg (Function.update p w true) m •
        euclideanHarmonicGaussian (Function.update p w true) m := by
  set e := realBasisVec w
  have hsmul : euclideanHarmonicGaussian (Function.update p w true) m =
      SchwartzMap.smulLeftCLM ℂ (inner ℝ · e) (euclideanHarmonicGaussian p m) := by
    ext x
    have htg : (inner ℝ · e : euclidean.mixedSpace K → ℝ).HasTemperateGrowth :=
      ((innerSL ℝ).flip e).hasTemperateGrowth
    rw [SchwartzMap.smulLeftCLM_apply_apply htg, Complex.real_smul, inner_realBasisVec,
      euclideanHarmonicGaussian_apply, euclideanHarmonicGaussian_apply]
    have hupd : harmonicPoly (Function.update p w true) m (euclidean.toMixed K x) =
        ((euclidean.toMixed K x).1 w : ℂ) * harmonicPoly p m (euclidean.toMixed K x) := by
      rw [harmonicPoly_eq_complexHarmonicFactor, harmonicPoly_eq_complexHarmonicFactor, ← mul_assoc]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
      simp only [Function.update_self, ↓reduceIte, hpw, Bool.false_eq_true, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
    rw [hupd]; ring
  have hdeg : harmonicDeg (Function.update p w true) m = harmonicDeg p m + 1 := by
    rw [harmonicDeg_eq_sum_add_sum, harmonicDeg_eq_sum_add_sum]
    have hsum : (∑ v : {v : InfinitePlace K // v.IsReal},
          if Function.update p w true v then 1 else 0) =
        (∑ v : {v : InfinitePlace K // v.IsReal}, if p v then 1 else 0) + 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w)]
      have hrest : (∑ v ∈ Finset.univ.erase w, if Function.update p w true v then 1 else 0) =
          ∑ v ∈ Finset.univ.erase w, if p v then 1 else 0 :=
        Finset.sum_congr rfl fun v hv ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
      simp [hrest, hpw]; omega
    omega
  have hline := SchwartzMap.lineDerivOp_fourier_eq (euclideanHarmonicGaussian p m) e
  rw [ih, LineDeriv.lineDerivOp_smul, ← hsmul, FourierTransform.fourier_smul] at hline
  ext ξ
  have hξ := DFunLike.congr_fun hline ξ
  simp only [_root_.smul_apply, smul_eq_mul] at hξ
  dsimp only [e] at hξ
  rw [lineDeriv_euclideanHarmonicGaussian_real p m w hpw ξ] at hξ
  have hcoeff : -(2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  apply mul_left_cancel₀ hcoeff
  rw [← hξ, hdeg, pow_succ]
  simp only [_root_.smul_apply, smul_eq_mul]
  have hI : (-Complex.I) * (-(2 * (Real.pi : ℂ) * Complex.I)) = -(2 * (Real.pi : ℂ)) := by
    linear_combination 2 * (Real.pi : ℂ) * Complex.I_mul_I
  linear_combination (-Complex.I) ^ harmonicDeg p m *
    euclideanHarmonicGaussian (Function.update p w true) m ξ * hI.symm

private theorem fourier_euclideanHarmonicGaussian_step_complex_pos
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (w : {w : InfinitePlace K // w.IsComplex}) (hmw : 0 ≤ m w)
    (ih : 𝓕 (euclideanHarmonicGaussian p m) =
      (-Complex.I) ^ harmonicDeg p m • euclideanHarmonicGaussian p m) :
    𝓕 (euclideanHarmonicGaussian p (Function.update m w (m w + 1))) =
      (-Complex.I) ^ harmonicDeg p (Function.update m w (m w + 1)) •
        euclideanHarmonicGaussian p (Function.update m w (m w + 1)) := by
  set e₁ := complexBasisVecRe w
  set e₂ := complexBasisVecIm w
  have hsmul : euclideanHarmonicGaussian p (Function.update m w (m w + 1)) =
      SchwartzMap.smulLeftCLM ℂ (inner ℝ · e₁) (euclideanHarmonicGaussian p m) +
        Complex.I • SchwartzMap.smulLeftCLM ℂ (inner ℝ · e₂) (euclideanHarmonicGaussian p m) := by
    ext x
    have htg1 : (inner ℝ · e₁ : euclidean.mixedSpace K → ℝ).HasTemperateGrowth :=
      ((innerSL ℝ).flip e₁).hasTemperateGrowth
    have htg2 : (inner ℝ · e₂ : euclidean.mixedSpace K → ℝ).HasTemperateGrowth :=
      ((innerSL ℝ).flip e₂).hasTemperateGrowth
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
      SchwartzMap.smulLeftCLM_apply_apply htg1, SchwartzMap.smulLeftCLM_apply_apply htg2,
      Complex.real_smul, euclideanHarmonicGaussian_apply]
    rw [inner_complexBasisVecRe, inner_complexBasisVecIm]
    have hz : (((euclidean.toMixed K x).2 w).re : ℂ) +
        Complex.I * (((euclidean.toMixed K x).2 w).im : ℂ) = (euclidean.toMixed K x).2 w := by
      rw [mul_comm Complex.I, Complex.re_add_im]
    have hupd : harmonicPoly p (Function.update m w (m w + 1)) (euclidean.toMixed K x) =
        (euclidean.toMixed K x).2 w * harmonicPoly p m (euclidean.toMixed K x) := by
      rw [harmonicPoly_eq_complexHarmonicFactor, harmonicPoly_eq_complexHarmonicFactor]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
      have hrest : (∏ v ∈ Finset.univ.erase w,
          complexHarmonicFactor (Function.update m w (m w + 1) v) ((euclidean.toMixed K x).2 v)) =
          ∏ v ∈ Finset.univ.erase w, complexHarmonicFactor (m v) ((euclidean.toMixed K x).2 v) :=
        Finset.prod_congr rfl fun v hv ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
      have hmw1 : 0 ≤ m w + 1 := by omega
      have hnat : (m w + 1).natAbs = (m w).natAbs + 1 := by omega
      rw [hrest, Function.update_self, complexHarmonicFactor, ite_eq_left hmw1, hnat,
        complexHarmonicFactor, ite_eq_left hmw, pow_succ']
      ring
    rw [hupd]
    linear_combination -harmonicPoly p m (euclidean.toMixed K x) *
      Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) * hz
  have hdeg : harmonicDeg p (Function.update m w (m w + 1)) = harmonicDeg p m + 1 := by
    rw [harmonicDeg_eq_sum_add_sum, harmonicDeg_eq_sum_add_sum]
    have hsum : (∑ v : {v : InfinitePlace K // v.IsComplex},
          (Function.update m w (m w + 1) v).natAbs) =
        (∑ v : {v : InfinitePlace K // v.IsComplex}, (m v).natAbs) + 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w)]
      have hrest : (∑ v ∈ Finset.univ.erase w, (Function.update m w (m w + 1) v).natAbs) =
          ∑ v ∈ Finset.univ.erase w, (m v).natAbs :=
        Finset.sum_congr rfl fun v hv ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
      rw [hrest, Function.update_self]
      omega
    omega
  have hl1 := SchwartzMap.lineDerivOp_fourier_eq (euclideanHarmonicGaussian p m) e₁
  have hl2 := SchwartzMap.lineDerivOp_fourier_eq (euclideanHarmonicGaussian p m) e₂
  rw [ih, LineDeriv.lineDerivOp_smul] at hl1 hl2
  have hF : 𝓕 (euclideanHarmonicGaussian p (Function.update m w (m w + 1))) =
      𝓕 (SchwartzMap.smulLeftCLM ℂ (inner ℝ · e₁) (euclideanHarmonicGaussian p m)) +
        Complex.I •
          𝓕 (SchwartzMap.smulLeftCLM ℂ (inner ℝ · e₂) (euclideanHarmonicGaussian p m)) := by
    rw [hsmul, FourierTransform.fourier_add, FourierTransform.fourier_smul]
  ext ξ
  have hξ1 := DFunLike.congr_fun hl1 ξ
  have hξ2 := DFunLike.congr_fun hl2 ξ
  have hFξ := DFunLike.congr_fun hF ξ
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    FourierTransform.fourier_smul] at hξ1 hξ2 hFξ ⊢
  have hwirt := wirtinger_euclideanHarmonicGaussian_pos p m w hmw ξ
  have hcoeff : -(2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  apply mul_left_cancel₀ hcoeff
  have hcomb : (-(2 * (Real.pi : ℂ) * Complex.I)) *
      𝓕 (euclideanHarmonicGaussian p (Function.update m w (m w + 1))) ξ =
      (-Complex.I) ^ harmonicDeg p m * (-(2 * (Real.pi : ℂ))) *
        euclideanHarmonicGaussian p (Function.update m w (m w + 1)) ξ := by
    rw [hFξ]
    calc
      (-(2 * (Real.pi : ℂ) * Complex.I)) *
          (𝓕 (SchwartzMap.smulLeftCLM ℂ (inner ℝ · e₁) (euclideanHarmonicGaussian p m)) ξ +
            Complex.I *
              𝓕 (SchwartzMap.smulLeftCLM ℂ (inner ℝ · e₂) (euclideanHarmonicGaussian p m)) ξ)
        = (-(2 * (Real.pi : ℂ) * Complex.I)) *
            𝓕 (SchwartzMap.smulLeftCLM ℂ (inner ℝ · e₁) (euclideanHarmonicGaussian p m)) ξ +
          Complex.I * ((-(2 * (Real.pi : ℂ) * Complex.I)) *
            𝓕 (SchwartzMap.smulLeftCLM ℂ (inner ℝ · e₂) (euclideanHarmonicGaussian p m)) ξ) := by
          ring
      _ = (-Complex.I) ^ harmonicDeg p m *
            (∂_{e₁} (euclideanHarmonicGaussian p m) ξ +
              Complex.I * ∂_{e₂} (euclideanHarmonicGaussian p m) ξ) := by
        rw [← hξ1, ← hξ2]; ring
      _ = (-Complex.I) ^ harmonicDeg p m * (-(2 * (Real.pi : ℂ))) *
            euclideanHarmonicGaussian p (Function.update m w (m w + 1)) ξ := by
        rw [hwirt]; ring
  rw [hcomb, hdeg, pow_succ]
  have hI : (-Complex.I) * (-(2 * (Real.pi : ℂ) * Complex.I)) = -(2 * (Real.pi : ℂ)) := by
    linear_combination 2 * (Real.pi : ℂ) * Complex.I_mul_I
  linear_combination (-Complex.I) ^ harmonicDeg p m *
    euclideanHarmonicGaussian p (Function.update m w (m w + 1)) ξ * hI.symm

private theorem fourier_euclideanHarmonicGaussian_step_complex_neg
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (w : {w : InfinitePlace K // w.IsComplex}) (hmw : m w ≤ 0)
    (ih : 𝓕 (euclideanHarmonicGaussian p m) =
      (-Complex.I) ^ harmonicDeg p m • euclideanHarmonicGaussian p m) :
    𝓕 (euclideanHarmonicGaussian p (Function.update m w (m w - 1))) =
      (-Complex.I) ^ harmonicDeg p (Function.update m w (m w - 1)) •
        euclideanHarmonicGaussian p (Function.update m w (m w - 1)) := by
  set e₁ := complexBasisVecRe w
  set e₂ := complexBasisVecIm w
  have hsmul : euclideanHarmonicGaussian p (Function.update m w (m w - 1)) =
      SchwartzMap.smulLeftCLM ℂ (inner ℝ · e₁) (euclideanHarmonicGaussian p m) +
        (-Complex.I) •
          SchwartzMap.smulLeftCLM ℂ (inner ℝ · e₂) (euclideanHarmonicGaussian p m) := by
    ext x
    have htg1 : (inner ℝ · e₁ : euclidean.mixedSpace K → ℝ).HasTemperateGrowth :=
      ((innerSL ℝ).flip e₁).hasTemperateGrowth
    have htg2 : (inner ℝ · e₂ : euclidean.mixedSpace K → ℝ).HasTemperateGrowth :=
      ((innerSL ℝ).flip e₂).hasTemperateGrowth
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
      SchwartzMap.smulLeftCLM_apply_apply htg1, SchwartzMap.smulLeftCLM_apply_apply htg2,
      Complex.real_smul, euclideanHarmonicGaussian_apply]
    rw [inner_complexBasisVecRe, inner_complexBasisVecIm]
    have hcz : (((euclidean.toMixed K x).2 w).re : ℂ) -
        Complex.I * (((euclidean.toMixed K x).2 w).im : ℂ) =
          conj ((euclidean.toMixed K x).2 w) := by
      apply Complex.ext <;> simp
    have hupd : harmonicPoly p (Function.update m w (m w - 1)) (euclidean.toMixed K x) =
        conj ((euclidean.toMixed K x).2 w) * harmonicPoly p m (euclidean.toMixed K x) := by
      rw [harmonicPoly_eq_complexHarmonicFactor, harmonicPoly_eq_complexHarmonicFactor]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
      have hrest : (∏ v ∈ Finset.univ.erase w,
          complexHarmonicFactor (Function.update m w (m w - 1) v) ((euclidean.toMixed K x).2 v)) =
          ∏ v ∈ Finset.univ.erase w, complexHarmonicFactor (m v) ((euclidean.toMixed K x).2 v) :=
        Finset.prod_congr rfl fun v hv ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
      have hmw1 : ¬ 0 ≤ m w - 1 := by omega
      have hnat : (m w - 1).natAbs = (m w).natAbs + 1 := by omega
      rw [hrest, Function.update_self, complexHarmonicFactor,
        ite_eq_right (fun h ↦ absurd h hmw1), hnat, pow_succ']
      rcases lt_or_eq_of_le hmw with hlt | heq
      · have hnot : ¬ 0 ≤ m w := not_le.mpr hlt
        rw [complexHarmonicFactor, ite_eq_right (fun h ↦ absurd h hnot)]; ring
      · simp [complexHarmonicFactor, heq]; ring
    rw [hupd]
    linear_combination -harmonicPoly p m (euclidean.toMixed K x) *
      Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) * hcz
  have hdeg : harmonicDeg p (Function.update m w (m w - 1)) = harmonicDeg p m + 1 := by
    rw [harmonicDeg_eq_sum_add_sum, harmonicDeg_eq_sum_add_sum]
    have hsum : (∑ v : {v : InfinitePlace K // v.IsComplex},
          (Function.update m w (m w - 1) v).natAbs) =
        (∑ v : {v : InfinitePlace K // v.IsComplex}, (m v).natAbs) + 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w)]
      have hrest : (∑ v ∈ Finset.univ.erase w, (Function.update m w (m w - 1) v).natAbs) =
          ∑ v ∈ Finset.univ.erase w, (m v).natAbs :=
        Finset.sum_congr rfl fun v hv ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
      rw [hrest, Function.update_self]
      omega
    omega
  have hl1 := SchwartzMap.lineDerivOp_fourier_eq (euclideanHarmonicGaussian p m) e₁
  have hl2 := SchwartzMap.lineDerivOp_fourier_eq (euclideanHarmonicGaussian p m) e₂
  rw [ih, LineDeriv.lineDerivOp_smul] at hl1 hl2
  have hF : 𝓕 (euclideanHarmonicGaussian p (Function.update m w (m w - 1))) =
      𝓕 (SchwartzMap.smulLeftCLM ℂ (inner ℝ · e₁) (euclideanHarmonicGaussian p m)) +
        (-Complex.I) •
          𝓕 (SchwartzMap.smulLeftCLM ℂ (inner ℝ · e₂) (euclideanHarmonicGaussian p m)) := by
    rw [hsmul, FourierTransform.fourier_add, FourierTransform.fourier_smul]
  ext ξ
  have hξ1 := DFunLike.congr_fun hl1 ξ
  have hξ2 := DFunLike.congr_fun hl2 ξ
  have hFξ := DFunLike.congr_fun hF ξ
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    FourierTransform.fourier_smul] at hξ1 hξ2 hFξ ⊢
  have hwirt := wirtinger_euclideanHarmonicGaussian_neg p m w hmw ξ
  have hcoeff : -(2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  apply mul_left_cancel₀ hcoeff
  have hcomb : (-(2 * (Real.pi : ℂ) * Complex.I)) *
      𝓕 (euclideanHarmonicGaussian p (Function.update m w (m w - 1))) ξ =
      (-Complex.I) ^ harmonicDeg p m * (-(2 * (Real.pi : ℂ))) *
        euclideanHarmonicGaussian p (Function.update m w (m w - 1)) ξ := by
    rw [hFξ]
    calc
      (-(2 * (Real.pi : ℂ) * Complex.I)) *
          (𝓕 (SchwartzMap.smulLeftCLM ℂ (inner ℝ · e₁) (euclideanHarmonicGaussian p m)) ξ +
            (-Complex.I) *
              𝓕 (SchwartzMap.smulLeftCLM ℂ (inner ℝ · e₂) (euclideanHarmonicGaussian p m)) ξ)
        = (-(2 * (Real.pi : ℂ) * Complex.I)) *
            𝓕 (SchwartzMap.smulLeftCLM ℂ (inner ℝ · e₁) (euclideanHarmonicGaussian p m)) ξ -
          Complex.I * ((-(2 * (Real.pi : ℂ) * Complex.I)) *
            𝓕 (SchwartzMap.smulLeftCLM ℂ (inner ℝ · e₂) (euclideanHarmonicGaussian p m)) ξ) := by
          ring
      _ = (-Complex.I) ^ harmonicDeg p m *
            (∂_{e₁} (euclideanHarmonicGaussian p m) ξ -
              Complex.I * ∂_{e₂} (euclideanHarmonicGaussian p m) ξ) := by
        rw [← hξ1, ← hξ2]; ring
      _ = (-Complex.I) ^ harmonicDeg p m * (-(2 * (Real.pi : ℂ))) *
            euclideanHarmonicGaussian p (Function.update m w (m w - 1)) ξ := by
        rw [hwirt]; ring
  rw [hcomb, hdeg, pow_succ]
  have hI : (-Complex.I) * (-(2 * (Real.pi : ℂ) * Complex.I)) = -(2 * (Real.pi : ℂ)) := by
    linear_combination 2 * (Real.pi : ℂ) * Complex.I_mul_I
  linear_combination (-Complex.I) ^ harmonicDeg p m *
    euclideanHarmonicGaussian p (Function.update m w (m w - 1)) ξ * hI.symm

private theorem fourier_euclideanHarmonicGaussian
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) :
    𝓕 (euclideanHarmonicGaussian p m) =
      (-Complex.I) ^ harmonicDeg p m • euclideanHarmonicGaussian p m := by
  suffices h : ∀ n : ℕ, ∀ (p : {w : InfinitePlace K // w.IsReal} → Bool)
      (m : {w : InfinitePlace K // w.IsComplex} → ℤ),
      harmonicDeg p m = n →
      𝓕 (euclideanHarmonicGaussian p m) = (-Complex.I) ^ n • euclideanHarmonicGaussian p m from
    h (harmonicDeg p m) p m rfl
  intro n
  induction n with
  | zero =>
    intro p m hn
    have hsum : (∑ w : {w : InfinitePlace K // w.IsReal}, if p w then 1 else 0) +
        (∑ w : {w : InfinitePlace K // w.IsComplex}, (m w).natAbs) = 0 := by
      rw [← harmonicDeg_eq_sum_add_sum, hn]
    have hp0 : p = fun _ ↦ false := by
      funext w
      have h1 : (∑ v : {v : InfinitePlace K // v.IsReal}, if p v then 1 else 0) = 0 := by omega
      have hw := (Finset.sum_eq_zero_iff.mp h1) w (Finset.mem_univ w)
      cases hp : p w <;> simp_all
    have hm0 : m = fun _ ↦ (0 : ℤ) := by
      funext w
      have h2 : (∑ v : {v : InfinitePlace K // v.IsComplex}, (m v).natAbs) = 0 := by omega
      have hw := (Finset.sum_eq_zero_iff.mp h2) w (Finset.mem_univ w)
      exact Int.natAbs_eq_zero.mp hw
    subst hp0; subst hm0
    ext ξ
    rw [pow_zero, one_smul, SchwartzMap.fourier_coe]
    have hfun : (euclideanHarmonicGaussian (fun _ ↦ false) (fun _ ↦ (0 : ℤ)) :
        euclidean.mixedSpace K → ℂ) = fun x ↦ archGaussian 1 (euclidean.toMixed K x) :=
      funext fun x ↦ by simp [euclideanHarmonicGaussian]
    rw [hfun, ← mixedFourier_toMixed, mixedFourier_archGaussian_one]
  | succ n ih =>
    intro p m hn
    rw [harmonicDeg_eq_sum_add_sum] at hn
    by_cases h1 : (∑ w : {w : InfinitePlace K // w.IsReal}, if p w then 1 else 0) ≠ 0
    · obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      have hpw : p w = true := by cases hp : p w <;> simp_all
      set p' := Function.update p w false
      have hp'eq : Function.update p' w true = p := by
        funext v; by_cases hv : v = w <;> simp [p', hv, hpw]
      have hp'w : p' w = false := by simp [p']
      have hdeg' : harmonicDeg p' m = n := by
        rw [harmonicDeg_eq_sum_add_sum]
        have hs : (∑ v : {v : InfinitePlace K // v.IsReal}, if p' v then 1 else 0) + 1 =
            ∑ v : {v : InfinitePlace K // v.IsReal}, if p v then 1 else 0 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w),
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w)]
          have hrest : (∑ v ∈ Finset.univ.erase w, if p' v then 1 else 0) =
              ∑ v ∈ Finset.univ.erase w, if p v then 1 else 0 :=
            Finset.sum_congr rfl fun v hv ↦ by simp [p', Finset.ne_of_mem_erase hv]
          simp [hrest, hp'w, hpw]; omega
        omega
      have hstep := fourier_euclideanHarmonicGaussian_step_real p' m w hp'w (by
        rw [hdeg']; exact ih p' m hdeg')
      rw [hp'eq] at hstep
      rwa [show harmonicDeg p m = n + 1 by rw [harmonicDeg_eq_sum_add_sum]; exact hn] at hstep
    · have h2 : (∑ w : {w : InfinitePlace K // w.IsComplex}, (m w).natAbs) ≠ 0 := by omega
      obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
      have hmw0 : m w ≠ 0 := fun h ↦ hw (by simp [h])
      rcases lt_or_gt_of_ne hmw0 with hlt | hgt
      · set m' := Function.update m w (m w + 1)
        have hm'eq : Function.update m' w (m' w - 1) = m := by
          funext v; by_cases hv : v = w
          · subst hv; simp [m']
          · simp [m', hv]
        have hm'w : m' w ≤ 0 := by simp [m']; omega
        have hdeg' : harmonicDeg p m' = n := by
          rw [harmonicDeg_eq_sum_add_sum]
          have hs : (∑ v : {v : InfinitePlace K // v.IsComplex}, (m' v).natAbs) + 1 =
              ∑ v : {v : InfinitePlace K // v.IsComplex}, (m v).natAbs := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w),
              ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w)]
            have hrest : (∑ v ∈ Finset.univ.erase w, (m' v).natAbs) =
                ∑ v ∈ Finset.univ.erase w, (m v).natAbs :=
              Finset.sum_congr rfl fun v hv ↦ by simp [m', Finset.ne_of_mem_erase hv]
            rw [hrest]; simp only [m', Function.update_self]; omega
          omega
        have hstep := fourier_euclideanHarmonicGaussian_step_complex_neg p m' w hm'w (by
          rw [hdeg']; exact ih p m' hdeg')
        rw [hm'eq] at hstep
        rwa [show harmonicDeg p m = n + 1 by rw [harmonicDeg_eq_sum_add_sum]; exact hn] at hstep
      · set m' := Function.update m w (m w - 1)
        have hm'eq : Function.update m' w (m' w + 1) = m := by
          funext v; by_cases hv : v = w
          · subst hv; simp [m']
          · simp [m', hv]
        have hm'w : 0 ≤ m' w := by simp [m']; omega
        have hdeg' : harmonicDeg p m' = n := by
          rw [harmonicDeg_eq_sum_add_sum]
          have hs : (∑ v : {v : InfinitePlace K // v.IsComplex}, (m' v).natAbs) + 1 =
              ∑ v : {v : InfinitePlace K // v.IsComplex}, (m v).natAbs := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w),
              ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w)]
            have hrest : (∑ v ∈ Finset.univ.erase w, (m' v).natAbs) =
                ∑ v ∈ Finset.univ.erase w, (m v).natAbs :=
              Finset.sum_congr rfl fun v hv ↦ by simp [m', Finset.ne_of_mem_erase hv]
            rw [hrest]; simp only [m', Function.update_self]; omega
          omega
        have hstep := fourier_euclideanHarmonicGaussian_step_complex_pos p m' w hm'w (by
          rw [hdeg']; exact ih p m' hdeg')
        rw [hm'eq] at hstep
        rwa [show harmonicDeg p m = n + 1 by rw [harmonicDeg_eq_sum_add_sum]; exact hn] at hstep

/-- **Fourier self-duality of the harmonic Gaussian at parameter `1`**:
`mixedFourier K (archGaussianHarmonic p m 1) ξ = (-I)^deg * archGaussianHarmonic p m 1 ξ`. -/
@[simp]
theorem mixedFourier_archGaussianHarmonic_one
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (ξ : mixedSpace K) :
    mixedFourier K (archGaussianHarmonic p m 1) ξ =
      (-Complex.I) ^ harmonicDeg p m * archGaussianHarmonic p m 1 ξ := by
  classical
  obtain ⟨η, rfl⟩ := (euclidean.toMixed K).surjective ξ
  rw [mixedFourier_toMixed]
  have hfun : (fun x : euclidean.mixedSpace K ↦
      archGaussianHarmonic p m 1 (euclidean.toMixed K x)) =
      (euclideanHarmonicGaussian p m : euclidean.mixedSpace K → ℂ) :=
    funext fun x ↦ by
      rw [euclideanHarmonicGaussian, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
        Function.comp_apply, archGaussianHarmonicSchwartz_apply]
  rw [hfun, ← SchwartzMap.fourier_coe, fourier_euclideanHarmonicGaussian, _root_.smul_apply,
    smul_eq_mul, ← hfun]

private theorem ofReal_inv_sqrt_eq_cpow {r : ℝ} (hr : 0 < r) :
    ((√r)⁻¹ : ℂ) = (r : ℂ) ^ (-(1 / 2 : ℂ)) := by
  rw [Complex.cpow_neg, inv_inj, Real.sqrt_eq_rpow, Complex.ofReal_cpow hr.le]
  norm_num

/-- **Fourier transform of the harmonic archimedean Gaussian** at any positive parameter `y`. -/
theorem mixedFourier_archGaussianHarmonic
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (y : realSpace K) (hy : ∀ w, 0 < y w) (ξ : mixedSpace K) :
    mixedFourier K (archGaussianHarmonic p m y) ξ =
      (-Complex.I) ^ harmonicDeg p m *
        (∏ w : InfinitePlace K, ((y w : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) *
        (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) * archGaussianHarmonic p m y⁻¹ ξ := by
  classical
  have hy' : ∀ w, 0 < y⁻¹ w := fun w ↦ inv_pos.mpr (hy w)
  set c : mixedSpace K := mixedSpaceOfRealSpace fun w ↦ √(y w)
  set c' : mixedSpace K := mixedSpaceOfRealSpace fun w ↦ √(y⁻¹ w)
  have hcc' : c * c' = 1 := by
    ext w <;> simp [c, c', mixedSpaceOfRealSpace_apply, (Real.sqrt_pos.mpr (hy _)).ne']
  have hc : mixedEmbedding.norm c = √(archNorm y) :=
    norm_mixedSpaceOfRealSpace_sqrt fun w ↦ (hy w).le
  have hc0 : mixedEmbedding.norm c ≠ 0 := by
    rw [hc]; exact (Real.sqrt_pos.mpr (archNorm_pos hy)).ne'
  have hscale (x : mixedSpace K) :
      archGaussianHarmonic p m y x =
        (∏ w : InfinitePlace K, ((√(y w) : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) *
          archGaussianHarmonic p m 1 (c * x) := by
    rw [archGaussianHarmonic_apply, archGaussianHarmonic_apply, harmonicPoly_mul,
      harmonicPoly_mixedSpaceOfRealSpace, ← archGaussianDilation_apply y hy,
      archGaussian_one_archGaussianDilation y hy]
    have hprod :
        (∏ w : InfinitePlace K, ((√(y w) : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) *
          (∏ w : InfinitePlace K, (√(y w) : ℂ) ^ harmonicPlaceDeg p m w) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun w _ ↦
        inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hy w)).ne'))
    linear_combination -harmonicPoly p m x * archGaussian y x * hprod
  have hint (x : mixedSpace K) :
      𝐞 (-mixedInner K x ξ) • archGaussianHarmonic p m y x =
        (∏ w : InfinitePlace K, ((√(y w) : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) *
          (𝐞 (-mixedInner K (c * x) (c' * ξ)) • archGaussianHarmonic p m 1 (c * x)) := by
    rw [hscale x, mixedInner_mixedSpaceOfRealSpace_mul, ← mul_assoc, hcc', one_mul,
      Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
    ring
  rw [mixedFourier_apply]
  simp_rw [hint]
  rw [integral_const_mul,
    integral_comp_mul_left
      (fun z ↦ 𝐞 (-mixedInner K z (c' * ξ)) • archGaussianHarmonic p m 1 z) hc0,
    ← mixedFourier_apply, mixedFourier_archGaussianHarmonic_one, hc, Complex.real_smul,
    Complex.ofReal_inv, ofReal_inv_sqrt_eq_cpow (archNorm_pos hy)]
  have hc'val : archGaussianHarmonic p m 1 (c' * ξ) =
      (∏ w : InfinitePlace K, ((√(y w) : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) *
        archGaussianHarmonic p m y⁻¹ ξ := by
    rw [archGaussianHarmonic_apply, archGaussianHarmonic_apply, harmonicPoly_mul,
      harmonicPoly_mixedSpaceOfRealSpace, ← archGaussianDilation_apply y⁻¹ hy',
      archGaussian_one_archGaussianDilation y⁻¹ hy']
    have hprod : (∏ w : InfinitePlace K, (√(y⁻¹ w) : ℂ) ^ harmonicPlaceDeg p m w) =
        ∏ w : InfinitePlace K, ((√(y w) : ℂ) ^ harmonicPlaceDeg p m w)⁻¹ :=
      Finset.prod_congr rfl fun w _ ↦ by
        rw [Pi.inv_apply, Real.sqrt_inv, Complex.ofReal_inv, inv_pow]
    rw [hprod]; ring
  have hsq :
      (∏ w : InfinitePlace K, ((√(y w) : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) *
        (∏ w : InfinitePlace K, ((√(y w) : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) =
        ∏ w : InfinitePlace K, ((y w : ℂ) ^ harmonicPlaceDeg p m w)⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ ↦ by
      rw [← mul_inv, ← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt (hy w).le]
  rw [hc'val]
  linear_combination (-Complex.I) ^ harmonicDeg p m * (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) *
    archGaussianHarmonic p m y⁻¹ ξ * hsq

end TauCeti.LFunctions
