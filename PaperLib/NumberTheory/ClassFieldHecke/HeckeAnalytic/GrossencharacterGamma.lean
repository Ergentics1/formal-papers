/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GrossencharacterTheta

import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Grössencharakter archimedean weights, characters, and Gamma integrals

Building on the harmonic Gaussians in `GrossencharacterTheta`, this file defines the archimedean
weights, characters, and Gamma factors attached to a Grössencharakter infinity type `(p, m, v)`,
and establishes uniform Gaussian domination and Hecke's archimedean Gamma integral:

1. **Archimedean weight, character, and Gamma factor** (`archWeight`, `archChar`,
   `heckeGammaFactor`), together with multiplicativity, scaling laws (`archWeight_unitScale`,
   `archWeight_unitScale_mul_archGaussianHarmonic`), continuity, nonvanishing, and
   differentiability on `{s | 0 < s.re}`.
2. **Uniform Gaussian domination and the Gamma integral**: uniform domination of
   `archWeight p m v y * archGaussianHarmonic p m y x` by
   `harmonicDomConst p m * ‖archGaussian ((1 / 2) • y) x‖`
   (`norm_archWeight_mul_archGaussianHarmonic_le`), integrability
   (`integrable_archWeight_mul_archGaussianHarmonic`), and Hecke's `archHaar K` Gamma integral
   (`integral_archWeight_mul_archGaussianHarmonic`).

## References

* E. Hecke, *Eine neue Art von Zetafunktionen und ihre Beziehungen zur Verteilung der Primzahlen*,
  Math. Z. 6 (1920), 11–51.
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §§5–8.
-/

public noncomputable section

open Complex Filter MeasureTheory Set NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  TauCeti.NumberField.mixedEmbedding TauCeti.NumberField.Units
open scoped BigOperators ComplexConjugate Pointwise Real Topology nonZeroDivisors

namespace TauCeti.LFunctions

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Archimedean weight, character, and Gamma factor -/

/-- The archimedean weight `∏ w, (y w) ^ ((d w) / 2 - i * mult w * v w / 2)` attached to
real parities `p`, complex angular frequencies `m`, and imaginary exponents `v`. -/
def archWeight
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (y : realSpace K) : ℂ :=
  ∏ w : InfinitePlace K,
    (y w : ℂ) ^ ((harmonicPlaceDeg p m w : ℂ) / 2 -
      Complex.I * (mult w : ℂ) * (v w : ℂ) / 2)

theorem archWeight_def
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (y : realSpace K) :
    archWeight p m v y =
      ∏ w : InfinitePlace K,
        (y w : ℂ) ^ ((harmonicPlaceDeg p m w : ℂ) / 2 -
          Complex.I * (mult w : ℂ) * (v w : ℂ) / 2) := (rfl)

@[simp]
theorem archWeight_zero_params (y : realSpace K) :
    archWeight (fun _ ↦ false) (fun _ ↦ (0 : ℤ)) (fun _ ↦ (0 : ℝ)) y = 1 := by
  have hd (w : InfinitePlace K) :
      harmonicPlaceDeg (fun _ ↦ false) (fun _ ↦ (0 : ℤ)) w = 0 := by
    by_cases hw : w.IsReal
    · simpa using harmonicPlaceDeg_isReal (fun _ ↦ false) (fun _ ↦ (0 : ℤ)) ⟨w, hw⟩
    · simpa using harmonicPlaceDeg_isComplex (fun _ ↦ false) (fun _ ↦ (0 : ℤ))
        ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp hw⟩
  simp [archWeight_def, hd]

theorem norm_archWeight
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) {y : realSpace K} (hy : ∀ w, 0 < y w) :
    ‖archWeight p m v y‖ =
      ∏ w : InfinitePlace K, y w ^ ((harmonicPlaceDeg p m w : ℝ) / 2) := by
  rw [archWeight_def, norm_prod]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (hy w)]
  congr 1
  simp [Complex.sub_re, Complex.div_ofNat_re, Complex.mul_re]

theorem archWeight_mul
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) {y₁ y₂ : realSpace K}
    (hy₁ : ∀ w, 0 < y₁ w) (hy₂ : ∀ w, 0 < y₂ w) :
    archWeight p m v (y₁ * y₂) = archWeight p m v y₁ * archWeight p m v y₂ := by
  rw [archWeight_def, archWeight_def, archWeight_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [Pi.mul_apply, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (hy₁ w).le (hy₂ w).le]

theorem archWeight_mul_inv_pow
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) {y : realSpace K} (hy : ∀ w, 0 < y w) :
    archWeight p m v y *
        (∏ w : InfinitePlace K, ((y w : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) =
      archWeight p m (-v) y⁻¹ := by
  rw [archWeight_def, archWeight_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  have hy0 : (y w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hy w).ne'
  rw [Pi.inv_apply, Pi.neg_apply, Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg (hy w).le,
    ← Complex.cpow_neg, ← Complex.cpow_natCast, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hy0]
  congr 1
  push_cast
  ring

theorem harmonicPlaceDeg_eq_zero_of_harmonicDeg_eq_zero
    {p : {w : InfinitePlace K // w.IsReal} → Bool}
    {m : {w : InfinitePlace K // w.IsComplex} → ℤ}
    (hdeg : harmonicDeg p m = 0) (w : InfinitePlace K) :
    harmonicPlaceDeg p m w = 0 := by
  rw [harmonicDeg_eq_sum_add_sum] at hdeg
  by_cases hw : w.IsReal
  · have h1 : (∑ v : {v : InfinitePlace K // v.IsReal}, if p v then 1 else 0) = 0 := by omega
    have hv := (Finset.sum_eq_zero_iff.mp h1) ⟨w, hw⟩ (Finset.mem_univ _)
    simpa [harmonicPlaceDeg_isReal p m ⟨w, hw⟩] using hv
  · have h2 : (∑ v : {v : InfinitePlace K // v.IsComplex}, (m v).natAbs) = 0 := by omega
    have hc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    have hv := (Finset.sum_eq_zero_iff.mp h2) ⟨w, hc⟩ (Finset.mem_univ _)
    simpa [harmonicPlaceDeg_isComplex p m ⟨w, hc⟩] using hv

theorem archWeight_surfaceScale_of_deg_zero
    {p : {w : InfinitePlace K // w.IsReal} → Bool}
    {m : {w : InfinitePlace K // w.IsComplex} → ℤ}
    {v : InfinitePlace K → ℝ} (hdeg : harmonicDeg p m = 0)
    (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {x : realSpace K} (hx : ∀ w, 0 < x w) {u : ℝ} (hu : 0 < u) :
    archWeight p m v (surfaceScale x u) = archWeight p m v x := by
  have hd (w : InfinitePlace K) : harmonicPlaceDeg p m w = 0 :=
    harmonicPlaceDeg_eq_zero_of_harmonicDeg_eq_zero hdeg w
  have hr_pos : 0 < u ^ (1 / (Module.finrank ℚ K : ℝ)) := Real.rpow_pos_of_pos hu _
  have hsc : surfaceScale x u = x * (fun _ ↦ u ^ (1 / (Module.finrank ℚ K : ℝ))) :=
    funext fun w ↦ surfaceScale_apply x u w
  rw [hsc, archWeight_mul p m v hx (fun _ ↦ hr_pos)]
  suffices h1 : archWeight p m v (fun _ ↦ u ^ (1 / (Module.finrank ℚ K : ℝ))) = 1 by
    rw [h1, mul_one]
  rw [archWeight_def]
  have hr0 : ((u ^ (1 / (Module.finrank ℚ K : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hsum_exp : (∑ w : InfinitePlace K,
      ((harmonicPlaceDeg p m w : ℂ) / 2 - Complex.I * (mult w : ℂ) * (v w : ℂ) / 2)) = 0 := by
    simp only [hd, Nat.cast_zero, zero_div, zero_sub, Finset.sum_neg_distrib, neg_eq_zero]
    have hmul : (∑ w : InfinitePlace K, Complex.I * (mult w : ℂ) * (v w : ℂ) / 2) =
        (Complex.I / 2) * ((∑ w : InfinitePlace K, (mult w : ℝ) * v w : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      push_cast; ring
    rw [hmul, hv, Complex.ofReal_zero, mul_zero]
  simp_rw [Complex.cpow_def_of_ne_zero hr0]
  rw [← Complex.exp_sum, ← Finset.mul_sum, hsum_exp, mul_zero, Complex.exp_zero]

theorem continuousAt_archWeight
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) {y : realSpace K} (hy : ∀ w, 0 < y w) :
    ContinuousAt (archWeight p m v) y := by
  unfold archWeight
  have hprod : ∀ S : Finset (InfinitePlace K),
      ContinuousAt (fun z : realSpace K ↦ ∏ w ∈ S,
        (z w : ℂ) ^ ((harmonicPlaceDeg p m w : ℂ) / 2 -
          Complex.I * (mult w : ℂ) * (v w : ℂ) / 2)) y := by
    intro S
    induction S using Finset.induction with
    | empty =>
      simp [continuousAt_const]
    | @insert w T hw ih =>
      have hfun : (fun z : realSpace K ↦ ∏ u ∈ insert w T,
          (z u : ℂ) ^ ((harmonicPlaceDeg p m u : ℂ) / 2 -
            Complex.I * (mult u : ℂ) * (v u : ℂ) / 2)) =
          fun z ↦ (z w : ℂ) ^ ((harmonicPlaceDeg p m w : ℂ) / 2 -
            Complex.I * (mult w : ℂ) * (v w : ℂ) / 2) *
          ∏ u ∈ T, (z u : ℂ) ^ ((harmonicPlaceDeg p m u : ℂ) / 2 -
            Complex.I * (mult u : ℂ) * (v u : ℂ) / 2) :=
        funext fun z ↦ Finset.prod_insert hw
      rw [hfun]
      have hre : 0 < ((y w : ℂ)).re := by simpa using hy w
      have hcont : ContinuousAt (fun z : realSpace K ↦ (z w : ℂ)) y :=
        Complex.continuous_ofReal.continuousAt.comp (continuous_apply w).continuousAt
      exact (ContinuousAt.cpow hcont continuousAt_const (Or.inl hre)).mul ih
  exact hprod Finset.univ

/-- The archimedean character `harmonicPoly p m x * ∏ w, |x_w| ^ (-d w + i * mult w * v w)` on
points of `mixedSpace K`. -/
def archChar
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (x : mixedSpace K) : ℂ :=
  harmonicPoly p m x *
    ∏ w : InfinitePlace K,
      (normAtPlace w x : ℂ) ^ (-(harmonicPlaceDeg p m w : ℂ) +
        Complex.I * (mult w : ℂ) * (v w : ℂ))

theorem archChar_def
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (x : mixedSpace K) :
    archChar p m v x =
      harmonicPoly p m x *
        ∏ w : InfinitePlace K,
          (normAtPlace w x : ℂ) ^ (-(harmonicPlaceDeg p m w : ℂ) +
            Complex.I * (mult w : ℂ) * (v w : ℂ)) := (rfl)

@[simp]
theorem archChar_zero_params (x : mixedSpace K) :
    archChar (fun _ ↦ false) (fun _ ↦ (0 : ℤ)) (fun _ ↦ (0 : ℝ)) x = 1 := by
  have hd (w : InfinitePlace K) :
      harmonicPlaceDeg (fun _ ↦ false) (fun _ ↦ (0 : ℤ)) w = 0 := by
    by_cases hw : w.IsReal
    · simpa using harmonicPlaceDeg_isReal (fun _ ↦ false) (fun _ ↦ (0 : ℤ)) ⟨w, hw⟩
    · simpa using harmonicPlaceDeg_isComplex (fun _ ↦ false) (fun _ ↦ (0 : ℤ))
        ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp hw⟩
  simp [archChar_def, hd]

theorem norm_archChar
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) {x : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0) :
    ‖archChar p m v x‖ = 1 := by
  have hpos (w : InfinitePlace K) : 0 < normAtPlace w x :=
    (normAtPlace_nonneg w x).lt_of_ne' (mixedEmbedding.norm_ne_zero_iff.mp hx w)
  rw [archChar_def, norm_mul, norm_harmonicPoly, norm_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun w _ ↦ ?_
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (hpos w)]
  have hre : (-(harmonicPlaceDeg p m w : ℂ) +
      Complex.I * (mult w : ℂ) * (v w : ℂ)).re = -(harmonicPlaceDeg p m w : ℝ) := by
    simp [Complex.add_re, Complex.mul_re]
  rw [hre, Real.rpow_neg (hpos w).le, Real.rpow_natCast,
    mul_inv_cancel₀ (pow_ne_zero _ (hpos w).ne')]

theorem archChar_mul
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (x y : mixedSpace K) :
    archChar p m v (x * y) = archChar p m v x * archChar p m v y := by
  have hpx (w : InfinitePlace K) : 0 ≤ normAtPlace w x := normAtPlace_nonneg w x
  have hpy (w : InfinitePlace K) : 0 ≤ normAtPlace w y := normAtPlace_nonneg w y
  rw [archChar_def, archChar_def, archChar_def, harmonicPoly_mul]
  have hprod : (∏ w : InfinitePlace K,
      (normAtPlace w (x * y) : ℂ) ^ (-(harmonicPlaceDeg p m w : ℂ) +
        Complex.I * (mult w : ℂ) * (v w : ℂ))) =
      (∏ w : InfinitePlace K, (normAtPlace w x : ℂ) ^ (-(harmonicPlaceDeg p m w : ℂ) +
        Complex.I * (mult w : ℂ) * (v w : ℂ))) *
      (∏ w : InfinitePlace K, (normAtPlace w y : ℂ) ^ (-(harmonicPlaceDeg p m w : ℂ) +
        Complex.I * (mult w : ℂ) * (v w : ℂ))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [map_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (hpx w) (hpy w)]
  rw [hprod]
  ring

theorem archWeight_unitScale
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (u : (𝓞 K)ˣ) {y : realSpace K} (hy : ∀ w, 0 < y w) :
    archWeight p m v (unitScale u y) =
      (∏ w : InfinitePlace K,
        (normAtPlace w (mixedEmbedding K (u : K)) : ℂ) ^
          ((harmonicPlaceDeg p m w : ℂ) - Complex.I * (mult w : ℂ) * (v w : ℂ))) *
        archWeight p m v y := by
  have hu_pos (w : InfinitePlace K) : 0 < normAtPlace w (mixedEmbedding K (u : K)) := by
    rw [normAtPlace_apply]
    exact AbsoluteValue.pos _ (Units.ne_zero (Units.map (algebraMap (𝓞 K) K).toMonoidHom u))
  have hus : unitScale u y = (fun w ↦ normAtPlace w (mixedEmbedding K (u : K)) ^ 2) * y :=
    funext fun w ↦ by rw [unitScale_apply, Pi.mul_apply, normAtPlace_apply]
  rw [hus, archWeight_mul p m v (fun w ↦ sq_pos_of_pos (hu_pos w)) hy, archWeight_def]
  congr 1
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [Complex.ofReal_pow, ofReal_pow_cpow (hu_pos w).le]
  congr 1
  ring

theorem archWeight_unitScale_mul_archGaussianHarmonic
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (u : (𝓞 K)ˣ) {y : realSpace K} (hy : ∀ w, 0 < y w)
    (x : mixedSpace K) :
    archWeight p m v (unitScale u y) * archGaussianHarmonic p m (unitScale u y) x =
      (archChar p m v (mixedEmbedding K (u : K)))⁻¹ *
        (archWeight p m v y * archGaussianHarmonic p m y (u • x)) := by
  have hu_norm : mixedEmbedding.norm (mixedEmbedding K (u : K)) ≠ 0 := by
    rw [mixedEmbedding.norm_unit]; exact one_ne_zero
  have hchar_ne : archChar p m v (mixedEmbedding K (u : K)) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_archChar p m v hu_norm]; exact one_ne_zero
  have hu_pos (w : InfinitePlace K) : 0 < normAtPlace w (mixedEmbedding K (u : K)) :=
    (normAtPlace_nonneg w _).lt_of_ne' (mixedEmbedding.norm_ne_zero_iff.mp hu_norm w)
  have hprod_cancel :
      (∏ w : InfinitePlace K,
        (normAtPlace w (mixedEmbedding K (u : K)) : ℂ) ^
          ((harmonicPlaceDeg p m w : ℂ) - Complex.I * (mult w : ℂ) * (v w : ℂ))) *
      (∏ w : InfinitePlace K,
        (normAtPlace w (mixedEmbedding K (u : K)) : ℂ) ^
          (-(harmonicPlaceDeg p m w : ℂ) + Complex.I * (mult w : ℂ) * (v w : ℂ))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun w _ ↦ ?_
    have hw0 : (normAtPlace w (mixedEmbedding K (u : K)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hu_pos w).ne'
    rw [← Complex.cpow_add _ _ hw0, show
      ((harmonicPlaceDeg p m w : ℂ) - Complex.I * (mult w : ℂ) * (v w : ℂ)) +
        (-(harmonicPlaceDeg p m w : ℂ) + Complex.I * (mult w : ℂ) * (v w : ℂ)) = 0 by ring,
      Complex.cpow_zero]
  apply mul_left_cancel₀ hchar_ne
  conv_rhs => rw [← mul_assoc, mul_inv_cancel₀ hchar_ne, one_mul]
  rw [archWeight_unitScale p m v u hy, archGaussianHarmonic_apply, archGaussianHarmonic_apply,
    ← archGaussian_unit_smul u y x, unitSMul_smul, harmonicPoly_mul, archChar_def]
  linear_combination harmonicPoly p m (mixedEmbedding K (u : K)) * harmonicPoly p m x *
    archGaussian y (u • x) * archWeight p m v y * hprod_cancel

/-- The completed Gamma factor `∏ w, Γ_ℝ(mult w * (s - i * v w) + harmonicPlaceDeg p m w)`
for a Grössencharakter with infinity parameters `(p, m, v)`. -/
def heckeGammaFactor
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (s : ℂ) : ℂ :=
  ∏ w : InfinitePlace K,
    Gammaℝ ((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) + (harmonicPlaceDeg p m w : ℂ))

theorem heckeGammaFactor_def
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (s : ℂ) :
    heckeGammaFactor p m v s =
      ∏ w : InfinitePlace K,
        Gammaℝ ((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) + (harmonicPlaceDeg p m w : ℂ)) := (rfl)

theorem heckeGammaFactor_ne_zero_of_re_pos
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) {s : ℂ} (hs : 0 < s.re) :
    heckeGammaFactor p m v s ≠ 0 := by
  rw [heckeGammaFactor_def, Finset.prod_ne_zero_iff]
  intro w _
  have hre : 0 < ((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) +
      (harmonicPlaceDeg p m w : ℂ)).re := by
    have h1 : ((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) +
        (harmonicPlaceDeg p m w : ℂ)).re = (mult w : ℝ) * s.re + (harmonicPlaceDeg p m w : ℝ) := by
      simp [Complex.mul_re, Complex.sub_re]
    rw [h1]
    have hm : (0 : ℝ) < (mult w : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mult_ne_zero (w := w)))
    positivity
  exact Complex.Gammaℝ_ne_zero_of_re_pos hre

theorem differentiableAt_heckeGammaFactor_of_re_pos
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (heckeGammaFactor p m v) s := by
  unfold heckeGammaFactor
  have hprod : ∀ S : Finset (InfinitePlace K),
      DifferentiableAt ℂ (fun z : ℂ ↦ ∏ w ∈ S,
        Gammaℝ ((mult w : ℂ) * (z - Complex.I * (v w : ℂ)) + (harmonicPlaceDeg p m w : ℂ))) s := by
    intro S
    induction S using Finset.induction with
    | empty =>
      simp
    | @insert w T hw ih =>
      have hfun : (fun z : ℂ ↦ ∏ u ∈ insert w T,
          Gammaℝ ((mult u : ℂ) * (z - Complex.I * (v u : ℂ)) + (harmonicPlaceDeg p m u : ℂ))) =
          fun z ↦ Gammaℝ ((mult w : ℂ) * (z - Complex.I * (v w : ℂ)) +
            (harmonicPlaceDeg p m w : ℂ)) * ∏ u ∈ T,
            Gammaℝ ((mult u : ℂ) * (z - Complex.I * (v u : ℂ)) + (harmonicPlaceDeg p m u : ℂ)) :=
        funext fun z ↦ Finset.prod_insert hw
      rw [hfun]
      have hre : 0 < ((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) +
          (harmonicPlaceDeg p m w : ℂ)).re := by
        have h1 : ((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) +
            (harmonicPlaceDeg p m w : ℂ)).re =
            (mult w : ℝ) * s.re + (harmonicPlaceDeg p m w : ℝ) := by
          simp [Complex.mul_re, Complex.sub_re]
        rw [h1]
        have hm : (0 : ℝ) < (mult w : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mult_ne_zero (w := w)))
        positivity
      have hlin : DifferentiableAt ℂ
          (fun z : ℂ ↦ (mult w : ℂ) * (z - Complex.I * (v w : ℂ)) +
            (harmonicPlaceDeg p m w : ℂ)) s :=
        ((differentiableAt_id.sub (differentiableAt_const _)).const_mul _).add
          (differentiableAt_const _)
      have hG : DifferentiableAt ℂ Gammaℝ ((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) +
          (harmonicPlaceDeg p m w : ℂ)) := by
        have hdef : Gammaℝ = fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) :=
          funext Gammaℝ_def
        rw [hdef]
        have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2))
            ((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) + (harmonicPlaceDeg p m w : ℂ)) :=
          (differentiableAt_id.neg.div_const 2).const_cpow
            (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
        have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (z / 2))
            ((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) + (harmonicPlaceDeg p m w : ℂ)) :=
          (Complex.differentiableAt_Gamma _ (fun k hk ↦ by
            have hre' := congrArg Complex.re hk
            simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.natCast_re] at hre'
            linarith [Nat.cast_nonneg (α := ℝ) k])).comp _ (differentiableAt_id.div_const 2)
        exact h1.fun_mul h2
      have hw_diff : DifferentiableAt ℂ (fun z ↦ Gammaℝ ((mult w : ℂ) *
          (z - Complex.I * (v w : ℂ)) + (harmonicPlaceDeg p m w : ℂ))) s :=
        DifferentiableAt.comp (g := Gammaℝ) s hG hlin
      exact hw_diff.fun_mul ih
  exact hprod Finset.univ

/-! ### 2. Uniform Gaussian domination and the Gamma integral -/

private theorem rpow_mul_exp_neg_le_half (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    r ^ d * Real.exp (-(Real.pi * r ^ 2)) ≤
      √((d.factorial : ℝ) * Real.pi⁻¹ ^ d) * Real.exp (-(Real.pi * (r ^ 2 / 2))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : (Real.pi * r ^ 2) ^ d / (d.factorial : ℝ) ≤ Real.exp (Real.pi * r ^ 2) :=
    Real.pow_div_factorial_le_exp (Real.pi * r ^ 2) (by positivity) d
  have h2 : (r ^ d) ^ 2 ≤ (d.factorial : ℝ) * Real.pi⁻¹ ^ d * Real.exp (Real.pi * r ^ 2) := by
    have hpow : (Real.pi * r ^ 2) ^ d = Real.pi ^ d * (r ^ d) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm 2 d, pow_mul]
    have hfac : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    have hmul := (div_le_iff₀ hfac).mp h1
    rw [hpow] at hmul
    have hpi_d : (0 : ℝ) < Real.pi ^ d := pow_pos hpi d
    calc (r ^ d) ^ 2 = Real.pi⁻¹ ^ d * (Real.pi ^ d * (r ^ d) ^ 2) := by
            rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hpi.ne', one_pow, one_mul]
      _ ≤ Real.pi⁻¹ ^ d * (Real.exp (Real.pi * r ^ 2) * (d.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (d.factorial : ℝ) * Real.pi⁻¹ ^ d * Real.exp (Real.pi * r ^ 2) := by ring
  have hsqrt : r ^ d ≤ √((d.factorial : ℝ) * Real.pi⁻¹ ^ d) * Real.exp (Real.pi * r ^ 2 / 2) := by
    have hsq := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_sq (pow_nonneg hr d), Real.sqrt_mul (by positivity),
      ← Real.exp_half (Real.pi * r ^ 2)] at hsq
    exact hsq
  calc r ^ d * Real.exp (-(Real.pi * r ^ 2))
      ≤ √((d.factorial : ℝ) * Real.pi⁻¹ ^ d) * Real.exp (Real.pi * r ^ 2 / 2) *
          Real.exp (-(Real.pi * r ^ 2)) :=
        mul_le_mul_of_nonneg_right hsqrt (Real.exp_pos _).le
    _ = √((d.factorial : ℝ) * Real.pi⁻¹ ^ d) * Real.exp (-(Real.pi * (r ^ 2 / 2))) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The explicit domination constant bounding `‖archWeight p m v y * archGaussianHarmonic p m y x‖`
by a multiple of `‖archGaussian ((1 / 2) • y) x‖`. -/
def harmonicDomConst
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) : ℝ :=
  ∏ w : InfinitePlace K,
    √(((harmonicPlaceDeg p m w).factorial : ℝ) * Real.pi⁻¹ ^ harmonicPlaceDeg p m w)

theorem harmonicDomConst_pos
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) :
    0 < harmonicDomConst p m := by
  unfold harmonicDomConst
  refine Finset.prod_pos fun w _ ↦ Real.sqrt_pos.mpr ?_
  have hfac : (0 : ℝ) < ((harmonicPlaceDeg p m w).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpi : (0 : ℝ) < Real.pi⁻¹ ^ harmonicPlaceDeg p m w :=
    pow_pos (inv_pos.mpr Real.pi_pos) _
  exact mul_pos hfac hpi

/-- **Uniform Gaussian domination**: uniformly for all positive `y : realSpace K` and all
`x : mixedSpace K`, `‖archWeight p m v y * archGaussianHarmonic p m y x‖` is bounded by
`harmonicDomConst p m * ‖archGaussian ((1 / 2) • y) x‖`. -/
theorem norm_archWeight_mul_archGaussianHarmonic_le
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) {y : realSpace K} (hy : ∀ w, 0 < y w) (x : mixedSpace K) :
    ‖archWeight p m v y * archGaussianHarmonic p m y x‖ ≤
      harmonicDomConst p m * ‖archGaussian ((1 / 2 : ℝ) • y) x‖ := by
  rw [archGaussianHarmonic_apply, norm_mul, norm_mul, norm_archWeight p m v hy,
    norm_harmonicPoly p m x, archGaussian_apply, archGaussian_apply, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.exp_pos _)]
  have hexp1 : Real.exp (-Real.pi * ∑ w : InfinitePlace K, y w * normAtPlace w x ^ 2) =
      ∏ w : InfinitePlace K, Real.exp (-(Real.pi * (y w * normAtPlace w x ^ 2))) := by
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun w _ ↦ by congr 1; ring
  have hexp2 : Real.exp (-Real.pi * ∑ w : InfinitePlace K,
      ((1 / 2 : ℝ) • y) w * normAtPlace w x ^ 2) =
      ∏ w : InfinitePlace K,
        Real.exp (-(Real.pi * (((1 / 2 : ℝ) • y) w * normAtPlace w x ^ 2))) := by
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun w _ ↦ by congr 1; ring
  have hmul_lhs :
      (∏ w : InfinitePlace K, y w ^ ((harmonicPlaceDeg p m w : ℝ) / 2)) *
        ((∏ w : InfinitePlace K, normAtPlace w x ^ harmonicPlaceDeg p m w) *
          ∏ w : InfinitePlace K, Real.exp (-(Real.pi * (y w * normAtPlace w x ^ 2)))) =
        ∏ w : InfinitePlace K,
          (√(y w) * normAtPlace w x) ^ harmonicPlaceDeg p m w *
            Real.exp (-(Real.pi * (√(y w) * normAtPlace w x) ^ 2)) := by
    rw [← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    have hsq : (√(y w) * normAtPlace w x) ^ 2 = y w * normAtPlace w x ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hy w).le]
    have hpow : (√(y w) * normAtPlace w x) ^ harmonicPlaceDeg p m w =
        y w ^ ((harmonicPlaceDeg p m w : ℝ) / 2) *
          normAtPlace w x ^ harmonicPlaceDeg p m w := by
      rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (y w ^ (1 / 2 : ℝ)),
        ← Real.rpow_mul (hy w).le, one_div_mul_eq_div]
    rw [hsq, hpow]
  have hmul_rhs :
      harmonicDomConst p m *
        ∏ w : InfinitePlace K,
          Real.exp (-(Real.pi * (((1 / 2 : ℝ) • y) w * normAtPlace w x ^ 2))) =
        ∏ w : InfinitePlace K,
          √(((harmonicPlaceDeg p m w).factorial : ℝ) * Real.pi⁻¹ ^ harmonicPlaceDeg p m w) *
            Real.exp (-(Real.pi * ((√(y w) * normAtPlace w x) ^ 2 / 2))) := by
    rw [harmonicDomConst, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt (hy w).le]
    congr 2
    ring
  rw [hexp1, hexp2, hmul_lhs, hmul_rhs]
  have hprod_le : ∀ S : Finset (InfinitePlace K),
      (∏ w ∈ S, (√(y w) * normAtPlace w x) ^ harmonicPlaceDeg p m w *
        Real.exp (-(Real.pi * (√(y w) * normAtPlace w x) ^ 2))) ≤
      ∏ w ∈ S, √(((harmonicPlaceDeg p m w).factorial : ℝ) *
        Real.pi⁻¹ ^ harmonicPlaceDeg p m w) *
        Real.exp (-(Real.pi * ((√(y w) * normAtPlace w x) ^ 2 / 2))) := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | @insert w T hw ih =>
      rw [Finset.prod_insert hw, Finset.prod_insert hw]
      exact mul_le_mul
        (rpow_mul_exp_neg_le_half (harmonicPlaceDeg p m w)
          (mul_nonneg (Real.sqrt_nonneg _) (normAtPlace_nonneg w x)))
        ih (Finset.prod_nonneg fun v _ ↦ mul_nonneg (pow_nonneg
          (mul_nonneg (Real.sqrt_nonneg _) (normAtPlace_nonneg v x)) _) (Real.exp_pos _).le)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
  exact hprod_le Finset.univ

private theorem re_place_exp_pos {m : ℕ} (hm : m ≠ 0) (d : ℕ) (vw : ℝ) {s : ℂ} (hs : 0 < s.re) :
    0 < (((m : ℂ) * (s - Complex.I * (vw : ℂ)) + (d : ℂ)) / 2).re := by
  have h1 : (((m : ℂ) * (s - Complex.I * (vw : ℂ)) + (d : ℂ)) / 2).re =
      ((m : ℝ) * s.re + (d : ℝ)) / 2 := by
    simp [Complex.div_ofNat_re, Complex.mul_re, Complex.sub_re]
  rw [h1]
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  positivity

private theorem integrable_place_multHaar {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : m ≠ 0) (d : ℕ)
    (vw : ℝ) {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun t : ℝ ↦
      (t : ℂ) ^ (((m : ℂ) * (s - Complex.I * (vw : ℂ)) + (d : ℂ)) / 2) *
        (Real.exp (-(Real.pi * a ^ 2 * t)) : ℂ)) multHaar := by
  simpa only [smul_eq_mul] using integrable_multHaar_cpow_smul_iff.mpr
    (mellinConvergent_exp_neg_mul (by positivity) (re_place_exp_pos hm d vw hs))

private theorem integral_place_multHaar {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : m ≠ 0) (d : ℕ)
    (vw : ℝ) {s : ℂ} (hs : 0 < s.re) :
    ∫ t, (t : ℂ) ^ (((m : ℂ) * (s - Complex.I * (vw : ℂ)) + (d : ℂ)) / 2) *
        (Real.exp (-(Real.pi * a ^ 2 * t)) : ℂ) ∂multHaar =
      Gammaℝ ((m : ℂ) * (s - Complex.I * (vw : ℂ)) + (d : ℂ)) *
        (a : ℂ) ^ (-(d : ℂ) + Complex.I * (m : ℂ) * (vw : ℂ)) * (a : ℂ) ^ ((m : ℂ) * -s) := by
  set α : ℂ := ((m : ℂ) * (s - Complex.I * (vw : ℂ)) + (d : ℂ)) / 2
  have hα : 0 < α.re := re_place_exp_pos hm d vw hs
  have hc : 0 < Real.pi * a ^ 2 := by positivity
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hpow : ((Real.pi * a ^ 2 : ℝ) : ℂ) ^ (-α) =
      (Real.pi : ℂ) ^ (-(2 * α) / 2) *
        (a : ℂ) ^ (-(d : ℂ) + Complex.I * (m : ℂ) * (vw : ℂ)) * (a : ℂ) ^ ((m : ℂ) * -s) := by
    rw [Complex.ofReal_mul, ofReal_mul_cpow Real.pi_pos.le, Complex.ofReal_pow,
      ofReal_pow_cpow ha.le, mul_assoc, ← Complex.cpow_add _ _ ha0]
    congr 1
    · congr 1; ring
    · congr 1; dsimp only [α]; ring
  have h := integral_multHaar_cpow_smul (fun t : ℝ ↦ (Real.exp (-(Real.pi * a ^ 2 * t)) : ℂ)) α
  simp only [smul_eq_mul, mellin, Complex.ofReal_exp, Complex.ofReal_neg,
    Complex.ofReal_mul (Real.pi * a ^ 2)] at h ⊢
  rw [h, integral_cpow_mul_exp_neg_mul_Ioi hα hc, one_div,
    Complex.inv_cpow_ofReal_nonneg hc.le, ← Complex.cpow_neg, hpow, Gammaℝ_def]
  have h2α : 2 * α = (m : ℂ) * (s - Complex.I * (vw : ℂ)) + (d : ℂ) := by
    dsimp only [α]; ring
  rw [h2α]
  have hdiv : ((m : ℂ) * (s - Complex.I * (vw : ℂ)) + (d : ℂ)) / 2 = α := rfl
  rw [hdiv]
  ring

private theorem integrand_eq_prod
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) {y : realSpace K} (hy : ∀ w, 0 < y w)
    (x : mixedSpace K) (s : ℂ) :
    archWeight p m v y * archGaussianHarmonic p m y x * (archNorm y : ℂ) ^ (s / 2) =
      harmonicPoly p m x *
        ∏ w : InfinitePlace K,
          (y w : ℂ) ^ (((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) +
              (harmonicPlaceDeg p m w : ℂ)) / 2) *
            (Real.exp (-(Real.pi * normAtPlace w x ^ 2 * y w)) : ℂ) := by
  rw [archGaussianHarmonic_apply, archWeight_def, archGaussian_apply, archNorm_apply,
    ofReal_prod_cpow _ (fun w _ ↦ pow_nonneg (hy w).le _)]
  have hexp : (Real.exp (-Real.pi * ∑ w : InfinitePlace K, y w * normAtPlace w x ^ 2) : ℂ) =
      ∏ w : InfinitePlace K, (Real.exp (-(Real.pi * normAtPlace w x ^ 2 * y w)) : ℂ) := by
    rw [Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun w _ ↦ by congr 2; ring
  have hnorm_prod : (∏ w : InfinitePlace K, ((y w ^ mult w : ℝ) : ℂ) ^ (s / 2)) =
      ∏ w : InfinitePlace K, (y w : ℂ) ^ ((mult w : ℂ) * (s / 2)) :=
    Finset.prod_congr rfl fun w _ ↦ by rw [Complex.ofReal_pow, ofReal_pow_cpow (hy w).le]
  rw [hexp, hnorm_prod]
  calc
    (∏ w, (y w : ℂ) ^ ((harmonicPlaceDeg p m w : ℂ) / 2 -
        Complex.I * (mult w : ℂ) * (v w : ℂ) / 2)) *
      (harmonicPoly p m x * ∏ w, (Real.exp (-(Real.pi * normAtPlace w x ^ 2 * y w)) : ℂ)) *
      (∏ w, (y w : ℂ) ^ ((mult w : ℂ) * (s / 2)))
      = harmonicPoly p m x *
          (((∏ w, (y w : ℂ) ^ ((harmonicPlaceDeg p m w : ℂ) / 2 -
              Complex.I * (mult w : ℂ) * (v w : ℂ) / 2)) *
            (∏ w, (y w : ℂ) ^ ((mult w : ℂ) * (s / 2)))) *
            (∏ w, (Real.exp (-(Real.pi * normAtPlace w x ^ 2 * y w)) : ℂ))) := by ring
    _ = harmonicPoly p m x *
          ∏ w, (y w : ℂ) ^ (((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) +
              (harmonicPlaceDeg p m w : ℂ)) / 2) *
            (Real.exp (-(Real.pi * normAtPlace w x ^ 2 * y w)) : ℂ) := by
        congr 1
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun w _ ↦ ?_
        have hy0 : (y w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hy w).ne'
        rw [← Complex.cpow_add _ _ hy0]
        congr 2
        ring

/-- Integrability of the weighted harmonic Gaussian against `N(y)^(s/2)` over `archHaar K`. -/
theorem integrable_archWeight_mul_archGaussianHarmonic
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) {x : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0)
    {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun y ↦ archWeight p m v y * archGaussianHarmonic p m y x *
      (archNorm y : ℂ) ^ (s / 2)) (archHaar K) := by
  have ha (w : InfinitePlace K) : 0 < normAtPlace w x :=
    (normAtPlace_nonneg w x).lt_of_ne' (mixedEmbedding.norm_ne_zero_iff.mp hx w)
  have hint := (Integrable.fintype_prod (μ := fun _ : InfinitePlace K ↦ multHaar)
    fun w ↦ integrable_place_multHaar (ha w) (mult_ne_zero (w := w))
      (harmonicPlaceDeg p m w) (v w) hs).const_mul (harmonicPoly p m x)
  rw [← archHaar_def] at hint
  refine hint.congr ?_
  filter_upwards [ae_archHaar_pos] with y hy
  exact (integrand_eq_prod p m v hy x s).symm

/-- **Hecke's archimedean Gamma integral** for a general Grössencharakter infinity type. -/
theorem integral_archWeight_mul_archGaussianHarmonic
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) {x : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0)
    {s : ℂ} (hs : 0 < s.re) :
    ∫ y, archWeight p m v y * archGaussianHarmonic p m y x *
        (archNorm y : ℂ) ^ (s / 2) ∂archHaar K =
      heckeGammaFactor p m v s * archChar p m v x * (mixedEmbedding.norm x : ℂ) ^ (-s) := by
  have ha (w : InfinitePlace K) : 0 < normAtPlace w x :=
    (normAtPlace_nonneg w x).lt_of_ne' (mixedEmbedding.norm_ne_zero_iff.mp hx w)
  calc
    ∫ y, archWeight p m v y * archGaussianHarmonic p m y x *
        (archNorm y : ℂ) ^ (s / 2) ∂archHaar K
      = ∫ y, harmonicPoly p m x *
          ∏ w : InfinitePlace K,
            (y w : ℂ) ^ (((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) +
                (harmonicPlaceDeg p m w : ℂ)) / 2) *
              (Real.exp (-(Real.pi * normAtPlace w x ^ 2 * y w)) : ℂ) ∂archHaar K := by
        refine integral_congr_ae ?_
        filter_upwards [ae_archHaar_pos] with y hy
        exact integrand_eq_prod p m v hy x s
    _ = harmonicPoly p m x *
          ∏ w : InfinitePlace K,
            ∫ t, (t : ℂ) ^ (((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) +
                (harmonicPlaceDeg p m w : ℂ)) / 2) *
              (Real.exp (-(Real.pi * normAtPlace w x ^ 2 * t)) : ℂ) ∂multHaar := by
        rw [integral_const_mul, archHaar_def]
        congr 1
        exact integral_fintype_prod_eq_prod (fun w (t : ℝ) ↦
          (t : ℂ) ^ (((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) +
              (harmonicPlaceDeg p m w : ℂ)) / 2) *
            (Real.exp (-(Real.pi * normAtPlace w x ^ 2 * t)) : ℂ))
    _ = harmonicPoly p m x *
          ∏ w : InfinitePlace K,
            (Gammaℝ ((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) + (harmonicPlaceDeg p m w : ℂ)) *
              (normAtPlace w x : ℂ) ^ (-(harmonicPlaceDeg p m w : ℂ) +
                Complex.I * (mult w : ℂ) * (v w : ℂ)) *
              (normAtPlace w x : ℂ) ^ ((mult w : ℂ) * -s)) := by
        congr 1
        exact Finset.prod_congr rfl fun w _ ↦
          integral_place_multHaar (ha w) (mult_ne_zero (w := w)) (harmonicPlaceDeg p m w) (v w) hs
    _ = heckeGammaFactor p m v s * archChar p m v x * (mixedEmbedding.norm x : ℂ) ^ (-s) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, heckeGammaFactor_def, archChar_def,
          mixedEmbedding.norm_apply,
          ofReal_prod_cpow _ (fun w _ ↦ pow_nonneg (ha w).le _)]
        have hnorm : (∏ w : InfinitePlace K, ((normAtPlace w x ^ mult w : ℝ) : ℂ) ^ (-s)) =
            ∏ w : InfinitePlace K, (normAtPlace w x : ℂ) ^ ((mult w : ℂ) * -s) :=
          Finset.prod_congr rfl fun w _ ↦ by
            rw [Complex.ofReal_pow, ofReal_pow_cpow (ha w).le]
        rw [hnorm]
        ring


end TauCeti.LFunctions
