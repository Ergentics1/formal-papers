/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_2_2.AdelicSchwartz
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.PoissonSummation

import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.ZLattice
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MulVolume
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual

/-!
# Global Adelic Poisson Summation and the Adelic Theta Function

This module establishes the global adelic Poisson summation formula and defines the global adelic
theta function $\Phi_K(f)$ for a number field `K` and any global adelic Schwartz–Bruhat function
`f : AdelicSchwartz K`:

1. **Global adelic Poisson summation** (`tsum_adelicSchwartz_mul_eq_inv_norm_mul_tsum_fourier`):
   $$\sum_{q \in K} f(g \cdot q) = |g|_K^{-1} \sum_{q \in K} \hat{f}(g^{-1} \cdot q)$$
   for every `f : AdelicSchwartz K` and every idele `g : IdeleGroup (𝓞 K) K`, proved
   unconditionally under standard Lean axioms by transporting `TauCeti`'s mixed-space Poisson
   summation along `euclidean.toMixed K`, `traceToEuclidean K`, and strong approximation.
2. **Global adelic theta function** (`adelicTheta K f g = ∑' q : Kˣ, f (g * q)`):
   - $K^\times$-invariance (`adelicTheta_mul_unitEmbedding`) and canonical descent to
     `adelicThetaClass K f : IdeleClassGroup (𝓞 K) K → ℂ`.
   - **Global theta inversion formula** (`adelicTheta_inversion`, `adelicThetaClass_inversion`):
     $$\Phi_K(f)(g) + f(0) = |g|_K^{-1}\bigl(\Phi_K(\hat{f})(g^{-1}) + \hat{f}(0)\bigr).$$

## Main declarations

- `NumberField.IdelicZeta.summable_norm_adelicSchwartz_mul`: absolute summability of
  `q ↦ f (g * q)` over `K`.
- `NumberField.IdelicZeta.tsum_adelicSchwartz_mul_eq_inv_norm_mul_tsum_fourier`: global adelic
  Poisson summation formula.
- `NumberField.IdelicZeta.adelicTheta`, `NumberField.IdelicZeta.adelicThetaClass`,
  `NumberField.IdelicZeta.adelicTheta_inversion`,
  `NumberField.IdelicZeta.adelicThetaClass_inversion`: global adelic theta function $\Phi_K(f)$
  on $\mathrm{GL}_1(\mathbb{A}_K)$ and $C_K$, and its inversion identity.
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding Set TauCeti TauCeti.GlobalNumberFields
  TauCeti.NumberField.mixedEmbedding Topology
open scoped BigOperators ComplexConjugate ENNReal FourierTransform NNReal NumberField
  Pointwise Real SchwartzMap nonZeroDivisors

namespace NumberField.IdelicZeta

attribute [local instance 10] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Modulation and Translation on Schwartz Spaces -/

section SchwartzShiftMod

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Translating and modulating a Schwartz function on an inner-product space `E`:
`x ↦ exp(2πi ⟪x, w⟫) * φ(v + x)`. -/
private def shiftModEuc (v w : E) (φ : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  let hshift_temp : Function.HasTemperateGrowth (fun x : E ↦ v + x) :=
    (Function.HasTemperateGrowth.const v).add (ContinuousLinearMap.id ℝ E).hasTemperateGrowth
  let hshift_bound : ∃ k C, ∀ x : E, ‖x‖ ≤ C * (1 + ‖v + x‖) ^ k :=
    ⟨1, 1 + ‖v‖, fun x ↦ by
      have h1 : ‖x‖ ≤ ‖v‖ + ‖v + x‖ := by
        have hx : x = (v + x) - v := by abel
        conv_lhs => rw [hx]
        linarith [norm_sub_le (v + x) v]
      nlinarith [norm_nonneg v, norm_nonneg (v + x)]⟩
  let φ₁ : 𝓢(E, ℂ) := SchwartzMap.compCLM ℂ hshift_temp hshift_bound φ
  let L : E →L[ℝ] ℝ := (2 * Real.pi : ℝ) • (innerSL ℝ w)
  SchwartzMap.smulLeftCLM ℂ (fun x : E ↦ Complex.exp ((L x : ℂ) * Complex.I)) φ₁

private theorem shiftModEuc_apply (v w : E) (φ : 𝓢(E, ℂ)) (x : E) :
    shiftModEuc v w φ x =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (inner ℝ x w : ℂ)) * φ (v + x) := by
  let L : E →L[ℝ] ℝ := (2 * Real.pi : ℝ) • (innerSL ℝ w)
  have htemp : Function.HasTemperateGrowth (fun y : E ↦ Complex.exp ((L y : ℂ) * Complex.I)) :=
    Complex.hasTemperateGrowth_exp_mul_I.comp L.hasTemperateGrowth
  unfold shiftModEuc
  rw [SchwartzMap.smulLeftCLM_apply_apply htemp, smul_eq_mul, SchwartzMap.compCLM_apply]
  congr 1; congr 1
  simp only [L, _root_.smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_comm w x]
  push_cast; ring

end SchwartzShiftMod

/-- Translating and modulating a Schwartz function on `mixedSpace K`:
`x ↦ exp(2πi mixedInner K x w) * φ(v + x)`, constructed via `euclidean.toMixed K`. -/
private def shiftModMixed (v w : mixedSpace K) (φ : 𝓢(mixedSpace K, ℂ)) :
    𝓢(mixedSpace K, ℂ) :=
  let e := euclidean.toMixed K
  let φ_euc : 𝓢(euclidean.mixedSpace K, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e φ
  let ψ_euc : 𝓢(euclidean.mixedSpace K, ℂ) :=
    shiftModEuc (e.symm v) (e.symm w) φ_euc
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm ψ_euc

private theorem shiftModMixed_apply (v w : mixedSpace K) (φ : 𝓢(mixedSpace K, ℂ))
    (x : mixedSpace K) :
    shiftModMixed v w φ x =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (mixedInner K x w : ℂ)) * φ (v + x) := by
  classical
  unfold shiftModMixed
  simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    shiftModEuc_apply, map_add, ContinuousLinearEquiv.apply_symm_apply]
  rw [← mixedInner_toMixed, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-! ### 2. Global Adelic Poisson Summation -/

/-- Absolute summability of `q ↦ e.eval (g * algebraMap K 𝔸_K q)` over `K` for any
`AdelicBasisElem K` and idele `g`. -/
theorem summable_norm_basisElem_mul (e : AdelicBasisElem K) (g : IdeleGroup (𝓞 K) K) :
    Summable fun q : K ↦
      ‖e.eval ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q)‖ := by
  classical
  set gf := IdeleGroup.toFiniteIdele (𝓞 K) K g
  set b' : (FiniteAdeleRing (𝓞 K) K)ˣ := gf⁻¹ * e.finScale
  set a' : FiniteAdeleRing (𝓞 K) K := (gf⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 * e.finCenter
  obtain ⟨q₀, hq₀⟩ := exists_sub_algebraMap_mem_mul_integralAdeles b' a'
  set I : (FractionalIdeal (𝓞 K)⁰ K)ˣ := FiniteAdeleRing.toFractionalIdeal b'
  set L : Submodule ℤ (mixedSpace K) := mixedEmbedding.idealLattice K I
  have hmem_iff : ∀ q : K,
      ((e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
        (((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q).2 - e.finCenter)) ∈
          FiniteAdeleRing.integralAdeles (𝓞 K) K ↔
        q - q₀ ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := fun q ↦ by
    have h2 : ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q).2 =
        (gf : FiniteAdeleRing (𝓞 K) K) * algebraMap K (FiniteAdeleRing (𝓞 K) K) q := by
      rw [IdeleGroup.coe_toFiniteIdele]; rfl
    have hdiff : ((b'⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
        algebraMap K (FiniteAdeleRing (𝓞 K) K) (q - q₀)) =
        ((e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
          (((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q).2 - e.finCenter)) +
        ((b'⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
          (a' - algebraMap K (FiniteAdeleRing (𝓞 K) K) q₀)) := by
      have hb'inv : (b'⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 =
          (e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 * (gf : FiniteAdeleRing (𝓞 K) K) := by
        simp only [b', mul_inv_rev, inv_inv, Units.val_mul]
      have hcancel : (gf : FiniteAdeleRing (𝓞 K) K) *
          (gf⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [map_sub, h2, hb'inv]
      dsimp only [a']
      calc (e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 * (gf : FiniteAdeleRing (𝓞 K) K) *
              (algebraMap K (FiniteAdeleRing (𝓞 K) K) q -
                algebraMap K (FiniteAdeleRing (𝓞 K) K) q₀)
          = (e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
              ((gf : FiniteAdeleRing (𝓞 K) K) * algebraMap K (FiniteAdeleRing (𝓞 K) K) q -
                e.finCenter) +
            ((e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
              (((gf : FiniteAdeleRing (𝓞 K) K) * (gf⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1) *
                e.finCenter) -
            (e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 * (gf : FiniteAdeleRing (𝓞 K) K) *
              algebraMap K (FiniteAdeleRing (𝓞 K) K) q₀) := by rw [hcancel, one_mul]; ring
        _ = _ := by ring
    rw [← algebraMap_mem_mul_integralAdeles_iff b' (q - q₀), hdiff]
    exact ⟨fun h ↦ add_mem h hq₀, fun h ↦ by simpa using sub_mem h hq₀⟩
  -- Pull back summability from the ideal lattice `L = idealLattice K I`.
  let φ_g : 𝓢(mixedSpace K, ℂ) := scaleMixedSchwartz (Units.map (MonoidHom.fst _ _) g) e.arch
  have hsumL : Summable fun ℓ : L ↦ ‖φ_g (mixedEmbedding K q₀ + (ℓ : mixedSpace K))‖ :=
    ZLattice.summable_norm_poisson_left L φ_g (mixedEmbedding K q₀)
  let emb : L → K := fun ℓ ↦ q₀ + ((mixedEmbedding.mem_idealLattice K I).mp ℓ.2).choose
  have hemb_mem : ∀ ℓ : L,
      ((mixedEmbedding.mem_idealLattice K I).mp ℓ.2).choose ∈ (I : FractionalIdeal (𝓞 K)⁰ K) :=
    fun ℓ ↦ ((mixedEmbedding.mem_idealLattice K I).mp ℓ.2).choose_spec.1
  have hemb_eq : ∀ ℓ : L,
      mixedEmbedding K (((mixedEmbedding.mem_idealLattice K I).mp ℓ.2).choose) = ℓ.1 :=
    fun ℓ ↦ ((mixedEmbedding.mem_idealLattice K I).mp ℓ.2).choose_spec.2
  have hemb_inj : Function.Injective emb := by
    intro ℓ₁ ℓ₂ h
    apply Subtype.ext
    have h1 : ((mixedEmbedding.mem_idealLattice K I).mp ℓ₁.2).choose =
        ((mixedEmbedding.mem_idealLattice K I).mp ℓ₂.2).choose := add_left_cancel h
    rw [← hemb_eq ℓ₁, ← hemb_eq ℓ₂, h1]
  have hcomp : Summable fun ℓ : L ↦
      ‖e.eval ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) (emb ℓ))‖ := by
    refine hsumL.congr fun ℓ ↦ ?_
    rw [AdelicBasisElem.eval_def]
    have hmem : ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) (emb ℓ)) ∈
        {y : AdeleRing (𝓞 K) K |
          ((e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 * (y.2 - e.finCenter)) ∈
            FiniteAdeleRing.integralAdeles (𝓞 K) K} := by
      change ((e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
        (((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) (emb ℓ)).2 - e.finCenter)) ∈
        FiniteAdeleRing.integralAdeles (𝓞 K) K
      rw [hmem_iff]
      simpa [emb] using hemb_mem ℓ
    rw [Set.indicator_of_mem hmem, norm_mul, norm_finiteAddChar, mul_one,
      scaleMixedSchwartz_apply]
    congr 2
    rw [AdeleRing.fst_mul, map_mul, AdeleRing.algebraMap_fst_def,
      ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp, map_add, hemb_eq ℓ]
    rfl
  refine (Function.Injective.summable_iff hemb_inj ?_).mp hcomp
  intro q hq
  rw [AdelicBasisElem.eval_def]
  have hnot : ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q) ∉
      {y : AdeleRing (𝓞 K) K |
        ((e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 * (y.2 - e.finCenter)) ∈
          FiniteAdeleRing.integralAdeles (𝓞 K) K} := by
    intro hm
    have hqI : q - q₀ ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := (hmem_iff q).mp hm
    let ℓ : L := ⟨mixedEmbedding K (q - q₀),
      (mixedEmbedding.mem_idealLattice K I).mpr ⟨q - q₀, hqI, rfl⟩⟩
    apply hq
    refine ⟨ℓ, ?_⟩
    have hinj := mixedEmbedding_injective K (hemb_eq ℓ)
    dsimp only [emb]
    rw [hinj]
    abel
  rw [Set.indicator_of_notMem hnot, norm_zero]

/-- Absolute summability of `q ↦ f (g * algebraMap K 𝔸_K q)` over `K` for any
`f : AdelicSchwartz K` and idele `g`. -/
theorem summable_norm_adelicSchwartz_mul (f : AdelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    Summable fun q : K ↦ ‖f ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q)‖ := by
  simp_rw [AdelicSchwartz.eval_eq_sum]
  induction f.terms with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((summable_norm_basisElem_mul e g).add ih).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_add_le _ _)

/-- Summability of `q ↦ f (g * algebraMap K 𝔸_K q)` over `K`. -/
theorem summable_adelicSchwartz_mul (f : AdelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    Summable fun q : K ↦ f ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q) :=
  (summable_norm_adelicSchwartz_mul f g).of_norm

/-- **Global adelic Poisson summation on pure-tensor generators `AdelicBasisElem K`**:
`∑' q : K, e.eval (g * q) = |g|_K⁻¹ * ∑' r : K, e.fourier.eval (g⁻¹ * r)`. -/
theorem tsum_basisElem_mul_eq_inv_norm_mul_tsum_fourier (e : AdelicBasisElem K)
    (g : IdeleGroup (𝓞 K) K) :
    (∑' q : K, e.eval ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q)) =
      ((ideleNormReal K g)⁻¹ : ℂ) *
        ∑' r : K, e.fourier.eval
          (((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) *
            algebraMap K (AdeleRing (𝓞 K) K) r) := by
  classical
  set ginf : (InfiniteAdeleRing K)ˣ := Units.map (MonoidHom.fst _ _) g
  set g_mixed : mixedSpace K := InfiniteAdeleRing.ringEquiv_mixedSpace K (g : AdeleRing (𝓞 K) K).1
  set g_inv_mixed : mixedSpace K :=
    InfiniteAdeleRing.ringEquiv_mixedSpace K ((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K).1
  set gf : (FiniteAdeleRing (𝓞 K) K)ˣ := IdeleGroup.toFiniteIdele (𝓞 K) K g
  set b' : (FiniteAdeleRing (𝓞 K) K)ˣ := gf⁻¹ * e.finScale
  set a' : FiniteAdeleRing (𝓞 K) K := (gf⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 * e.finCenter
  -- Step 1: strong approximation for the coset center `a'` modulo `b' · 𝒪̂_K`, and for the
  -- frequency `ξ' = gf * e.finFreq` modulo the dual lattice `d * b'⁻¹ · 𝒪̂_K`.
  obtain ⟨q₀, hq₀⟩ := exists_sub_algebraMap_mem_mul_integralAdeles b' a'
  set b_dual : (FiniteAdeleRing (𝓞 K) K)ˣ := differentFiniteIdele K * b'⁻¹
  set ξ' : FiniteAdeleRing (𝓞 K) K := (gf : FiniteAdeleRing (𝓞 K) K) * e.finFreq
  obtain ⟨ξ₀, hξ₀⟩ := exists_sub_algebraMap_mem_mul_integralAdeles b_dual ξ'
  set I : (FractionalIdeal (𝓞 K)⁰ K)ˣ := FiniteAdeleRing.toFractionalIdeal b'
  set J : (FractionalIdeal (𝓞 K)⁰ K)ˣ := FiniteAdeleRing.toFractionalIdeal b_dual
  have hJ_dual : (J : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K) :=
    toFractionalIdeal_different_mul_inv b'
  set L : Submodule ℤ (mixedSpace K) := mixedEmbedding.idealLattice K I
  have hg_mul_inv : g_mixed * g_inv_mixed = 1 := by
    dsimp only [g_mixed, g_inv_mixed]
    rw [← map_mul]
    have h1 : (g : AdeleRing (𝓞 K) K).1 * ((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K).1 =
        (1 : InfiniteAdeleRing K) := by
      rw [← AdeleRing.fst_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]; rfl
    rw [h1, map_one]
  have hginv_mul_g : g_inv_mixed * g_mixed = 1 := by rw [mul_comm, hg_mul_inv]
  have hg_norm_pos : 0 < mixedEmbedding.norm g_mixed := by
    have h := ideleNormReal_eq_mixedNorm_mul_finite g
    have hpos := ideleNormReal_pos g
    have hfin := finiteIdeleNormReal_pos gf
    have hne : mixedEmbedding.norm g_mixed ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at h
      exact hpos.ne' h
    exact lt_of_le_of_ne (mixedEmbedding.norm_nonneg g_mixed) hne.symm
  -- Step 2: characterize membership in the LHS and RHS supports.
  have hmem_lhs : ∀ q : K,
      ((e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
        (((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q).2 - e.finCenter)) ∈
          FiniteAdeleRing.integralAdeles (𝓞 K) K ↔
        q - q₀ ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := fun q ↦ by
    have h2 : ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q).2 =
        (gf : FiniteAdeleRing (𝓞 K) K) * algebraMap K (FiniteAdeleRing (𝓞 K) K) q := by
      rw [IdeleGroup.coe_toFiniteIdele]; rfl
    have hb'inv : (b'⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 =
        (e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 * (gf : FiniteAdeleRing (𝓞 K) K) := by
      simp only [b', mul_inv_rev, inv_inv, Units.val_mul]
    have hcancel : (gf : FiniteAdeleRing (𝓞 K) K) *
        (gf⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hdiff : ((b'⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
        algebraMap K (FiniteAdeleRing (𝓞 K) K) (q - q₀)) =
        ((e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
          (((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q).2 - e.finCenter)) +
        ((b'⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
          (a' - algebraMap K (FiniteAdeleRing (𝓞 K) K) q₀)) := by
      rw [map_sub, h2, hb'inv]
      dsimp only [a']
      calc (e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 * (gf : FiniteAdeleRing (𝓞 K) K) *
              (algebraMap K (FiniteAdeleRing (𝓞 K) K) q -
                algebraMap K (FiniteAdeleRing (𝓞 K) K) q₀)
          = (e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
              ((gf : FiniteAdeleRing (𝓞 K) K) * algebraMap K (FiniteAdeleRing (𝓞 K) K) q -
                e.finCenter) +
            ((e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
              (((gf : FiniteAdeleRing (𝓞 K) K) * (gf⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1) *
                e.finCenter) -
            (e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 * (gf : FiniteAdeleRing (𝓞 K) K) *
              algebraMap K (FiniteAdeleRing (𝓞 K) K) q₀) := by rw [hcancel, one_mul]; ring
        _ = _ := by ring
    rw [← algebraMap_mem_mul_integralAdeles_iff b' (q - q₀), hdiff]
    exact ⟨fun h ↦ add_mem h hq₀, fun h ↦ by simpa using sub_mem h hq₀⟩
  have hmem_rhs : ∀ r : K,
      (((differentFiniteIdele K * e.finScale⁻¹)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
        ((((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) *
          algebraMap K (AdeleRing (𝓞 K) K) r).2 + e.finFreq)) ∈
          FiniteAdeleRing.integralAdeles (𝓞 K) K ↔
        r + ξ₀ ∈ (J : FractionalIdeal (𝓞 K)⁰ K) := fun r ↦ by
    have h2 : (((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) *
        algebraMap K (AdeleRing (𝓞 K) K) r).2 =
        (gf⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 * algebraMap K (FiniteAdeleRing (𝓞 K) K) r := by
      have hgf : IdeleGroup.toFiniteIdele (𝓞 K) K g⁻¹ = gf⁻¹ := map_inv _ g
      rw [← hgf, IdeleGroup.coe_toFiniteIdele]; rfl
    have hbd : b_dual = differentFiniteIdele K * e.finScale⁻¹ * gf := by
      simp only [b_dual, b', mul_inv_rev, inv_inv, mul_assoc]
    have hbd_inv : (b_dual⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 =
        ((differentFiniteIdele K * e.finScale⁻¹)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
          (gf⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 := by
      rw [hbd, mul_inv_rev, Units.val_mul, mul_comm]
    have hcancel : (gf⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
        (gf : FiniteAdeleRing (𝓞 K) K) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hdiff : ((b_dual⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
        algebraMap K (FiniteAdeleRing (𝓞 K) K) (r + ξ₀)) =
        (((differentFiniteIdele K * e.finScale⁻¹)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
          ((((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) *
            algebraMap K (AdeleRing (𝓞 K) K) r).2 + e.finFreq)) -
        ((b_dual⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
          (ξ' - algebraMap K (FiniteAdeleRing (𝓞 K) K) ξ₀)) := by
      rw [map_add, h2, hbd_inv]
      dsimp only [ξ']
      calc ((differentFiniteIdele K * e.finScale⁻¹)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
              (gf⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
              (algebraMap K (FiniteAdeleRing (𝓞 K) K) r +
                algebraMap K (FiniteAdeleRing (𝓞 K) K) ξ₀)
          = ((differentFiniteIdele K * e.finScale⁻¹)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
              ((gf⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
                algebraMap K (FiniteAdeleRing (𝓞 K) K) r + e.finFreq) -
            (((differentFiniteIdele K * e.finScale⁻¹)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
              (((gf⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 * (gf : FiniteAdeleRing (𝓞 K) K)) *
                e.finFreq) -
            ((differentFiniteIdele K * e.finScale⁻¹)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
              (gf⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
                algebraMap K (FiniteAdeleRing (𝓞 K) K) ξ₀) := by rw [hcancel, one_mul]; ring
        _ = _ := by ring
    rw [← algebraMap_mem_mul_integralAdeles_iff b_dual (r + ξ₀), hdiff]
    exact ⟨fun h ↦ sub_mem h hξ₀, fun h ↦ by simpa using add_mem h hξ₀⟩
  -- Step 3: build the shifted & modulated Schwartz function `ψ : 𝓢(mixedSpace K, ℂ)` with
  -- `ψ(x) = exp(2πi mixedInner x (traceToEuclidean (σ ξ₀))) * e.arch(g_mixed * (σ q₀ + x))`.
  let φ_g : 𝓢(mixedSpace K, ℂ) := scaleMixedSchwartz ginf e.arch
  let w₀ : mixedSpace K := traceToEuclidean K (mixedEmbedding K ξ₀)
  let ψ : 𝓢(mixedSpace K, ℂ) := shiftModMixed (mixedEmbedding K q₀) w₀ φ_g
  have hψ_apply : ∀ x : mixedSpace K,
      ψ x = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (mixedInner K x w₀ : ℂ)) *
        e.arch (g_mixed * (mixedEmbedding K q₀ + x)) := fun x ↦ by
    rw [shiftModMixed_apply, scaleMixedSchwartz_apply]
    rfl
  -- Step 4: rewrite LHS as `finiteAddChar (ξ' * algebraMap q₀) * ∑' ℓ : L, ψ ℓ`.
  let e_L : L ≃ (I : FractionalIdeal (𝓞 K)⁰ K) :=
    { toFun := fun ℓ ↦ ⟨((mixedEmbedding.mem_idealLattice K I).mp ℓ.2).choose,
        ((mixedEmbedding.mem_idealLattice K I).mp ℓ.2).choose_spec.1⟩
      invFun := fun y ↦ ⟨mixedEmbedding K y.1,
        (mixedEmbedding.mem_idealLattice K I).mpr ⟨y.1, y.2, rfl⟩⟩
      left_inv := fun ℓ ↦ Subtype.ext ((mixedEmbedding.mem_idealLattice K I).mp ℓ.2).choose_spec.2
      right_inv := fun y ↦ Subtype.ext <| mixedEmbedding_injective K
        ((mixedEmbedding.mem_idealLattice K I).mp
          ((mixedEmbedding.mem_idealLattice K I).mpr ⟨y.1, y.2, rfl⟩)).choose_spec.2 }
  have he_L_coe : ∀ ℓ : L, mixedEmbedding K (e_L ℓ : K) = (ℓ : mixedSpace K) := fun ℓ ↦
    ((mixedEmbedding.mem_idealLattice K I).mp ℓ.2).choose_spec.2
  have hLHS : (∑' q : K, e.eval ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q)) =
      finiteAddChar (ξ' * algebraMap K (FiniteAdeleRing (𝓞 K) K) q₀) *
        ∑' ℓ : L, ψ (ℓ : mixedSpace K) := by
    rw [← tsum_mul_left]
    let fL : L → K := fun ℓ ↦ q₀ + (e_L ℓ : K)
    have hfL_inj : Function.Injective fL :=
      fun _ _ h ↦ e_L.injective (Subtype.ext (add_left_cancel h))
    rw [← Function.Injective.tsum_eq hfL_inj (fun q hq ↦ ?_)]
    · refine tsum_congr fun ℓ ↦ ?_
      rw [AdelicBasisElem.eval_def]
      have hmem : ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) (fL ℓ)) ∈
          {y : AdeleRing (𝓞 K) K |
            ((e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 * (y.2 - e.finCenter)) ∈
              FiniteAdeleRing.integralAdeles (𝓞 K) K} := by
        change ((e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
          (((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) (fL ℓ)).2 -
            e.finCenter)) ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K
        rw [hmem_lhs]
        simp [fL]
      rw [Set.indicator_of_mem hmem, hψ_apply]
      have harch : e.arch (InfiniteAdeleRing.ringEquiv_mixedSpace K
          ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) (fL ℓ)).1) =
          e.arch (g_mixed * (mixedEmbedding K q₀ + (ℓ : mixedSpace K))) := by
        congr 1
        rw [AdeleRing.fst_mul, map_mul, AdeleRing.algebraMap_fst_def,
          ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp, map_add, he_L_coe]
      -- Compare finite character with archimedean phase on `ℓ ∈ I`.
      have hchar_ℓ : finiteAddChar (ξ' * algebraMap K (FiniteAdeleRing (𝓞 K) K) (e_L ℓ : K)) =
          Complex.exp
            (2 * (Real.pi : ℂ) * Complex.I * (mixedInner K (ℓ : mixedSpace K) w₀ : ℂ)) := by
        have htr : mixedInner K (ℓ : mixedSpace K) w₀ = Algebra.trace ℚ K ((e_L ℓ : K) * ξ₀) := by
          rw [← he_L_coe ℓ]
          exact mixedInner_mixedEmbedding_traceToEuclidean (e_L ℓ : K) ξ₀
        rw [htr, Complex.ofReal_ratCast, ← finiteAddChar_algebraMap, map_mul]
        have hdiff_d : ((differentFiniteIdele K)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
            (ξ' * algebraMap K (FiniteAdeleRing (𝓞 K) K) (e_L ℓ : K) -
              algebraMap K (FiniteAdeleRing (𝓞 K) K) (e_L ℓ : K) *
                algebraMap K (FiniteAdeleRing (𝓞 K) K) ξ₀) ∈
            FiniteAdeleRing.integralAdeles (𝓞 K) K := by
          have h1 : (b_dual⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
              (ξ' - algebraMap K (FiniteAdeleRing (𝓞 K) K) ξ₀) ∈
              FiniteAdeleRing.integralAdeles (𝓞 K) K := hξ₀
          have h2 : (b'⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
              algebraMap K (FiniteAdeleRing (𝓞 K) K) (e_L ℓ : K) ∈
              FiniteAdeleRing.integralAdeles (𝓞 K) K :=
            (algebraMap_mem_mul_integralAdeles_iff b' (e_L ℓ : K)).mpr (e_L ℓ).2
          have hprod := mul_mem h1 h2
          have heq : ((b_dual⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
                (ξ' - algebraMap K (FiniteAdeleRing (𝓞 K) K) ξ₀)) *
              ((b'⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
                algebraMap K (FiniteAdeleRing (𝓞 K) K) (e_L ℓ : K)) =
              ((differentFiniteIdele K)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
                (ξ' * algebraMap K (FiniteAdeleRing (𝓞 K) K) (e_L ℓ : K) -
                  algebraMap K (FiniteAdeleRing (𝓞 K) K) (e_L ℓ : K) *
                    algebraMap K (FiniteAdeleRing (𝓞 K) K) ξ₀) := by
            have hbb : (b_dual⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
                (b'⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 =
                ((differentFiniteIdele K)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 := by
              rw [← Units.val_mul]
              congr 1
              simp only [b_dual, mul_inv_rev, inv_inv]
              rw [mul_comm b', mul_assoc, mul_inv_cancel, mul_one]
            calc ((b_dual⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
                    (ξ' - algebraMap K (FiniteAdeleRing (𝓞 K) K) ξ₀)) *
                  ((b'⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
                    algebraMap K (FiniteAdeleRing (𝓞 K) K) (e_L ℓ : K))
                = ((b_dual⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
                    (b'⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1) *
                  ((ξ' - algebraMap K (FiniteAdeleRing (𝓞 K) K) ξ₀) *
                    algebraMap K (FiniteAdeleRing (𝓞 K) K) (e_L ℓ : K)) := by ring
              _ = _ := by rw [hbb]; ring
          rwa [heq] at hprod
        have hstep : ξ' * algebraMap K (FiniteAdeleRing (𝓞 K) K) (e_L ℓ : K) =
            algebraMap K (FiniteAdeleRing (𝓞 K) K) (e_L ℓ : K) *
              algebraMap K (FiniteAdeleRing (𝓞 K) K) ξ₀ +
            (ξ' * algebraMap K (FiniteAdeleRing (𝓞 K) K) (e_L ℓ : K) -
              algebraMap K (FiniteAdeleRing (𝓞 K) K) (e_L ℓ : K) *
                algebraMap K (FiniteAdeleRing (𝓞 K) K) ξ₀) := by abel
        conv_lhs => rw [hstep]
        rw [finiteAddChar_add, finiteAddChar_eq_one_of_mem_different hdiff_d, mul_one]
      have hfin_arg : e.finFreq *
          ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) (fL ℓ)).2 =
          ξ' * algebraMap K (FiniteAdeleRing (𝓞 K) K) q₀ +
          ξ' * algebraMap K (FiniteAdeleRing (𝓞 K) K) (e_L ℓ : K) := by
        have h2 : ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) (fL ℓ)).2 =
            (gf : FiniteAdeleRing (𝓞 K) K) * algebraMap K (FiniteAdeleRing (𝓞 K) K) (fL ℓ) := by
          rw [IdeleGroup.coe_toFiniteIdele]; rfl
        rw [h2]
        dsimp only [fL, ξ']
        rw [map_add]
        ring
      rw [harch, hfin_arg, finiteAddChar_add, hchar_ℓ]
      ring
    · have hmem : ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q) ∈
          {y : AdeleRing (𝓞 K) K |
            ((e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 * (y.2 - e.finCenter)) ∈
              FiniteAdeleRing.integralAdeles (𝓞 K) K} := by
        by_contra hnot
        rw [Function.mem_support, AdelicBasisElem.eval_def, Set.indicator_of_notMem hnot] at hq
        exact hq rfl
      have hqI := (hmem_lhs q).mp hmem
      refine ⟨e_L.symm ⟨q - q₀, hqI⟩, ?_⟩
      dsimp only [fL]
      rw [Equiv.apply_symm_apply]
      exact add_sub_cancel q₀ q
  -- Step 5: apply `TauCeti`'s mixed-space Poisson summation at `v = 0` to `ψ` and `L`.
  have hpois := tsum_eq_tsum_mixedDual_mixedFourier K L ψ 0
  simp only [zero_add, ← mixedInnerBilin_apply, map_zero, LinearMap.zero_apply,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hpois
  -- Step 6: compute `mixedFourier K ψ (traceToEuclidean K (mixedEmbedding K s))` for `s ∈ J`.
  have hfourier_ψ : ∀ s : K,
      mixedFourier K (⇑ψ) (traceToEuclidean K (mixedEmbedding K s)) =
        ((mixedEmbedding.norm g_mixed)⁻¹ : ℂ) *
          finiteAddChar (algebraMap K (FiniteAdeleRing (𝓞 K) K) (q₀ * (s - ξ₀))) *
          mixedFourier K (⇑e.arch)
            (traceToEuclidean K (g_inv_mixed * mixedEmbedding K (s - ξ₀))) := fun s ↦ by
    rw [mixedFourier_apply]
    have hint1 : ∀ x : mixedSpace K,
        𝐞 (-mixedInner K x (traceToEuclidean K (mixedEmbedding K s))) • ψ x =
        𝐞 (-mixedInner K x (traceToEuclidean K (mixedEmbedding K (s - ξ₀)))) •
          e.arch (g_mixed * (mixedEmbedding K q₀ + x)) := fun x ↦ by
      rw [hψ_apply, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul,
        Real.fourierChar_apply, Real.fourierChar_apply, ← mul_assoc, ← Complex.exp_add]
      congr 1; congr 1
      have hlin : mixedInner K x (traceToEuclidean K (mixedEmbedding K (s - ξ₀))) =
          mixedInner K x (traceToEuclidean K (mixedEmbedding K s)) - mixedInner K x w₀ := by
        dsimp only [w₀]
        rw [map_sub, map_sub, ← mixedInnerBilin_apply, map_sub, mixedInnerBilin_apply,
          mixedInnerBilin_apply]
      rw [hlin]
      push_cast; ring
    simp_rw [hint1]
    have hshift :
        (∫ x : mixedSpace K,
          𝐞 (-mixedInner K x (traceToEuclidean K (mixedEmbedding K (s - ξ₀)))) •
            e.arch (g_mixed * (mixedEmbedding K q₀ + x))) =
        (∫ u : mixedSpace K,
          𝐞 (-mixedInner K (u - mixedEmbedding K q₀)
              (traceToEuclidean K (mixedEmbedding K (s - ξ₀)))) •
            e.arch (g_mixed * u)) := by
      have h := integral_add_left_eq_self (μ := (volume : Measure (mixedSpace K)))
        (fun u : mixedSpace K ↦
          𝐞 (-mixedInner K (u - mixedEmbedding K q₀)
              (traceToEuclidean K (mixedEmbedding K (s - ξ₀)))) •
            e.arch (g_mixed * u)) (mixedEmbedding K q₀)
      simpa only [add_sub_cancel_left] using h
    rw [hshift]
    have hpull : ∀ u : mixedSpace K,
        𝐞 (-mixedInner K (u - mixedEmbedding K q₀)
            (traceToEuclidean K (mixedEmbedding K (s - ξ₀)))) • e.arch (g_mixed * u) =
        finiteAddChar (algebraMap K (FiniteAdeleRing (𝓞 K) K) (q₀ * (s - ξ₀))) *
          (𝐞 (-mixedInner K u (traceToEuclidean K (mixedEmbedding K (s - ξ₀)))) •
            e.arch (g_mixed * u)) := fun u ↦ by
      rw [finiteAddChar_algebraMap, ← Complex.ofReal_ratCast,
        ← mixedInner_mixedEmbedding_traceToEuclidean q₀ (s - ξ₀),
        Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul,
        Real.fourierChar_apply, Real.fourierChar_apply, ← mul_assoc, ← Complex.exp_add]
      congr 1; congr 1
      have hsub : mixedInner K (u - mixedEmbedding K q₀)
            (traceToEuclidean K (mixedEmbedding K (s - ξ₀))) =
          mixedInner K u (traceToEuclidean K (mixedEmbedding K (s - ξ₀))) -
          mixedInner K (mixedEmbedding K q₀) (traceToEuclidean K (mixedEmbedding K (s - ξ₀))) := by
        rw [← mixedInnerBilin_apply, map_sub, LinearMap.sub_apply, mixedInnerBilin_apply,
          mixedInnerBilin_apply]
      rw [hsub]
      push_cast; ring
    simp_rw [hpull]
    rw [integral_const_mul]
    have hcov := integral_comp_mul_left
      (fun z : mixedSpace K ↦
        𝐞 (-mixedInner K z (traceToEuclidean K (g_inv_mixed * mixedEmbedding K (s - ξ₀)))) •
          e.arch z) hg_norm_pos.ne'
    have hmatch : (fun u : mixedSpace K ↦
        𝐞 (-mixedInner K u (traceToEuclidean K (mixedEmbedding K (s - ξ₀)))) •
          e.arch (g_mixed * u)) =
        fun u : mixedSpace K ↦
          𝐞 (-mixedInner K (g_mixed * u)
              (traceToEuclidean K (g_inv_mixed * mixedEmbedding K (s - ξ₀)))) •
            e.arch (g_mixed * u) := funext fun u ↦ by
      rw [mixedInner_mul_traceToEuclidean, ← mul_assoc, hg_mul_inv, one_mul]
    rw [hmatch, hcov, Complex.real_smul, ← mixedFourier_apply, Complex.ofReal_inv]
    ring
  -- Step 7: compare covolume factor and reindex dual sum `mixedDual K L ≃ J` to `r = s - ξ₀`.
  have hcov : ((ZLattice.covolume L volume : ℂ)⁻¹ * ((mixedEmbedding.norm g_mixed)⁻¹ : ℂ)) =
      ((ideleNormReal K g)⁻¹ : ℂ) *
        (((finiteIdeleNormReal e.finScale / Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ) *
          ((2 : ℝ) ^ nrComplexPlaces K : ℂ)) := by
    rw [covolume_idealLattice, ideleNormReal_eq_mixedNorm_mul_finite]
    have hI_norm : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) =
        (finiteIdeleNormReal gf) * (finiteIdeleNormReal e.finScale)⁻¹ := by
      have h1 := finiteIdeleNormReal_eq_inv_absNorm b'
      rw [finiteIdeleNormReal_mul, finiteIdeleNormReal_inv] at h1
      have h2 := congrArg Inv.inv h1
      rw [inv_inv] at h2
      rw [← h2, mul_inv, inv_inv]
    have hD_pos : 0 < Real.sqrt |(discr K : ℝ)| :=
      Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))
    have h2_ne : ((2 : ℝ) ^ nrComplexPlaces K : ℝ) ≠ 0 := by positivity
    have hgf_ne : finiteIdeleNormReal gf ≠ 0 := (finiteIdeleNormReal_pos gf).ne'
    have he_ne : finiteIdeleNormReal e.finScale ≠ 0 := (finiteIdeleNormReal_pos e.finScale).ne'
    have hreal :
        (((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) *
          2⁻¹ ^ nrComplexPlaces K * Real.sqrt |(discr K : ℝ)|)⁻¹ *
        (mixedEmbedding.norm g_mixed)⁻¹ =
        (mixedEmbedding.norm g_mixed * finiteIdeleNormReal gf)⁻¹ *
          ((finiteIdeleNormReal e.finScale / Real.sqrt |(discr K : ℝ)|) *
            (2 : ℝ) ^ nrComplexPlaces K) := by
      rw [hI_norm, inv_pow]
      field_simp [hg_norm_pos.ne', hgf_ne, he_ne, hD_pos.ne', h2_ne]
    exact_mod_cast hreal
  have hdualL : mixedDual K L =
      (mixedEmbedding.idealLattice K J).map
        ((traceToEuclidean K).toLinearMap.restrictScalars ℤ) :=
    mixedDual_idealLattice hJ_dual
  have hmem_dual_exists : ∀ m : mixedDual K L,
      ∃ s : (J : FractionalIdeal (𝓞 K)⁰ K),
        traceToEuclidean K (mixedEmbedding K s.1) = (m : mixedSpace K) := fun m ↦ by
    have hm1 : (m : mixedSpace K) ∈
        (mixedEmbedding.idealLattice K J).map
          ((traceToEuclidean K).toLinearMap.restrictScalars ℤ) := hdualL ▸ m.2
    obtain ⟨y, hy, hy_eq⟩ := hm1
    obtain ⟨s, hs, rfl⟩ := (mixedEmbedding.mem_idealLattice K J).mp hy
    exact ⟨⟨s, hs⟩, hy_eq⟩
  let e_dual : mixedDual K L ≃ (J : FractionalIdeal (𝓞 K)⁰ K) :=
    { toFun := fun m ↦ (hmem_dual_exists m).choose
      invFun := fun s ↦ ⟨traceToEuclidean K (mixedEmbedding K s.1), by
        rw [hdualL]
        exact ⟨mixedEmbedding K s.1,
          (mixedEmbedding.mem_idealLattice K J).mpr ⟨s.1, s.2, rfl⟩, rfl⟩⟩
      left_inv := fun m ↦ Subtype.ext (hmem_dual_exists m).choose_spec
      right_inv := fun s ↦ Subtype.ext <| mixedEmbedding_injective K <|
        (traceToEuclidean K).injective <| (hmem_dual_exists _).choose_spec }
  have he_dual_coe : ∀ m : mixedDual K L,
      (m : mixedSpace K) = traceToEuclidean K (mixedEmbedding K (e_dual m : K)) := fun m ↦
    (hmem_dual_exists m).choose_spec.symm
  -- Step 8: assemble LHS = RHS via `hLHS`, `hpois`, `hfourier_ψ`, `hcov`, and phase comparison.
  rw [hLHS, hpois, ← mul_assoc, mul_comm (finiteAddChar _), mul_assoc, ← tsum_mul_left]
  have hRHS_tsum :
      (∑' r : K, e.fourier.eval
        (((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) *
          algebraMap K (AdeleRing (𝓞 K) K) r)) =
      ∑' m : mixedDual K L, e.fourier.eval
        (((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) *
          algebraMap K (AdeleRing (𝓞 K) K) ((e_dual m : K) - ξ₀)) := by
    let fR : mixedDual K L → K := fun m ↦ (e_dual m : K) - ξ₀
    have hfR_inj : Function.Injective fR := fun m₁ m₂ h ↦
      e_dual.injective (Subtype.ext (sub_left_inj.mp h))
    symm
    exact hfR_inj.tsum_eq (f := fun r : K ↦ e.fourier.eval
        (((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) *
          algebraMap K (AdeleRing (𝓞 K) K) r)) fun r hr ↦ by
      have hmem : (((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) *
          algebraMap K (AdeleRing (𝓞 K) K) r) ∈
          {z : AdeleRing (𝓞 K) K |
            (((differentFiniteIdele K * e.finScale⁻¹)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
              (z.2 + e.finFreq)) ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K} := by
        by_contra hnot
        rw [Function.mem_support, AdelicBasisElem.eval_fourier,
          Set.indicator_of_notMem hnot] at hr
        exact hr rfl
      have hrJ := (hmem_rhs r).mp hmem
      refine ⟨e_dual.symm ⟨r + ξ₀, hrJ⟩, ?_⟩
      dsimp only [fR]
      rw [Equiv.apply_symm_apply]
      exact add_sub_cancel_right r ξ₀
  rw [hRHS_tsum, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  set s : K := (e_dual m : K)
  rw [he_dual_coe m, hfourier_ψ s, AdelicBasisElem.eval_fourier]
  have hmem_m : (((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) *
      algebraMap K (AdeleRing (𝓞 K) K) (s - ξ₀)) ∈
      {z : AdeleRing (𝓞 K) K |
        (((differentFiniteIdele K * e.finScale⁻¹)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
          (z.2 + e.finFreq)) ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K} := by
    change (((differentFiniteIdele K * e.finScale⁻¹)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
      ((((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) *
        algebraMap K (AdeleRing (𝓞 K) K) (s - ξ₀)).2 + e.finFreq)) ∈
      FiniteAdeleRing.integralAdeles (𝓞 K) K
    rw [hmem_rhs]
    simp [s]
  rw [Set.indicator_of_mem hmem_m, archFourierSchwartz_apply]
  have harch_m : InfiniteAdeleRing.ringEquiv_mixedSpace K
      (((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) *
        algebraMap K (AdeleRing (𝓞 K) K) (s - ξ₀)).1 =
      g_inv_mixed * mixedEmbedding K (s - ξ₀) := by
    rw [AdeleRing.fst_mul, map_mul, AdeleRing.algebraMap_fst_def,
      ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
  rw [harch_m]
  -- Compare finite additive character phase on both sides.
  have hphase :
      finiteAddChar (ξ' * algebraMap K (FiniteAdeleRing (𝓞 K) K) q₀) *
        finiteAddChar (algebraMap K (FiniteAdeleRing (𝓞 K) K) (q₀ * (s - ξ₀))) =
      finiteAddChar (e.finCenter * (e.finFreq +
        (((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) *
          algebraMap K (AdeleRing (𝓞 K) K) (s - ξ₀)).2)) := by
    rw [← finiteAddChar_add, map_mul]
    have h2 : (((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) *
        algebraMap K (AdeleRing (𝓞 K) K) (s - ξ₀)).2 =
        (gf⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
          algebraMap K (FiniteAdeleRing (𝓞 K) K) (s - ξ₀) := by
      have hgf : IdeleGroup.toFiniteIdele (𝓞 K) K g⁻¹ = gf⁻¹ := map_inv _ g
      rw [← hgf, IdeleGroup.coe_toFiniteIdele]; rfl
    rw [h2]
    have hcancel : (gf : FiniteAdeleRing (𝓞 K) K) *
        (gf⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have harg_rhs : e.finCenter * (e.finFreq + (gf⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
          algebraMap K (FiniteAdeleRing (𝓞 K) K) (s - ξ₀)) =
        a' * (ξ' + algebraMap K (FiniteAdeleRing (𝓞 K) K) (s - ξ₀)) := by
      dsimp only [a', ξ']
      calc e.finCenter * (e.finFreq + (gf⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
              algebraMap K (FiniteAdeleRing (𝓞 K) K) (s - ξ₀))
          = e.finCenter * (1 * e.finFreq + (gf⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
              algebraMap K (FiniteAdeleRing (𝓞 K) K) (s - ξ₀)) := by rw [one_mul]
        _ = e.finCenter * (((gf : FiniteAdeleRing (𝓞 K) K) *
              (gf⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1) * e.finFreq +
              (gf⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
              algebraMap K (FiniteAdeleRing (𝓞 K) K) (s - ξ₀)) := by rw [hcancel]
        _ = _ := by ring
    have harg_lhs : ξ' * algebraMap K (FiniteAdeleRing (𝓞 K) K) q₀ +
          algebraMap K (FiniteAdeleRing (𝓞 K) K) q₀ *
            algebraMap K (FiniteAdeleRing (𝓞 K) K) (s - ξ₀) =
        algebraMap K (FiniteAdeleRing (𝓞 K) K) q₀ *
          (ξ' + algebraMap K (FiniteAdeleRing (𝓞 K) K) (s - ξ₀)) := by ring
    rw [harg_lhs, harg_rhs]
    have hdiff_mem : ((differentFiniteIdele K)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
        ((a' - algebraMap K (FiniteAdeleRing (𝓞 K) K) q₀) *
          (ξ' + algebraMap K (FiniteAdeleRing (𝓞 K) K) (s - ξ₀))) ∈
        FiniteAdeleRing.integralAdeles (𝓞 K) K := by
      have hfactor2 : (b_dual⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
          (ξ' + algebraMap K (FiniteAdeleRing (𝓞 K) K) (s - ξ₀)) ∈
          FiniteAdeleRing.integralAdeles (𝓞 K) K := by
        have hsJ : (b_dual⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
            algebraMap K (FiniteAdeleRing (𝓞 K) K) s ∈
            FiniteAdeleRing.integralAdeles (𝓞 K) K :=
          (algebraMap_mem_mul_integralAdeles_iff b_dual s).mpr (e_dual m).2
        have hsum := add_mem hξ₀ hsJ
        have heq : (b_dual⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
              (ξ' - algebraMap K (FiniteAdeleRing (𝓞 K) K) ξ₀) +
            (b_dual⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
              algebraMap K (FiniteAdeleRing (𝓞 K) K) s =
            (b_dual⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
              (ξ' + algebraMap K (FiniteAdeleRing (𝓞 K) K) (s - ξ₀)) := by
          rw [map_sub]; ring
        rwa [heq] at hsum
      have hprod := mul_mem hq₀ hfactor2
      have hbb : (b'⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
          (b_dual⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 =
          ((differentFiniteIdele K)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 := by
        rw [← Units.val_mul]
        congr 1
        simp only [b_dual, mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel, one_mul]
      have heq : ((b'⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
              (a' - algebraMap K (FiniteAdeleRing (𝓞 K) K) q₀)) *
            ((b_dual⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
              (ξ' + algebraMap K (FiniteAdeleRing (𝓞 K) K) (s - ξ₀))) =
          ((differentFiniteIdele K)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 *
            ((a' - algebraMap K (FiniteAdeleRing (𝓞 K) K) q₀) *
              (ξ' + algebraMap K (FiniteAdeleRing (𝓞 K) K) (s - ξ₀))) := by
        rw [← hbb]; ring
      rwa [heq] at hprod
    have hsplit : a' * (ξ' + algebraMap K (FiniteAdeleRing (𝓞 K) K) (s - ξ₀)) =
        algebraMap K (FiniteAdeleRing (𝓞 K) K) q₀ *
          (ξ' + algebraMap K (FiniteAdeleRing (𝓞 K) K) (s - ξ₀)) +
        (a' - algebraMap K (FiniteAdeleRing (𝓞 K) K) q₀) *
          (ξ' + algebraMap K (FiniteAdeleRing (𝓞 K) K) (s - ξ₀)) := by ring
    conv_rhs => rw [hsplit]
    rw [finiteAddChar_add, finiteAddChar_eq_one_of_mem_different hdiff_mem, mul_one]
  -- Finish the algebra combining `hcov` and `hphase`.
  calc (ZLattice.covolume L volume : ℂ)⁻¹ *
        (finiteAddChar (ξ' * algebraMap K (FiniteAdeleRing (𝓞 K) K) q₀) *
          (((mixedEmbedding.norm g_mixed)⁻¹ : ℂ) *
            finiteAddChar (algebraMap K (FiniteAdeleRing (𝓞 K) K) (q₀ * (s - ξ₀))) *
            mixedFourier K (⇑e.arch)
              (traceToEuclidean K (g_inv_mixed * mixedEmbedding K (s - ξ₀)))))
      = ((ZLattice.covolume L volume : ℂ)⁻¹ * ((mixedEmbedding.norm g_mixed)⁻¹ : ℂ)) *
        (finiteAddChar (ξ' * algebraMap K (FiniteAdeleRing (𝓞 K) K) q₀) *
          finiteAddChar (algebraMap K (FiniteAdeleRing (𝓞 K) K) (q₀ * (s - ξ₀)))) *
        mixedFourier K (⇑e.arch)
          (traceToEuclidean K (g_inv_mixed * mixedEmbedding K (s - ξ₀))) := by ring
    _ = ((ideleNormReal K g)⁻¹ : ℂ) *
          ((((finiteIdeleNormReal e.finScale / Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ) *
            finiteAddChar (e.finCenter * (e.finFreq +
              (((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) *
                algebraMap K (AdeleRing (𝓞 K) K) (s - ξ₀)).2))) *
          (((2 : ℝ) ^ nrComplexPlaces K : ℂ) *
            mixedFourier K (⇑e.arch)
              (traceToEuclidean K (g_inv_mixed * mixedEmbedding K (s - ξ₀))))) := by
        rw [hcov, hphase]; ring

/-- **Global adelic Poisson summation formula** for every `f : AdelicSchwartz K` and every
idele `g : IdeleGroup (𝓞 K) K`:
$$\sum_{q \in K} f(g \cdot q) = |g|_K^{-1} \sum_{r \in K} \hat{f}(g^{-1} \cdot r).$$ -/
theorem tsum_adelicSchwartz_mul_eq_inv_norm_mul_tsum_fourier (f : AdelicSchwartz K)
    (g : IdeleGroup (𝓞 K) K) :
    (∑' q : K, f ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q)) =
      ((ideleNormReal K g)⁻¹ : ℂ) *
        ∑' r : K, f.fourier
          (((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) *
            algebraMap K (AdeleRing (𝓞 K) K) r) := by
  simp_rw [AdelicSchwartz.eval_eq_sum, AdelicSchwartz.fourier_terms]
  induction f.terms with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := (summable_norm_basisElem_mul e g).of_norm
    have h2 : Summable fun q : K ↦
        (rest.map fun e' ↦ e'.eval ((g : AdeleRing (𝓞 K) K) *
          algebraMap K (AdeleRing (𝓞 K) K) q)).sum := by
      simpa only [AdelicSchwartz.eval_eq_sum] using summable_adelicSchwartz_mul ⟨rest⟩ g
    have h3 := (summable_norm_basisElem_mul e.fourier g⁻¹).of_norm
    have h4 : Summable fun r : K ↦
        ((rest.map AdelicBasisElem.fourier).map fun e' ↦
          e'.eval (((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) *
            algebraMap K (AdeleRing (𝓞 K) K) r)).sum := by
      simpa only [AdelicSchwartz.eval_eq_sum, AdelicSchwartz.fourier_terms] using
        summable_adelicSchwartz_mul (AdelicSchwartz.mk rest).fourier g⁻¹
    rw [h1.tsum_add h2, h3.tsum_add h4, mul_add, ← ih,
      tsum_basisElem_mul_eq_inv_norm_mul_tsum_fourier e g]

/-! ### 3. The Global Adelic Theta Function $\Phi_K(f)$ -/

variable (K) in
/-- **The global adelic theta function** $\Phi_K(f)(g) = \sum_{q \in K^\times} f(g \cdot q)$
for a global adelic Schwartz–Bruhat function `f : AdelicSchwartz K` and idele
`g : IdeleGroup (𝓞 K) K`. -/
def adelicTheta (f : AdelicSchwartz K) (g : IdeleGroup (𝓞 K) K) : ℂ :=
  ∑' q : Kˣ, f ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) (q : K))

theorem adelicTheta_def (f : AdelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    adelicTheta K f g =
      ∑' q : Kˣ, f ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) (q : K)) := by rfl

/-- Splitting the full `K`-sum into `q = 0` and `q ∈ Kˣ`:
`∑' q : K, f (g * q) = f 0 + adelicTheta K f g`. -/
theorem tsum_adelicSchwartz_mul_eq_zero_add_adelicTheta (f : AdelicSchwartz K)
    (g : IdeleGroup (𝓞 K) K) :
    (∑' q : K, f ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q)) =
      f 0 + adelicTheta K f g := by
  classical
  have hsum := summable_adelicSchwartz_mul f g
  have hsplit := hsum.tsum_eq_add_tsum_ite (0 : K)
  have h0 : f ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) 0) = f 0 := by
    simp
  rw [hsplit, h0]
  congr 1
  have hsub : (∑' q : K, if q = 0 then (0 : ℂ) else
      f ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q)) =
      ∑' q : {q : K // q ≠ 0},
        f ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q.1) := by
    have h := (Subtype.val_injective (p := fun q : K ↦ q ≠ 0)).tsum_eq
      (f := fun q : K ↦ if q = 0 then (0 : ℂ) else
        f ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q)) fun q hq ↦ by
        by_cases hq0 : q = 0
        · subst hq0; exact (hq (by simp)).elim
        · exact ⟨⟨q, hq0⟩, rfl⟩
    rw [← h]
    exact tsum_congr fun q ↦ by simp [q.2]
  rw [hsub]
  let e : Kˣ ≃ {q : K // q ≠ 0} :=
    { toFun := fun u ↦ ⟨u.1, u.ne_zero⟩
      invFun := fun q ↦ Units.mk0 q.1 q.2
      left_inv := fun u ↦ Units.ext rfl
      right_inv := fun q ↦ Subtype.ext rfl }
  exact (e.tsum_eq fun q : {q : K // q ≠ 0} ↦
    f ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q.1)).symm

/-- `adelicTheta K f` is additive in `f`. -/
theorem adelicTheta_add (f₁ f₂ : AdelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    adelicTheta K (f₁ + f₂) g = adelicTheta K f₁ g + adelicTheta K f₂ g := by
  have h1 := tsum_adelicSchwartz_mul_eq_zero_add_adelicTheta f₁ g
  have h2 := tsum_adelicSchwartz_mul_eq_zero_add_adelicTheta f₂ g
  have h12 := tsum_adelicSchwartz_mul_eq_zero_add_adelicTheta (f₁ + f₂) g
  have htsum : (∑' q : K, (f₁ + f₂) ((g : AdeleRing (𝓞 K) K) *
      algebraMap K (AdeleRing (𝓞 K) K) q)) =
      (∑' q : K, f₁ ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q)) +
      (∑' q : K, f₂ ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q)) := by
    simp_rw [AdelicSchwartz.add_apply]
    exact (summable_adelicSchwartz_mul f₁ g).tsum_add (summable_adelicSchwartz_mul f₂ g)
  rw [AdelicSchwartz.add_apply] at h12
  linear_combination h12.symm + htsum + h1 + h2

/-- `adelicTheta K f` is `ℂ`-homogeneous in `f`. -/
theorem adelicTheta_smul (c : ℂ) (f : AdelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    adelicTheta K (c • f) g = c * adelicTheta K f g := by
  simp only [adelicTheta, AdelicSchwartz.smul_apply, tsum_mul_left]

/-- `adelicTheta K f` is invariant under multiplication by principal ideles `q ∈ Kˣ`. -/
@[simp, grind =]
theorem adelicTheta_mul_unitEmbedding (f : AdelicSchwartz K) (g : IdeleGroup (𝓞 K) K) (u : Kˣ) :
    adelicTheta K f (g * IdeleGroup.unitEmbedding (𝓞 K) K u) = adelicTheta K f g := by
  rw [adelicTheta_def, adelicTheta_def]
  have hshift : (fun q : Kˣ ↦ f (((g * IdeleGroup.unitEmbedding (𝓞 K) K u : IdeleGroup (𝓞 K) K) :
      AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) (q : K))) =
      fun q : Kˣ ↦ f ((g : AdeleRing (𝓞 K) K) *
        algebraMap K (AdeleRing (𝓞 K) K) ((u * q : Kˣ) : K)) := funext fun q ↦ by
    congr 1
    rw [Units.val_mul, IdeleGroup.val_unitEmbedding_apply, mul_assoc, Units.val_mul, map_mul]
  rw [hshift]
  exact (Equiv.mulLeft u).tsum_eq fun q : Kˣ ↦
    f ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) (q : K))

/-- **Global adelic theta inversion formula**:
$$\Phi_K(f)(g) + f(0) = |g|_K^{-1}\bigl(\Phi_K(\hat{f})(g^{-1}) + \hat{f}(0)\bigr).$$ -/
theorem adelicTheta_inversion (f : AdelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    adelicTheta K f g + f 0 =
      ((ideleNormReal K g)⁻¹ : ℂ) * (adelicTheta K f.fourier g⁻¹ + f.fourier 0) := by
  have h1 := tsum_adelicSchwartz_mul_eq_zero_add_adelicTheta f g
  have h2 := tsum_adelicSchwartz_mul_eq_zero_add_adelicTheta f.fourier g⁻¹
  have hpois := tsum_adelicSchwartz_mul_eq_inv_norm_mul_tsum_fourier f g
  rw [h1, h2] at hpois
  linear_combination hpois

/-- Corollary: when $f(0) = \hat{f}(0) = 0$, the global adelic theta function satisfies the
homogeneous functional equation $\Phi_K(f)(g) = |g|_K^{-1} \Phi_K(\hat{f})(g^{-1})$. -/
theorem adelicTheta_inversion_of_vanish {f : AdelicSchwartz K} (hf0 : f 0 = 0)
    (hfhat0 : f.fourier 0 = 0) (g : IdeleGroup (𝓞 K) K) :
    adelicTheta K f g = ((ideleNormReal K g)⁻¹ : ℂ) * adelicTheta K f.fourier g⁻¹ := by
  have h := adelicTheta_inversion f g
  rw [hf0, hfhat0, add_zero, add_zero] at h
  exact h

variable (K) in
/-- **The global adelic theta function on the idele class group $C_K$**, obtained by descending
`adelicTheta K f` along the quotient map `𝕀_K → C_K`. -/
def adelicThetaClass (f : AdelicSchwartz K) : IdeleClassGroup (𝓞 K) K → ℂ :=
  Quotient.lift (adelicTheta K f) fun g₁ g₂ h ↦ by
    have hrel : g₁⁻¹ * g₂ ∈ IdeleGroup.principalSubgroup (𝓞 K) K :=
      (QuotientGroup.leftRel_apply).mp h
    obtain ⟨u, hu⟩ := hrel
    have hg2 : g₂ = g₁ * IdeleGroup.unitEmbedding (𝓞 K) K u := by
      rw [hu, mul_inv_cancel_left]
    rw [hg2, adelicTheta_mul_unitEmbedding]

@[simp, grind =]
theorem adelicThetaClass_mk (f : AdelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    adelicThetaClass K f (g : IdeleClassGroup (𝓞 K) K) = adelicTheta K f g := by rfl

theorem adelicThetaClass_add (f₁ f₂ : AdelicSchwartz K) (x : IdeleClassGroup (𝓞 K) K) :
    adelicThetaClass K (f₁ + f₂) x = adelicThetaClass K f₁ x + adelicThetaClass K f₂ x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact adelicTheta_add f₁ f₂ g

theorem adelicThetaClass_smul (c : ℂ) (f : AdelicSchwartz K) (x : IdeleClassGroup (𝓞 K) K) :
    adelicThetaClass K (c • f) x = c * adelicThetaClass K f x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact adelicTheta_smul c f g

/-- **Global adelic theta inversion on $C_K$**:
$$\Phi_K(f)(x) + f(0) = |x|_K^{-1}\bigl(\Phi_K(\hat{f})(x^{-1}) + \hat{f}(0)\bigr).$$ -/
theorem adelicThetaClass_inversion (f : AdelicSchwartz K) (x : IdeleClassGroup (𝓞 K) K) :
    adelicThetaClass K f x + f 0 =
      ((ideleClassNormReal K x)⁻¹ : ℂ) * (adelicThetaClass K f.fourier x⁻¹ + f.fourier 0) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have hinv : ((g : IdeleClassGroup (𝓞 K) K))⁻¹ = ((g⁻¹ : IdeleGroup (𝓞 K) K) :
      IdeleClassGroup (𝓞 K) K) := rfl
  rw [hinv, adelicThetaClass_mk, adelicThetaClass_mk, ideleClassNormReal_mk]
  exact adelicTheta_inversion f g

theorem adelicThetaClass_inversion_of_vanish {f : AdelicSchwartz K} (hf0 : f 0 = 0)
    (hfhat0 : f.fourier 0 = 0) (x : IdeleClassGroup (𝓞 K) K) :
    adelicThetaClass K f x =
      ((ideleClassNormReal K x)⁻¹ : ℂ) * adelicThetaClass K f.fourier x⁻¹ := by
  have h := adelicThetaClass_inversion f x
  rw [hf0, hfhat0, add_zero, add_zero] at h
  exact h

end NumberField.IdelicZeta
