/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejMeasure
public import TauCeti.Analysis.Holder.Two

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.UniformLimitsDeriv
public import TauCeti.Analysis.Holder.Bilinear
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Analysis.Holder.MeanValue

/-!
# Euclidean Hölder Helpers and Finite Holomorphic Atlases

This module provides Euclidean Hölder and $C^{2,\alpha}$ analytical helpers together with finite
holomorphic atlases on compact complex manifolds:

* **Part 1 (Euclidean helpers):** Pointwise multiplication (`holderMulCLM`), inversion and
  logarithm (`holderLog`) with strict Fréchet differentiability (`hasStrictFDerivAt_holderLog`),
  smooth compactly supported cutoffs (`exists_smooth_cutoff_on_open`), pullback-with-cutoff
  continuous linear maps on `HolderSpace` (`compCutoffHolderCLM`) and `C2HolderSpace`
  (`compCutoffC2HolderCLM`), and Arzelà–Ascoli $C^2$ compactness (`isCompact_c2_triple`).
* **Part 2 (Finite holomorphic atlas):** The `HolomorphicAtlas` structure packaging a finite cover
  by concentric coordinate balls and a subordinate smooth partition of unity, chart-level cutoffs
  and bump functions (`ψChart`, `bump`), transition cutoffs (`transCutoffGen_props`), forward
  push of compactly supported chart functions (`pushChart`), and existence on compact Hausdorff
  complex manifolds (`exists_holomorphicAtlas`).
-/

public section
noncomputable section

open Bundle Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold NNReal Topology BoundedContinuousFunction Convolution
open scoped TauCeti.ComplexManifold

namespace TauCeti

/-! ### Part 1: Euclidean Hölder, cutoff, change-of-charts, and log helpers -/
section EuclideanHelpers

theorem continuous_finsetSum {X ι : Type*} [TopologicalSpace X] {s : Finset ι} {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
variable {E : Type*} [NormedAddCommGroup E]
theorem continuous_holderEval {α : ℝ≥0} (z : E) : Continuous (fun f : HolderSpace α E ℝ ↦ f z) :=
  (HolderSpace.evalCLM z).continuous.congr fun f ↦ HolderSpace.evalCLM_apply z f

/-- Pointwise multiplication on `HolderSpace α E ℝ` as a bilinear continuous map. -/
abbrev holderMulCLM {α : ℝ≥0} : HolderSpace α E ℝ →L[ℝ] HolderSpace α E ℝ →L[ℝ] HolderSpace α E ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).compHolder₂

theorem norm_holderMulCLM_le {α : ℝ≥0} (f g : HolderSpace α E ℝ) : ‖holderMulCLM f g‖ ≤ ‖f‖ * ‖g‖ :=
  ((holderMulCLM (E := E) (α := α)).le_opNorm₂ f g).trans <| by
    have h2 : ‖holderMulCLM (E := E) (α := α)‖ ≤ 1 :=
      ((ContinuousLinearMap.mul ℝ ℝ).norm_compHolder₂_le).trans
        (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
    nlinarith [mul_nonneg (norm_nonneg f) (norm_nonneg g)]

private def postcompCLMHolder {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {α : ℝ≥0} (L : Y →L[ℝ] Z)
    (A : HolderSpace α E Y) : HolderSpace α E Z :=
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup (fun z ↦ L (A z))
    (L.continuous.comp A.continuous)
      (‖L‖ * ‖A‖) fun z ↦ (L.le_opNorm (A z)).trans
        (mul_le_mul_of_nonneg_left (A.norm_apply_le z) (norm_nonneg L)))
    ⟨‖L‖₊ * ‖A‖₊, holderOnWith_univ.1 <| HolderOnWith.of_dist_le fun x _ y _ ↦
      (L.lipschitzWith.dist_le_mul (A x) (A y)).trans
        ((mul_le_mul_of_nonneg_left (A.holderWith_nnnorm.dist_le x y)
        (NNReal.coe_nonneg _)).trans_eq (by push_cast; ring))⟩

private theorem postcompCLMHolder_apply {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {α : ℝ≥0} (L : Y →L[ℝ] Z) (A : HolderSpace α E Y)
    (z : E) :
    postcompCLMHolder L A z = L (A z) := HolderSpace.ofBoundedContinuousFunction_apply _ _ z

private theorem exists_lsmulHolder {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {α : ℝ≥0}
    (a : HolderSpace α E ℝ) (B : HolderSpace α E Y) :
    ∃ C : HolderSpace α E Y, ∀ z, C z = a z • B z :=
  ⟨(ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ a B,
    fun z ↦ by simp only [ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.lsmul_apply]⟩

private def compCutoffCLM_of_exists {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F]
    (ev : F → E → ℝ) (hev_inj : Function.Injective ev)
      (hev_add : ∀ f g z, ev (f + g) z = ev f z + ev g z)
    (hev_smul : ∀ (c : ℝ) f z, ev (c • f) z = c * ev f z)
      (hev_cont : ∀ z, Continuous fun f : F ↦ ev f z)
    (τ : E → E) (φ : E → ℝ) (hex : ∀ g : F, ∃ h : F, ∀ z, ev h z = φ z * ev g (τ z)) : F →L[ℝ] F :=
  let L : F →ₗ[ℝ] F :=
    { toFun := fun g ↦ (hex g).choose
      map_add' := fun g₁ g₂ ↦ hev_inj <| funext fun z ↦ by
        rw [hev_add, (hex _).choose_spec, (hex _).choose_spec, (hex _).choose_spec, hev_add,
          mul_add]
      map_smul' := fun c g ↦ hev_inj <| funext fun z ↦ by
        rw [RingHom.id_apply, hev_smul, (hex _).choose_spec, (hex _).choose_spec, hev_smul,
          mul_left_comm] }
  ContinuousLinearMap.ofSeqClosedGraph (g := L) fun u g w hug hw ↦ hev_inj <| funext fun z ↦
    tendsto_nhds_unique (((hev_cont z).tendsto w).comp hw) <| by
      have heq : ((fun f ↦ ev f z) ∘ ⇑L ∘ u) = fun n ↦ φ z * ev (u n) (τ z) :=
        funext fun n ↦ (hex (u n)).choose_spec z
      have hlim : ev (L g) z = φ z * ev g (τ z) := (hex g).choose_spec z
      rw [heq, hlim]; exact tendsto_const_nhds.mul (((hev_cont (τ z)).tendsto g).comp hug)

theorem exists_holderInv {α : ℝ≥0} (g : HolderSpace α E ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ z, δ ≤ g z) :
    ∃ gi : HolderSpace α E ℝ, (∀ z, gi z = (g z)⁻¹) ∧ ‖gi‖ ≤ δ⁻¹ + δ⁻¹ ^ 2 * ‖g‖ := by
  have hsup (z : E) : ‖(g z)⁻¹‖ ≤ δ⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hδ.trans_le (hg z)))]; exact inv_anti₀ hδ (hg z)
  let C : ℝ≥0 := ⟨δ⁻¹ ^ 2, by positivity⟩
  have hhol : HolderWith (C * ‖g‖₊) α (fun z ↦ (g z)⁻¹) :=
    holderOnWith_univ.1 <| HolderOnWith.of_dist_le fun x _ y _ ↦ by
    rw [Real.dist_eq, inv_sub_inv (hδ.trans_le (hg x)).ne' (hδ.trans_le (hg y)).ne', abs_div,
      abs_mul, abs_of_pos (hδ.trans_le (hg x)), abs_of_pos (hδ.trans_le (hg y)), div_eq_inv_mul]
    have hden : δ ^ 2 ≤ g x * g y := by
      rw [sq]; exact mul_le_mul (hg x) (hg y) hδ.le (hδ.trans_le (hg x)).le
    have hgd : |g y - g x| ≤ ‖g‖ * dist x y ^ (α : ℝ) := by
      simpa [Real.dist_eq, abs_sub_comm] using g.holderWith_nnnorm.dist_le x y
    exact (mul_le_mul (inv_anti₀ (sq_pos_of_pos hδ) hden) hgd (abs_nonneg _)
      (by positivity)).trans_eq
      (by rw [NNReal.coe_mul, coe_nnNorm]; change _ = (δ⁻¹ ^ 2 * ‖g‖) * _; rw [inv_pow]; ring)
  let gi := HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup (fun z ↦ (g z)⁻¹)
    (g.continuous.inv₀ fun z ↦ (hδ.trans_le (hg z)).ne') δ⁻¹ hsup) hhol.memHolder
  have hgi_eq (z : E) : gi z = (g z)⁻¹ := HolderSpace.ofBoundedContinuousFunction_apply _ _ z
  exact ⟨gi, hgi_eq, (HolderSpace.norm_le_of_norm_le_of_holderWith (inv_nonneg.mpr hδ.le)
    (fun z ↦ by rw [hgi_eq]; exact hsup z)
    (by rwa [show (gi : E → ℝ) = fun z ↦ (g z)⁻¹ from funext hgi_eq])).trans_eq
      (by rw [NNReal.coe_mul, coe_nnNorm]; rfl)⟩

private theorem exists_holderLog {α : ℝ≥0} (g : HolderSpace α E ℝ) :
    ∃ l : HolderSpace α E ℝ, (∃ δ > 0, ∀ z, δ ≤ g z) → ∀ z, l z = Real.log (g z) := by
  classical by_cases hg : ∃ δ > 0, ∀ z, δ ≤ g z
  · obtain ⟨δ, hδ, hgd⟩ := hg
    have hsup (z : E) : ‖Real.log (g z)‖ ≤ max |Real.log δ| |Real.log (‖g‖ + 1)| := by
      rw [Real.norm_eq_abs, abs_le]
      have h1 : Real.log δ ≤ Real.log (g z) := Real.log_le_log hδ (hgd z)
      have h2 : Real.log (g z) ≤ Real.log (‖g‖ + 1) :=
        Real.log_le_log (hδ.trans_le (hgd z))
          (by
            have hle := g.norm_apply_le z
            rw [Real.norm_eq_abs] at hle
            linarith [le_abs_self (g z)])
      exact ⟨by
          linarith [neg_abs_le (Real.log δ), le_max_left |Real.log δ| |Real.log (‖g‖ + 1)|],
          by
            linarith [le_abs_self (Real.log (‖g‖ + 1)),
              le_max_right |Real.log δ| |Real.log (‖g‖ + 1)|]⟩
    let C : ℝ≥0 := ⟨δ⁻¹, by positivity⟩
    have hhol : HolderWith (C * ‖g‖₊) α (fun z ↦ Real.log (g z)) :=
      holderOnWith_univ.1 <| HolderOnWith.of_dist_le fun x _ y _ ↦ by
      have hmvt : ∀ {a b : ℝ}, δ ≤ a → δ ≤ b → |Real.log b - Real.log a| ≤ δ⁻¹ * |b - a| := by
        intro a b ha hb; wlog hab : a ≤ b generalizing a b
        · rw [abs_sub_comm, abs_sub_comm b a]; exact this hb ha (le_of_not_ge hab)
        simpa [Real.norm_eq_abs] using (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
          (fun t (ht : t ∈ Icc a b) ↦ Real.differentiableAt_log (hδ.trans_le (ha.trans ht.1)).ne')
          (fun t
            (ht : t ∈ Icc a b) ↦ by
              rw [Real.deriv_log, Real.norm_eq_abs,
                abs_of_pos (inv_pos.mpr (hδ.trans_le (ha.trans ht.1)))]
              exact inv_anti₀ hδ (ha.trans ht.1))
          (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
      have hgd' : |g x - g y| ≤ ‖g‖ * dist x y ^ (α : ℝ) := by
        simpa [Real.dist_eq] using g.holderWith_nnnorm.dist_le x y
      rw [Real.dist_eq, NNReal.coe_mul, coe_nnNorm, mul_assoc]
      exact (hmvt (hgd y) (hgd x)).trans (by change δ⁻¹ * _ ≤ δ⁻¹ * _; gcongr)
    exact ⟨HolderSpace.ofBoundedContinuousFunction
      (BoundedContinuousFunction.ofNormedAddCommGroup (fun z ↦ Real.log (g z))
      (g.continuous.log fun z ↦ (hδ.trans_le (hgd z)).ne')
        (max |Real.log δ| |Real.log (‖g‖ + 1)|) hsup) hhol.memHolder,
        fun _ z ↦ HolderSpace.ofBoundedContinuousFunction_apply _ _ z⟩
  · exact ⟨0, fun h ↦ False.elim (hg h)⟩

/-- Logarithm on strictly positive functions in `HolderSpace α E ℝ`. -/
def holderLog {α : ℝ≥0} (g : HolderSpace α E ℝ) : HolderSpace α E ℝ := (exists_holderLog g).choose

theorem holderLog_apply {α : ℝ≥0} {g : HolderSpace α E ℝ} (hg : ∃ δ > 0, ∀ z, δ ≤ g z)
    (z : E) : holderLog g z = Real.log (g z) := (exists_holderLog g).choose_spec hg z

theorem hasStrictFDerivAt_holderLog {α : ℝ≥0} (hα0 : 0 < α) {g₀ : HolderSpace α E ℝ} {c : ℝ}
    (hc : 0 < c) (hg₀ : ∀ z, c ≤ g₀ z) :
    ∃ g₀inv : HolderSpace α E ℝ, (∀ z, g₀inv z = (g₀ z)⁻¹) ∧ HasStrictFDerivAt
      (holderLog (α := α) (E := E)) (holderMulCLM g₀inv) g₀ := by
  obtain ⟨g₀inv, hg₀inv_eq, _⟩ := exists_holderInv g₀ hc hg₀; refine ⟨g₀inv, hg₀inv_eq, ?_⟩
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  let M : ℝ := ((c / 2)⁻¹ + (c / 2)⁻¹ ^ 2 * (‖g₀‖ + c / 2)) * ‖g₀inv‖
  let r : ℝ := min (c / 2) (ε / (4 * (M + 1)))
  filter_upwards [Metric.ball_mem_nhds (g₀, g₀)
    (show 0 < r from lt_min (half_pos hc) (div_pos hε (by positivity)))] with ⟨g₁, g₂⟩ hp
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
  have hg₁_d : ‖g₁ - g₀‖ < r := by simpa [dist_eq_norm] using hp.1
  have hg₂_d : ‖g₂ - g₀‖ < r := by simpa [dist_eq_norm] using hp.2
  have hg_c (g : HolderSpace α E ℝ) (hd : ‖g - g₀‖ < r) (z : E) : c / 2 ≤ g z := by
    have h := ((g - g₀).norm_apply_le z).trans (hd.le.trans (min_le_left _ _))
    rw [HolderSpace.sub_apply, Real.norm_eq_abs] at h
    linarith [(abs_sub_le_iff.mp h).2, hg₀ z]
  let gt (t : ℝ) : HolderSpace α E ℝ := (1 - t) • g₂ + t • g₁
  have hgt_c (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : E) : c / 2 ≤ gt t z := by
    simp only [gt, HolderSpace.add_apply, HolderSpace.smul_apply, smul_eq_mul]
    nlinarith [ht.1, ht.2, hg_c g₁ hg₁_d z, hg_c g₂ hg₂_d z]
  have hqt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∃ q : HolderSpace α E ℝ,
    (∀ z, q z = (gt t z)⁻¹ - (g₀ z)⁻¹) ∧ ‖q‖ ≤ M * (‖g₁ - g₀‖ + ‖g₂ - g₀‖) := by
    obtain ⟨gti, hgti_eq, hgti_n⟩ := exists_holderInv (gt t) (half_pos hc) (hgt_c t ht)
    have hcvx : ‖gt t - g₀‖ ≤ (1 - t) * ‖g₂ - g₀‖ + t * ‖g₁ - g₀‖ := by
      rw [show gt t - g₀ = (1 - t) • (g₂ - g₀) + t • (g₁ - g₀) by ext z; simp [gt]; ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg ht.1]
    have hdiff : ‖g₀ - gt t‖ ≤ ‖g₁ - g₀‖ + ‖g₂ - g₀‖ := by
      rw [norm_sub_rev]; nlinarith [ht.1, ht.2, norm_nonneg (g₁ - g₀), norm_nonneg (g₂ - g₀)]
    have hgn : ‖gt t‖ ≤ ‖g₀‖ + c / 2 := by
      linarith [show ‖gt t - g₀‖ ≤ c / 2
        by
          nlinarith [ht.1, ht.2, hg₁_d.le.trans (min_le_left _ _),
            hg₂_d.le.trans (min_le_left _ _)],
        show ‖gt t‖ ≤ ‖gt t - g₀‖ + ‖g₀‖ by simpa using norm_add_le (gt t - g₀) g₀]
    refine ⟨holderMulCLM (holderMulCLM gti g₀inv) (g₀ - gt t), fun z ↦ ?_,
      ((norm_holderMulCLM_le _ _).trans (mul_le_mul_of_nonneg_right (norm_holderMulCLM_le _ _)
        (norm_nonneg _))).trans
        (by dsimp only [M]; have : ‖gti‖ ≤ (c / 2)⁻¹ + (c / 2)⁻¹ ^ 2 * (‖g₀‖ + c / 2) :=
          hgti_n.trans (by gcongr); gcongr)⟩
    simp only [ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.mul_apply',
      HolderSpace.sub_apply, hgti_eq, hg₀inv_eq]
    have h1 := ((half_pos hc).trans_le (hgt_c t ht z)).ne'
    have h2 := (hc.trans_le (hg₀ z)).ne'
    field_simp [h1, h2]
  let Q (z : E) : ℝ := ∫ t in (0 : ℝ)..1, ((gt t z)⁻¹ - (g₀ z)⁻¹)
  have hQ_cont_t (z : E) : ContinuousOn (fun t : ℝ ↦ (gt t z)⁻¹ - (g₀ z)⁻¹) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ContinuousOn.sub (ContinuousOn.inv₀
      (by
        rw [show (fun t : ℝ ↦ gt t z) = fun t ↦ (1 - t) * g₂ z + t * g₁ z by ext t; simp [gt]]
        fun_prop) fun t ht ↦ ((half_pos hc).trans_le (hgt_c t ht z)).ne') continuousOn_const
  let Bq : ℝ≥0 := ⟨M * (‖g₁ - g₀‖ + ‖g₂ - g₀‖), by positivity⟩
  have hQ_sup (z : E) : ‖Q z‖ ≤ (Bq : ℝ) := by
    simpa [Q] using intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t : ℝ ↦ (gt t z)⁻¹ - (g₀ z)⁻¹) (a := (0 : ℝ)) (b := 1) (C := (Bq : ℝ)) fun t ht ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      obtain ⟨q, hq_eq, hq_n⟩ := hqt t ⟨ht.1.le, ht.2⟩
      rw [← hq_eq z]
      exact (q.norm_apply_le z).trans hq_n
  have hQ_hol : HolderWith Bq α Q := holderOnWith_univ.1 <| HolderOnWith.of_dist_le fun x _ y _ ↦ by
    rw [Real.dist_eq, ← intervalIntegral.integral_sub (hQ_cont_t x).intervalIntegrable
      (hQ_cont_t y).intervalIntegrable]
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t : ℝ ↦ ((gt t x)⁻¹ - (g₀ x)⁻¹) - ((gt t y)⁻¹ - (g₀ y)⁻¹)) (a := (0 : ℝ)) (b := 1)
        (C := (Bq : ℝ) * dist x y ^ (α : ℝ)) fun t ht ↦ by
        rw [uIoc_of_le zero_le_one] at ht; obtain ⟨q, hq_eq, hq_n⟩ := hqt t ⟨ht.1.le, ht.2⟩
        rw [← hq_eq x, ← hq_eq y, ← dist_eq_norm]
        exact (q.holderWith_nnnorm.dist_le x y).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hq_n) (by positivity))
  let QH : HolderSpace α E ℝ :=
    HolderSpace.ofBoundedContinuousFunction
      (BoundedContinuousFunction.ofNormedAddCommGroup Q (hQ_hol.continuous hα0) (Bq : ℝ) hQ_sup)
      hQ_hol.memHolder
  have hQH_eq (z : E) : QH z = Q z := HolderSpace.ofBoundedContinuousFunction_apply _ _ z
  have hQH_norm : ‖QH‖ ≤ 2 * (Bq : ℝ) :=
    (HolderSpace.norm_le_of_norm_le_of_holderWith Bq.coe_nonneg
      (fun z ↦ by rw [hQH_eq]; exact hQ_sup z)
      (by rwa [show (QH : E → ℝ) = Q from funext hQH_eq])).trans_eq (two_mul _).symm
  rw [show holderLog g₁ - holderLog g₂ - holderMulCLM g₀inv (g₁ - g₂) = holderMulCLM QH (g₁ - g₂) by
    ext z
    simp only [HolderSpace.sub_apply, ContinuousLinearMap.compHolder₂_apply,
      ContinuousLinearMap.mul_apply',
      holderLog_apply ⟨c / 2, half_pos hc, hg_c g₁ hg₁_d⟩ z,
        holderLog_apply ⟨c / 2, half_pos hc, hg_c g₂ hg₂_d⟩ z, hQH_eq z, hg₀inv_eq z]
    have hint : IntervalIntegrable (fun t : ℝ ↦ (gt t z)⁻¹ * (g₁ z - g₂ z)) volume 0 1 :=
      ((((hQ_cont_t z).add (continuousOn_const (c := (g₀ z)⁻¹))).congr
        fun t _ ↦ by simp only [Pi.add_apply]; ring).mul continuousOn_const).intervalIntegrable
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ Real.log (gt s z))
      ((gt t z)⁻¹ * (g₁ z - g₂ z)) t := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      have hlin : HasDerivAt (fun s : ℝ ↦ gt s z) (g₁ z - g₂ z) t := by
        rw [show (fun s : ℝ ↦ gt s z) = fun s ↦ g₂ z + s * (g₁ z - g₂ z) by ext s; simp [gt]; ring]
        simpa using ((hasDerivAt_id t).mul_const (g₁ z - g₂ z)).const_add (g₂ z)
      simpa [div_eq_inv_mul, mul_comm] using hlin.log ((half_pos hc).trans_le (hgt_c t ht z)).ne'
    have hftc : ∫ t in (0 : ℝ)..1, (gt t z)⁻¹ * (g₁ z - g₂ z) = Real.log (g₁ z) - Real.log (g₂ z) :=
      by
      simpa [gt] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [show Q z * (g₁ z - g₂ z) = (∫ t in (0 : ℝ)..1, (gt t z)⁻¹ * (g₁ z - g₂ z)) - (g₀ z)⁻¹ *
      (g₁ z - g₂ z) by
      simp only [Q, ← intervalIntegral.integral_mul_const, sub_mul]
      rw [intervalIntegral.integral_sub hint
        (continuousOn_const (c := (g₀ z)⁻¹ * (g₁ z - g₂ z))).intervalIntegrable,
        intervalIntegral.integral_const]
      simp, hftc]]
  have hsum : ‖g₁ - g₀‖ + ‖g₂ - g₀‖ ≤ 2 * (ε / (4 * (M + 1))) := by
    linarith [hg₁_d.le.trans (min_le_right _ _), hg₂_d.le.trans (min_le_right _ _)]
  have hM1 : M + 1 ≠ 0 := by positivity
  exact (norm_holderMulCLM_le QH (g₁ - g₂)).trans (mul_le_mul_of_nonneg_right (hQH_norm.trans
    (calc 2 * (Bq : ℝ) = 2 * M * (‖g₁ - g₀‖ + ‖g₂ - g₀‖) := by change 2 * (M * _) = _; ring
      _ ≤ 2 * (M + 1) * (2 * (ε / (4 * (M + 1)))) := by gcongr; linarith
      _ = ε := by field_simp [hM1]; ring)) (norm_nonneg _))

private theorem isCompact_closure_range_of_holder {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {K : Set E} (hK : IsCompact K) {α : ℝ≥0} (hα0 : 0 < α) {R : ℝ} (hR_nn : 0 ≤ R)
      {f : ℕ → (E →ᵇ Y)}
    (hbd : ∀ n z, ‖f n z‖ ≤ R) (hhol : ∀ n x y, dist (f n x) (f n y) ≤ R * dist x y ^ (α : ℝ)) :
    IsCompact (closure (range fun n ↦ (f n).compContinuous
      ⟨Subtype.val, continuous_subtype_val⟩ : Set (K →ᵇ Y))) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : Y) R)
    (isCompact_closedBall 0 R) _
    (by rintro _ x ⟨n, rfl⟩; rw [mem_closedBall_zero_iff]; exact hbd n x.1) fun x ↦
    Metric.equicontinuousAt_iff.2 fun ε hε ↦
      ⟨(ε / (R + 1)) ^ ((α : ℝ)⁻¹), Real.rpow_pos_of_pos (by positivity) _,
      fun y hy ⟨_, ⟨n, rfl⟩⟩ ↦ by
      have hpow : dist x.1 y.1 ^ (α : ℝ) < ε / (R + 1) := by
        have h1 := Real.rpow_lt_rpow dist_nonneg
          (show dist x.1 y.1 < (ε / (R + 1)) ^ ((α : ℝ)⁻¹) by rwa [dist_comm])
          (NNReal.coe_pos.mpr hα0)
        rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (NNReal.coe_pos.mpr hα0).ne',
          Real.rpow_one] at h1
      calc dist (f n x.1) (f n y.1) ≤ R * dist x.1 y.1 ^ (α : ℝ) := hhol n x.1 y.1
        _ ≤ (R + 1) * dist x.1 y.1 ^ (α : ℝ) := by gcongr; linarith
        _ < (R + 1) * (ε / (R + 1)) := by gcongr
        _ = ε := by field_simp⟩

theorem cauchySeq_of_restrict {Y : Type*} [NormedAddCommGroup Y] {K : Set E} {f : ℕ → (E →ᵇ Y)}
    (hzero : ∀ n, ∀ z ∉ K, f n z = 0) (hc : CauchySeq
      (fun n ↦ (f n).compContinuous ⟨Subtype.val, continuous_subtype_val⟩ : ℕ → (K →ᵇ Y))) :
      CauchySeq f :=
  Metric.cauchySeq_iff.2 fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn ↦ ((BoundedContinuousFunction.dist_le (half_pos hε).le).2
      fun z ↦ ?_).trans_lt (half_lt_self hε)⟩
    by_cases hz : z ∈ K
    · exact (BoundedContinuousFunction.dist_coe_le_dist (⟨z, hz⟩ : K)).trans (hN m hm n hn).le
    · simp [hzero m z hz, hzero n z hz, (half_pos hε).le]

private theorem exists_holder_limit_of_tendsto {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {α : ℝ≥0} {R : ℝ}
    {u : ℕ → HolderSpace α E Y} (hbd : ∀ n, ‖u n‖ ≤ R) {v : E →ᵇ Y}
      (hv : Tendsto (fun k ↦ (u k).toBoundedContinuousFunction) atTop (𝓝 v)) :
    ∃ w : HolderSpace α E Y, ‖w‖ ≤ R ∧ w.toBoundedContinuousFunction = v := by
  have hlim_n := (continuous_norm.tendsto v).comp hv
  have hRsub : 0 ≤ R - ‖v‖ :=
    sub_nonneg.mpr <| le_of_tendsto hlim_n
      (Eventually.of_forall fun k ↦ (HolderSpace.norm_toBoundedContinuousFunction_le _).trans
      (hbd k))
  have hH' : HolderWith ⟨R - ‖v‖, hRsub⟩ α (v : E → Y) :=
    holderOnWith_univ.1 <| HolderOnWith.of_dist_le fun x _ y _ ↦ le_of_tendsto_of_tendsto
      ((((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto v).comp hv).dist
        (((BoundedContinuousFunction.evalCLM ℝ y).continuous.tendsto v).comp hv))
      ((tendsto_const_nhds.sub hlim_n).mul tendsto_const_nhds) (Eventually.of_forall fun k ↦ by
        dsimp only [Function.comp_apply]
        rw [BoundedContinuousFunction.evalCLM_apply, BoundedContinuousFunction.evalCLM_apply,
          HolderSpace.toBoundedContinuousFunction_apply,
          HolderSpace.toBoundedContinuousFunction_apply]
        have htot : ‖u k‖ ≤ R := hbd k
        rw [HolderSpace.norm_def, show ((u k).toBoundedContinuousFunction : E → Y) = u k
          from funext (u k).toBoundedContinuousFunction_apply] at htot
        exact ((u k).holderWith.dist_le x y).trans
          (mul_le_mul_of_nonneg_right
          (by
            linarith : (nnHolderNorm α (u k : E → Y) : ℝ) ≤ R -
            ‖(u k).toBoundedContinuousFunction‖) (by positivity)))
  refine ⟨HolderSpace.ofBoundedContinuousFunction v hH'.memHolder, ?_,
    HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction v hH'.memHolder⟩
  rw [HolderSpace.norm_def, HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
  have hhh : (nnHolderNorm α (v : E → Y) : ℝ) ≤ R - ‖v‖ := (by exact_mod_cast hH'.nnholderNorm_le)
  linarith

/-- Construct a `HolderSpace` element on a subset `s` from uniform and Hölder bounds. -/
def mkHolderOnSub {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {α : ℝ≥0} {s : Set E}
    (g : E → Y) (hc : ContinuousOn g s) (M : ℝ) (hM : ∀ z ∈ s, ‖g z‖ ≤ M) (K : ℝ≥0)
      (hK : HolderOnWith K α g s) : HolderSpace α s Y :=
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup (fun z : s ↦ g z.1) hc.domRestrict (max M 0)
    fun z ↦ (hM z.1 z.2).trans (le_max_left _ _))
    ⟨K, holderOnWith_univ.1 <| HolderOnWith.of_dist_le fun x _ y _ ↦ hK.dist_le x.2 y.2⟩

theorem mkHolderOnSub_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {α : ℝ≥0}
    {s : Set E}
    (g : E → Y) (hc : ContinuousOn g s) (M : ℝ) (hM : ∀ z ∈ s, ‖g z‖ ≤ M) (K : ℝ≥0)
      (hK : HolderOnWith K α g s) (z : s) :
    mkHolderOnSub g hc M hM K hK z = g z.1 := HolderSpace.ofBoundedContinuousFunction_apply _ _ z

theorem norm_mkHolderOnSub_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {α : ℝ≥0}
    {s : Set E}
    (g : E → Y) (hc : ContinuousOn g s) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ z ∈ s, ‖g z‖ ≤ M) (K : ℝ≥0)
      (hK : HolderOnWith K α g s) :
    ‖mkHolderOnSub g hc M hM K hK‖ ≤ M + (K : ℝ) :=
  HolderSpace.norm_le_of_norm_le_of_holderWith hM0
    (fun z ↦ by rw [mkHolderOnSub_apply]; exact hM z.1 z.2)
    (holderOnWith_univ.1 <| HolderOnWith.of_dist_le
      fun x _ y _ ↦ by
        rw [mkHolderOnSub_apply, mkHolderOnSub_apply, Subtype.dist_eq]; exact hK.dist_le x.2 y.2)

private theorem exists_bilinExtendByZero {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃]
    [NormedSpace ℝ F₃]
    {α : ℝ≥0} {s : Set E} (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (hB : ‖B‖ ≤ 1)
      (a : supportedHolderSubmodule α s (Y := F₂)) (b : HolderSpace α s F₁) :
    ∃ T : HolderSpace α E F₃, ‖T‖ ≤ ‖a‖ * ‖b‖ ∧ (∀ z (hz : z ∈ s), T z = B (b ⟨z, hz⟩) (a.1 z)) ∧
      (∀ z, z ∉ s → T z = 0) :=
  ⟨(B.compHolder₂ExtendByZero a b).1, ((B.compHolder₂ExtendByZero a).le_opNorm b).trans
    (mul_le_mul_of_nonneg_right ((B.norm_compHolder₂ExtendByZero_le a).trans
    (by nlinarith [norm_nonneg a])) (norm_nonneg b)),
    fun _ hz ↦ ContinuousLinearMap.compHolder₂ExtendByZero_apply_of_mem B a b hz,
      fun _ hz ↦ ContinuousLinearMap.compHolder₂ExtendByZero_apply_of_notMem B a b hz⟩

theorem exists_lsmulExtendByZero {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {α : ℝ≥0}
    {s : Set E}
    (a : supportedHolderSubmodule α s (Y := Y)) (b : HolderSpace α s ℝ) :
    ∃ T : HolderSpace α E Y, ‖T‖ ≤ ‖a‖ * ‖b‖ ∧ (∀ z (hz : z ∈ s), T z = b ⟨z, hz⟩ • a.1 z) ∧
      (∀ z, z ∉ s → T z = 0) :=
  exists_bilinExtendByZero (ContinuousLinearMap.lsmul ℝ ℝ (E := Y))
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun c ↦ by
        rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun y ↦ by
          simp [norm_smul]) a b

theorem exists_lsmulFlipExtendByZero {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {α : ℝ≥0}
    {s : Set E}
    (a : supportedHolderSubmodule α s (Y := ℝ)) (b : HolderSpace α s Y) :
    ∃ T : HolderSpace α E Y, ‖T‖ ≤ ‖a‖ * ‖b‖ ∧ (∀ z (hz : z ∈ s), T z = a.1 z • b ⟨z, hz⟩) ∧
      (∀ z, z ∉ s → T z = 0) :=
  exists_bilinExtendByZero (ContinuousLinearMap.lsmul ℝ ℝ (E := Y)).flip
    (by
      rw [ContinuousLinearMap.opNorm_flip]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun y ↦ by simp [norm_smul]) a b
variable [NormedSpace ℝ E]
theorem continuous_c2Eval {α : ℝ≥0} (z : E) : Continuous (fun f : C2HolderSpace α E ℝ ↦ f z) :=
  ((BoundedContinuousFunction.evalCLM ℝ z).comp C2HolderSpace.valueL).continuous.congr fun f ↦ by
    simp [C2HolderSpace.valueL_apply, C2HolderSpace.toBoundedContinuousFunction_apply]

theorem memHolder_of_hasFDerivAt_bcf {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {α : ℝ≥0}
    (hα : α ≤ 1)
    (f : E →ᵇ Y) (f' : E →ᵇ (E →L[ℝ] Y)) (hf : ∀ x, HasFDerivAt f (f' x) x) : MemHolder α
      (f : E → Y) :=
  (holderWith_of_norm_le_of_norm_fderiv_le (N₀ := ‖f‖₊) (N₁ := ‖f'‖₊) hα
    (fun x ↦ (hf x).differentiableAt)
    (fun x ↦ by simpa using f.norm_coe_le_norm x)
      (fun x ↦ by rw [(hf x).fderiv]; simpa using f'.norm_coe_le_norm x)).memHolder

theorem holderOnWith_of_convex_fderiv_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {α : ℝ≥0} (hα : α ≤ 1)
    {s : Set E} (hs : Convex ℝ s) {f : E → Y} {N₀ N₁ : ℝ≥0} (hd : ∀ z ∈ s, DifferentiableAt ℝ f z)
      (h0 : ∀ z ∈ s, ‖f z‖ ≤ N₀) (h1 : ∀ z ∈ s, ‖fderiv ℝ f z‖ ≤ N₁) :
    HolderOnWith (N₁ + 2 * N₀) α f s :=
  HolderOnWith.of_dist_le fun x hx y hy ↦ by
    by_cases hxy : dist x y ≤ 1
    · have hlip : dist (f x) (f y) ≤ (N₁ : ℝ) * dist x y := by
        simpa [dist_eq_norm] using hs.norm_image_sub_le_of_norm_fderiv_le hd h1 hy hx
      have hpow : dist x y ≤ dist x y ^ (α : ℝ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hxy α.coe_nonneg
          hα
      exact hlip.trans ((mul_le_mul_of_nonneg_left hpow N₁.coe_nonneg).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (le_self_add : N₁ ≤ N₁ + 2 * N₀))
        (by positivity)))
    · push Not at hxy
      calc
        dist (f x) (f y) ≤ 2 * (N₀ : ℝ) * 1 := by
          linarith [dist_le_norm_add_norm (f x) (f y), h0 x hx, h0 y hy]
        _ ≤ 2 * (N₀ : ℝ) * dist x y ^ (α : ℝ) := by
            gcongr; exact Real.one_le_rpow hxy.le α.coe_nonneg
        _ ≤ ((N₁ + 2 * N₀ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by gcongr; exact_mod_cast le_add_self

/-- Embed a compactly supported smooth function into `HolderSpace α E Y`. -/
def contDiffCompactToHolder {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {α : ℝ≥0}
    (hα : α ≤ 1) {f : E → Y} (hf : ContDiff ℝ ∞ f)
    (hsupp : HasCompactSupport f) : HolderSpace α E Y :=
  let h0 := hsupp.exists_bound_of_continuous hf.continuous
  let h1 := (hsupp.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    ((hf.of_le (by simp)).continuous_fderiv one_ne_zero)
  let fb := BoundedContinuousFunction.ofNormedAddCommGroup f hf.continuous (max h0.choose 0)
    fun x ↦ (h0.choose_spec x).trans (le_max_left _ _)
  let fb' := BoundedContinuousFunction.ofNormedAddCommGroup (fderiv ℝ f)
    ((hf.of_le (by simp)).continuous_fderiv one_ne_zero) (max h1.choose 0) fun x ↦
    (h1.choose_spec x).trans (le_max_left _ _)
  HolderSpace.ofBoundedContinuousFunction fb
    (memHolder_of_hasFDerivAt_bcf hα fb fb' fun x ↦ (hf.differentiable (by simp) x).hasFDerivAt)

theorem contDiffCompactToHolder_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {α : ℝ≥0} (hα : α ≤ 1) {f : E → Y} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) (x : E) :
    contDiffCompactToHolder hα hf hsupp x = f x :=
      HolderSpace.ofBoundedContinuousFunction_apply _ _ x

/-- Embed a compactly supported smooth real function into `C2HolderSpace α E ℝ`. -/
def contDiffCompactToC2Holder {α : ℝ≥0} (hα : α ≤ 1) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsupp : HasCompactSupport f) : C2HolderSpace α E ℝ :=
  let h1 := hf.fderiv_right (m := ∞) (by simp); let h2 := h1.fderiv_right (m := ∞) (by simp)
  let g0 := contDiffCompactToHolder hα hf hsupp
  let g1 := contDiffCompactToHolder hα h1 (hsupp.fderiv (𝕜 := ℝ))
  C2HolderSpace.mk g0.toBoundedContinuousFunction g1.toBoundedContinuousFunction
    (contDiffCompactToHolder hα h2 ((hsupp.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)))
    (fun x ↦
      by
        rw [show (g0.toBoundedContinuousFunction : E → ℝ) = f from funext
          fun z ↦ by
            rw [HolderSpace.toBoundedContinuousFunction_apply, contDiffCompactToHolder_apply],
              HolderSpace.toBoundedContinuousFunction_apply, contDiffCompactToHolder_apply]
        exact (hf.differentiable (by simp) x).hasFDerivAt)
    (fun x ↦
      by
        rw [show (g1.toBoundedContinuousFunction : E → E →L[ℝ] ℝ) = fderiv ℝ f from funext
          fun z ↦ by
            rw [HolderSpace.toBoundedContinuousFunction_apply, contDiffCompactToHolder_apply],
              contDiffCompactToHolder_apply]
        exact (h1.differentiable (by simp) x).hasFDerivAt)

theorem contDiffCompactToC2Holder_apply {α : ℝ≥0} (hα : α ≤ 1) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsupp : HasCompactSupport f) (x : E) :
    contDiffCompactToC2Holder hα hf hsupp x = f x := by
      rw [← C2HolderSpace.toBoundedContinuousFunction_apply, contDiffCompactToC2Holder,
        C2HolderSpace.toBoundedContinuousFunction_mk,
        HolderSpace.toBoundedContinuousFunction_apply, contDiffCompactToHolder_apply]

private theorem exists_compHolder_post {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {α : ℝ≥0} (A : HolderSpace α E (Y →L[ℝ] Z))
    (B : HolderSpace α E (E →L[ℝ] Y)) :
    ∃ C : HolderSpace α E (E →L[ℝ] Z), ∀ z v, C z v = A z (B z v) :=
      ⟨(ContinuousLinearMap.compL ℝ E Y Z).compHolder₂ A B,
        fun z v ↦ by
          simp only [ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.compL_apply,
            ContinuousLinearMap.comp_apply]⟩

private theorem exists_smulRightHolder {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {α : ℝ≥0} (A : HolderSpace α E (E →L[ℝ] ℝ)) (B : HolderSpace α E Y) :
    ∃ C : HolderSpace α E (E →L[ℝ] Y), ∀ z v, C z v = A z v • B z :=
      ⟨(ContinuousLinearMap.smulRightL ℝ E Y).compHolder₂ A B,
        fun z v ↦ by
          simp only [ContinuousLinearMap.compHolder₂_apply,
            ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply]⟩

private theorem exists_f2H_chain {α : ℝ≥0} (P0 φ0H : HolderSpace α E ℝ)
    (P1 φ1H : HolderSpace α E (E →L[ℝ] ℝ)) (P2 φ2H : HolderSpace α E (E →L[ℝ] E →L[ℝ] ℝ))
    (τ1H : HolderSpace α E (E →L[ℝ] E)) (τ2H : HolderSpace α E (E →L[ℝ] E →L[ℝ] E)) :
    ∃ f2H : HolderSpace α E (E →L[ℝ] E →L[ℝ] ℝ), ∀ z v w, f2H z v w =
      P0 z * φ2H z v w + φ1H z v * P1 z (τ1H z w) + P1 z (τ1H z v) * φ1H z w + φ0H z * P1 z
        (τ2H z v w) + φ0H z * P2 z (τ1H z v) (τ1H z w) := by
  obtain ⟨D1, hD1⟩ := exists_compHolder_post P1 τ1H
  obtain ⟨Q2, hQ2⟩ := exists_compHolder_post P2 τ1H
  obtain ⟨U4, hU4⟩ :=
    exists_compHolder_post (postcompCLMHolder (ContinuousLinearMap.compL ℝ E E ℝ) P1) τ2H
  obtain ⟨U5, hU5⟩ :=
    exists_compHolder_post (postcompCLMHolder (ContinuousLinearMap.compL ℝ E E ℝ).flip τ1H) Q2
  obtain ⟨T1, hT1⟩ := exists_lsmulHolder P0 φ2H
  obtain ⟨T2, hT2⟩ := exists_smulRightHolder φ1H D1
  obtain ⟨T3, hT3⟩ := exists_smulRightHolder D1 φ1H
  obtain ⟨T4, hT4⟩ := exists_lsmulHolder φ0H U4; obtain ⟨T5, hT5⟩ := exists_lsmulHolder φ0H U5
  exact ⟨T1 + T2 + T3 + T4 + T5, fun z v w ↦ by
    simp only [HolderSpace.add_apply, _root_.add_apply, hT1, hT2, hT3, hT4, hT5, _root_.smul_apply,
      smul_eq_mul, hD1, hU4, hU5, postcompCLMHolder_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, hQ2]⟩

private def contDiffCompactSmulToHolder {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {α : ℝ≥0} (hα : α ≤ 1) {W : Set E} (hW : IsOpen W)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ W)
      {F : E → Y} (hF : ContDiffOn ℝ ∞ F W) : HolderSpace α E Y :=
  contDiffCompactToHolder hα (contDiff_iff_contDiffAt.2 fun z ↦ by
    by_cases hz : z ∈ tsupport ψ
    · exact hψ.contDiffAt.smul (hF.contDiffAt (hW.mem_nhds (hψ_sub hz)))
    · exact (contDiffAt_const (c := (0 : Y))).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.mp hz).mono
        fun y hy ↦ by change ψ y • F y = 0; simp [hy])) hψ_supp.smul_right

private theorem fderiv_fderiv_compCutoff_eq {α : ℝ≥0} {W : Set E} (hW : IsOpen W) {τ : E → E}
    (hτ : ContDiffOn ℝ ∞ τ W)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_sub : tsupport φ ⊆ W) (g : C2HolderSpace α E ℝ)
      (z v w : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ φ y * g (τ y))) z v w = g (τ z) * fderiv ℝ
      (fderiv ℝ φ) z v w + fderiv ℝ φ z v * g.fderiv (τ z) (fderiv ℝ τ z w) +
      g.fderiv (τ z) (fderiv ℝ τ z v) * fderiv ℝ φ z w + φ z * g.fderiv (τ z)
        (fderiv ℝ (fderiv ℝ τ) z v w) + φ z * g.secondFDeriv (τ z) (fderiv ℝ τ z v)
        (fderiv ℝ τ z w) := by
  let f0 (y : E) : ℝ := φ y * g (τ y)
  by_cases hz : z ∈ tsupport φ
  · have hφ1_sm := hφ.fderiv_right (m := ∞) (by simp)
    have hτ1_on := hτ.fderiv_of_isOpen hW (m := ∞) (by simp)
    have hf1_ev : fderiv ℝ f0 =ᶠ[𝓝 z] fun y ↦ g (τ y) • fderiv ℝ φ y + φ y •
      ((g.fderiv (τ y)).comp (fderiv ℝ τ y)) := by
      filter_upwards [hW.mem_nhds (hφ_sub hz)] with y hy
      have hτd : HasFDerivAt τ (fderiv ℝ τ y) y :=
        (((hτ.of_le (by simp)).differentiableOn one_ne_zero y hy).differentiableAt
          (hW.mem_nhds hy)).hasFDerivAt
      change fderiv ℝ (φ * ((g : E → ℝ) ∘ τ)) y = _
      rw [((hφ.differentiable (by simp) y).hasFDerivAt.mul
        ((g.hasFDerivAt (τ y)).comp y hτd)).fderiv]
      ext u
      simp [add_comm]
    have hτ1 : HasFDerivAt τ (fderiv ℝ τ z) z :=
      (((hτ.of_le (by simp)).differentiableOn one_ne_zero z (hφ_sub hz)).differentiableAt
        (hW.mem_nhds (hφ_sub hz))).hasFDerivAt
    have hτ2 : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) z) z :=
      (((hτ1_on.of_le (by simp)).differentiableOn one_ne_zero z (hφ_sub hz)).differentiableAt
        (hW.mem_nhds (hφ_sub hz))).hasFDerivAt
    have hfull := ((((g.hasFDerivAt (τ z)).comp z hτ1).smul
      (hφ1_sm.differentiable (by simp) z).hasFDerivAt).add
      ((hφ.differentiable (by simp) z).hasFDerivAt.smul
        (((ContinuousLinearMap.compL ℝ E E ℝ).isBoundedBilinearMap.hasFDerivAt
        (g.fderiv (τ z), fderiv ℝ τ z)).comp z
        (((g.hasFDerivAt_fderiv (τ z)).comp z hτ1).prodMk hτ2)))).congr_of_eventuallyEq hf1_ev
    change fderiv ℝ (fderiv ℝ f0) z v w = _; rw [hfull.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.prod_apply,
      IsBoundedBilinearMap.deriv_apply, ContinuousLinearMap.compL_apply, Function.comp_apply,
      smul_eq_mul]
    ring
  · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
    have h1 : fderiv ℝ φ z = 0 := (notMem_tsupport_iff_eventuallyEq.mp hz).fderiv_eq.trans (by simp)
    have h2 : fderiv ℝ (fderiv ℝ φ) z = 0 :=
      (show fderiv ℝ φ =ᶠ[𝓝 z] 0 from Filter.eventually_of_mem
        ((isClosed_tsupport φ).isOpen_compl.mem_nhds hz) fun y hy ↦
        (notMem_tsupport_iff_eventuallyEq.mp hy).fderiv_eq.trans (by simp)).fderiv_eq.trans
        (by simp)
    have hf2z : fderiv ℝ (fderiv ℝ f0) z = 0 :=
      (show fderiv ℝ f0 =ᶠ[𝓝 z] 0 from Filter.eventually_of_mem
        ((isClosed_tsupport φ).isOpen_compl.mem_nhds hz) fun y hy ↦
      (show f0 =ᶠ[𝓝 y] 0 from (notMem_tsupport_iff_eventuallyEq.mp hy).mono
        fun x hx ↦ by simp [f0, hx]).fderiv_eq.trans (by simp)).fderiv_eq.trans (by simp)
    change fderiv ℝ (fderiv ℝ f0) z v w = _; rw [hf2z]; simp [h0, h1, h2]

theorem exists_c2_limit_of_tendsto {α : ℝ≥0} {R : ℝ} {u : ℕ → C2HolderSpace α E ℝ}
    (hbd : ∀ n, ‖u n‖ ≤ R)
    {v0 : E →ᵇ ℝ} {v1 : E →ᵇ (E →L[ℝ] ℝ)} {v2 : E →ᵇ (E →L[ℝ] E →L[ℝ] ℝ)}
    (hv0 : Tendsto (fun k ↦ (u k).toBoundedContinuousFunction) atTop (𝓝 v0))
      (hv1 : Tendsto (fun k ↦ (u k).fderiv) atTop (𝓝 v1))
      (hv2 : Tendsto (fun k ↦ (u k).secondFDeriv.toBoundedContinuousFunction) atTop (𝓝 v2)) :
    ∃ w : C2HolderSpace α E ℝ, ‖w‖ ≤ R ∧ w.toBoundedContinuousFunction = v0 ∧ w.fderiv = v1 ∧
      w.secondFDeriv.toBoundedContinuousFunction = v2 := by
  obtain ⟨w2, hw2_norm, hw2_eq⟩ :=
    exists_holder_limit_of_tendsto (u := fun k ↦ (u k).secondFDeriv)
      (fun k ↦ (u k).norm_secondFDeriv_le.trans (hbd k)) hv2
  have hd0 : ∀ x, HasFDerivAt v0 (v1 x) x :=
    isClosed_setOf_hasFDerivAt.mem_of_tendsto (hv0.prodMk_nhds hv1)
    (Eventually.of_forall
      fun k x ↦ by
        simpa only [show ((u k).toBoundedContinuousFunction : E → ℝ) = u k from funext
          (u k).toBoundedContinuousFunction_apply] using (u k).hasFDerivAt x)
  have hd1 : ∀ x, HasFDerivAt v1 (w2 x) x := fun x ↦ by
    rw [← HolderSpace.toBoundedContinuousFunction_apply, hw2_eq]
    exact isClosed_setOf_hasFDerivAt.mem_of_tendsto (hv1.prodMk_nhds hv2)
      (Eventually.of_forall
      fun k z ↦ by
        simpa only [HolderSpace.toBoundedContinuousFunction_apply] using (u k).hasFDerivAt_fderiv
          z) x
  refine ⟨C2HolderSpace.mk v0 v1 w2 hd0 hd1, ?_,
    C2HolderSpace.toBoundedContinuousFunction_mk _ _ _ _ _, C2HolderSpace.fderiv_mk _ _ _ _ _,
    by rw [C2HolderSpace.secondFDeriv_mk, hw2_eq]⟩
  rw [C2HolderSpace.norm_eq_max, C2HolderSpace.toBoundedContinuousFunction_mk,
    C2HolderSpace.fderiv_mk, C2HolderSpace.secondFDeriv_mk]
  exact max_le (le_of_tendsto ((continuous_norm.tendsto v0).comp hv0)
    (Eventually.of_forall fun k ↦ (u k).norm_toBoundedContinuousFunction_le.trans (hbd k)))
    (max_le (le_of_tendsto ((continuous_norm.tendsto v1).comp hv1)
      (Eventually.of_forall fun k ↦ (u k).norm_fderiv_le.trans (hbd k))) hw2_norm)

theorem exists_smulRightExtendByZero {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {α : ℝ≥0}
    {s : Set E}
    (a : supportedHolderSubmodule α s (Y := Y)) (b : HolderSpace α s (StrongDual ℝ E)) :
    ∃ T : HolderSpace α E (E →L[ℝ] Y), ‖T‖ ≤ ‖a‖ * ‖b‖ ∧
      (∀ z (hz : z ∈ s), T z = (b ⟨z, hz⟩).smulRight (a.1 z)) ∧ (∀ z, z ∉ s → T z = 0) :=
  exists_bilinExtendByZero (ContinuousLinearMap.smulRightL ℝ E Y)
    ContinuousLinearMap.norm_smulRightL_le a b

theorem exists_smulRightFlipExtendByZero {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {α : ℝ≥0} {s : Set E}
    (a : supportedHolderSubmodule α s (Y := StrongDual ℝ E)) (b : HolderSpace α s Y) :
    ∃ T : HolderSpace α E (E →L[ℝ] Y), ‖T‖ ≤ ‖a‖ * ‖b‖ ∧
      (∀ z (hz : z ∈ s), T z = (a.1 z).smulRight (b ⟨z, hz⟩)) ∧ (∀ z, z ∉ s → T z = 0) :=
  exists_bilinExtendByZero (ContinuousLinearMap.smulRightL ℝ E Y).flip
    (by rw [ContinuousLinearMap.opNorm_flip]; exact ContinuousLinearMap.norm_smulRightL_le) a b

/-- Embed a compactly supported smooth function vanishing off `s` into
`supportedHolderSubmodule`. -/
def mkSupportedHolder {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {α : ℝ≥0} (hα : α ≤ 1)
    {s : Set E}
    (g : E → Y) (hg : ContDiff ℝ ∞ g) (hsupp : HasCompactSupport g)
      (h0 : ∀ z ∉ s, g z = 0) : supportedHolderSubmodule α s (Y := Y) :=
  ⟨contDiffCompactToHolder hα hg hsupp, mem_supportedHolderSubmodule_iff.mpr
    fun z hz ↦ by rw [contDiffCompactToHolder_apply]; exact h0 z hz⟩

theorem mkSupportedHolder_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {α : ℝ≥0}
    (hα : α ≤ 1) {s : Set E}
    (g : E → Y) (hg : ContDiff ℝ ∞ g) (hsupp : HasCompactSupport g) (h0 : ∀ z ∉ s, g z = 0)
      (z : E) : (mkSupportedHolder hα g hg hsupp h0).1 z = g z :=
  contDiffCompactToHolder_apply hα hg hsupp z
variable [FiniteDimensional ℝ E]
/-- For compact `K ⊆ W` (`W` open) in a finite-dimensional real normed space, there exists a smooth
compactly supported cutoff `η : E → [0, 1]` with `tsupport η ⊆ W` equal to `1` near `K`. -/
theorem exists_smooth_cutoff_on_open {K W : Set E} (hK : IsCompact K) (hW : IsOpen W)
    (hKW : K ⊆ W) :
    ∃ η : E → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ W ∧ (∀ z ∈ K, η z = 1) ∧
      (∀ᶠ z in 𝓝ˢ K, η z = 1) ∧ ∀ z, η z ∈ Icc 0 1 := by
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball (0 : E)
  obtain ⟨f, hf0, hf1, hfcc⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E) (n := (⊤ : ℕ∞))
    (hW.inter isOpen_ball).isClosed_compl hK.isClosed
      (disjoint_compl_left_iff_subset.mpr fun z hz ↦
      ⟨hKW hz, ball_subset_ball (le_max_left R 1) (hKR hz)⟩)
  have htsupp : tsupport (f : E → ℝ) ⊆ W ∩ ball 0 (max R 1) := fun z hz ↦ by
    by_contra hzV
    exact (notMem_tsupport_iff_eventuallyEq.mpr (mem_nhdsSet_iff_forall.mp hf0 z hzV)) hz
  exact ⟨f, by simpa using contMDiff_iff_contDiff.mp f.contMDiff,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (max R 1))
      fun z hz ↦ ball_subset_closedBall (htsupp (subset_tsupport _ hz)).2,
    htsupp.trans inter_subset_left, fun z hz ↦ hf1.self_of_nhdsSet z hz, hf1, hfcc⟩

private theorem exists_compCutoffHolder {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {α : ℝ≥0} (hα : α ≤ 1)
    {W : Set E} (hW : IsOpen W) {τ : E → E} (hτ : ContDiffOn ℝ ∞ τ W) {φ : E → ℝ}
      (hφ : ContDiff ℝ ∞ φ)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ W)
      (g : HolderSpace α E Y) : ∃ h : HolderSpace α E Y, ∀ z, h z = φ z • g (τ z) := by
  let K : Set E := tsupport φ
  obtain ⟨δ, hδ_pos, hδW⟩ := hφ_supp.exists_thickening_subset_open hW hφ_sub
  let K' : Set E := cthickening (δ / 2) K
  have hK'_sub : K' ⊆ W := (cthickening_subset_thickening' hδ_pos (half_lt_self hδ_pos) K).trans hδW
  obtain ⟨R, hKR⟩ := hφ_supp.isBounded.subset_closedBall (0 : E)
  have hK'_comp : IsCompact K' :=
    (isCompact_closedBall (0 : E) (R + δ)).of_isClosed_subset isClosed_cthickening fun z hz ↦ by
    obtain ⟨w, hwK, hzw⟩ :=
      mem_thickening_iff.mp (cthickening_subset_thickening' hδ_pos (half_lt_self hδ_pos) K hz)
    rw [mem_closedBall]
    linarith [dist_triangle z w 0, mem_closedBall.mp (hKR hwK)]
  obtain ⟨Lτ_raw, hLτ_raw⟩ :=
    (hK'_comp.image_of_continuousOn ((hτ.fderiv_of_isOpen hW (m := 0) (by simp)).continuousOn.mono
      hK'_sub).norm).isBounded.subset_closedBall 0
  let Lτ : ℝ≥0 := ⟨max Lτ_raw 0, le_max_right _ _⟩
  have hLτ {z : E} (hz : z ∈ K') : ‖fderiv ℝ τ z‖ ≤ Lτ := by
    have hmem := hLτ_raw (mem_image_of_mem _ hz)
    rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (norm_nonneg _)] at hmem
    exact hmem.trans (le_max_left _ _)
  let φH := contDiffCompactToHolder hα hφ hφ_supp
  let Mφ : ℝ≥0 := ‖φH.toBoundedContinuousFunction‖₊
  let Hφ : ℝ≥0 := nnHolderNorm α φ
  have hMφ (z : E) : |φ z| ≤ Mφ := by
    have h1 := φH.toBoundedContinuousFunction.norm_coe_le_norm z
    rwa [HolderSpace.toBoundedContinuousFunction_apply, contDiffCompactToHolder_apply,
      Real.norm_eq_abs] at h1
  have hφ_hol : HolderWith Hφ α φ := by
    have h := φH.holderWith
    rwa [show (φH : E → ℝ) = φ from funext (contDiffCompactToHolder_apply hα hφ hφ_supp)] at h
  have hτ_lip : ∀ x ∈ K, ∀ y : E, dist x y < δ / 2 → dist (τ x) (τ y) ≤ Lτ * dist x y :=
    fun x hx y hxy ↦ by
    have hb : ball x (δ / 2) ⊆ K' :=
      fun z hz ↦ mem_cthickening_of_dist_le z x (δ / 2) K hx (mem_ball.mp hz).le
    have h := (convex_ball x (δ / 2)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ ((hτ.of_le (by simp)).differentiableOn one_ne_zero z
      (hK'_sub (hb hz))).differentiableAt (hW.mem_nhds (hK'_sub (hb hz))))
      (fun z hz ↦ hLτ (hb hz)) (mem_ball_self (half_pos hδ_pos)) (by rwa [mem_ball, dist_comm])
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (τ x), norm_sub_rev x]; exact h
  let δnn : ℝ≥0 := ⟨δ / 2, (half_pos hδ_pos).le⟩
  let C_hol : ℝ≥0 := Hφ + Mφ * Lτ ^ (α : ℝ) + 2 * Mφ * δnn ^ (-(α : ℝ))
  have hcont : Continuous (fun z ↦ φ z • g (τ z)) := continuous_iff_continuousAt.2 fun z ↦ by
    by_cases hz : z ∈ K
    · exact hφ.continuous.continuousAt.smul
        (g.continuous.continuousAt.comp ((hτ.continuousOn z (hφ_sub hz)).continuousAt
        (hW.mem_nhds (hφ_sub hz))))
    · exact continuousAt_const.congr (show
        (fun y ↦ φ y • g (τ y)) =ᶠ[𝓝 z] 0 from (notMem_tsupport_iff_eventuallyEq.mp hz).mono
          fun y hy ↦ by
          simp [hy]).symm
  have hsup (z : E) : ‖φ z • g (τ z)‖ ≤ (Mφ : ℝ) * ‖g‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hMφ z) (g.norm_apply_le (τ z)) (norm_nonneg _) Mφ.coe_nonneg
  have hhol : HolderWith (C_hol * ‖g‖₊) α (fun z ↦ φ z • g (τ z)) :=
    holderOnWith_univ.1 <| HolderOnWith.of_dist_le fun x _ y _ ↦ by
    have hsplit : ∀ a ∈ K, ∀ b : E, dist a b < δ / 2 → dist (φ a • g (τ a)) (φ b • g (τ b)) ≤
      ((Hφ + Mφ * Lτ ^ (α : ℝ)) * ‖g‖₊ : ℝ≥0) * dist a b ^ (α : ℝ) := fun a ha b hab ↦ by
      rw [dist_eq_norm, show φ a • g (τ a) - φ b • g (τ b) = (φ a - φ b) • g (τ a) + φ b •
        (g (τ a) - g (τ b)) by rw [sub_smul, smul_sub]; abel]
      have h1 : ‖(φ a - φ b) • g (τ a)‖ ≤ (Hφ : ℝ) * ‖g‖ * dist a b ^ (α : ℝ) := by
        rw [norm_smul, Real.norm_eq_abs, ← Real.dist_eq]
        exact (mul_le_mul (hφ_hol.dist_le a b) (g.norm_apply_le (τ a)) (norm_nonneg _)
          (by positivity)).trans_eq (by ring)
      have h2 : ‖φ b • (g (τ a) - g (τ b))‖ ≤ (Mφ : ℝ) * (Lτ : ℝ) ^ (α : ℝ) * ‖g‖ * dist a b ^
        (α : ℝ) := by
        rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
        have hpow : dist (τ a) (τ b) ^ (α : ℝ) ≤ (Lτ : ℝ) ^ (α : ℝ) * dist a b ^ (α : ℝ) := by
          rw [← Real.mul_rpow Lτ.coe_nonneg dist_nonneg]
          exact Real.rpow_le_rpow dist_nonneg (hτ_lip a ha b hab) α.coe_nonneg
        have hgd : dist (g (τ a)) (g (τ b)) ≤ ‖g‖ * ((Lτ : ℝ) ^ (α : ℝ) * dist a b ^ (α : ℝ)) :=
          (by simpa using g.holderWith_nnnorm.dist_le (τ a) (τ b) : dist (g (τ a)) (g (τ b)) ≤ ‖g‖ *
            dist (τ a) (τ b) ^ (α : ℝ)).trans (mul_le_mul_of_nonneg_left hpow (norm_nonneg g))
        exact (mul_le_mul (hMφ b) hgd dist_nonneg Mφ.coe_nonneg).trans_eq (by ring)
      exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by push_cast; ring))
    by_cases hxy : dist x y < δ / 2
    · by_cases hx : x ∈ K
      · exact (hsplit x hx y hxy).trans (by gcongr; exact le_self_add)
      · by_cases hy : y ∈ K
        · rw [dist_comm, dist_comm x y]
          exact (hsplit y hy x (by rwa [dist_comm])).trans (by gcongr; exact le_self_add)
        · rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hy, zero_smul,
            zero_smul, dist_self]
          positivity
    · push Not at hxy
      have hratio : (1 : ℝ) ≤ (δnn : ℝ) ^ (-(α : ℝ)) * dist x y ^ (α : ℝ) := by
        rw [show (δnn : ℝ) = δ / 2 from rfl, Real.rpow_neg (half_pos hδ_pos).le, ← div_eq_inv_mul,
          one_le_div (Real.rpow_pos_of_pos (half_pos hδ_pos) _)]
        exact Real.rpow_le_rpow (half_pos hδ_pos).le hxy α.coe_nonneg
      calc
        dist (φ x • g (τ x)) (φ y • g (τ y)) ≤ 2 * (Mφ : ℝ) * ‖g‖ * 1 := by
          linarith [dist_le_norm_add_norm (φ x • g (τ x)) (φ y • g (τ y)), hsup x, hsup y]
        _ ≤ 2 * (Mφ : ℝ) * ‖g‖ * ((δnn : ℝ) ^ (-(α : ℝ)) * dist x y ^ (α : ℝ)) := by gcongr
        _ = (2 * (Mφ : ℝ) * (δnn : ℝ) ^ (-(α : ℝ))) * ‖g‖ * dist x y ^ (α : ℝ) := by ring
        _ ≤ ((C_hol * ‖g‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
            gcongr
            exact_mod_cast mul_le_mul_of_nonneg_right (le_add_self : _ ≤ C_hol) ‖g‖₊.coe_nonneg
  exact ⟨HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup (fun z ↦ φ z • g (τ z)) hcont
    ((Mφ : ℝ) * ‖g‖) hsup) hhol.memHolder,
    fun z ↦ HolderSpace.ofBoundedContinuousFunction_apply _ _ z⟩

/-- Pull back along `τ` and multiply by a compactly supported smooth cutoff `φ` on `HolderSpace`. -/
def compCutoffHolderCLM {α : ℝ≥0} (hα : α ≤ 1) {W : Set E} (hW : IsOpen W) {τ : E → E}
    (hτ : ContDiffOn ℝ ∞ τ W)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
      (hφ_sub : tsupport φ ⊆ W) : HolderSpace α E ℝ →L[ℝ] HolderSpace α E ℝ :=
  compCutoffCLM_of_exists (fun g ↦ g) (fun _ _ h ↦ HolderSpace.ext (congr_fun h))
    (fun _ _ _ ↦ HolderSpace.add_apply _ _ _)
    (fun _ _ _ ↦ HolderSpace.smul_apply _ _ _) continuous_holderEval τ φ
    fun g ↦ by simpa [smul_eq_mul] using exists_compCutoffHolder hα hW hτ hφ hφ_supp hφ_sub g

theorem compCutoffHolderCLM_apply {α : ℝ≥0} (hα : α ≤ 1) {W : Set E} (hW : IsOpen W) {τ : E → E}
    (hτ : ContDiffOn ℝ ∞ τ W)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ W)
      (g : HolderSpace α E ℝ) (z : E) :
    compCutoffHolderCLM hα hW hτ hφ hφ_supp hφ_sub g z = φ z * g (τ z) := by
  simp only [compCutoffHolderCLM, compCutoffCLM_of_exists,
    ContinuousLinearMap.coeFn_ofSeqClosedGraph, LinearMap.coe_mk, AddHom.coe_mk]
  simpa [smul_eq_mul] using (exists_compCutoffHolder hα hW hτ hφ hφ_supp hφ_sub g).choose_spec z

private theorem exists_compCutoffC2Holder {α : ℝ≥0} (hα : α ≤ 1) {W : Set E} (hW : IsOpen W)
    {τ : E → E} (hτ : ContDiffOn ℝ ∞ τ W)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ W)
      (g : C2HolderSpace α E ℝ) :
    ∃ h : C2HolderSpace α E ℝ, ∀ z, h z = φ z * g (τ z) := by
  obtain ⟨ψ, hψ_sm, hψ_supp, hψ_sub, hψ_one, _, _⟩ := exists_smooth_cutoff_on_open hφ_supp hW hφ_sub
  let g0H : HolderSpace α E ℝ :=
    HolderSpace.ofBoundedContinuousFunction g.toBoundedContinuousFunction
    (memHolder_of_hasFDerivAt_bcf hα g.toBoundedContinuousFunction g.fderiv
      fun x ↦ by
        simpa only [show (g.toBoundedContinuousFunction : E → ℝ) = g from funext
          g.toBoundedContinuousFunction_apply] using g.hasFDerivAt x)
  let g1H : HolderSpace α E (E →L[ℝ] ℝ) := HolderSpace.ofBoundedContinuousFunction g.fderiv
    (memHolder_of_hasFDerivAt_bcf hα g.fderiv g.secondFDeriv.toBoundedContinuousFunction
      fun x ↦ by
        simpa only [HolderSpace.toBoundedContinuousFunction_apply] using g.hasFDerivAt_fderiv x)
  obtain ⟨P0, hP0⟩ := exists_compCutoffHolder hα hW hτ hψ_sm hψ_supp hψ_sub g0H
  obtain ⟨P1, hP1⟩ := exists_compCutoffHolder hα hW hτ hψ_sm hψ_supp hψ_sub g1H
  obtain ⟨P2, hP2⟩ := exists_compCutoffHolder hα hW hτ hψ_sm hψ_supp hψ_sub g.secondFDeriv
  let f0 (z : E) : ℝ := φ z * g (τ z)
  have hf0_c2 : ContDiff ℝ 2 f0 := contDiff_iff_contDiffAt.2 fun z ↦ by
    by_cases hz : z ∈ tsupport φ
    · exact (hφ.of_le (by simp)).contDiffAt.mul
        ((g.contDiff_two.comp_contDiffOn (hτ.of_le (by simp))).contDiffAt (hW.mem_nhds (hφ_sub hz)))
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.mp hz).mono fun y hy ↦ by simp [f0, hy])
  have hf0_supp : HasCompactSupport f0 :=
    HasCompactSupport.of_support_subset_isCompact hφ_supp fun z hz ↦ by
    by_contra hnot; exact hz (by simp [f0, image_eq_zero_of_notMem_tsupport hnot])
  have hτ1_on := hτ.fderiv_of_isOpen hW (m := ∞) (by simp)
  obtain ⟨f2H, hf2H_eval⟩ :=
    exists_f2H_chain P0 (contDiffCompactToHolder hα hφ hφ_supp) P1
      (contDiffCompactToHolder hα (hφ.fderiv_right (m := ∞) (by simp)) (hφ_supp.fderiv (𝕜 := ℝ)))
    P2 (contDiffCompactToHolder hα ((hφ.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
      (by simp)) ((hφ_supp.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)))
    (contDiffCompactSmulToHolder hα hW hψ_sm hψ_supp hψ_sub hτ1_on)
      (contDiffCompactSmulToHolder hα hW hψ_sm hψ_supp hψ_sub
      (hτ1_on.fderiv_of_isOpen hW (m := ∞) (by simp)))
  have hf2_eq : ∀ z, f2H z = fderiv ℝ (fderiv ℝ f0) z := fun z ↦ by
    ext v w; rw [hf2H_eval z v w, fderiv_fderiv_compCutoff_eq hW hτ hφ hφ_sub g z v w]
    simp only [contDiffCompactSmulToHolder, contDiffCompactToHolder_apply, hP0 z, hP1 z, hP2 z,
      g0H, g1H, HolderSpace.ofBoundedContinuousFunction_apply,
      C2HolderSpace.toBoundedContinuousFunction_apply]
    by_cases hz : z ∈ tsupport φ
    · simp only [Pi.smul_apply', hψ_one z hz, one_smul]
    · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
      have h1 : fderiv ℝ φ z = 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hz).fderiv_eq.trans (by simp)
      have h2 : fderiv ℝ (fderiv ℝ φ) z = 0 :=
        (show fderiv ℝ φ =ᶠ[𝓝 z] 0 from Filter.eventually_of_mem
          ((isClosed_tsupport φ).isOpen_compl.mem_nhds hz) fun y hy ↦
          (notMem_tsupport_iff_eventuallyEq.mp hy).fderiv_eq.trans (by simp)).fderiv_eq.trans
          (by simp)
      simp [h0, h1, h2]
  have hf1_c1 := hf0_c2.fderiv_right (m := 1) (by norm_num)
  obtain ⟨M0, hM0⟩ := hf0_supp.exists_bound_of_continuous hf0_c2.continuous
  obtain ⟨M1, hM1⟩ := (hf0_supp.fderiv (𝕜 := ℝ)).exists_bound_of_continuous hf1_c1.continuous
  let f0b := BoundedContinuousFunction.ofNormedAddCommGroup f0 hf0_c2.continuous (max M0 0)
    (fun z ↦ (hM0 z).trans (le_max_left _ _))
  let f1b := BoundedContinuousFunction.ofNormedAddCommGroup (fderiv ℝ f0) hf1_c1.continuous
    (max M1 0) (fun z ↦ (hM1 z).trans (le_max_left _ _))
  exact ⟨C2HolderSpace.mk f0b f1b f2H (fun z ↦
    by simpa [f0b, f1b] using (hf0_c2.differentiable (by norm_num) z).hasFDerivAt)
    (fun z ↦
      by
        rw [hf2_eq z]
        simpa [f1b] using (hf1_c1.differentiable (by norm_num) z).hasFDerivAt), fun z ↦ by
      rw [← C2HolderSpace.toBoundedContinuousFunction_apply,
        C2HolderSpace.toBoundedContinuousFunction_mk]
      rfl⟩

/-- Pull back along `τ` and multiply by a compactly supported smooth cutoff `φ` on
`C2HolderSpace`. -/
def compCutoffC2HolderCLM {α : ℝ≥0} (hα : α ≤ 1) {W : Set E} (hW : IsOpen W) {τ : E → E}
    (hτ : ContDiffOn ℝ ∞ τ W)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
      (hφ_sub : tsupport φ ⊆ W) : C2HolderSpace α E ℝ →L[ℝ] C2HolderSpace α E ℝ :=
  compCutoffCLM_of_exists (fun g ↦ g) (fun _ _ h ↦ C2HolderSpace.ext (congr_fun h))
    (fun _ _ _ ↦ C2HolderSpace.add_apply _ _ _)
    (fun _ _ _ ↦ C2HolderSpace.smul_apply _ _ _) continuous_c2Eval τ φ
    (exists_compCutoffC2Holder hα hW hτ hφ hφ_supp hφ_sub)

theorem compCutoffC2HolderCLM_apply {α : ℝ≥0} (hα : α ≤ 1) {W : Set E} (hW : IsOpen W) {τ : E → E}
    (hτ : ContDiffOn ℝ ∞ τ W)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ W)
      (g : C2HolderSpace α E ℝ) (z : E) :
    compCutoffC2HolderCLM hα hW hτ hφ hφ_supp hφ_sub g z = φ z * g (τ z) := by
  simp only [compCutoffC2HolderCLM, compCutoffCLM_of_exists,
    ContinuousLinearMap.coeFn_ofSeqClosedGraph, LinearMap.coe_mk, AddHom.coe_mk]
  exact (exists_compCutoffC2Holder hα hW hτ hφ hφ_supp hφ_sub g).choose_spec z

theorem isCompact_c2_triple {α : ℝ≥0} (hα0 : 0 < α) {K : Set E} (hK : IsCompact K) {R : ℝ}
    (hR_nn : 0 ≤ R) {u : ℕ → C2HolderSpace α E ℝ} (hbd : ∀ n, ‖u n‖ ≤ R) :
    IsCompact (closure (range fun n : ℕ ↦
      ((u n).toBoundedContinuousFunction.compContinuous
      (⟨Subtype.val, continuous_subtype_val⟩ : C(K, E)),
       (u n).fderiv.compContinuous (⟨Subtype.val, continuous_subtype_val⟩ : C(K, E)),
         (u n).secondFDeriv.toBoundedContinuousFunction.compContinuous
         (⟨Subtype.val, continuous_subtype_val⟩ : C(K, E))))) := by
  have hc0 := isCompact_closure_range_of_holder (K := K) hK zero_lt_one hR_nn
    (f := fun n ↦ (u n).toBoundedContinuousFunction)
    (fun n z ↦ ((u n).toBoundedContinuousFunction.norm_coe_le_norm z).trans
      ((u n).norm_toBoundedContinuousFunction_le.trans (hbd n))) fun n x y ↦ by
      simpa [dist_eq_norm, Real.rpow_one, C2HolderSpace.toBoundedContinuousFunction_apply]
        using convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := (u n : E → ℝ))
        (fun z _ ↦ (u n).differentiable z)
          (fun z _ ↦
            by
              rw [(u n).fderiv_eq z]
              exact ((u n).fderiv.norm_coe_le_norm z).trans ((u n).norm_fderiv_le.trans (hbd n)))
                (mem_univ y) (mem_univ x)
  have hc1 := isCompact_closure_range_of_holder (K := K) hK zero_lt_one hR_nn
    (f := fun n ↦ (u n).fderiv) (fun n z ↦ ((u n).fderiv.norm_coe_le_norm z).trans
    ((u n).norm_fderiv_le.trans (hbd n))) fun n x y ↦ by
      simpa [dist_eq_norm, Real.rpow_one] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (f := ((u n).fderiv : E → E →L[ℝ] ℝ))
        (fun z _ ↦ ((u n).hasFDerivAt_fderiv z).differentiableAt)
        (fun z _ ↦
          by
            rw [((u n).hasFDerivAt_fderiv z).fderiv]
            exact ((u n).secondFDeriv.norm_apply_le z).trans
              ((u n).norm_secondFDeriv_le.trans (hbd n))) (mem_univ y) (mem_univ x)
  have hc2 := isCompact_closure_range_of_holder (K := K) hK hα0 hR_nn
    (f := fun n ↦ (u n).secondFDeriv.toBoundedContinuousFunction)
    (fun n z ↦
      by
        rw [HolderSpace.toBoundedContinuousFunction_apply]
        exact ((u n).secondFDeriv.norm_apply_le z).trans
          ((u n).norm_secondFDeriv_le.trans (hbd n))) fun n x y ↦ by
      rw [HolderSpace.toBoundedContinuousFunction_apply,
        HolderSpace.toBoundedContinuousFunction_apply]
      exact ((u n).secondFDeriv.holderWith_nnnorm.dist_le x y).trans
        (mul_le_mul_of_nonneg_right ((u n).norm_secondFDeriv_le.trans (hbd n)) (by positivity))
  exact (hc0.prod (hc1.prod hc2)).of_isClosed_subset isClosed_closure
    (closure_minimal
      (by
        rintro _ ⟨n, rfl⟩
        exact ⟨subset_closure ⟨n, rfl⟩, subset_closure ⟨n, rfl⟩, subset_closure ⟨n, rfl⟩⟩)
          (isClosed_closure.prod (isClosed_closure.prod isClosed_closure)))

end EuclideanHelpers

/-! ### Part 2: Finite holomorphic atlas with smooth partition of unity -/

/-- A finite holomorphic atlas on a compact complex manifold `M` modelled on `E`, with concentric
chart balls `B(c_i, r_i) ⊂ B(c_i, 2 r_i) ⊂ target(chart_i)` and a subordinate smooth partition of
unity `ρ`. -/
structure HolomorphicAtlas (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (M : Type*)
    [TopologicalSpace M] [ChartedSpace E M] where
  /-- Number of charts. -/ nCharts : ℕ
  /-- Center of each chart. -/ center : Fin nCharts → M
  /-- Inner coordinate radius. -/ r : Fin nCharts → ℝ
  /-- Positivity of radii. -/ r_pos : ∀ i, 0 < r i
  /-- Double closed ball fits inside the chart target. -/
  ball_subset : ∀ i, closedBall (chartAt E (center i) (center i)) (2 * r i) ⊆
    (chartAt E (center i)).target
  /-- Inner coordinate balls cover `M`. -/
  cover : ∀ x : M, ∃ i, x ∈ (chartAt E (center i)).source ∧ chartAt E (center i) x ∈ ball
    (chartAt E (center i) (center i)) (r i)
  /-- Subordinate smooth partition of unity. -/ ρ : Fin nCharts → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯
  /-- Nonnegativity of partition of unity. -/ ρ_nonneg : ∀ i x, 0 ≤ ρ i x
  /-- Partition of unity sums to `1`. -/ ρ_sum : ∀ x, ∑ i, ρ i x = 1
  /-- Support of `ρ i` lies in the inner chart ball. -/
  ρ_supp : ∀ i, tsupport (ρ i : M → ℝ) ⊆ (chartAt E (center i)).source ∩
    (chartAt E (center i)) ⁻¹' ball (chartAt E (center i) (center i)) (r i)

namespace HolomorphicAtlas
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M]
    [ChartedSpace E M]

/-- Coordinate chart `chartAt E (A.center i)`. -/
abbrev chart (A : HolomorphicAtlas E M) (i : Fin A.nCharts) := chartAt E (A.center i)

/-- Inner open coordinate ball `B(c_i, r_i)`. -/
abbrev ball₁ (A : HolomorphicAtlas E M) (i : Fin A.nCharts) := ball (A.chart i (A.center i)) (A.r i)

/-- Double open coordinate ball `B(c_i, 2 r_i)`. -/
abbrev ball₂ (A : HolomorphicAtlas E M) (i : Fin A.nCharts) :=
  ball (A.chart i (A.center i)) (2 * A.r i)

/-- Closed inner coordinate ball. -/
abbrev closedBall₁ (A : HolomorphicAtlas E M) (i : Fin A.nCharts) :=
  closedBall (A.chart i (A.center i)) (A.r i)

/-- Overlap domain in chart `i` for transitioning to chart `j`. -/
abbrev transOpen (A : HolomorphicAtlas E M) (i j : Fin A.nCharts) :=
  (A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.chart j).source

/-- Coordinate transition map from chart `i` to chart `j`. -/
abbrev transMap (A : HolomorphicAtlas E M) (i j : Fin A.nCharts) : E → E :=
  fun z ↦ A.chart j ((A.chart i).symm z)

/-- The `i`-th partition-of-unity function read in chart `i`, extended by `0` outside the target. -/
def ρChart (A : HolomorphicAtlas E M) (i : Fin A.nCharts) : E → ℝ := fun z ↦ by
  classical exact if z ∈ (A.chart i).target then A.ρ i ((A.chart i).symm z) else 0

theorem ρChart_apply (A : HolomorphicAtlas E M) (i : Fin A.nCharts) (z : E) :
    A.ρChart i z = by classical exact
      if z ∈ (A.chart i).target then A.ρ i ((A.chart i).symm z) else 0 := by
  unfold ρChart; rfl

/-- The inner chart ball `A.ball₁ i` lies inside `(A.chart i).target`. -/
theorem ball₁_subset_target (A : HolomorphicAtlas E M) (i : Fin A.nCharts) : A.ball₁ i ⊆
    (A.chart i).target :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [A.r_pos i]))).trans
        (A.ball_subset i)

/-- The double chart ball `A.ball₂ i` lies inside `(A.chart i).target`. -/
theorem ball₂_subset_target (A : HolomorphicAtlas E M) (i : Fin A.nCharts) : A.ball₂ i ⊆
    (A.chart i).target := ball_subset_closedBall.trans (A.ball_subset i)

/-- The transition overlap `A.transOpen i j` is open in `E`. -/
theorem isOpen_transOpen (A : HolomorphicAtlas E M) (i j : Fin A.nCharts) : IsOpen
    (A.transOpen i j) :=
      (A.chart i).continuousOn_symm.isOpen_inter_preimage (A.chart i).open_target
        (A.chart j).open_source

/-- The topological support of `A.ρChart i` lies inside the inner ball `A.ball₁ i`. -/
theorem tsupport_ρChart_subset (A : HolomorphicAtlas E M) (i : Fin A.nCharts) : tsupport
    (A.ρChart i) ⊆ A.ball₁ i := fun z hz ↦ by
  by_contra hzb; refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hz
  by_cases hzt : z ∈ (A.chart i).target
  · have hx : (A.chart i).symm z ∉ tsupport (A.ρ i : M → ℝ) :=
      fun hx ↦ hzb (by simpa [(A.chart i).right_inv hzt] using (A.ρ_supp i hx).2)
    filter_upwards [(A.chart i).open_target.mem_nhds hzt,
      ((A.chart i).continuousOn_symm.continuousAt
      ((A.chart i).open_target.mem_nhds hzt)).eventually
      (notMem_tsupport_iff_eventuallyEq.mp hx)] with y hy hy0
    classical simp [ρChart, hy, hy0]
  · filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds
      (show z ∉ A.closedBall₁ i from fun hc ↦ hzt
      (A.ball_subset i (closedBall_subset_closedBall (by linarith [A.r_pos i]) hc)))] with y hy
    classical by_cases hyt : y ∈ (A.chart i).target
    · simp only [ρChart, hyt, ↓reduceIte]
      exact image_eq_zero_of_notMem_tsupport fun h ↦ hy
        (ball_subset_closedBall (by simpa [(A.chart i).right_inv hyt] using (A.ρ_supp i h).2))
    · simp [ρChart, hyt]

/-- `A.ρChart i` has compact support in `E`. -/
theorem hasCompactSupport_ρChart [FiniteDimensional ℂ E] (A : HolomorphicAtlas E M)
    (i : Fin A.nCharts) : HasCompactSupport (A.ρChart i) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    ((subset_tsupport _).trans ((A.tsupport_ρChart_subset i).trans ball_subset_closedBall))

/-- Smooth cutoff in chart `i` equal to `1` on `tsupport (A.ρChart i)` and supported in `A.ball₁
i`. -/
def ψChart [FiniteDimensional ℂ E] (A : HolomorphicAtlas E M) (i : Fin A.nCharts) : E → ℝ :=
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  (exists_smooth_cutoff_on_open (A.hasCompactSupport_ρChart i) isOpen_ball
    (A.tsupport_ρChart_subset i)).choose

/-- Specification of `A.ψChart i`. -/
theorem ψChart_spec [FiniteDimensional ℂ E] (A : HolomorphicAtlas E M) (i : Fin A.nCharts) :
    ContDiff ℝ ∞ (A.ψChart i) ∧ HasCompactSupport (A.ψChart i) ∧ tsupport
      (A.ψChart i) ⊆ A.ball₁ i ∧ (∀ z ∈ tsupport (A.ρChart i), A.ψChart i z = 1) ∧ ∀ z,
      A.ψChart i z ∈ Icc 0 1 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have h := (exists_smooth_cutoff_on_open (A.hasCompactSupport_ρChart i) isOpen_ball
    (A.tsupport_ρChart_subset i)).choose_spec
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

/-- Smooth bump in chart `i` equal to `1` on `A.closedBall₁ i` and supported in `A.ball₂ i`. -/
def bump [FiniteDimensional ℂ E] (A : HolomorphicAtlas E M) (i : Fin A.nCharts) : E → ℝ :=
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  (exists_smooth_cutoff_on_open (K := A.closedBall₁ i) (W := A.ball₂ i)
    (isCompact_closedBall _ _) isOpen_ball
    (closedBall_subset_ball (by linarith [A.r_pos i]))).choose

/-- Specification of `A.bump i`. -/
theorem bump_spec [FiniteDimensional ℂ E] (A : HolomorphicAtlas E M) (i : Fin A.nCharts) :
    ContDiff ℝ ∞ (A.bump i) ∧ HasCompactSupport (A.bump i) ∧ tsupport (A.bump i) ⊆ A.ball₂ i ∧
      (∀ z ∈ A.closedBall₁ i, A.bump i z = 1) ∧ ∀ z, A.bump i z ∈ Icc 0 1 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have h := (exists_smooth_cutoff_on_open (K := A.closedBall₁ i) (W := A.ball₂ i)
    (isCompact_closedBall _ _) isOpen_ball
    (closedBall_subset_ball (by linarith [A.r_pos i]))).choose_spec
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩
variable [IsManifold 𝓘(ℂ, E) ∞ M]
/-- Coordinate transition maps `A.transMap i j` are `C^∞` on `A.transOpen i j`. -/
theorem contDiffOn_transMap (A : HolomorphicAtlas E M) (i j : Fin A.nCharts) : ContDiffOn ℝ ∞
    (A.transMap i j) (A.transOpen i j) :=
  ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (x := A.center j)).comp
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := A.center i)).mono inter_subset_left)
    fun _ hz ↦ hz.2).contDiffOn

/-- `A.ρChart i` is smooth (`C^∞`) on `E`. -/
theorem contDiff_ρChart (A : HolomorphicAtlas E M) (i : Fin A.nCharts) : ContDiff ℝ ∞
    (A.ρChart i) :=
  contDiff_iff_contDiffAt.2 fun z ↦ by
    by_cases hzt : z ∈ (A.chart i).target
    · refine ((((A.ρ i).contMDiff.comp_contMDiffOn
        (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)))).contDiffOn).contDiffAt
        ((A.chart i).open_target.mem_nhds hzt)).congr_of_eventuallyEq ?_
      filter_upwards [(A.chart i).open_target.mem_nhds hzt] with y hy; classical simp [ρChart, hy]
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hzt
        (A.ball₁_subset_target i (A.tsupport_ρChart_subset i h)))

theorem transCutoffGen_props [T2Space M] (A : HolomorphicAtlas E M) (i j : Fin A.nCharts)
    {η χ : E → ℝ} (hη : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η)
      (hη_sub : tsupport η ⊆ (A.chart i).target)
    (hχ : ContDiff ℝ ∞ χ) (hχ_supp : HasCompactSupport χ)
      (hχ_sub : tsupport χ ⊆ (A.chart j).target) :
    let φ : E → ℝ := fun z ↦ by
      classical exact if z ∈ A.transOpen i j then η z * χ (A.transMap i j z) else 0
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ A.transOpen i j := by
  intro φ; let Kj : Set M := (A.chart j).symm '' tsupport χ
  have hKj_closed : IsClosed Kj :=
    (hχ_supp.image_of_continuousOn ((A.chart j).continuousOn_symm.mono hχ_sub)).isClosed
  have hKj_sub : Kj ⊆ (A.chart j).source := by
    rintro _ ⟨w, hw, rfl⟩; exact (A.chart j).map_target (hχ_sub hw)
  have hev_zero : ∀ z ∉ A.transOpen i j, φ =ᶠ[𝓝 z] 0 := fun z hz ↦ by
    by_cases hzt : z ∈ (A.chart i).target
    · filter_upwards [(A.chart i).open_target.mem_nhds hzt,
        ((A.chart i).continuousOn_symm.continuousAt
        ((A.chart i).open_target.mem_nhds hzt)).eventually
        (hKj_closed.isOpen_compl.mem_nhds fun h ↦ hz ⟨hzt, hKj_sub h⟩)] with y _ hyK
      classical change (if y ∈ A.transOpen i j then η y * χ (A.transMap i j y) else 0) = 0
      split_ifs with htr
      · rw [image_eq_zero_of_notMem_tsupport fun hw ↦ hyK
          ⟨A.transMap i j y, hw, (A.chart j).left_inv htr.2⟩, mul_zero]
      · rfl
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hzt (hη_sub h)] with y hy
      classical change (if y ∈ A.transOpen i j then η y * χ (A.transMap i j y) else 0) = 0
      split_ifs <;> simp [hy]
  refine ⟨contDiff_iff_contDiffAt.2 fun z ↦ ?_,
    HasCompactSupport.of_support_subset_isCompact hη_supp fun z hz ↦ by
      by_contra hnot
      refine hz ?_
      classical change (if z ∈ A.transOpen i j then η z * χ (A.transMap i j z) else 0) = 0
      split_ifs <;> simp [image_eq_zero_of_notMem_tsupport hnot],
    fun z hz ↦ by by_contra hnot; exact (notMem_tsupport_iff_eventuallyEq.mpr (hev_zero z hnot)) hz⟩
  by_cases hz : z ∈ A.transOpen i j
  · have hnhds := (A.isOpen_transOpen i j).mem_nhds hz
    refine (hη.contDiffAt.mul (hχ.contDiffAt.comp z
      ((A.contDiffOn_transMap i j).contDiffAt hnhds))).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with y hy
    classical change (if y ∈ A.transOpen i j then η y * χ (A.transMap i j y) else 0) = _
    simp [hy]
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hev_zero z hz)

/-- Push a smooth function with compact support in `(A.chart j).target` forward to `C^∞(M, ℝ)`. -/
def pushChart [T2Space M] (A : HolomorphicAtlas E M) (j : Fin A.nCharts) {g : E → ℝ}
    (hg : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    (hg_sub : tsupport g ⊆ (A.chart j).target) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun x ↦ by classical exact if x ∈ (A.chart j).source then g (A.chart j x) else 0, fun x ↦ by
    by_cases hx : x ∈ (A.chart j).source
    · have hnhds := (A.chart j).open_source.mem_nhds hx
      refine ((hg.contMDiff.contMDiffAt).comp x
        ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (x := A.center j)).contMDiffAt
        hnhds)).congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with y hy; simp [hy]
    · have hKj_closed : IsClosed ((A.chart j).symm '' tsupport g) :=
        (hg_supp.image_of_continuousOn ((A.chart j).continuousOn_symm.mono hg_sub)).isClosed
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hKj_closed.isOpen_compl.mem_nhds fun ⟨w, hw, hwx⟩ ↦ hx
        (hwx ▸ (A.chart j).map_target (hg_sub hw))] with y hy
      by_cases hyj : y ∈ (A.chart j).source
      · simp only [hyj, ↓reduceIte]
        exact image_eq_zero_of_notMem_tsupport fun hw ↦ hy
          ⟨A.chart j y, hw, (A.chart j).left_inv hyj⟩
      · simp [hyj]⟩

/-- Evaluation formula for `HolomorphicAtlas.pushChart`. -/
@[simp]
theorem pushChart_apply [T2Space M] (A : HolomorphicAtlas E M) (j : Fin A.nCharts) {g : E → ℝ}
    (hg : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    (hg_sub : tsupport g ⊆ (A.chart j).target) (x : M) :
    A.pushChart j hg hg_supp hg_sub x =
      (by classical exact if x ∈ (A.chart j).source then g (A.chart j x) else 0) := by
  unfold pushChart; rfl

end HolomorphicAtlas

/-- Every compact Hausdorff complex manifold admits a finite holomorphic atlas with a subordinate
smooth partition of unity. -/
theorem exists_holomorphicAtlas (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [CompactSpace M]
      [T2Space M] : Nonempty (HolomorphicAtlas E M) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  choose rad hrad_pos hrad_sub using fun x : M ↦ show ∃ r > 0,
    closedBall (chartAt E x x) (2 * r) ⊆ (chartAt E x).target from by
    obtain ⟨δ, hδ, hsub⟩ :=
      Metric.isOpen_iff.mp (chartAt E x).open_target (chartAt E x x)
        ((chartAt E x).map_source (mem_chart_source E x))
    exact ⟨δ / 4, by positivity, (closedBall_subset_ball (by linarith)).trans hsub⟩
  let U (x : M) : Set M := (chartAt E x).source ∩ chartAt E x ⁻¹' ball (chartAt E x x) (rad x)
  have hU_open (x : M) : IsOpen (U x) :=
    (chartAt E x).continuousOn.isOpen_inter_preimage (chartAt E x).open_source isOpen_ball
  obtain ⟨s, hs⟩ :=
    isCompact_univ.elim_finite_subcover U hU_open fun x _ ↦ mem_iUnion.mpr
      ⟨x, mem_chart_source E x, mem_ball_self (hrad_pos x)⟩
  let e := s.equivFin
  let center : Fin s.card → M := fun i ↦ (e.symm i).1
  let V (i : Fin s.card) := U (center i)
  have hV_cover : univ ⊆ ⋃ i, V i := fun x _ ↦ by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact mem_iUnion.mpr ⟨e ⟨y, hy⟩, by simpa [V, center] using hxy⟩
  obtain ⟨f, hf_sub⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ V
      (fun i ↦ hU_open (center i)) hV_cover
  exact ⟨⟨s.card, center, fun i ↦ rad (center i), fun i ↦ hrad_pos (center i),
    fun i ↦ hrad_sub (center i),
    fun x ↦ by obtain ⟨i, hi⟩ := mem_iUnion.mp (hV_cover (mem_univ x)); exact ⟨i, hi⟩,
    fun i ↦ f i, fun i x ↦ f.nonneg i x, fun x ↦ by
      simpa [finsum_eq_sum_of_fintype] using f.sum_eq_one (mem_univ x), fun i ↦ hf_sub i⟩⟩


end TauCeti
end
