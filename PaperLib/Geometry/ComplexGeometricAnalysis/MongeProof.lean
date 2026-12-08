/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeEquiv
public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeEvansKrylov

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Holder.Integral

/-!
# Continuity-Method Proof of the Aubin–Yau Complex Monge–Ampère Theorem

This module proves the Aubin–Yau positive-coefficient complex Monge–Ampère theorem
`aubinYau_mongeAmpere_pos_proof` via the continuity method on the atlas Hölder Banach spaces
`AtlasHolder2 A α` and `AtlasHolder0 A α`:
1. Pointwise inverse and logarithm in `HolderSpace α X ℝ` and strict Fréchet differentiability of
   the logarithm (`hasStrictFDerivAt_holderLogTotal`).
2. Strict Fréchet differentiability of matrix determinants in `HolderSpace α X ℂ`
   (`exists_hasStrictFDerivAt_holderDet`).
3. Openness of the Kähler cone `posKahlerDomain`, construction of the nonlinear Monge–Ampère
   operator `mongeAmpereOp : AtlasHolder2 A α → AtlasHolder0 A α`, and its strict Fréchet
   derivative `linearizedMAEquiv` at any smooth Kähler potential
   (`hasStrictFDerivAt_mongeAmpereOp`).
4. Openness (via the Banach-space inverse function theorem and `contMDiff_of_c2alpha_mongeAmpere`)
   and closedness (via `evansKrylov_c2alpha_estimate`,
   `exists_subseq_c2_tendsto_fin_of_c2alpha_bound`, and `contMDiff_of_c2alpha_mongeAmpere`) of the
   continuity set, concluding existence and uniqueness (`aubinYau_mongeAmpere_pos_proof`).
-/

public section
noncomputable section

open Complex ContinuousLinearMap Filter Matrix MeasureTheory Metric Set TauCeti TauCeti.PDE
open scoped BoundedContinuousFunction ComplexConjugate ComplexOrder ContDiff Manifold
  MatrixOrder NNReal RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace TauCeti.MongeAmpere

section ProofSection

/-! ### Section 1: Pointwise Inverse and Logarithm on `HolderSpace α X ℝ` -/

private theorem abs_log_sub_le {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |Real.log a - Real.log b| ≤ m⁻¹ * |a - b| := by
  have hle (u v : ℝ) (hu : m ≤ u) (hv : m ≤ v) : Real.log u - Real.log v ≤ m⁻¹ * |u - v| := by
    have hu0 : 0 < u := hm.trans_le hu
    have hv0 : 0 < v := hm.trans_le hv
    rw [← Real.log_div hu0.ne' hv0.ne']
    calc Real.log (u / v) ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hu0 hv0)
      _ = (u - v) / v := by field_simp [hv0.ne']
      _ ≤ |u - v| / v := div_le_div_of_nonneg_right (le_abs_self _) hv0.le
      _ ≤ |u - v| / m := div_le_div_of_nonneg_left (abs_nonneg _) hm hv
      _ = m⁻¹ * |u - v| := by ring
  have h2 := hle b a hb ha
  rw [abs_sub_comm] at h2
  exact abs_le.mpr ⟨by linarith, hle a b ha hb⟩

private theorem exists_min_pos_holder {X : Type*} [MetricSpace X] [CompactSpace X]
    {α : ℝ≥0} (f : HolderSpace α X ℝ) (hf : ∀ x : X, 0 < f x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : X, m ≤ f x := by
  by_cases hne : (Set.univ : Set X).Nonempty
  · obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn hne f.continuous.continuousOn
    exact ⟨f x₀, hf x₀, fun x ↦ hx₀ (Set.mem_univ x)⟩
  · exact ⟨1, zero_lt_one, fun x ↦ False.elim (hne ⟨x, Set.mem_univ x⟩)⟩

private theorem holderWith_inv_of_lower_bound {X : Type*} [MetricSpace X] {α : ℝ≥0}
    (f : HolderSpace α X ℝ) {m : ℝ} (hm : 0 < m) (hfm : ∀ x : X, m ≤ f x) :
    HolderWith ((m⁻¹ ^ 2).toNNReal * ‖f‖₊) α (fun x : X ↦ (f x)⁻¹) := by
  refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
  have hfx : 0 < f x := hm.trans_le (hfm x)
  have hfy : 0 < f y := hm.trans_le (hfm y)
  have hdist : dist (f x) (f y) ≤ ‖f‖ * dist x y ^ (α : ℝ) := by
    simpa [coe_nnNorm] using f.holderWith_nnnorm.dist_le x y
  rw [Real.dist_eq] at hdist ⊢
  rw [inv_sub_inv hfx.ne' hfy.ne', abs_div, abs_sub_comm, abs_of_pos (mul_pos hfx hfy)]
  calc |f x - f y| / (f x * f y)
      ≤ |f x - f y| / (m * m) := div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hm hm)
          (mul_le_mul (hfm x) (hfm y) hm.le hfx.le)
    _ = m⁻¹ ^ 2 * |f x - f y| := by field_simp [hm.ne']
    _ ≤ m⁻¹ ^ 2 * (‖f‖ * dist x y ^ (α : ℝ)) := mul_le_mul_of_nonneg_left hdist (by positivity)
    _ = (((m⁻¹ ^ 2).toNNReal * ‖f‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
          rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), coe_nnNorm]; ring

/-- Pointwise multiplicative inverse of a strictly positive function in `HolderSpace α X ℝ`. -/
private def holderInv {X : Type*} [MetricSpace X] [CompactSpace X] {α : ℝ≥0}
    (f : HolderSpace α X ℝ) (hf : ∀ x : X, 0 < f x) : HolderSpace α X ℝ :=
  let hmin := exists_min_pos_holder f hf
  let m : ℝ := hmin.choose
  let hm : 0 < m := hmin.choose_spec.1
  let hfm : ∀ x : X, m ≤ f x := hmin.choose_spec.2
  let f_bcf : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ (f x)⁻¹, f.continuous.inv₀ fun x ↦ (hf x).ne'⟩ (2 * m⁻¹) fun x y ↦ by
      have hbd (z : X) : |(f z)⁻¹| ≤ m⁻¹ := by
        rw [abs_of_pos (inv_pos.mpr (hf z))]; exact inv_anti₀ hm (hfm z)
      rw [Real.dist_eq]
      change |(f x)⁻¹ - (f y)⁻¹| ≤ 2 * m⁻¹
      linarith [abs_sub (f x)⁻¹ (f y)⁻¹, hbd x, hbd y]
  HolderSpace.ofBoundedContinuousFunction f_bcf
    (show HolderWith ((m⁻¹ ^ 2).toNNReal * ‖f‖₊) α (f_bcf : X → ℝ) from
      holderWith_inv_of_lower_bound f hm hfm).memHolder

@[simp]
private theorem holderInv_apply {X : Type*} [MetricSpace X] [CompactSpace X]
    {α : ℝ≥0} (f : HolderSpace α X ℝ) (hf : ∀ x : X, 0 < f x) (x : X) :
    holderInv f hf x = (f x)⁻¹ :=
  HolderSpace.ofBoundedContinuousFunction_apply _ _ x

private theorem norm_holderInv_le {X : Type*} [MetricSpace X] [CompactSpace X]
    {α : ℝ≥0} (f : HolderSpace α X ℝ) (hf : ∀ x : X, 0 < f x) {m : ℝ} (hm : 0 < m)
    (hfm : ∀ x : X, m ≤ f x) :
    ‖holderInv f hf‖ ≤ m⁻¹ + m⁻¹ ^ 2 * ‖f‖ := by
  have hpt : ∀ x : X, ‖holderInv f hf x‖ ≤ m⁻¹ := fun x ↦ by
    rw [holderInv_apply, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hf x))]
    exact inv_anti₀ hm (hfm x)
  have hhol : HolderWith ((m⁻¹ ^ 2).toNNReal * ‖f‖₊) α (holderInv f hf) := by
    rw [show (⇑(holderInv f hf) : X → ℝ) = fun x ↦ (f x)⁻¹ from funext (holderInv_apply f hf)]
    exact holderWith_inv_of_lower_bound f hm hfm
  refine (HolderSpace.norm_le_of_norm_le_of_holderWith (inv_nonneg.mpr hm.le) hpt hhol).trans_eq ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), coe_nnNorm]

/-- Pointwise logarithm of a strictly positive function in `HolderSpace α X ℝ`. -/
private def holderLog {X : Type*} [MetricSpace X] [CompactSpace X] {α : ℝ≥0}
    (f : HolderSpace α X ℝ) (hf : ∀ x : X, 0 < f x) : HolderSpace α X ℝ :=
  let hmin := exists_min_pos_holder f hf
  let m : ℝ := hmin.choose
  let hm : 0 < m := hmin.choose_spec.1
  let hfm : ∀ x : X, m ≤ f x := hmin.choose_spec.2
  let hcont : Continuous (fun x : X ↦ Real.log (f x)) := f.continuous.log fun x ↦ (hf x).ne'
  let hbdd := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  let B : ℝ := max hbdd.choose 0
  let f_bcf : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ Real.log (f x), hcont⟩ (2 * B) fun x y ↦ by
      have hbd (z : X) : |Real.log (f z)| ≤ B := by
        have h1 : |Real.log (f z)| ≤ hbdd.choose := by
          simpa [Real.norm_eq_abs] using hbdd.choose_spec z (Set.mem_univ z)
        exact h1.trans (le_max_left _ _)
      rw [Real.dist_eq]
      change |Real.log (f x) - Real.log (f y)| ≤ 2 * B
      linarith [abs_sub (Real.log (f x)) (Real.log (f y)), hbd x, hbd y]
  HolderSpace.ofBoundedContinuousFunction f_bcf
    (show HolderWith (m⁻¹.toNNReal * ‖f‖₊) α (f_bcf : X → ℝ) by
      refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
      have hdist : dist (f x) (f y) ≤ ‖f‖ * dist x y ^ (α : ℝ) := by
        simpa [coe_nnNorm] using f.holderWith_nnnorm.dist_le x y
      rw [Real.dist_eq] at hdist ⊢
      calc |Real.log (f x) - Real.log (f y)|
          ≤ m⁻¹ * |f x - f y| := abs_log_sub_le hm (hfm x) (hfm y)
        _ ≤ m⁻¹ * (‖f‖ * dist x y ^ (α : ℝ)) := mul_le_mul_of_nonneg_left hdist (by positivity)
        _ = ((m⁻¹.toNNReal * ‖f‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
              rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), coe_nnNorm]; ring).memHolder

@[simp]
private theorem holderLog_apply {X : Type*} [MetricSpace X] [CompactSpace X]
    {α : ℝ≥0} (f : HolderSpace α X ℝ) (hf : ∀ x : X, 0 < f x) (x : X) :
    holderLog f hf x = Real.log (f x) :=
  HolderSpace.ofBoundedContinuousFunction_apply _ _ x

/-- Totalized pointwise logarithm on `HolderSpace α X ℝ` (zero outside the positive cone). -/
private def holderLogTotal {X : Type*} [MetricSpace X] [CompactSpace X] {α : ℝ≥0}
    (f : HolderSpace α X ℝ) : HolderSpace α X ℝ :=
  @dite _ (∀ x : X, 0 < f x) (Classical.propDecidable _) (fun hf ↦ holderLog f hf) (fun _ ↦ 0)

private theorem holderLogTotal_of_pos {X : Type*} [MetricSpace X] [CompactSpace X]
    {α : ℝ≥0} {f : HolderSpace α X ℝ} (hf : ∀ x : X, 0 < f x) :
    holderLogTotal f = holderLog f hf :=
  dite_eq_left hf

/-- Exact integral remainder representation for `holderLogTotal g - holderLogTotal h` near `f₀`. -/
private theorem holderLog_sub_sub_mul_eq {X : Type*} [MetricSpace X] [CompactSpace X]
    {α : ℝ≥0} (hα : 0 < α) {f₀ : HolderSpace α X ℝ} (hf₀ : ∀ x : X, 0 < f₀ x)
    {m δ : ℝ} (hm : 0 < m) (hfm : ∀ x : X, 2 * m ≤ f₀ x) (hδ0 : 0 < δ) (hδm : δ ≤ m)
    {g h : HolderSpace α X ℝ} (hg : g ∈ Metric.ball f₀ δ) (hh : h ∈ Metric.ball f₀ δ) :
    ∃ R : HolderSpace α X ℝ,
      ‖R‖ ≤ 2 * (m⁻¹ + m⁻¹ ^ 2 * (‖f₀‖ + m)) * ‖holderInv f₀ hf₀‖ * δ ∧
      holderLogTotal g - holderLogTotal h - holderInv f₀ hf₀ * (g - h) = R * (g - h) := by
  have hg_dist : ‖g - f₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hg
  have hh_dist : ‖h - f₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hh
  let k : ℝ → HolderSpace α X ℝ := fun t ↦ (1 - t) • h + t • g
  have hk_dist (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖k t - f₀‖ ≤ δ := by
    have heq : k t - f₀ = (1 - t) • (h - f₀) + t • (g - f₀) := by
      ext x; simp [k]; ring
    rw [heq]
    calc ‖(1 - t) • (h - f₀) + t • (g - f₀)‖
        ≤ ‖(1 - t) • (h - f₀)‖ + ‖t • (g - f₀)‖ := norm_add_le _ _
      _ = (1 - t) * ‖h - f₀‖ + t * ‖g - f₀‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
      _ ≤ (1 - t) * δ + t * δ :=
            add_le_add (mul_le_mul_of_nonneg_left hh_dist.le (by linarith [ht.2]))
              (mul_le_mul_of_nonneg_left hg_dist.le ht.1)
      _ = δ := by ring
  have hk_ge (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : X) : m ≤ k t x := by
    have hpt : |k t x - f₀ x| ≤ δ := by
      have h1 : ‖(k t - f₀) x‖ ≤ ‖k t - f₀‖ := (k t - f₀).norm_apply_le x
      simpa [Real.norm_eq_abs] using h1.trans (hk_dist t ht)
    have h2 := (abs_le.mp hpt).1
    linarith [hfm x]
  have hk_pos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : X) : 0 < k t x :=
    hm.trans_le (hk_ge t ht x)
  have hg_pos : ∀ x : X, 0 < g x := fun x ↦ by
    simpa [k] using hk_pos 1 (Set.right_mem_Icc.mpr zero_le_one) x
  have hh_pos : ∀ x : X, 0 < h x := fun x ↦ by
    simpa [k] using hk_pos 0 (Set.left_mem_Icc.mpr zero_le_one) x
  let B_inv : ℝ := m⁻¹ + m⁻¹ ^ 2 * (‖f₀‖ + m)
  have hB_inv0 : 0 ≤ B_inv := by positivity
  let K : ℝ := B_inv * ‖holderInv f₀ hf₀‖ * δ
  have hK0 : 0 ≤ K := by positivity
  let q : ℝ → HolderSpace α X ℝ := fun t ↦
    @dite _ (t ∈ Set.Icc (0 : ℝ) 1) (Classical.propDecidable _)
      (fun ht ↦ holderInv (k t) (hk_pos t ht) * holderInv f₀ hf₀ * (f₀ - k t))
      (fun _ ↦ 0)
  have hq_norm (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖q t‖ ≤ K := by
    have hqt : q t = holderInv (k t) (hk_pos t ht) * holderInv f₀ hf₀ * (f₀ - k t) :=
      dite_eq_left ht
    rw [hqt]
    have hkt_norm : ‖k t‖ ≤ ‖f₀‖ + m := by
      calc ‖k t‖ = ‖f₀ + (k t - f₀)‖ := by abel_nf
        _ ≤ ‖f₀‖ + ‖k t - f₀‖ := norm_add_le _ _
        _ ≤ ‖f₀‖ + δ := add_le_add le_rfl (hk_dist t ht)
        _ ≤ ‖f₀‖ + m := add_le_add le_rfl hδm
    have hinv_bd : ‖holderInv (k t) (hk_pos t ht)‖ ≤ B_inv :=
      (norm_holderInv_le (k t) (hk_pos t ht) hm (hk_ge t ht)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hkt_norm (by positivity)))
    have hsub_bd : ‖f₀ - k t‖ ≤ δ := by
      rw [norm_sub_rev]; exact hk_dist t ht
    calc ‖holderInv (k t) (hk_pos t ht) * holderInv f₀ hf₀ * (f₀ - k t)‖
        ≤ ‖holderInv (k t) (hk_pos t ht) * holderInv f₀ hf₀‖ * ‖f₀ - k t‖ := norm_mul_le _ _
      _ ≤ (‖holderInv (k t) (hk_pos t ht)‖ * ‖holderInv f₀ hf₀‖) * ‖f₀ - k t‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (B_inv * ‖holderInv f₀ hf₀‖) * δ :=
            mul_le_mul (mul_le_mul_of_nonneg_right hinv_bd (norm_nonneg _)) hsub_bd
              (norm_nonneg _) (mul_nonneg hB_inv0 (norm_nonneg _))
  have hq_eq_pt (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      q t x = ((1 - t) * h x + t * g x)⁻¹ - (f₀ x)⁻¹ := by
    have hqt : q t = holderInv (k t) (hk_pos t ht) * holderInv f₀ hf₀ * (f₀ - k t) :=
      dite_eq_left ht
    rw [hqt, HolderSpace.mul_apply, HolderSpace.mul_apply, holderInv_apply, holderInv_apply,
      HolderSpace.sub_apply]
    have hkt_val : k t x = (1 - t) * h x + t * g x := by simp [k]
    rw [hkt_val]
    have hkt0 : (1 - t) * h x + t * g x ≠ 0 := by rw [← hkt_val]; exact (hk_pos t ht x).ne'
    have hf00 : f₀ x ≠ 0 := (hf₀ x).ne'
    field_simp [hkt0, hf00]
  have hq_cont (x : X) : ContinuousOn (fun t ↦ q t x) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    have hc : ContinuousOn (fun t : ℝ ↦ ((1 - t) * h x + t * g x)⁻¹ - (f₀ x)⁻¹) (Set.Icc 0 1) := by
      refine ContinuousOn.sub (ContinuousOn.inv₀ ?_ fun t ht ↦ ?_) continuousOn_const
      · fun_prop
      · have := hk_pos t ht x; simp only [k, HolderSpace.add_apply, HolderSpace.smul_apply,
          smul_eq_mul] at this; exact this.ne'
    exact hc.congr fun t ht ↦ hq_eq_pt x t ht
  have hq_int (x : X) : IntervalIntegrable (fun t ↦ q t x) volume 0 1 :=
    (hq_cont x).intervalIntegrable
  let R_fun : X → ℝ := fun x ↦ ∫ t in (0 : ℝ)..1, q t x
  have hR_hol : HolderWith K.toNNReal α R_fun := by
    have h := TauCeti.holderWith_intervalIntegral (fun t x ↦ q t x) K.toNNReal α hq_int
      fun t ht ↦ by
        rw [Set.uIoc_of_le zero_le_one] at ht
        have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
        have hnn : ‖q t‖₊ ≤ K.toNNReal := by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal K hK0]
          exact hq_norm t ht_icc
        intro x y
        exact ((q t).holderWith_nnnorm x y).trans (by gcongr)
    simpa [R_fun] using h
  have hR_pt (x : X) : |R_fun x| ≤ K := by
    have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖q t x‖ ≤ K := fun t ht ↦ by
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact ((q t).norm_apply_le x).trans (hq_norm t ⟨ht.1.le, ht.2⟩)
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    simpa [R_fun, Real.norm_eq_abs] using h
  let R_bcf : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨R_fun, hR_hol.continuous hα⟩ (2 * K) fun x y ↦ by
      rw [Real.dist_eq]
      calc |R_fun x - R_fun y| ≤ |R_fun x| + |R_fun y| := abs_sub _ _
        _ ≤ K + K := add_le_add (hR_pt x) (hR_pt y)
        _ = 2 * K := by ring
  let R : HolderSpace α X ℝ := HolderSpace.ofBoundedContinuousFunction R_bcf
    (show HolderWith K.toNNReal α (R_bcf : X → ℝ) from hR_hol).memHolder
  have hR_apply (x : X) : R x = R_fun x :=
    HolderSpace.ofBoundedContinuousFunction_apply _ _ x
  have hR_norm : ‖R‖ ≤ 2 * B_inv * ‖holderInv f₀ hf₀‖ * δ := by
    have hR_hol' : HolderWith K.toNNReal α (R : X → ℝ) := by
      have hfn : (⇑R : X → ℝ) = R_fun := funext hR_apply
      rw [hfn]; exact hR_hol
    have h := HolderSpace.norm_le_of_norm_le_of_holderWith hK0
      (fun x ↦ by rw [hR_apply x, Real.norm_eq_abs]; exact hR_pt x) hR_hol'
    rw [Real.coe_toNNReal K hK0] at h
    refine h.trans_eq ?_; dsimp only [K]; ring
  refine ⟨R, hR_norm, ?_⟩
  rw [holderLogTotal_of_pos hg_pos, holderLogTotal_of_pos hh_pos]
  ext x
  simp only [HolderSpace.sub_apply, HolderSpace.mul_apply, holderLog_apply, holderInv_apply]
  rw [hR_apply x]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ Real.log ((1 - s) * h x + s * g x))
        (((1 - t) * h x + t * g x)⁻¹ * (g x - h x)) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 - s) * h x + s * g x) (g x - h x) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * h x) ((0 - 1) * h x) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (h x)
      have h2 : HasDerivAt (fun s : ℝ ↦ s * g x) (1 * g x) t :=
        (hasDerivAt_id t).mul_const (g x)
      convert h1.add h2 using 1; ring
    have hkt0 : (1 - t) * h x + t * g x ≠ 0 := by
      have := hk_pos t ht x
      simp only [k, HolderSpace.add_apply, HolderSpace.smul_apply, smul_eq_mul] at this
      exact this.ne'
    convert hlin.log hkt0 using 1; ring
  have hint_deriv : IntervalIntegrable
      (fun t : ℝ ↦ ((1 - t) * h x + t * g x)⁻¹ * (g x - h x)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    refine (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ ?_).mul continuousOn_const
    have := hk_pos t ht x
    simp only [k, HolderSpace.add_apply, HolderSpace.smul_apply, smul_eq_mul] at this
    exact this.ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_deriv
  have hftc' : Real.log (g x) - Real.log (h x) =
      (∫ t in (0 : ℝ)..1, ((1 - t) * h x + t * g x)⁻¹) * (g x - h x) := by
    rw [← intervalIntegral.integral_mul_const, hftc]
    simp
  have hint_inv : IntervalIntegrable (fun t : ℝ ↦ ((1 - t) * h x + t * g x)⁻¹) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    refine ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ ?_
    have := hk_pos t ht x
    simp only [k, HolderSpace.add_apply, HolderSpace.smul_apply, smul_eq_mul] at this
    exact this.ne'
  have hR_eq : R_fun x = (∫ t in (0 : ℝ)..1, ((1 - t) * h x + t * g x)⁻¹) - (f₀ x)⁻¹ := by
    dsimp only [R_fun]
    have hcongr : ∫ t in (0 : ℝ)..1, q t x =
        ∫ t in (0 : ℝ)..1, (((1 - t) * h x + t * g x)⁻¹ - (f₀ x)⁻¹) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le zero_le_one] at ht; exact hq_eq_pt x t ht
    rw [hcongr, intervalIntegral.integral_sub hint_inv intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul]
  rw [hftc', hR_eq]; ring

/-- Strict Fréchet differentiability of `holderLogTotal` at every strictly positive `f₀`. -/
private theorem hasStrictFDerivAt_holderLogTotal {X : Type*} [MetricSpace X] [CompactSpace X]
    {α : ℝ≥0} (hα : 0 < α) (f₀ : HolderSpace α X ℝ) (hf₀ : ∀ x : X, 0 < f₀ x) :
    HasStrictFDerivAt (holderLogTotal (X := X) (α := α))
      (ContinuousLinearMap.mul ℝ (HolderSpace α X ℝ) (holderInv f₀ hf₀)) f₀ := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨m₀, hm₀, hfm₀⟩ := exists_min_pos_holder f₀ hf₀
  let m : ℝ := m₀ / 2
  have hm : 0 < m := half_pos hm₀
  have hfm : ∀ x : X, 2 * m ≤ f₀ x := fun x ↦ by dsimp only [m]; linarith [hfm₀ x]
  let B : ℝ := 2 * (m⁻¹ + m⁻¹ ^ 2 * (‖f₀‖ + m)) * ‖holderInv f₀ hf₀‖
  have hB0 : 0 ≤ B := by positivity
  let δ : ℝ := min m (c / (B + 1))
  have hδ0 : 0 < δ := lt_min hm (div_pos hc (by linarith))
  have hδm : δ ≤ m := min_le_left _ _
  have hBδ : B * δ ≤ c := by
    have h1 : δ ≤ c / (B + 1) := min_le_right _ _
    have hden : 0 < B + 1 := by linarith
    calc B * δ ≤ (B + 1) * (c / (B + 1)) :=
          mul_le_mul (by linarith) h1 hδ0.le hden.le
      _ = c := mul_div_cancel₀ c hden.ne'
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod (Metric.ball_mem_nhds f₀ hδ0)
    (Metric.ball_mem_nhds f₀ hδ0)] with p hp
  obtain ⟨R, hR_norm, hR_eq⟩ := holderLog_sub_sub_mul_eq hα hf₀ hm hfm hδ0 hδm hp.1 hp.2
  have hmul : ContinuousLinearMap.mul ℝ (HolderSpace α X ℝ) (holderInv f₀ hf₀) (p.1 - p.2) =
      holderInv f₀ hf₀ * (p.1 - p.2) := rfl
  rw [hmul, hR_eq]
  calc ‖R * (p.1 - p.2)‖ ≤ ‖R‖ * ‖p.1 - p.2‖ := norm_mul_le _ _
    _ ≤ (B * δ) * ‖p.1 - p.2‖ := mul_le_mul_of_nonneg_right hR_norm (norm_nonneg _)
    _ ≤ c * ‖p.1 - p.2‖ := mul_le_mul_of_nonneg_right hBδ (norm_nonneg _)

/-! ### Section 2: Strict Fréchet Derivative of Matrix Determinant in `HolderSpace α X ℂ` -/

private theorem exists_hasStrictFDerivAt_finset_prod {U A : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedCommRing A] [NormedAlgebra ℝ A]
    {ι : Type*} (s : Finset ι) (f : ι → U → A) (u₀ : U)
    (hf : ∀ i ∈ s, ∃ D : U →L[ℝ] A, HasStrictFDerivAt (f i) D u₀) :
    ∃ D : U →L[ℝ] A, HasStrictFDerivAt (fun u ↦ ∏ i ∈ s, f i u) D u₀ := by
  induction s using Finset.cons_induction_on with
  | empty => exact ⟨0, by simpa using hasStrictFDerivAt_const (1 : A) u₀⟩
  | cons a t ha ih =>
    obtain ⟨Da, hDa⟩ := hf a (Finset.mem_cons_self a t)
    obtain ⟨Dt, hDt⟩ := ih fun i hi ↦ hf i (Finset.mem_cons.mpr (Or.inr hi))
    have heq : (fun u ↦ ∏ i ∈ Finset.cons a t ha, f i u) =
        fun u ↦ f a u * ∏ i ∈ t, f i u := by funext u; rw [Finset.prod_cons]
    rw [heq]
    exact ⟨_, hDa.mul hDt⟩

private theorem exists_hasStrictFDerivAt_finset_sum {U A : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup A] [NormedSpace ℝ A]
    {ι : Type*} (s : Finset ι) (f : ι → U → A) (u₀ : U)
    (hf : ∀ i ∈ s, ∃ D : U →L[ℝ] A, HasStrictFDerivAt (f i) D u₀) :
    ∃ D : U →L[ℝ] A, HasStrictFDerivAt (fun u ↦ ∑ i ∈ s, f i u) D u₀ := by
  induction s using Finset.cons_induction_on with
  | empty => exact ⟨0, by simpa using hasStrictFDerivAt_const (0 : A) u₀⟩
  | cons a t ha ih =>
    obtain ⟨Da, hDa⟩ := hf a (Finset.mem_cons_self a t)
    obtain ⟨Dt, hDt⟩ := ih fun i hi ↦ hf i (Finset.mem_cons.mpr (Or.inr hi))
    have heq : (fun u ↦ ∑ i ∈ Finset.cons a t ha, f i u) =
        fun u ↦ f a u + ∑ i ∈ t, f i u := by funext u; rw [Finset.sum_cons]
    rw [heq]
    exact ⟨_, hDa.add hDt⟩

/-- Strict Fréchet differentiability of the determinant of a matrix of `HolderSpace α X ℂ`
functions, together with Jacobi's pointwise derivative formula at any positive definite point. -/
private theorem exists_hasStrictFDerivAt_holderDet {U X : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MetricSpace X] {α : ℝ≥0} {n : ℕ}
    (M : Fin n → Fin n → U → HolderSpace α X ℂ)
    (M' : Fin n → Fin n → (U →L[ℝ] HolderSpace α X ℂ)) (u₀ : U)
    (hM : ∀ i j, HasStrictFDerivAt (M i j) (M' i j) u₀) :
    ∃ D : U →L[ℝ] HolderSpace α X ℂ,
      HasStrictFDerivAt (fun u ↦ (Matrix.of fun i j ↦ M i j u).det) D u₀ ∧
      ∀ (h : U) (x : X), (Matrix.of fun i j ↦ M i j u₀ x).PosDef →
        (D h x).re = (Matrix.of fun i j ↦ M i j u₀ x).det.re *
          (((Matrix.of fun i j ↦ M i j u₀ x)⁻¹ * Matrix.of fun i j ↦ M' i j h x).trace).re := by
  have hdet_eq : (fun u ↦ (Matrix.of fun i j ↦ M i j u).det) =
      fun u ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) • ∏ i : Fin n, M (σ i) i u := by
    funext u
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  obtain ⟨D, hD⟩ :
      ∃ D : U →L[ℝ] HolderSpace α X ℂ,
        HasStrictFDerivAt (fun u ↦ (Matrix.of fun i j ↦ M i j u).det) D u₀ := by
    rw [hdet_eq]
    refine exists_hasStrictFDerivAt_finset_sum Finset.univ _ u₀ fun σ _ ↦ ?_
    obtain ⟨Dp, hDp⟩ := exists_hasStrictFDerivAt_finset_prod Finset.univ
      (fun i u ↦ M (σ i) i u) u₀ fun i _ ↦ ⟨M' (σ i) i, hM (σ i) i⟩
    exact ⟨_, hDp.const_smul ((Equiv.Perm.sign σ : ℤ) : ℝ)⟩
  refine ⟨D, hD, fun h x hA ↦ ?_⟩
  have hline : HasDerivAt (fun t : ℝ ↦ u₀ + t • h) h 0 := by
    rw [hasDerivAt_const_add_iff]
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const h
  have h0 : u₀ + (0 : ℝ) • h = u₀ := by simp
  have hL : HasDerivAt (fun t : ℝ ↦ (Matrix.of fun i j ↦ M i j (u₀ + t • h)).det x)
      (D h x) 0 := by
    have hDf : HasFDerivAt (fun u ↦ (Matrix.of fun i j ↦ M i j u).det) D (u₀ + (0 : ℝ) • h) := by
      rw [h0]; exact hD.hasFDerivAt
    have h1 := ((HolderSpace.evalCLM x).hasFDerivAt.comp (u₀ + (0 : ℝ) • h) hDf).comp_hasDerivAt
      (0 : ℝ) hline
    simpa [Function.comp_def] using h1
  have hmap (u : U) : (Matrix.of fun i j ↦ M i j u).det x =
      (Matrix.of fun i j ↦ M i j u x).det := by
    have := (HolderSpace.evalA (α := α) (A := ℂ) x).toRingHom.map_det
      (Matrix.of fun i j ↦ M i j u)
    simpa [Matrix.map] using this
  let A : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ Matrix.of fun i j ↦ M i j (u₀ + t • h) x
  have hA0 : A 0 = Matrix.of fun i j ↦ M i j u₀ x := by
    ext i j; simp [A]
  have hA0_pos : (A 0).PosDef := by rwa [hA0]
  have hLre : HasDerivAt (fun t : ℝ ↦ (A t).det.re) (D h x).re 0 := by
    have hL' : HasDerivAt (fun t : ℝ ↦ (A t).det) (D h x) 0 := by
      simpa only [A, hmap] using hL
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hL'
  have hdet_pos : 0 < (A 0).det.re := det_re_pos_of_posDef hA0_pos
  have hLlog : HasDerivAt (fun t : ℝ ↦ Real.log (A t).det.re) ((D h x).re / (A 0).det.re) 0 :=
    hLre.log hdet_pos.ne'
  have hRlog : HasDerivAt (fun t : ℝ ↦ Real.log (A t).det.re)
      (((A 0)⁻¹ * Matrix.of fun i j ↦ M' i j h x).trace).re 0 :=
    hasDerivAt_log_det_re hA0_pos fun i j ↦ by
      have hMf : HasFDerivAt (M i j) (M' i j) (u₀ + (0 : ℝ) • h) := by
        rw [h0]; exact (hM i j).hasFDerivAt
      have h1 := ((HolderSpace.evalCLM x).hasFDerivAt.comp (u₀ + (0 : ℝ) • h) hMf).comp_hasDerivAt
        (0 : ℝ) hline
      simpa [A, Function.comp_def] using h1
  have heq := hLlog.unique hRlog
  rw [div_eq_iff hdet_pos.ne'] at heq
  rw [heq, hA0, mul_comm]

/-! ### Section 3: Nonlinear Monge–Ampère Operator on `AtlasHolder2 A α` -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- Background Kähler metric chart entry `g_{a, p, q}` as an element of
`HolderSpace α (chartBall A a) ℂ`. -/
private def chartMetricHolder [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    (A : AyHolAtlas E M n) {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (a : Fin A.N) (p q : Fin n) :
    HolderSpace α (chartBall A a) ℂ :=
  let hcd : ContDiffOn ℝ 1
      (fun x : EuclideanSpace ℝ (Fin (2 * n)) ↦
        chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x) p q) (chartBigBall A a) :=
    ((contDiffOn_chartHermitian A.b σ (A.p a) p q).comp
      (realifyComplex n).symm.contDiff.contDiffOn
      (fun x hx ↦ mem_target_of_mem_bigBall A a hx)).of_le (by simp)
  let hhol := exists_holderOnWith_of_contDiffOn_one_closedBall hα1
    (by linarith [A.hr a]) isOpen_ball (chartBall_subset_bigBall A a) hcd
  holderSpaceOfHolderOnWith (isCompact_closedBall _ _)
    (hhol.choose_spec.continuousOn hα) hhol.choose_spec

@[simp]
private theorem chartMetricHolder_apply [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    (A : AyHolAtlas E M n) {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (a : Fin A.N) (p q : Fin n)
    (x : chartBall A a) :
    chartMetricHolder A (σ := σ) hα hα1 a p q x =
      chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x.1) p q :=
  holderSpaceOfHolderOnWith_apply _ _ _ x

/-- Real part of the determinant of the background Kähler chart matrix in `HolderSpace`. -/
private def chartMetricDetHolder [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    (A : AyHolAtlas E M n) {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (a : Fin A.N) :
    HolderSpace α (chartBall A a) ℝ :=
  HolderSpace.compLeftL Complex.reCLM
    (Matrix.of fun p q ↦ chartMetricHolder A (σ := σ) hα hα1 a p q).det

@[simp]
private theorem chartMetricDetHolder_apply [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    (A : AyHolAtlas E M n) {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (a : Fin A.N) (x : chartBall A a) :
    chartMetricDetHolder A (σ := σ) hα hα1 a x =
      (chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x.1)).det.re := by
  dsimp only [chartMetricDetHolder]
  rw [HolderSpace.compLeftL_apply]
  have hmap := (HolderSpace.evalA (α := α) (A := ℂ) x).toRingHom.map_det
    (Matrix.of fun p q ↦ chartMetricHolder A (σ := σ) hα hα1 a p q)
  have hmat : (HolderSpace.evalA (α := α) (A := ℂ) x).toRingHom.mapMatrix
      (Matrix.of fun p q ↦ chartMetricHolder A (σ := σ) hα hα1 a p q) =
      chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x.1) := by
    ext p q; simp
  rw [hmat] at hmap
  simpa using congrArg Complex.re hmap

private theorem chartMetricDetHolder_pos [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    (A : AyHolAtlas E M n) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (a : Fin A.N) (x : chartBall A a) :
    0 < chartMetricDetHolder A (σ := σ) hα hα1 a x := by
  rw [chartMetricDetHolder_apply]
  exact det_re_pos_of_posDef (posDef_chartHermitian A.b hσ (A.p a)
    (mem_target_of_mem_chartBall A a x.2))

/-- Perturbed chart Hermitian matrix entry `g_{a, p, q} + 2 * L_{u, p, q}` in `HolderSpace`. -/
private def chartPerturbedEntry [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    (A : AyHolAtlas E M n) {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (a : Fin A.N) (p q : Fin n)
    (u : AtlasHolder2 A α) : HolderSpace α (chartBall A a) ℂ :=
  chartMetricHolder A (σ := σ) hα hα1 a p q + (2 : ℝ) • leviEntryCLM A α a p q u

/-- Determinant ratio `det(g_σ + 2 L_u).re * det(g_σ).re⁻¹` on chart `a` in `HolderSpace`. -/
private def chartDetRatio [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    (A : AyHolAtlas E M n) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (a : Fin A.N)
    (u : AtlasHolder2 A α) : HolderSpace α (chartBall A a) ℝ :=
  HolderSpace.compLeftL Complex.reCLM
    (Matrix.of fun p q ↦ chartPerturbedEntry A (σ := σ) hα hα1 a p q u).det *
    holderInv (chartMetricDetHolder A (σ := σ) hα hα1 a)
      (chartMetricDetHolder_pos A hσ hα hα1 a)

private theorem chartDetRatio_apply [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    (A : AyHolAtlas E M n) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (a : Fin A.N)
    (u : AtlasHolder2 A α) (x : chartBall A a) :
    chartDetRatio A hσ hα hα1 a u x =
      (chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x.1) +
        (2 : ℂ) • realifyLeviMatrix (evalM2 u ∘ chartMap A a) x.1).det.re *
      (chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x.1)).det.re⁻¹ := by
  dsimp only [chartDetRatio]
  rw [HolderSpace.mul_apply, HolderSpace.compLeftL_apply, holderInv_apply,
    chartMetricDetHolder_apply]
  congr 1
  have hmap := (HolderSpace.evalA (α := α) (A := ℂ) x).toRingHom.map_det
    (Matrix.of fun p q ↦ chartPerturbedEntry A (σ := σ) hα hα1 a p q u)
  have hmat : (HolderSpace.evalA (α := α) (A := ℂ) x).toRingHom.mapMatrix
      (Matrix.of fun p q ↦ chartPerturbedEntry A (σ := σ) hα hα1 a p q u) =
      chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x.1) +
        (2 : ℂ) • realifyLeviMatrix (evalM2 u ∘ chartMap A a) x.1 := by
    ext p q
    simp [chartPerturbedEntry, Complex.real_smul, leviEntryCLM_apply]
  rw [hmat] at hmap
  simpa using congrArg Complex.re hmap

/-- The Kähler cone inside `AtlasHolder2 A α`: elements `u` whose perturbed Hermitian matrix
`g_σ + 2 L_u` is positive definite everywhere on every chart ball `chartBall A a`. -/
private def posKahlerDomain [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ} (A : AyHolAtlas E M n)
    (σ : SmoothTwoForm 𝓘(ℝ, E) M) (α : ℝ≥0) : Set (AtlasHolder2 A α) :=
  { u | ∀ (a : Fin A.N) (x : chartBall A a),
    (chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x.1) +
      (2 : ℂ) • realifyLeviMatrix (evalM2 u ∘ chartMap A a) x.1).PosDef }

private theorem isHermitian_dotProduct_mulVec_im {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (v : Fin n → ℂ) : (star v ⬝ᵥ (H *ᵥ v)).im = 0 := by
  have hconj : star (star v ⬝ᵥ (H *ᵥ v)) = star v ⬝ᵥ (H *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : star (H j i) = H i j := congrFun (congrFun hH.eq i) j
    rw [hij]; ring
  exact Complex.conj_eq_iff_im.mp (by simpa [RCLike.star_def] using hconj)

private theorem re_dotProduct_star_self {n : ℕ} (v : Fin n → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i : Fin n, ‖v i‖ ^ 2 := by
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem abs_re_dotProduct_mulVec_le {n : ℕ} (Δ : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin n → ℂ) :
    |(star v ⬝ᵥ (Δ *ᵥ v)).re| ≤ (∑ p : Fin n, ∑ q : Fin n, ‖Δ p q‖) * (star v ⬝ᵥ v).re := by
  have hv_sq (k : Fin n) : ‖v k‖ ^ 2 ≤ (star v ⬝ᵥ v).re := by
    rw [re_dotProduct_star_self]
    exact Finset.single_le_sum (f := fun i ↦ ‖v i‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have hprod_le (p q : Fin n) : ‖v p‖ * ‖v q‖ ≤ (star v ⬝ᵥ v).re := by
    nlinarith [sq_nonneg (‖v p‖ - ‖v q‖), hv_sq p, hv_sq q]
  have hnorm : ‖star v ⬝ᵥ (Δ *ᵥ v)‖ ≤
      (∑ p : Fin n, ∑ q : Fin n, ‖Δ p q‖) * (star v ⬝ᵥ v).re := by
    rw [dotProduct]
    calc ‖∑ p : Fin n, star v p * (Δ *ᵥ v) p‖
        ≤ ∑ p : Fin n, ‖star v p * (Δ *ᵥ v) p‖ := norm_sum_le _ _
      _ = ∑ p : Fin n, ‖v p‖ * ‖∑ q : Fin n, Δ p q * v q‖ :=
            Finset.sum_congr rfl fun p _ ↦ by rw [norm_mul, Pi.star_apply, norm_star]; rfl
      _ ≤ ∑ p : Fin n, ‖v p‖ * ∑ q : Fin n, ‖Δ p q‖ * ‖v q‖ :=
            Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ by rw [norm_mul]))
              (norm_nonneg _)
      _ = ∑ p : Fin n, ∑ q : Fin n, ‖Δ p q‖ * (‖v p‖ * ‖v q‖) :=
            Finset.sum_congr rfl fun p _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
      _ ≤ ∑ p : Fin n, ∑ q : Fin n, ‖Δ p q‖ * (star v ⬝ᵥ v).re :=
            Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦
              mul_le_mul_of_nonneg_left (hprod_le p q) (norm_nonneg _)
      _ = (∑ p : Fin n, ∑ q : Fin n, ‖Δ p q‖) * (star v ⬝ᵥ v).re := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ ↦ (Finset.sum_mul ..).symm
  exact (Complex.abs_re_le_norm _).trans hnorm

private theorem posDef_of_quadForm_perturbation {n : ℕ} {M₀ M₁ : Matrix (Fin n) (Fin n) ℂ}
    {μ : ℝ} (hM₁ : M₁.IsHermitian)
    (hM₀ : ∀ v : Fin n → ℂ, μ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (M₀ *ᵥ v)).re)
    (hΔ : ∑ p : Fin n, ∑ q : Fin n, ‖(M₁ - M₀) p q‖ < μ) : M₁.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hM₁, fun v hv ↦ Complex.pos_iff.mpr ⟨?_, (isHermitian_dotProduct_mulVec_im hM₁ v).symm⟩⟩
  have hv_pos : 0 < (star v ⬝ᵥ v).re := by
    rw [re_dotProduct_star_self]
    have hex : ∃ i : Fin n, v i ≠ 0 := by
      by_contra h0; push Not at h0; exact hv (funext h0)
    obtain ⟨i, hi⟩ := hex
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi))
      (Finset.single_le_sum (f := fun j ↦ ‖v j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  have hsplit : (star v ⬝ᵥ (M₁ *ᵥ v)).re =
      (star v ⬝ᵥ (M₀ *ᵥ v)).re + (star v ⬝ᵥ ((M₁ - M₀) *ᵥ v)).re := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]; ring
  have hΔ_bd := (abs_le.mp (abs_re_dotProduct_mulVec_le (M₁ - M₀) v)).1
  have hM0_bd := hM₀ v
  nlinarith

private theorem exists_chart_posDef_lower_bound [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ} (A : AyHolAtlas E M n) (σ : SmoothTwoForm 𝓘(ℝ, E) M) {α : ℝ≥0}
    {u₀ : AtlasHolder2 A α} (hu₀ : u₀ ∈ posKahlerDomain A σ α) (a : Fin A.N) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (x : chartBall A a) (v : Fin n → ℂ),
      μ * (star v ⬝ᵥ v).re ≤
        (star v ⬝ᵥ ((chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x.1) +
          (2 : ℂ) • realifyLeviMatrix (evalM2 u₀ ∘ chartMap A a) x.1) *ᵥ v)).re := by
  have hcont (p q : Fin n) : ContinuousOn
      (fun x : EuclideanSpace ℝ (Fin (2 * n)) ↦
        (chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x) +
          (2 : ℂ) • realifyLeviMatrix (evalM2 u₀ ∘ chartMap A a) x) p q)
      (chartBall A a) := by
    have hg : ContinuousOn
        (fun x ↦ chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x) p q)
        (chartBall A a) :=
      ((contDiffOn_chartHermitian A.b σ (A.p a) p q).continuousOn.comp
        (realifyComplex n).symm.continuous.continuousOn
        (fun x hx ↦ mem_target_of_mem_chartBall A a hx))
    have hL : ContinuousOn
        (fun x ↦ realifyLeviMatrix (evalM2 u₀ ∘ chartMap A a) x p q) (chartBall A a) := by
      have h1 : ContinuousOn (fun x ↦ leviEntryMap p q
          (fderiv ℝ (fderiv ℝ (evalM2 u₀ ∘ chartMap A a)) x)) (chartBall A a) :=
        (leviEntryMap p q).continuous.comp_continuousOn
          ((((contDiffOn_bigBall_evalM2 u₀ a).fderiv_of_isOpen (m := 1) isOpen_ball
            (by norm_num)).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono
            (chartBall_subset_bigBall A a))
      exact h1.congr fun x hx ↦ (leviEntryMap_fderiv_fderiv
        ((contDiffOn_bigBall_evalM2 u₀ a).contDiffAt
          (isOpen_ball.mem_nhds (chartBall_subset_bigBall A a hx))) p q).symm
    exact (hg.add ((continuousOn_const (c := (2 : ℂ))).mul hL)).congr fun x _ ↦ by
      simp only [Pi.add_apply, Pi.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  obtain ⟨μ₁, _, hμ₁, _, hqb⟩ := exists_posDef_quadForm_bounds_of_continuousOn
    (isCompact_closedBall _ _) hcont (fun x hx ↦ hu₀ a ⟨x, hx⟩)
  exact ⟨μ₁, hμ₁, fun x v ↦ (hqb x.1 x.2 v).1⟩

private theorem double_sum_mul {n : ℕ} (f : Fin n → Fin n → ℝ) (d : ℝ) :
    (∑ p : Fin n, ∑ q : Fin n, f p q * d) = (∑ p : Fin n, ∑ q : Fin n, f p q) * d := by
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ ↦ (Finset.sum_mul ..).symm

private theorem perturbation_entry_sum_le [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ} (A : AyHolAtlas E M n) (σ : SmoothTwoForm 𝓘(ℝ, E) M) {α : ℝ≥0}
    (a : Fin A.N) (u u₀ : AtlasHolder2 A α) (x : chartBall A a) :
    ∑ p : Fin n, ∑ q : Fin n,
        ‖((chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x.1) +
            (2 : ℂ) • realifyLeviMatrix (evalM2 u ∘ chartMap A a) x.1) -
          (chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x.1) +
            (2 : ℂ) • realifyLeviMatrix (evalM2 u₀ ∘ chartMap A a) x.1)) p q‖ ≤
      (∑ p : Fin n, ∑ q : Fin n, 2 * ‖leviEntryCLM A α a p q‖) * ‖u - u₀‖ := by
  have hpt (p q : Fin n) :
      ‖((chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x.1) +
          (2 : ℂ) • realifyLeviMatrix (evalM2 u ∘ chartMap A a) x.1) -
        (chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x.1) +
          (2 : ℂ) • realifyLeviMatrix (evalM2 u₀ ∘ chartMap A a) x.1)) p q‖ ≤
      2 * ‖leviEntryCLM A α a p q‖ * ‖u - u₀‖ := by
    let L := leviEntryCLM A α a p q
    have hent : ((chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x.1) +
          (2 : ℂ) • realifyLeviMatrix (evalM2 u ∘ chartMap A a) x.1) -
        (chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x.1) +
          (2 : ℂ) • realifyLeviMatrix (evalM2 u₀ ∘ chartMap A a) x.1)) p q =
        (2 : ℂ) * L (u - u₀) x := by
      rw [map_sub, HolderSpace.sub_apply, leviEntryCLM_apply, leviEntryCLM_apply]
      change (chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x.1) p q +
          (2 : ℂ) * realifyLeviMatrix (evalM2 u ∘ chartMap A a) x.1 p q) -
        (chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x.1) p q +
          (2 : ℂ) * realifyLeviMatrix (evalM2 u₀ ∘ chartMap A a) x.1 p q) = _
      ring
    rw [hent, norm_mul, Complex.norm_ofNat]
    have h1 : ‖L (u - u₀) x‖ ≤ ‖L‖ * ‖u - u₀‖ :=
      ((L (u - u₀)).norm_apply_le x).trans (L.le_opNorm (u - u₀))
    nlinarith
  exact (Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hpt p q).trans_eq
    (double_sum_mul (fun p q ↦ 2 * ‖leviEntryCLM A α a p q‖) ‖u - u₀‖)

/-- Openness of `posKahlerDomain A σ α` in `AtlasHolder2 A α`. -/
private theorem isOpen_posKahlerDomain [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    (A : AyHolAtlas E M n) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (α : ℝ≥0) : IsOpen (posKahlerDomain A σ α) := by
  rw [Metric.isOpen_iff]
  intro u₀ hu₀
  by_cases hN : A.N = 0
  · exact ⟨1, zero_lt_one, fun u _ (a : Fin A.N) ↦ absurd a.isLt (by omega)⟩
  have huniv_ne : (Finset.univ : Finset (Fin A.N)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hN⟩, Finset.mem_univ _⟩
  choose μ hμ_pos hμ_bd using exists_chart_posDef_lower_bound A σ hu₀
  let C_op (a : Fin A.N) : ℝ := ∑ p : Fin n, ∑ q : Fin n, 2 * ‖leviEntryCLM A α a p q‖
  have hCop0 (a : Fin A.N) : 0 ≤ C_op a :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  let δ : ℝ := Finset.univ.inf' huniv_ne fun a ↦ μ a / (C_op a + 1)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff huniv_ne).mpr fun a _ ↦
    div_pos (hμ_pos a) (by linarith [hCop0 a])
  refine ⟨δ, hδ_pos, fun u hu a x ↦ ?_⟩
  have hdist : ‖u - u₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hu
  have hδ_le : δ ≤ μ a / (C_op a + 1) :=
    Finset.inf'_le (fun b ↦ μ b / (C_op b + 1)) (Finset.mem_univ a)
  have hCa_lt : C_op a * ‖u - u₀‖ < μ a := by
    have hden : 0 < C_op a + 1 := by linarith [hCop0 a]
    calc C_op a * ‖u - u₀‖ ≤ C_op a * δ := mul_le_mul_of_nonneg_left hdist.le (hCop0 a)
      _ ≤ C_op a * (μ a / (C_op a + 1)) := mul_le_mul_of_nonneg_left hδ_le (hCop0 a)
      _ < (C_op a + 1) * (μ a / (C_op a + 1)) :=
            mul_lt_mul_of_pos_right (by linarith) (div_pos (hμ_pos a) hden)
      _ = μ a := mul_div_cancel₀ (μ a) hden.ne'
  have hHerm₁ : (chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x.1) +
      (2 : ℂ) • realifyLeviMatrix (evalM2 u ∘ chartMap A a) x.1).IsHermitian := by
    have hgH := (posDef_chartHermitian A.b hσ (A.p a)
      (mem_target_of_mem_chartBall A a x.2)).isHermitian
    have hLH := isHermitian_realifyLeviMatrix ((contDiffOn_bigBall_evalM2 u a).contDiffAt
      (isOpen_ball.mem_nhds (chartBall_subset_bigBall A a x.2)))
    have h2L : ((2 : ℂ) • realifyLeviMatrix (evalM2 u ∘ chartMap A a) x.1).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hLH.eq]; simp
    exact hgH.add h2L
  exact posDef_of_quadForm_perturbation hHerm₁ (hμ_bd a x)
    ((perturbation_entry_sum_le A σ a u u₀ x).trans_lt hCa_lt)

/-- Single-chart nonlinear Monge–Ampère operator
`log(det(g_σ + 2 L_u).re / det(g_σ).re) - lam u`. -/
private def mongeAmpereChart [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    (A : AyHolAtlas E M n) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (lam : ℝ) (a : Fin A.N)
    (u : AtlasHolder2 A α) : HolderSpace α (chartBall A a) ℝ :=
  holderLogTotal (chartDetRatio A hσ hα hα1 a u) - lam • (toAtlasHolder0 A α u).1 a

private theorem mongeAmpereChart_mem_atlasHolder0 [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ} (A : AyHolAtlas E M n) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (lam : ℝ) {u : AtlasHolder2 A α}
    (hu : u ∈ posKahlerDomain A σ α) :
    (fun a : Fin A.N ↦ mongeAmpereChart A hσ hα hα1 lam a u) ∈ atlasHolder0Submodule A α := by
  rw [mem_atlasHolder0Submodule_iff]
  intro a₁ a₂ x₁ x₂ hov
  dsimp only [mongeAmpereChart]
  have hpos (a : Fin A.N) (x : chartBall A a) : 0 < chartDetRatio A hσ hα hα1 a u x := by
    rw [chartDetRatio_apply]
    exact mul_pos (det_re_pos_of_posDef (hu a x))
      (inv_pos.mpr (det_re_pos_of_posDef (posDef_chartHermitian A.b hσ (A.p a)
        (mem_target_of_mem_chartBall A a x.2))))
  rw [HolderSpace.sub_apply, HolderSpace.sub_apply, holderLogTotal_of_pos (hpos a₁),
    holderLogTotal_of_pos (hpos a₂), holderLog_apply, holderLog_apply,
    HolderSpace.smul_apply, HolderSpace.smul_apply, toAtlasHolder0_apply, toAtlasHolder0_apply,
    ((mem_atlasHolder2Submodule_iff A α u.1).mp u.2).1 a₁ a₂ x₁ x₂ hov]
  congr 2
  rw [chartDetRatio_apply, chartDetRatio_apply]
  obtain ⟨T, hT, hg_ov, hL_ov⟩ := chartHermitian_and_levi_overlap A a₁ a₂
    (chartBall_subset_bigBall A a₁ x₁.2) (chartBall_subset_bigBall A a₂ x₂.2) hov
  have hg_eq := hg_ov σ hσ.invariant
  have hL_eq := hL_ov (evalM2 u)
    ((contDiffOn_bigBall_evalM2 u a₂).contDiffAt
      (isOpen_ball.mem_nhds (chartBall_subset_bigBall A a₂ x₂.2)))
  have hdetT_pos : 0 < Complex.normSq T.det := by
    have hne : T.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det T).mp hT)
    exact Complex.normSq_pos.mpr hne
  have hconj_det (X : Matrix (Fin n) (Fin n) ℂ) :
      (Tᴴ * X * T).det.re = Complex.normSq T.det * X.det.re := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, mul_right_comm,
      RCLike.star_def, ← Complex.normSq_eq_conj_mul_self]
    simp [Complex.mul_re]
  have hpert_eq : chartHermitian A.b σ (A.p a₁) ((realifyComplex n).symm x₁.1) +
      (2 : ℂ) • realifyLeviMatrix (evalM2 u ∘ chartMap A a₁) x₁.1 =
      Tᴴ * (chartHermitian A.b σ (A.p a₂) ((realifyComplex n).symm x₂.1) +
        (2 : ℂ) • realifyLeviMatrix (evalM2 u ∘ chartMap A a₂) x₂.1) * T := by
    rw [hg_eq, hL_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hpert_eq, hg_eq, hconj_det, hconj_det, mul_inv]
  field_simp [hdetT_pos.ne']

/-- Global nonlinear Monge–Ampère operator `AtlasHolder2 A α → AtlasHolder0 A α` (supported on
`posKahlerDomain A σ α`). -/
private def mongeAmpereOp [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    (A : AyHolAtlas E M n) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (lam : ℝ)
    (u : AtlasHolder2 A α) : AtlasHolder0 A α :=
  @dite _ (u ∈ posKahlerDomain A σ α) (Classical.propDecidable _)
    (fun hu ↦ ⟨fun a ↦ mongeAmpereChart A hσ hα hα1 lam a u,
      mongeAmpereChart_mem_atlasHolder0 A hσ hα hα1 lam hu⟩)
    (fun _ ↦ 0)

private theorem ofSmooth2_perturbedMatrix_eq [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ} (A : AyHolAtlas E M n) (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    {α : ℝ≥0} (hα1 : α ≤ 1) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (a : Fin A.N) (x : chartBall A a) :
    chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x.1) +
        (2 : ℂ) • realifyLeviMatrix (evalM2 (ofSmooth2 A hα1 φ) ∘ chartMap A a) x.1 =
      chartHermitian A.b (σ.perturbedForm φ) (A.p a) ((realifyComplex n).symm x.1) := by
  rw [chartHermitian_perturbedForm A.b σ φ (A.p a) (mem_target_of_mem_chartBall A a x.2)]
  congr 2
  rw [realifyLeviMatrix_def]
  have hfn : (evalM2 (ofSmooth2 A hα1 φ) ∘ chartMap A a) ∘ realifyComplex n =
      φ ∘ chartPoint A.b (A.p a) := by
    funext w
    change evalM2 (ofSmooth2 A hα1 φ)
        (chartPoint A.b (A.p a) ((realifyComplex n).symm (realifyComplex n w))) =
      φ (chartPoint A.b (A.p a) w)
    rw [evalM2_ofSmooth2, ContinuousLinearEquiv.symm_apply_apply]
  rw [hfn]

private theorem ofSmooth2_mem_posKahlerDomain [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ} (A : AyHolAtlas E M n) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {α : ℝ≥0} (hα1 : α ≤ 1) {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ : φ ∈ σ.kahlerPotentials) :
    ofSmooth2 A hα1 φ ∈ posKahlerDomain A σ α := fun a x ↦ by
  rw [ofSmooth2_perturbedMatrix_eq A σ hα1 φ a x]
  exact posDef_chartHermitian A.b ((hσ.isKahler_perturbedForm_iff φ).mpr hφ) (A.p a)
    (mem_target_of_mem_chartBall A a x.2)

private theorem hasStrictFDerivAt_const_add_clm
    {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v₀ : V) (L : U →L[ℝ] V) (u₀ : U) {f : U → V} (hf : ∀ u, f u = v₀ + L u) :
    HasStrictFDerivAt f L u₀ := by
  have h1 := (hasStrictFDerivAt_const v₀ u₀).add L.hasStrictFDerivAt
  rw [zero_add] at h1
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ (hf u).symm)

private theorem hasStrictFDerivAt_logDetRatio_sub
    {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [MetricSpace X] [CompactSpace X] {α : ℝ≥0} (hα : 0 < α) {n : ℕ}
    (M : Fin n → Fin n → U → HolderSpace α X ℂ)
    (M' : Fin n → Fin n → U →L[ℝ] HolderSpace α X ℂ)
    (c : HolderSpace α X ℝ) (hc : ∀ x : X, 0 < c x)
    (L_sub : U →L[ℝ] HolderSpace α X ℝ) (u₀ : U)
    (hM : ∀ p q, HasStrictFDerivAt (M p q) (M' p q) u₀)
    (hpos₀ : ∀ x : X, (Matrix.of fun p q ↦ M p q u₀ x).PosDef)
    {F : U → HolderSpace α X ℝ} {DF : U →L[ℝ] HolderSpace α X ℝ}
    (hF : ∀ u, F u = holderLogTotal (HolderSpace.compLeftL Complex.reCLM
      (Matrix.of fun p q ↦ M p q u).det * holderInv c hc) - L_sub u)
    (hDF : ∀ (h : U) (x : X), DF h x =
      (((Matrix.of fun p q ↦ M p q u₀ x)⁻¹ * Matrix.of fun p q ↦ M' p q h x).trace).re -
        L_sub h x) :
    HasStrictFDerivAt F DF u₀ := by
  obtain ⟨D_det, hD_det, hD_det_pt⟩ := exists_hasStrictFDerivAt_holderDet M M' u₀ hM
  let mulInv : HolderSpace α X ℝ →L[ℝ] HolderSpace α X ℝ :=
    (ContinuousLinearMap.mul ℝ (HolderSpace α X ℝ)).flip (holderInv c hc)
  let ratio : U → HolderSpace α X ℝ := fun u ↦
    HolderSpace.compLeftL Complex.reCLM (Matrix.of fun p q ↦ M p q u).det * holderInv c hc
  have hratio_deriv : HasStrictFDerivAt ratio
      (mulInv.comp ((HolderSpace.compLeftL Complex.reCLM).comp D_det)) u₀ := by
    have hre := (HolderSpace.compLeftL Complex.reCLM).hasStrictFDerivAt.comp u₀ hD_det
    have h1 := mulInv.hasStrictFDerivAt.comp u₀ hre
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
      simp only [ratio, mulInv, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'])
  have hratio_val (x : X) :
      ratio u₀ x = (Matrix.of fun p q ↦ M p q u₀ x).det.re * (c x)⁻¹ := by
    dsimp only [ratio]
    rw [HolderSpace.mul_apply, HolderSpace.compLeftL_apply, Complex.reCLM_apply, holderInv_apply]
    congr 1
    have hmap := (HolderSpace.evalA (α := α) (A := ℂ) x).toRingHom.map_det
      (Matrix.of fun p q ↦ M p q u₀)
    have hmat : (HolderSpace.evalA (α := α) (A := ℂ) x).toRingHom.mapMatrix
        (Matrix.of fun p q ↦ M p q u₀) = Matrix.of fun p q ↦ M p q u₀ x := by
      ext p q; simp
    rw [hmat] at hmap
    simpa using congrArg Complex.re hmap
  have hratio_pos : ∀ x : X, 0 < ratio u₀ x := fun x ↦ by
    rw [hratio_val x]
    exact mul_pos (det_re_pos_of_posDef (hpos₀ x)) (inv_pos.mpr (hc x))
  have hlog := (hasStrictFDerivAt_holderLogTotal hα (ratio u₀) hratio_pos).comp u₀ hratio_deriv
  have htot := (hlog.sub L_sub.hasStrictFDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ (hF u).symm)
  refine htot.congr_fderiv ?_
  ext h x
  rw [hDF h x]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, mulInv,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', HolderSpace.sub_apply,
    HolderSpace.mul_apply, HolderSpace.compLeftL_apply, Complex.reCLM_apply, holderInv_apply]
  congr 1
  rw [hD_det_pt h x (hpos₀ x), hratio_val x]
  have hdet_pos : 0 < (Matrix.of fun p q ↦ M p q u₀ x).det.re := det_re_pos_of_posDef (hpos₀ x)
  have hcx_pos : 0 < c x := hc x
  field_simp [hdet_pos.ne', hcx_pos.ne']

/-- Strict Fréchet derivative of `mongeAmpereChart` at `ofSmooth2 A hα1 φ` equals
`linearizedChartCLM`. -/
private theorem hasStrictFDerivAt_mongeAmpereChart [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ} (A : AyHolAtlas E M n)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (lam : ℝ) (a : Fin A.N) :
    HasStrictFDerivAt (mongeAmpereChart A hσ hα hα1 lam a)
      (linearizedChartCLM A hσ hφ hα hα1 lam a) (ofSmooth2 A hα1 φ) := by
  let u₀ := ofSmooth2 A hα1 φ
  have hσ_φ : (σ.perturbedForm φ).IsKahlerForm E := (hσ.isKahler_perturbedForm_iff φ).mpr hφ
  let M' (p q : Fin n) : AtlasHolder2 A α →L[ℝ] HolderSpace α (chartBall A a) ℂ :=
    (2 : ℝ) • leviEntryCLM A α a p q
  let L_sub : AtlasHolder2 A α →L[ℝ] HolderSpace α (chartBall A a) ℝ :=
    lam • (((ContinuousLinearMap.proj (R := ℝ) a).comp
      (atlasHolder0Submodule A α).subtypeL).comp (toAtlasHolder0 A α))
  have hmat₀ (x : chartBall A a) :
      (Matrix.of fun p q ↦ chartPerturbedEntry A (σ := σ) hα hα1 a p q u₀ x) =
      chartHermitian A.b (σ.perturbedForm φ) (A.p a) ((realifyComplex n).symm x.1) := by
    rw [← ofSmooth2_perturbedMatrix_eq A σ hα1 φ a x]
    ext p q
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      chartPerturbedEntry, HolderSpace.add_apply, HolderSpace.smul_apply,
      chartMetricHolder_apply, leviEntryCLM_apply, Complex.real_smul, u₀]
    norm_cast
  have hmatL (h : AtlasHolder2 A α) (x : chartBall A a) :
      (Matrix.of fun p q ↦ M' p q h x) =
      (2 : ℂ) • realifyLeviMatrix (evalM2 h ∘ chartMap A a) x.1 := by
    ext p q
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, M', smul_apply,
      HolderSpace.smul_apply, leviEntryCLM_apply, Complex.real_smul]
    norm_cast
  have hM (p q : Fin n) :
      HasStrictFDerivAt (chartPerturbedEntry A (σ := σ) hα hα1 a p q) (M' p q) u₀ :=
    hasStrictFDerivAt_const_add_clm (chartMetricHolder A (σ := σ) hα hα1 a p q) (M' p q) u₀
      fun u ↦ by simp only [chartPerturbedEntry, M', smul_apply]
  have hpos₀ (x : chartBall A a) :
      (Matrix.of fun p q ↦ chartPerturbedEntry A (σ := σ) hα hα1 a p q u₀ x).PosDef := by
    rw [hmat₀ x]
    exact posDef_chartHermitian A.b hσ_φ (A.p a) (mem_target_of_mem_chartBall A a x.2)
  have hF (u : AtlasHolder2 A α) :
      mongeAmpereChart A hσ hα hα1 lam a u =
        holderLogTotal (HolderSpace.compLeftL Complex.reCLM
          (Matrix.of fun p q ↦ chartPerturbedEntry A (σ := σ) hα hα1 a p q u).det *
          holderInv (chartMetricDetHolder A (σ := σ) hα hα1 a)
            (chartMetricDetHolder_pos A hσ hα hα1 a)) - L_sub u := by
    simp only [mongeAmpereChart, chartDetRatio, L_sub, smul_apply,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, ContinuousLinearMap.proj_apply]
  have hDF (h : AtlasHolder2 A α) (x : chartBall A a) :
      linearizedChartCLM A hσ hφ hα hα1 lam a h x =
        (((Matrix.of fun p q ↦ chartPerturbedEntry A (σ := σ) hα hα1 a p q u₀ x)⁻¹ *
          Matrix.of fun p q ↦ M' p q h x).trace).re - L_sub h x := by
    rw [linearizedChartCLM_apply, hmat₀ x, hmatL h x]
    simp only [L_sub, smul_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      ContinuousLinearMap.proj_apply, HolderSpace.smul_apply, toAtlasHolder0_apply, smul_eq_mul]
  exact hasStrictFDerivAt_logDetRatio_sub hα
    (fun p q ↦ chartPerturbedEntry A (σ := σ) hα hα1 a p q) M'
    (chartMetricDetHolder A (σ := σ) hα hα1 a) (chartMetricDetHolder_pos A hσ hα hα1 a)
    L_sub u₀ hM hpos₀ hF hDF

private theorem hasStrictFDerivAt_of_submodule_pi {U : Type*} {N : ℕ} {Y : Fin N → Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [∀ a, NormedAddCommGroup (Y a)] [∀ a, NormedSpace ℝ (Y a)]
    {S : Submodule ℝ (∀ a, Y a)} {F : U → S} {D : U →L[ℝ] S}
    {f : ∀ a, U → Y a} {Df : ∀ a, U →L[ℝ] Y a} {u₀ : U} {W : Set U} (hW : W ∈ 𝓝 u₀)
    (hF : ∀ u ∈ W, ∀ a, (F u).1 a = f a u) (hD : ∀ v a, (D v).1 a = Df a v)
    (hf : ∀ a, HasStrictFDerivAt (f a) (Df a) u₀) :
    HasStrictFDerivAt F D u₀ := by
  have hpi : HasStrictFDerivAt (fun u a ↦ f a u) (ContinuousLinearMap.pi Df) u₀ :=
    hasStrictFDerivAt_pi.mpr hf
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hpi ⊢
  intro c hc
  rw [nhds_prod_eq] at hpi ⊢
  filter_upwards [hpi hc, Filter.prod_mem_prod hW hW] with p hp hdom
  have hnorm_eq :
      ‖F p.1 - F p.2 - D (p.1 - p.2)‖ =
        ‖(fun a ↦ f a p.1) - (fun a ↦ f a p.2) -
          (ContinuousLinearMap.pi Df) (p.1 - p.2)‖ := by
    rw [← Submodule.norm_coe]
    congr 1
    funext a
    change ((F p.1).1 a - (F p.2).1 a) - (D (p.1 - p.2)).1 a =
      (f a p.1 - f a p.2) - Df a (p.1 - p.2)
    rw [hF p.1 hdom.1 a, hF p.2 hdom.2 a, hD (p.1 - p.2) a]
  rw [hnorm_eq]
  exact hp

/-- Strict Fréchet derivative of `mongeAmpereOp` at `ofSmooth2 A hα1.le φ` is
`linearizedMAEquiv`. -/
private theorem hasStrictFDerivAt_mongeAmpereOp [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    (A : AyHolAtlas E M n) (hb : A.b = Module.finBasisOfFinrankEq ℂ E hn)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam) :
    HasStrictFDerivAt (mongeAmpereOp A hσ hα hα1.le lam)
      (linearizedMAEquiv hn hn1 A hb hσ hφ hα hα1 hlam :
        AtlasHolder2 A α →L[ℝ] AtlasHolder0 A α)
      (ofSmooth2 A hα1.le φ) :=
  hasStrictFDerivAt_of_submodule_pi
    (S := atlasHolder0Submodule A α)
    (W := posKahlerDomain A σ α)
    ((isOpen_posKahlerDomain A hσ α).mem_nhds
      (ofSmooth2_mem_posKahlerDomain A hσ hα1.le hφ))
    (fun u hu a ↦ by
      have hdef : mongeAmpereOp A hσ hα hα1.le lam u =
          ⟨fun b ↦ mongeAmpereChart A hσ hα hα1.le lam b u,
            mongeAmpereChart_mem_atlasHolder0 A hσ hα hα1.le lam hu⟩ := dite_eq_left hu
      rw [hdef])
    (fun v a ↦ by
      change (linearizedMAEquiv hn hn1 A hb hσ hφ hα hα1 hlam v).1 a = _
      rw [linearizedMAEquiv_apply, linearizedMAOp_apply])
    (fun a ↦ hasStrictFDerivAt_mongeAmpereChart A hσ hφ hα hα1.le lam a)

/-! ### Section 4: Continuity Method and Main Proof -/

/-- The continuity-method solution set `S ⊆ [0, 1]` for `(σ + i∂∂̄ φ)^n = exp(lam φ + t F) σ^n`. -/
private def continuitySet [IsManifold 𝓘(ℂ, E) ∞ M]
    (σ : SmoothTwoForm 𝓘(ℝ, E) M) (n : ℕ) (lam : ℝ)
    (F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : Set ℝ :=
  { t ∈ Set.Icc (0 : ℝ) 1 |
    ∃ φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      φ ∈ σ.kahlerPotentials ∧
        (σ.perturbedForm φ).wedgePow n =
          SmoothForm.funSMulₗ
            ⟨fun x ↦ Real.exp (lam * φ x + t * F x),
              Real.contDiff_exp.contMDiff.comp
                ((contMDiff_const.mul φ.contMDiff).add (contMDiff_const.mul F.contMDiff))⟩
            (σ.wedgePow n) }

private theorem zero_mem_continuitySet [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (n : ℕ) (lam : ℝ) (F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    (0 : ℝ) ∈ continuitySet σ n lam F := by
  refine ⟨⟨le_rfl, zero_le_one⟩, 0, hσ.zero_mem_kahlerPotentials, ?_⟩
  rw [SmoothTwoForm.perturbedForm_zero]
  let g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun x ↦ Real.exp (lam * (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) x + (0 : ℝ) * F x),
      Real.contDiff_exp.contMDiff.comp
        ((contMDiff_const.mul (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯).contMDiff).add
          (contMDiff_const.mul F.contMDiff))⟩
  change σ.wedgePow n = SmoothForm.funSMulₗ g (σ.wedgePow n)
  ext x v
  rw [SmoothForm.coe_funSMulₗ g (σ.wedgePow n)]
  have hg : g x = 1 := by simp [g]
  simp [hg]

/-- Openness of `continuitySet` relative to `[0, 1]` via the Banach-space inverse function theorem
and elliptic bootstrapping `contMDiff_of_c2alpha_mongeAmpere`. -/
private theorem continuitySet_open_near [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    (A : AyHolAtlas E M n) (hb : A.b = Module.finBasisOfFinrankEq ℂ E hn)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam)
    (F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {t₀ : ℝ} (ht₀ : t₀ ∈ continuitySet σ n lam F) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ → t ∈ continuitySet σ n lam F := by
  obtain ⟨_, φ₀, hφ₀, hMA₀⟩ := ht₀
  let u₀ := ofSmooth2 A hα1.le φ₀
  let L := linearizedMAEquiv hn hn1 A hb hσ hφ₀ hα hα1 hlam
  have hstrict := hasStrictFDerivAt_mongeAmpereOp hn hn1 A hb hσ hφ₀ hα hα1 hlam
  have hu₀_dom : u₀ ∈ posKahlerDomain A σ α := ofSmooth2_mem_posKahlerDomain A hσ hα1.le hφ₀
  have hMA_u₀ : mongeAmpereOp A hσ hα hα1.le lam u₀ = t₀ • ofSmooth0 A hα1.le F := by
    refine ext_evalM0 fun q ↦ ?_
    obtain ⟨a, y, hy, rfl⟩ := A.hcov q
    have hy' : y ∈ chartBall A a :=
      ball_subset_closedBall (ball_subset_ball (by linarith [A.hr a]) hy)
    change evalM0 (mongeAmpereOp A hσ hα hα1.le lam u₀)
        (chartMap A a (⟨y, hy'⟩ : chartBall A a).1) =
      evalM0 (t₀ • ofSmooth0 A hα1.le F) (chartMap A a (⟨y, hy'⟩ : chartBall A a).1)
    rw [evalM0_chartMap, evalM0_chartMap]
    have hdef : (mongeAmpereOp A hσ hα hα1.le lam u₀).1 a =
        mongeAmpereChart A hσ hα hα1.le lam a u₀ := by
      dsimp only [mongeAmpereOp]; rw [dite_eq_left hu₀_dom]
    rw [hdef]
    have hratio_eq : chartDetRatio A hσ hα hα1.le a u₀ ⟨y, hy'⟩ =
        Real.exp (lam * φ₀ (chartMap A a y) + t₀ * F (chartMap A a y)) := by
      rw [chartDetRatio_apply, ofSmooth2_perturbedMatrix_eq A σ hα1.le φ₀ a ⟨y, hy'⟩]
      have hdet_global := (mongeAmpere_eq_iff_det A.b hσ φ₀ _).mp hMA₀ (chartMap A a y)
      have hratio_ch := chartHermitian_det_ratio_eq A.b hσ (hσ.invariant.perturbedForm φ₀)
        (A.p a) (mem_target_of_mem_chartBall A a hy')
      have hdetσ_pos : 0 < (twoFormMatrix A.b (smoothTwoFormAt σ (chartMap A a y))).det.re :=
        det_re_pos_of_posDef (posDef_twoFormMatrix_of_isKahler A.b hσ (chartMap A a y))
      rw [← div_eq_mul_inv, hratio_ch, hdet_global]
      exact mul_div_cancel_right₀ _ hdetσ_pos.ne'
    have hratio_pos : ∀ x : chartBall A a, 0 < chartDetRatio A hσ hα hα1.le a u₀ x := fun x ↦ by
      rw [chartDetRatio_apply, ofSmooth2_perturbedMatrix_eq A σ hα1.le φ₀ a x]
      exact mul_pos
        (det_re_pos_of_posDef (posDef_chartHermitian A.b
          ((hσ.isKahler_perturbedForm_iff φ₀).mpr hφ₀) (A.p a)
          (mem_target_of_mem_chartBall A a x.2)))
        (inv_pos.mpr (det_re_pos_of_posDef (posDef_chartHermitian A.b hσ (A.p a)
          (mem_target_of_mem_chartBall A a x.2))))
    dsimp only [mongeAmpereChart]
    rw [HolderSpace.sub_apply, holderLogTotal_of_pos hratio_pos, holderLog_apply, hratio_eq,
      Real.log_exp, HolderSpace.smul_apply, toAtlasHolder0_apply, ofSmooth2_apply_fst]
    change lam * φ₀ (chartMap A a y) + t₀ * F (chartMap A a y) - lam * φ₀ (chartMap A a y) =
      t₀ * (ofSmooth0 A hα1.le F).1 a ⟨y, hy'⟩
    rw [ofSmooth0_apply]; ring
  let gInv := hstrict.localInverse (mongeAmpereOp A hσ hα hα1.le lam) L u₀
  have hright : ∀ᶠ y in 𝓝 (t₀ • ofSmooth0 A hα1.le F),
      mongeAmpereOp A hσ hα hα1.le lam (gInv y) = y := by
    rw [← hMA_u₀]; exact hstrict.eventually_right_inverse
  have hdom : ∀ᶠ y in 𝓝 (t₀ • ofSmooth0 A hα1.le F),
      gInv y ∈ posKahlerDomain A σ α := by
    rw [← hMA_u₀]
    exact hstrict.localInverse_tendsto.eventually
      ((isOpen_posKahlerDomain A hσ α).mem_nhds hu₀_dom)
  have hcont_t : Continuous (fun t : ℝ ↦ t • ofSmooth0 A hα1.le F) :=
    continuous_id.smul continuous_const
  have hev_t : ∀ᶠ t in 𝓝 t₀,
      mongeAmpereOp A hσ hα hα1.le lam (gInv (t • ofSmooth0 A hα1.le F)) =
        t • ofSmooth0 A hα1.le F ∧
      gInv (t • ofSmooth0 A hα1.le F) ∈ posKahlerDomain A σ α :=
    (hcont_t.continuousAt.tendsto.eventually (hright.and hdom))
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp hev_t
  refine ⟨δ, hδ, fun t ht_icc ht_dist ↦ ?_⟩
  have hball : t ∈ Metric.ball t₀ δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht_dist
  obtain ⟨hsol, hpos_t⟩ := hδ_ball hball
  let u_t := gInv (t • ofSmooth0 A hα1.le F)
  have hu_eq : ∀ a : Fin A.N,
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (2 * n))) ((9 / 8) * A.r a),
        (chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x) +
          (2 : ℂ) • realifyLeviMatrix (evalM2 u_t ∘ chartMap A a) x).det.re =
        Real.exp (lam * evalM2 u_t (chartMap A a x) + (t • F) (chartMap A a x)) *
          (chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x)).det.re := by
    intro a x hx
    have hx' : x ∈ chartBall A a := ball_subset_closedBall hx
    have hcomp := congrArg (fun f : AtlasHolder0 A α ↦ f.1 a ⟨x, hx'⟩) hsol
    have hdef : (mongeAmpereOp A hσ hα hα1.le lam u_t).1 a =
        mongeAmpereChart A hσ hα hα1.le lam a u_t := by
      dsimp only [mongeAmpereOp]; rw [dite_eq_left hpos_t]
    rw [hdef] at hcomp
    have hratio_pos : ∀ z : chartBall A a, 0 < chartDetRatio A hσ hα hα1.le a u_t z := fun z ↦ by
      rw [chartDetRatio_apply]
      exact mul_pos (det_re_pos_of_posDef (hpos_t a z))
        (inv_pos.mpr (det_re_pos_of_posDef (posDef_chartHermitian A.b hσ (A.p a)
          (mem_target_of_mem_chartBall A a z.2))))
    dsimp only [mongeAmpereChart] at hcomp
    rw [HolderSpace.sub_apply, holderLogTotal_of_pos hratio_pos, holderLog_apply,
      HolderSpace.smul_apply, toAtlasHolder0_apply, smul_eq_mul] at hcomp
    have hrhs : (t • ofSmooth0 A hα1.le F).1 a ⟨x, hx'⟩ = (t • F) (chartMap A a x) := by
      change t * (ofSmooth0 A hα1.le F).1 a ⟨x, hx'⟩ = t * F (chartMap A a x)
      rw [ofSmooth0_apply]
    rw [hrhs, ← evalM2_chartMap u_t a ⟨x, hx'⟩] at hcomp
    have hlog : Real.log (chartDetRatio A hσ hα hα1.le a u_t ⟨x, hx'⟩) =
        lam * evalM2 u_t (chartMap A a x) + (t • F) (chartMap A a x) := by linarith
    have hexp := congrArg Real.exp hlog
    rw [Real.exp_log (hratio_pos ⟨x, hx'⟩), chartDetRatio_apply] at hexp
    have hdetσ_pos : 0 < (chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x)).det.re :=
      det_re_pos_of_posDef (posDef_chartHermitian A.b hσ (A.p a)
        (mem_target_of_mem_chartBall A a hx'))
    have := congrArg (· * (chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x)).det.re) hexp
    simpa [mul_assoc, inv_mul_cancel₀ hdetσ_pos.ne'] using this
  obtain ⟨φ_t, -, hφ_t, hMA_t⟩ := contMDiff_of_c2alpha_mongeAmpere hσ hn1 A.b A.p A.r A.hr
    A.hmem A.hcov hα hα1 (lam := lam) (t • F)
    (fun a ↦ (contDiffOn_openBall_evalM2 u_t a).1)
    (fun a ↦ by
      obtain ⟨V, hV⟩ := exists_holderOnWith_iteratedFDeriv_two_bigBall hα1.le u_t a
        (ρ := (9 / 8) * A.r a) (by linarith [A.hr a])
      exact ⟨V, hV.mono ball_subset_closedBall⟩)
    (fun a x hx ↦ hpos_t a ⟨x, ball_subset_closedBall hx⟩)
    hu_eq
  exact ⟨ht_icc, φ_t, hφ_t, hMA_t⟩

/-- Closedness of `continuitySet` via the Evans–Krylov `C^{2, α₀}` estimate, Arzelà–Ascoli
diagonal extraction, and elliptic bootstrapping `contMDiff_of_c2alpha_mongeAmpere`. -/
private theorem isClosed_continuitySet [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    [CompactSpace M] {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    (A : AyHolAtlas E M n) (hb : A.b = Module.finBasisOfFinrankEq ℂ E hn)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {lam : ℝ} (hlam : 0 < lam) (F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    IsClosed (continuitySet σ n lam F) := by
  refine IsSeqClosed.isClosed fun tSeq t htSeq ht_tend ↦ ?_
  have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto ht_tend (Eventually.of_forall fun k ↦ (htSeq k).1)
  choose φSeq hφSeq hMA_seq using fun k ↦ (htSeq k).2
  have hmem' : ∀ a, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * A.r a),
      chartCenter (Module.finBasisOfFinrankEq ℂ E hn) (A.p a) ((realifyComplex n).symm x) ∈
        (chartAt E (A.p a)).target := by
    rw [← hb]; exact A.hmem
  have hcov' : ∀ x : M, ∃ a : Fin A.N,
      ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (A.r a),
        chartPoint (Module.finBasisOfFinrankEq ℂ E hn) (A.p a) ((realifyComplex n).symm y) = x := by
    rw [← hb]; exact A.hcov
  obtain ⟨α₀, C_EK, hα0, hα0_lt1, hEK⟩ :=
    PaperLib.Geometry.ComplexGeometricAnalysis.evansKrylov_c2alpha_estimate
      hσ hn hn1 hlam F A.p A.r A.hr hmem' hcov'
  let v : ℕ → Fin A.N → EuclideanSpace ℝ (Fin (2 * n)) → ℝ :=
    fun k a x ↦ φSeq k (chartMap A a x)
  have hEK_k (k : ℕ) (a : Fin A.N) :
      (∀ x ∈ chartBall A a,
        |v k a x| ≤ C_EK ∧ ‖fderiv ℝ (v k a) x‖ ≤ C_EK ∧
          ‖iteratedFDeriv ℝ 2 (v k a) x‖ ≤ C_EK) ∧
      HolderOnWith C_EK α₀ (iteratedFDeriv ℝ 2 (v k a)) (chartBall A a) := by
    have hv_eq : v k a = fun x ↦
        φSeq k (chartPoint (Module.finBasisOfFinrankEq ℂ E hn) (A.p a)
          ((realifyComplex n).symm x)) := by
      funext x
      change φSeq k (chartPoint A.b (A.p a) ((realifyComplex n).symm x)) = _
      rw [hb]
    rw [hv_eq]
    exact hEK (tSeq k) (htSeq k).1 (φSeq k) _ (hφSeq k) (fun _ ↦ rfl) (hMA_seq k) a
  have hv_cd2 (k : ℕ) (a : Fin A.N) : ContDiffOn ℝ 2 (v k a) (chartBigBall A a) := by
    have h1 := contDiffOn_bigBall_evalM2 (ofSmooth2 A hα0_lt1.le (φSeq k)) a
    have hfn : v k a = evalM2 (ofSmooth2 A hα0_lt1.le (φSeq k)) ∘ chartMap A a := by
      funext x; simp [v]
    rwa [hfn]
  obtain ⟨ι, u₀, v₀, w₀, hι, hlim⟩ := exists_subseq_c2_tendsto_fin_of_c2alpha_bound A.N
    (U := fun a ↦ chartBigBall A a) (fun _ ↦ isOpen_ball)
    (x₀ := fun _ ↦ 0) (R := fun a ↦ (9 / 8) * A.r a) (fun a ↦ by linarith [A.hr a])
    (fun a ↦ chartBall_subset_bigBall A a) hα0 hα0_lt1.le (NNReal.coe_nonneg C_EK)
    (H := C_EK) (u := v) hv_cd2 (fun k a ↦ (hEK_k k a).1) (fun k a ↦ (hEK_k k a).2)
  let u : M → ℝ := fun q ↦
    let h := A.hcov q
    u₀ h.choose h.choose_spec.choose
  have hu_chart (a : Fin A.N) {x : EuclideanSpace ℝ (Fin (2 * n))} (hx : x ∈ chartBall A a) :
      u (chartMap A a x) = u₀ a x := by
    let h := A.hcov (chartMap A a x)
    have hy_ball : h.choose_spec.choose ∈ chartBall A h.choose :=
      ball_subset_closedBall
        (ball_subset_ball (by linarith [A.hr h.choose]) h.choose_spec.choose_spec.1)
    have h1 := (hlim h.choose).1.tendsto_at hy_ball
    have h2 := (hlim a).1.tendsto_at hx
    have heq : (fun k ↦ v (ι k) h.choose h.choose_spec.choose) = fun k ↦ v (ι k) a x :=
      funext fun k ↦ by
        dsimp only [v]
        rw [show chartMap A h.choose h.choose_spec.choose = chartMap A a x from
          h.choose_spec.choose_spec.2]
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hu_eqOn (a : Fin A.N) :
      Set.EqOn (fun x ↦ u (chartMap A a x)) (u₀ a) (chartOpenBall A a) :=
    fun x hx ↦ hu_chart a (ball_subset_closedBall hx)
  have hu_cd2 (a : Fin A.N) :
      ContDiffOn ℝ 2 (fun x ↦ u (chartMap A a x)) (chartOpenBall A a) :=
    (hlim a).2.2.2.1.congr (hu_eqOn a)
  have hu_hol (a : Fin A.N) : ∃ C : ℝ≥0,
      HolderOnWith C α₀ (iteratedFDeriv ℝ 2 (fun x ↦ u (chartMap A a x))) (chartOpenBall A a) := by
    refine ⟨C_EK, ?_⟩
    have h2_eq : Set.EqOn (iteratedFDeriv ℝ 2 (fun x ↦ u (chartMap A a x)))
        (iteratedFDeriv ℝ 2 (u₀ a)) (chartOpenBall A a) := fun x hx ↦ by
      have hev : (fun y ↦ u (chartMap A a y)) =ᶠ[𝓝 x] u₀ a :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) (hu_eqOn a)
      exact (hev.iteratedFDeriv ℝ 2).eq_of_nhds
    rw [holderOnWith_iff_dist_le]
    intro x hx y hy
    rw [h2_eq hx, h2_eq hy]
    exact (holderOnWith_iff_dist_le.mp (hlim a).2.2.2.2.2.2) x hx y hy
  have hmat_tend (a : Fin A.N) (x : EuclideanSpace ℝ (Fin (2 * n))) (hx : x ∈ chartOpenBall A a) :
      Tendsto (fun k ↦
        chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x) +
          (2 : ℂ) • realifyLeviMatrix (v (ι k) a) x) atTop
        (𝓝 (chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x) +
          (2 : ℂ) • realifyLeviMatrix (fun y ↦ u (chartMap A a y)) x)) := by
    have hcd_k (k : ℕ) : ContDiffAt ℝ 2 (v (ι k) a) x :=
      (hv_cd2 (ι k) a).contDiffAt (isOpen_ball.mem_nhds
        (chartBall_subset_bigBall A a (ball_subset_closedBall hx)))
    have hcd_u : ContDiffAt ℝ 2 (fun y ↦ u (chartMap A a y)) x :=
      (hu_cd2 a).contDiffAt (isOpen_ball.mem_nhds hx)
    have hw_eq : fderiv ℝ (fderiv ℝ (fun y ↦ u (chartMap A a y))) x = w₀ a x := by
      have hev : (fun y ↦ u (chartMap A a y)) =ᶠ[𝓝 x] u₀ a :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) (hu_eqOn a)
      have hfd1 : fderiv ℝ (fun y ↦ u (chartMap A a y)) =ᶠ[𝓝 x] fderiv ℝ (u₀ a) :=
        hev.fderiv
      rw [hfd1.fderiv_eq, (hlim a).2.2.2.2.2.1 x hx]
    have hpi : Tendsto (fun k (p q : Fin n) ↦
        (chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x) +
          (2 : ℂ) • realifyLeviMatrix (v (ι k) a) x) p q) atTop
        (𝓝 fun p q ↦
          (chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x) +
            (2 : ℂ) • realifyLeviMatrix (fun y ↦ u (chartMap A a y)) x) p q) := by
      rw [tendsto_pi_nhds]; intro p
      rw [tendsto_pi_nhds]; intro q
      have hL_tend : Tendsto (fun k ↦ realifyLeviMatrix (v (ι k) a) x p q) atTop
          (𝓝 (realifyLeviMatrix (fun y ↦ u (chartMap A a y)) x p q)) := by
        have h1 := ((leviEntryMap p q).continuous.tendsto _).comp
          ((hlim a).2.2.1.tendsto_at (ball_subset_closedBall hx))
        have h2 : (fun k ↦ leviEntryMap p q (fderiv ℝ (fderiv ℝ (v (ι k) a)) x)) =
            fun k ↦ realifyLeviMatrix (v (ι k) a) x p q :=
          funext fun k ↦ leviEntryMap_fderiv_fderiv (hcd_k k) p q
        change Tendsto (fun k ↦ leviEntryMap p q (fderiv ℝ (fderiv ℝ (v (ι k) a)) x)) atTop
          (𝓝 (leviEntryMap p q (w₀ a x))) at h1
        rw [h2, ← hw_eq, leviEntryMap_fderiv_fderiv hcd_u p q] at h1
        exact h1
      simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
        tendsto_const_nhds.add (tendsto_const_nhds.mul hL_tend)
    exact (continuous_id.matrixOf.continuousAt.tendsto).comp hpi
  have hmat_k_eq (k : ℕ) (a : Fin A.N) (x : EuclideanSpace ℝ (Fin (2 * n)))
      (hx : x ∈ chartOpenBall A a) :
      chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x) +
          (2 : ℂ) • realifyLeviMatrix (v k a) x =
        chartHermitian A.b (σ.perturbedForm (φSeq k)) (A.p a) ((realifyComplex n).symm x) := by
    rw [chartHermitian_perturbedForm A.b σ (φSeq k) (A.p a)
      (mem_target_of_mem_chartBall A a (ball_subset_closedBall hx))]
    congr 2
    rw [realifyLeviMatrix_def]
    have hfn : v k a ∘ realifyComplex n = φSeq k ∘ chartPoint A.b (A.p a) := by
      funext w
      change φSeq k (chartPoint A.b (A.p a) ((realifyComplex n).symm (realifyComplex n w))) =
        φSeq k (chartPoint A.b (A.p a) w)
      rw [ContinuousLinearEquiv.symm_apply_apply]
    rw [hfn]
  have hu_eq (a : Fin A.N) (x : EuclideanSpace ℝ (Fin (2 * n))) (hx : x ∈ chartOpenBall A a) :
      (chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x) +
        (2 : ℂ) • realifyLeviMatrix (fun y ↦ u (chartMap A a y)) x).det.re =
      Real.exp (lam * u (chartMap A a x) + (t • F) (chartMap A a x)) *
        (chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x)).det.re := by
    have hL := (Complex.continuous_re.comp continuous_id.matrix_det).continuousAt.tendsto.comp
      (hmat_tend a x hx)
    have hdet_k (k : ℕ) :
        (chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x) +
          (2 : ℂ) • realifyLeviMatrix (v (ι k) a) x).det.re =
        Real.exp (lam * v (ι k) a x + tSeq (ι k) * F (chartMap A a x)) *
          (chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x)).det.re := by
      rw [hmat_k_eq (ι k) a x hx]
      have hratio_ch := chartHermitian_det_ratio_eq A.b hσ
        (hσ.invariant.perturbedForm (φSeq (ι k))) (A.p a)
        (mem_target_of_mem_chartBall A a (ball_subset_closedBall hx))
      have hdet_gl := (mongeAmpere_eq_iff_det A.b hσ (φSeq (ι k)) _).mp (hMA_seq (ι k))
        (chartMap A a x)
      have hdetσ_gl : 0 < (twoFormMatrix A.b (smoothTwoFormAt σ (chartMap A a x))).det.re :=
        det_re_pos_of_posDef (posDef_twoFormMatrix_of_isKahler A.b hσ (chartMap A a x))
      have hdetσ_ch : 0 < (chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x)).det.re :=
        det_re_pos_of_posDef (posDef_chartHermitian A.b hσ (A.p a)
          (mem_target_of_mem_chartBall A a (ball_subset_closedBall hx)))
      have h1 : (chartHermitian A.b (σ.perturbedForm (φSeq (ι k))) (A.p a)
            ((realifyComplex n).symm x)).det.re /
          (chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x)).det.re =
          Real.exp (lam * v (ι k) a x + tSeq (ι k) * F (chartMap A a x)) := by
        rw [hratio_ch, hdet_gl, mul_div_cancel_right₀ _ hdetσ_gl.ne']; rfl
      exact (div_eq_iff hdetσ_ch.ne').mp h1
    have hL' : Tendsto (fun k ↦
        Real.exp (lam * v (ι k) a x + tSeq (ι k) * F (chartMap A a x)) *
          (chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x)).det.re) atTop
        (𝓝 ((chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x) +
          (2 : ℂ) • realifyLeviMatrix (fun y ↦ u (chartMap A a y)) x).det.re)) := by
      simpa only [Function.comp_def, id_eq, hdet_k] using hL
    have hR : Tendsto (fun k ↦
        Real.exp (lam * v (ι k) a x + tSeq (ι k) * F (chartMap A a x)) *
          (chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x)).det.re) atTop
        (𝓝 (Real.exp (lam * u (chartMap A a x) + (t • F) (chartMap A a x)) *
          (chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x)).det.re)) := by
      rw [hu_chart a (ball_subset_closedBall hx)]
      have harg : Tendsto (fun k ↦ lam * v (ι k) a x + tSeq (ι k) * F (chartMap A a x)) atTop
          (𝓝 (lam * u₀ a x + t * F (chartMap A a x))) :=
        (tendsto_const_nhds.mul ((hlim a).1.tendsto_at (ball_subset_closedBall hx))).add
          ((ht_tend.comp hι.tendsto_atTop).mul tendsto_const_nhds)
      exact (Real.continuous_exp.continuousAt.tendsto.comp harg).mul tendsto_const_nhds
    exact tendsto_nhds_unique hL' hR
  have hu_pos (a : Fin A.N) (x : EuclideanSpace ℝ (Fin (2 * n))) (hx : x ∈ chartOpenBall A a) :
      (chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x) +
        (2 : ℂ) • realifyLeviMatrix (fun y ↦ u (chartMap A a y)) x).PosDef := by
    let M_inf := chartHermitian A.b σ (A.p a) ((realifyComplex n).symm x) +
      (2 : ℂ) • realifyLeviMatrix (fun y ↦ u (chartMap A a y)) x
    have hHerm : M_inf.IsHermitian := by
      have hgH := (posDef_chartHermitian A.b hσ (A.p a)
        (mem_target_of_mem_chartBall A a (ball_subset_closedBall hx))).isHermitian
      have hLH := isHermitian_realifyLeviMatrix ((hu_cd2 a).contDiffAt (isOpen_ball.mem_nhds hx))
      have h2L : ((2 : ℂ) • realifyLeviMatrix (fun y ↦ u (chartMap A a y)) x).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hLH.eq]; simp
      exact hgH.add h2L
    have hpsd : M_inf.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hHerm, fun γ ↦ ?_⟩
      rw [Complex.nonneg_iff]
      refine ⟨?_, (isHermitian_dotProduct_mulVec_im hHerm γ).symm⟩
      have hcont_q : Continuous (fun X : Matrix (Fin n) (Fin n) ℂ ↦ (star γ ⬝ᵥ (X *ᵥ γ)).re) :=
        Complex.continuous_re.comp
          (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
      have hqtend := (hcont_q.continuousAt.tendsto).comp (hmat_tend a x hx)
      exact ge_of_tendsto' hqtend fun k ↦ by
        dsimp only [Function.comp_def]
        rw [hmat_k_eq (ι k) a x hx]
        have hpk := posDef_chartHermitian A.b
          ((hσ.isKahler_perturbedForm_iff (φSeq (ι k))).mpr (hφSeq (ι k))) (A.p a)
          (mem_target_of_mem_chartBall A a (ball_subset_closedBall hx))
        by_cases hγ : γ = 0
        · simp [hγ]
        · exact (Complex.pos_iff.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hpk).2 hγ)).1.le
    have hdet_pos : 0 < M_inf.det.re := by
      rw [hu_eq a x hx]
      exact mul_pos (Real.exp_pos _) (det_re_pos_of_posDef
        (posDef_chartHermitian A.b hσ (A.p a)
          (mem_target_of_mem_chartBall A a (ball_subset_closedBall hx))))
    have hdet_ne : M_inf.det ≠ 0 := fun h0 ↦ by simp [h0] at hdet_pos
    exact hpsd.posDef_iff_det_ne_zero.mpr hdet_ne
  obtain ⟨φ, -, hφ, hMA⟩ := contMDiff_of_c2alpha_mongeAmpere hσ hn1 A.b A.p A.r A.hr
    A.hmem A.hcov hα0 hα0_lt1 (lam := lam) (t • F) hu_cd2 hu_hol hu_pos hu_eq
  exact ⟨ht_icc, φ, hφ, hMA⟩

/-- **Aubin–Yau Positive-Coefficient Complex Monge–Ampère Theorem** (pure-proof in Lean with
standard axioms):
on a compact connected Hausdorff complex manifold `M` of complex dimension `n ≥ 1` with a Kähler
form `σ`, for every `lam > 0` and every smooth real function `F`, there exists a unique smooth
Kähler potential `φ ∈ σ.kahlerPotentials` solving
`(σ + i∂∂̄ φ)^n = e^{lam • φ + F} σ^n`. -/
theorem aubinYau_mongeAmpere_pos_proof [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    {lam : ℝ} (hlam : 0 < lam)
    (F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ∃! φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      φ ∈ σ.kahlerPotentials ∧
        (σ.perturbedForm φ).wedgePow n =
          SmoothForm.funSMulₗ
            ⟨fun x ↦ Real.exp (lam * φ x + F x),
              Real.contDiff_exp.contMDiff.comp
                ((contMDiff_const.mul φ.contMDiff).add F.contMDiff)⟩
            (σ.wedgePow n) := by
  let b := Module.finBasisOfFinrankEq ℂ E hn
  obtain ⟨N, p, r, hr, hmem, hcov⟩ := exists_finite_holomorphic_atlas (M := M) b
  let A : AyHolAtlas E M n := ⟨N, b, p, r, hr, hmem, hcov⟩
  have hb : A.b = Module.finBasisOfFinrankEq ℂ E hn := rfl
  let S := continuitySet σ n lam F
  have h0_mem : (0 : ℝ) ∈ S := zero_mem_continuitySet hσ n lam F
  have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
  have hS_bdd : BddAbove S := ⟨1, fun t ht ↦ ht.1.2⟩
  have hS_closed : IsClosed S := isClosed_continuitySet hn hn1 A hb hσ hlam F
  let tstar : ℝ := sSup S
  have htstar_mem : tstar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have htstar_eq_one : tstar = 1 := by
    by_contra hne
    have hlt : tstar < 1 := lt_of_le_of_ne htstar_mem.1.2 hne
    have hα : (0 : ℝ≥0) < ⟨1 / 2, by norm_num⟩ := by
      exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 2)
    have hα1 : (⟨1 / 2, by norm_num⟩ : ℝ≥0) < 1 := by
      exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨δ, hδ, hopen⟩ :=
      continuitySet_open_near hn hn1 A hb hσ hα hα1 hlam F htstar_mem
    let t₁ : ℝ := min 1 (tstar + δ / 2)
    have ht₁_icc : t₁ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_min zero_le_one (by linarith [htstar_mem.1.1]), min_le_left _ _⟩
    have ht₁_gt : tstar < t₁ := lt_min hlt (by linarith)
    have ht₁_dist : |t₁ - tstar| < δ := by
      rw [abs_of_pos (sub_pos.mpr ht₁_gt)]
      have : t₁ ≤ tstar + δ / 2 := min_le_right _ _
      linarith
    have ht₁_mem : t₁ ∈ S := hopen t₁ ht₁_icc ht₁_dist
    exact absurd (le_csSup hS_bdd ht₁_mem) (not_le.mpr ht₁_gt)
  have h1_mem : (1 : ℝ) ∈ S := htstar_eq_one ▸ htstar_mem
  obtain ⟨_, φ, hφ, hMA⟩ := h1_mem
  have hMA' : (σ.perturbedForm φ).wedgePow n =
      SmoothForm.funSMulₗ
        ⟨fun x ↦ Real.exp (lam * φ x + F x),
          Real.contDiff_exp.contMDiff.comp
            ((contMDiff_const.mul φ.contMDiff).add F.contMDiff)⟩
        (σ.wedgePow n) := by
    rw [hMA]; congr 1; ext q; simp
  refine ⟨φ, ⟨hφ, hMA'⟩, fun ψ ⟨hψ, hMA_ψ⟩ ↦ ?_⟩
  exact mongeAmpere_unique_of_pos hσ hn hlam hψ hφ (fun _ ↦ rfl) (fun _ ↦ rfl) hMA_ψ hMA'

end ProofSection

end TauCeti.MongeAmpere
