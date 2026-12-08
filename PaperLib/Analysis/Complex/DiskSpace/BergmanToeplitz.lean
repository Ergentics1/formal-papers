/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.BergmanProjection
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

import PaperLib.Analysis.IntegralEquation.Compact
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Normalized Bergman Kernels and Toeplitz Operators on $A^2(\mathbb{D})$

Builds on the Hilbert-space structure, reproducing kernel `reproducingKernel`, and orthogonal
projection `bergmanProjSpace` from `PaperLib.Analysis.Complex.DiskSpace.BergmanProjection` to
construct the normalized Bergman kernels `Complex.DiskBergmanSpace.normedBergmanKernel` and the
Bergman Toeplitz operator map `Complex.DiskBergmanSpace.bergmanToeplitz`, together with kernel
span density, weak null convergence of normalized kernels, compactness criteria from radial
truncation and essential boundary vanishing, weak-to-norm continuity of compact operators, and
non-compactness of the identity.

## Main declarations

* `Complex.DiskBergmanSpace.topologicalClosure_span_reproducingKernel`,
  `Complex.DiskBergmanSpace.dense_span_reproducingKernel`,
  `Complex.DiskBergmanSpace.normedBergmanKernel`,
  `Complex.DiskBergmanSpace.normedBergmanKernel_def`,
  `Complex.DiskBergmanSpace.normedBergmanKernel_apply_of_mem`,
  `Complex.DiskBergmanSpace.normedBergmanKernel_apply_of_notMem`,
  `Complex.DiskBergmanSpace.norm_normedBergmanKernel`,
  `Complex.DiskBergmanSpace.inner_normedBergmanKernel`,
  `Complex.DiskBergmanSpace.inner_right_normedBergmanKernel`,
  `Complex.DiskBergmanSpace.tendsto_inner_normedBergmanKernel_zero`,
  `Complex.DiskBergmanSpace.tendsto_normedBergmanKernel_inner_zero`:
  span density of reproducing kernels, normalized Bergman kernels, and weak null convergence as
  the base point approaches the unit circle.
* `Complex.DiskBergmanSpace.bergmanToeplitz`, `Complex.DiskBergmanSpace.bergmanToeplitz_def`,
  `Complex.DiskBergmanSpace.norm_bergmanToeplitz_le`,
  `Complex.DiskBergmanSpace.norm_bergmanToeplitz_apply_le`,
  `Complex.DiskBergmanSpace.inner_bergmanToeplitz_apply`,
  `Complex.DiskBergmanSpace.adjoint_bergmanToeplitz`,
  `Complex.DiskBergmanSpace.bergmanToeplitz_apply_eval`,
  `Complex.DiskBergmanSpace.bergmanToeplitz_const`,
  `Complex.DiskBergmanSpace.isCompactOperator_bergmanToeplitz_of_ae_zero_annulus`,
  `Complex.DiskBergmanSpace.isCompactOperator_bergmanToeplitz_of_tendsto_essSup_zero`,
  `Complex.DiskBergmanSpace.tendsto_zero_of_isCompactOperator_of_tendsto_inner`,
  `Complex.DiskBergmanSpace.not_isCompactOperator_id_diskBergmanSpace`:
  Bergman Toeplitz operators, adjoints, kernel representation, compactness from radial truncation
  and essential boundary vanishing, weak-to-norm continuity, and non-compactness of the identity.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real ComplexConjugate InnerProductSpace

namespace Complex

namespace DiskBergmanSpace

/-! ### Normalized Bergman Kernels and Weak Null Convergence -/

section NormalizedKernel

private lemma one_sub_norm_sq_pos {b : ℂ} (hb : b ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖b‖ ^ 2 := by
  have hb1 : ‖b‖ < 1 := mem_ball_zero_iff.mp hb
  nlinarith [norm_nonneg b]

private lemma norm_reproducingKernel_eq (b : ℂ) (hb : b ∈ ball (0 : ℂ) 1) :
    ‖reproducingKernel b hb‖ = (1 - ‖b‖ ^ 2)⁻¹ :=
  (sq_eq_sq₀ (norm_nonneg _) (inv_pos.mpr (one_sub_norm_sq_pos hb)).le).mp
    (norm_reproducingKernel_sq hb)

private lemma inner_right_reproducingKernel (b : ℂ) (hb : b ∈ ball (0 : ℂ) 1)
    (f : DiskBergmanSpace 2) :
    ⟪f, reproducingKernel b hb⟫_ℂ = star (f b) := by
  rw [← inner_conj_symm, inner_reproducingKernel]
  rfl

/-- The closed complex linear span of the Bergman reproducing kernels equals `⊤`. -/
theorem topologicalClosure_span_reproducingKernel :
    (Submodule.span ℂ
      {k : DiskBergmanSpace 2 | ∃ b hb, k = reproducingKernel b hb}).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  refine ext fun b hb ↦ ?_
  have h0 : ⟪f, reproducingKernel b hb⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal' _ f).mp hf (reproducingKernel b hb)
      (Submodule.subset_span ⟨b, hb, rfl⟩)
  rw [inner_right_reproducingKernel b hb f] at h0
  exact star_eq_zero.mp h0

/-- The complex linear span of the Bergman reproducing kernels is dense in
`DiskBergmanSpace 2`. -/
theorem dense_span_reproducingKernel :
    Dense (Submodule.span ℂ
      {k : DiskBergmanSpace 2 | ∃ b hb, k = reproducingKernel b hb} :
      Set (DiskBergmanSpace 2)) :=
  Submodule.dense_iff_topologicalClosure_eq_top.mpr topologicalClosure_span_reproducingKernel

/-- The unit-norm normalized Bergman kernel $k_b = (1 - |b|^2) K_b$ at
`b ∈ Metric.ball (0 : ℂ) 1`. -/
def normedBergmanKernel (b : ℂ) (hb : b ∈ ball (0 : ℂ) 1) : DiskBergmanSpace 2 :=
  ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) • reproducingKernel b hb

/-- Definitional expansion of `DiskBergmanSpace.normedBergmanKernel`. -/
theorem normedBergmanKernel_def (b : ℂ) (hb : b ∈ ball (0 : ℂ) 1) :
    normedBergmanKernel b hb = ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) • reproducingKernel b hb :=
  rfl

@[simp, grind =]
theorem normedBergmanKernel_apply_of_mem (b : ℂ) (hb : b ∈ ball (0 : ℂ) 1) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    normedBergmanKernel b hb w = ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) * (1 - star b * w)⁻¹ ^ 2 := by
  rw [normedBergmanKernel_def, smul_apply, reproducingKernel_apply_of_mem b hb hw,
    diskBergmanKernel_def]

/-- Outside `ball 0 1`, `normedBergmanKernel b hb` vanishes. -/
@[grind =]
theorem normedBergmanKernel_apply_of_notMem (b : ℂ) (hb : b ∈ ball (0 : ℂ) 1) {w : ℂ}
    (hw : w ∉ ball (0 : ℂ) 1) :
    normedBergmanKernel b hb w = 0 := by
  rw [normedBergmanKernel_def, smul_apply, reproducingKernel_apply_of_notMem b hb hw, mul_zero]

@[simp]
theorem norm_normedBergmanKernel (b : ℂ) (hb : b ∈ ball (0 : ℂ) 1) :
    ‖normedBergmanKernel b hb‖ = 1 := by
  have hpos : 0 < 1 - ‖b‖ ^ 2 := one_sub_norm_sq_pos hb
  rw [normedBergmanKernel_def, norm_smul, Complex.norm_of_nonneg hpos.le,
    norm_reproducingKernel_eq b hb, mul_inv_cancel₀ hpos.ne']

/-- Left inner product against the normalized Bergman kernel:
`⟪normedBergmanKernel b hb, f⟫_ℂ = ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) * f b`. -/
theorem inner_normedBergmanKernel (b : ℂ) (hb : b ∈ ball (0 : ℂ) 1)
    (f : DiskBergmanSpace 2) :
    ⟪normedBergmanKernel b hb, f⟫_ℂ = ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) * f b := by
  rw [normedBergmanKernel_def, inner_smul_left, Complex.conj_ofReal, inner_reproducingKernel]

/-- Right inner product against the normalized Bergman kernel:
`⟪f, normedBergmanKernel b hb⟫_ℂ = ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) * star (f b)`. -/
theorem inner_right_normedBergmanKernel (b : ℂ) (hb : b ∈ ball (0 : ℂ) 1)
    (f : DiskBergmanSpace 2) :
    ⟪f, normedBergmanKernel b hb⟫_ℂ = ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) * star (f b) := by
  rw [normedBergmanKernel_def, inner_smul_right, inner_right_reproducingKernel]

/-- **Weak null convergence of normalized Bergman kernels**: along any filter `l` on `ι` and any
net `a : ι → ball (0 : ℂ) 1` with `‖(a i : ℂ)‖ → 1` along `l`,
`⟪f, normedBergmanKernel (a i).1 (a i).2⟫_ℂ → 0` for every `f : DiskBergmanSpace 2`. -/
theorem tendsto_inner_normedBergmanKernel_zero {ι : Type*} {l : Filter ι}
    {a : ι → ball (0 : ℂ) 1} (ha : Tendsto (fun i ↦ ‖(a i : ℂ)‖) l (𝓝 1))
    (f : DiskBergmanSpace 2) :
    Tendsto (fun i ↦ ⟪f, normedBergmanKernel (a i).1 (a i).2⟫_ℂ) l (𝓝 0) := by
  have h1a : Tendsto (fun i ↦ 1 - ‖(a i : ℂ)‖ ^ 2) l (𝓝 0) := by
    simpa using (ha.pow 2).const_sub 1
  have hspan : ∀ q ∈ Submodule.span ℂ (Set.range (monomial 2)),
      Tendsto (fun i ↦ ⟪q, normedBergmanKernel (a i).1 (a i).2⟫_ℂ) l (𝓝 0) := by
    intro q hq
    refine Submodule.span_induction (p := fun x _ ↦
      Tendsto (fun i ↦ ⟪x, normedBergmanKernel (a i).1 (a i).2⟫_ℂ) l (𝓝 0))
      ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨n, rfl⟩
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp h1a ε hε] with i hi
      have hpos : 0 < 1 - ‖(a i : ℂ)‖ ^ 2 := one_sub_norm_sq_pos (a i).2
      rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hi
      rw [dist_zero_right, inner_right_normedBergmanKernel, norm_mul,
        Complex.norm_of_nonneg hpos.le, norm_star, monomial_apply_of_mem 2 n (a i).2, norm_pow]
      exact (mul_le_of_le_one_right hpos.le
        (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp (a i).2).le)).trans_lt hi
    · simpa only [inner_zero_left] using tendsto_const_nhds
    · intro x y _ _ hx hy; simpa [inner_add_left] using hx.add hy
    · intro c x _ hx; simpa [inner_smul_left] using hx.const_mul (starRingEnd ℂ c)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨q, hqf, hq_mem⟩ := Metric.dense_iff.mp (dense_span_monomial (p := 2)) f (ε / 2)
    (half_pos hε)
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hqf
  filter_upwards [Metric.tendsto_nhds.mp (hspan q hq_mem) (ε / 2) (half_pos hε)] with i hi
  rw [dist_zero_right] at hi ⊢
  calc ‖⟪f, normedBergmanKernel (a i).1 (a i).2⟫_ℂ‖
      = ‖⟪f - q, normedBergmanKernel (a i).1 (a i).2⟫_ℂ +
          ⟪q, normedBergmanKernel (a i).1 (a i).2⟫_ℂ‖ := by rw [← inner_add_left, sub_add_cancel]
    _ ≤ ‖f - q‖ * ‖normedBergmanKernel (a i).1 (a i).2‖ +
          ‖⟪q, normedBergmanKernel (a i).1 (a i).2⟫_ℂ‖ := (norm_add_le _ _).trans
        (add_le_add (norm_inner_le_norm (𝕜 := ℂ) (f - q) _) le_rfl)
    _ < ε / 2 + ε / 2 := by rw [norm_normedBergmanKernel, mul_one]; exact add_lt_add hqf hi
    _ = ε := add_halves ε

/-- Weak null convergence of normalized Bergman kernels with the kernel in the first inner-product
slot. -/
theorem tendsto_normedBergmanKernel_inner_zero {ι : Type*} {l : Filter ι}
    {a : ι → ball (0 : ℂ) 1} (ha : Tendsto (fun i ↦ ‖(a i : ℂ)‖) l (𝓝 1))
    (f : DiskBergmanSpace 2) :
    Tendsto (fun i ↦ ⟪normedBergmanKernel (a i).1 (a i).2, f⟫_ℂ) l (𝓝 0) := by
  have h := (continuous_star.tendsto (0 : ℂ)).comp (tendsto_inner_normedBergmanKernel_zero ha f)
  simpa only [Function.comp_def, Complex.star_def, inner_conj_symm, map_zero] using h

end NormalizedKernel

/-! ### Bergman Toeplitz Operators and Compactness -/

section Toeplitz

private theorem norm_bergmanProjSpace_le : ‖bergmanProjSpace‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [one_mul, ← toLpTwo.norm_map, ← bergmanProj_eq_toLpTwo_bergmanProjSpace]
  exact Submodule.norm_starProjection_apply_le bergmanSubmodule u

private theorem inner_bergmanProjSpace (f : DiskBergmanSpace 2)
    (u : Lp ℂ 2 diskAreaMeasure) :
    ⟪f, bergmanProjSpace u⟫_ℂ = ⟪toLpTwo f, u⟫_ℂ := by
  calc ⟪f, bergmanProjSpace u⟫_ℂ
      = ⟪toLpTwo f, toLpTwo (bergmanProjSpace u)⟫_ℂ := rfl
    _ = ⟪toLpTwo f, bergmanProj u⟫_ℂ := by rw [bergmanProj_eq_toLpTwo_bergmanProjSpace]
    _ = ⟪bergmanProj (toLpTwo f), u⟫_ℂ := (inner_bergmanProj_left _ _).symm
    _ = ⟪toLpTwo f, u⟫_ℂ := by rw [bergmanProj_eq_self_of_mem (f := toLpTwo f) ⟨f, rfl⟩]

private theorem norm_compress_bergman_le (φ : Lp ℂ ∞ diskAreaMeasure) :
    ‖bergmanProjSpace ∘L Lp.multiplicationOperator φ ∘L toLpTwo.toContinuousLinearMap‖ ≤ ‖φ‖ := by
  refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans ?_
  calc ‖bergmanProjSpace‖ *
        (‖Lp.multiplicationOperator (E := ℂ) φ‖ * ‖toLpTwo.toContinuousLinearMap‖)
      ≤ 1 * (‖φ‖ * 1) := by
        gcongr; exacts [norm_bergmanProjSpace_le, Lp.norm_multiplicationOperator_le φ,
          toLpTwo.norm_toContinuousLinearMap_le]
    _ = ‖φ‖ := by ring

/-- The Bergman Toeplitz operator map
`bergmanToeplitz : Lp ℂ ∞ diskAreaMeasure →L[ℂ] (DiskBergmanSpace 2 →L[ℂ] DiskBergmanSpace 2)`
sending an essentially bounded symbol `φ` to `P (M_φ |_{A²})`. -/
def bergmanToeplitz :
    Lp ℂ ∞ diskAreaMeasure →L[ℂ] (DiskBergmanSpace 2 →L[ℂ] DiskBergmanSpace 2) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        bergmanProjSpace ∘L Lp.multiplicationOperator φ ∘L toLpTwo.toContinuousLinearMap
      map_add' := fun φ₁ φ₂ ↦ by
        simp only [Lp.multiplicationOperator_add, ContinuousLinearMap.add_comp,
          ContinuousLinearMap.comp_add]
      map_smul' := fun c φ ↦ by
        simp only [Lp.multiplicationOperator_smul, ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.comp_smul, RingHom.id_apply] }
    1 fun φ ↦ by simpa using norm_compress_bergman_le φ

/-- Definitional expansion of `DiskBergmanSpace.bergmanToeplitz`. -/
theorem bergmanToeplitz_def (φ : Lp ℂ ∞ diskAreaMeasure) :
    bergmanToeplitz φ =
      bergmanProjSpace ∘L Lp.multiplicationOperator φ ∘L toLpTwo.toContinuousLinearMap :=
  rfl

/-- Operator norm bound for a Bergman Toeplitz operator: `‖bergmanToeplitz φ‖ ≤ ‖φ‖`. -/
theorem norm_bergmanToeplitz_le (φ : Lp ℂ ∞ diskAreaMeasure) :
    ‖bergmanToeplitz φ‖ ≤ ‖φ‖ :=
  norm_compress_bergman_le φ

/-- Pointwise norm bound for a Bergman Toeplitz operator:
`‖bergmanToeplitz φ f‖ ≤ ‖φ‖ * ‖f‖`. -/
theorem norm_bergmanToeplitz_apply_le (φ : Lp ℂ ∞ diskAreaMeasure) (f : DiskBergmanSpace 2) :
    ‖bergmanToeplitz φ f‖ ≤ ‖φ‖ * ‖f‖ :=
  ((bergmanToeplitz φ).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (norm_bergmanToeplitz_le φ) (norm_nonneg f))

/-- Integral formula for the sesquilinear pairing of a Bergman Toeplitz operator:
`⟪g, bergmanToeplitz φ f⟫_ℂ = ∫ z, φ z * f z * star (g z) ∂diskAreaMeasure`. -/
theorem inner_bergmanToeplitz_apply (φ : Lp ℂ ∞ diskAreaMeasure) (g f : DiskBergmanSpace 2) :
    ⟪g, bergmanToeplitz φ f⟫_ℂ = ∫ z, φ z * f z * star (g z) ∂diskAreaMeasure := by
  rw [bergmanToeplitz_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    inner_bergmanProjSpace, LinearIsometry.coe_toContinuousLinearMap, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.multiplicationOperator_ae φ (toLpTwo f), toLpTwo_coeFn_ae f,
    toLpTwo_coeFn_ae g] with z hmult hf hg
  rw [hmult, smul_eq_mul, hf, hg, RCLike.inner_apply]
  rfl

/-- The Hilbert-space adjoint of `bergmanToeplitz φ` is `bergmanToeplitz (star φ)`. -/
@[simp]
theorem adjoint_bergmanToeplitz (φ : Lp ℂ ∞ diskAreaMeasure) :
    ContinuousLinearMap.adjoint (bergmanToeplitz φ) = bergmanToeplitz (star φ) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  rw [inner_bergmanToeplitz_apply, ← inner_conj_symm, inner_bergmanToeplitz_apply,
    ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star φ] with z hφ
  rw [hφ, Pi.star_apply, map_mul, map_mul]
  simp only [← Complex.star_def, star_star]
  ring

/-- Pointwise reproducing-kernel integral formula for a Bergman Toeplitz operator at any interior
point `b ∈ Metric.ball (0 : ℂ) 1`. -/
theorem bergmanToeplitz_apply_eval (φ : Lp ℂ ∞ diskAreaMeasure) (f : DiskBergmanSpace 2)
    {b : ℂ} (hb : b ∈ ball (0 : ℂ) 1) :
    bergmanToeplitz φ f b = ∫ w, φ w * f w * (1 - b * star w)⁻¹ ^ 2 ∂diskAreaMeasure := by
  rw [← inner_reproducingKernel hb, inner_bergmanToeplitz_apply]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_ball_diskAreaMeasure] with w hw
  rw [reproducingKernel_apply_of_mem b hb hw, diskBergmanKernel_def, star_pow, star_inv₀, star_sub,
    star_one, star_mul', star_star]

/-- A constant symbol `Lp.const ∞ diskAreaMeasure c` acts on `DiskBergmanSpace 2` by scalar
multiplication. -/
@[simp]
theorem bergmanToeplitz_const (c : ℂ) :
    bergmanToeplitz (Lp.const ∞ diskAreaMeasure c) =
      c • ContinuousLinearMap.id ℂ (DiskBergmanSpace 2) := by
  ext f : 1
  rw [bergmanToeplitz_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Lp.multiplicationOperator_const, _root_.smul_apply, ContinuousLinearMap.id_apply,
    LinearIsometry.coe_toContinuousLinearMap, ← map_smul, bergmanProjSpace_toLpTwo,
    _root_.smul_apply, ContinuousLinearMap.id_apply]

/-- **Compactness from radial truncation**: if `0 ≤ R < 1` and `φ` vanishes almost everywhere on
`R < ‖w‖`, then `bergmanToeplitz φ` is a compact operator. -/
theorem isCompactOperator_bergmanToeplitz_of_ae_zero_annulus {φ : Lp ℂ ∞ diskAreaMeasure}
    {R : ℝ} (_hR0 : 0 ≤ R) (hR1 : R < 1) (hφ : ∀ᵐ w ∂diskAreaMeasure, R < ‖w‖ → φ w = 0) :
    IsCompactOperator (bergmanToeplitz φ) := by
  let A : Set (ℂ × ℂ) := ball (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) R
  have hA : MeasurableSet A := isOpen_ball.measurableSet.prod isClosed_closedBall.measurableSet
  let k : ℂ × ℂ → ℂ := A.indicator fun p ↦ φ p.2 * (1 - p.1 * star p.2)⁻¹ ^ 2
  have hk_meas : AEStronglyMeasurable k (diskAreaMeasure.prod diskAreaMeasure) :=
    ((AEStronglyMeasurable.comp_quasiMeasurePreserving (Lp.aestronglyMeasurable φ)
      Measure.quasiMeasurePreserving_snd).mul
      (by fun_prop : Measurable fun p : ℂ × ℂ ↦
        (1 - p.1 * star p.2)⁻¹ ^ 2).aestronglyMeasurable).indicator hA
  have hk_mem : MemLp k 2 (diskAreaMeasure.prod diskAreaMeasure) := by
    refine MemLp.of_bound hk_meas (‖φ‖ * (1 - R)⁻¹ ^ 2) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
      (Lp.ae_norm_le_norm_top φ)] with p hp
    by_cases hpA : p ∈ A
    · have hp1 : ‖p.1‖ < 1 := mem_ball_zero_iff.mp hpA.1
      have hp2 : ‖p.2‖ ≤ R := mem_closedBall_zero_iff.mp hpA.2
      have hden_ge : 1 - R ≤ ‖1 - p.1 * star p.2‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (p.1 * star p.2)
        rw [norm_one, norm_mul, norm_star] at htri
        nlinarith [norm_nonneg p.1, norm_nonneg p.2]
      dsimp only [k]; rw [indicator_of_mem hpA, norm_mul, norm_pow, norm_inv]
      exact mul_le_mul hp (pow_le_pow_left₀ (by positivity)
        (inv_anti₀ (sub_pos.mpr hR1) hden_ge) 2) (by positivity) (norm_nonneg φ)
    · dsimp only [k]; rw [indicator_of_notMem hpA, norm_zero]; positivity
  let S : Lp ℂ 2 diskAreaMeasure →L[ℂ] Lp ℂ 2 diskAreaMeasure :=
    toLpTwo.toContinuousLinearMap ∘L bergmanProjSpace ∘L Lp.multiplicationOperator φ
  have hS_eq : ∀ u : Lp ℂ 2 diskAreaMeasure,
      (S u : ℂ → ℂ) =ᵐ[diskAreaMeasure] fun z ↦ ∫ w, k (z, w) * u w ∂diskAreaMeasure := by
    intro u
    filter_upwards [toLpTwo_coeFn_ae (bergmanProjSpace (Lp.multiplicationOperator φ u)),
      ae_mem_ball_diskAreaMeasure] with z hz hzB
    change (toLpTwo (bergmanProjSpace (Lp.multiplicationOperator φ u)) : ℂ → ℂ) z = _
    rw [hz, ← inner_reproducingKernel hzB, inner_bergmanProjSpace, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.multiplicationOperator_ae φ u, toLpTwo_coeFn_ae (reproducingKernel z hzB),
      ae_mem_ball_diskAreaMeasure, hφ] with w hmult hK hwB hwφ
    rw [hmult, smul_eq_mul, hK, reproducingKernel_apply_of_mem z hzB hwB, diskBergmanKernel_def,
      RCLike.inner_apply,
      show (starRingEnd ℂ) ((1 - star z * w)⁻¹ ^ 2) = star ((1 - star z * w)⁻¹ ^ 2) from rfl,
      star_pow, star_inv₀, star_sub, star_one, star_mul', star_star]
    by_cases hwR : w ∈ closedBall (0 : ℂ) R
    · dsimp only [k]; rw [indicator_of_mem (⟨hzB, hwR⟩ : (z, w) ∈ A)]; ring
    · have hw_gt : R < ‖w‖ := by rwa [mem_closedBall_zero_iff, not_le] at hwR
      dsimp only [k]; rw [indicator_of_notMem (fun (hmem : (z, w) ∈ A) ↦ hwR hmem.2), hwφ hw_gt]
      ring
  have hS_compact : IsCompactOperator S := by
    rw [eq_hilbertSchmidtIntegralCLM_of_ae_eq_integral hk_mem hS_eq]
    exact isCompactOperator_hilbertSchmidtIntegralCLM (hk_mem.toLp k)
  have hT_eq : bergmanToeplitz φ = bergmanProjSpace ∘L S ∘L toLpTwo.toContinuousLinearMap := by
    ext f : 1
    simp only [bergmanToeplitz_def, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, S, bergmanProjSpace_toLpTwo]
  rw [hT_eq]
  exact (hS_compact.comp_clm toLpTwo.toContinuousLinearMap).clm_comp bergmanProjSpace

/-- **Compactness from essential boundary vanishing**: if for every `ε > 0` there exists `R < 1`
such that `‖φ z‖ ≤ ε` for `diskAreaMeasure`-a.e. `z` with `R < ‖z‖`, then `bergmanToeplitz φ` is a
compact operator. -/
theorem isCompactOperator_bergmanToeplitz_of_tendsto_essSup_zero {φ : Lp ℂ ∞ diskAreaMeasure}
    (hφ : ∀ ε > 0, ∃ R < 1, ∀ᵐ z ∂diskAreaMeasure, R < ‖z‖ → ‖φ z‖ ≤ ε) :
    IsCompactOperator (bergmanToeplitz φ) := by
  have hmem_cl : bergmanToeplitz φ ∈
      closure {T : DiskBergmanSpace 2 →L[ℂ] DiskBergmanSpace 2 | IsCompactOperator T} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨R, hR1, hRφ⟩ := hφ (ε / 2) (half_pos hε)
    let R' : ℝ := max R 0
    let ψFun : ℂ → ℂ := (closedBall (0 : ℂ) R').indicator φ
    have hψ_mem : MemLp ψFun ∞ diskAreaMeasure := memLp_top_of_bound
      ((Lp.aestronglyMeasurable φ).indicator isClosed_closedBall.measurableSet) ‖φ‖
      ((Lp.ae_norm_le_norm_top φ).mono fun z hz ↦ (norm_indicator_le_norm_self _ _).trans hz)
    let ψ : Lp ℂ ∞ diskAreaMeasure := hψ_mem.toLp ψFun
    have hψ_vanish : ∀ᵐ w ∂diskAreaMeasure, R' < ‖w‖ → ψ w = 0 := by
      filter_upwards [hψ_mem.coeFn_toLp] with w hw hgt
      dsimp only [ψFun] at hw
      rw [hw, indicator_of_notMem (by rwa [mem_closedBall_zero_iff, not_le])]
    have hdiff_le : ‖φ - ψ‖ ≤ ε / 2 := by
      refine Lp.norm_top_le_of_ae_bound (half_pos hε).le ?_
      filter_upwards [Lp.coeFn_sub φ ψ, hψ_mem.coeFn_toLp, hRφ] with z hsub hψz hbd
      rw [hsub, Pi.sub_apply, hψz]
      dsimp only [ψFun]
      by_cases hzR : z ∈ closedBall (0 : ℂ) R'
      · rw [indicator_of_mem hzR, sub_self, norm_zero]; exact (half_pos hε).le
      · rw [indicator_of_notMem hzR, sub_zero]
        exact hbd ((le_max_left R 0).trans_lt (by rwa [mem_closedBall_zero_iff, not_le] at hzR))
    refine ⟨bergmanToeplitz ψ, isCompactOperator_bergmanToeplitz_of_ae_zero_annulus
      (le_max_right R 0) (max_lt hR1 zero_lt_one) hψ_vanish, ?_⟩
    rw [dist_eq_norm, ← map_sub]
    exact (norm_bergmanToeplitz_le (φ - ψ)).trans_lt (hdiff_le.trans_lt (half_lt_self hε))
  rwa [isClosed_setOfPred_isCompactOperator.closure_eq] at hmem_cl

/-- **Weak-to-norm continuity of compact operators**: any compact linear operator out of
`DiskBergmanSpace 2` sends every norm-bounded weakly null net to a norm-null net. -/
theorem tendsto_zero_of_isCompactOperator_of_tendsto_inner {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {T : DiskBergmanSpace 2 →L[ℂ] E} (hT : IsCompactOperator T)
    {ι : Type*} {l : Filter ι} {u : ι → DiskBergmanSpace 2} {C : ℝ}
    (hu_bdd : ∀ᶠ i in l, ‖u i‖ ≤ C)
    (hu_weak : ∀ g : DiskBergmanSpace 2, Tendsto (fun i ↦ ⟪g, u i⟫_ℂ) l (𝓝 0)) :
    Tendsto (fun i ↦ T (u i)) l (𝓝 0) := by
  obtain ⟨K, hK_comp, hK_img⟩ := hT.image_closedBall_subset_compact C
  rw [tendsto_iff_ultrafilter]
  intro U hU
  have hK_mem : ∀ᶠ i in U, T (u i) ∈ K :=
    (hu_bdd.filter_mono hU).mono fun i hi ↦
      hK_img ⟨u i, mem_closedBall_zero_iff.mpr hi, rfl⟩
  obtain ⟨y, _, hy⟩ :=
    hK_comp.ultrafilter_le_nhds (U.map fun i ↦ T (u i)) (le_principal_iff.mpr hK_mem)
  have hy_zero : y = 0 := by
    refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun ψ ↦ ?_
    let g : DiskBergmanSpace 2 := (InnerProductSpace.toDual ℂ (DiskBergmanSpace 2)).symm (ψ ∘L T)
    have hψ_lim : Tendsto (fun i ↦ ψ (T (u i))) U (𝓝 (ψ y)) :=
      (ψ.continuous.tendsto y).comp hy
    have h0_lim : Tendsto (fun i ↦ ψ (T (u i))) U (𝓝 0) := by
      have heq : (fun i ↦ ψ (T (u i))) = fun i ↦ ⟪g, u i⟫_ℂ := funext fun i ↦ by
        change (ψ ∘L T) (u i) = ⟪g, u i⟫_ℂ
        exact (InnerProductSpace.toDual_symm_apply).symm
      rw [heq]
      exact (hu_weak g).mono_left hU
    exact tendsto_nhds_unique hψ_lim h0_lim
  rwa [hy_zero] at hy

/-- The identity operator on `DiskBergmanSpace 2` is not compact (witnessed by normalized Bergman
kernels approaching the boundary). -/
theorem not_isCompactOperator_id_diskBergmanSpace :
    ¬ IsCompactOperator (ContinuousLinearMap.id ℂ (DiskBergmanSpace 2)) := by
  intro hId
  let r : ℕ → ℝ := fun n ↦ 1 - (n + 2 : ℝ)⁻¹
  have hr0 : ∀ n : ℕ, 0 ≤ r n := fun n ↦
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
  have hr_mem : ∀ n : ℕ, ((r n : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := fun n ↦ by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg (hr0 n)]
    exact sub_lt_self 1 (inv_pos.mpr (by linarith))
  let a : ℕ → ball (0 : ℂ) 1 := fun n ↦ ⟨((r n : ℝ) : ℂ), hr_mem n⟩
  have ha_tendsto : Tendsto (fun n ↦ ‖(a n : ℂ)‖) atTop (𝓝 1) := by
    have hnorm : (fun n : ℕ ↦ ‖(a n : ℂ)‖) = r := funext fun n ↦
      Complex.norm_of_nonneg (hr0 n)
    rw [hnorm]
    have hinv : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [r] using tendsto_const_nhds.sub hinv
  let u : ℕ → DiskBergmanSpace 2 := fun n ↦ normedBergmanKernel (a n).1 (a n).2
  have hu_norm : ∀ n : ℕ, ‖u n‖ = 1 := fun n ↦ norm_normedBergmanKernel (a n).1 (a n).2
  have hu_tendsto := tendsto_zero_of_isCompactOperator_of_tendsto_inner hId
    (Eventually.of_forall fun n ↦ (hu_norm n).le)
    (tendsto_inner_normedBergmanKernel_zero ha_tendsto)
  have hnorm_tendsto : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ContinuousLinearMap.id_apply, norm_zero] using
      (continuous_norm.tendsto 0).comp hu_tendsto
  exact zero_ne_one (tendsto_nhds_unique hnorm_tendsto (by simp [hu_norm]))

end Toeplitz

end DiskBergmanSpace

end Complex
