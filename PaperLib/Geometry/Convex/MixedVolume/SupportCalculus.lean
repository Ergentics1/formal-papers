module

public import PaperLib.Geometry.Convex.PolarSection
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Smooth (`C²_+`) Support-Function Calculus and Perturbations

General-dimensional support-body recovery, Euler homogeneity identities, tangential Hessian
calculus, `C²_+` convex bodies, and smooth perturbations on finite-dimensional real inner product
spaces.

## Main declarations

- `ConvexBody.ofInnerSupportFun`, `ConvexBody.innerSupportFun_ofInnerSupportFun`,
  `ConvexBody.innerSupportFun_add_le`, `ConvexBody.coe_eq_halfspaces`: body recovery
  `{y | ∀ v, ⟪y, v⟫ ≤ h v}` from a positively 1-homogeneous subadditive function.
- `ConvexBody.tangentialHessian`, `ConvexBody.tangentialHessian_isSymmetric`,
  `ConvexBody.coe_tangentialHessian_eq`, `ConvexBody.inner_gradient_self_eq`,
  `ConvexBody.gradient_smul_of_pos`, `ConvexBody.fderiv_gradient_self`,
  `ConvexBody.fderiv_gradient_smul_of_pos`, `ConvexBody.inner_fderiv_gradient_symm`,
  `ConvexBody.inner_fderiv_gradient_nonneg_of_subadd`,
  `ConvexBody.subadd_of_tangentialHessian_nonneg`: Euler identities and Hessian convexity.
- `ConvexBody.IsC2Plus` (`.closedBall`, `.add`, `.smul`, `.vadd`, `.det_tangentialHessian_pos`),
  `ConvexBody.exists_pos_isC2Plus_norm_add_smul`, `ConvexBody.exists_isC2Plus_sub_eq`:
  `C²_+` convex bodies and smooth perturbations.
- `ConvexBody.isC2Plus_closedBall_zero_one_fin_two`, `ConvexBody.not_isC2Plus_zero_fin_two`:
  non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ContDiff Gradient Matrix Pointwise RealInnerProductSpace

namespace ConvexBody

/-! ### Section 1: Support body recovery -/

section SupportBodyRecovery

private lemma sphere_val_ne_zero {E : Type*} [NormedAddCommGroup E] (u : Metric.sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h0 ↦ by
  have := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at this; norm_num at this

private lemma norm_inv_smul_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne']

private def unitDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} (hx : x ≠ 0) :
    Metric.sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_inv_smul_eq_one hx)⟩

private lemma norm_smul_unitDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (hx : x ≠ 0) : ‖x‖ • (unitDir hx : E) = x := by
  simp [unitDir, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hx).ne']

private lemma subadd_finset_sum {E ι : Type*} [AddCommMonoid E] {h : E → ℝ} (h0 : h 0 = 0)
    (hh_sub : ∀ x y : E, h (x + y) ≤ h x + h y) (s : Finset ι) (f : ι → E) :
    h (∑ i ∈ s, f i) ≤ ∑ i ∈ s, h (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (hh_sub _ _).trans (add_le_add le_rfl ih)

/-- Subadditivity of the inner support function of a convex body. -/
theorem innerSupportFun_add_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ConvexBody E) (x y : E) :
    K.innerSupportFun (x + y) ≤ K.innerSupportFun x + K.innerSupportFun y :=
  K.innerSupportFun_le_iff.mpr fun u hu ↦ by
    rw [inner_add_right]
    exact add_le_add (K.inner_le_innerSupportFun x hu) (K.inner_le_innerSupportFun y hu)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_linear_bound_of_sublinear {h : E → ℝ}
    (hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x)
    (hh_sub : ∀ x y : E, h (x + y) ≤ h x + h y) : ∃ M ≥ 0, ∀ x : E, h x ≤ M * ‖x‖ := by
  have h0 : h 0 = 0 := by simpa using hh_hom 0 0 le_rfl
  let b := stdOrthonormalBasis ℝ E; let C := fun i ↦ max |h (b i)| |h (-(b i))|
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ ↦ (abs_nonneg _).trans (le_max_left _ _), fun x ↦ ?_⟩
  have hstep (i : Fin (Module.finrank ℝ E)) : h (⟪b i, x⟫ • b i) ≤ C i * ‖x‖ := by
    have hinner : |⟪b i, x⟫| ≤ ‖x‖ :=
      (abs_real_inner_le_norm _ _).trans_eq (by rw [b.orthonormal.1 i, one_mul])
    have hterm (a : ℝ) (v : E) (ha : 0 ≤ a) (hle : a ≤ ‖x‖) (hb : |h v| ≤ C i) :
        h (a • v) ≤ C i * ‖x‖ := by
      rw [hh_hom v a ha, mul_comm (C i)]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) ha).trans
        (mul_le_mul hle hb (abs_nonneg _) (norm_nonneg x))
    by_cases hsign : 0 ≤ ⟪b i, x⟫
    · exact hterm _ _ hsign (by rwa [← abs_of_nonneg hsign]) (le_max_left _ _)
    · push Not at hsign
      rw [show ⟪b i, x⟫ • b i = (-⟪b i, x⟫) • (-(b i)) by rw [smul_neg, neg_smul, neg_neg]]
      exact hterm _ _ (by linarith) (by rwa [← abs_of_neg hsign]) (le_max_right _ _)
  calc h x = h (∑ i, ⟪b i, x⟫ • b i) := congrArg h (b.sum_repr' x).symm
    _ ≤ ∑ i, h (⟪b i, x⟫ • b i) := subadd_finset_sum h0 hh_sub _ _
    _ ≤ ∑ i, C i * ‖x‖ := Finset.sum_le_sum fun i _ ↦ hstep i
    _ = (∑ i, C i) * ‖x‖ := (Finset.sum_mul _ _ _).symm

private lemma exists_mem_halfspaces_attaining {h : E → ℝ}
    (hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x)
    (hh_sub : ∀ x y : E, h (x + y) ≤ h x + h y) {v₀ : E} (hv₀ : v₀ ≠ 0) :
    ∃ y : E, (∀ v : E, ⟪y, v⟫ ≤ h v) ∧ ⟪y, v₀⟫ = h v₀ := by
  have h0 : h 0 = 0 := by simpa using hh_hom 0 0 le_rfl
  let lin : (ℝ ∙ v₀) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ (⟪v₀, (x : E)⟫ / ‖v₀‖ ^ 2) * h v₀
      map_add' := fun _ _ ↦ by simp only [Submodule.coe_add, inner_add_right, add_div, add_mul]
      map_smul' := fun _ _ ↦ by
        simp only [SetLike.val_smul, real_inner_smul_right, RingHom.id_apply, smul_eq_mul]; ring }
  have hv₀_sq : ‖v₀‖ ^ 2 ≠ 0 := (pow_pos (norm_pos_iff.mpr hv₀) 2).ne'
  have hlin_le : ∀ x : (ℝ ∙ v₀), lin x ≤ h (x : E) := fun ⟨x, hx⟩ ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    change (⟪v₀, c • v₀⟫ / ‖v₀‖ ^ 2) * h v₀ ≤ h (c • v₀)
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, mul_div_cancel_right₀ _ hv₀_sq]
    by_cases hc : 0 ≤ c; · rw [hh_hom v₀ c hc]
    push Not at hc; have hwidth : 0 ≤ h v₀ + h (-v₀) := by
      have := hh_sub v₀ (-v₀); rwa [add_neg_cancel, h0] at this
    rw [show c • v₀ = (-c) • (-v₀) by rw [smul_neg, neg_smul, neg_neg],
      hh_hom (-v₀) (-c) (by linarith)]; nlinarith
  obtain ⟨g, hg_eq, hg_le⟩ := exists_extension_of_le_sublinear ⟨ℝ ∙ v₀, lin⟩ h
    (fun c hc x ↦ hh_hom x c hc.le) hh_sub hlin_le
  let y : E := (InnerProductSpace.toDual ℝ E).symm g.toContinuousLinearMap
  have hy (v : E) : ⟪y, v⟫ = g v := by
    rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]; rfl
  refine ⟨y, fun v ↦ (hy v).trans_le (hg_le v), ?_⟩
  rw [hy v₀, hg_eq ⟨v₀, Submodule.mem_span_singleton_self v₀⟩]
  change (⟪v₀, v₀⟫ / ‖v₀‖ ^ 2) * h v₀ = h v₀
  rw [real_inner_self_eq_norm_sq, div_self hv₀_sq, one_mul]

/-- The convex body `{y : E | ∀ v, ⟪y, v⟫ ≤ h v}` recovered from a positively 1-homogeneous
subadditive function `h : E → ℝ` on a finite-dimensional real inner product space `E`. -/
def ofInnerSupportFun (h : E → ℝ) (hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x)
    (hh_sub : ∀ x y : E, h (x + y) ≤ h x + h y) : ConvexBody E where
  carrier := {y : E | ∀ v : E, ⟪y, v⟫ ≤ h v}
  convex' := fun y₁ hy₁ y₂ hy₂ a b ha hb hab v ↦ by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h1 := add_le_add (mul_le_mul_of_nonneg_left (hy₁ v) ha)
      (mul_le_mul_of_nonneg_left (hy₂ v) hb)
    rwa [← add_mul, hab, one_mul] at h1
  isCompact' := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · rw [show {y : E | ∀ v : E, ⟪y, v⟫ ≤ h v} = ⋂ v : E, {y : E | ⟪y, v⟫ ≤ h v} by ext; simp]
      exact isClosed_iInter fun _ ↦ isClosed_le (continuous_id.inner continuous_const)
        continuous_const
    · obtain ⟨M, hM0, hMb⟩ := exists_linear_bound_of_sublinear hh_hom hh_sub
      refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨M, fun y hy ↦
        mem_closedBall_zero_iff.mpr ?_⟩
      by_cases hy0 : y = 0; · subst hy0; simpa using hM0
      nlinarith [norm_pos_iff.mpr hy0, show ‖y‖ ^ 2 ≤ M * ‖y‖ from
        (real_inner_self_eq_norm_sq y).symm.trans_le ((hy y).trans (hMb y))]
  nonempty' := by
    have h0 : h 0 = 0 := by simpa using hh_hom 0 0 le_rfl
    obtain ⟨g, _, hg_le⟩ := exists_extension_of_le_sublinear (⟨⊥, 0⟩ : E →ₗ.[ℝ] ℝ) h
      (fun c hc x ↦ hh_hom x c hc.le) hh_sub fun ⟨x, hx⟩ ↦ by
        change x ∈ (⊥ : Submodule ℝ E) at hx; rw [Submodule.mem_bot] at hx; simp [hx, h0]
    exact ⟨(InnerProductSpace.toDual ℝ E).symm g.toContinuousLinearMap, fun v ↦
      (by rw [← InnerProductSpace.toDual_apply_apply,
        LinearIsometryEquiv.apply_symm_apply]; rfl : _ = g v).trans_le (hg_le v)⟩

/-- Definitional unfolding of `ConvexBody.ofInnerSupportFun`. -/
theorem ofInnerSupportFun_def (h : E → ℝ) (hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x)
    (hh_sub : ∀ x y : E, h (x + y) ≤ h x + h y) :
    ((ofInnerSupportFun h hh_hom hh_sub : ConvexBody E) : Set E) =
      {y : E | ∀ v : E, ⟪y, v⟫ ≤ h v} := (rfl)

@[simp, grind =]
theorem coe_ofInnerSupportFun (h : E → ℝ) (hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x)
    (hh_sub : ∀ x y : E, h (x + y) ≤ h x + h y) :
    ((ofInnerSupportFun h hh_hom hh_sub : ConvexBody E) : Set E) =
      {y : E | ∀ v : E, ⟪y, v⟫ ≤ h v} := (rfl)

@[simp, grind =]
theorem mem_ofInnerSupportFun {h : E → ℝ} {hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x}
    {hh_sub : ∀ x y : E, h (x + y) ≤ h x + h y} {y : E} :
    y ∈ ofInnerSupportFun h hh_hom hh_sub ↔ ∀ v : E, ⟪y, v⟫ ≤ h v := Iff.rfl

/-- Support-body recovery: the inner support function of `ofInnerSupportFun h` is `h`. -/
@[simp, grind =]
theorem innerSupportFun_ofInnerSupportFun (h : E → ℝ)
    (hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x)
    (hh_sub : ∀ x y : E, h (x + y) ≤ h x + h y) :
    (ofInnerSupportFun h hh_hom hh_sub).innerSupportFun = h := by
  ext v; by_cases hv : v = 0
  · subst hv; simp [innerSupportFun_zero, show h 0 = 0 by simpa using hh_hom 0 0 le_rfl]
  refine le_antisymm ((ofInnerSupportFun h hh_hom hh_sub).innerSupportFun_le_iff.mpr
    fun y hy ↦ mem_ofInnerSupportFun.mp hy v) ?_
  obtain ⟨y, hy, hatt⟩ := exists_mem_halfspaces_attaining hh_hom hh_sub hv
  rw [← hatt]; exact (ofInnerSupportFun h hh_hom hh_sub).inner_le_innerSupportFun v hy

/-- Half-space intersection characterization of a convex body via its inner support function. -/
theorem coe_eq_halfspaces (K : ConvexBody E) :
    (K : Set E) = {y : E | ∀ v : E, ⟪y, v⟫ ≤ K.innerSupportFun v} := by
  have h1 : K = ofInnerSupportFun K.innerSupportFun
      (fun x _ hc ↦ K.innerSupportFun_smul_of_nonneg x hc) K.innerSupportFun_add_le := by
    rw [eq_iff_innerSupportFun_eq, innerSupportFun_ofInnerSupportFun]
  conv_lhs => rw [h1, coe_ofInnerSupportFun]
end SupportBodyRecovery

/-! ### Section 2: Norm calculus, tangential Hessian, and Euler homogeneity identities -/

section HilbertCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma contDiffOn_norm_two : ContDiffOn ℝ 2 (fun x : E ↦ ‖x‖) ({0}ᶜ : Set E) :=
  fun _ hx ↦ (contDiffAt_norm (n := 2) ℝ hx).contDiffWithinAt

private lemma hasFDerivAt_norm_hilbert {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcomp := (Real.hasDerivAt_sqrt (pow_pos hpos 2).ne').comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  change HasFDerivAt (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) _ x at hcomp
  rw [show (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) = fun y : E ↦ ‖y‖ from
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq hpos.le] at hcomp
  convert hcomp using 1; ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [hpos.ne']

private lemma differentiableAt_of_contDiffOn {h : E → ℝ}
    (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E)) {x : E} (hx : x ≠ 0) : DifferentiableAt ℝ h x :=
  (hh_diff.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)).differentiableAt (by simp)

private lemma hasDerivAt_ray (x v : E) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
  simpa [one_smul] using ((hasDerivAt_id t).smul_const v).const_add x

variable [CompleteSpace E]

private lemma gradient_norm_hilbert {x : E} (hx : x ≠ 0) :
    gradient (fun y : E ↦ ‖y‖) x = ‖x‖⁻¹ • x := by
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  convert hasFDerivAt_norm_hilbert hx using 1; ext v; simp [InnerProductSpace.toDual_apply_apply]

private lemma fderiv_gradient_norm_hilbert {x : E} (hx : x ≠ 0) :
    fderiv ℝ (gradient (fun y : E ↦ ‖y‖)) x =
      ‖x‖⁻¹ • (ContinuousLinearMap.id ℝ E - (innerSL ℝ (‖x‖⁻¹ • x)).smulRight (‖x‖⁻¹ • x)) := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hev : gradient (fun y : E ↦ ‖y‖) =ᶠ[𝓝 x] fun y : E ↦ ‖y‖⁻¹ • y := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with y hy using
      gradient_norm_hilbert hy
  have hsm := ((hasDerivAt_inv hpos.ne').comp_hasFDerivAt x (hasFDerivAt_norm_hilbert hx)).smul
    (hasFDerivAt_id x)
  change HasFDerivAt (fun y : E ↦ ‖y‖⁻¹ • y) _ x at hsm
  have hsm' : HasFDerivAt (fun y : E ↦ ‖y‖⁻¹ • y)
      (‖x‖⁻¹ • (ContinuousLinearMap.id ℝ E - (innerSL ℝ (‖x‖⁻¹ • x)).smulRight (‖x‖⁻¹ • x))) x := by
    convert hsm using 1; refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [smul_apply, sub_apply, add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_smul_left,
      smul_sub, smul_smul, smul_eq_mul]
    rw [sub_eq_add_neg, ← neg_smul]; congr 2; field_simp [hpos.ne']
  rw [hev.fderiv_eq, hsm'.fderiv]

private lemma fderiv_gradient_norm_tangential {u v : E} (hu : ‖u‖ = 1) (huv : ⟪u, v⟫ = 0) :
    fderiv ℝ (gradient (fun y : E ↦ ‖y‖)) u v = v := by
  rw [fderiv_gradient_norm_hilbert (fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu)]
  simp [hu, huv]

private lemma gradient_differentiableAt_of_contDiffOn {h : E → ℝ}
    (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E)) {x : E} (hx : x ≠ 0) :
    DifferentiableAt ℝ (gradient h) x :=
  ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.differentiableAt).comp x
    (((hh_diff.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)).fderiv_right
      le_rfl).differentiableAt one_ne_zero)

private lemma continuousOn_fderiv_gradient_of_contDiffOn {h : E → ℝ}
    (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E)) :
    ContinuousOn (fun x ↦ fderiv ℝ (gradient h) x) ({0}ᶜ : Set E) :=
  ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (fun _ hx ↦ ((hh_diff.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)).fderiv_right
      le_rfl).contDiffWithinAt)).continuousOn_fderiv_of_isOpen isClosed_singleton.isOpen_compl
    le_rfl

private lemma hasDerivAt_ray_comp {h : E → ℝ} (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E))
    {x v : E} {t : ℝ} (hne : x + t • v ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ h (x + s • v)) ⟪gradient h (x + t • v), v⟫ t := by
  have hd := (differentiableAt_of_contDiffOn hh_diff hne).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_ray x v t)
  rwa [show fderiv ℝ h (x + t • v) v = ⟪gradient h (x + t • v), v⟫ by
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]] at hd

private lemma hasDerivAt_ray_inner_gradient {h : E → ℝ}
    (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E)) {x v : E} {t : ℝ} (hne : x + t • v ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ ⟪gradient h (x + s • v), v⟫)
      ⟪fderiv ℝ (gradient h) (x + t • v) v, v⟫ t := by
  have hd := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t
    ((gradient_differentiableAt_of_contDiffOn hh_diff hne).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_ray x v t))
  change HasDerivAt (fun s ↦ ⟪v, gradient h (x + s • v)⟫)
    ⟪v, fderiv ℝ (gradient h) (x + t • v) v⟫ t at hd
  rwa [show (fun s ↦ ⟪v, gradient h (x + s • v)⟫) = fun s ↦ ⟪gradient h (x + s • v), v⟫ from
    funext fun _ ↦ real_inner_comm _ _, real_inner_comm] at hd

/-- The tangential Hessian of `h : E → ℝ` at `u : E`, defined on `(ℝ ∙ u)ᗮ` by composing
`fderiv ℝ (gradient h) u` with the orthogonal projection onto `(ℝ ∙ u)ᗮ`. -/
def tangentialHessian (h : E → ℝ) (u : E) : (ℝ ∙ u)ᗮ →ₗ[ℝ] (ℝ ∙ u)ᗮ :=
  (((ℝ ∙ u)ᗮ.orthogonalProjectionOnto.comp (fderiv ℝ (gradient h) u)).comp
    (ℝ ∙ u)ᗮ.subtypeL).toLinearMap

/-- Definitional unfolding of `ConvexBody.tangentialHessian`. -/
theorem tangentialHessian_def (h : E → ℝ) (u : E) :
    tangentialHessian h u =
      (((ℝ ∙ u)ᗮ.orthogonalProjectionOnto.comp (fderiv ℝ (gradient h) u)).comp
        (ℝ ∙ u)ᗮ.subtypeL).toLinearMap := (rfl)

@[simp, grind =]
theorem tangentialHessian_apply (h : E → ℝ) (u : E) (v : (ℝ ∙ u)ᗮ) :
    tangentialHessian h u v = (ℝ ∙ u)ᗮ.orthogonalProjectionOnto (fderiv ℝ (gradient h) u v) := (rfl)

@[grind =]
theorem coe_tangentialHessian_apply (h : E → ℝ) (u : E) (v : (ℝ ∙ u)ᗮ) :
    ((tangentialHessian h u v : (ℝ ∙ u)ᗮ) : E) =
      (ℝ ∙ u)ᗮ.starProjection (fderiv ℝ (gradient h) u v) := (rfl)

@[grind =]
theorem inner_tangentialHessian_eq (h : E → ℝ) (u : E) (v w : (ℝ ∙ u)ᗮ) :
    ⟪tangentialHessian h u v, w⟫ = ⟪fderiv ℝ (gradient h) u (v : E), (w : E)⟫ := by
  change ⟪(ℝ ∙ u)ᗮ.starProjection (fderiv ℝ (gradient h) u v), (w : E)⟫ = _
  rw [Submodule.inner_starProjection_left_eq_right, (ℝ ∙ u)ᗮ.starProjection_eq_self_iff.mpr w.2]

/-- Euler's first identity: for a `C²` positively 1-homogeneous function `h` on `E \ {0}`,
`⟪gradient h x, x⟫ = h x`. -/
theorem inner_gradient_self_eq {h : E → ℝ} (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E))
    (hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x) {x : E} (hx : x ≠ 0) :
    ⟪gradient h x, x⟫ = h x := by
  have hL : HasDerivAt (fun t : ℝ ↦ h (t • x)) (fderiv ℝ h x x) 1 := by
    have hd : HasFDerivAt h (fderiv ℝ h x) ((1 : ℝ) • x) := by
      rw [one_smul]; exact (differentiableAt_of_contDiffOn hh_diff hx).hasFDerivAt
    exact hd.comp_hasDerivAt (1 : ℝ) (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const x)
  have hev : (fun t : ℝ ↦ t * h x) =ᶠ[𝓝 (1 : ℝ)] fun t : ℝ ↦ h (t • x) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht using (hh_hom x t ht.le).symm
  rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient,
    (hL.congr_of_eventuallyEq hev).unique (by simpa using (hasDerivAt_id (1 : ℝ)).mul_const (h x))]

/-- Positive 0-homogeneity of the gradient of a `C²` positively 1-homogeneous function. -/
theorem gradient_smul_of_pos {h : E → ℝ} (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E))
    (hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x) {x : E} (hx : x ≠ 0)
    {c : ℝ} (hc : 0 < c) : gradient h (c • x) = gradient h x := by
  have hL : HasFDerivAt (fun y : E ↦ h (c • y))
      ((fderiv ℝ h (c • x)).comp (c • ContinuousLinearMap.id ℝ E)) x :=
    (differentiableAt_of_contDiffOn hh_diff (smul_ne_zero hc.ne' hx)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul c)
  have hR : HasFDerivAt (fun y : E ↦ c * h y) (c • fderiv ℝ h x) x :=
    (differentiableAt_of_contDiffOn hh_diff hx).hasFDerivAt.const_mul c
  have hfd := (hL.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ (hh_hom y c hc.le).symm)).unique hR
  have hdual : fderiv ℝ h (c • x) = fderiv ℝ h x := by
    ext v; have hv := DFunLike.congr_fun hfd v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul,
      smul_eq_mul] at hv
    exact mul_left_cancel₀ hc.ne' hv
  simp [gradient, hdual]

/-- Radial annihilation: the Hessian of a `C²` positively 1-homogeneous function annihilates `x`. -/
theorem fderiv_gradient_self {h : E → ℝ} (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E))
    (hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x) {x : E} (hx : x ≠ 0) :
    fderiv ℝ (gradient h) x x = 0 := by
  have hL : HasDerivAt (fun t : ℝ ↦ gradient h (t • x)) (fderiv ℝ (gradient h) x x) 1 := by
    have hd : HasFDerivAt (gradient h) (fderiv ℝ (gradient h) x) ((1 : ℝ) • x) := by
      rw [one_smul]; exact (gradient_differentiableAt_of_contDiffOn hh_diff hx).hasFDerivAt
    exact hd.comp_hasDerivAt (1 : ℝ) (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const x)
  have hev : (fun _ : ℝ ↦ gradient h x) =ᶠ[𝓝 (1 : ℝ)] fun t : ℝ ↦ gradient h (t • x) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht using
      (gradient_smul_of_pos hh_diff hh_hom hx ht).symm
  exact (hL.congr_of_eventuallyEq hev).unique (hasDerivAt_const (1 : ℝ) _)

/-- Positive `(-1)`-homogeneity of the Hessian of a `C²` positively 1-homogeneous function. -/
theorem fderiv_gradient_smul_of_pos {h : E → ℝ} (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E))
    (hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x) {x : E} (hx : x ≠ 0)
    {c : ℝ} (hc : 0 < c) : fderiv ℝ (gradient h) (c • x) = c⁻¹ • fderiv ℝ (gradient h) x := by
  have hL := (gradient_differentiableAt_of_contDiffOn hh_diff
    (smul_ne_zero hc.ne' hx)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul c)
  have hev : gradient h =ᶠ[𝓝 x] fun y : E ↦ gradient h (c • y) := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with y hy using
      (gradient_smul_of_pos hh_diff hh_hom hy hc).symm
  have hfd := (hL.congr_of_eventuallyEq hev).unique
    (gradient_differentiableAt_of_contDiffOn hh_diff hx).hasFDerivAt
  ext v; have hv := DFunLike.congr_fun hfd v
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul] at hv
  rw [smul_apply, ← hv, inv_smul_smul₀ hc.ne']

/-- Symmetry of the Hessian of a `C²` function on `E \ {0}`. -/
theorem inner_fderiv_gradient_symm {h : E → ℝ} (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E))
    {x : E} (hx : x ≠ 0) (v w : E) :
    ⟪fderiv ℝ (gradient h) x v, w⟫ = ⟪v, fderiv ℝ (gradient h) x w⟫ := by
  have hdiff : ContDiffAt ℝ 2 h x :=
    hh_diff.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)
  let e := (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv
  have hgrad_fderiv : fderiv ℝ (gradient h) x =
      e.symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ h) x) :=
    (e.symm.toContinuousLinearMap.hasFDerivAt.comp x
      ((hdiff.fderiv_right le_rfl).differentiableAt one_ne_zero).hasFDerivAt).fderiv
  have hinner (a b : E) : ⟪fderiv ℝ (gradient h) x a, b⟫ = fderiv ℝ (fderiv ℝ h) x a b := by
    rw [hgrad_fderiv, ContinuousLinearMap.comp_apply]
    exact congrArg (fun f : StrongDual ℝ E ↦ f b) (e.apply_symm_apply _)
  rw [hinner v w, real_inner_comm, hinner w v, hdiff.isSymmSndFDerivAt (by simp) v w]

/-- For a `C²` positively 1-homogeneous function `h`, `tangentialHessian h u` agrees with
`fderiv ℝ (gradient h) u` on `(ℝ ∙ u)ᗮ`. -/
theorem coe_tangentialHessian_eq {h : E → ℝ} (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E))
    (hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x) {u : E} (hu : u ≠ 0) (v : (ℝ ∙ u)ᗮ) :
    ((tangentialHessian h u v : (ℝ ∙ u)ᗮ) : E) = fderiv ℝ (gradient h) u (v : E) := by
  rw [coe_tangentialHessian_apply, (ℝ ∙ u)ᗮ.starProjection_eq_self_iff,
    Submodule.mem_orthogonal_singleton_iff_inner_left, inner_fderiv_gradient_symm hh_diff hu v u,
    fderiv_gradient_self hh_diff hh_hom hu, inner_zero_right]

/-- The tangential Hessian of a `C²` function on `E \ {0}` is symmetric on `(ℝ ∙ u)ᗮ`. -/
theorem tangentialHessian_isSymmetric {h : E → ℝ} (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E))
    {u : E} (hu : u ≠ 0) : (tangentialHessian h u).IsSymmetric := fun v w ↦ by
  rw [inner_tangentialHessian_eq, inner_fderiv_gradient_symm hh_diff hu v w,
    real_inner_comm, ← inner_tangentialHessian_eq, real_inner_comm]

/-- The tangential Hessian of the Euclidean norm at a unit vector `u` is the identity on
`(ℝ ∙ u)ᗮ`. -/
theorem tangentialHessian_norm_eq_id {u : E} (hu : ‖u‖ = 1) :
    tangentialHessian (fun x : E ↦ ‖x‖) u = LinearMap.id := by
  ext v; rw [coe_tangentialHessian_apply, fderiv_gradient_norm_tangential hu
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2),
    (ℝ ∙ u)ᗮ.starProjection_eq_self_iff.mpr v.2]; rfl

private lemma fderiv_gradient_add_of_contDiffOn {h₁ h₂ : E → ℝ}
    (h₁_diff : ContDiffOn ℝ 2 h₁ ({0}ᶜ : Set E)) (h₂_diff : ContDiffOn ℝ 2 h₂ ({0}ᶜ : Set E))
    {x : E} (hx : x ≠ 0) : fderiv ℝ (gradient (fun y ↦ h₁ y + h₂ y)) x =
      fderiv ℝ (gradient h₁) x + fderiv ℝ (gradient h₂) x := by
  have hev : gradient (fun y ↦ h₁ y + h₂ y) =ᶠ[𝓝 x] fun y ↦ gradient h₁ y + gradient h₂ y := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with y hy
    exact (hasGradientAt_iff_hasFDerivAt.mpr (by
      rw [map_add]
      exact (differentiableAt_of_contDiffOn h₁_diff hy).hasGradientAt.hasFDerivAt.add
        (differentiableAt_of_contDiffOn h₂_diff hy).hasGradientAt.hasFDerivAt)).gradient
  rw [hev.fderiv_eq]
  exact ((gradient_differentiableAt_of_contDiffOn h₁_diff hx).hasFDerivAt.add
    (gradient_differentiableAt_of_contDiffOn h₂_diff hx).hasFDerivAt).fderiv

private lemma fderiv_gradient_const_mul_of_contDiffOn {h : E → ℝ}
    (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E)) (c : ℝ) {x : E} (hx : x ≠ 0) :
    fderiv ℝ (gradient (fun y ↦ c * h y)) x = c • fderiv ℝ (gradient h) x := by
  have hev : gradient (fun y ↦ c * h y) =ᶠ[𝓝 x] fun y ↦ c • gradient h y := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with y hy
    exact (hasGradientAt_iff_hasFDerivAt.mpr (by
      rw [map_smul]
      exact (differentiableAt_of_contDiffOn hh_diff hy).hasGradientAt.hasFDerivAt.const_mul
        c)).gradient
  rw [hev.fderiv_eq]
  exact ((gradient_differentiableAt_of_contDiffOn hh_diff hx).hasFDerivAt.const_smul c).fderiv

private lemma fderiv_gradient_inner_left (v x : E) :
    fderiv ℝ (gradient (fun y : E ↦ ⟪v, y⟫)) x = 0 := by
  rw [show gradient (fun y : E ↦ ⟪v, y⟫) = fun _ ↦ v from funext fun _ ↦
    (hasGradientAt_iff_hasFDerivAt.mpr (InnerProductSpace.toDual ℝ E v).hasFDerivAt).gradient]
  exact fderiv_const_apply v

private lemma hessian_quad_eq_tangential {h : E → ℝ} (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E))
    (hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x) {z : E} (hz : z ≠ 0) (w : E) :
    let u := unitDir hz; let w_perp : (ℝ ∙ (u : E))ᗮ := (ℝ ∙ (u : E))ᗮ.orthogonalProjectionOnto w
    ⟪fderiv ℝ (gradient h) z w, w⟫ =
      ‖z‖⁻¹ * ⟪fderiv ℝ (gradient h) (u : E) (w_perp : E), (w_perp : E)⟫ := by
  intro u w_perp
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz; have hu_ne : (u : E) ≠ 0 := sphere_val_ne_zero u
  have hH_scale : fderiv ℝ (gradient h) z = ‖z‖⁻¹ • fderiv ℝ (gradient h) (u : E) := by
    conv_lhs => rw [← norm_smul_unitDir hz]
    exact fderiv_gradient_smul_of_pos hh_diff hh_hom hu_ne hzpos
  have hw_decomp : w = (w_perp : E) + ⟪(u : E), w⟫ • (u : E) := by
    have hsub : w - ⟪(u : E), w⟫ • (u : E) ∈ (ℝ ∙ (u : E))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow,
        mul_one, sub_self]
    have h1 := (ℝ ∙ (u : E))ᗮ.starProjection_eq_self_iff.mpr hsub
    have hu_orth : (u : E) ∈ (ℝ ∙ (u : E))ᗮᗮ :=
      Submodule.le_orthogonal_orthogonal (ℝ ∙ (u : E)) (Submodule.mem_span_singleton_self (u : E))
    rw [map_sub, map_smul, (ℝ ∙ (u : E))ᗮ.starProjection_apply_eq_zero_iff.mpr hu_orth,
      smul_zero, sub_zero] at h1
    change w = (ℝ ∙ (u : E))ᗮ.starProjection w + _; rw [h1]; abel
  have hTu : fderiv ℝ (gradient h) (u : E) (u : E) = 0 := fderiv_gradient_self hh_diff hh_hom hu_ne
  rw [hH_scale, smul_apply, real_inner_smul_left]; congr 1; conv_lhs => rw [hw_decomp]
  rw [map_add, map_smul, hTu, smul_zero, add_zero, inner_add_right, real_inner_smul_right,
    inner_fderiv_gradient_symm hh_diff hu_ne (w_perp : E) (u : E), hTu, inner_zero_right,
    mul_zero, add_zero]

/-- Gradient support inequality: for a `C²` positively 1-homogeneous subadditive function `h`,
`⟪gradient h x, v⟫ ≤ h v` for all `x ≠ 0` and `v : E`. -/
theorem inner_gradient_le_of_subadd {h : E → ℝ} (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E))
    (hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x)
    (hh_sub : ∀ x y : E, h (x + y) ≤ h x + h y) {x : E} (hx : x ≠ 0) (v : E) :
    ⟪gradient h x, v⟫ ≤ h v := by
  have hderiv := hasDerivAt_ray_comp hh_diff (x := x) (v := v) (t := 0) (by simpa using hx)
  rw [zero_smul, add_zero] at hderiv; refine le_of_tendsto hderiv.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
  rw [inv_mul_le_iff₀ ht]; have := hh_sub x (t • v); rw [hh_hom v t ht.le] at this; linarith

/-- Positive semidefiniteness of the Hessian of a `C²` positively 1-homogeneous subadditive
function on `E \ {0}`. -/
theorem inner_fderiv_gradient_nonneg_of_subadd {h : E → ℝ}
    (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E)) (hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x)
    (hh_sub : ∀ x y : E, h (x + y) ≤ h x + h y) {x : E} (hx : x ≠ 0) (v : E) :
    0 ≤ ⟪fderiv ℝ (gradient h) x v, v⟫ := by
  have hd0 := hasDerivAt_ray_inner_gradient hh_diff (x := x) (v := v) (t := 0) (by simpa using hx)
  rw [zero_smul, add_zero] at hd0; refine ge_of_tendsto hd0.tendsto_slope_zero_right ?_
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ≠ 0 :=
    nhdsWithin_le_nhds ((by fun_prop : ContinuousAt (fun t : ℝ ↦ x + t • v) 0).eventually
      (isClosed_singleton.isOpen_compl.mem_nhds (by simpa using hx)))
  filter_upwards [self_mem_nhdsWithin, hev] with t (ht : 0 < t) hne
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
  refine mul_nonneg (inv_nonneg.mpr ht.le) (nonneg_of_mul_nonneg_right ?_ ht)
  have hlin : t * (⟪gradient h (x + t • v), v⟫ - ⟪gradient h x, v⟫) =
      (⟪gradient h (x + t • v), x + t • v⟫ - ⟪gradient h x, x + t • v⟫) +
      (⟪gradient h x, x⟫ - ⟪gradient h (x + t • v), x⟫) := by
    simp only [inner_add_right, real_inner_smul_right]; ring
  linarith [inner_gradient_le_of_subadd hh_diff hh_hom hh_sub hne x,
    inner_gradient_le_of_subadd hh_diff hh_hom hh_sub hx (x + t • v),
    inner_gradient_self_eq hh_diff hh_hom hx, inner_gradient_self_eq hh_diff hh_hom hne]

private lemma subadd_of_segment_ne_zero {h : E → ℝ} (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E))
    (hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x)
    (hpsd : ∀ u : Metric.sphere (0 : E) 1, ∀ v : (ℝ ∙ (u : E))ᗮ,
      0 ≤ ⟪fderiv ℝ (gradient h) (u : E) (v : E), (v : E)⟫)
    {x y : E} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • y ≠ 0) :
    h (x + y) ≤ h x + h y := by
  let g : ℝ → ℝ := fun t ↦ h (x + t • (y - x))
  let g' : ℝ → ℝ := fun t ↦ ⟪gradient h (x + t • (y - x)), y - x⟫
  have hseg' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x + t • (y - x) ≠ 0 := by
    rw [show x + t • (y - x) = (1 - t) • x + t • y by module]; exact hseg t ht
  have hg_d (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g (g' t) t :=
    hasDerivAt_ray_comp hh_diff (hseg' t ht)
  have hg'_d (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := hasDerivAt_ray_inner_gradient hh_diff (hseg' t ht)
  have hg'_mono : MonotoneOn g' (Icc (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hg'_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg'_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [(hg'_d t (interior_subset ht)).deriv,
          hessian_quad_eq_tangential hh_diff hh_hom (hseg' t (interior_subset ht)) (y - x)]
        exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (hpsd _ _)
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_deriv_eq_slope g (show (0 : ℝ) < 1 / 2 by norm_num)
    (fun t ht ↦ (hg_d t ⟨ht.1, ht.2.trans (by norm_num)⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦
      (hg_d t ⟨ht.1.le, ht.2.le.trans (by norm_num)⟩).differentiableAt.differentiableWithinAt)
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_deriv_eq_slope g (show (1 / 2 : ℝ) < 1 by norm_num)
    (fun t ht ↦
      (hg_d t ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht.1, ht.2⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg_d t ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht.1.le,
      ht.2.le⟩).differentiableAt.differentiableWithinAt)
  have hc₁_m : c₁ ∈ Icc (0 : ℝ) 1 := ⟨hc₁.1.le, hc₁.2.le.trans (by norm_num)⟩
  have hc₂_m : c₂ ∈ Icc (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hc₂.1.le, hc₂.2.le⟩
  have hle : g' c₁ ≤ g' c₂ := hg'_mono hc₁_m hc₂_m (hc₁.2.le.trans hc₂.1.le)
  rw [← (hg_d c₁ hc₁_m).deriv, ← (hg_d c₂ hc₂_m).deriv, hslope₁, hslope₂] at hle; norm_num at hle
  have hmid : 2 * g (1 / 2) = h (x + y) := by
    change 2 * h (x + (1 / 2 : ℝ) • (y - x)) = _
    rw [show x + (1 / 2 : ℝ) • (y - x) = (1 / 2 : ℝ) • (x + y) by module,
      hh_hom (x + y) (1 / 2) (by norm_num)]; ring
  linarith [show g 0 = h x by simp [g], show g 1 = h y by simp [g]]

/-- Converse Hessian convexity criterion (all dimensions, with nonnegative width): if `h` is `C²`
on `E \ {0}`, positively 1-homogeneous, has nonnegative tangential Hessian on the unit sphere, and
satisfies `0 ≤ h u + h (-u)` on the unit sphere, then `h` is subadditive. -/
theorem subadd_of_tangentialHessian_nonneg_of_width_nonneg {h : E → ℝ}
    (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E)) (hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x)
    (hpsd : ∀ u : Metric.sphere (0 : E) 1, ∀ v : (ℝ ∙ (u : E))ᗮ,
      0 ≤ ⟪fderiv ℝ (gradient h) (u : E) (v : E), (v : E)⟫)
    (hwidth : ∀ u : Metric.sphere (0 : E) 1, 0 ≤ h (u : E) + h (-(u : E))) :
    ∀ x y : E, h (x + y) ≤ h x + h y := by
  have h0 : h 0 = 0 := by simpa using hh_hom 0 0 le_rfl
  intro x y
  by_cases hx : x = 0; · subst hx; simp [h0]
  by_cases hy : y = 0; · subst hy; simp [h0]
  by_cases hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • y ≠ 0
  · exact subadd_of_segment_ne_zero hh_diff hh_hom hpsd hseg
  · push Not at hseg; obtain ⟨t, ⟨ht0, ht1⟩, hzero⟩ := hseg
    have ht_pos : 0 < t := lt_of_le_of_ne ht0 fun h0' ↦ by subst h0'; simp [hx] at hzero
    have ht_lt : t < 1 := lt_of_le_of_ne ht1 fun h1' ↦ by subst h1'; simp [hy] at hzero
    set c : ℝ := (1 - t) / t; have hc_pos : 0 < c := div_pos (sub_pos.mpr ht_lt) ht_pos
    have hy_eq : y = c • (-x) := by
      calc y = t⁻¹ • (t • y) := by rw [inv_smul_smul₀ ht_pos.ne']
        _ = t⁻¹ • -((1 - t) • x) := by rw [eq_neg_of_add_eq_zero_right hzero]
        _ = c • (-x) := by
            rw [smul_neg, smul_smul, smul_neg, show t⁻¹ * (1 - t) = c by simp [c, div_eq_inv_mul]]
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hwidth_x : 0 ≤ h x + h (-x) := by
      conv_rhs => rw [← norm_smul_unitDir hx, ← smul_neg]
      rw [hh_hom _ ‖x‖ hxpos.le, hh_hom _ ‖x‖ hxpos.le, ← mul_add]
      exact mul_nonneg hxpos.le (hwidth (unitDir hx))
    rw [hy_eq, hh_hom (-x) c hc_pos.le]
    by_cases hc1 : c ≤ 1
    · rw [show x + c • (-x) = (1 - c) • x by module, hh_hom x (1 - c) (sub_nonneg.mpr hc1)]
      nlinarith
    · push Not at hc1
      rw [show x + c • (-x) = (c - 1) • (-x) by module,
        hh_hom (-x) (c - 1) (sub_nonneg.mpr hc1.le)]; nlinarith

/-- Converse Hessian convexity criterion in dimension `≥ 2`: if `h : E → ℝ` is `C²` on `E \ {0}`,
positively 1-homogeneous, and has positive-semidefinite tangential Hessian on the unit sphere,
then `h` is subadditive. -/
theorem subadd_of_tangentialHessian_nonneg [FiniteDimensional ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E) {h : E → ℝ} (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E))
    (hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x)
    (hpsd : ∀ u : Metric.sphere (0 : E) 1, ∀ v : (ℝ ∙ (u : E))ᗮ,
      0 ≤ ⟪fderiv ℝ (gradient h) (u : E) (v : E), (v : E)⟫) :
    ∀ x y : E, h (x + y) ≤ h x + h y := by
  refine subadd_of_tangentialHessian_nonneg_of_width_nonneg hh_diff hh_hom hpsd fun u ↦ ?_
  have hu_ne : (u : E) ≠ 0 := sphere_val_ne_zero u
  have hrank : 0 < Module.finrank ℝ (ℝ ∙ (u : E))ᗮ := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (u : E))
    rw [finrank_span_singleton hu_ne] at hsum; omega
  have : Nontrivial (ℝ ∙ (u : E))ᗮ := Module.nontrivial_of_finrank_pos hrank
  obtain ⟨w, hw⟩ := exists_ne (0 : (ℝ ∙ (u : E))ᗮ)
  have huw : ⟪(u : E), (w : E)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
  have hstep (ε : ℝ) (hε : 0 < ε) : h (ε • (w : E)) ≤ h (u : E) + h (-(u : E) + ε • (w : E)) := by
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • (u : E) + t • (-(u : E) + ε • (w : E)) ≠ 0 := by
      intro t _ hzero
      have hin := congrArg (fun z : E ↦ ⟪z, (w : E)⟫)
        (show (1 - 2 * t) • (u : E) + (t * ε) • (w : E) = 0 by convert hzero using 1; module)
      simp only [inner_add_left, real_inner_smul_left, huw, mul_zero, zero_add,
        real_inner_self_eq_norm_sq, inner_zero_left] at hin
      have ht0 : t = 0 := ((mul_eq_zero.mp hin).resolve_right
        (pow_pos (norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr hw)) 2).ne'
        |> mul_eq_zero.mp).resolve_right hε.ne'
      subst ht0; simp [hu_ne] at hzero
    simpa only [add_neg_cancel_left] using subadd_of_segment_ne_zero hh_diff hh_hom hpsd hseg
  have hlin : Tendsto (fun ε : ℝ ↦ ε * h (w : E)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mul_const (h (w : E))).mono_left nhdsWithin_le_nhds
  have hlim_L : Tendsto (fun ε : ℝ ↦ h (ε • (w : E))) (𝓝[>] 0) (𝓝 0) := hlin.congr' (by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using (hh_hom _ ε hε.le).symm)
  have hlim_R : Tendsto (fun ε : ℝ ↦ h (u : E) + h (-(u : E) + ε • (w : E))) (𝓝[>] 0)
      (𝓝 (h (u : E) + h (-(u : E)))) := by
    have hcat : ContinuousAt h (-(u : E) + (0 : ℝ) • (w : E)) := by
      rw [zero_smul, add_zero]
      exact (hh_diff.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
        (neg_ne_zero.mpr hu_ne))).continuousAt
    have hcont : ContinuousAt (fun ε : ℝ ↦ h (-(u : E) + ε • (w : E))) 0 :=
      hcat.comp (f := fun ε : ℝ ↦ -(u : E) + ε • (w : E)) (by fun_prop)
    simpa only [zero_smul, add_zero] using
      (tendsto_const_nhds.add hcont.tendsto).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hlim_L hlim_R
    (by filter_upwards [self_mem_nhdsWithin] with ε hε using hstep ε hε)

end HilbertCalculus

/-! ### Section 3: `C²_+` convex bodies, closure rules, and smooth perturbations -/

section C2Plus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A convex body `K` in a real Hilbert space `E` is `C²_+` if its inner support function is `C²`
on `E \ {0}` and its Hessian is strictly positive definite on `(ℝ ∙ u)ᗮ` at every unit direction
`u ∈ S(0, 1)`. -/
def IsC2Plus (K : ConvexBody E) : Prop :=
  ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set E) ∧
    ∀ u : Metric.sphere (0 : E) 1, ∀ v : (ℝ ∙ (u : E))ᗮ, v ≠ 0 →
      0 < ⟪fderiv ℝ (gradient K.innerSupportFun) (u : E) (v : E), (v : E)⟫

/-- Definitional unfolding of `ConvexBody.IsC2Plus`. -/
theorem isC2Plus_def (K : ConvexBody E) :
    K.IsC2Plus = (ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set E) ∧
      ∀ u : Metric.sphere (0 : E) 1, ∀ v : (ℝ ∙ (u : E))ᗮ, v ≠ 0 →
        0 < ⟪fderiv ℝ (gradient K.innerSupportFun) (u : E) (v : E), (v : E)⟫) := (rfl)

@[simp, grind =]
theorem isC2Plus_iff {K : ConvexBody E} :
    K.IsC2Plus ↔ ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set E) ∧
      ∀ u : Metric.sphere (0 : E) 1, ∀ v : (ℝ ∙ (u : E))ᗮ, v ≠ 0 →
        0 < ⟪fderiv ℝ (gradient K.innerSupportFun) (u : E) (v : E), (v : E)⟫ := Iff.rfl

/-- The tangential Hessian of a `C²_+` convex body at a unit direction is positive definite. -/
theorem IsC2Plus.tangentialHessian_pos {K : ConvexBody E} (hK : K.IsC2Plus)
    (u : Metric.sphere (0 : E) 1) {v : (ℝ ∙ (u : E))ᗮ} (hv : v ≠ 0) :
    0 < ⟪tangentialHessian K.innerSupportFun (u : E) v, v⟫ := by
  rw [inner_tangentialHessian_eq]; exact hK.2 u v hv

/-- The determinant of the tangential Hessian of a `C²_+` convex body at any unit direction is
strictly positive. -/
theorem IsC2Plus.det_tangentialHessian_pos [FiniteDimensional ℝ E] {K : ConvexBody E}
    (hK : K.IsC2Plus) (u : Metric.sphere (0 : E) 1) :
    0 < LinearMap.det (tangentialHessian K.innerSupportFun (u : E)) := by
  have hsym := tangentialHessian_isSymmetric hK.1 (sphere_val_ne_zero u)
  let b := hsym.eigenvectorBasis rfl
  rw [← LinearMap.det_toMatrix b.toBasis, hsym.toMatrix_eigenvectorBasis rfl, Matrix.det_diagonal]
  refine Finset.prod_pos fun i _ ↦ ?_
  have hbi_ne : b i ≠ 0 := fun h0 ↦ by
    have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have hpos := hK.tangentialHessian_pos u hbi_ne
  rwa [hsym.apply_eigenvectorBasis rfl i, real_inner_smul_left, real_inner_self_eq_norm_sq,
    b.orthonormal.1 i, one_pow, mul_one] at hpos

/-- On a `C²_+` convex body with strictly positive support function on the unit sphere, the Gauss
support-gradient map `u ↦ gradient K.innerSupportFun u` is injective on the unit sphere. -/
theorem IsC2Plus.gradient_injOn_sphere {K : ConvexBody E} (hK : K.IsC2Plus)
    (hpos : ∀ u : E, ‖u‖ = 1 → 0 < K.innerSupportFun u)
    {u₁ u₂ : E} (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1)
    (heq : gradient K.innerSupportFun u₁ = gradient K.innerSupportFun u₂) : u₁ = u₂ := by
  let h := K.innerSupportFun
  have hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x := fun x _ hc ↦
    K.innerSupportFun_smul_of_nonneg x hc
  by_contra hne
  have hu1_ne : u₁ ≠ 0 := sphere_val_ne_zero ⟨u₁, mem_sphere_zero_iff_norm.mpr h1⟩
  have hu2_ne : u₂ ≠ 0 := sphere_val_ne_zero ⟨u₂, mem_sphere_zero_iff_norm.mpr h2⟩
  by_cases hopp : u₁ + u₂ = 0
  · have hneg : u₂ = -u₁ := eq_neg_of_add_eq_zero_right hopp
    have h1eq := inner_gradient_self_eq hK.1 hh_hom hu1_ne
    have h2eq := inner_gradient_self_eq hK.1 hh_hom hu2_ne
    change gradient h u₁ = gradient h u₂ at heq; rw [← heq, hneg, inner_neg_right] at h2eq
    have hp1 := hpos u₁ h1; have hp2 := hpos u₂ h2; rw [hneg] at hp2; linarith
  · have hseg : ∀ t ∈ Icc (0 : ℝ) 1, u₁ + t • (u₂ - u₁) ≠ 0 := fun t ⟨ht0, ht1⟩ hzero ↦ by
      have hnorm := congrArg (‖·‖) (show (1 - t) • u₁ = (-t) • u₂ by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_left (by convert hzero using 1; module))
      rw [norm_smul, norm_smul, h1, h2, mul_one, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
        Real.norm_eq_abs, abs_neg, abs_of_nonneg ht0] at hnorm
      have ht_half : t = 1 / 2 := by linarith
      subst ht_half
      exact hopp ((smul_eq_zero.mp (show (1 / 2 : ℝ) • (u₁ + u₂) = 0 by
        convert hzero using 1; module)).resolve_left (by norm_num))
    let g' : ℝ → ℝ := fun t ↦ ⟪gradient h (u₁ + t • (u₂ - u₁)), u₂ - u₁⟫
    have hg'_d (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := hasDerivAt_ray_inner_gradient hK.1 (hseg t ht)
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g' zero_lt_one
      (fun t ht ↦ (hg'_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg'_d t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
    have hc_mem : c ∈ Icc (0 : ℝ) 1 := ⟨hc.1.le, hc.2.le⟩
    set z : E := u₁ + c • (u₂ - u₁) with hz_def; have hne_z : z ≠ 0 := hseg c hc_mem
    let u : Metric.sphere (0 : E) 1 :=
      ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (norm_inv_smul_eq_one hne_z)⟩
    let w_perp : (ℝ ∙ (u : E))ᗮ := (ℝ ∙ (u : E))ᗮ.orthogonalProjectionOnto (u₂ - u₁)
    have hw_ne : w_perp ≠ 0 := fun hw0 ↦ by
      obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp
        (show u₂ - u₁ ∈ ℝ ∙ (u : E) by
          rw [← Submodule.orthogonal_orthogonal (ℝ ∙ (u : E)),
            ← (ℝ ∙ (u : E))ᗮ.starProjection_apply_eq_zero_iff]
          exact congrArg Subtype.val hw0)
      set α : ℝ := k * ‖z‖⁻¹; have hcol : u₂ - u₁ = α • z := by rw [← hk]; simp [u, α, smul_smul]
      have hu₁_eq : u₁ = (1 - c * α) • z := by
        rw [show u₁ = z - c • (u₂ - u₁) by rw [hz_def]; module, hcol]; module
      have hu₂_eq : u₂ = (1 + (1 - c) * α) • z := by
        rw [show u₂ = z + (1 - c) • (u₂ - u₁) by rw [hz_def]; module, hcol]; module
      have hn1 : |1 - c * α| * ‖z‖ = 1 := by
        have := congrArg (‖·‖) hu₁_eq; rw [h1, norm_smul, Real.norm_eq_abs] at this; exact this.symm
      have hn2 : |1 + (1 - c) * α| * ‖z‖ = 1 := by
        have := congrArg (‖·‖) hu₂_eq; rw [h2, norm_smul, Real.norm_eq_abs] at this; exact this.symm
      rcases abs_eq_abs.mp (mul_right_cancel₀ (norm_pos_iff.mpr hne_z).ne' (hn1.trans hn2.symm))
        with he | ho
      · have hα : α = 0 := by linarith
        rw [hα, zero_smul] at hcol; exact hne (sub_eq_zero.mp hcol).symm
      · exact hopp (by rw [hu₁_eq, hu₂_eq, ← add_smul,
          show (1 - c * α) + (1 + (1 - c) * α) = 0 by linarith, zero_smul])
    have hgt : 0 < deriv g' c := by
      rw [(hg'_d c hc_mem).deriv, hessian_quad_eq_tangential hK.1 hh_hom hne_z (u₂ - u₁)]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hne_z)) (hK.2 u w_perp hw_ne)
    rw [hslope, show g' 1 - g' 0 = 0 by
      dsimp only [g']; simp only [one_smul, add_sub_cancel, zero_smul, add_zero]
      rw [show gradient h u₁ = gradient h u₂ from heq, sub_self], zero_div] at hgt
    exact lt_irrefl 0 hgt

private lemma innerSupportFun_add_eq (K L : ConvexBody E) :
    (K + L).innerSupportFun = fun x ↦ K.innerSupportFun x + L.innerSupportFun x := by
  ext x; rw [innerSupportFun_eq_supportFun_toDual, supportFun_add,
    ← innerSupportFun_eq_supportFun_toDual, ← innerSupportFun_eq_supportFun_toDual]

private lemma innerSupportFun_smul_pos_eq {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody E) :
    (c • K).innerSupportFun = fun x ↦ c * K.innerSupportFun x := by
  ext x; rw [innerSupportFun_eq_supportFun_toDual, supportFun_smul_eq_mul_of_nonneg hc,
    ← innerSupportFun_eq_supportFun_toDual]

private lemma innerSupportFun_closedBall_eq [FiniteDimensional ℝ E] (x₀ : E) {r : ℝ} (hr : 0 ≤ r) :
    (closedBall x₀ _ hr).innerSupportFun = fun x ↦ ⟪x₀, x⟫ + r * ‖x‖ := by
  ext x; rw [innerSupportFun_eq_supportFun_toDual, supportFun_closedBall,
    InnerProductSpace.toDual_apply_apply, real_inner_comm, LinearIsometryEquiv.norm_map]

private lemma inner_fderiv_gradient_const_mul_norm {r : ℝ} {u : Metric.sphere (0 : E) 1}
    (v : (ℝ ∙ (u : E))ᗮ) :
    ⟪fderiv ℝ (gradient (fun x : E ↦ r * ‖x‖)) (u : E) (v : E), (v : E)⟫ = r * ‖(v : E)‖ ^ 2 := by
  rw [fderiv_gradient_const_mul_of_contDiffOn contDiffOn_norm_two r (sphere_val_ne_zero u),
    smul_apply, fderiv_gradient_norm_tangential (norm_eq_of_mem_sphere u)
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2),
    real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- Every closed ball of strictly positive radius in a finite-dimensional real inner product space
is `C²_+`. -/
theorem IsC2Plus.closedBall [FiniteDimensional ℝ E] (x₀ : E) {r : ℝ} (hr : 0 < r) :
    (ConvexBody.closedBall x₀ _ hr.le).IsC2Plus := by
  rw [isC2Plus_iff, innerSupportFun_closedBall_eq x₀ hr.le]
  have hlin : ContDiffOn ℝ 2 (fun x : E ↦ ⟪x₀, x⟫) ({0}ᶜ : Set E) :=
    (InnerProductSpace.toDual ℝ E x₀).contDiff.contDiffOn
  have hrnorm : ContDiffOn ℝ 2 (fun x : E ↦ r * ‖x‖) ({0}ᶜ : Set E) :=
    contDiffOn_const.mul contDiffOn_norm_two
  refine ⟨hlin.add hrnorm, fun u v hv ↦ ?_⟩
  rw [fderiv_gradient_add_of_contDiffOn hlin hrnorm (sphere_val_ne_zero u),
    fderiv_gradient_inner_left, zero_add, inner_fderiv_gradient_const_mul_norm v]
  exact mul_pos hr (pow_pos (norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr hv)) 2)

/-- The Minkowski sum of two `C²_+` convex bodies is `C²_+`. -/
theorem IsC2Plus.add {K L : ConvexBody E} (hK : K.IsC2Plus) (hL : L.IsC2Plus) :
    (K + L).IsC2Plus := by
  rw [isC2Plus_iff, innerSupportFun_add_eq]; refine ⟨hK.1.add hL.1, fun u v hv ↦ ?_⟩
  rw [fderiv_gradient_add_of_contDiffOn hK.1 hL.1 (sphere_val_ne_zero u), add_apply, inner_add_left]
  exact add_pos (hK.2 u v hv) (hL.2 u v hv)

/-- A positive scalar multiple of a `C²_+` convex body is `C²_+`. -/
theorem IsC2Plus.smul {K : ConvexBody E} (hK : K.IsC2Plus) {c : ℝ} (hc : 0 < c) :
    (c • K).IsC2Plus := by
  rw [isC2Plus_iff, innerSupportFun_smul_pos_eq hc.le]
  refine ⟨contDiffOn_const.mul hK.1, fun u v hv ↦ ?_⟩
  rw [fderiv_gradient_const_mul_of_contDiffOn hK.1 c (sphere_val_ne_zero u), smul_apply,
    real_inner_smul_left]
  exact mul_pos hc (hK.2 u v hv)

/-- Any translate of a `C²_+` convex body is `C²_+`. -/
theorem IsC2Plus.vadd {K : ConvexBody E} (hK : K.IsC2Plus) (w : E) : (w +ᵥ K).IsC2Plus := by
  rw [isC2Plus_iff, show (w +ᵥ K).innerSupportFun = fun x ↦ ⟪w, x⟫ + K.innerSupportFun x from
    funext fun x ↦ innerSupportFun_vadd w K x]
  have hlin : ContDiffOn ℝ 2 (fun x : E ↦ ⟪w, x⟫) ({0}ᶜ : Set E) :=
    (InnerProductSpace.toDual ℝ E w).contDiff.contDiffOn
  refine ⟨hlin.add hK.1, fun u v hv ↦ ?_⟩
  rw [fderiv_gradient_add_of_contDiffOn hlin hK.1 (sphere_val_ne_zero u),
    fderiv_gradient_inner_left, zero_add]; exact hK.2 u v hv

/-- The Minkowski sum of any convex body with `C²` support function on `E \ {0}` and a closed ball
of strictly positive radius is `C²_+`. -/
theorem IsC2Plus.add_closedBall_of_contDiffOn [FiniteDimensional ℝ E] {K : ConvexBody E}
    (hK : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set E)) (x₀ : E) {r : ℝ} (hr : 0 < r) :
    (K + ConvexBody.closedBall x₀ _ hr.le).IsC2Plus := by
  rw [isC2Plus_iff, innerSupportFun_add_eq, innerSupportFun_closedBall_eq x₀ hr.le]
  have hlin : ContDiffOn ℝ 2 (fun x : E ↦ ⟪x₀, x⟫) ({0}ᶜ : Set E) :=
    (InnerProductSpace.toDual ℝ E x₀).contDiff.contDiffOn
  have hrnorm : ContDiffOn ℝ 2 (fun x : E ↦ r * ‖x‖) ({0}ᶜ : Set E) :=
    contDiffOn_const.mul contDiffOn_norm_two
  have hball : ContDiffOn ℝ 2 (fun x : E ↦ ⟪x₀, x⟫ + r * ‖x‖) ({0}ᶜ : Set E) := hlin.add hrnorm
  refine ⟨hK.add hball, fun u v hv ↦ ?_⟩
  rw [fderiv_gradient_add_of_contDiffOn hK hball (sphere_val_ne_zero u),
    fderiv_gradient_add_of_contDiffOn hlin hrnorm (sphere_val_ne_zero u),
    fderiv_gradient_inner_left, zero_add, add_apply, inner_add_left,
    inner_fderiv_gradient_const_mul_norm v]
  linarith [inner_fderiv_gradient_nonneg_of_subadd hK
      (fun x _ hc ↦ K.innerSupportFun_smul_of_nonneg x hc) K.innerSupportFun_add_le
      (sphere_val_ne_zero u) (v : E),
    mul_pos hr (pow_pos (norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr hv)) 2)]

/-- **Smooth perturbation of the unit ball**: for any `C²` positively 1-homogeneous function `F`
on `E \ {0}` in a finite-dimensional real inner product space `E`, there exists `δ > 0` such that
for every `t` with `|t| < δ`, `x ↦ ‖x‖ + t * F x` is the inner support function of a `C²_+`
convex body. -/
theorem exists_pos_isC2Plus_norm_add_smul [FiniteDimensional ℝ E] {F : E → ℝ}
    (hF_diff : ContDiffOn ℝ 2 F ({0}ᶜ : Set E))
    (hF_hom : ∀ x (c : ℝ), 0 ≤ c → F (c • x) = c * F x) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      ∃ K : ConvexBody E, K.IsC2Plus ∧ K.innerSupportFun = fun x ↦ ‖x‖ + t * F x := by
  have hS_sub : Metric.sphere (0 : E) 1 ⊆ ({0}ᶜ : Set E) := fun u hu ↦ sphere_val_ne_zero ⟨u, hu⟩
  obtain ⟨C₁, hC₁⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn
    (hF_diff.continuousOn.mono hS_sub)
  obtain ⟨C₂, hC₂⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn
    ((continuousOn_fderiv_gradient_of_contDiffOn hF_diff).mono hS_sub)
  set M₁ := max C₁ 0; set M₂ := max C₂ 0
  have hM₁ : 0 ≤ M₁ := le_max_right _ _; have hM₂ : 0 ≤ M₂ := le_max_right _ _
  refine ⟨1 / (M₁ + M₂ + 1), by positivity, fun t ht ↦ ?_⟩
  have hlt : |t| * (M₁ + M₂ + 1) < 1 := (lt_div_iff₀ (by positivity)).mp ht
  have htM₁ : |t| * M₁ < 1 := by nlinarith [abs_nonneg t]
  have htM₂ : |t| * M₂ < 1 := by nlinarith [abs_nonneg t]
  let h : E → ℝ := fun x ↦ ‖x‖ + t * F x
  have htF_diff : ContDiffOn ℝ 2 (fun x : E ↦ t * F x) ({0}ᶜ : Set E) :=
    contDiffOn_const.mul hF_diff
  have hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E) := contDiffOn_norm_two.add htF_diff
  have hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x := fun x c hc ↦ by
    simp only [h, hF_hom x c hc, norm_smul, Real.norm_of_nonneg hc]; ring
  have hhess_lb (u : Metric.sphere (0 : E) 1) (v : (ℝ ∙ (u : E))ᗮ) :
      (1 - |t| * M₂) * ‖(v : E)‖ ^ 2 ≤ ⟪fderiv ℝ (gradient h) (u : E) (v : E), (v : E)⟫ := by
    rw [fderiv_gradient_add_of_contDiffOn contDiffOn_norm_two htF_diff (sphere_val_ne_zero u),
      fderiv_gradient_const_mul_of_contDiffOn hF_diff t (sphere_val_ne_zero u), add_apply,
      smul_apply, fderiv_gradient_norm_tangential (norm_eq_of_mem_sphere u)
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2),
      inner_add_left, real_inner_self_eq_norm_sq, real_inner_smul_left]
    have hF_op : |⟪fderiv ℝ (gradient F) (u : E) (v : E), (v : E)⟫| ≤ M₂ * ‖(v : E)‖ ^ 2 := by
      have h1 := (abs_real_inner_le_norm (fderiv ℝ (gradient F) (u : E) (v : E)) (v : E)).trans
        (mul_le_mul_of_nonneg_right ((fderiv ℝ (gradient F) (u : E)).le_opNorm _) (norm_nonneg _))
      have h2 : ‖fderiv ℝ (gradient F) (u : E)‖ * ‖(v : E)‖ ^ 2 ≤ M₂ * ‖(v : E)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right ((hC₂ u.1 u.2).trans (le_max_left C₂ 0)) (sq_nonneg _)
      nlinarith
    have hprod : |t * ⟪fderiv ℝ (gradient F) (u : E) (v : E), (v : E)⟫| ≤
        (|t| * M₂) * ‖(v : E)‖ ^ 2 := by rw [abs_mul]; nlinarith [abs_nonneg t]
    linarith [(abs_le.mp hprod).1]
  have hwidth (u : Metric.sphere (0 : E) 1) : 0 ≤ h (u : E) + h (-(u : E)) := by
    have hpos_dir (w : E) (hw : w ∈ Metric.sphere (0 : E) 1) : 0 ≤ h w := by
      have htF : |t * F w| ≤ |t| * M₁ := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _ ▸ hC₁ w hw).trans (le_max_left C₁ 0))
          (abs_nonneg t)
      dsimp only [h]; rw [mem_sphere_zero_iff_norm.mp hw]; linarith [(abs_le.mp htF).1]
    exact add_nonneg (hpos_dir u.1 u.2)
      (hpos_dir (-u.1) (by rw [mem_sphere_zero_iff_norm, norm_neg]; exact norm_eq_of_mem_sphere u))
  have hh_sub := subadd_of_tangentialHessian_nonneg_of_width_nonneg hh_diff hh_hom
    (fun u v ↦ le_trans (mul_nonneg (by linarith) (sq_nonneg _)) (hhess_lb u v)) hwidth
  refine ⟨ofInnerSupportFun h hh_hom hh_sub, ?_, innerSupportFun_ofInnerSupportFun h hh_hom hh_sub⟩
  rw [isC2Plus_iff, innerSupportFun_ofInnerSupportFun]
  exact ⟨hh_diff, fun u v hv ↦ lt_of_lt_of_le
    (mul_pos (by linarith) (pow_pos (norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr hv)) 2))
    (hhess_lb u v)⟩

/-- **Difference of `C²_+` support functions**: every `C²` positively 1-homogeneous function `F`
on `E \ {0}` in a finite-dimensional real inner product space `E` is the difference of the inner
support functions of two `C²_+` convex bodies (with the second a ball centered at `0`). -/
theorem exists_isC2Plus_sub_eq [FiniteDimensional ℝ E] {F : E → ℝ}
    (hF_diff : ContDiffOn ℝ 2 F ({0}ᶜ : Set E))
    (hF_hom : ∀ x (c : ℝ), 0 ≤ c → F (c • x) = c * F x) :
    ∃ K L : ConvexBody E, K.IsC2Plus ∧ L.IsC2Plus ∧
      ∀ x : E, F x = K.innerSupportFun x - L.innerSupportFun x := by
  obtain ⟨δ, hδ, hpert⟩ := exists_pos_isC2Plus_norm_add_smul hF_diff hF_hom
  set t : ℝ := δ / 2; have ht_pos : 0 < t := half_pos hδ
  obtain ⟨K₀, hK₀, hK₀_eq⟩ := hpert t (by rw [abs_of_pos ht_pos]; simp only [t]; linarith)
  set c : ℝ := t⁻¹; have hc_pos : 0 < c := inv_pos.mpr ht_pos
  refine ⟨c • K₀, closedBall (0 : E) _ hc_pos.le, hK₀.smul hc_pos, IsC2Plus.closedBall 0 hc_pos,
    fun x ↦ ?_⟩
  rw [innerSupportFun_smul_pos_eq hc_pos.le, hK₀_eq,
    innerSupportFun_closedBall_eq (0 : E) hc_pos.le]
  simp only [inner_zero_left, zero_add, c]; field_simp [ht_pos.ne']; ring

end C2Plus

/-! ### Section 6: Non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Positive witness: the closed unit disk `closedBall 0 1` in `EuclideanSpace ℝ (Fin 2)` is
`C²_+`. -/
theorem isC2Plus_closedBall_zero_one_fin_two :
    (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one).IsC2Plus :=
  IsC2Plus.closedBall 0 zero_lt_one

/-- Negative witness: the singleton body `{0}` in `EuclideanSpace ℝ (Fin 2)` is not `C²_+`. -/
theorem not_isC2Plus_zero_fin_two :
    ¬ (0 : ConvexBody (EuclideanSpace ℝ (Fin 2))).IsC2Plus := by
  intro hK
  let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp [PiLp.norm_single])⟩
  let v : (ℝ ∙ (u : EuclideanSpace ℝ (Fin 2)))ᗮ :=
    ⟨EuclideanSpace.single 1 1, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (by simp [u, EuclideanSpace.inner_single_left])⟩
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) (congrArg Subtype.val h0)
    simp [v] at h1
  have hpos := hK.2 u v hv_ne
  rw [show (0 : ConvexBody (EuclideanSpace ℝ (Fin 2))).innerSupportFun = 0 from by
      ext x; rw [innerSupportFun_eq_supportFun_toDual, supportFun_zero]; rfl,
    show gradient (0 : EuclideanSpace ℝ (Fin 2) → ℝ) = 0 from funext fun _ ↦ by simp [gradient]]
    at hpos
  simp at hpos

end Witnesses

end ConvexBody
