module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Covering.Criterion
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Cauchy
import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import TauCeti.Geometry.Manifold.IntegralCurve.Regularity
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity

/-!
# Eikonal Gradient Descent, 2D Ricci–Scalar Identity, and Complete Local Isometries

This module develops reusable Riemannian geometry results on canonical Mathlib and TauCeti
manifold types:

1. **Eikonal gradient descent on complete Riemannian manifolds**: If `u : M → ℝ` is a smooth
   nonnegative function on a complete Riemannian manifold satisfying the degenerate eikonal
   equation `‖∇u‖² = 4 u`, then from every point `p` with `u p > 0`, the negative gradient
   flow of `r = √u` on `{u > 0}` defines a smooth unit-speed curve `γ` on `[0, √(u p))`
   in `{u > 0}` of exact length `t` on `[0, t]` along which `√(u (γ t)) = √(u p) - t`,
   converging as `t → √(u p)⁻` to a zero `q` of `u`. In particular, on any nonempty complete
   Riemannian manifold, `u` must attain `0`.
2. **Two-dimensional Ricci and sectional curvature identities**: On a smooth Riemannian manifold
   of dimension `2`, the Ricci tensor is proportional to the metric with factor `R / 2`, where
   `R` is the scalar curvature, and the sectional curvature of any orthonormal tangent frame
   equals `R / 2`.
3. **Surjectivity of local Riemannian isometries from complete manifolds**: Re-exported from
   `TauCeti.Geometry.Manifold.Riemannian.Covering.Criterion`
   (`TauCeti.IsLocalRiemannianIsometry.surjective_of_completeSpace`), together with concrete
   positive and negative sharpness witnesses on `ℝ`.

## Main declarations

* `TauCeti.Manifold.exists_unitSpeed_curve_tendsto_zero_of_norm_sq_mgradient_eq_four_mul`:
  eikonal gradient descent curve starting at `p` with `u p > 0`, reaching a zero of `u` in
  exact distance `√(u p)`.
* `TauCeti.Manifold.exists_eq_zero_of_norm_sq_mgradient_eq_four_mul`: every smooth nonnegative
  solution of `‖∇u‖² = 4 u` on a nonempty complete Riemannian manifold has a zero.
* `CovariantDerivative.ricciTensor_eq_half_scalarCurvature_mul_inner_of_finrank_two`: on a
  `2`-dimensional smooth Riemannian manifold, `Ric = (R / 2) g`.
* `CovariantDerivative.sectionalCurvature_eq_half_scalarCurvature_of_finrank_two`: on a
  `2`-dimensional smooth Riemannian manifold, `K(e₁, e₂) = R / 2` for any orthonormal pair.
* `TauCeti.IsLocalRiemannianIsometry.isLocalRiemannianIsometry_id_real_and_surjective`,
  `TauCeti.IsLocalRiemannianIsometry.isLocalRiemannianIsometry_Ioi_val_and_not_surjective`:
  positive and sharpness witnesses for
  `TauCeti.IsLocalRiemannianIsometry.surjective_of_completeSpace`.
-/

public section

open Bundle Filter Manifold Set TopologicalSpace
open scoped ContDiff Manifold NNReal TauCeti Topology

noncomputable section

/-! ### Section 1: Eikonal gradient descent on complete Riemannian manifolds -/

namespace TauCeti.Manifold

section EikonalDescent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- On an open submanifold `Ω ⊆ M`, the restricted metric's gradient of `r ∘ Subtype.val`
has the same norm as the ambient gradient of `r`, and for `r = √u` with `‖∇u‖² = 4 u` on
`Ω = {u > 0}`, the gradient has unit norm everywhere on `Ω`. -/
private theorem norm_mgradient_sqrt_eq_one
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (heik : ∀ x, ‖mgradient I u x‖ ^ 2 = 4 * u x)
    (Ω : Opens M) (hΩ : ∀ y : Ω, 0 < u y.1) (y : Ω) :
    ‖mgradient I (fun z : Ω ↦ Real.sqrt (u z.1)) y‖ = 1 := by
  have hval : ContMDiff I I ∞ (Subtype.val : Ω → M) := contMDiff_subtype_val
  have huΩ : MDifferentiableAt I 𝓘(ℝ) (u ∘ (Subtype.val : Ω → M)) y :=
    (hu.comp hval).mdifferentiableAt (by simp)
  have hpos : 0 < u y.1 := hΩ y
  have hsqrt_deriv : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (u y.1))) (u y.1) := by
    simpa [one_div] using Real.hasDerivAt_sqrt hpos.ne'
  have hgrad_sqrt :
      mgradient I (fun z : Ω ↦ Real.sqrt (u z.1)) y =
        (1 / (2 * Real.sqrt (u y.1))) • mgradient I (u ∘ (Subtype.val : Ω → M)) y :=
    mgradient_comp_hasDerivAt (f := u ∘ (Subtype.val : Ω → M)) hsqrt_deriv huΩ
  have hnorm_uΩ :
      ‖mgradient I (u ∘ (Subtype.val : Ω → M)) y‖ = ‖mgradient I u y.1‖ := by
    have hinner : ∀ v : TangentSpace I y,
        inner ℝ
          (tangentSpaceOpenEquiv (I := I) y (mgradient I (u ∘ (Subtype.val : Ω → M)) y))
          (tangentSpaceOpenEquiv (I := I) y v) =
        inner ℝ (mgradient I u y.1) (tangentSpaceOpenEquiv (I := I) y v) := by
      intro v
      have h1 : inner ℝ (mgradient I (u ∘ (Subtype.val : Ω → M)) y) v =
          inner ℝ (mgradient I u y.1) (mfderiv I I (Subtype.val : Ω → M) y v) :=
        inner_mgradient_comp (hu.mdifferentiableAt (by simp))
          (hval.mdifferentiableAt (by simp)) v
      rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at h1
      rw [← h1, inner_tangentSpace_open]
      rfl
    have heq : tangentSpaceOpenEquiv (I := I) y (mgradient I (u ∘ (Subtype.val : Ω → M)) y) =
        mgradient I u y.1 := by
      apply ext_inner_right ℝ
      intro w
      obtain ⟨v, rfl⟩ := (tangentSpaceOpenEquiv (I := I) y).surjective w
      exact hinner v
    rw [norm_tangentSpace_open, heq]
  have hsq_pos : 0 < Real.sqrt (u y.1) := Real.sqrt_pos.mpr hpos
  have hnorm_u : ‖mgradient I u y.1‖ = 2 * Real.sqrt (u y.1) := by
    have hsq : ‖mgradient I u y.1‖ ^ 2 = (2 * Real.sqrt (u y.1)) ^ 2 := by
      rw [heik y.1, mul_pow, Real.sq_sqrt hpos.le]
      ring
    nlinarith [norm_nonneg (mgradient I u y.1), hsq_pos]
  rw [hgrad_sqrt, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hnorm_uΩ, hnorm_u]
  field_simp

omit [FiniteDimensional ℝ E] in
/-- A smooth unit-norm vector field on an open submanifold `Ω ⊆ M` produces smooth, unit-speed
integral curves in the ambient manifold `M`. -/
private theorem contMDiffOn_and_unitSpeed_val_comp_integralCurve
    [I.Boundaryless] {Ω : Opens M} {V : (y : Ω) → TangentSpace I y}
    (hV_smooth : ContMDiff I I.tangent ∞ (fun y : Ω ↦ (⟨y, V y⟩ : TangentBundle I Ω)))
    (hV_norm : ∀ y : Ω, ‖V y‖ = 1) {σ : ℝ → Ω} {J : Set ℝ}
    (hJ_open : IsOpen J) (hσ_ic : IsMIntegralCurveOn σ V J) :
    ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (Subtype.val ∘ σ) J ∧
      ∀ t ∈ J, ‖curveVelocity I (Subtype.val ∘ σ) t‖ = 1 := by
  have hσ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ σ J := by
    rw [contMDiffOn_infty]
    intro n
    let _ : IsManifold I (n + 1 : ℕ) Ω := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
    have h := contMDiffOn_succ_of_isMIntegralCurveOn n hJ_open.uniqueDiffOn hσ_ic
      (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
      (fun t _ ↦ (hV_smooth.of_le (by exact_mod_cast le_top)).contMDiffAt)
    exact h.of_le (by exact_mod_cast Nat.le_succ n)
  refine ⟨contMDiff_subtype_val.comp_contMDiffOn hσ_smooth, fun t ht ↦ ?_⟩
  have hσt : IsMIntegralCurveAt σ V t := hσ_ic.isMIntegralCurveAt (hJ_open.mem_nhds ht)
  have hσ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I σ t := hσt.hasMFDerivAt.mdifferentiableAt
  have hval_md : MDifferentiableAt I I (Subtype.val : Ω → M) (σ t) :=
    (contMDiff_subtype_val (n := (1 : ℕ∞ω)) (σ t)).mdifferentiableAt one_ne_zero
  have hvel : curveVelocity I (Subtype.val ∘ σ) t =
      tangentSpaceOpenEquiv (I := I) (σ t) (curveVelocity I σ t) := by
    rw [curveVelocity_apply, curveVelocity_apply,
      (hval_md.hasMFDerivAt.comp t hσ_md.hasMFDerivAt).mfderiv, mfderiv_subtype_val]
    rfl
  have hσ_vel : curveVelocity I σ t = V (σ t) := by
    rw [curveVelocity_apply, hσt.hasMFDerivAt.mfderiv]
    exact one_smul ℝ (V (σ t))
  rw [hvel, hσ_vel, ← norm_tangentSpace_open]
  exact hV_norm (σ t)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A smooth unit-speed curve defined on an open set containing `[0, τ)` in a complete Riemannian
manifold is `1`-Lipschitz on `[0, τ)` and therefore converges as `t → τ⁻`. -/
private theorem exists_tendsto_nhdsLT_of_norm_curveVelocity_eq_one
    [CompleteSpace M] [IsRiemannianManifold I M] {γ : ℝ → M} {J : Set ℝ} {τ : ℝ}
    (hJ_open : IsOpen J) (hτ_pos : 0 < τ) (hIco_sub : Ico 0 τ ⊆ J)
    (hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J)
    (hγ_speed : ∀ t ∈ J, ‖curveVelocity I γ t‖ = 1) :
    ∃ q : M, Tendsto γ (𝓝[<] τ) (𝓝 q) := by
  have hγ_lip : LipschitzOnWith 1 γ (Ico 0 τ) :=
    IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le (E := E) (H := H) (I := I)
      ordConnected_Ico
      (fun t ht ↦ (hγ_smooth.of_le (by simp)).contMDiffAt (hJ_open.mem_nhds (hIco_sub ht)))
      (fun t ht ↦ by simp [hγ_speed t (hIco_sub ht)])
  have hIco_mem : Ico 0 τ ∈ 𝓝[<] τ := Ico_mem_nhdsLT hτ_pos
  have hcauchy_id : Cauchy (𝓝[<] τ) :=
    (cauchy_nhds (a := τ)).mono' inferInstance nhdsWithin_le_nhds
  have hcauchy_γ : Cauchy (map γ (𝓝[<] τ)) := by
    have hne : (𝓝[<] τ).NeBot := inferInstance
    rw [Metric.cauchy_iff] at hcauchy_id ⊢
    refine ⟨hne.map γ, fun ε hε ↦ ?_⟩
    obtain ⟨t, ht, htdiam⟩ := hcauchy_id.2 (ε / 2) (half_pos hε)
    refine ⟨γ '' (t ∩ Ico 0 τ), image_mem_map (inter_mem ht hIco_mem), ?_⟩
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    have hdist : dist (γ s₁) (γ s₂) ≤ dist s₁ s₂ := by
      simpa using hγ_lip.dist_le_mul s₁ hs₁.2 s₂ hs₂.2
    exact hdist.trans_lt ((htdiam s₁ hs₁.1 s₂ hs₂.1).trans (half_lt_self hε))
  exact CompleteSpace.complete hcauchy_γ

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Along a curve with unit speed on `[0, τ)`, the Riemannian path length on `[0, t]` equals
`ENNReal.ofReal t`. -/
private theorem pathELength_eq_ofReal_of_norm_curveVelocity_eq_one
    {γ : ℝ → M} {J : Set ℝ} {τ t : ℝ} (hIco_sub : Ico 0 τ ⊆ J)
    (hγ_speed : ∀ s ∈ J, ‖curveVelocity I γ s‖ = 1) (ht : t ∈ Ico 0 τ) :
    pathELength I γ 0 t = ENNReal.ofReal t := by
  rw [pathELength_eq_lintegral_mfderiv_Ioo]
  have hcongr : EqOn (fun s ↦ ‖mfderiv 𝓘(ℝ, ℝ) I γ s 1‖ₑ)
      (fun _ ↦ (1 : ENNReal)) (Ioo 0 t) := by
    intro s hs
    have hsJ : s ∈ J := hIco_sub ⟨hs.1.le, hs.2.trans ht.2⟩
    have hsp := hγ_speed s hsJ
    change ‖mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)‖ₑ = 1
    rw [← curveVelocity_apply, ← ofReal_norm, hsp, ENNReal.ofReal_one]
  rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo hcongr,
    MeasureTheory.setLIntegral_const, one_mul, Real.volume_Ioo, sub_zero]

variable [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Eikonal gradient descent on a complete Riemannian manifold.**
Let `u : M → ℝ` be a smooth function on a complete Riemannian manifold satisfying
`‖∇u‖² = 4 u` (which implies `0 ≤ u`), and let `p ∈ M` satisfy `0 < u p`. Then
there exist `q : M` with `u q = 0` and a smooth unit-speed curve `γ` on `[0, √(u p))` starting
at `p` along which `u (γ t) > 0`, `√(u (γ t)) = √(u p) - t`,
`pathELength I γ 0 t = ENNReal.ofReal t`, and `γ t → q` as `t → √(u p)⁻`. -/
theorem exists_unitSpeed_curve_tendsto_zero_of_norm_sq_mgradient_eq_four_mul
    [CompleteSpace M] {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (heik : ∀ x, ‖mgradient I u x‖ ^ 2 = 4 * u x)
    {p : M} (hp : 0 < u p) :
    ∃ (q : M) (γ : ℝ → M),
      u q = 0 ∧
      γ 0 = p ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Ico 0 (Real.sqrt (u p))) ∧
      (∀ t ∈ Ico 0 (Real.sqrt (u p)), 0 < u (γ t)) ∧
      (∀ t ∈ Ico 0 (Real.sqrt (u p)), Real.sqrt (u (γ t)) = Real.sqrt (u p) - t) ∧
      (∀ t ∈ Ico 0 (Real.sqrt (u p)), ‖curveVelocity I γ t‖ = 1) ∧
      (∀ t ∈ Ico 0 (Real.sqrt (u p)), pathELength I γ 0 t = ENNReal.ofReal t) ∧
      Tendsto γ (𝓝[<] Real.sqrt (u p)) (𝓝 q) := by
  let Ω : Opens M := ⟨{x | 0 < u x}, isOpen_lt continuous_const hu.continuous⟩
  let r : Ω → ℝ := fun y ↦ Real.sqrt (u y.1)
  have hΩ_pos : ∀ y : Ω, 0 < u y.1 := fun y ↦ y.2
  have hr_smooth : ContMDiff I 𝓘(ℝ) ∞ r := by
    intro y
    have hsqrt : ContDiffAt ℝ ∞ Real.sqrt (u y.1) :=
      (Real.contDiffAt_sqrt (hΩ_pos y).ne').of_le le_top
    exact hsqrt.contMDiffAt.comp y ((hu.comp contMDiff_subtype_val) y)
  have hr_norm : ∀ y : Ω, ‖mgradient I r y‖ = 1 :=
    fun y ↦ norm_mgradient_sqrt_eq_one hu heik Ω hΩ_pos y
  let V : (y : Ω) → TangentSpace I y := fun y ↦ -mgradient I r y
  have hV_smooth :
      ContMDiff I I.tangent ∞ (fun y : Ω ↦ (⟨y, V y⟩ : TangentBundle I Ω)) := by
    have : IsManifold I ((∞ : WithTop ℕ∞) + 1) Ω := by
      simpa using (inferInstance : IsManifold I ∞ Ω)
    exact contMDiff_neg_mgradient (n := ∞) (by simpa using hr_smooth)
  have hV_one : ContMDiff I I.tangent 1 (fun y : Ω ↦ (⟨y, V y⟩ : TangentBundle I Ω)) :=
    hV_smooth.of_le (by simp)
  let p₀ : Ω := ⟨p, hp⟩
  let σ : ℝ → Ω := maximalIntegralCurve V p₀
  let J : Set ℝ := maximalIntegralCurveInterval V p₀
  have h0J : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval hV_one.contMDiffAt
  have hJ_open : IsOpen J := isOpen_maximalIntegralCurveInterval
  have hJ_conn : IsPreconnected J := isPreconnected_maximalIntegralCurveInterval
  have hσ_ic : IsMIntegralCurveOn σ V J := isMIntegralCurveOn_maximalIntegralCurve hV_one
  have hσ0 : σ 0 = p₀ := maximalIntegralCurve_zero
  -- Along `σ` on `J`, `(r ∘ σ)' = -1`, so `r (σ t) = √(u p) - t`.
  have hr_deriv : ∀ t ∈ J, HasDerivAt (r ∘ σ) (-1) t := by
    intro t ht
    have hσt : IsMIntegralCurveAt σ V t := hσ_ic.isMIntegralCurveAt (hJ_open.mem_nhds ht)
    have hcomp := hasDerivAt_comp_curve (hr_smooth.mdifferentiableAt (by simp)) hσt.hasMFDerivAt
    have hval : mvfderiv I r (σ t) (V (σ t)) = -1 := by
      change mvfderiv I r (σ t) (-mgradient I r (σ t)) = -1
      rw [map_neg, mvfderiv_apply_mgradient, real_inner_self_eq_norm_sq, hr_norm (σ t), one_pow]
    rwa [hval] at hcomp
  have hr_eq : ∀ t ∈ J, r (σ t) = Real.sqrt (u p) - t := by
    intro t ht
    have hd : ∀ s ∈ J, HasDerivWithinAt (fun s ↦ r (σ s) + s) 0 J s := by
      intro s hs
      have h1 := (hr_deriv s hs).add (hasDerivAt_id s)
      rw [neg_add_cancel] at h1
      exact h1.hasDerivWithinAt
    have hconv : Convex ℝ J := Real.convex_iff_isPreconnected.2 hJ_conn
    have hconst := hconv.is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hd s hs).differentiableWithinAt)
      (fun s hs ↦ by
        have := (hd s hs).hasFDerivWithinAt.fderivWithin (hJ_open.uniqueDiffOn s hs)
        simpa using this)
      h0J ht
    have h0val : r (σ 0) + 0 = Real.sqrt (u p) := by simp [r, hσ0, p₀]
    linarith
  -- Every `t ∈ J` satisfies `t < √(u p)`, so `J` is bounded above by `√(u p)`.
  have hJ_lt : ∀ t ∈ J, t < Real.sqrt (u p) := by
    intro t ht
    have hpos : 0 < r (σ t) := Real.sqrt_pos.mpr (σ t).2
    linarith [hr_eq t ht]
  have hJ_bdd : BddAbove J := ⟨Real.sqrt (u p), fun t ht ↦ (hJ_lt t ht).le⟩
  set τ : ℝ := sSup J
  have hτ_lub : IsLUB J τ := isLUB_csSup ⟨0, h0J⟩ hJ_bdd
  have hτ_le : τ ≤ Real.sqrt (u p) := csSup_le ⟨0, h0J⟩ fun t ht ↦ (hJ_lt t ht).le
  obtain ⟨a, ha, hτ_pos, ha_sub⟩ :=
    exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB hτ_lub
  have hIco_sub : Ico 0 τ ⊆ J := fun t ht ↦ ha_sub ⟨ha.trans_le ht.1, ht.2⟩
  -- Define `γ := Subtype.val ∘ σ : ℝ → M`, obtain smoothness, unit speed, and Cauchy limit `q`.
  let γ : ℝ → M := Subtype.val ∘ σ
  obtain ⟨hγ_smooth_J, hγ_speed⟩ := contMDiffOn_and_unitSpeed_val_comp_integralCurve
    hV_smooth (fun y ↦ by simpa [V, norm_neg] using hr_norm y) hJ_open hσ_ic
  obtain ⟨q, hq_tendsto⟩ := exists_tendsto_nhdsLT_of_norm_curveVelocity_eq_one
    hJ_open hτ_pos hIco_sub hγ_smooth_J hγ_speed
  -- Continuity of `u` gives `u q = (√(u p) - τ)^2`.
  have hu_tendsto : Tendsto (u ∘ γ) (𝓝[<] τ) (𝓝 (u q)) :=
    (hu.continuous.tendsto q).comp hq_tendsto
  have hu_formula : Tendsto (u ∘ γ) (𝓝[<] τ) (𝓝 ((Real.sqrt (u p) - τ) ^ 2)) := by
    have hlim : Tendsto (fun t : ℝ ↦ (Real.sqrt (u p) - t) ^ 2) (𝓝[<] τ)
        (𝓝 ((Real.sqrt (u p) - τ) ^ 2)) :=
      ((continuous_const.sub continuous_id).pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [Ico_mem_nhdsLT hτ_pos] with t ht
    have hrt := hr_eq t (hIco_sub ht)
    have hut : 0 ≤ u (γ t) := (σ t).2.le
    change (Real.sqrt (u p) - t) ^ 2 = u (σ t).1
    rw [← hrt]
    exact Real.sq_sqrt hut
  have huq_eq : u q = (Real.sqrt (u p) - τ) ^ 2 := tendsto_nhds_unique hu_tendsto hu_formula
  -- If `τ < √(u p)`, then `q ∈ Ω`, giving a cluster point of `σ` at `τ⁻`, contradiction!
  have hτ_eq : τ = Real.sqrt (u p) := by
    by_contra hne
    have hlt : τ < Real.sqrt (u p) := lt_of_le_of_ne hτ_le hne
    have hqΩ : 0 < u q := by
      rw [huq_eq]
      exact sq_pos_of_pos (sub_pos.mpr hlt)
    have hσ_tendsto : Tendsto σ (𝓝[<] τ) (𝓝 (⟨q, hqΩ⟩ : Ω)) :=
      tendsto_subtype_rng.mpr hq_tendsto
    exact not_mapClusterPt_nhdsLT_maximalIntegralCurve hV_one hτ_lub ⟨q, hqΩ⟩
      hσ_tendsto.mapClusterPt
  have huq_zero : u q = 0 := by rw [huq_eq, hτ_eq, sub_self, zero_pow two_ne_zero]
  rw [hτ_eq] at hIco_sub hq_tendsto
  exact ⟨q, γ, huq_zero, congrArg Subtype.val hσ0, hγ_smooth_J.mono hIco_sub,
    fun t ht ↦ (σ t).2, fun t ht ↦ hr_eq t (hIco_sub ht),
    fun t ht ↦ hγ_speed t (hIco_sub ht),
    fun t ht ↦ pathELength_eq_ofReal_of_norm_curveVelocity_eq_one hIco_sub hγ_speed ht,
    hq_tendsto⟩

/-- On a nonempty complete Riemannian manifold, every smooth solution of `‖∇u‖² = 4 u`
attains the value `0`. -/
theorem exists_eq_zero_of_norm_sq_mgradient_eq_four_mul
    [CompleteSpace M] [Nonempty M] {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (heik : ∀ x, ‖mgradient I u x‖ ^ 2 = 4 * u x) :
    ∃ q : M, u q = 0 := by
  obtain ⟨p⟩ := ‹Nonempty M›
  have hp_nonneg : 0 ≤ u p := by nlinarith [sq_nonneg ‖mgradient I u p‖, heik p]
  rcases eq_or_lt_of_le hp_nonneg with hp0 | hp_pos
  · exact ⟨p, hp0.symm⟩
  · obtain ⟨q, _, hq, _⟩ :=
      exists_unitSpeed_curve_tendsto_zero_of_norm_sq_mgradient_eq_four_mul hu heik hp_pos
    exact ⟨q, hq⟩

end EikonalDescent

end TauCeti.Manifold

/-! ### Section 2: Two-dimensional Ricci–Gaussian curvature identity -/

namespace CovariantDerivative

section TwoDimCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Helper: on a `2`-dimensional smooth Riemannian manifold, given an orthonormal basis `b`
indexed by `Fin 2` of `T_x M`, the scalar curvature equals `2 * Rm(b 0, b 1, b 1, b 0)`. -/
private theorem scalarCurvature_eq_two_mul_riemannCurvatureTensor_fin2
    (x : M) (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x)) :
    (leviCivitaConnection I M).scalarCurvature x =
      2 * (leviCivitaConnection I M).riemannCurvatureTensor x (b 0) (b 1) (b 1) (b 0) := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection I (M := M)
  have h00 : cov.riemannCurvatureTensor x (b 0) (b 0) (b 0) (b 0) = 0 := by
    have h := cov.riemannCurvatureTensor_antisymm_first x (b 0) (b 0) (b 0) (b 0)
    linarith
  have h11 : cov.riemannCurvatureTensor x (b 1) (b 1) (b 1) (b 1) = 0 := by
    have h := cov.riemannCurvatureTensor_antisymm_first x (b 1) (b 1) (b 1) (b 1)
    linarith
  have hswap : cov.riemannCurvatureTensor x (b 1) (b 0) (b 0) (b 1) =
      cov.riemannCurvatureTensor x (b 0) (b 1) (b 1) (b 0) := by
    rw [cov.riemannCurvatureTensor_antisymm_first x (b 1) (b 0) (b 0) (b 1),
      IsMetricCompatible.riemannCurvatureTensor_antisymm_last cov hmc x (b 0) (b 1) (b 0) (b 1),
      neg_neg]
  rw [cov.scalarCurvature_eq_sum_riemannCurvatureTensor x b, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two, h00, h11, hswap]
  ring

/-- Helper: on a `2`-dimensional smooth Riemannian manifold, for an orthonormal basis `b`
indexed by `Fin 2`, `Ric(b i, b j) = (R / 2) * δ_{ij}`. -/
private theorem ricciTensor_basis_fin2
    (x : M) (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x)) (i j : Fin 2) :
    (leviCivitaConnection I M).ricciTensor x (b i) (b j) =
      ((leviCivitaConnection I M).scalarCurvature x / 2) * inner ℝ (b i) (b j) := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection I (M := M)
  have hscal := scalarCurvature_eq_two_mul_riemannCurvatureTensor_fin2 x b
  have hself : ∀ u w z : TangentSpace I x, cov.riemannCurvatureTensor x u u w z = 0 := by
    intro u w z
    have h := cov.riemannCurvatureTensor_antisymm_first x u u w z
    linarith
  have hlast : ∀ u v w : TangentSpace I x, cov.riemannCurvatureTensor x u v w w = 0 := by
    intro u v w
    have h := IsMetricCompatible.riemannCurvatureTensor_antisymm_last cov hmc x u v w w
    linarith
  have hswap : cov.riemannCurvatureTensor x (b 1) (b 0) (b 0) (b 1) =
      cov.riemannCurvatureTensor x (b 0) (b 1) (b 1) (b 0) := by
    rw [cov.riemannCurvatureTensor_antisymm_first x (b 1) (b 0) (b 0) (b 1),
      IsMetricCompatible.riemannCurvatureTensor_antisymm_last cov hmc x (b 0) (b 1) (b 0) (b 1),
      neg_neg]
  have horth00 : inner ℝ (b 0) (b 0) = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow]
  have horth11 : inner ℝ (b 1) (b 1) = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 1, one_pow]
  have horth01 : inner ℝ (b 0) (b 1) = 0 := b.orthonormal.2 (by decide)
  have horth10 : inner ℝ (b 1) (b 0) = 0 := b.orthonormal.2 (by decide)
  change cov.ricciTensor x (b i) (b j) = (cov.scalarCurvature x / 2) * inner ℝ (b i) (b j)
  rw [cov.ricciTensor_eq_sum_riemannCurvatureTensor x b, Fin.sum_univ_two, hscal]
  fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
  · rw [hself, hswap, horth00]; ring
  · rw [hself, hlast, horth01]; ring
  · rw [hlast, hself, horth10]; ring
  · rw [hself, horth11]; ring

/-- **Two-dimensional Ricci–scalar curvature identity.**
On a `2`-dimensional smooth Riemannian manifold, the Ricci tensor is proportional to the
metric with factor half the scalar curvature: `Ric(u, v) = (R / 2) ⟪u, v⟫`. -/
theorem ricciTensor_eq_half_scalarCurvature_mul_inner_of_finrank_two
    (hdim : Module.finrank ℝ E = 2) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u v =
      ((leviCivitaConnection I M).scalarCurvature x / 2) * inner ℝ u v := by
  have hdimT : Module.finrank ℝ (TangentSpace I x) = 2 := by
    change Module.finrank ℝ E = 2
    exact hdim
  let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr hdimT)
  have hu : u = ∑ i : Fin 2, inner ℝ (b i) u • b i := by
    simpa [b.repr_apply_apply] using (b.sum_repr' u).symm
  have hv : v = ∑ j : Fin 2, inner ℝ (b j) v • b j := by
    simpa [b.repr_apply_apply] using (b.sum_repr' v).symm
  conv_lhs => rw [hu, hv]
  conv_rhs => rw [hu, hv]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ricciTensor_basis_fin2 x b j i]
  ring

/-- **Two-dimensional sectional–scalar curvature identity.**
On a `2`-dimensional smooth Riemannian manifold, the sectional curvature of any orthonormal
pair of tangent vectors equals half the scalar curvature. -/
theorem sectionalCurvature_eq_half_scalarCurvature_of_finrank_two
    (hdim : Module.finrank ℝ E = 2) (x : M) (e₁ e₂ : TangentSpace I x)
    (he : Orthonormal ℝ ![e₁, e₂]) :
    (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x e₁ e₂ =
      (leviCivitaConnection I M).scalarCurvature x / 2 := by
  have hdimT : Module.finrank ℝ (TangentSpace I x) = 2 := by
    change Module.finrank ℝ E = 2
    exact hdim
  let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) :=
    OrthonormalBasis.mkOfOrthogonalEqBot he (by
      have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (TangentSpace I x) := by
        simpa using hdimT.symm
      exact Submodule.orthogonal_eq_bot_iff.mpr
        (Submodule.eq_top_of_finrank_eq
          ((finrank_span_eq_card he.linearIndependent).trans hcard)))
  have hb0 : b 0 = e₁ := by simp [b]
  have hb1 : b 1 = e₂ := by simp [b]
  rw [(leviCivitaConnection I M).sectionalCurvature_eq_of_orthonormal
    (isMetricCompatible_leviCivitaConnection I) x e₁ e₂ he,
    scalarCurvature_eq_two_mul_riemannCurvatureTensor_fin2 x b, hb0, hb1,
    riemannCurvatureTensor_apply]
  ring

end TwoDimCurvature

end CovariantDerivative

/-! ### Section 3: Non-vacuity and sharpness witnesses -/

namespace TauCeti.Manifold

/-- Positive witness for eikonal gradient descent on `ℝ`: the smooth nonnegative function
`u(t) = t ^ 2` satisfies `‖∇u(t)‖² = 4 u(t)` everywhere and vanishes at `0`. -/
theorem norm_sq_mgradient_sq_eq_four_mul_real (t : ℝ) :
    let _ : RiemannianBundle (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
      ⟨(riemannianMetricVectorSpace ℝ).toRiemannianMetric⟩
    ‖mgradient 𝓘(ℝ, ℝ) (fun x : ℝ ↦ x ^ 2) t‖ ^ 2 = 4 * t ^ 2 ∧
      (fun x : ℝ ↦ x ^ 2) 0 = 0 := by
  let _ : RiemannianBundle (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
    ⟨(riemannianMetricVectorSpace ℝ).toRiemannianMetric⟩
  refine ⟨?_, by norm_num⟩
  have hnorm : (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ ‖x‖ ^ 2 := by
    funext x
    simp [Real.norm_eq_abs]
  rw [hnorm, norm_mgradient_eq_norm_gradient_of_eq rfl]
  have hgrad : gradient (fun y : ℝ ↦ ‖y‖ ^ 2) t = 2 * t := by
    rw [← mgradient_eq_gradient]
    have h := mgradient_norm_sq_model_space (F := ℝ) t
    change mgradient 𝓘(ℝ, ℝ) (fun y : ℝ ↦ ‖y‖ ^ 2) t = (2 : ℕ) • t at h
    rw [h, nsmul_eq_mul, Nat.cast_ofNat]
  rw [hgrad, Real.norm_eq_abs, sq_abs]
  ring

/-- Negative witness for eikonal gradient descent on `ℝ`: `u(t) = t ^ 2 + 1` is strictly positive
(so has no zero) and fails the eikonal equation at `0`. -/
theorem exists_no_zero_and_not_eikonal_real :
    let _ : RiemannianBundle (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
      ⟨(riemannianMetricVectorSpace ℝ).toRiemannianMetric⟩
    (∀ t : ℝ, (fun x : ℝ ↦ x ^ 2 + 1) t ≠ 0) ∧
      ‖mgradient 𝓘(ℝ, ℝ) (fun x : ℝ ↦ x ^ 2 + 1) 0‖ ^ 2 ≠
        4 * ((0 : ℝ) ^ 2 + 1) := by
  let _ : RiemannianBundle (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
    ⟨(riemannianMetricVectorSpace ℝ).toRiemannianMetric⟩
  refine ⟨fun t ↦ by positivity, ?_⟩
  have hf : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ ↦ x ^ 2) :=
    ((contDiff_id.pow 2).contMDiff (n := (1 : ℕ∞ω))).mdifferentiable one_ne_zero
  have hg : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ ↦ (1 : ℝ)) :=
    (contMDiff_const (n := (1 : ℕ∞ω))).mdifferentiable one_ne_zero
  have hadd : mgradient 𝓘(ℝ, ℝ) (fun x : ℝ ↦ x ^ 2 + 1) =
      mgradient 𝓘(ℝ, ℝ) (fun x : ℝ ↦ x ^ 2) +
        mgradient 𝓘(ℝ, ℝ) (fun _ : ℝ ↦ (1 : ℝ)) :=
    mgradient_add hf hg
  have hnorm : (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ ‖x‖ ^ 2 := by
    funext x
    simp [Real.norm_eq_abs]
  have h0 : mgradient 𝓘(ℝ, ℝ) (fun x : ℝ ↦ x ^ 2 + 1) 0 = 0 := by
    rw [hadd, Pi.add_apply, mgradient_const, Pi.zero_apply, add_zero, hnorm,
      mgradient_norm_sq_model_space]
    exact smul_zero (2 : ℕ)
  rw [h0, norm_zero]
  norm_num

end TauCeti.Manifold

namespace TauCeti.IsLocalRiemannianIsometry

/-- Positive witness for `surjective_of_completeSpace`: the identity map `id : ℝ → ℝ` is a
surjective local Riemannian isometry. -/
theorem isLocalRiemannianIsometry_id_real_and_surjective :
    let _ : RiemannianBundle (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
      ⟨(riemannianMetricVectorSpace ℝ).toRiemannianMetric⟩
    IsLocalRiemannianIsometry 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) ∧
      Function.Surjective (id : ℝ → ℝ) := by
  let _ : RiemannianBundle (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
    ⟨(riemannianMetricVectorSpace ℝ).toRiemannianMetric⟩
  exact ⟨IsLocalRiemannianIsometry.id 𝓘(ℝ, ℝ) ℝ, Function.surjective_id⟩

/-- Sharpness (negative) witness for `surjective_of_completeSpace`: the inclusion of the
incomplete open submanifold `(0, ∞) ⊆ ℝ` into `ℝ` is a local Riemannian isometry that is not
surjective, showing that completeness of the domain cannot be omitted. -/
theorem isLocalRiemannianIsometry_Ioi_val_and_not_surjective :
    let U : Opens ℝ := ⟨Ioi (0 : ℝ), isOpen_Ioi⟩
    let _ : RiemannianBundle (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
      ⟨(riemannianMetricVectorSpace ℝ).toRiemannianMetric⟩
    let _ : RiemannianBundle (fun x : U ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
      ⟨((riemannianMetricVectorSpace ℝ).restrictOpenTangentSpace U).toRiemannianMetric⟩
    IsLocalRiemannianIsometry 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : U → ℝ) ∧
      ¬ Function.Surjective (Subtype.val : U → ℝ) := by
  let U : Opens ℝ := ⟨Ioi (0 : ℝ), isOpen_Ioi⟩
  refine ⟨(riemannianMetricVectorSpace ℝ).isLocalRiemannianIsometry_restrictOpenTangentSpace U,
    fun hsurj ↦ ?_⟩
  obtain ⟨⟨x, hx⟩, hx0⟩ := hsurj 0
  exact absurd hx0 (ne_of_gt hx)

end TauCeti.IsLocalRiemannianIsometry

end
