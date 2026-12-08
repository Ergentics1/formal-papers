module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicci.Basic
public import PaperLib.Geometry.Riemannian.BonnetMyers
public import PaperLib.Geometry.Riemannian.ProductCurvature
public import PaperLib.Geometry.Riemannian.SplitCurvature
public import TauCeti.Geometry.Manifold.Instances.OnePoint.FubiniStudy
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Prod

import TauCeti.Analysis.InnerProductSpace.Sphere.Stereographic
import TauCeti.Geometry.Manifold.Instances.OnePoint.Sphere
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Holomorphic Sectional Curvature, Tsukamoto's Theorem, and Kähler Products

Holomorphic sectional curvature on Riemannian-Hermitian and Kähler manifolds, Tsukamoto's diameter
bound and compactness theorem under positive holomorphic sectional curvature, product Kähler
holomorphic sectional curvature lower bounds (with Titu's finite-sum Cauchy–Schwarz inequality for
weighted Kähler products), the complex-dimension-one Ricci–holomorphic sectional curvature
identity, and `[Nontrivial]` witnesses on `(OnePoint ℂ, 2π ω_FS)` and flat `ℂ`.

## Main declarations
* `TauCeti.holomorphicSectionalCurvature`, `TauCeti.holomorphicSectionalCurvature_eq_div`,
  `TauCeti.linearIndependent_self_apply_J`, `TauCeti.holomorphicSectionalCurvature_apply_J`,
  `TauCeti.le_holomorphicSectionalCurvature_iff`, `TauCeti.holomorphicSectionalCurvature_le_iff`,
  `TauCeti.holomorphicSectionalCurvature_rescale`,
  `TauCeti.holomorphicSectionalCurvature_isLocalRiemannianIsometry`.
* `TauCeti.Manifold.tsukamoto_sub_le_pi_div_sqrt_of_isGeodesicCurveOn`,
  `TauCeti.Manifold.tsukamoto_pathELength_le_ofReal_pi_div_sqrt`,
  `TauCeti.Manifold.tsukamoto_dist_le_pi_div_sqrt`,
  `TauCeti.Manifold.tsukamoto_diam_le_pi_div_sqrt`, `TauCeti.Manifold.tsukamoto_compactSpace`,
  `TauCeti.Manifold.tsukamoto_riemannianEDist_le_pi_div_sqrt_of_isGeodesicallyCompleteAt`,
  `TauCeti.Manifold.tsukamoto_compactSpace_of_isGeodesicallyCompleteAt`.
* `TauCeti.sq_sum_le_mul_sum_div`, `TauCeti.sq_sum_le_sum_div_of_sum_eq_one`,
  `TauCeti.SmoothAlmostComplexStructure.prod`,
  `TauCeti.SmoothAlmostComplexStructure.IsRiemannianHermitian.prod`,
  `TauCeti.SmoothAlmostComplexStructure.IsKahlerStructure.prod`,
  `TauCeti.holomorphicSectionalCurvature_prod_ge_inv_add_inv`,
  `TauCeti.holomorphicSectionalCurvature_prod_ge`.
* `TauCeti.ricciTensor_eq_hsc_mul_inner_of_finrank_eq_two`,
  `TauCeti.le_ricciTensor_of_finrank_eq_two_of_le_hsc`.
* `TauCeti.onePoint_two_pi_fubiniStudy_hsc_eq_two`,
  `TauCeti.exists_onePoint_kahler_hsc_eq_two_witness`,
  `TauCeti.complex_flat_kahler_hsc_eq_zero_and_not_compactSpace`.
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Function Manifold MeasureTheory Metric Module Set
open PaperLib
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti
  TauCeti.ComplexManifold Topology

/-! ### 1. Basic properties of holomorphic sectional curvature -/

namespace TauCeti
section BasicAPI

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- For a Riemannian-Hermitian structure `J`, the sectional curvature of `(v, J_x v)` equals
`⟪R(v, J_x v)(J_x v), v⟫ / ‖v‖ ^ 4`. -/
theorem holomorphicSectionalCurvature_eq_div {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) (v : TangentSpace I x) :
    (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I) x
        v (J x v) =
      ⟪(leviCivitaConnection I M).curvatureTensor x v (J x v) (J x v), v⟫ / ‖v‖ ^ 4 := by
  rw [← holomorphicSectionalCurvature_eq_sectionalCurvature hJ, holomorphicSectionalCurvature_def]

omit [FiniteDimensional ℝ E] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- For a Riemannian-Hermitian structure `J` and `v ≠ 0`, `v` and `J_x v` are `ℝ`-linearly
independent. -/
theorem linearIndependent_self_apply_J {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) {v : TangentSpace I x} (hv : v ≠ 0) :
    LinearIndependent ℝ ![v, J x v] := by
  refine Matrix.det_gram_ne_zero_iff_linearIndependent.mp ?_
  rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    hJ.norm_apply, real_inner_comm (J x v) v, hJ.inner_apply_self, zero_pow two_ne_zero, sub_zero]
  exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))

/-- For a Riemannian-Hermitian structure `J`, `H(x, J_x v) = H(x, v)`. -/
@[simp, grind =]
theorem holomorphicSectionalCurvature_apply_J {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) (v : TangentSpace I x) :
    holomorphicSectionalCurvature J x (J x v) = holomorphicSectionalCurvature J x v :=
  holomorphicSectionalCurvature_apply hJ x v

/-- `H(x, v) ≥ c` (`v ≠ 0`) iff `c * ‖v‖ ^ 4 ≤ ⟪R(v, J_x v)(J_x v), v⟫` for all `v`. -/
theorem le_holomorphicSectionalCurvature_iff (J : SmoothAlmostComplexStructure I M) (x : M)
    (c : ℝ) :
    (∀ v : TangentSpace I x, v ≠ 0 → c ≤ holomorphicSectionalCurvature J x v) ↔
      ∀ v : TangentSpace I x,
        c * ‖v‖ ^ 4 ≤
          ⟪(leviCivitaConnection I M).curvatureTensor x v (J x v) (J x v), v⟫ := by
  refine ⟨fun h v ↦ ?_, fun h v hv ↦ ?_⟩
  · rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hv) 4)).mp
        (by simpa only [holomorphicSectionalCurvature_def] using h v hv)
  · rw [holomorphicSectionalCurvature_def, le_div_iff₀ (pow_pos (norm_pos_iff.mpr hv) 4)]
    exact h v

/-- `H(x, v) ≤ c` (`v ≠ 0`) iff `⟪R(v, J_x v)(J_x v), v⟫ ≤ c * ‖v‖ ^ 4` for all `v`. -/
theorem holomorphicSectionalCurvature_le_iff (J : SmoothAlmostComplexStructure I M) (x : M)
    (c : ℝ) :
    (∀ v : TangentSpace I x, v ≠ 0 → holomorphicSectionalCurvature J x v ≤ c) ↔
      ∀ v : TangentSpace I x,
        ⟪(leviCivitaConnection I M).curvatureTensor x v (J x v) (J x v), v⟫ ≤
          c * ‖v‖ ^ 4 := by
  refine ⟨fun h v ↦ ?_, fun h v hv ↦ ?_⟩
  · rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hv) 4)).mp
        (by simpa only [holomorphicSectionalCurvature_def] using h v hv)
  · rw [holomorphicSectionalCurvature_def, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hv) 4)]
    exact h v
end BasicAPI
section RescaleAndIsometry

/-- **Constant metric rescaling**: scaling `g` by `a > 0` scales `holomorphicSectionalCurvature`
by `a⁻¹`. -/
theorem holomorphicSectionalCurvature_rescale
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (J : SmoothAlmostComplexStructure I M) {a : ℝ} (ha : 0 < a) (x : M) (v : TangentSpace I x) :
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(g.rescale (fun _ ↦ a) contMDiff_const fun _ ↦ ha).toRiemannianMetric⟩;
      holomorphicSectionalCurvature J x v) =
    a⁻¹ *
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
        holomorphicSectionalCurvature J x v) := by
  let ga := g.rescale (fun _ ↦ a) contMDiff_const fun _ ↦ ha
  let bga : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨ga.toRiemannianMetric⟩
  let bg : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have hnum :
      (let _ := bga; ⟪(leviCivitaConnection I M).curvatureTensor x v (J x v) (J x v), v⟫) =
      a * (let _ := bg;
        ⟪(leviCivitaConnection I M).curvatureTensor x v (J x v) (J x v), v⟫) := by
    change ga.inner x _ v = a * g.inner x _ v
    rw [ContMDiffRiemannianMetric.rescale_inner,
      g.curvatureTensor_leviCivitaConnection_rescale_const ha x]
  have hsq : (let _ := bga; ‖v‖ ^ 2) = a * (let _ := bg; ‖v‖ ^ 2) := by
    let _ := bga; rw [← real_inner_self_eq_norm_sq]; change ga.inner x v v = _
    rw [ContMDiffRiemannianMetric.rescale_inner]
    let _ := bg; rw [← real_inner_self_eq_norm_sq]; rfl
  have h1 : (let _ := bga; ‖v‖ ^ 4) = (let _ := bga; (‖v‖ ^ 2) ^ 2) := by let _ := bga; ring
  have h2 : (let _ := bg; ‖v‖ ^ 4) = (let _ := bg; (‖v‖ ^ 2) ^ 2) := by let _ := bg; ring
  have h4 : (let _ := bga; ‖v‖ ^ 4) = a ^ 2 * (let _ := bg; ‖v‖ ^ 4) := by
    rw [h1, h2]; dsimp only; rw [hsq, mul_pow]
  change (let _ := bga; ⟪(leviCivitaConnection I M).curvatureTensor x v (J x v) (J x v), v⟫) /
      (let _ := bga; ‖v‖ ^ 4) = a⁻¹ *
    ((let _ := bg; ⟪(leviCivitaConnection I M).curvatureTensor x v (J x v) (J x v), v⟫) /
      (let _ := bg; ‖v‖ ^ 4))
  rw [hnum, h4]; field_simp [ha.ne']

/-- **Pseudoholomorphic local-isometry invariance**: if `f : M₁ → M₂` is a local Riemannian
isometry `(J₁, J₂)`-pseudoholomorphic at `x`, then `H_{J₂}(f x, df_x v) = H_{J₁}(x, v)`. -/
theorem holomorphicSectionalCurvature_isLocalRiemannianIsometry
    {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [T2Space M₁] [IsManifold I₁ ∞ M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [T2Space M₂] [IsManifold I₂ ∞ M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
    {J₁ : SmoothAlmostComplexStructure I₁ M₁} {J₂ : SmoothAlmostComplexStructure I₂ M₂}
    {f : M₁ → M₂} (hf : IsLocalRiemannianIsometry I₁ I₂ f) {x : M₁}
    (hhol : IsPseudoholomorphicAt J₁ J₂ f x) (v : TangentSpace I₁ x) :
    holomorphicSectionalCurvature J₂ (f x) (mfderiv I₁ I₂ f x v) =
      holomorphicSectionalCurvature J₁ x v := by
  have hnorm : ‖mfderiv I₁ I₂ f x v‖ = ‖v‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hf.inner_mfderiv]
  rw [holomorphicSectionalCurvature_def, holomorphicSectionalCurvature_def,
    ← hhol.mfderiv_apply_commute v, hf.inner_curvatureTensor_mfderiv, hnorm]

end RescaleAndIsometry

end TauCeti

/-! ### 2. Tsukamoto's diameter bound and compactness theorem -/

namespace TauCeti.Manifold

section Tsukamoto

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

omit [I.Boundaryless] in
private lemma inner_curvatureTensor_apply_J_self
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (J : SmoothAlmostComplexStructure I M) (x : M) (w : TangentSpace I x) :
    ⟪(leviCivitaConnection I M).curvatureTensor x (J x w) w w, J x w⟫_ℝ =
      ⟪(leviCivitaConnection I M).curvatureTensor x w (J x w) (J x w), w⟫_ℝ := by
  have hm := isMetricCompatible_leviCivitaConnection I (M := M)
  rw [(leviCivitaConnection I M).curvatureTensor_antisymm x (J x w) w, LinearMap.neg_apply,
    inner_neg_left, hm.inner_curvatureTensor_eq_neg, real_inner_comm]; ring

/-- **Tsukamoto's Theorem, Part (a) (unit-speed minimizing geodesic length bound on `[a, b]`).**
On a boundaryless `C^∞` Kähler manifold `(M, g, J)` with `[IsRiemannianManifold I M]` and
`H(x, v) ≥ c > 0` for all `x : M`, `v ≠ 0`, every unit-speed minimizing geodesic segment
`γ : [a, b] → M` (`a ≤ b`) satisfies `b - a ≤ π / √c`. -/
theorem tsukamoto_sub_le_pi_div_sqrt_of_isGeodesicCurveOn
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {J : SmoothAlmostComplexStructure I M} (hK : J.IsKahlerStructure) {c : ℝ} (hc : 0 < c)
    (hH : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → c ≤ holomorphicSectionalCurvature J x v)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b) (hγ : IsGeodesicCurveOn I γ (Icc a b))
    (hunit : ‖curveVelocityWithin I γ (Icc a b) a‖ = 1)
    (hmin : pathELength I γ a b = edist (γ a) (γ b)) :
    b - a ≤ Real.pi / Real.sqrt c := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  by_contra! hgt; set L := b - a
  have hL_pos : 0 < L := (div_pos Real.pi_pos (Real.sqrt_pos.mpr hc)).trans hgt
  have hab_lt : a < b := sub_pos.mp hL_pos
  have hnorm_vel : ∀ t ∈ Icc a b, ‖curveVelocityWithin I γ (Icc a b) t‖ = 1 := fun t ht ↦
    (hγ.norm_curveVelocityWithin_eq isPreconnected_Icc ht ⟨le_rfl, hab⟩).trans hunit
  have hvel_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocityWithin I γ (Icc a b) t)) (Icc a b) :=
    hγ.contMDiffOn_curveVelocityLiftWithin_infty.congr fun t _ ↦
      (curveVelocityLiftWithin_apply γ (Icc a b) t).symm
  let E₀ : ∀ t, TangentSpace I (γ t) :=
    fun t ↦ J (γ t) (curveVelocityWithin I γ (Icc a b) t)
  have hE₀_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (E₀ t)) (Icc a b) :=
    (J.toEndomorphism.contMDiff.comp_contMDiffOn hγ.contMDiffOn_infty).clm_bundle_apply hvel_smooth
  have hE₀_par : ∀ t ∈ Icc a b,
      alongCurveWithin (leviCivitaConnection I M) γ E₀ (Icc a b) t = 0 := fun t ht ↦ by
    have hA : MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x
        (J.toEndomorphism x)) (γ t) := J.toEndomorphism.contMDiff.mdifferentiableAt (by simp)
    have hprod := alongCurveWithin_clm_apply (leviCivitaConnection I M) γ
      (curveVelocityWithin I γ (Icc a b)) J.toEndomorphism (uniqueDiffOn_Icc hab_lt t ht) hA
      ((hvel_smooth t ht).mdifferentiableWithinAt (by simp))
    change alongCurveWithin (leviCivitaConnection I M) γ
      (fun r ↦ J.toEndomorphism (γ r) (curveVelocityWithin I γ (Icc a b) r)) (Icc a b) t = 0
    rw [hprod, hK.leviCivita_hom_eq_zero, zero_add, ← accelerationWithin_def,
      hγ.accelerationWithin_eq_zero t ht, map_zero]
  let f : ℝ → ℝ := fun t ↦ Real.sin (Real.pi * (t - a) / L)
  have hf_smooth : ContDiff ℝ ∞ f :=
    Real.contDiff_sin.comp (((contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const L)
  have hf_deriv : ∀ t, HasDerivAt f ((Real.pi / L) * Real.cos (Real.pi * (t - a) / L)) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * (s - a) / L) (Real.pi / L) t :=
      ((((hasDerivAt_id t).sub_const a).const_mul Real.pi).div_const L).congr_deriv (by ring)
    exact ((Real.hasDerivAt_sin (Real.pi * (t - a) / L)).comp t hlin).congr_deriv (mul_comm _ _)
  let V : ∀ t, TangentSpace I (γ t) := fun t ↦ f t • E₀ t
  have hV_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (Icc a b) :=
    hf_smooth.contMDiff.contMDiffOn.smul_totalSpace hE₀_smooth
  have hV_b : V b = 0 := by
    dsimp only [V, f]; rw [show b - a = L from rfl, mul_div_cancel_right₀ _ hL_pos.ne',
      Real.sin_pi, zero_smul]
  have hI_nn := geodesicIndexForm_nonneg_of_pathELength_eq_edist hab hγ hmin hV_smooth
    (by dsimp only [V, f]; simp) hV_b
  let g : ℝ → ℝ := fun t ↦ (Real.pi / L) ^ 2 * Real.cos (Real.pi * (t - a) / L) ^ 2 -
    Real.sin (Real.pi * (t - a) / L) ^ 2 *
      ⟪(leviCivitaConnection I M).curvatureTensor (γ t) (E₀ t)
        (curveVelocityWithin I γ (Icc a b) t) (curveVelocityWithin I γ (Icc a b) t), E₀ t⟫_ℝ
  have hI_eq : geodesicIndexForm I γ V V a b = ∫ t in a..b, g t := by
    rw [geodesicIndexForm_def, uIcc_of_le hab]
    refine intervalIntegral.integral_congr fun t htu ↦ ?_
    have ht : t ∈ Icc a b := uIcc_of_le hab ▸ htu
    have hE₀_coord := differentiableWithinAt_sectionCoord (F := E) γ E₀
      ((hE₀_smooth t ht).mdifferentiableWithinAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
    have hDtV : alongCurveWithin (leviCivitaConnection I M) γ V (Icc a b) t =
        ((Real.pi / L) * Real.cos (Real.pi * (t - a) / L)) • E₀ t := by
      rw [alongCurveWithin_smul (leviCivitaConnection I M) γ E₀ f (Icc a b)
        (hf_deriv t).differentiableAt.differentiableWithinAt hE₀_coord,
        (hf_deriv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab_lt t ht),
        hE₀_par t ht, smul_zero, add_zero]
    have hnorm_E₀ : ‖E₀ t‖ = 1 :=
      (hK.isRiemannianHermitian.norm_apply (γ t) _).trans (hnorm_vel t ht)
    dsimp only [g, V, f]; rw [hDtV, real_inner_self_eq_norm_sq, norm_smul, hnorm_E₀, mul_one,
      Real.norm_eq_abs, sq_abs, mul_pow]
    simp only [map_smul, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]; ring
  rw [hI_eq] at hI_nn
  have hg_int : IntervalIntegrable g volume a b := by
    have hcurv : ContinuousOn
        (fun t ↦ ⟪(leviCivitaConnection I M).curvatureTensor (γ t) (E₀ t)
          (curveVelocityWithin I γ (Icc a b) t)
          (curveVelocityWithin I γ (Icc a b) t), E₀ t⟫_ℝ) (Icc a b) :=
      ContinuousOn.inner_bundle (F := E) (E := fun x : M ↦ TangentSpace I x)
        (contMDiffOn_curvatureTensor_sectionAlong (leviCivitaConnection I M)
          hE₀_smooth hvel_smooth hvel_smooth).continuousOn hE₀_smooth.continuousOn
    exact ((show ContinuousOn
        (fun t : ℝ ↦ (Real.pi / L) ^ 2 * Real.cos (Real.pi * (t - a) / L) ^ 2) (Icc a b)
        by fun_prop).sub ((show ContinuousOn
        (fun t : ℝ ↦ Real.sin (Real.pi * (t - a) / L) ^ 2) (Icc a b)
        by fun_prop).mul hcurv)).intervalIntegrable_of_Icc hab
  have hpt_le : ∀ t ∈ Icc a b,
      g t ≤ (Real.pi / L) ^ 2 * Real.cos (Real.pi * (t - a) / L) ^ 2 -
        c * Real.sin (Real.pi * (t - a) / L) ^ 2 := fun t ht ↦ by
    set w := curveVelocityWithin I γ (Icc a b) t
    have hw_norm : ‖w‖ = 1 := hnorm_vel t ht
    have hcurv_ge :
        c ≤ ⟪(leviCivitaConnection I M).curvatureTensor (γ t) (E₀ t) w w, E₀ t⟫_ℝ := by
      dsimp only [E₀]; rw [inner_curvatureTensor_apply_J_self,
        ← holomorphicSectionalCurvature_of_norm_eq_one J _ hw_norm]
      exact hH (γ t) w (norm_ne_zero_iff.mp (by rw [hw_norm]; exact one_ne_zero))
    dsimp only [g]; nlinarith [sq_nonneg (Real.sin (Real.pi * (t - a) / L))]
  have hint_le := intervalIntegral.integral_mono_on hab hg_int
    (Continuous.intervalIntegrable (by fun_prop) a b) hpt_le
  have hrhs_eval : ∫ t in a..b, ((Real.pi / L) ^ 2 * Real.cos (Real.pi * (t - a) / L) ^ 2 -
      c * Real.sin (Real.pi * (t - a) / L) ^ 2) = (L / 2) * ((Real.pi / L) ^ 2 - c) := by
    have hshift := intervalIntegral.integral_comp_sub_right
      (fun u : ℝ ↦ (Real.pi / L) ^ 2 * Real.cos (Real.pi * u / L) ^ 2 -
        c * Real.sin (Real.pi * u / L) ^ 2) a (a := a) (b := b)
    rw [sub_self, show b - a = L from rfl] at hshift
    have hpiL : Real.pi / L ≠ 0 := div_ne_zero Real.pi_ne_zero hL_pos.ne'
    have hcos : ∫ t in (0 : ℝ)..L, Real.cos (Real.pi * t / L) ^ 2 = L / 2 := by
      rw [show (fun t : ℝ ↦ Real.cos (Real.pi * t / L) ^ 2) =
          fun t : ℝ ↦ Real.cos ((Real.pi / L) * t) ^ 2 by ext; rw [div_mul_eq_mul_div],
        intervalIntegral.integral_comp_mul_left (fun u ↦ Real.cos u ^ 2) hpiL,
        mul_zero, div_mul_cancel₀ _ hL_pos.ne', integral_cos_sq]
      simp only [inv_div, Real.cos_pi, Real.sin_pi, mul_zero, Real.cos_zero, Real.sin_zero,
        sub_self, zero_add, sub_zero, smul_eq_mul]; field_simp
    have hsin : ∫ t in (0 : ℝ)..L, Real.sin (Real.pi * t / L) ^ 2 = L / 2 := by
      rw [show (fun t : ℝ ↦ Real.sin (Real.pi * t / L) ^ 2) =
          fun t : ℝ ↦ Real.sin ((Real.pi / L) * t) ^ 2 by ext; rw [div_mul_eq_mul_div],
        intervalIntegral.integral_comp_mul_left (fun u ↦ Real.sin u ^ 2) hpiL,
        mul_zero, div_mul_cancel₀ _ hL_pos.ne', integral_sin_sq]
      simp only [inv_div, Real.sin_zero, Real.cos_zero, mul_one, Real.sin_pi, Real.cos_pi,
        mul_neg, neg_zero, sub_self, zero_add, sub_zero, smul_eq_mul]; field_simp
    rw [hshift, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 L)
        (Continuous.intervalIntegrable (by fun_prop) 0 L),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcos, hsin]; ring
  rw [hrhs_eval] at hint_le
  have hpi_lt : Real.pi / L < Real.sqrt c := by
    rw [div_lt_iff₀ hL_pos, mul_comm]; exact (div_lt_iff₀ (Real.sqrt_pos.mpr hc)).mp hgt
  have hsq_lt : (Real.pi / L) ^ 2 < c :=
    (pow_lt_pow_left₀ hpi_lt (by positivity) two_ne_zero).trans_eq (Real.sq_sqrt hc.le)
  linarith [mul_neg_of_pos_of_neg (half_pos hL_pos) (sub_neg.mpr hsq_lt)]

/-- **Tsukamoto's Theorem, Part (a) (arbitrary-speed minimizing geodesic length bound).**
Every minimizing geodesic `γ : [a, b] → M` (`a ≤ b`) satisfies
`pathELength I γ a b ≤ ENNReal.ofReal (π / √c)`. -/
theorem tsukamoto_pathELength_le_ofReal_pi_div_sqrt
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {J : SmoothAlmostComplexStructure I M} (hK : J.IsKahlerStructure) {c : ℝ} (hc : 0 < c)
    (hH : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → c ≤ holomorphicSectionalCurvature J x v)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b) (hγ : IsGeodesicCurveOn I γ (Icc a b))
    (hmin : pathELength I γ a b = edist (γ a) (γ b)) :
    pathELength I γ a b ≤ ENNReal.ofReal (Real.pi / Real.sqrt c) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp
  · set s₀ := ‖curveVelocityWithin I γ (Icc a b) a‖
    have hlen : pathELength I γ a b = ENNReal.ofReal (s₀ * (b - a)) := by
      rw [hγ.pathELength_eq isPreconnected_Icc ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
        ⟨le_rfl, hab⟩, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    rcases (norm_nonneg (curveVelocityWithin I γ (Icc a b) a)).eq_or_lt with hs0 | hs_pos
    · rw [hlen, show s₀ = 0 from hs0.symm, zero_mul, ENNReal.ofReal_zero]; exact bot_le
    · set L := s₀ * (b - a); have hL_pos : 0 < L := mul_pos hs_pos (sub_pos.mpr hab_lt)
      let φ : ℝ → ℝ := fun s ↦ s₀⁻¹ * s + a
      have hmaps : MapsTo φ (Icc 0 L) (Icc a b) := fun s ⟨hs0, hsL⟩ ↦
        ⟨by dsimp only [φ]; linarith [mul_nonneg (inv_nonneg.mpr hs_pos.le) hs0], by
          dsimp only [φ]; linarith [(mul_le_mul_of_nonneg_left hsL (inv_nonneg.mpr hs_pos.le))
            |>.trans_eq (inv_mul_cancel_left₀ hs_pos.ne' (b - a))]⟩
      have hγφ : IsGeodesicCurveOn I (γ ∘ φ) (Icc 0 L) :=
        hγ.comp_affine s₀⁻¹ a (uniqueDiffOn_Icc hL_pos) hmaps
      have hvel0 : ‖curveVelocityWithin I (γ ∘ φ) (Icc 0 L) 0‖ = 1 := by
        have hcomp := curveVelocityWithin_comp (I := I) (γ := γ)
          (((hasDerivAt_const_mul s₀⁻¹).add_const a).hasDerivWithinAt) hmaps
          (hγ.mdifferentiableOn _ (hmaps ⟨le_rfl, hL_pos.le⟩))
          (uniqueDiffOn_Icc hL_pos 0 ⟨le_rfl, hL_pos.le⟩)
        have htot :
            TotalSpace.mk' E ((γ ∘ φ) 0) (curveVelocityWithin I (γ ∘ φ) (Icc 0 L) 0) =
              TotalSpace.mk' E (γ a) (s₀⁻¹ • curveVelocityWithin I γ (Icc a b) a) := by
          rw [hcomp]; exact congrArg (fun r : ℝ ↦
            TotalSpace.mk' E (γ r) (s₀⁻¹ • curveVelocityWithin I γ (Icc a b) r))
            (by dsimp only [φ]; ring : φ 0 = a)
        have hnorm := congrArg (fun z : TangentBundle I M ↦ ‖z.2‖) htot
        dsimp only at hnorm; rw [hnorm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs_pos]
        exact inv_mul_cancel₀ hs_pos.ne'
      have hminφ : pathELength I (γ ∘ φ) 0 L = edist ((γ ∘ φ) 0) ((γ ∘ φ) L) := by
        rw [hγφ.pathELength_eq isPreconnected_Icc ⟨le_rfl, hL_pos.le⟩ ⟨hL_pos.le, le_rfl⟩
          ⟨le_rfl, hL_pos.le⟩, ← ofReal_norm, hvel0, ENNReal.ofReal_one, one_mul, sub_zero,
          show (γ ∘ φ) 0 = γ a by simp [φ],
          show (γ ∘ φ) L = γ b by
            dsimp only [Function.comp_apply, φ]
            rw [inv_mul_cancel_left₀ hs_pos.ne' (b - a), sub_add_cancel], ← hmin, hlen]
      rw [hlen]; refine ENNReal.ofReal_le_ofReal ?_
      simpa only [sub_zero] using
        tsukamoto_sub_le_pi_div_sqrt_of_isGeodesicCurveOn hK hc hH hL_pos.le hγφ hvel0 hminφ

/-- **Tsukamoto's Theorem, Part (b) (sharp pairwise distance bound)**: `dist x y ≤ π / √c`. -/
theorem tsukamoto_dist_le_pi_div_sqrt
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {J : SmoothAlmostComplexStructure I M} (hK : J.IsKahlerStructure) {c : ℝ} (hc : 0 < c)
    (hH : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → c ≤ holomorphicSectionalCurvature J x v)
    (x y : M) : dist x y ≤ Real.pi / Real.sqrt c := by
  obtain ⟨γ, hγ, h0, h1, hlen, -⟩ := exists_isGeodesicCurveOn_Icc_pathELength_eq_edist
    (expDomain_eq_univ_of_completeSpace (I := I) x) y
  have hbound := tsukamoto_pathELength_le_ofReal_pi_div_sqrt hK hc hH zero_le_one hγ
    (by rw [h0, h1, hlen])
  rw [hlen, edist_dist] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg Real.pi_pos.le (Real.sqrt_nonneg c))).mp hbound

/-- **Tsukamoto's Theorem, Part (b) (diameter bound)**:
`Metric.diam (Set.univ : Set M) ≤ π / √c`. -/
theorem tsukamoto_diam_le_pi_div_sqrt
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {J : SmoothAlmostComplexStructure I M} (hK : J.IsKahlerStructure) {c : ℝ} (hc : 0 < c)
    (hH : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      c ≤ holomorphicSectionalCurvature J x v) :
    Metric.diam (Set.univ : Set M) ≤ Real.pi / Real.sqrt c :=
  Metric.diam_le_of_forall_dist_le (div_nonneg Real.pi_pos.le (Real.sqrt_nonneg c)) fun x _ y _ ↦
    tsukamoto_dist_le_pi_div_sqrt hK hc hH x y

/-- **Tsukamoto's Theorem, Part (c) (compactness)** under `H ≥ c > 0`. -/
theorem tsukamoto_compactSpace
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {J : SmoothAlmostComplexStructure I M} (hK : J.IsKahlerStructure) {c : ℝ} (hc : 0 < c)
    (hH : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      c ≤ holomorphicSectionalCurvature J x v) : CompactSpace M := by
  have : ProperSpace M := properSpace_of_completeSpace (I := I)
  refine isCompact_univ_iff.mp (Metric.isCompact_of_isClosed_isBounded isClosed_univ ?_)
  exact Metric.isBounded_iff.mpr ⟨Real.pi / Real.sqrt c, fun x _ y _ ↦
    tsukamoto_dist_le_pi_div_sqrt hK hc hH x y⟩

/-- **Intrinsic Tsukamoto pairwise distance bound** under `IsGeodesicallyCompleteAt`:
`riemannianEDist I p q ≤ ENNReal.ofReal (π / √c)`. -/
theorem tsukamoto_riemannianEDist_le_pi_div_sqrt_of_isGeodesicallyCompleteAt
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [PreconnectedSpace M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {x₀ : M} (hcomp : IsGeodesicallyCompleteAt I M x₀)
    {J : SmoothAlmostComplexStructure I M} (hK : J.IsKahlerStructure) {c : ℝ} (hc : 0 < c)
    (hH : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → c ≤ holomorphicSectionalCurvature J x v)
    (p q : M) : riemannianEDist I p q ≤ ENNReal.ofReal (Real.pi / Real.sqrt c) := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  have _ : CompleteSpace M := (completeSpace_iff_isGeodesicallyCompleteAt (I := I) x₀).mpr hcomp
  rw [← IsRiemannianManifold.out (I := I) p q, edist_dist]
  exact ENNReal.ofReal_le_ofReal (tsukamoto_dist_le_pi_div_sqrt hK hc hH p q)

/-- **Intrinsic Tsukamoto compactness theorem** under geodesic completeness at every point. -/
theorem tsukamoto_compactSpace_of_isGeodesicallyCompleteAt
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [PreconnectedSpace M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hcomp : ∀ x₀ : M, IsGeodesicallyCompleteAt I M x₀)
    {J : SmoothAlmostComplexStructure I M} (hK : J.IsKahlerStructure) {c : ℝ} (hc : 0 < c)
    (hH : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      c ≤ holomorphicSectionalCurvature J x v) : CompactSpace M := by
  cases isEmpty_or_nonempty M with
  | inl _ => infer_instance
  | inr hne =>
    obtain ⟨x₀⟩ := hne
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
    let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
    have _ : CompleteSpace M :=
      (completeSpace_iff_isGeodesicallyCompleteAt (I := I) x₀).mpr (hcomp x₀)
    exact tsukamoto_compactSpace (I := I) hK hc hH

end Tsukamoto
end TauCeti.Manifold

/-! ### 3. Kähler products and weighted Cauchy–Schwarz lower bounds -/

namespace TauCeti
section AlgebraicTitu

/-- **Multiplicative Titu / Engel Cauchy–Schwarz inequality** on a finite `Finset`: for `a i > 0`
(`i ∈ s`), `(∑ i ∈ s, x i) ^ 2 ≤ (∑ i ∈ s, a i) * ∑ i ∈ s, x i ^ 2 / a i`. -/
theorem sq_sum_le_mul_sum_div {ι : Type*} (s : Finset ι) (x : ι → ℝ) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 < a i) :
    (∑ i ∈ s, x i) ^ 2 ≤ (∑ i ∈ s, a i) * ∑ i ∈ s, x i ^ 2 / a i := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · rw [mul_comm, ← div_le_iff₀ (Finset.sum_pos ha hs)]
    exact Finset.sq_sum_div_le_sum_sq_div s x ha

/-- Unit-simplex specialization of `sq_sum_le_mul_sum_div` (`∑ i ∈ s, a i = 1`). -/
theorem sq_sum_le_sum_div_of_sum_eq_one {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    {a : ι → ℝ} (ha : ∀ i ∈ s, 0 < a i) (hsum : ∑ i ∈ s, a i = 1) :
    (∑ i ∈ s, x i) ^ 2 ≤ ∑ i ∈ s, x i ^ 2 / a i := by
  simpa only [hsum, one_mul] using sq_sum_le_mul_sum_div s x ha

end AlgebraicTitu

namespace SmoothAlmostComplexStructure
section Product

variable {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]

/-- The **product smooth almost complex structure** `J₁ ⊕ J₂` on `M₁ × M₂`. -/
@[expose] def prod (J₁ : SmoothAlmostComplexStructure I₁ M₁)
    (J₂ : SmoothAlmostComplexStructure I₂ M₂) :
    SmoothAlmostComplexStructure (I₁.prod I₂) (M₁ × M₂) :=
  (ContMDiffAlmostComplexStructure.prod (J₁.toContMDiff ⊤) (J₂.toContMDiff ⊤)).toSmooth

/-- Definitional unfolding of `SmoothAlmostComplexStructure.prod`. -/
theorem prod_def (J₁ : SmoothAlmostComplexStructure I₁ M₁)
    (J₂ : SmoothAlmostComplexStructure I₂ M₂) :
    J₁.prod J₂ = (ContMDiffAlmostComplexStructure.prod (J₁.toContMDiff ⊤)
      (J₂.toContMDiff ⊤)).toSmooth := rfl

/-- `J₁.prod J₂` acts componentwise under `Manifold.tangentSpaceProdEquiv`. -/
@[simp, grind =]
theorem prod_apply (J₁ : SmoothAlmostComplexStructure I₁ M₁)
    (J₂ : SmoothAlmostComplexStructure I₂ M₂) (p : M₁ × M₂)
    (v : TangentSpace (I₁.prod I₂) p) :
    J₁.prod J₂ p v = (Manifold.tangentSpaceProdEquiv p).symm
      (J₁ p.1 (Manifold.tangentSpaceProdEquiv p v).1,
        J₂ p.2 (Manifold.tangentSpaceProdEquiv p v).2) := by
  simpa only [prod_def, ContMDiffAlmostComplexStructure.toSmooth_toEndomorphism,
    toContMDiff_toEndomorphism_apply] using
    ContMDiffAlmostComplexStructure.prod_apply (J₁.toContMDiff ⊤) (J₂.toContMDiff ⊤) p v

/-- Componentwise action of `J₁.prod J₂` read after `Manifold.tangentSpaceProdEquiv`. -/
@[grind =]
theorem tangentSpaceProdEquiv_prod_apply (J₁ : SmoothAlmostComplexStructure I₁ M₁)
    (J₂ : SmoothAlmostComplexStructure I₂ M₂) (p : M₁ × M₂)
    (v : TangentSpace (I₁.prod I₂) p) :
    Manifold.tangentSpaceProdEquiv p (J₁.prod J₂ p v) =
      (J₁ p.1 (Manifold.tangentSpaceProdEquiv p v).1,
        J₂ p.2 (Manifold.tangentSpaceProdEquiv p v).2) := by
  rw [prod_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- The product of two Riemannian-Hermitian almost complex structures is Riemannian-Hermitian. -/
theorem IsRiemannianHermitian.prod [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    {J₁ : SmoothAlmostComplexStructure I₁ M₁} {J₂ : SmoothAlmostComplexStructure I₂ M₂}
    (hJ₁ : J₁.IsRiemannianHermitian) (hJ₂ : J₂.IsRiemannianHermitian) :
    (J₁.prod J₂).IsRiemannianHermitian := fun p u v ↦ by
  rw [Manifold.inner_tangentSpace_prod, Manifold.inner_tangentSpace_prod,
    tangentSpaceProdEquiv_prod_apply, tangentSpaceProdEquiv_prod_apply, hJ₁ p.1, hJ₂ p.2]

/-- The product of two Kähler structures is Kähler on `(M₁ × M₂, g₁ ⊕ g₂)`. -/
theorem IsKahlerStructure.prod [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
    {J₁ : SmoothAlmostComplexStructure I₁ M₁} {J₂ : SmoothAlmostComplexStructure I₂ M₂}
    (hK₁ : J₁.IsKahlerStructure) (hK₂ : J₂.IsKahlerStructure) :
    (J₁.prod J₂).IsKahlerStructure := by
  refine ⟨hK₁.isRiemannianHermitian.prod hK₂.isRiemannianHermitian, fun p u v ↦ ?_⟩
  let V₁ := extend E₁ (Manifold.tangentSpaceProdEquiv p v).1
  let V₂ := extend E₂ (Manifold.tangentSpaceProdEquiv p v).2
  have hV₁ : MDiffAt (T% V₁) p.1 := mdifferentiableAt_extend I₁ E₁ _
  have hV₂ : MDiffAt (T% V₂) p.2 := mdifferentiableAt_extend I₂ E₂ _
  have hVp : Manifold.prodVectorField V₁ V₂ p = v := by
    apply (Manifold.tangentSpaceProdEquiv p).injective
    rw [Manifold.tangentSpaceProdEquiv_prodVectorField]
    exact Prod.ext (extend_apply_self E₁ _) (extend_apply_self E₂ _)
  have hJp : MDifferentiableAt (I₁.prod I₂)
      ((I₁.prod I₂).prod 𝓘(ℝ, (E₁ × E₂) →L[ℝ] E₁ × E₂))
      (fun q ↦ TotalSpace.mk' ((E₁ × E₂) →L[ℝ] E₁ × E₂)
        (E := fun q : M₁ × M₂ ↦
          TangentSpace (I₁.prod I₂) q →L[ℝ] TangentSpace (I₁.prod I₂) q) q
        ((J₁.prod J₂).toEndomorphism q)) p :=
    (J₁.prod J₂).toEndomorphism.contMDiff.mdifferentiableAt (by simp)
  have hJV_eq :
      (fun q ↦ (J₁.prod J₂).toEndomorphism q (Manifold.prodVectorField V₁ V₂ q)) =
        Manifold.prodVectorField (fun x ↦ J₁ x (V₁ x)) (fun y ↦ J₂ y (V₂ y)) := by
    ext q; apply (Manifold.tangentSpaceProdEquiv q).injective
    change Manifold.tangentSpaceProdEquiv q
      ((J₁.prod J₂) q (Manifold.prodVectorField V₁ V₂ q)) = _
    rw [tangentSpaceProdEquiv_prod_apply, Manifold.tangentSpaceProdEquiv_prodVectorField,
      Manifold.tangentSpaceProdEquiv_prodVectorField]
  rw [← hVp, (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂)).hom_apply
    (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂)) hJp
    (Manifold.mdifferentiableAt_prodVectorField hV₁ hV₂) u, hJV_eq]
  apply (Manifold.tangentSpaceProdEquiv p).injective
  rw [map_zero, map_sub, Manifold.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
    (J₁.mdifferentiableAt_apply hV₁) (J₂.mdifferentiableAt_apply hV₂) u]
  have hsub_prod : Manifold.tangentSpaceProdEquiv p ((J₁.prod J₂).toEndomorphism p
      (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂)
        (Manifold.prodVectorField V₁ V₂) p u)) =
      (J₁ p.1 (leviCivitaConnection I₁ M₁ V₁ p.1 (Manifold.tangentSpaceProdEquiv p u).1),
        J₂ p.2 (leviCivitaConnection I₂ M₂ V₂ p.2
          (Manifold.tangentSpaceProdEquiv p u).2)) := by
    change Manifold.tangentSpaceProdEquiv p ((J₁.prod J₂) p _) = _
    rw [tangentSpaceProdEquiv_prod_apply,
      Manifold.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField hV₁ hV₂ u]
  rw [hsub_prod]
  have hh₁ := (leviCivitaConnection I₁ M₁).hom_apply (leviCivitaConnection I₁ M₁)
    (J₁.toEndomorphism.contMDiff.mdifferentiableAt (by simp)) hV₁
    (Manifold.tangentSpaceProdEquiv p u).1
  have hh₂ := (leviCivitaConnection I₂ M₂).hom_apply (leviCivitaConnection I₂ M₂)
    (J₂.toEndomorphism.contMDiff.mdifferentiableAt (by simp)) hV₂
    (Manifold.tangentSpaceProdEquiv p u).2
  rw [hK₁.leviCivita_hom_eq_zero] at hh₁; rw [hK₂.leviCivita_hom_eq_zero] at hh₂
  exact Prod.ext hh₁.symm hh₂.symm

end Product
end SmoothAlmostComplexStructure

section ProductHSC

variable {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [T2Space M₁] [IsManifold I₁ ∞ M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [T2Space M₂] [IsManifold I₂ ∞ M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]

/-- **Product holomorphic sectional curvature lower bound (harmonic-sum form)**:
if `H_{J₁}(p.1, ·) ≥ c₁ > 0` and `H_{J₂}(p.2, ·) ≥ c₂ > 0`, then
`H_{J₁ ⊕ J₂}(p, v) ≥ (c₁⁻¹ + c₂⁻¹)⁻¹` for every `v ≠ 0`. -/
theorem holomorphicSectionalCurvature_prod_ge_inv_add_inv
    (J₁ : SmoothAlmostComplexStructure I₁ M₁) (J₂ : SmoothAlmostComplexStructure I₂ M₂)
    (p : M₁ × M₂) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h₁ : ∀ v₁ : TangentSpace I₁ p.1, v₁ ≠ 0 →
      c₁ ≤ holomorphicSectionalCurvature J₁ p.1 v₁)
    (h₂ : ∀ v₂ : TangentSpace I₂ p.2, v₂ ≠ 0 →
      c₂ ≤ holomorphicSectionalCurvature J₂ p.2 v₂) :
    ∀ v : TangentSpace (I₁.prod I₂) p, v ≠ 0 →
      (c₁⁻¹ + c₂⁻¹)⁻¹ ≤ holomorphicSectionalCurvature (J₁.prod J₂) p v := by
  rw [le_holomorphicSectionalCurvature_iff]; intro v
  set v₁ := (Manifold.tangentSpaceProdEquiv p v).1
  set v₂ := (Manifold.tangentSpaceProdEquiv p v).2
  have hnorm_four : ‖v‖ ^ 4 = (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      Manifold.inner_tangentSpace_prod]
  have htitu : (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2) ^ 2 ≤
      (c₁⁻¹ + c₂⁻¹) * (c₁ * ‖v₁‖ ^ 4 + c₂ * ‖v₂‖ ^ 4) := by
    have hdiff : 0 ≤ (c₁ * ‖v₁‖ ^ 2 - c₂ * ‖v₂‖ ^ 2) ^ 2 / (c₁ * c₂) :=
      div_nonneg (sq_nonneg _) (mul_pos hc₁ hc₂).le
    have hid : (c₁⁻¹ + c₂⁻¹) * (c₁ * ‖v₁‖ ^ 4 + c₂ * ‖v₂‖ ^ 4) - (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2) ^ 2 =
        (c₁ * ‖v₁‖ ^ 2 - c₂ * ‖v₂‖ ^ 2) ^ 2 / (c₁ * c₂) := by
      field_simp [hc₁.ne', hc₂.ne']; ring
    linarith
  have hle_prod : (c₁⁻¹ + c₂⁻¹)⁻¹ * ‖v‖ ^ 4 ≤ c₁ * ‖v₁‖ ^ 4 + c₂ * ‖v₂‖ ^ 4 := by
    rw [hnorm_four, inv_mul_le_iff₀ (add_pos (inv_pos.mpr hc₁) (inv_pos.mpr hc₂))]
    exact htitu
  rw [Manifold.inner_curvatureTensor_leviCivitaConnection_prod,
    SmoothAlmostComplexStructure.tangentSpaceProdEquiv_prod_apply]
  exact hle_prod.trans (add_le_add ((le_holomorphicSectionalCurvature_iff J₁ p.1 c₁).mp h₁ v₁)
    ((le_holomorphicSectionalCurvature_iff J₂ p.2 c₂).mp h₂ v₂))

/-- **Weighted Kähler product lower bound**: `H₁ ≥ c / a₁` and `H₂ ≥ c / a₂` imply
`H_{J₁ ⊕ J₂}(p, v) ≥ c / (a₁ + a₂)` for every `v ≠ 0`. -/
theorem holomorphicSectionalCurvature_prod_ge
    (J₁ : SmoothAlmostComplexStructure I₁ M₁) (J₂ : SmoothAlmostComplexStructure I₂ M₂)
    (p : M₁ × M₂) {c a₁ a₂ : ℝ} (hc : 0 < c) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (h₁ : ∀ v₁ : TangentSpace I₁ p.1, v₁ ≠ 0 →
      c / a₁ ≤ holomorphicSectionalCurvature J₁ p.1 v₁)
    (h₂ : ∀ v₂ : TangentSpace I₂ p.2, v₂ ≠ 0 →
      c / a₂ ≤ holomorphicSectionalCurvature J₂ p.2 v₂)
    {v : TangentSpace (I₁.prod I₂) p} (hv : v ≠ 0) :
    c / (a₁ + a₂) ≤ holomorphicSectionalCurvature (J₁.prod J₂) p v := by
  have hbound := holomorphicSectionalCurvature_prod_ge_inv_add_inv J₁ J₂ p
    (div_pos hc ha₁) (div_pos hc ha₂) h₁ h₂ v hv
  have hsimp : ((c / a₁)⁻¹ + (c / a₂)⁻¹)⁻¹ = c / (a₁ + a₂) := by
    have ha12 : a₁ + a₂ ≠ 0 := (add_pos ha₁ ha₂).ne'
    field_simp [hc.ne', ha₁.ne', ha₂.ne', ha12]
  rwa [hsimp] at hbound

end ProductHSC

/-! ### 4. Complex dimension one Ricci–HSC identity -/

section DimOneBridge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private def hermitianOrthonormalBasisDimTwo {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (hdim : Module.finrank ℝ E = 2) (x : M)
    {e : TangentSpace I x} (he : ‖e‖ = 1) :
    OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) := by
  have horth : Orthonormal ℝ ![e, J x e] := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j
    · simp [he]
    · simp [hJ.inner_apply_right, hJ.inner_apply_self]
    · simp [hJ.inner_apply_self]
    · simp [hJ.norm_apply, he]
  exact (basisOfOrthonormalOfCardEqFinrank horth
    (by rw [Fintype.card_fin, finrank_tangentSpace, hdim])).toOrthonormalBasis
    (by simpa using horth)

/-- **Complex dimension 1 Ricci–HSC identity**: in real dimension `2`,
`Ric(v, v) = H(x, v) * ‖v‖ ^ 2`. -/
theorem ricciTensor_eq_hsc_mul_inner_of_finrank_eq_two
    {J : SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (hdim : Module.finrank ℝ E = 2) (x : M) (v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x v v =
      holomorphicSectionalCurvature J x v * ‖v‖ ^ 2 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set e : TangentSpace I x := ‖v‖⁻¹ • v
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
    let b := hermitianOrthonormalBasisDimTwo hJ hdim x he
    have horth_ric : kahlerOrthogonalRicci J x e = 0 := by
      rw [kahlerOrthogonalRicci_eq_sum_ortho_frame J x b (by decide : (0 : Fin 2) ≠ 1)
        (by simp [b, hermitianOrthonormalBasisDimTwo])
        (by simp [b, hermitianOrthonormalBasisDimTwo]),
        show ((Finset.univ : Finset (Fin 2)).erase 0).erase 1 = ∅ by decide, Finset.sum_empty]
    have hv_eq : v = ‖v‖ • e := by
      dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
    rw [ricciTensor_eq_holomorphicSectionalCurvature_add_kahlerOrthogonalRicci J x v, hv_eq,
      kahlerOrthogonalRicci_smul, horth_ric, mul_zero, add_zero, ← hv_eq]

/-- In real dimension `2`, `H(x, ·) ≥ c` implies `Ric_x(v, v) ≥ c * ‖v‖ ^ 2`. -/
theorem le_ricciTensor_of_finrank_eq_two_of_le_hsc
    {J : SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (hdim : Module.finrank ℝ E = 2) {x : M} {c : ℝ}
    (hH : ∀ v : TangentSpace I x, v ≠ 0 → c ≤ holomorphicSectionalCurvature J x v)
    (v : TangentSpace I x) :
    c * ‖v‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x v v := by
  rw [ricciTensor_eq_hsc_mul_inner_of_finrank_eq_two hJ hdim x v]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact mul_le_mul_of_nonneg_right (hH v hv) (sq_nonneg ‖v‖)

end DimOneBridge

/-! ### 5. `[Nontrivial]` positive and negative Kähler witnesses -/

section Witnesses

private lemma isKahler_onePoint_fubiniStudyForm : OnePoint.fubiniStudyForm.IsKahlerForm ℂ :=
  SmoothTwoForm.isKahlerForm_iff.mpr
    ⟨OnePoint.isSymplectic_fubiniStudyForm.isClosed, OnePoint.compatible_fubiniStudyForm⟩

/-- **Positive Kähler witness on `(OnePoint ℂ, 2π • ω_FS)`**: constant `H = 2` everywhere. -/
theorem onePoint_two_pi_fubiniStudy_hsc_eq_two :
    let hFS : OnePoint.fubiniStudyForm.IsKahlerForm ℂ := SmoothTwoForm.isKahlerForm_iff.mpr
      ⟨OnePoint.isSymplectic_fubiniStudyForm.isClosed, OnePoint.compatible_fubiniStudyForm⟩
    let hσ₂ := hFS.smul_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)
    let M₂ := WithMetric hσ₂.toContMDiffRiemannianMetric
    let J₂ := hσ₂.withMetricComplexStructure
    let _ : T2Space M₂ :=
      (WithMetric.homeomorph hσ₂.toContMDiffRiemannianMetric).isEmbedding.t2Space
    Nontrivial M₂ ∧ CompactSpace M₂ ∧ ConnectedSpace M₂ ∧ J₂.IsKahlerStructure ∧
      ∀ (x : M₂) (v : TangentSpace 𝓘(ℝ, ℂ) x), v ≠ 0 →
        holomorphicSectionalCurvature J₂ x v = 2 := by
  let hFS : OnePoint.fubiniStudyForm.IsKahlerForm ℂ := isKahler_onePoint_fubiniStudyForm
  let hσ₂ := hFS.smul_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)
  let hσ₄ := hFS.smul_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)
  let g₂ := hσ₂.toContMDiffRiemannianMetric; let g₄ := hσ₄.toContMDiffRiemannianMetric
  let M₂ := WithMetric g₂; let J₂ := hσ₂.withMetricComplexStructure
  let _ : T2Space M₂ := (WithMetric.homeomorph g₂).isEmbedding.t2Space
  let E₃ := EuclideanSpace ℝ (Fin 3)
  have _ : Fact (Module.finrank ℝ E₃ = 3) := ⟨finrank_euclideanSpace_fin⟩
  have _ : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let v₀ : Metric.sphere (0 : E₃) 1 := ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, by
    rw [mem_sphere_zero_iff_norm]; exact (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0⟩
  let Φ := OnePoint.diffeomorphSphere v₀
    (TauCeti.complexIsometryOrthogonalSpanSingleton (ne_zero_of_mem_unit_sphere v₀))
  have _ : ConnectedSpace (Metric.sphere (0 : E₃) 1) := connectedSpace_sphere 2
  have _ : ConnectedSpace (OnePoint ℂ) :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  have hconn_M₂ : ConnectedSpace M₂ :=
    (WithMetric.homeomorph g₂).symm.surjective.connectedSpace
      (WithMetric.homeomorph g₂).symm.continuous
  have hnontriv_M₂ : Nontrivial M₂ :=
    ⟨(WithMetric.equiv g₂).symm ((0 : ℂ) : OnePoint ℂ),
      (WithMetric.equiv g₂).symm (OnePoint.infty : OnePoint ℂ),
      fun h ↦ OnePoint.coe_ne_infty (0 : ℂ) ((WithMetric.equiv g₂).symm.injective h)⟩
  refine ⟨hnontriv_M₂, inferInstance, hconn_M₂,
    hσ₂.isKahlerStructure_withMetricComplexStructure, fun x v hv ↦ ?_⟩
  let J_op := SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)
  let bg₂ : RiemannianBundle (fun y : OnePoint ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) y) :=
    ⟨g₂.toRiemannianMetric⟩
  let bg₄ : RiemannianBundle (fun y : OnePoint ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) y) :=
    ⟨g₄.toRiemannianMetric⟩
  have hisom_wm : (let _ := bg₂; IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (WithMetric.ofWithMetric : M₂ → OnePoint ℂ)) := by
    let _ := bg₂
    exact { contMDiff := WithMetric.contMDiff_ofWithMetric
            isInvertible_mfderiv := fun z ↦ by
              rw [WithMetric.mfderiv_ofWithMetric]
              exact ⟨ContinuousLinearEquiv.refl ℝ (TangentSpace 𝓘(ℝ, ℂ) z), rfl⟩
            inner_mfderiv := fun z a b ↦ (WithMetric.inner_def z a b).symm }
  have hhol_wm :
      IsPseudoholomorphicAt J₂ J_op (WithMetric.ofWithMetric : M₂ → OnePoint ℂ) x :=
    isPseudoholomorphicAt_of_hasMFDerivAt (WithMetric.hasMFDerivAt_ofWithMetric x) fun w ↦ by
      have h := hσ₂.mfderiv_ofWithMetric_withMetricComplexStructure x w
      rwa [WithMetric.mfderiv_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply] at h
  have hwm_eq : holomorphicSectionalCurvature J₂ x v = (let _ := bg₂;
      holomorphicSectionalCurvature J_op x.ofWithMetric
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) WithMetric.ofWithMetric x v)) := by
    let _ := bg₂
    exact (holomorphicSectionalCurvature_isLocalRiemannianIsometry hisom_wm hhol_wm v).symm
  rw [hwm_eq]; set y := x.ofWithMetric
  set w : TangentSpace 𝓘(ℝ, ℂ) y :=
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) WithMetric.ofWithMetric x v
  have hw : w ≠ 0 := by dsimp only [w]; rwa [WithMetric.mfderiv_ofWithMetric_apply]
  have hg₂_eq :
      g₂ = g₄.rescale (fun _ ↦ (2⁻¹ : ℝ)) contMDiff_const (fun _ ↦ by norm_num) := by
    ext z a b; rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner,
      ContMDiffRiemannianMetric.rescale_inner,
      SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner,
      SmoothForm.eval₂_smul, SmoothForm.eval₂_smul, smul_eq_mul, smul_eq_mul]; ring
  have hscale : (let _ := bg₂; holomorphicSectionalCurvature J_op y w) =
      (2⁻¹ : ℝ)⁻¹ * (let _ := bg₄; holomorphicSectionalCurvature J_op y w) := by
    dsimp only [bg₂, bg₄]
    rw [show g₂ = g₄.rescale (fun _ ↦ (2⁻¹ : ℝ)) contMDiff_const (fun _ ↦ by norm_num)
      from hg₂_eq]
    exact holomorphicSectionalCurvature_rescale g₄ J_op (by norm_num : (0 : ℝ) < 2⁻¹) y w
  rw [hscale]
  have hH₄ : (let _ := bg₄; holomorphicSectionalCurvature J_op y w) = 1 := by
    let _ := bg₄
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ
        (fun z : OnePoint ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
      Bundle.instIsContMDiffRiemannianBundle g₄
    have hHerm₄ : J_op.IsRiemannianHermitian := fun z a b ↦ by
      change g₄.inner z (J_op z a) (J_op z b) = g₄.inner z a b
      rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner,
        SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner]
      exact SmoothTwoForm.invariant_iff.mp hσ₄.invariant z a (J_op z b)
    have hisom₄ : IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) (𝓡 2) Φ :=
      { contMDiff := Φ.contMDiff.of_le le_top
        isInvertible_mfderiv := fun z ↦ Φ.isLocalDiffeomorph.isInvertible_mfderiv (by simp) z
        inner_mfderiv := fun z a b ↦ by
          let a' : ℂ := a; let b' : ℂ := b
          change ⟪mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ z a',
            mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ z b'⟫ = g₄.inner z a' b'
          rw [OnePoint.inner_mfderiv_diffeomorphSphere,
            SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner, SmoothForm.eval₂_smul,
            smul_eq_mul, show J_op z b' = (Complex.I * b' : TangentSpace 𝓘(ℝ, ℂ) z) from
              SmoothAlmostComplexStructure.ofComplexManifold_apply z b'] }
    have hli_map : LinearIndependent ℝ
        ![mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ y w,
          mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ y (J_op y w)] := by
      rw [show ![mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ y w,
          mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ y (J_op y w)] =
          (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ y).toLinearMap ∘ ![w, J_op y w] by
        ext i; fin_cases i <;> rfl]
      exact (linearIndependent_self_apply_J hHerm₄ y hw).map' _
        (LinearMap.ker_eq_bot.mpr (hisom₄.isInvertible_mfderiv y).injective)
    rw [holomorphicSectionalCurvature_eq_sectionalCurvature hHerm₄,
      ← hisom₄.sectionalCurvature_mfderiv y w (J_op y w)]
    exact ((TauCeti.hasConstantSectionalCurvature_sphere (E := E₃)
      (n := 2)).hasSectionalCurvatureAt (Φ y)).sectionalCurvature_eq _ _ hli_map
  rw [hH₄]; norm_num

/-- Packaged existential `[Nontrivial]` witness for Tsukamoto's positive `H = 2 > 0` hypotheses. -/
theorem exists_onePoint_kahler_hsc_eq_two_witness :
    ∃ (M : Type) (_ : MetricSpace M) (_ : ChartedSpace ℂ M) (_ : IsManifold 𝓘(ℝ, ℂ) ∞ M)
      (_ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x))
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x))
      (_ : IsRiemannianManifold 𝓘(ℝ, ℂ) M) (_ : CompleteSpace M) (_ : ConnectedSpace M)
      (_ : CompactSpace M) (_ : Nontrivial M) (J : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) M),
      J.IsKahlerStructure ∧ ∀ (x : M) (v : TangentSpace 𝓘(ℝ, ℂ) x), v ≠ 0 →
        holomorphicSectionalCurvature J x v = 2 := by
  let hσ₂ := isKahler_onePoint_fubiniStudyForm.smul_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)
  let M₂ := WithMetric hσ₂.toContMDiffRiemannianMetric
  let _ : T2Space M₂ := (WithMetric.homeomorph hσ₂.toContMDiffRiemannianMetric).isEmbedding.t2Space
  obtain ⟨hnontriv, hcomp, hconn, hK, hH⟩ := onePoint_two_pi_fubiniStudy_hsc_eq_two
  let _ : LocallyCompactSpace M₂ := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, ℂ)
  let x₀ : M₂ := (WithMetric.equiv hσ₂.toContMDiffRiemannianMetric).symm ((0 : ℂ) : OnePoint ℂ)
  let _ : MetricSpace M₂ := TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℂ) M₂
  have _ : CompleteSpace M₂ :=
    (Manifold.completeSpace_iff_isGeodesicallyCompleteAt (I := 𝓘(ℝ, ℂ)) x₀).mpr
      (Manifold.isGeodesicallyCompleteAt_of_compactSpace (I := 𝓘(ℝ, ℂ)) x₀)
  exact ⟨M₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hconn, hcomp, hnontriv,
    hσ₂.withMetricComplexStructure, hK, hH⟩

/-- **Sharpness of `0 < c` in Tsukamoto's compactness theorem (flat `ℂ`)**: complete, connected,
Kähler, `H = 0` everywhere, yet `¬ CompactSpace ℂ`. -/
theorem complex_flat_kahler_hsc_eq_zero_and_not_compactSpace :
    let J := SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ
    Nontrivial ℂ ∧ CompleteSpace ℂ ∧ ConnectedSpace ℂ ∧
      IsRiemannianManifold 𝓘(ℝ, ℂ) ℂ ∧ J.IsKahlerStructure ∧
      (∀ (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z), holomorphicSectionalCurvature J z v = 0) ∧
      ¬ CompactSpace ℂ ∧
      ¬ (∀ (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z), v ≠ 0 →
          2 ≤ holomorphicSectionalCurvature J z v) := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ
  have hHerm : J.IsRiemannianHermitian := isRiemannianHermitian_ofComplexManifold_complex
  have hK : J.IsKahlerStructure := by
    refine ⟨hHerm, fun z u v ↦ ?_⟩
    set cov := leviCivitaConnection 𝓘(ℝ, ℂ) ℂ
    have hmc := isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℂ) (M := ℂ)
    rcases eq_or_ne v 0 with rfl | hv
    · exact (cov.hom cov J.toEndomorphism z u).map_zero
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set e : TangentSpace 𝓘(ℝ, ℂ) z := ‖v‖⁻¹ • v
      have he : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
      let b := hermitianOrthonormalBasisDimTwo hHerm Complex.finrank_real_complex z he
      have he0 : ⟪e, cov.hom cov J.toEndomorphism z u e⟫_ℝ = 0 := by
        linarith [hHerm.inner_hom_left hmc z u e e,
          real_inner_comm e (cov.hom cov J.toEndomorphism z u e)]
      have he1 : ⟪J z e, cov.hom cov J.toEndomorphism z u e⟫_ℝ = 0 := by
        have hskew := hHerm.inner_hom_left hmc z u e (J z e)
        rw [J.hom_apply_apply cov z u e, inner_neg_right, ← hHerm.inner_apply_left] at hskew
        linarith [real_inner_comm (J z e) (cov.hom cov J.toEndomorphism z u e),
          real_inner_comm e (J z (cov.hom cov J.toEndomorphism z u e))]
      have he_zero : cov.hom cov J.toEndomorphism z u e = 0 := by
        rw [← b.sum_repr' (cov.hom cov J.toEndomorphism z u e), Fin.sum_univ_two,
          show b 0 = e by simp [b, hermitianOrthonormalBasisDimTwo],
          show b 1 = J z e by simp [b, hermitianOrthonormalBasisDimTwo],
          he0, he1, zero_smul, zero_smul, add_zero]
      have hv_eq : v = ‖v‖ • e := by
        dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
      rw [hv_eq, (cov.hom cov J.toEndomorphism z u).map_smul, he_zero, smul_zero]
  have hH0 : ∀ (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z),
      holomorphicSectionalCurvature J z v = 0 := fun z v ↦ by
    rw [holomorphicSectionalCurvature_def,
      TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space]; simp
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, hK, hH0,
    not_compactSpace_iff.mpr inferInstance, fun hge ↦ ?_⟩
  let v : TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ) := (NormedSpace.fromTangentSpace (0 : ℂ)).symm (1 : ℂ)
  have hv : v ≠ 0 := fun h0 ↦ by
    have := congrArg (NormedSpace.fromTangentSpace (0 : ℂ)) h0; simp [v] at this
  have hle := hge (0 : ℂ) v hv; rw [hH0] at hle; norm_num at hle

end Witnesses
end TauCeti
end
