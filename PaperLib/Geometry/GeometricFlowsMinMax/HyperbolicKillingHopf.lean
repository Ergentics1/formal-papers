module

public import TauCeti.Geometry.Manifold.Riemannian.GeometricStructure.Hyperbolic

import PaperLib.Geometry.GeometricFlowsMinMax.SphericalSpaceForm
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.Covering.Criterion
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Ext
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric
import TauCeti.Geometry.Manifold.Riemannian.ModelGeometry.SimplyConnected
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Homotopy.Covering

/-!
# Negative-Curvature 3D Killing–Hopf Theorem

Proves under standard Lean axioms that every closed, connected, Hausdorff (`T3Space`) smooth
3-manifold carrying a smooth hyperbolic metric (`TauCeti.IsHyperbolic`) admits a complete Thurston
hyperbolic geometric structure (`TauCeti.HasGeometricStructure M .hyperbolic`).

## Main results

* `PaperLib.Geometry.GeometricFlowsMinMax.hasGeometricStructure_hyperbolic_of_isHyperbolic_aux`:
  Cartan–Hadamard + developing map + deck group proper discontinuity giving
  `HasGeometricStructure M .hyperbolic` from `IsHyperbolic (I := 𝓡 3) (M := M)`.
-/

public noncomputable section

open Bundle CovariantDerivative Function Manifold Metric Module Set TauCeti TauCeti.Manifold
  TopologicalSpace Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace PaperLib.Geometry.GeometricFlowsMinMax

private theorem le_sinh_of_nonneg {t : ℝ} (ht : 0 ≤ t) : t ≤ Real.sinh t := by
  have hmono : MonotoneOn (fun x : ℝ ↦ Real.sinh x - x) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Real.continuous_sinh.sub continuous_id).continuousOn
      (Real.differentiable_sinh.sub differentiable_id).differentiableOn
      fun x _ ↦ by
        have hd : HasDerivAt (fun z : ℝ ↦ Real.sinh z - z) (Real.cosh x - 1) x :=
          (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
        rw [hd.deriv]
        linarith [Real.one_le_cosh x]
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  simp only [Real.sinh_zero, sub_self] at h0
  linarith

private theorem one_le_curvatureSine_neg_sq (r : ℝ) : 1 ≤ curvatureSine (-(r ^ 2)) 1 := by
  by_cases hr : r = 0
  · simp [hr]
  · have hneg : -(r ^ 2) < 0 := neg_lt_zero.mpr (sq_pos_of_ne_zero hr)
    rw [curvatureSine_of_neg hneg, neg_neg, Real.sqrt_sq_eq_abs, mul_one,
      le_div_iff₀ (abs_pos.mpr hr), one_mul]
    exact le_sinh_of_nonneg (abs_nonneg r)

/-- **Cartan–Hadamard diffeomorphism** for a simply connected, geodesically complete smooth
Riemannian manifold of constant sectional curvature `-1`: at every basepoint `q`, the Riemannian
exponential map `exp_q : T_q X → X` is a global smooth diffeomorphism. -/
private def cartanHadamardExpDiffeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [T2Space X] [IsManifold I ∞ X]
    [SimplyConnectedSpace X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)]
    (hK : (leviCivitaConnection I X).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (-1))
    (q : X) (hdom : expDomain I X q = univ) :
    TangentSpace I q ≃ₘ^∞⟮𝓘(ℝ, TangentSpace I q), I⟯ X := by
  have hexp_sm : ContMDiff 𝓘(ℝ, TangentSpace I q) I ∞ (riemannianExp I X q) := by
    rw [← contMDiffOn_univ, ← hdom]
    exact contMDiffOn_riemannianExp q
  have hnorm_le (v w : TangentSpace I q) :
      ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I X q) v w‖ := by
    have hinner := inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt
      (I := I) (M := X) (p := q) (v := v) (κ := -1)
      (by rw [hdom]; exact mem_univ _)
      (fun _ _ ↦ hK.hasSectionalCurvatureAt _) w w
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at hinner
    have horth : ⟪(ℝ ∙ v).starProjection w, w - (ℝ ∙ v).starProjection w⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact Submodule.starProjection_inner_eq_zero _ _ (Submodule.coe_mem _)
    have hpyth : ‖w‖ ^ 2 =
        ‖(ℝ ∙ v).starProjection w‖ ^ 2 + ‖w - (ℝ ∙ v).starProjection w‖ ^ 2 := by
      have hw : w = (ℝ ∙ v).starProjection w + (w - (ℝ ∙ v).starProjection w) := by abel
      conv_lhs => rw [hw]
      rw [norm_add_sq_real, horth, mul_zero, add_zero]
    have hcs1 : 1 ≤ curvatureSine (-1 * ‖v‖ ^ 2) 1 := by
      simpa [neg_one_mul] using one_le_curvatureSine_neg_sq ‖v‖
    have hcs_sq : 1 ≤ curvatureSine (-1 * ‖v‖ ^ 2) 1 ^ 2 := by nlinarith
    have hsq : ‖w‖ ^ 2 ≤
        ‖mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I X q) v w‖ ^ 2 := by
      rw [hinner, hpyth]
      nlinarith [sq_nonneg ‖w - (ℝ ∙ v).starProjection w‖]
    nlinarith [norm_nonneg w,
      norm_nonneg (mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I X q) v w)]
  have hinv (v : TangentSpace I q) :
      (mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I X q) v).IsInvertible := by
    have hinj : Injective (mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I X q) v) := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      have hle := hnorm_le v w
      rw [hw, norm_zero] at hle
      exact norm_le_zero_iff.mp hle
    have hdim : finrank ℝ (TangentSpace 𝓘(ℝ, TangentSpace I q) v) =
        finrank ℝ (TangentSpace I (riemannianExp I X q v)) := rfl
    have hbij : Bijective (mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I X q) v).toLinearMap :=
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
    exact ⟨(LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv, rfl⟩
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, TangentSpace I q) I ∞ (riemannianExp I X q) :=
    isLocalDiffeomorph_of_mfderiv_eq hexp_sm (WithTop.coe_le_coe.mpr le_top) hinv
  have hcov : IsCoveringMap (riemannianExp I X q) :=
    isCoveringMap_of_norm_le_norm_mfderiv hloc fun v w ↦ hnorm_le v w
  have _ : Nonempty (TangentSpace I q) := ⟨0⟩
  have _ : PathConnectedSpace (TangentSpace I q) := inferInstance
  exact hloc.diffeomorphOfBijective ⟨hcov.injective, hcov.surjective⟩

private theorem cartanHadamardExpDiffeomorph_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [T2Space X] [IsManifold I ∞ X]
    [SimplyConnectedSpace X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)]
    (hK : (leviCivitaConnection I X).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (-1))
    (q : X) (hdom : expDomain I X q = univ) (v : TangentSpace I q) :
    cartanHadamardExpDiffeomorph hK q hdom v = riemannianExp I X q v := by
  dsimp only [cartanHadamardExpDiffeomorph]
  exact congrFun (IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _) v

private theorem cartanHadamardExpDiffeomorph_symm_self
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [T2Space X] [IsManifold I ∞ X]
    [SimplyConnectedSpace X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)]
    (hK : (leviCivitaConnection I X).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (-1))
    (q : X) (hdom : expDomain I X q = univ) :
    (cartanHadamardExpDiffeomorph hK q hdom).symm q = 0 := by
  exact (cartanHadamardExpDiffeomorph hK q hdom).injective <|
    ((cartanHadamardExpDiffeomorph hK q hdom).apply_symm_apply q).trans (by
      change q = (cartanHadamardExpDiffeomorph hK q hdom) 0
      rw [cartanHadamardExpDiffeomorph_apply, riemannianExp_zero])

/-- Developing map from a simply connected constant-curvature `-1` model `X` into any geodesically
complete constant-curvature `-1` smooth manifold `M`: `p = exp_{x₀} ∘ A ∘ (exp_{q₀})⁻¹` is a
global local Riemannian isometry with `p q₀ = x₀` and `dp_{q₀} = A`. -/
private theorem exists_localIsometry_from_cartanHadamard
    {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
    {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} [IX.Boundaryless]
    {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [T2Space X] [IsManifold IX ∞ X]
    [SimplyConnectedSpace X]
    [RiemannianBundle (fun x : X ↦ TangentSpace IX x)]
    [IsContMDiffRiemannianBundle IX ∞ EX (fun x : X ↦ TangentSpace IX x)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hKX : (leviCivitaConnection IX X).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection IX) (-1))
    (hKM : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (-1))
    (q₀ : X) (x₀ : M) (hdomX : expDomain IX X q₀ = univ) (hdomM : expDomain I M x₀ = univ)
    (A : TangentSpace IX q₀ ≃ₗᵢ[ℝ] TangentSpace I x₀) :
    let Φ := cartanHadamardExpDiffeomorph hKX q₀ hdomX
    let p : X → M := fun y ↦ riemannianExp I M x₀ (A (Φ.symm y))
    IsLocalRiemannianIsometry IX I p ∧
      p q₀ = x₀ ∧
      ∀ u : TangentSpace IX q₀, (mfderiv IX I p q₀ u : E) = (A u : E) := by
  let Φ := cartanHadamardExpDiffeomorph hKX q₀ hdomX
  let Aclm : TangentSpace IX q₀ →L[ℝ] TangentSpace I x₀ :=
    A.toContinuousLinearEquiv.toContinuousLinearMap
  let p : X → M := fun y ↦ riemannianExp I M x₀ (A (Φ.symm y))
  have hexpM : ContMDiff 𝓘(ℝ, TangentSpace I x₀) I ∞ (riemannianExp I M x₀) := by
    rw [← contMDiffOn_univ, ← hdomM]; exact contMDiffOn_riemannianExp x₀
  have hexpX : ContMDiff 𝓘(ℝ, TangentSpace IX q₀) IX ∞ (riemannianExp IX X q₀) := by
    rw [← contMDiffOn_univ, ← hdomX]; exact contMDiffOn_riemannianExp q₀
  have hp_sm : ContMDiff IX I ∞ p :=
    hexpM.comp (Aclm.contDiff.contMDiff.comp Φ.symm.contMDiff)
  have hdp_eq (y : X) (u : TangentSpace IX y) :
      mfderiv IX I p y u =
        mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (A (Φ.symm y))
          (A (mfderiv IX 𝓘(ℝ, TangentSpace IX q₀) Φ.symm y u)) := by
    have h1 := mfderiv_comp_apply y (hexpM.mdifferentiableAt (by simp))
      ((Aclm.contDiff.contMDiff.comp Φ.symm.contMDiff).mdifferentiableAt (by simp)) u
    have h2 : mfderiv IX 𝓘(ℝ, TangentSpace I x₀) (Aclm ∘ Φ.symm) y =
        Aclm.comp (mfderiv IX 𝓘(ℝ, TangentSpace IX q₀) Φ.symm y) :=
      (Aclm.hasMFDerivAt.comp y
        (Φ.symm.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    change mfderiv IX I (riemannianExp I M x₀ ∘ (Aclm ∘ Φ.symm)) y u = _
    rw [h1, h2]
    rfl
  have hdX_eq (y : X) (u : TangentSpace IX y) :
      (mfderiv 𝓘(ℝ, TangentSpace IX q₀) IX (riemannianExp IX X q₀) (Φ.symm y)
        (mfderiv IX 𝓘(ℝ, TangentSpace IX q₀) Φ.symm y u) : EX) = (u : EX) := by
    have hcomp : (riemannianExp IX X q₀) ∘ Φ.symm = id := by
      ext z
      rw [Function.comp_apply, ← cartanHadamardExpDiffeomorph_apply hKX q₀ hdomX,
        Φ.apply_symm_apply, id_eq]
    have h1 := mfderiv_comp_apply y (hexpX.mdifferentiableAt (by simp))
      (Φ.symm.contMDiff.mdifferentiableAt (by simp)) u
    rw [hcomp, mfderiv_id, ContinuousLinearMap.id_apply] at h1
    exact h1.symm
  have hinner_eq (y : X) (u w : TangentSpace IX y) :
      ⟪mfderiv IX I p y u, mfderiv IX I p y w⟫_ℝ = ⟪u, w⟫_ℝ := by
    let v : TangentSpace IX q₀ := Φ.symm y
    let u' : TangentSpace IX q₀ := mfderiv IX 𝓘(ℝ, TangentSpace IX q₀) Φ.symm y u
    let w' : TangentSpace IX q₀ := mfderiv IX 𝓘(ℝ, TangentSpace IX q₀) Φ.symm y w
    have hM := inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt (I := I) (M := M)
      (p := x₀) (v := A v) (κ := -1) (by rw [hdomM]; exact mem_univ _)
      (fun _ _ ↦ hKM.hasSectionalCurvatureAt _) (A u') (A w')
    have hX := inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt (I := IX) (M := X)
      (p := q₀) (v := v) (κ := -1) (by rw [hdomX]; exact mem_univ _)
      (fun _ _ ↦ hKX.hasSectionalCurvatureAt _) u' w'
    have hproj (z : TangentSpace IX q₀) :
        (ℝ ∙ A v).starProjection (A z) = A ((ℝ ∙ v).starProjection z) := by
      simp only [Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id_eq,
        LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map, map_smul]
    have hstep :
        ⟪mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (A v) (A u'),
          mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (A v) (A w')⟫_ℝ =
        ⟪mfderiv 𝓘(ℝ, TangentSpace IX q₀) IX (riemannianExp IX X q₀) v u',
          mfderiv 𝓘(ℝ, TangentSpace IX q₀) IX (riemannianExp IX X q₀) v w'⟫_ℝ := by
      rw [hM, hproj u', hproj w', ← map_sub A, ← map_sub A,
        LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map,
        LinearIsometryEquiv.norm_map, ← hX]
    have hinner_pt : ∀ (q : X), q = y → ∀ (a b : TangentSpace IX q),
        (a : EX) = (u : EX) → (b : EX) = (w : EX) → ⟪a, b⟫_ℝ = ⟪u, w⟫_ℝ := by
      rintro _ rfl a b ha hb
      exact congrArg₂ (inner ℝ) ha hb
    have hpt : riemannianExp IX X q₀ v = y :=
      (cartanHadamardExpDiffeomorph_apply hKX q₀ hdomX v).symm.trans (Φ.apply_symm_apply y)
    have hfinal :
        ⟪mfderiv 𝓘(ℝ, TangentSpace IX q₀) IX (riemannianExp IX X q₀) v u',
          mfderiv 𝓘(ℝ, TangentSpace IX q₀) IX (riemannianExp IX X q₀) v w'⟫_ℝ = ⟪u, w⟫_ℝ :=
      hinner_pt (riemannianExp IX X q₀ v) hpt _ _ (hdX_eq y u) (hdX_eq y w)
    rw [hdp_eq y u, hdp_eq y w]
    exact hstep.trans hfinal
  refine ⟨⟨hp_sm, fun y ↦ ?_, hinner_eq⟩, ?_, fun u ↦ ?_⟩
  · have hinj : Injective (mfderiv IX I p y) := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      have h0 := hinner_eq y u u
      rw [hu, inner_zero_left] at h0
      exact inner_self_eq_zero.mp h0.symm
    have hdim : finrank ℝ (TangentSpace IX y) = finrank ℝ (TangentSpace I (p y)) :=
      A.toLinearEquiv.finrank_eq
    have hbij : Bijective (mfderiv IX I p y).toLinearMap :=
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
    exact ⟨(LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv, rfl⟩
  · change riemannianExp I M x₀ (A (Φ.symm q₀)) = x₀
    rw [cartanHadamardExpDiffeomorph_symm_self, map_zero, riemannianExp_zero]
  · change (mfderiv IX I p q₀ u : E) = (A u : E)
    have h1 := congrArg (fun z : TangentSpace I (p q₀) ↦ (z : E)) (hdp_eq q₀ u)
    have h2 : (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (A (Φ.symm q₀))
        (A (mfderiv IX 𝓘(ℝ, TangentSpace IX q₀) Φ.symm q₀ u)) : E) =
        (A (mfderiv IX 𝓘(ℝ, TangentSpace IX q₀) Φ.symm q₀ u) : E) := by
      have hsym : Φ.symm q₀ = 0 := cartanHadamardExpDiffeomorph_symm_self hKX q₀ hdomX
      have hA0 : A (Φ.symm q₀) = 0 := by rw [hsym, map_zero]
      have h0 : ∀ (v : TangentSpace I x₀) (z : TangentSpace I x₀), v = 0 →
          (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) v z : E) = (z : E) := by
        rintro _ z rfl
        rw [mfderiv_riemannianExp_zero (I := I) (M := M) x₀]
        rfl
      exact h0 (A (Φ.symm q₀)) _ hA0
    have hu_eq : (mfderiv IX 𝓘(ℝ, TangentSpace IX q₀) Φ.symm q₀ u : EX) = (u : EX) := by
      have h0 := hdX_eq q₀ u
      have hsym : Φ.symm q₀ = 0 := cartanHadamardExpDiffeomorph_symm_self hKX q₀ hdomX
      have hzero : ∀ (v : TangentSpace IX q₀) (z : TangentSpace IX q₀), v = 0 →
          (mfderiv 𝓘(ℝ, TangentSpace IX q₀) IX (riemannianExp IX X q₀) v z : EX) = (z : EX) := by
        rintro _ z rfl
        rw [mfderiv_riemannianExp_zero (I := IX) (M := X) q₀]
        rfl
      exact (hzero (Φ.symm q₀) _ hsym).symm.trans h0
    have hA_eq : A (mfderiv IX 𝓘(ℝ, TangentSpace IX q₀) Φ.symm q₀ u) = A u :=
      congrArg A hu_eq
    exact h1.trans (h2.trans (congrArg (fun z : TangentSpace I x₀ ↦ (z : E)) hA_eq))

/-- Given any two points `y, x` in a simply connected geodesically complete constant-curvature `-1`
manifold `X` and any linear isometry `e : T_y X ≃ₗᵢ T_x X`, there exists a global Riemannian
isometry `γ : Isom IX X` with `γ y = x` and `dγ_y = e`. -/
private theorem exists_isom_with_mfderiv_of_cartanHadamard
    {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
    {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} [IX.Boundaryless]
    {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [T2Space X] [IsManifold IX ∞ X]
    [SimplyConnectedSpace X]
    [RiemannianBundle (fun x : X ↦ TangentSpace IX x)]
    [IsContMDiffRiemannianBundle IX ∞ EX (fun x : X ↦ TangentSpace IX x)]
    (hKX : (leviCivitaConnection IX X).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection IX) (-1))
    (hdom : ∀ q : X, expDomain IX X q = univ)
    (y x : X) (e : TangentSpace IX y ≃ₗᵢ[ℝ] TangentSpace IX x) :
    ∃ γ : Isom IX X,
      γ y = x ∧
      mfderiv IX IX γ y = e.toContinuousLinearEquiv.toContinuousLinearMap := by
  let Φy := cartanHadamardExpDiffeomorph hKX y (hdom y)
  let Φx := cartanHadamardExpDiffeomorph hKX x (hdom x)
  let d : X ≃ₘ^∞⟮IX, IX⟯ X :=
    (Φy.symm.trans e.toContinuousLinearEquiv.toDiffeomorph).trans Φx
  have hd_eq : (d : X → X) = fun z ↦ riemannianExp IX X x (e (Φy.symm z)) := by
    ext z
    change Φx (e (Φy.symm z)) = riemannianExp IX X x (e (Φy.symm z))
    exact cartanHadamardExpDiffeomorph_apply hKX x (hdom x) (e (Φy.symm z))
  obtain ⟨hisom, hval, hder⟩ := exists_localIsometry_from_cartanHadamard
    hKX hKX y x (hdom y) (hdom x) e
  let γ : Isom IX X :=
    { toDiffeomorph := d
      inner_mfderiv' := fun z v w ↦ by
        have h := hisom.inner_mfderiv z v w
        have hstep : ∀ (f g : X → X), f = g →
            ⟪mfderiv IX IX f z v, mfderiv IX IX f z w⟫_ℝ = ⟪v, w⟫_ℝ →
            ⟪mfderiv IX IX g z v, mfderiv IX IX g z w⟫_ℝ = ⟪v, w⟫_ℝ := by
          rintro f _ rfl hf; exact hf
        exact hstep _ (d : X → X) hd_eq.symm h }
  refine ⟨γ, ?_, ?_⟩
  · change d y = x
    rw [hd_eq]; exact hval
  · ext u
    change (mfderiv IX IX (d : X → X) y u : EX) = (e u : EX)
    have hstep : ∀ (f g : X → X), f = g →
        (mfderiv IX IX f y u : EX) = (e u : EX) →
        (mfderiv IX IX g y u : EX) = (e u : EX) := by
      rintro f _ rfl hf; exact hf
    exact hstep _ (d : X → X) hd_eq.symm (hder u)

/-- Any free subgroup `Γ ≤ Isom(X)` acting as deck transformations of a covering map `p : X → Y`
onto a locally connected Hausdorff space `Y` acts properly discontinuously on `X`. -/
private theorem properlyDiscontinuous_of_deck_isCoveringMap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyConnectedSpace Y]
    {p : X → Y} (hcov : IsCoveringMap p)
    (Γ : Subgroup (Isom I X))
    (hdeck : ∀ γ ∈ Γ, ∀ x, p (γ x) = p x)
    (hfree : ∀ γ ∈ Γ, ∀ x, γ x = x → γ = 1)
    {K₁ K₂ : Set X} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    {γ : Γ | (γ.1 '' K₁ ∩ K₂).Nonempty}.Finite := by
  have hpair (x y : X) :
      ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧
        {γ : Γ | (γ.1 '' U ∩ V).Nonempty}.Finite := by
    by_cases hpxy : p x = p y
    · have he := hcov (p y)
      have _ : Nonempty (p ⁻¹' {p y}) := ⟨⟨y, rfl⟩⟩
      have _ : DiscreteTopology (p ⁻¹' {p y}) := he.discreteTopology_fiber
      let t := he.toTrivialization
      let e := t.toOpenPartialHomeomorph
      have hpy_base : p y ∈ t.baseSet := he.mem_toTrivialization_baseSet
      obtain ⟨W, ⟨hW_open, hpyW, hW_conn⟩, hW_sub⟩ :=
        (LocallyConnectedSpace.open_connected_basis (p y)).mem_iff.mp
          (t.open_baseSet.mem_nhds hpy_base)
      let i_x := (e x).2
      let i_y := (e y).2
      have hx_src : x ∈ e.source := by
        change x ∈ t.source; rw [t.source_eq, mem_preimage, hpxy]; exact hpy_base
      have hy_src : y ∈ e.source := by
        change y ∈ t.source; rw [t.source_eq, mem_preimage]; exact hpy_base
      let Ux : Set X := e.source ∩ e ⁻¹' (W ×ˢ {i_x})
      let Vy : Set X := e.source ∩ e ⁻¹' (W ×ˢ {i_y})
      have hUx_open : IsOpen Ux :=
        e.continuousOn.isOpen_inter_preimage e.open_source (hW_open.prod (isOpen_discrete _))
      have hVy_open : IsOpen Vy :=
        e.continuousOn.isOpen_inter_preimage e.open_source (hW_open.prod (isOpen_discrete _))
      have hxUx : x ∈ Ux := ⟨hx_src, by
        rw [mem_preimage, mem_prod, mem_singleton_iff]
        exact ⟨by rw [t.proj_toFun x hx_src, hpxy]; exact hpyW, rfl⟩⟩
      have hyVy : y ∈ Vy := ⟨hy_src, by
        rw [mem_preimage, mem_prod, mem_singleton_iff]
        exact ⟨by rw [t.proj_toFun y hy_src]; exact hpyW, rfl⟩⟩
      have hUx_eq : Ux = e.symm '' (W ×ˢ {i_x}) := by
        ext z
        constructor
        · rintro ⟨hz_src, hz_img⟩
          exact ⟨e z, hz_img, e.left_inv hz_src⟩
        · rintro ⟨⟨w, j⟩, ⟨hwW, rfl⟩, rfl⟩
          have hmem_t : (w, i_x) ∈ e.target := by
            change (w, i_x) ∈ t.target; rw [t.target_eq]; exact ⟨hW_sub hwW, mem_univ _⟩
          exact ⟨e.map_target hmem_t, by rw [mem_preimage, e.right_inv hmem_t]; exact ⟨hwW, rfl⟩⟩
      have hUx_conn : IsConnected Ux := by
        rw [hUx_eq]
        have hWsub_t : W ×ˢ {i_x} ⊆ e.target := by
          rintro ⟨w, j⟩ ⟨hwW, rfl⟩
          change (w, i_x) ∈ t.target; rw [t.target_eq]; exact ⟨hW_sub hwW, mem_univ _⟩
        exact (hW_conn.prod isConnected_singleton).image e.symm (e.continuousOn_invFun.mono hWsub_t)
      have hp_inj_Vy : InjOn p Vy := by
        intro a ha b hb hab
        have hta : e a = (p a, i_y) := Prod.ext (t.proj_toFun a ha.1) ha.2.2
        have htb : e b = (p b, i_y) := Prod.ext (t.proj_toFun b hb.1) hb.2.2
        exact e.injOn ha.1 hb.1 (by rw [hta, htb, hab])
      refine ⟨Ux, Vy, hUx_open, hVy_open, hxUx, hyVy, ?_⟩
      refine Set.Subsingleton.finite fun γ₁ hγ₁ γ₂ hγ₂ ↦ ?_
      have hmap (γ : Γ) (hγ : (γ.1 '' Ux ∩ Vy).Nonempty) : γ.1 x ∈ Vy := by
        obtain ⟨z, ⟨u, hu, hzu⟩, hzVy⟩ := hγ
        have hγ_src : γ.1 '' Ux ⊆ e.source := by
          rintro _ ⟨a, ha, rfl⟩
          change γ.1 a ∈ t.source
          rw [t.source_eq, mem_preimage, hdeck γ.1 γ.2 a]
          have : p a ∈ W := by rw [← t.proj_toFun a ha.1]; exact ha.2.1
          exact hW_sub this
        have hconn_im : IsConnected (γ.1 '' Ux) :=
          hUx_conn.image γ.1 γ.1.toDiffeomorph.continuous.continuousOn
        have hconst : ∀ a ∈ Ux, (e (γ.1 a)).2 = i_y := by
          have hcont2 : ContinuousOn (fun w ↦ (e w).2) (γ.1 '' Ux) :=
            continuous_snd.comp_continuousOn (e.continuousOn.mono hγ_src)
          have hconn_fib : IsConnected ((fun w ↦ (e w).2) '' (γ.1 '' Ux)) :=
            hconn_im.image _ hcont2
          have hsub : IsPreconnected ((fun w ↦ (e w).2) '' (γ.1 '' Ux)) := hconn_fib.isPreconnected
          intro a ha
          have h1 : (e (γ.1 a)).2 ∈ (fun w ↦ (e w).2) '' (γ.1 '' Ux) :=
            ⟨γ.1 a, ⟨a, ha, rfl⟩, rfl⟩
          have h2 : i_y ∈ (fun w ↦ (e w).2) '' (γ.1 '' Ux) :=
            ⟨z, ⟨u, hu, hzu⟩, hzVy.2.2⟩
          by_contra hne
          obtain ⟨_, _, hw1, hw2⟩ := hsub ({i_y} : Set _) ({i_y}ᶜ)
            (isOpen_discrete _) (isOpen_discrete _) (by rw [union_compl_self]; exact subset_univ _)
            ⟨i_y, h2, rfl⟩ ⟨(e (γ.1 a)).2, h1, hne⟩
          exact hw2 hw1
        refine ⟨hγ_src ⟨x, hxUx, rfl⟩, ?_, hconst x hxUx⟩
        rw [t.proj_toFun (γ.1 x) (hγ_src ⟨x, hxUx, rfl⟩), hdeck γ.1 γ.2 x, hpxy]
        exact hpyW
      have h1 : γ₁.1 x ∈ Vy := hmap γ₁ hγ₁
      have h2 : γ₂.1 x ∈ Vy := hmap γ₂ hγ₂
      have heqx : γ₁.1 x = γ₂.1 x :=
        hp_inj_Vy h1 h2 ((hdeck γ₁.1 γ₁.2 x).trans (hdeck γ₂.1 γ₂.2 x).symm)
      have hfix : (γ₂⁻¹ * γ₁).1 x = x := by
        change (γ₂.1⁻¹ * γ₁.1) x = x
        rw [RiemannianIsometry.mul_apply, heqx, ← RiemannianIsometry.mul_apply,
          inv_mul_cancel, RiemannianIsometry.one_apply]
      have h1' := hfree (γ₂⁻¹ * γ₁).1 (γ₂⁻¹ * γ₁).2 x hfix
      exact (inv_mul_eq_one.mp (Subtype.ext h1')).symm
    · obtain ⟨W₁, W₂, hW₁, hW₂, hpx, hpy, hdisj⟩ := t2_separation hpxy
      refine ⟨p ⁻¹' W₁, p ⁻¹' W₂, hW₁.preimage hcov.continuous, hW₂.preimage hcov.continuous,
        hpx, hpy, ?_⟩
      have hemp : {γ : Γ | (γ.1 '' (p ⁻¹' W₁) ∩ p ⁻¹' W₂).Nonempty} = ∅ := by
        ext γ
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_nonempty_iff_eq_empty]
        ext z
        simp only [mem_inter_iff, mem_image, mem_preimage, mem_empty_iff_false, iff_false]
        rintro ⟨⟨a, ha, rfl⟩, hz⟩
        rw [hdeck γ.1 γ.2 a] at hz
        exact Set.disjoint_left.mp hdisj ha hz
      rw [hemp]
      exact finite_empty
  choose U V hUo hVo hxU hyV hfin using hpair
  have hcovProd : K₁ ×ˢ K₂ ⊆ ⋃ p ∈ K₁ ×ˢ K₂, U p.1 p.2 ×ˢ V p.1 p.2 :=
    fun p hp ↦ mem_biUnion hp ⟨hxU p.1 p.2, hyV p.1 p.2⟩
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
    (hK₁.prod hK₂).elim_finite_subcover_image (fun p _ ↦ (hUo p.1 p.2).prod (hVo p.1 p.2)) hcovProd
  refine (ht_fin.biUnion fun p _ ↦ hfin p.1 p.2).subset fun γ hγ ↦ ?_
  obtain ⟨y, ⟨x, hxK₁, hxy⟩, hyK₂⟩ := hγ
  have hxy_mem : (x, y) ∈ K₁ ×ˢ K₂ := ⟨hxK₁, hyK₂⟩
  obtain ⟨p, hp_t, hxU_p, hyV_p⟩ := mem_iUnion₂.mp (ht_cov hxy_mem)
  exact mem_biUnion hp_t ⟨y, ⟨x, hxU_p, hxy⟩, hyV_p⟩

private theorem hasGeometricStructure_of_isQuotientMap_fun {M : Type*} [TopologicalSpace M]
    (G : ModelGeometry) (Γ : Subgroup (Isom G.model G.Space))
    (hfree : ∀ g ∈ Γ, ∀ x : G.Space, g x = x → g = 1)
    (hpd : ∀ K₁ K₂ : Set G.Space, IsCompact K₁ → IsCompact K₂ →
      {g : Γ | (g.1 '' K₁ ∩ K₂).Nonempty}.Finite)
    {p : G.Space → M} (hp : Topology.IsQuotientMap p)
    (hfib : ∀ x y : G.Space, p x = p y ↔ ∃ g ∈ Γ, g y = x) :
    HasGeometricStructure M G := by
  have _ : IsCancelSMul Γ G.Space :=
    ⟨fun {g₁ g₂ x} h ↦ by
      have h' : g₁.1 x = g₂.1 x := h
      have hfix : (g₂⁻¹ * g₁).1 x = x := by
        change (g₂.1⁻¹ * g₁.1) x = x
        rw [RiemannianIsometry.mul_apply, h', ← RiemannianIsometry.mul_apply,
          inv_mul_cancel, RiemannianIsometry.one_apply]
      have h1 := hfree (g₂⁻¹ * g₁).1 (g₂⁻¹ * g₁).2 x hfix
      exact (inv_mul_eq_one.mp (Subtype.ext h1)).symm⟩
  have _ : ProperlyDiscontinuousSMul Γ G.Space := ⟨fun {K₁ K₂} h₁ h₂ ↦ hpd K₁ K₂ h₁ h₂⟩
  exact (hasGeometricStructure_iff_exists_isQuotientMap (M := M) (G := G)).mpr
    ⟨Γ, inferInstance, inferInstance, p, hp, fun x y ↦ by
      rw [hfib]
      exact ⟨fun ⟨g, hg, hgx⟩ ↦ ⟨⟨g, hg⟩, hgx⟩, fun ⟨g, hgx⟩ ↦ ⟨g.1, g.2, hgx⟩⟩⟩

private abbrev H3Space : Type := UpperHalfSpace (EuclideanSpace ℝ (Fin 2))
private abbrev H3ModelSpace : Type := WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)
private abbrev H3Model : ModelWithCorners ℝ H3ModelSpace H3ModelSpace := 𝓘(ℝ, H3ModelSpace)

private theorem expDomain_hyperbolic_eq_univ (q : H3Space) :
    expDomain H3Model H3Space q = univ := by
  let _ : MetricSpace H3Space := MetricSpace.ofRiemannianMetric H3Model H3Space
  have _ : IsRiemannianManifold H3Model H3Space := ⟨fun _ _ ↦ rfl⟩
  have _ : CompleteSpace H3Space := UpperHalfSpace.completeSpace_of_riemannianMetric
  exact expDomain_eq_univ_of_completeSpace q

/-- **Negative-curvature 3D Killing–Hopf theorem (under standard Lean axioms):** every compact,
connected, Hausdorff (`T3Space`) smooth 3-manifold `M` carrying a hyperbolic metric
(`IsHyperbolic (I := 𝓡 3) (M := M)`) admits a complete Thurston hyperbolic geometric structure
(`HasGeometricStructure M .hyperbolic`). -/
theorem hasGeometricStructure_hyperbolic_of_isHyperbolic_aux
    {M : Type*} [TopologicalSpace M] [T3Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hHyp : IsHyperbolic (I := 𝓡 3) (M := M)) :
    HasGeometricStructure M .hyperbolic := by
  obtain ⟨hM⟩ := isHyperbolic_iff.mp hHyp
  let g := hM.metric
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M ↦ TangentSpace (𝓡 3) x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have hK : (leviCivitaConnection (𝓡 3) M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡 3)) (-1) :=
    CovariantDerivative.hasConstantSectionalCurvature_of_curvatureTensor_eq_smul_inner_sub
      (leviCivitaConnection (𝓡 3) M) (isMetricCompatible_leviCivitaConnection (𝓡 3)) (-1)
      (hM.curvature.curvatureTensor_eq g (-1))
  let q₀ : H3Space := UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) one_pos
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have hdim_eq : finrank ℝ (TangentSpace H3Model q₀) = finrank ℝ (TangentSpace (𝓡 3) x₀) := by
    change finrank ℝ H3ModelSpace = finrank ℝ (EuclideanSpace ℝ (Fin 3))
    rw [finrank_euclideanSpace_fin,
      (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)).finrank_eq,
      Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  let A : TangentSpace H3Model q₀ ≃ₗᵢ[ℝ] TangentSpace (𝓡 3) x₀ :=
    (stdOrthonormalBasis ℝ (TangentSpace H3Model q₀)).repr.trans
      ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdim_eq)).trans
        (stdOrthonormalBasis ℝ (TangentSpace (𝓡 3) x₀)).repr.symm)
  have _ : SimplyConnectedSpace H3Space :=
    (inferInstance : SimplyConnectedSpace ModelGeometry.hyperbolic.Space)
  have hp_spec := exists_localIsometry_from_cartanHadamard
    (IX := H3Model) (X := H3Space) (I := 𝓡 3) (M := M)
    UpperHalfSpace.hasConstantSectionalCurvature hK q₀ x₀
    (expDomain_hyperbolic_eq_univ q₀) (expDomain_eq_univ_of_compactSpace x₀) A
  let p : H3Space → M :=
    fun y ↦ riemannianExp (𝓡 3) M x₀
      (A ((cartanHadamardExpDiffeomorph UpperHalfSpace.hasConstantSectionalCurvature
        q₀ (expDomain_hyperbolic_eq_univ q₀)).symm y))
  have hp_isom : IsLocalRiemannianIsometry H3Model (𝓡 3) p := hp_spec.1
  have hcov : IsCoveringMap p := by
    let _ : MetricSpace H3Space := MetricSpace.ofRiemannianMetric H3Model H3Space
    have _ : IsRiemannianManifold H3Model H3Space := ⟨fun _ _ ↦ rfl⟩
    have _ : CompleteSpace H3Space := UpperHalfSpace.completeSpace_of_riemannianMetric
    exact hp_isom.isCoveringMap_of_completeSpace
  have _ : Nonempty H3Space := ⟨q₀⟩
  have hsurj : Surjective p := hcov.surjective
  let Γ : Subgroup (Isom H3Model H3Space) :=
    { carrier := {γ : Isom H3Model H3Space | ∀ z, p (γ z) = p z}
      one_mem' := fun z ↦ by rw [RiemannianIsometry.one_apply]
      mul_mem' := fun {γ₁ γ₂} h₁ h₂ z ↦ by rw [RiemannianIsometry.mul_apply, h₁, h₂]
      inv_mem' := fun {γ} h z ↦ (h (γ⁻¹ z)).symm.trans (by
        rw [← RiemannianIsometry.mul_apply, mul_inv_cancel, RiemannianIsometry.one_apply]) }
  have hfree : ∀ γ ∈ Γ, ∀ y : H3Space, γ y = y → γ = 1 := by
    intro γ hγ y hfix
    have hfix1 : γ y = (1 : Isom H3Model H3Space) y := by rw [hfix, RiemannianIsometry.one_apply]
    have hcomp : p ∘ γ = p := funext hγ
    have hmf_one : mfderiv H3Model H3Model (1 : Isom H3Model H3Space) y =
        ContinuousLinearMap.id ℝ (TangentSpace H3Model y) := by
      have h1 : (⇑(1 : Isom H3Model H3Space) : H3Space → H3Space) = id :=
        funext RiemannianIsometry.one_apply
      rw [h1, mfderiv_id]
    have hmf_eq : mfderiv H3Model H3Model γ y =
        mfderiv H3Model H3Model (1 : Isom H3Model H3Space) y := by
      ext v
      apply hp_isom.mfderiv_injective y
      have h1 := mfderiv_comp_apply y (hp_isom.mdifferentiableAt (γ y))
        (γ.isLocalRiemannianIsometry.mdifferentiableAt y) v
      rw [hcomp] at h1
      have hγy : mfderiv H3Model (𝓡 3) p (γ y) (mfderiv H3Model H3Model γ y v) =
          mfderiv H3Model (𝓡 3) p y (mfderiv H3Model H3Model γ y v) := by
        generalize (mfderiv H3Model H3Model γ y v) = w; rw [hfix]
      rw [← hγy, ← h1, hmf_one]; rfl
    exact RiemannianIsometry.ext_of_mfderiv_eq γ 1 hfix1 hmf_eq
  have _ : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have hpd : ∀ K₁ K₂ : Set H3Space, IsCompact K₁ → IsCompact K₂ →
      {γ : Γ | (γ.1 '' K₁ ∩ K₂).Nonempty}.Finite :=
    fun K₁ K₂ hK₁ hK₂ ↦
      properlyDiscontinuous_of_deck_isCoveringMap hcov Γ (fun _ hγ ↦ hγ) hfree hK₁ hK₂
  have hfib : ∀ x y : H3Space, p x = p y ↔ ∃ γ ∈ Γ, γ y = x := by
    intro x y
    constructor
    · intro hpxy
      obtain ⟨ex, hex⟩ := hp_isom.exists_linearIsometryEquiv_eq_mfderiv x
      obtain ⟨ey, hey⟩ := hp_isom.exists_linearIsometryEquiv_eq_mfderiv y
      have hex' : ∀ u, mfderiv H3Model (𝓡 3) p x u = ex u := fun u ↦ (hex u).symm
      have hey' : ∀ u, mfderiv H3Model (𝓡 3) p y u = ey u := fun u ↦ (hey u).symm
      generalize hzx : p x = zx at ex hex hex' hpxy
      generalize hzy : p y = zy at ey hey hey' hpxy
      subst hpxy
      let e : TangentSpace H3Model y ≃ₗᵢ[ℝ] TangentSpace H3Model x := ey.trans ex.symm
      obtain ⟨γ, hγy, hγmf⟩ := exists_isom_with_mfderiv_of_cartanHadamard
        (IX := H3Model) (X := H3Space) UpperHalfSpace.hasConstantSectionalCurvature
        expDomain_hyperbolic_eq_univ y x e
      have hcomp_eq : p ∘ γ = p := by
        apply (hp_isom.comp γ.isLocalRiemannianIsometry).eq_of_mfderiv_eq hp_isom
          (show p (γ y) = p y by rw [hγy, hzx, hzy])
        have h1 := mfderiv_comp y (hp_isom.mdifferentiableAt (γ y))
          (γ.isLocalRiemannianIsometry.mdifferentiableAt y)
        rw [h1, hγmf]
        ext v
        have h2 : (mfderiv H3Model (𝓡 3) p (γ y) (e v) : EuclideanSpace ℝ (Fin 3)) =
            (mfderiv H3Model (𝓡 3) p x (e v) : EuclideanSpace ℝ (Fin 3)) := by
          generalize (e v) = w; rw [hγy]
        have h3 : (mfderiv H3Model (𝓡 3) p x (e v) : EuclideanSpace ℝ (Fin 3)) =
            (ey v : EuclideanSpace ℝ (Fin 3)) := by
          have := hex' (e v)
          simp only [e, LinearIsometryEquiv.trans_apply,
            LinearIsometryEquiv.apply_symm_apply] at this
          exact this
        exact h2.trans (h3.trans (hey' v).symm)
      exact ⟨γ, fun z ↦ congrFun hcomp_eq z, hγy⟩
    · rintro ⟨γ, hγ, rfl⟩
      exact hγ y
  exact hasGeometricStructure_of_isQuotientMap_fun .hyperbolic Γ hfree hpd
    (hcov.isQuotientMap hsurj) hfib

end PaperLib.Geometry.GeometricFlowsMinMax

end
