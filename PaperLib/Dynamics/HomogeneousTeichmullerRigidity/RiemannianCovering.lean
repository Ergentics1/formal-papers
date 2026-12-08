module

public import PaperLib.Topology.GeometricManifolds.MetricCompleteness
public import TauCeti.Geometry.Manifold.Riemannian.Covering.Criterion
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Metric
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Nonsingular
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.RadialLength
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness

/-!
# Riemannian Covering Maps, Interior Models, and the Global Exponential Diffeomorphism of `ℍⁿ`

This module establishes the foundational Riemannian covering theory used for Killing–Hopf
uniformization of complete hyperbolic manifolds:

1. **Interior model transport (`TauCeti.WithInteriorCharts`)**: any smooth boundaryless manifold
   `[BoundarylessManifold I M]` modeled on an arbitrary `ModelWithCorners ℝ E H` (without
   assuming `[I.Boundaryless]`) carries an equivalent smooth manifold structure modeled on
   `𝓘(ℝ, E)`, via the restriction of every chart to `I ⁻¹' interior (range I)`, together with a
   canonical smooth diffeomorphism `M ≃ₘ^∞⟮I, 𝓘(ℝ, E)⟯ WithInteriorCharts I M` and transport of
   `HyperbolicMetric` as a global Riemannian isometry.
2. **Local Lipschitz star-shapedness**: every smooth finite-dimensional boundaryless Riemannian
   manifold equipped with its Riemannian metric satisfies `Metric.IsLocallyLipschitzStarShaped`,
   witnessed by geodesic radial contractions on normal balls.
3. **Riemannian covering theorem**: every `IsLocalRiemannianIsometry` between smooth
   finite-dimensional boundaryless Riemannian manifolds is a `Metric.IsLocalMetricIsometry`.
   Consequently, when the domain is complete and connected, it is a surjective covering map
   (`IsCoveringMap`), and when the target is also simply connected, it upgrades to a global
   `RiemannianIsometry`.
4. **Global exponential diffeomorphism of `UpperHalfSpace E`**: pulling back the hyperbolic metric
   along `exp_p : T_p ℍⁿ → ℍⁿ` yields a complete Riemannian metric dominating the Euclidean
   metric (since `curvatureSine (-r²) 1 ≥ 1`), so `exp_p` is a global smooth diffeomorphism
   `TauCeti.upperHalfSpaceExpDiffeomorph`.

## Main declarations

- `TauCeti.WithInteriorCharts`, `TauCeti.WithInteriorCharts.diffeomorph`,
  `TauCeti.WithInteriorCharts.pullbackHyperbolicMetric`,
  `TauCeti.WithInteriorCharts.riemannianIsometry`.
- `TauCeti.isLocallyLipschitzStarShaped_of_riemannian`.
- `TauCeti.IsLocalRiemannianIsometry.isLocalMetricIsometry`,
  `TauCeti.IsLocalRiemannianIsometry.toRiemannianIsometry`.
- `TauCeti.expandingDiffeomorph`, `TauCeti.expDomain_upperHalfSpace_eq_univ`,
  `TauCeti.upperHalfSpaceExpDiffeomorph`.
-/

@[expose] public section

noncomputable section

open Bundle Filter Manifold Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal

namespace TauCeti

/-! ### 1. Interior model transport for `[BoundarylessManifold I M]` -/

section WithInteriorCharts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- The canonical open partial homeomorphism identifying `I ⁻¹' interior (range I) ⊆ H` with the
open set `interior (range I) ⊆ E`. -/
def interiorModelChart : OpenPartialHomeomorph H E where
  toFun := I
  invFun := I.symm
  source := I ⁻¹' interior (range I)
  target := interior (range I)
  map_source' _ hx := hx
  map_target' e he := by
    change I (I.symm e) ∈ interior (range I)
    rwa [I.right_inv (interior_subset he)]
  left_inv' h _ := I.left_inv h
  right_inv' e he := I.right_inv (interior_subset he)
  open_source := isOpen_interior.preimage I.continuous
  open_target := isOpen_interior
  continuousOn_toFun := I.continuous.continuousOn
  continuousOn_invFun := I.continuous_symm.continuousOn

@[simp]
theorem interiorModelChart_apply (h : H) : interiorModelChart I h = I h := rfl

@[simp]
theorem interiorModelChart_symm_apply (e : E) : (interiorModelChart I).symm e = I.symm e := rfl

@[simp]
theorem interiorModelChart_source : (interiorModelChart I).source = I ⁻¹' interior (range I) :=
  rfl

@[simp]
theorem interiorModelChart_target : (interiorModelChart I).target = interior (range I) := rfl

/-- A copy of a boundaryless manifold `M` modeled on `I`, re-charted onto the boundaryless vector
space model `𝓘(ℝ, E)` by composing every chart with `interiorModelChart I`. -/
structure WithInteriorCharts (_I : ModelWithCorners ℝ E H) (M : Type*) where
  /-- Convert a point of `M` to `WithInteriorCharts I M`. -/
  toWithInteriorCharts ::
  /-- Recover the underlying point of `M`. -/
  ofWithInteriorCharts : M

namespace WithInteriorCharts

variable (M : Type*)

/-- The tautological equivalence `M ≃ WithInteriorCharts I M`. -/
def equiv : M ≃ WithInteriorCharts I M where
  toFun := toWithInteriorCharts
  invFun := ofWithInteriorCharts
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equiv_apply (x : M) : equiv I M x = toWithInteriorCharts x := rfl

@[simp]
theorem equiv_symm_apply (x : WithInteriorCharts I M) :
    (equiv I M).symm x = x.ofWithInteriorCharts := rfl

variable [TopologicalSpace M]

instance : TopologicalSpace (WithInteriorCharts I M) :=
  TopologicalSpace.induced ofWithInteriorCharts ‹TopologicalSpace M›

/-- The tautological homeomorphism `M ≃ₜ WithInteriorCharts I M`. -/
def homeomorph : M ≃ₜ WithInteriorCharts I M where
  toEquiv := equiv I M
  continuous_toFun := continuous_induced_rng.mpr continuous_id
  continuous_invFun := continuous_induced_dom

@[simp]
theorem homeomorph_apply (x : M) : homeomorph I M x = toWithInteriorCharts x := rfl

@[simp]
theorem homeomorph_symm_apply (x : WithInteriorCharts I M) :
    (homeomorph I M).symm x = x.ofWithInteriorCharts := rfl

instance [T2Space M] : T2Space (WithInteriorCharts I M) := (homeomorph I M).t2Space

instance [T3Space M] : T3Space (WithInteriorCharts I M) := (homeomorph I M).t3Space

instance [PreconnectedSpace M] : PreconnectedSpace (WithInteriorCharts I M) := by
  refine ⟨?_⟩
  have h := isPreconnected_univ.image (homeomorph I M) (homeomorph I M).continuous.continuousOn
  rwa [Set.image_univ, (homeomorph I M).surjective.range_eq] at h

instance [ConnectedSpace M] : ConnectedSpace (WithInteriorCharts I M) :=
  (homeomorph I M).surjective.connectedSpace (homeomorph I M).continuous

instance [LindelofSpace M] : LindelofSpace (WithInteriorCharts I M) := by
  refine ⟨?_⟩
  have h := isLindelof_univ.image (homeomorph I M).continuous
  rwa [Set.image_univ, (homeomorph I M).surjective.range_eq] at h

variable [ChartedSpace H M]

/-- Lift a chart `c` of `M` into `H` to a chart of `WithInteriorCharts I M` into `E`. -/
def liftChart (c : OpenPartialHomeomorph M H) : OpenPartialHomeomorph (WithInteriorCharts I M) E :=
  ((homeomorph I M).symm.toOpenPartialHomeomorph.trans c).trans (interiorModelChart I)

/-- The re-charted `ChartedSpace E` structure on `WithInteriorCharts I M`, obtained by composing
every chart of `M` with `interiorModelChart I`. -/
instance instChartedSpace [BoundarylessManifold I M] : ChartedSpace E (WithInteriorCharts I M) where
  atlas := liftChart I M '' atlas H M
  chartAt x := liftChart I M (chartAt H x.ofWithInteriorCharts)
  mem_chart_source x := by
    refine ⟨⟨trivial, mem_chart_source H x.ofWithInteriorCharts⟩, ?_⟩
    have hint : I.IsInteriorPoint x.ofWithInteriorCharts := BoundarylessManifold.isInteriorPoint
    exact interior_mono (extChartAt_target_subset_range x.ofWithInteriorCharts)
      ((I.isInteriorPoint_iff).mp hint)
  chart_mem_atlas x :=
    ⟨chartAt H x.ofWithInteriorCharts, chart_mem_atlas H x.ofWithInteriorCharts, rfl⟩

/-- Transition maps between lifted charts lie in `contDiffGroupoid n 𝓘(ℝ, E)`. -/
theorem trans_mem_contDiffGroupoid {n : ℕ∞ω} [IsManifold I n M]
    {c d : OpenPartialHomeomorph M H} (hc : c ∈ atlas H M) (hd : d ∈ atlas H M) :
    (liftChart I M c).symm.trans (liftChart I M d) ∈ contDiffGroupoid n 𝓘(ℝ, E) := by
  have hcompat := HasGroupoid.compatible (G := contDiffGroupoid n I) hc hd
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hcompat ⊢
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.id_comp, Function.comp_id, preimage_id_eq, id_eq, range_id, inter_univ] at hcompat ⊢
  constructor
  · have hsub : ((liftChart I M c).symm.trans (liftChart I M d)).source ⊆
        I.symm ⁻¹' (c.symm.trans d).source ∩ range I := by
      intro v hv
      rcases hv with ⟨⟨hv_int, hvc, _⟩, ⟨_, hvd⟩, _⟩
      exact ⟨⟨hvc, hvd⟩, interior_subset hv_int⟩
    exact (hcompat.1.mono hsub).congr fun _ _ ↦ rfl
  · have hsub : ((liftChart I M c).symm.trans (liftChart I M d)).target ⊆
        I.symm ⁻¹' (c.symm.trans d).target ∩ range I := by
      intro v hv
      rcases hv with ⟨⟨hv_int, hvd, _⟩, ⟨_, hvc⟩, _⟩
      exact ⟨⟨hvd, hvc⟩, interior_subset hv_int⟩
    exact (hcompat.2.mono hsub).congr fun _ _ ↦ rfl

variable [BoundarylessManifold I M]

instance instIsManifold {n : ℕ∞ω} [IsManifold I n M] :
    IsManifold 𝓘(ℝ, E) n (WithInteriorCharts I M) where
  compatible := by
    rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
    exact trans_mem_contDiffGroupoid I M hc hd

/-- The canonical `C^n` diffeomorphism from `M` (modeled on `I`) to `WithInteriorCharts I M`
(modeled on `𝓘(ℝ, E)`). -/
def diffeomorph (n : ℕ∞ω) :
    Diffeomorph I 𝓘(ℝ, E) M (WithInteriorCharts I M) n where
  toEquiv := equiv I M
  contMDiff_toFun x := by
    rw [contMDiffAt_iff]
    refine ⟨(homeomorph I M).continuous.continuousAt, ?_⟩
    set c := chartAt H x
    set y : WithInteriorCharts I M := toWithInteriorCharts x
    have hmem : extChartAt I x x ∈ (chartAt E y).target := by
      refine ⟨interior_mono (extChartAt_target_subset_range x)
        ((I.isInteriorPoint_iff).mp BoundarylessManifold.isInteriorPoint), ?_, trivial⟩
      change I.symm (I (c x)) ∈ c.target
      rw [I.left_inv]
      exact c.map_source (mem_chart_source H x)
    have hopen : IsOpen (chartAt E y).target := (chartAt E y).open_target
    have heq : writtenInExtChartAt I 𝓘(ℝ, E) x (equiv I M) =ᶠ[𝓝 (extChartAt I x x)] id := by
      filter_upwards [hopen.mem_nhds hmem] with v hv
      rcases hv with ⟨hv_int, hvc, _⟩
      rw [interiorModelChart_symm_apply] at hvc
      change I (c (c.symm (I.symm v))) = v
      rw [c.right_inv hvc, I.right_inv (interior_subset hv_int)]
    exact (contDiffAt_id.congr_of_eventuallyEq heq).contDiffWithinAt
  contMDiff_invFun y := by
    rw [contMDiffAt_iff]
    refine ⟨(homeomorph I M).symm.continuous.continuousAt, ?_⟩
    set c := chartAt H y.ofWithInteriorCharts
    have hmem : extChartAt 𝓘(ℝ, E) y y ∈ (chartAt E y).target := by
      refine ⟨interior_mono (extChartAt_target_subset_range y.ofWithInteriorCharts)
        ((I.isInteriorPoint_iff).mp BoundarylessManifold.isInteriorPoint), ?_, trivial⟩
      change I.symm (I (c y.ofWithInteriorCharts)) ∈ c.target
      rw [I.left_inv]
      exact c.map_source (mem_chart_source H y.ofWithInteriorCharts)
    have hopen : IsOpen (chartAt E y).target := (chartAt E y).open_target
    have heq : writtenInExtChartAt 𝓘(ℝ, E) I y (equiv I M).symm =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) y y)]
        id := by
      filter_upwards [hopen.mem_nhds hmem] with v hv
      rcases hv with ⟨hv_int, hvc, _⟩
      rw [interiorModelChart_symm_apply] at hvc
      change I (c (c.symm (I.symm v))) = v
      rw [c.right_inv hvc, I.right_inv (interior_subset hv_int)]
    exact (contDiffAt_id.congr_of_eventuallyEq heq).contDiffWithinAt

@[simp]
theorem coe_diffeomorph (n : ℕ∞ω) (x : M) :
    diffeomorph I M n x = toWithInteriorCharts x := rfl

@[simp]
theorem coe_diffeomorph_symm (n : ℕ∞ω) (x : WithInteriorCharts I M) :
    (diffeomorph I M n).symm x = x.ofWithInteriorCharts := rfl

section HyperbolicTransport

variable [FiniteDimensional ℝ E] [T3Space M] [PreconnectedSpace M] [IsManifold I ∞ M]

/-- Pull back the smooth Riemannian metric of `g` along `(diffeomorph I M ∞).symm` to obtain a
smooth Riemannian metric on `WithInteriorCharts I M`. -/
def pullbackMetric (g : HyperbolicMetric (I := I) (M := M)) :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E
      (fun x : WithInteriorCharts I M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  g.metric.pullback (diffeomorph I M ∞).symm
    ((diffeomorph I M ∞).symm.contMDiff.of_le (by simp))
    (fun x ↦ ((diffeomorph I M ∞).symm.isInvertible_mfderiv (by simp) (x := x)).injective)

/-- The canonical diffeomorphism `M → WithInteriorCharts I M` upgraded to a global Riemannian
isometry between `g.metric` and `pullbackMetric I M g`. -/
def riemannianIsometry (g : HyperbolicMetric (I := I) (M := M)) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.metric.toRiemannianMetric⟩
    let _ : RiemannianBundle (fun y : WithInteriorCharts I M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨(pullbackMetric I M g).toRiemannianMetric⟩
    RiemannianIsometry I 𝓘(ℝ, E) M (WithInteriorCharts I M) :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.metric.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : WithInteriorCharts I M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨(pullbackMetric I M g).toRiemannianMetric⟩
  { toDiffeomorph := diffeomorph I M ∞
    inner_mfderiv' := fun x v w ↦ by
      change (pullbackMetric I M g).inner (diffeomorph I M ∞ x)
        (mfderiv I 𝓘(ℝ, E) (diffeomorph I M ∞) x v)
        (mfderiv I 𝓘(ℝ, E) (diffeomorph I M ∞) x w) = g.metric.inner x v w
      rw [pullbackMetric, Bundle.ContMDiffRiemannianMetric.pullback_inner]
      have hcomp : (diffeomorph I M ∞).symm ∘ (diffeomorph I M ∞) = id :=
        funext fun z ↦ (diffeomorph I M ∞).symm_apply_apply z
      have hleft : mfderiv 𝓘(ℝ, E) I (diffeomorph I M ∞).symm (diffeomorph I M ∞ x) ∘L
          mfderiv I 𝓘(ℝ, E) (diffeomorph I M ∞) x =
          ContinuousLinearMap.id ℝ (TangentSpace I x) := by
        rw [← mfderiv_comp x ((diffeomorph I M ∞).symm.contMDiff.mdifferentiableAt (by simp))
          ((diffeomorph I M ∞).contMDiff.mdifferentiableAt (by simp)), hcomp, mfderiv_id]
      have hv : mfderiv 𝓘(ℝ, E) I (diffeomorph I M ∞).symm (diffeomorph I M ∞ x)
          (mfderiv I 𝓘(ℝ, E) (diffeomorph I M ∞) x v) = v :=
        DFunLike.congr_fun hleft v
      have hw : mfderiv 𝓘(ℝ, E) I (diffeomorph I M ∞).symm (diffeomorph I M ∞ x)
          (mfderiv I 𝓘(ℝ, E) (diffeomorph I M ∞) x w) = w :=
        DFunLike.congr_fun hleft w
      rw [hv, hw]
      rfl }

/-- Transport a `HyperbolicMetric` on a `[BoundarylessManifold I M]` to a `HyperbolicMetric` on
`WithInteriorCharts I M` (modeled on `𝓘(ℝ, E)`). -/
def pullbackHyperbolicMetric (g : HyperbolicMetric (I := I) (M := M)) :
    HyperbolicMetric (I := 𝓘(ℝ, E)) (M := WithInteriorCharts I M) where
  metric := pullbackMetric I M g
  complete := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    let _ : RiemannianBundle (fun y : WithInteriorCharts I M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨(pullbackMetric I M g).toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun y : WithInteriorCharts I M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := 𝓘(ℝ, E)) (n := ∞) (F := E)
        (V := fun y : WithInteriorCharts I M ↦ TangentSpace 𝓘(ℝ, E) y)
    let _ : MetricSpace M := MetricSpace.ofRiemannianMetric I M
    let _ : MetricSpace (WithInteriorCharts I M) :=
      MetricSpace.ofRiemannianMetric 𝓘(ℝ, E) (WithInteriorCharts I M)
    have hcompM : CompleteSpace M := g.complete
    let Φ : RiemannianIsometry I 𝓘(ℝ, E) M (WithInteriorCharts I M) := riemannianIsometry I M g
    let e : M ≃ᵢ WithInteriorCharts I M := Φ
    exact (e.completeSpace_iff).mp hcompM
  curvature := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.metric.toRiemannianMetric⟩
    let _ : RiemannianBundle (fun y : WithInteriorCharts I M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨(pullbackMetric I M g).toRiemannianMetric⟩
    rw [Bundle.ContMDiffRiemannianMetric.isConstantCurvatureTensor_iff]
    intro y w u v
    let Φ : RiemannianIsometry I 𝓘(ℝ, E) M (WithInteriorCharts I M) := riemannianIsometry I M g
    have hloc := Φ.symm.isLocalRiemannianIsometry
    have hinj := hloc.mfderiv_injective y
    apply hinj
    rw [hloc.mfderiv_curvatureTensor, g.curvatureTensor_eq]
    simp only [map_smul, map_sub, hloc.inner_mfderiv]

end HyperbolicTransport

end WithInteriorCharts

end WithInteriorCharts

/-! ### 2. Local Lipschitz star-shapedness of Riemannian manifolds -/

section LocallyLipschitzStarShaped

/-- Every smooth finite-dimensional boundaryless Riemannian manifold equipped with its Riemannian
distance is locally Lipschitz star-shaped, witnessed by geodesic radial contractions on normal
balls. -/
theorem isLocallyLipschitzStarShaped_of_riemannian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] :
    Metric.IsLocallyLipschitzStarShaped M := by
  refine ⟨fun y₀ W hW ↦ ?_⟩
  obtain ⟨r₁, hr₁, hballW⟩ := Metric.mem_nhds_iff.mp hW
  obtain ⟨r₂, hr₂, hnorm⟩ := Manifold.exists_isNormalDomain_ball (I := I) (M := M) y₀
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hU : Manifold.IsNormalDomain I M y₀ (Metric.ball 0 r) :=
    hnorm.ball (Metric.ball_subset_ball (min_le_right r₁ r₂)) hr
  have himg : Manifold.riemannianExp I M y₀ '' Metric.ball 0 r = Metric.ball y₀ r := by
    rw [hU.image_riemannianExp_ball Subset.rfl]
    ext q
    simp only [Metric.mem_eball', Metric.mem_ball', edist_dist]
    exact ENNReal.ofReal_lt_ofReal_iff hr
  have hUsub : Metric.ball y₀ r ⊆ W :=
    (Metric.ball_subset_ball (min_le_left r₁ r₂)).trans hballW
  have hconn : IsConnected (Metric.ball y₀ r) := by
    rw [← himg]
    exact ⟨⟨y₀, hU.self_mem_image⟩,
      (convex_ball (0 : TangentSpace I y₀) r).isPreconnected.image _
        ((Manifold.continuousOn_riemannianExp (I := I) (M := M) y₀).mono hU.subset_expDomain)⟩
  refine ⟨Metric.ball y₀ r, ⟨hUsub, Metric.isOpen_ball, Metric.mem_ball_self hr, hconn⟩, ?_⟩
  let logMap : M → TangentSpace I y₀ := Manifold.riemannianLog I M y₀ (Metric.ball 0 r)
  have hmem_dom : ∀ (y : Metric.ball y₀ r) (t : Icc (0 : ℝ) 1),
      t.1 • logMap y.1 ∈ Metric.ball (0 : TangentSpace I y₀) r := fun y t ↦ by
    have hy : y.1 ∈ Manifold.riemannianExp I M y₀ '' Metric.ball 0 r := himg.symm ▸ y.2
    exact hU.smul_mem (Manifold.riemannianLog_mem hy) t.2.1 t.2.2
  refine ⟨fun p ↦ ⟨Manifold.riemannianExp I M y₀ (p.2.1 • logMap p.1.1),
      by
        have h := mem_image_of_mem (Manifold.riemannianExp I M y₀) (hmem_dom p.1 p.2)
        rwa [himg] at h⟩, ?_, ?_, ?_, ?_⟩
  · refine Continuous.subtype_mk ?_ _
    have hlog : Continuous (fun y : Metric.ball y₀ r ↦ logMap y.1) := by
      have hc := hU.continuousOn_riemannianLog
      rw [himg] at hc
      exact hc.comp_continuous continuous_subtype_val fun y ↦ y.2
    have hsmul : Continuous (fun p : Metric.ball y₀ r × Icc (0 : ℝ) 1 ↦
        p.2.1 • logMap p.1.1) :=
      (continuous_subtype_val.comp continuous_snd).smul (hlog.comp continuous_fst)
    exact ((Manifold.continuousOn_riemannianExp (I := I) (M := M) y₀).mono
      hU.subset_expDomain).comp_continuous hsmul fun p ↦ hmem_dom p.1 p.2
  · intro y
    ext
    simp [Manifold.riemannianExp_zero]
  · intro y
    ext
    have hy : y.1 ∈ Manifold.riemannianExp I M y₀ '' Metric.ball 0 r := himg.symm ▸ y.2
    simp [logMap, Manifold.riemannianExp_riemannianLog hy]
  · intro y
    have hy : y.1 ∈ Manifold.riemannianExp I M y₀ '' Metric.ball 0 r := himg.symm ▸ y.2
    set v := logMap y.1
    have hv : v ∈ Metric.ball (0 : TangentSpace I y₀) r := Manifold.riemannianLog_mem hy
    refine ⟨‖v‖₊, fun s t ↦ ?_⟩
    rw [Subtype.edist_eq]
    dsimp only
    have hseg : ∀ a b : Icc (0 : ℝ) 1, a.1 ≤ b.1 →
        edist (Manifold.riemannianExp I M y₀ (a.1 • v))
          (Manifold.riemannianExp I M y₀ (b.1 • v)) ≤
          ‖v‖ₑ * ENNReal.ofReal (b.1 - a.1) := fun a b hab ↦ by
      have hcurve : CMDiff[Icc a.1 b.1] 1 (fun u : ℝ ↦ Manifold.riemannianExp I M y₀ (u • v)) := by
        have hopen : MapsTo (fun u : ℝ ↦ u • v) (Icc a.1 b.1) (Manifold.expDomain I M y₀) := by
          intro u hu
          exact hU.subset_expDomain (hU.smul_mem hv (a.2.1.trans hu.1) (hu.2.trans b.2.2))
        have hlin : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, TangentSpace I y₀) 1 (fun u : ℝ ↦ u • v) (Icc a.1 b.1) :=
          (contDiff_id.smul contDiff_const).contMDiff.contMDiffOn
        exact ((Manifold.contMDiffOn_riemannianExp (I := I) (M := M) y₀).of_le (by simp)).comp
          hlin hopen
      calc edist (Manifold.riemannianExp I M y₀ (a.1 • v))
            (Manifold.riemannianExp I M y₀ (b.1 • v))
          ≤ Manifold.pathELength I (fun u : ℝ ↦ Manifold.riemannianExp I M y₀ (u • v)) a.1 b.1 :=
            IsRiemannianManifold.edist_le_pathELength hcurve hab
        _ = ‖v‖ₑ * ENNReal.ofReal (b.1 - a.1) :=
            Manifold.pathELength_riemannianExp_smul hU hv a.2 b.2
    rcases le_total s.1 t.1 with hst | hts
    · simpa [edist_dist, Real.dist_eq, abs_sub_comm s.1 t.1, abs_of_nonneg (sub_nonneg.mpr hst),
        eNorm_eq_nnNorm, v] using hseg s t hst
    · rw [edist_comm]
      simpa [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts),
        eNorm_eq_nnNorm, dist_comm, v] using hseg t s hts

end LocallyLipschitzStarShaped

/-! ### 3. Local Riemannian isometries are local metric isometries and covering maps -/

namespace IsLocalRiemannianIsometry

section PathLength

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- A local Riemannian isometry preserves the length of every `C¹` curve on `[a, b]`. -/
theorem pathELength_comp {f : M → N} (hf : IsLocalRiemannianIsometry I J f)
    {γ : ℝ → M} {a b : ℝ} (hγ : CMDiff[Icc a b] 1 γ) :
    Manifold.pathELength J (f ∘ γ) a b = Manifold.pathELength I γ a b := by
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
    Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
  refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hγt : MDifferentiableAt 𝓘(ℝ) I γ t :=
    (hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
  rw [mfderiv_comp_apply t (hf.mdifferentiableAt (γ t)) hγt]
  rw [← ofReal_norm, ← ofReal_norm]
  congr 1
  have hsq : ‖mfderiv I J f (γ t) (mfderiv 𝓘(ℝ) I γ t 1)‖ ^ 2 =
      ‖mfderiv 𝓘(ℝ) I γ t 1‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact hf.inner_mfderiv (γ t) _ _
  nlinarith [norm_nonneg (mfderiv I J f (γ t) (mfderiv 𝓘(ℝ) I γ t 1)),
    norm_nonneg (mfderiv 𝓘(ℝ) I γ t 1)]

end PathLength

section LocalMetricIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [MetricSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F] [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] in
/-- Every local Riemannian isometry is globally `1`-Lipschitz for the Riemannian distance. -/
theorem edist_apply_le [IsRiemannianManifold I M] [IsRiemannianManifold J N]
    {f : M → N} (hf : IsLocalRiemannianIsometry I J f) (x y : M) :
    edist (f x) (f y) ≤ edist x y := by
  rw [IsRiemannianManifold.out (I := I) x y]
  refine Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦ ?_
  have hcomp : CMDiff[Icc 0 1] 1 (f ∘ γ) :=
    (hf.contMDiff.of_le (by simp)).comp_contMDiffOn hγ
  have h := IsRiemannianManifold.edist_le_pathELength hcomp zero_le_one
  simp only [Function.comp_apply, h0, h1] at h
  rwa [hf.pathELength_comp hγ] at h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F] [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] in
/-- Every local Riemannian isometry is globally `1`-Lipschitz for `dist`. -/
theorem dist_apply_le [IsRiemannianManifold I M] [IsRiemannianManifold J N]
    {f : M → N} (hf : IsLocalRiemannianIsometry I J f) (x y : M) :
    dist (f x) (f y) ≤ dist x y := by
  rw [dist_edist, dist_edist]
  exact ENNReal.toReal_mono (edist_ne_top x y) (hf.edist_apply_le x y)

/-- A local Riemannian isometry intertwines exponential maps on any normal ball whose radius fits
inside normal balls at both `p` and `f p`. -/
theorem riemannianExp_mfderiv_of_mem_normalBall [I.Boundaryless] [J.Boundaryless]
    {f : M → N} (hf : IsLocalRiemannianIsometry I J f)
    {p : M} {r : ℝ} (hM : Manifold.IsNormalDomain I M p (Metric.ball 0 r))
    (hN : Manifold.IsNormalDomain J N (f p) (Metric.ball 0 r))
    {v : TangentSpace I p} (hv : v ∈ Metric.ball 0 r) :
    f (Manifold.riemannianExp I M p v) =
      Manifold.riemannianExp J N (f p) (mfderiv I J f p v) := by
  have hnorm : ‖mfderiv I J f p v‖ = ‖v‖ := by
    have hsq : ‖mfderiv I J f p v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      exact hf.inner_mfderiv p v v
    nlinarith [norm_nonneg (mfderiv I J f p v), norm_nonneg v]
  have hfv : mfderiv I J f p v ∈ Metric.ball (0 : TangentSpace J (f p)) r := by
    simpa [mem_ball_zero_iff, hnorm] using hv
  have hsubM : Icc (0 : ℝ) 1 ⊆ Manifold.geodesicInterval I M p v := fun t ht ↦
    hM.mem_geodesicInterval hv ht.1 ht.2
  have hsubN : Icc (0 : ℝ) 1 ⊆ Manifold.geodesicInterval J N (f p) (mfderiv I J f p v) :=
    fun t ht ↦ hN.mem_geodesicInterval hfv ht.1 ht.2
  have hγM : Manifold.IsGeodesicCurveOnFrom I (Manifold.maximalGeodesic I M p v) (Icc 0 1) p v :=
    (Manifold.isGeodesicCurveOnFrom_maximalGeodesic (I := I) p v).mono
      (uniqueDiffOn_Icc zero_lt_one) hsubM ⟨le_rfl, zero_le_one⟩
  have hfγ_geod : Manifold.IsGeodesicCurveOn J (f ∘ Manifold.maximalGeodesic I M p v) (Icc 0 1) :=
    hf.isGeodesicCurveOn_comp hγM.isGeodesicCurveOn
  have hfγ_from : Manifold.IsGeodesicCurveOnFrom J
      (f ∘ Manifold.maximalGeodesic I M p v) (Icc 0 1) (f p) (mfderiv I J f p v) := by
    refine ⟨hfγ_geod, ⟨le_rfl, zero_le_one⟩, ?_⟩
    have hmd : MDifferentiableWithinAt 𝓘(ℝ) I (Manifold.maximalGeodesic I M p v) (Icc 0 1) 0 :=
      (hγM.isGeodesicCurveOn.contMDiffOn 0 ⟨le_rfl, zero_le_one⟩).mdifferentiableWithinAt
        (by simp)
    have hvel : Manifold.curveVelocityWithin J (f ∘ Manifold.maximalGeodesic I M p v) (Icc 0 1) 0 =
        mfderiv I J f (Manifold.maximalGeodesic I M p v 0)
          (Manifold.curveVelocityWithin I (Manifold.maximalGeodesic I M p v) (Icc 0 1) 0) := by
      rw [Manifold.curveVelocityWithin_apply, Manifold.curveVelocityWithin_apply]
      have hc := ((hf.mdifferentiableAt _).hasMFDerivAt.comp_hasMFDerivWithinAt 0
        hmd.hasMFDerivWithinAt).mfderivWithin
        (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩).uniqueMDiffWithinAt
      exact DFunLike.congr_fun hc 1
    rw [hvel]
    exact congrArg (fun z : TangentBundle I M ↦
      TotalSpace.mk' F (f z.proj) (mfderiv I J f z.proj z.2)) hγM.initial_eq
  have heq := hfγ_from.eqOn_maximalGeodesic_of_subset isPreconnected_Icc hsubN
    ⟨zero_le_one, le_rfl⟩
  simpa only [Manifold.riemannianExp_def, Function.comp_apply] using heq.symm

variable [I.Boundaryless] [J.Boundaryless] [IsRiemannianManifold I M] [IsRiemannianManifold J N]

/-- **Every local Riemannian isometry is a local metric isometry.** -/
theorem isLocalMetricIsometry {f : M → N} (hf : IsLocalRiemannianIsometry I J f) :
    Metric.IsLocalMetricIsometry f := by
  intro e
  obtain ⟨r₁, hr₁, hM₁⟩ := Manifold.exists_isNormalDomain_ball (I := I) (M := M) e
  obtain ⟨r₂, hr₂, hN₁⟩ := Manifold.exists_isNormalDomain_ball (I := J) (M := N) (f e)
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hM : Manifold.IsNormalDomain I M e (Metric.ball 0 r) :=
    hM₁.ball (Metric.ball_subset_ball (min_le_left r₁ r₂)) hr
  have hN : Manifold.IsNormalDomain J N (f e) (Metric.ball 0 r) :=
    hN₁.ball (Metric.ball_subset_ball (min_le_right r₁ r₂)) hr
  obtain ⟨L, hL⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv e
  have himgM : ∀ s, 0 < s → s ≤ r →
      Manifold.riemannianExp I M e '' Metric.ball 0 s = Metric.ball e s := fun s hs hsr ↦ by
    rw [hM.image_riemannianExp_ball (Metric.ball_subset_ball hsr)]
    ext q
    simp only [Metric.mem_eball', Metric.mem_ball', edist_dist]
    exact ENNReal.ofReal_lt_ofReal_iff hs
  have himgN : ∀ s, 0 < s → s ≤ r →
      Manifold.riemannianExp J N (f e) '' Metric.ball 0 s = Metric.ball (f e) s :=
    fun s hs hsr ↦ by
      rw [hN.image_riemannianExp_ball (Metric.ball_subset_ball hsr)]
      ext q
      simp only [Metric.mem_eball', Metric.mem_ball', edist_dist]
      exact ENNReal.ofReal_lt_ofReal_iff hs
  have hLball : ∀ s, L '' Metric.ball (0 : TangentSpace I e) s = Metric.ball 0 s := fun s ↦ by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      simpa [mem_ball_zero_iff] using hv
    · intro hw
      refine ⟨L.symm w, ?_, L.apply_symm_apply w⟩
      simpa [mem_ball_zero_iff] using hw
  have hf_img : ∀ s, 0 < s → s ≤ r → f '' Metric.ball e s = Metric.ball (f e) s :=
    fun s hs hsr ↦ by
      rw [← himgM s hs hsr, ← himgN s hs hsr, ← hLball s, image_image, image_image]
      refine image_congr fun v hv ↦ ?_
      rw [hf.riemannianExp_mfderiv_of_mem_normalBall hM hN (Metric.ball_subset_ball hsr hv), hL]
  let g_loc : N → M :=
    Manifold.riemannianExp I M e ∘ L.symm ∘ Manifold.riemannianLog J N (f e) (Metric.ball 0 r)
  have hg_smooth : ContMDiffOn J I ∞ g_loc (Metric.ball (f e) r) := by
    have hlog : ContMDiffOn J 𝓘(ℝ, TangentSpace J (f e)) ∞
        (Manifold.riemannianLog J N (f e) (Metric.ball 0 r)) (Metric.ball (f e) r) := by
      rw [← himgN r hr le_rfl]
      exact hN.contMDiffOn_riemannianLog
    have hLsymm : ContMDiff 𝓘(ℝ, TangentSpace J (f e)) 𝓘(ℝ, TangentSpace I e) ∞ L.symm :=
      L.symm.toContinuousLinearEquiv.contDiff.contMDiff
    have hexp : ContMDiffOn 𝓘(ℝ, TangentSpace I e) I ∞ (Manifold.riemannianExp I M e)
        (Metric.ball 0 r) :=
      (Manifold.contMDiffOn_riemannianExp (I := I) (M := M) e).mono hM.subset_expDomain
    refine hexp.comp (hLsymm.comp_contMDiffOn hlog) fun y hy ↦ ?_
    have hy' : y ∈ Manifold.riemannianExp J N (f e) '' Metric.ball 0 r :=
      (himgN r hr le_rfl).symm ▸ hy
    have hmem := Manifold.riemannianLog_mem hy'
    simpa [mem_ball_zero_iff] using hmem
  have hg_right : ∀ y ∈ Metric.ball (f e) r, f (g_loc y) = y := fun y hy ↦ by
    have hy' : y ∈ Manifold.riemannianExp J N (f e) '' Metric.ball 0 r :=
      (himgN r hr le_rfl).symm ▸ hy
    set w := Manifold.riemannianLog J N (f e) (Metric.ball 0 r) y
    have hw : w ∈ Metric.ball (0 : TangentSpace J (f e)) r := Manifold.riemannianLog_mem hy'
    have hLw : L.symm w ∈ Metric.ball (0 : TangentSpace I e) r := by
      simpa [mem_ball_zero_iff] using hw
    change f (Manifold.riemannianExp I M e (L.symm w)) = y
    rw [hf.riemannianExp_mfderiv_of_mem_normalBall hM hN hLw, ← hL, L.apply_symm_apply]
    exact Manifold.riemannianExp_riemannianLog hy'
  have hg_left : ∀ x ∈ Metric.ball e r, g_loc (f x) = x := fun x hx ↦ by
    have hx' : x ∈ Manifold.riemannianExp I M e '' Metric.ball 0 r :=
      (himgM r hr le_rfl).symm ▸ hx
    obtain ⟨v, hv, rfl⟩ := hx'
    have hLv : L v ∈ Metric.ball (0 : TangentSpace J (f e)) r := by
      simpa [mem_ball_zero_iff] using hv
    change Manifold.riemannianExp I M e
      (L.symm (Manifold.riemannianLog J N (f e) (Metric.ball 0 r)
        (f (Manifold.riemannianExp I M e v)))) = Manifold.riemannianExp I M e v
    rw [hf.riemannianExp_mfderiv_of_mem_normalBall hM hN hv, ← hL,
      hN.riemannianLog_riemannianExp hLv, L.symm_apply_apply]
  refine ⟨r / 3, by positivity, hf_img (r / 3) (by positivity) (by linarith), ?_⟩
  intro a ha b hb
  refine le_antisymm (hf.dist_apply_le a b) ?_
  rw [dist_edist, dist_edist]
  refine ENNReal.toReal_mono (edist_ne_top (f a) (f b)) ?_
  rw [IsRiemannianManifold.out (I := J) (f a) (f b)]
  refine Manifold.le_riemannianEDist_of_forall_le_pathELength fun δ h0 h1 hδ ↦ ?_
  have hab : dist a b < 2 * r / 3 := by
    have ha' : dist a e < r / 3 := Metric.mem_ball.mp ha
    have hb' : dist e b < r / 3 := by rw [dist_comm]; exact Metric.mem_ball.mp hb
    linarith [dist_triangle a e b]
  by_cases hlen : ENNReal.ofReal (2 * r / 3) ≤ Manifold.pathELength J δ 0 1
  · rw [edist_dist]
    exact (ENNReal.ofReal_le_ofReal hab.le).trans hlen
  · push Not at hlen
    have hδ_in : MapsTo δ (Icc 0 1) (Metric.ball (f e) r) := fun t ht ↦ by
      have hdt : edist (f a) (δ t) < ENNReal.ofReal (2 * r / 3) := calc
        edist (f a) (δ t) = edist (δ 0) (δ t) := by rw [h0]
        _ ≤ Manifold.pathELength J δ 0 t :=
          IsRiemannianManifold.edist_le_pathELength (hδ.mono (Icc_subset_Icc le_rfl ht.2)) ht.1
        _ ≤ Manifold.pathELength J δ 0 1 := by
          rw [← Manifold.pathELength_add ht.1 ht.2]
          exact le_self_add
        _ < ENNReal.ofReal (2 * r / 3) := hlen
      have hdt' : dist (f a) (δ t) < 2 * r / 3 := by
        rw [edist_dist] at hdt
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hdt
      have hfa : dist (f e) (f a) < r / 3 := by
        rw [dist_comm]
        exact (hf.dist_apply_le a e).trans_lt (Metric.mem_ball.mp ha)
      rw [Metric.mem_ball, dist_comm]
      linarith [dist_triangle (f e) (f a) (δ t)]
    let γ : ℝ → M := g_loc ∘ δ
    have hγ : CMDiff[Icc 0 1] 1 γ :=
      (hg_smooth.of_le (by simp)).comp hδ hδ_in
    have hγ0 : γ 0 = a := by
      simp only [γ, Function.comp_apply, h0]
      exact hg_left a (Metric.ball_subset_ball (by linarith) ha)
    have hγ1 : γ 1 = b := by
      simp only [γ, Function.comp_apply, h1]
      exact hg_left b (Metric.ball_subset_ball (by linarith) hb)
    have hfγ_eq : EqOn (f ∘ γ) δ (Icc 0 1) := fun t ht ↦ hg_right (δ t) (hδ_in ht)
    have hplen : Manifold.pathELength I γ 0 1 = Manifold.pathELength J δ 0 1 := by
      rw [← hf.pathELength_comp hγ, Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
        Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hev : f ∘ γ =ᶠ[𝓝 t] δ :=
        Filter.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) hfγ_eq
      have ht_eq : (f ∘ γ) t = δ t := hfγ_eq (Ioo_subset_Icc_self ht)
      rw [hev.mfderiv_eq]
      have hcast : ∀ (q : N) (_ : q = δ t) (w : TangentSpace J (δ t)),
          ‖tangentSpaceCast J (δ t) q w‖ₑ = ‖w‖ₑ := by
        rintro _ rfl _
        rfl
      exact hcast ((f ∘ γ) t) ht_eq (mfderiv 𝓘(ℝ) J δ t 1)
    calc edist a b = edist (γ 0) (γ 1) := by rw [hγ0, hγ1]
      _ ≤ Manifold.pathELength I γ 0 1 :=
        IsRiemannianManifold.edist_le_pathELength hγ zero_le_one
      _ = Manifold.pathELength J δ 0 1 := hplen

/-- A local Riemannian isometry from a complete connected Riemannian manifold onto a simply
connected Riemannian manifold is a global smooth Riemannian isometry. -/
def toRiemannianIsometry [CompleteSpace M] [ConnectedSpace M]
    [SimplyConnectedSpace N] {f : M → N} (hf : IsLocalRiemannianIsometry I J f) :
    RiemannianIsometry I J M N := by
  have _ : Metric.IsLocallyLipschitzStarShaped M := isLocallyLipschitzStarShaped_of_riemannian I
  have _ : Metric.IsLocallyLipschitzStarShaped N := isLocallyLipschitzStarShaped_of_riemannian J
  have _ : LocallyPathConnectedSpace M :=
    Metric.IsLocallyLipschitzStarShaped.locallyPathConnectedSpace
  have _ : PathConnectedSpace M :=
    pathConnectedSpace_iff_univ.mpr
      ((isOpen_univ.isConnected_iff_isPathConnected).mp isConnected_univ)
  have hhomeo : IsHomeomorph f := hf.isLocalMetricIsometry.isHomeomorph
  have hbij : Function.Bijective f := hhomeo.bijective
  let e : M ≃ₜ N := hhomeo.homeomorph
  have hloc : IsLocalDiffeomorph I J ∞ f :=
    isLocalDiffeomorph_of_mfderiv_eq hf.contMDiff (by simp) fun y ↦ by
      obtain ⟨A, hA⟩ := hf.isInvertible_mfderiv y
      exact ⟨A, hA⟩
  have hsymm_smooth : ContMDiff J I ∞ e.symm := fun y ↦ by
    set x := e.symm y
    have hx : f x = y := e.apply_symm_apply y
    have hlocx := hloc x
    have hev : (e.symm : N → M) =ᶠ[𝓝 y] hlocx.localInverse := by
      have hopen : IsOpen hlocx.localInverse.source := hlocx.localInverse.open_source
      have hy : y ∈ hlocx.localInverse.source := hx ▸ hlocx.localInverse_mem_source
      filter_upwards [hopen.mem_nhds hy] with z hz
      apply hbij.1
      have hfz : f (e.symm z) = z := e.apply_symm_apply z
      rw [hfz, hlocx.localInverse_right_inv hz]
    have hsm : ContMDiffAt J I ∞ hlocx.localInverse y := by
      rw [← hx]
      exact hlocx.contMDiffAt_localInverse
    exact hsm.congr_of_eventuallyEq hev
  exact
    { toEquiv := e.toEquiv
      contMDiff_toFun := hf.contMDiff
      contMDiff_invFun := hsymm_smooth
      inner_mfderiv' := hf.inner_mfderiv }

@[simp]
theorem coe_toRiemannianIsometry [CompleteSpace M] [ConnectedSpace M]
    [SimplyConnectedSpace N] {f : M → N} (hf : IsLocalRiemannianIsometry I J f) (x : M) :
    hf.toRiemannianIsometry x = f x := rfl

end LocalMetricIsometry

end IsLocalRiemannianIsometry

/-! ### 4. Cartan–Hadamard diffeomorphism criterion and `UpperHalfSpace E` -/

section ExpandingMapDiffeomorph

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [T3Space N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

omit [T3Space N] [J.Boundaryless] in
/-- Pull back a smooth Riemannian metric along a smooth map `f : V → N` whose differential expands
the Euclidean norm everywhere. -/
def expandingPullbackMetric (f : V → N) (hf : ContMDiff 𝓘(ℝ, V) J ∞ f)
    (hexp : ∀ v w : V, ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, V) J f v w‖) :
    ContMDiffRiemannianMetric 𝓘(ℝ, V) ∞ V (fun v : V ↦ TangentSpace 𝓘(ℝ, V) v) :=
  (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := J) (n := ∞) (F := F) (V := fun y : N ↦ TangentSpace J y)).pullback f
    (hf.of_le (by simp)) fun v ↦ by
      rw [injective_iff_map_eq_zero]
      intro w hw
      let wV : V := w
      have hle : ‖wV‖ ≤ 0 := (hexp v wV).trans (by rw [hw, norm_zero])
      have hzero : wV = 0 := norm_le_zero_iff.mp hle
      exact hzero

omit [T3Space N] [J.Boundaryless] [FiniteDimensional ℝ F] in
/-- Pointwise inner product formula for `expandingPullbackMetric`. -/
theorem expandingPullbackMetric_inner (f : V → N) (hf : ContMDiff 𝓘(ℝ, V) J ∞ f)
    (hexp : ∀ v w : V, ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, V) J f v w‖) (x : V)
    (v w : TangentSpace 𝓘(ℝ, V) x) :
    (expandingPullbackMetric f hf hexp).inner x v w =
      ⟪mfderiv 𝓘(ℝ, V) J f x v, mfderiv 𝓘(ℝ, V) J f x w⟫_ℝ := by
  simp only [expandingPullbackMetric, Bundle.ContMDiffRiemannianMetric.pullback_inner,
    Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  rfl

omit [T3Space N] [J.Boundaryless] in
/-- For a smooth map `f : V → N` between equal-dimensional spaces whose differential expands
Euclidean norms, `f ∘ WithMetric.ofWithMetric` is a local Riemannian isometry from
`WithMetric (expandingPullbackMetric f hf hexp)` to `N`. -/
theorem isLocalRiemannianIsometry_expandingPullback
    {f : V → N} (hf : ContMDiff 𝓘(ℝ, V) J ∞ f)
    (hexp : ∀ v w : V, ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, V) J f v w‖)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ F) :
    IsLocalRiemannianIsometry 𝓘(ℝ, V) J
      (f ∘ (WithMetric.ofWithMetric : WithMetric (expandingPullbackMetric f hf hexp) → V)) := by
  let g := expandingPullbackMetric f hf hexp
  have hof : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (WithMetric.ofWithMetric : WithMetric g → V) := by
    rw [← WithMetric.coe_diffeomorph (g := g) ∞]
    exact (WithMetric.diffeomorph g ∞).contMDiff
  have hinjf : ∀ v : V, Function.Injective (mfderiv 𝓘(ℝ, V) J f v) := fun v ↦ by
    rw [injective_iff_map_eq_zero]
    intro w hw
    let wV : V := w
    have hle : ‖wV‖ ≤ 0 := (hexp v wV).trans (by rw [hw, norm_zero])
    have hzero : wV = 0 := norm_le_zero_iff.mp hle
    exact hzero
  refine
    { contMDiff := hf.comp hof
      isInvertible_mfderiv := fun x ↦ ?_
      inner_mfderiv := fun x v w ↦ ?_ }
  · have hcomp : mfderiv 𝓘(ℝ, V) J (f ∘ WithMetric.ofWithMetric) x =
        (mfderiv 𝓘(ℝ, V) J f x.ofWithMetric).comp
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) WithMetric.ofWithMetric x) :=
      mfderiv_comp x (hf.mdifferentiableAt (by simp)) (hof.mdifferentiableAt (by simp))
    have hinj : Function.Injective (mfderiv 𝓘(ℝ, V) J (f ∘ WithMetric.ofWithMetric) x) := by
      rw [hcomp, WithMetric.mfderiv_ofWithMetric]
      exact hinjf x.ofWithMetric
    have hrank : Module.finrank ℝ (TangentSpace 𝓘(ℝ, V) x) =
        Module.finrank ℝ (TangentSpace J (f x.ofWithMetric)) := hdim
    exact ⟨(LinearMap.linearEquivOfInjective
        (mfderiv 𝓘(ℝ, V) J (f ∘ WithMetric.ofWithMetric) x).toLinearMap hinj hrank
      ).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun w ↦ LinearMap.linearEquivOfInjective_apply hinj hrank w⟩
  · have hcomp : ∀ u : TangentSpace 𝓘(ℝ, V) x,
        mfderiv 𝓘(ℝ, V) J (f ∘ WithMetric.ofWithMetric) x u =
          mfderiv 𝓘(ℝ, V) J f x.ofWithMetric
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) WithMetric.ofWithMetric x u) :=
      fun u ↦ mfderiv_comp_apply x (hf.mdifferentiableAt (by simp))
        (hof.mdifferentiableAt (by simp)) u
    rw [hcomp v, hcomp w, WithMetric.inner_def, expandingPullbackMetric_inner]

omit [T3Space N] [J.Boundaryless] [FiniteDimensional ℝ F] in
/-- The pullback Riemannian extended distance dominates Euclidean distance on `V`. -/
theorem edist_le_riemannianEDist_expandingPullback
    {f : V → N} (hf : ContMDiff 𝓘(ℝ, V) J ∞ f)
    (hexp : ∀ v w : V, ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, V) J f v w‖)
    (x y : WithMetric (expandingPullbackMetric f hf hexp)) :
    edist x.ofWithMetric y.ofWithMetric ≤ Manifold.riemannianEDist 𝓘(ℝ, V) x y := by
  let g := expandingPullbackMetric f hf hexp
  have hof : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (WithMetric.ofWithMetric : WithMetric g → V) := by
    rw [← WithMetric.coe_diffeomorph (g := g) ∞]
    exact (WithMetric.diffeomorph g ∞).contMDiff
  refine Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦ ?_
  let c : ℝ → V := fun t ↦ (γ t).ofWithMetric
  have hc_c1 : ContDiffOn ℝ 1 c (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.mp ((hof.of_le (by simp)).comp_contMDiffOn hγ)
  have hderiv_open : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt c (deriv c t) t ∧
        ‖deriv c t‖ ≤ ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, V) γ t (1 : ℝ)‖ := fun t ht ↦ by
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hcd : DifferentiableAt ℝ c t := (hc_c1.contDiffAt hnhds).differentiableAt one_ne_zero
    have hγd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, V) γ t :=
      (hγ.contMDiffAt hnhds).mdifferentiableAt one_ne_zero
    refine ⟨hcd.hasDerivAt, ?_⟩
    have hcomp : mfderiv 𝓘(ℝ) 𝓘(ℝ, V) c t 1 =
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) WithMetric.ofWithMetric (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, V) γ t 1) :=
      mfderiv_comp_apply t (hof.mdifferentiableAt (by simp)) hγd 1
    have hderiv_eq : deriv c t = mfderiv 𝓘(ℝ) 𝓘(ℝ, V) c t 1 := by
      rw [mfderiv_eq_fderiv]
      change deriv c t = fderiv ℝ c t 1
      exact (fderiv_apply_one_eq_deriv).symm
    let dc : TangentSpace 𝓘(ℝ, V) (c t) := deriv c t
    have hvec : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) WithMetric.ofWithMetric (γ t)
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, V) γ t 1) = dc :=
      hcomp.symm.trans hderiv_eq.symm
    have hnorm_eq : ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, V) γ t 1‖ ^ 2 =
        ‖mfderiv 𝓘(ℝ, V) J f (c t) dc‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, WithMetric.inner_def,
        expandingPullbackMetric_inner, hvec]
    have hnorm_eq' : ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, V) γ t 1‖ = ‖mfderiv 𝓘(ℝ, V) J f (c t) dc‖ := by
      nlinarith [norm_nonneg (mfderiv 𝓘(ℝ) 𝓘(ℝ, V) γ t 1),
        norm_nonneg (mfderiv 𝓘(ℝ, V) J f (c t) dc)]
    exact (hexp (c t) (deriv c t)).trans_eq hnorm_eq'.symm
  have hcont_dw : ContinuousOn (derivWithin c (Icc 0 1)) (Icc 0 1) :=
    hc_c1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hint : IntervalIntegrable (deriv c) MeasureTheory.volume 0 1 := by
    have hint_dw : IntervalIntegrable (derivWithin c (Icc 0 1)) MeasureTheory.volume 0 1 :=
      hcont_dw.intervalIntegrable_of_Icc zero_le_one
    refine hint_dw.congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc,
      Set.uIoc_of_le zero_le_one]
    have hne1 : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ 1 := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne1] with t ht hmem
    have htoo : t ∈ Ioo (0 : ℝ) 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
    exact derivWithin_of_mem_nhds (Icc_mem_nhds htoo.1 htoo.2)
  have hftc : ∫ t in (0 : ℝ)..1, deriv c t = y.ofWithMetric - x.ofWithMetric := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc_c1.continuousOn
      (fun t ht ↦ (hderiv_open t ht).1) hint]
    simp [c, h0, h1]
  have hnorm_le : ‖y.ofWithMetric - x.ofWithMetric‖ ≤ ∫ t in (0 : ℝ)..1, ‖deriv c t‖ := by
    rw [← hftc]
    exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
  have hint_oo : MeasureTheory.IntegrableOn (fun t ↦ ‖deriv c t‖) (Ioo 0 1)
      MeasureTheory.volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint.norm).mono_set
      Ioo_subset_Ioc_self
  calc edist x.ofWithMetric y.ofWithMetric
      = ENNReal.ofReal ‖y.ofWithMetric - x.ofWithMetric‖ := by
        rw [edist_dist, dist_comm, dist_eq_norm]
    _ ≤ ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖deriv c t‖) :=
        ENNReal.ofReal_le_ofReal hnorm_le
    _ = ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ‖deriv c t‖ := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc,
          MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_oo
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)]
    _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, V) γ t (1 : ℝ)‖ₑ := by
        refine MeasureTheory.setLIntegral_mono_ae' measurableSet_Ioo ?_
        filter_upwards with t ht
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hderiv_open t ht).2
    _ = Manifold.pathELength 𝓘(ℝ, V) γ 0 1 :=
        (Manifold.pathELength_eq_lintegral_mfderiv_Ioo).symm

/-- **Cartan–Hadamard diffeomorphism criterion**: any smooth map `f : V → N` from a
finite-dimensional real inner product space `V` to a simply connected smooth boundaryless
Riemannian manifold `N` of the same dimension whose differential expands Euclidean norms everywhere
is a global smooth diffeomorphism. -/
def expandingDiffeomorph [SimplyConnectedSpace N]
    {f : V → N} (hf : ContMDiff 𝓘(ℝ, V) J ∞ f)
    (hexp : ∀ v w : V, ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, V) J f v w‖)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ F) :
    Diffeomorph 𝓘(ℝ, V) J V N ∞ := by
  let g := expandingPullbackMetric f hf hexp
  have _ : T3Space (WithMetric g) := (WithMetric.homeomorph g).symm.t3Space
  have _ : ConnectedSpace (WithMetric g) :=
    (WithMetric.homeomorph g).symm.surjective.connectedSpace
      (WithMetric.homeomorph g).symm.continuous
  have _ : IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := J) (n := ∞) (F := F) (V := fun y : N ↦ TangentSpace J y)
  let _ : MetricSpace (WithMetric g) := MetricSpace.ofRiemannianMetric 𝓘(ℝ, V) (WithMetric g)
  let _ : MetricSpace N := MetricSpace.ofRiemannianMetric J N
  have _ : CompleteSpace (WithMetric g) := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    have hdist_le : ∀ x y : WithMetric g, dist x.ofWithMetric y.ofWithMetric ≤ dist x y :=
      fun x y ↦ by
        rw [dist_edist, dist_edist]
        refine ENNReal.toReal_mono (edist_ne_top x y) ?_
        rw [IsRiemannianManifold.out (I := 𝓘(ℝ, V)) x y]
        exact edist_le_riemannianEDist_expandingPullback hf hexp x y
    have hu_euc : CauchySeq (fun n ↦ (u n).ofWithMetric) := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := hu ε hε
      exact ⟨N₀, fun m hm n hn ↦ (hdist_le (u m) (u n)).trans_lt (hN₀ m hm n hn)⟩
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hu_euc
    refine ⟨WithMetric.toWithMetric g v, ?_⟩
    have hcont : Continuous (WithMetric.toWithMetric g) := by
      rw [← WithMetric.coe_homeomorph_symm (g := g)]
      exact (WithMetric.homeomorph g).symm.continuous
    exact (hcont.tendsto v).comp hv
  let Φ : RiemannianIsometry 𝓘(ℝ, V) J (WithMetric g) N :=
    IsLocalRiemannianIsometry.toRiemannianIsometry
      (I := 𝓘(ℝ, V)) (J := J) (M := WithMetric g) (N := N)
      (isLocalRiemannianIsometry_expandingPullback hf hexp hdim)
  exact (WithMetric.diffeomorph g ∞).symm.trans Φ.toDiffeomorph

@[simp]
theorem coe_expandingDiffeomorph [SimplyConnectedSpace N]
    {f : V → N} (hf : ContMDiff 𝓘(ℝ, V) J ∞ f)
    (hexp : ∀ v w : V, ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, V) J f v w‖)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ F) (v : V) :
    expandingDiffeomorph hf hexp hdim v = f v := by
  let g := expandingPullbackMetric f hf hexp
  have _ : T3Space (WithMetric g) := (WithMetric.homeomorph g).symm.t3Space
  have _ : ConnectedSpace (WithMetric g) :=
    (WithMetric.homeomorph g).symm.surjective.connectedSpace
      (WithMetric.homeomorph g).symm.continuous
  have _ : IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := J) (n := ∞) (F := F) (V := fun y : N ↦ TangentSpace J y)
  let _ : MetricSpace (WithMetric g) := MetricSpace.ofRiemannianMetric 𝓘(ℝ, V) (WithMetric g)
  let _ : MetricSpace N := MetricSpace.ofRiemannianMetric J N
  have _ : CompleteSpace (WithMetric g) := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    have hdist_le : ∀ x y : WithMetric g, dist x.ofWithMetric y.ofWithMetric ≤ dist x y :=
      fun x y ↦ by
        rw [dist_edist, dist_edist]
        refine ENNReal.toReal_mono (edist_ne_top x y) ?_
        rw [IsRiemannianManifold.out (I := 𝓘(ℝ, V)) x y]
        exact edist_le_riemannianEDist_expandingPullback hf hexp x y
    have hu_euc : CauchySeq (fun n ↦ (u n).ofWithMetric) := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := hu ε hε
      exact ⟨N₀, fun m hm n hn ↦ (hdist_le (u m) (u n)).trans_lt (hN₀ m hm n hn)⟩
    obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hu_euc
    refine ⟨WithMetric.toWithMetric g w, ?_⟩
    have hcont : Continuous (WithMetric.toWithMetric g) := by
      rw [← WithMetric.coe_homeomorph_symm (g := g)]
      exact (WithMetric.homeomorph g).symm.continuous
    exact (hcont.tendsto w).comp hw
  change (IsLocalRiemannianIsometry.toRiemannianIsometry
    (I := 𝓘(ℝ, V)) (J := J) (M := WithMetric g) (N := N)
    (isLocalRiemannianIsometry_expandingPullback hf hexp hdim))
    ((WithMetric.diffeomorph g ∞).symm v) = f v
  rw [IsLocalRiemannianIsometry.coe_toRiemannianIsometry,
    Function.comp_apply, WithMetric.coe_diffeomorph_symm, WithMetric.ofWithMetric_toWithMetric]

end ExpandingMapDiffeomorph

section UpperHalfSpaceExp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "P" => WithLp 2 (E × ℝ)
local notation "J" => 𝓘(ℝ, P)

/-- In curvature parameter `-r² ≤ 0`, the radial Jacobi coefficient satisfies
`1 ≤ curvatureSine (-r²) 1`. -/
theorem one_le_curvatureSine_neg_sq (r : ℝ) : 1 ≤ curvatureSine (-(r ^ 2)) 1 := by
  by_cases hr : r = 0
  · subst hr
    simp
  · have hpos : 0 < r ^ 2 := sq_pos_of_ne_zero hr
    have hneg : -(r ^ 2) < 0 := neg_lt_zero.mpr hpos
    rw [curvatureSine_of_neg hneg, neg_neg, Real.sqrt_sq_eq_abs, mul_one]
    have habs : 0 < |r| := abs_pos.mpr hr
    rw [le_div_iff₀ habs, one_mul]
    have hmono : MonotoneOn (fun t : ℝ ↦ Real.sinh t - t) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (Real.continuous_sinh.sub continuous_id).continuousOn
        (Real.differentiable_sinh.sub differentiable_id).differentiableOn fun t _ ↦ ?_
      have hd : HasDerivAt (fun s : ℝ ↦ Real.sinh s - s) (Real.cosh t - 1) t :=
        (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
      rw [hd.deriv]
      linarith [Real.one_le_cosh t]
    have h0 := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) (le_of_lt habs) habs.le
    simp only [Real.sinh_zero, sub_zero] at h0
    linarith

/-- The exponential map at every point of `UpperHalfSpace E` is defined on the entire tangent
space. -/
theorem expDomain_upperHalfSpace_eq_univ (p : UpperHalfSpace E) :
    Manifold.expDomain J (UpperHalfSpace E) p = Set.univ := by
  let _ : MetricSpace (UpperHalfSpace E) :=
    MetricSpace.ofRiemannianMetric J (UpperHalfSpace E)
  have _ : CompleteSpace (UpperHalfSpace E) := UpperHalfSpace.completeSpace_of_riemannianMetric
  exact ((Manifold.tfae_expDomain_eq_univ (I := J) p).out 3 1).mp ‹CompleteSpace _›

/-- At every point `p` and tangent vector `v` of `UpperHalfSpace E`, the differential of `exp_p`
at `v` expands Euclidean tangent norms: `‖w‖ ≤ ‖d(exp_p)_v w‖`. -/
theorem norm_le_norm_mfderiv_riemannianExp_upperHalfSpace (p : UpperHalfSpace E)
    (v w : TangentSpace J p) :
    ‖w‖ ≤
      ‖mfderiv 𝓘(ℝ, TangentSpace J p) J (Manifold.riemannianExp J (UpperHalfSpace E) p) v w‖ := by
  have hdom : Manifold.expDomain J (UpperHalfSpace E) p = Set.univ :=
    expDomain_upperHalfSpace_eq_univ p
  have hv : v ∈ Manifold.expDomain J (UpperHalfSpace E) p := by rw [hdom]; trivial
  have hcurv :=
    (CovariantDerivative.hasConstantSectionalCurvature_iff _ _ _).mp
      (UpperHalfSpace.hasConstantSectionalCurvature (E := E))
  have hinner := Manifold.inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt (I := J)
    (M := UpperHalfSpace E) (p := p) (v := v) (κ := -1)
    (hK := fun t _ ↦ hcurv _) (hv := hv) w w
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hinner
  have hcoeff : 1 ≤ curvatureSine ((-1 : ℝ) * ‖v‖ ^ 2) 1 ^ 2 := by
    have h1 := one_le_curvatureSine_neg_sq ‖v‖
    rw [neg_one_mul]
    nlinarith
  set u := (Submodule.span ℝ {v}).starProjection w
  have horth : ⟪u, w - u⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.starProjection_apply_mem (Submodule.span ℝ {v}) w)
      (Submodule.sub_starProjection_mem_orthogonal w)
  have hpyth : ‖w‖ ^ 2 = ‖u‖ ^ 2 + ‖w - u‖ ^ 2 := by
    have hw : w = u + (w - u) := (add_sub_cancel u w).symm
    conv_lhs => rw [hw]
    rw [norm_add_sq_real, horth]
    ring
  have hge : ‖w‖ ^ 2 ≤
      ‖mfderiv 𝓘(ℝ, TangentSpace J p) J
        (Manifold.riemannianExp J (UpperHalfSpace E) p) v w‖ ^ 2 := by
    rw [hinner, hpyth]
    nlinarith [sq_nonneg ‖w - u‖]
  nlinarith [norm_nonneg w,
    norm_nonneg (mfderiv 𝓘(ℝ, TangentSpace J p) J
      (Manifold.riemannianExp J (UpperHalfSpace E) p) v w)]

/-- The exponential map at `p` of `UpperHalfSpace E` is smooth everywhere. -/
theorem contMDiff_riemannianExp_upperHalfSpace (p : UpperHalfSpace E) :
    ContMDiff 𝓘(ℝ, TangentSpace J p) J ∞ (Manifold.riemannianExp J (UpperHalfSpace E) p) := by
  rw [← contMDiffOn_univ, ← expDomain_upperHalfSpace_eq_univ p]
  exact Manifold.contMDiffOn_riemannianExp (I := J) (M := UpperHalfSpace E) p

/-- **Global exponential diffeomorphism of hyperbolic space `UpperHalfSpace E`**: for every base
point `p : UpperHalfSpace E`, `exp_p : T_p ℍⁿ → ℍⁿ` is a global smooth diffeomorphism. -/
def upperHalfSpaceExpDiffeomorph (p : UpperHalfSpace E) :
    Diffeomorph 𝓘(ℝ, TangentSpace J p) J (TangentSpace J p) (UpperHalfSpace E) ∞ :=
  expandingDiffeomorph
    (contMDiff_riemannianExp_upperHalfSpace p)
    (norm_le_norm_mfderiv_riemannianExp_upperHalfSpace p)
    rfl

@[simp]
theorem coe_upperHalfSpaceExpDiffeomorph (p : UpperHalfSpace E) (v : TangentSpace J p) :
    upperHalfSpaceExpDiffeomorph p v = Manifold.riemannianExp J (UpperHalfSpace E) p v := by
  unfold upperHalfSpaceExpDiffeomorph
  exact coe_expandingDiffeomorph
    (contMDiff_riemannianExp_upperHalfSpace p)
    (norm_le_norm_mfderiv_riemannianExp_upperHalfSpace p)
    rfl v

@[simp]
theorem upperHalfSpaceExpDiffeomorph_symm_self (p : UpperHalfSpace E) :
    (upperHalfSpaceExpDiffeomorph p).symm p = 0 := by
  apply (upperHalfSpaceExpDiffeomorph p).injective
  simp [Manifold.riemannianExp_zero]

end UpperHalfSpaceExp

end TauCeti
end
