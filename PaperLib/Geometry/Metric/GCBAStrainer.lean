module

public import PaperLib.Geometry.Metric.Alexandrov.Basic
public import PaperLib.Geometry.Metric.CATKappa
public import PaperLib.Geometry.Metric.CATZeroAngle
public import PaperLib.Geometry.Metric.CATZeroBoundary
public import PaperLib.Geometry.Metric.GromovHausdorff.Correspondence
public import PaperLib.Geometry.Metric.MetricCone
public import PaperLib.Geometry.Metric.SpaceOfDirections
public import PaperLib.Topology.Manifold.HomologyManifold.Basic

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Metric $L$-Open Maps, $\mathrm{CAT}(0)$ Strainers, and GCBA Pillars

Foundational metric-geometric infrastructure for geodesically complete $\mathrm{CAT}(0)$ spaces
(GCBA spaces), strainer maps, extended strainers, and external GCBA/Thurston/curvature pillars:

1. **Metric $L$-open maps and metric rescaling**: `Metric.IsLOpenMap`, local completeness criteria
   for openness, witnesses on $\mathbb{R}$, and `Metric.RescaledMetric` with homeomorphism,
   compactness, covering-dimension, contractibility, and local contractibility transfers.
2. **Canonical $\mathrm{CAT}(0)$ directions**: `Metric.catZeroDirection`, exact identification with
   `Metric.catZeroAngle`, ray-invariance, surjectivity onto `SpaceOfDirections X x`, and antipodal
   and unit-distance point constructions under `Metric.IsGeodesicallyComplete`.
3. **Almost-spherical directions, $(k, \delta)$-strainers, and extended strainers**:
   `Metric.IsOppositeDeltaSphericalDir`, `Metric.IsDeltaSphericalDir`, antipode diameter and
   orthogonal transfer bounds, `Metric.IsOppositeDeltaSphericalTuple`,
   `Metric.IsDeltaSphericalTuple`, `Metric.IsCATZeroStrainerAt`/`On`,
   `Metric.AreOppositeCATZeroStrainersAt`/`On`, `Metric.catZeroDistMap` with Lipschitz bounds,
   `Metric.catZeroStrainerMaxDev`, `Metric.IsStrainingRadiusAt`,
   `Metric.IsExtendedCATZeroStrainerAt`/`On`, `Metric.IsExtendedStrainingRadiusAt`, and positive
   and negative Euclidean witnesses for both strainers and extended strainers.
4. **External GCBA, Thurston, and curvature-improvement hypotheses**: proved in Lean with standard
   axioms, `Prop` predicates
   `Metric.GCBARescaledTangentConeHypothesis`, `Metric.GCBACATZeroStructureHypothesis`,
   `Metric.ThurstonCATZeroFourManifoldHypothesis`, and
   `Metric.LytchakStadlerCurvatureImprovementHypothesis`.
   (Basic $\mathrm{CAT}(\kappa)$ curvature theory and contractibility of $\mathrm{CAT}(1)$ balls
   of radius $\le \pi / 2$ live in `PaperLib.Geometry.Metric.CATKappa`.)

## Main declarations

- `Metric.IsLOpenMap`, `Metric.IsLOpenMap.isOpenMap_of_locallyComplete`,
  `Metric.IsLOpenMap.isOpenMap`, `Metric.IsLOpenMap.isOpenMap_subtype_of_isOpen`,
  `Metric.RescaledMetric`, `Metric.RescaledMetric.homeomorph`.
- `Metric.catZeroDirection`, `Metric.dist_catZeroDirection_eq_catZeroAngle`,
  `Metric.catZeroDirection_surjective`,
  `Metric.exists_antipodal_point_of_isGeodesicallyComplete`,
  `Metric.exists_unit_dist_same_catZeroAngle`.
- `Metric.IsOppositeDeltaSphericalDir`, `Metric.IsOppositeDeltaSphericalDir.dist_antipodes_lt`,
  `Metric.IsOppositeDeltaSphericalDir.angle_bounds_of_orthogonal`,
  `Metric.IsCATZeroStrainerAt`, `Metric.AreOppositeCATZeroStrainersAt`,
  `Metric.catZeroDistMap`, `Metric.lipschitzWith_catZeroDistMap`,
  `Metric.catZeroStrainerMaxDev`, `Metric.IsStrainingRadiusAt`,
  `Metric.IsExtendedCATZeroStrainerAt`, `Metric.IsExtendedStrainingRadiusAt`,
  `Metric.isCATZeroStrainerAt_euclideanFin2_basis`,
  `Metric.not_isCATZeroStrainerAt_euclideanFin2_dup`,
  `Metric.isExtendedCATZeroStrainerAt_euclideanFin2_basis`,
  `Metric.not_isExtendedCATZeroStrainerAt_euclideanFin2_collinear`.
- `Metric.GCBARescaledTangentConeHypothesis`, `Metric.GCBACATZeroStructureHypothesis`,
  `Metric.ThurstonCATZeroFourManifoldHypothesis`,
  `Metric.LytchakStadlerCurvatureImprovementHypothesis`.
-/

@[expose] public section

open Filter Set Topology
open scoped ContinuousMap ENNReal Topology RealInnerProductSpace

namespace Metric

/-! ### 1. Metric $L$-Open Maps and Metric Rescaling -/

section LOpenMap

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A map $F : X \to Y$ between pseudometric spaces is *$L$-open* if for every $x \in X$ and
$r > 0$ such that $\overline{B}(x, L r)$ is complete, $B(F(x), r) \subseteq F(B(x, L r))$. -/
def IsLOpenMap (L : ℝ) (F : X → Y) : Prop :=
  ∀ x : X, ∀ r : ℝ, 0 < r → IsComplete (closedBall x (L * r)) →
    ball (F x) r ⊆ F '' ball x (L * r)

theorem isLOpenMap_def (L : ℝ) (F : X → Y) :
    IsLOpenMap L F = (∀ x : X, ∀ r : ℝ, 0 < r → IsComplete (closedBall x (L * r)) →
      ball (F x) r ⊆ F '' ball x (L * r)) := rfl

@[grind =]
theorem isLOpenMap_iff {L : ℝ} {F : X → Y} :
    IsLOpenMap L F ↔ ∀ x : X, ∀ r : ℝ, 0 < r → IsComplete (closedBall x (L * r)) →
      ball (F x) r ⊆ F '' ball x (L * r) := Iff.rfl

private lemma isComplete_of_isClosed_subset {s t : Set X} (hs : IsClosed s) (hst : s ⊆ t)
    (ht : IsComplete t) : IsComplete s := fun f hf hfs ↦ by
  obtain ⟨y, _, hy⟩ := ht f hf (hfs.trans (Filter.principal_mono.mpr hst))
  exact ⟨y, hs.closure_eq ▸ mem_closure_iff_clusterPt.mpr (hf.1.mono (le_inf hy hfs)), hy⟩

/-- Monotonicity of `Metric.IsLOpenMap` in the openness constant $L$. -/
theorem IsLOpenMap.mono {L₁ L₂ : ℝ} {F : X → Y} (hF : IsLOpenMap L₁ F) (hL : L₁ ≤ L₂) :
    IsLOpenMap L₂ F := fun x r hr hcomp ↦ by
  have hmul : L₁ * r ≤ L₂ * r := mul_le_mul_of_nonneg_right hL hr.le
  have hcomp₁ : IsComplete (closedBall x (L₁ * r)) :=
    isComplete_of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall hmul) hcomp
  exact (hF x r hr hcomp₁).trans (image_mono (ball_subset_ball hmul))

/-- Any $L$-open map with $L > 0$ from a locally complete pseudometric space is an open map. -/
theorem IsLOpenMap.isOpenMap_of_locallyComplete {L : ℝ} {F : X → Y} (hL : 0 < L)
    (hF : IsLOpenMap L F) (hloc : ∀ x : X, ∃ ε > 0, IsComplete (closedBall x ε)) :
    IsOpenMap F := by
  intro U hU
  rw [Metric.isOpen_iff]
  rintro y ⟨x, hxU, rfl⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨ε, hε, hcomp⟩ := hloc x
  set r : ℝ := min δ ε / (2 * L)
  have hr_pos : 0 < r := div_pos (lt_min hδ hε) (by positivity)
  have hLr : L * r = min δ ε / 2 := by dsimp only [r]; field_simp [hL.ne']
  have hLr_le_ε : L * r ≤ ε := by rw [hLr]; linarith [min_le_right δ ε, lt_min hδ hε]
  have hLr_le_δ : L * r ≤ δ := by rw [hLr]; linarith [min_le_left δ ε, lt_min hδ hε]
  have hcomp_Lr : IsComplete (closedBall x (L * r)) :=
    isComplete_of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall hLr_le_ε) hcomp
  exact ⟨r, hr_pos, (hF x r hr_pos hcomp_Lr).trans
    (image_mono ((ball_subset_ball hLr_le_δ).trans hball))⟩

/-- Any $L$-open map with $L > 0$ from a complete pseudometric space is an open map. -/
theorem IsLOpenMap.isOpenMap [CompleteSpace X] {L : ℝ} {F : X → Y} (hL : 0 < L)
    (hF : IsLOpenMap L F) : IsOpenMap F :=
  hF.isOpenMap_of_locallyComplete hL fun _ ↦ ⟨1, zero_lt_one, isClosed_closedBall.isComplete⟩

/-- Restriction of a map to an open subset of a complete pseudometric space is an open map
whenever it is $L$-open for some $L > 0$. -/
theorem IsLOpenMap.isOpenMap_subtype_of_isOpen [CompleteSpace X] {U : Set X} (hU : IsOpen U)
    {L : ℝ} {F : X → Y} (hL : 0 < L) (hF : IsLOpenMap L (fun x : U ↦ F x.1)) :
    IsOpenMap (fun x : U ↦ F x.1) := by
  refine hF.isOpenMap_of_locallyComplete hL fun x ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x.1 x.2
  refine ⟨δ / 2, half_pos hδ, fun f hf hfle ↦ ?_⟩
  have hsub : closedBall x.1 (δ / 2) ⊆ U :=
    (closedBall_subset_ball (half_lt_self hδ)).trans hball
  have hmap_le : f.map Subtype.val ≤ 𝓟 (closedBall x.1 (δ / 2)) := by
    rw [Filter.map_le_iff_le_comap, Filter.comap_principal]
    exact hfle.trans (Filter.principal_mono.mpr fun _ hz ↦ hz)
  obtain ⟨z, hz_cb, hz_lim⟩ :=
    isClosed_closedBall.isComplete (f.map Subtype.val)
      (hf.map uniformContinuous_subtype_val) hmap_le
  refine ⟨⟨z, hsub hz_cb⟩, hz_cb, ?_⟩
  rw [nhds_subtype_eq_comap]
  exact Filter.tendsto_comap_iff.mpr hz_lim

/-- Positive witness: the identity map on $\mathbb{R}$ is $1$-open. -/
theorem isLOpenMap_one_id_real : IsLOpenMap 1 (id : ℝ → ℝ) :=
  fun _ _ _ _ y hy ↦ ⟨y, by simpa using hy, rfl⟩

/-- Negative witness: the constant zero map on $\mathbb{R}$ is not $L$-open for any
$L \in \mathbb{R}$. -/
theorem not_isLOpenMap_const_zero_real (L : ℝ) : ¬ IsLOpenMap L (fun _ : ℝ ↦ (0 : ℝ)) := by
  intro h
  have hsub := h 0 1 zero_lt_one isClosed_closedBall.isComplete
  have hmem : (1 / 2 : ℝ) ∈ ball (0 : ℝ) 1 := by rw [mem_ball, Real.dist_eq]; norm_num
  obtain ⟨_, _, h0⟩ := hsub hmem
  norm_num at h0

end LOpenMap

section RescaledMetric

/-- Carrier wrapper equipping a metric space `Y` with the positively rescaled metric $c \cdot d$. -/
@[ext]
structure RescaledMetric (c : ℝ) (hc : 0 < c) (Y : Type*) where
  /-- The underlying point of `Y`. -/
  val : Y

namespace RescaledMetric

variable {c : ℝ} {hc : 0 < c} {Y : Type*}

/-- Metric space structure on `RescaledMetric c hc Y` given by $d_c(a, b) = c \cdot d(a, b)$. -/
noncomputable instance instMetricSpace [MetricSpace Y] : MetricSpace (RescaledMetric c hc Y) where
  dist a b := c * dist a.val b.val
  dist_self a := by simp
  dist_comm a b := by rw [dist_comm]
  dist_triangle a b d := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle a.val b.val d.val) hc.le
  eq_of_dist_eq_zero {a b} h := by
    ext
    exact dist_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc.ne')

@[simp, grind =]
theorem dist_eq [MetricSpace Y] (a b : RescaledMetric c hc Y) :
    dist a b = c * dist a.val b.val := rfl

/-- Canonical homeomorphism `RescaledMetric c hc Y ≃ₜ Y`. -/
def homeomorph (c : ℝ) (hc : 0 < c) (Y : Type*) [MetricSpace Y] :
    RescaledMetric c hc Y ≃ₜ Y where
  toFun := RescaledMetric.val
  invFun := RescaledMetric.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    rw [Metric.continuous_iff]
    intro a ε hε
    exact ⟨c * ε, mul_pos hc hε, fun b hb ↦ (mul_lt_mul_iff_right₀ hc).mp hb⟩
  continuous_invFun := by
    rw [Metric.continuous_iff]
    intro a ε hε
    exact ⟨ε / c, div_pos hε hc, fun b hb ↦ (lt_div_iff₀' hc).mp hb⟩

@[simp, grind =]
theorem homeomorph_apply [MetricSpace Y] (a : RescaledMetric c hc Y) :
    homeomorph c hc Y a = a.val := rfl

@[simp, grind =]
theorem homeomorph_symm_apply [MetricSpace Y] (y : Y) :
    (homeomorph c hc Y).symm y = ⟨y⟩ := rfl

/-- `RescaledMetric c hc Y` is nonempty whenever `Y` is nonempty. -/
instance instNonempty [Nonempty Y] : Nonempty (RescaledMetric c hc Y) :=
  Nonempty.map RescaledMetric.mk ‹Nonempty Y›

/-- `RescaledMetric c hc Y` is compact whenever `Y` is compact. -/
instance instCompactSpace [MetricSpace Y] [CompactSpace Y] :
    CompactSpace (RescaledMetric c hc Y) :=
  (homeomorph c hc Y).symm.compactSpace

/-- Positive metric rescaling preserves covering dimension upper bounds. -/
theorem hasCoveringDimLE [MetricSpace Y] {n : ℕ} (h : HasCoveringDimLE Y n) :
    HasCoveringDimLE (RescaledMetric c hc Y) n :=
  ((homeomorph c hc Y).symm.hasCoveringDimLE n).mp h

/-- Positive metric rescaling preserves contractibility. -/
theorem contractibleSpace [MetricSpace Y] [ContractibleSpace Y] :
    ContractibleSpace (RescaledMetric c hc Y) :=
  (homeomorph c hc Y).toHomotopyEquiv.contractibleSpace

/-- Positive metric rescaling preserves local contractibility. -/
theorem locallyContractibleSpace [MetricSpace Y] (hY : LocallyContractibleSpace Y) :
    LocallyContractibleSpace (RescaledMetric c hc Y) := by
  intro a U hU
  let e := homeomorph c hc Y
  have hU' : e.symm ⁻¹' U ∈ 𝓝 (e a) :=
    e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa [e] using hU)
  obtain ⟨V, hVU, hV, y₀, ⟨H⟩⟩ := hY (e a) (e.symm ⁻¹' U) hU'
  have hV'sub : e ⁻¹' V ⊆ U := fun z hz ↦ by simpa [e] using hVU hz
  refine ⟨e ⁻¹' V, hV'sub, e.continuous.continuousAt.preimage_mem_nhds hV, ⟨e.symm y₀.1, y₀.2⟩, ⟨{
    toFun := fun p ↦ ⟨e.symm (H (p.1, ⟨e p.2.1, p.2.2⟩)).1, (H (p.1, ⟨e p.2.1, p.2.2⟩)).2⟩
    continuous_toFun := by
      have harg : Continuous (fun p : unitInterval × ↥(e ⁻¹' V) ↦
          (p.1, (⟨e p.2.1, p.2.2⟩ : ↥V))) :=
        continuous_fst.prodMk ((e.continuous.comp continuous_subtype_val).subtype_mk _ |>.comp
          continuous_snd)
      exact (e.symm.continuous.comp (continuous_subtype_val.comp
        (H.continuous.comp harg))).subtype_mk _
    map_zero_left := fun z ↦ by ext; simp [e]
    map_one_left := fun z ↦ by ext; simp [e] }⟩⟩

end RescaledMetric

end RescaledMetric

/-! ### 2. Canonical Starting Directions in $\mathrm{CAT}(0)$ Spaces -/

section CATZeroDirections

variable {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]

/-- The canonical starting direction in `SpaceOfDirections X x` of the minimizing geodesic segment
from $x$ to $p \ne x$ in a $\mathrm{CAT}(0)$ metric space. -/
noncomputable def catZeroDirection (x p : X) (hp : p ≠ x) : SpaceOfDirections X x :=
  SpaceOfDirections.mk (UnitGeodesicGerm.ofIsGeodesicSegment hp
    (TauCeti.isGeodesicSegment_catZeroGeodesic x p))

theorem catZeroDirection_def (x p : X) (hp : p ≠ x) :
    catZeroDirection x p hp = SpaceOfDirections.mk (UnitGeodesicGerm.ofIsGeodesicSegment hp
      (TauCeti.isGeodesicSegment_catZeroGeodesic x p)) := rfl

/-- Exact bridge between the angle metric on `SpaceOfDirections X x` and `Metric.catZeroAngle`. -/
theorem dist_catZeroDirection_eq_catZeroAngle {x p q : X} (hp : p ≠ x) (hq : q ≠ x) :
    dist (catZeroDirection x p hp) (catZeroDirection x q hq) = catZeroAngle x p q := by
  rw [catZeroDirection_def, catZeroDirection_def, SpaceOfDirections.dist_mk, catZeroAngle_def]
  change alexandrovAngle (fun t ↦ TauCeti.catZeroGeodesic x p (t / dist x p))
      (fun t ↦ TauCeti.catZeroGeodesic x q (t / dist x q)) =
    alexandrovAngle (TauCeti.catZeroGeodesic x p) (TauCeti.catZeroGeodesic x q)
  have hdp : 0 < (dist x p)⁻¹ := inv_pos.mpr (dist_pos.mpr hp.symm)
  have hdq : 0 < (dist x q)⁻¹ := inv_pos.mpr (dist_pos.mpr hq.symm)
  simpa only [div_eq_inv_mul] using
    alexandrovAngle_comp_mul hdp hdq (TauCeti.catZeroGeodesic x p) (TauCeti.catZeroGeodesic x q)

/-- Moving along the canonical minimizing geodesic $[x, p]$ preserves the starting direction at
$x$. -/
theorem catZeroDirection_catZeroGeodesic {x p : X} (hp : p ≠ x) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (hy : TauCeti.catZeroGeodesic x p s ≠ x) :
    catZeroDirection x (TauCeti.catZeroGeodesic x p s) hy = catZeroDirection x p hp := by
  rw [← dist_eq_zero, dist_catZeroDirection_eq_catZeroAngle,
    catZeroAngle_catZeroGeodesic_left hp hp hs, catZeroAngle_self hp]

/-- Every direction in `SpaceOfDirections X x` is the starting direction of a canonical minimizing
geodesic segment from $x$ to some point $p \ne x$. -/
theorem catZeroDirection_surjective {x : X} (w : SpaceOfDirections X x) :
    ∃ (p : X) (hp : p ≠ x), catZeroDirection x p hp = w := by
  refine w.inductionOn fun γ ↦ ⟨γ γ.len, γ.endpoint_ne, ?_⟩
  rw [catZeroDirection_def, SpaceOfDirections.mk_eq_mk_iff]
  have hseg := γ.toIsGeodesicSegment
  have hlen : dist x (γ γ.len) = γ.len := γ.dist_zero_endpoint
  have hresc := alexandrovAngle_comp_mul γ.len_pos γ.len_pos
    (UnitGeodesicGerm.ofIsGeodesicSegment γ.endpoint_ne
      (TauCeti.isGeodesicSegment_catZeroGeodesic x (γ γ.len)) : ℝ → X) (γ : ℝ → X)
  rw [← hresc]
  have hzero : alexandrovAngle (fun t ↦ γ (γ.len * t)) (fun t ↦ γ (γ.len * t)) = 0 := by
    rw [alexandrovAngle_comp_mul γ.len_pos γ.len_pos (γ : ℝ → X) (γ : ℝ → X)]
    exact γ.alexandrovAngle_self
  have hγlim : Tendsto (fun q : ℝ × ℝ ↦ comparisonAngle (γ (γ.len * 0))
      (γ (γ.len * q.1)) (γ (γ.len * q.2))) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
    have hhas : HasAlexandrovAngle (fun t ↦ γ (γ.len * t)) (fun t ↦ γ (γ.len * t)) :=
      (hasAlexandrovAngle_comp_mul_iff γ.len_pos γ.len_pos (γ : ℝ → X) (γ : ℝ → X)).mpr
        γ.hasAlexandrovAngle_self
    simpa only [hzero] using hhas.tendsto_alexandrovAngle
  refine alexandrovAngle_eq_of_tendsto (hγlim.congr' ?_)
  have hIoc : Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Ioc_self
  filter_upwards [Filter.prod_mem_prod hIoc hIoc] with ⟨s, t⟩ ⟨hs, _⟩
  simp only [UnitGeodesicGerm.ofIsGeodesicSegment_apply, mul_zero, zero_div,
    TauCeti.catZeroGeodesic_zero, γ.apply_zero, hlen, mul_div_cancel_left₀ _ γ.len_pos.ne']
  rw [← hseg.eq_catZeroGeodesic (Ioc_subset_Icc_self hs), mul_comm]

/-- In a geodesically complete $\mathrm{CAT}(0)$ metric space, every point $q \ne x$ admits an
antipodal point $q'$ at any prescribed positive distance $L > 0$ from $x$, satisfying
$\angle_x(q, q') = \pi$. -/
theorem exists_antipodal_point_of_isGeodesicallyComplete (hgc : IsGeodesicallyComplete X)
    {x q : X} (hq : q ≠ x) {L : ℝ} (hL : 0 < L) :
    ∃ (q' : X) (hq' : q' ≠ x), dist x q' = L ∧ catZeroAngle x q q' = Real.pi ∧
      dist (catZeroDirection x q hq) (catZeroDirection x q' hq') = Real.pi := by
  obtain ⟨σ, hσ, hσ0, hσq⟩ := hgc.exists_isIsometricLine_of_ne hq.symm
  have hd_xq' : dist x (σ (-L)) = L := by
    rw [← hσ0, isIsometricLine_iff.mp hσ 0 (-L), sub_neg_eq_add, zero_add, abs_of_pos hL]
  have hq'_ne : σ (-L) ≠ x := fun heq ↦ hL.ne (by rw [heq, dist_self] at hd_xq'; exact hd_xq')
  have hd_qq' : dist q (σ (-L)) = dist q x + dist x (σ (-L)) := by
    rw [← hσq, isIsometricLine_iff.mp hσ (dist x q) (-L), sub_neg_eq_add,
      abs_of_pos (add_pos (dist_pos.mpr hq.symm) hL), hd_xq', hσq, dist_comm q x]
  have hpi : catZeroAngle x q (σ (-L)) = Real.pi :=
    catZeroAngle_eq_pi_of_dist_eq_add hq hq'_ne hd_qq'
  exact ⟨σ (-L), hq'_ne, hd_xq', hpi, by rw [dist_catZeroDirection_eq_catZeroAngle, hpi]⟩

/-- In a geodesically complete $\mathrm{CAT}(0)$ metric space, any point $q' \ne y$ can be
replaced by a point $q''$ at unit distance $d(y, q'') = 1$ with the same Alexandrov angles
$\angle_y(q'', z) = \angle_y(q', z)$ for all $z \ne y$. -/
theorem exists_unit_dist_same_catZeroAngle (hgc : IsGeodesicallyComplete X) {y q' : X}
    (hq' : q' ≠ y) :
    ∃ q'' : X, q'' ≠ y ∧ dist y q'' = 1 ∧
      ∀ z : X, z ≠ y → catZeroAngle y q'' z = catZeroAngle y q' z := by
  by_cases hlt : dist y q' ≤ 1
  · obtain ⟨q'', hd, hgeo⟩ := hgc.exists_catZeroGeodesic_eq_of_le hq'.symm hlt
    have hq''_ne : q'' ≠ y := fun h ↦ by rw [h, dist_self] at hd; exact one_ne_zero hd.symm
    have hmem : dist y q' / 1 ∈ Ioc (0 : ℝ) 1 := by
      rw [div_one]; exact ⟨dist_pos.2 hq'.symm, hlt⟩
    refine ⟨q'', hq''_ne, hd, fun z hz ↦ ?_⟩
    have hinv := catZeroAngle_catZeroGeodesic_left hq''_ne hz hmem
    rw [hgeo] at hinv
    exact hinv.symm
  · have hgt : 1 < dist y q' := lt_of_not_ge hlt
    have hd_pos : 0 < dist y q' := zero_lt_one.trans hgt
    set s : ℝ := 1 / dist y q'
    have hs : s ∈ Ioc (0 : ℝ) 1 := ⟨one_div_pos.2 hd_pos, (div_le_one hd_pos).2 hgt.le⟩
    set q'' : X := TauCeti.catZeroGeodesic y q' s
    have hd : dist y q'' = 1 := by
      rw [(TauCeti.isGeodesicSegment_catZeroGeodesic y q').dist_source_apply ⟨hs.1.le, hs.2⟩]
      simp [s, hd_pos.ne']
    have hq''_ne : q'' ≠ y := fun h ↦ by rw [h, dist_self] at hd; exact one_ne_zero hd.symm
    refine ⟨q'', hq''_ne, hd, fun z hz ↦ catZeroAngle_catZeroGeodesic_left hq' hz hs⟩

end CATZeroDirections

/-! ### 3. Almost-Spherical Directions, $(k, \delta)$-Strainers, and Extended Strainers -/

section DistanceMapsAndMaxDev

variable {X : Type*} [PseudoMetricSpace X]

/-- The $\mathbb{R}^k$-valued distance map $x \mapsto (d(p_0, x), \dots, d(p_{k-1}, x))$ equipped
with the Euclidean $\ell^2$ norm. -/
noncomputable def catZeroDistMap {k : ℕ} (p : Fin k → X) (x : X) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i ↦ dist (p i) x)

theorem catZeroDistMap_def {k : ℕ} (p : Fin k → X) (x : X) :
    catZeroDistMap p x = WithLp.toLp 2 (fun i ↦ dist (p i) x) := rfl

@[simp, grind =]
theorem catZeroDistMap_apply {k : ℕ} (p : Fin k → X) (x : X) (i : Fin k) :
    catZeroDistMap p x i = dist (p i) x := rfl

/-- The distance map `Metric.catZeroDistMap p` is $\sqrt{k}$-Lipschitz. -/
theorem lipschitzWith_catZeroDistMap {k : ℕ} (p : Fin k → X) :
    LipschitzWith (⟨Real.sqrt k, Real.sqrt_nonneg k⟩ : NNReal) (catZeroDistMap p) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  change dist (catZeroDistMap p x) (catZeroDistMap p y) ≤ Real.sqrt k * dist x y
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin k, ‖(catZeroDistMap p x - catZeroDistMap p y) i‖ ^ 2 ≤
      (k : ℝ) * dist x y ^ 2 := by
    calc
      ∑ i : Fin k, ‖(catZeroDistMap p x - catZeroDistMap p y) i‖ ^ 2
          ≤ ∑ _i : Fin k, dist x y ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : ‖(catZeroDistMap p x - catZeroDistMap p y) i‖ = |dist (p i) x - dist (p i) y| :=
          rfl
        have h2 : |dist (p i) x - dist (p i) y| ≤ dist x y := by
          simpa only [dist_comm (p i) x, dist_comm (p i) y] using abs_dist_sub_le x y (p i)
        rw [h1]
        exact sq_le_sq' (by linarith [abs_nonneg (dist (p i) x - dist (p i) y)]) h2
      _ = (k : ℝ) * dist x y ^ 2 := by simp
  calc
    Real.sqrt (∑ i : Fin k, ‖(catZeroDistMap p x - catZeroDistMap p y) i‖ ^ 2)
        ≤ Real.sqrt ((k : ℝ) * dist x y ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt k * dist x y := by
        rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq dist_nonneg]

/-- The distance map `Metric.catZeroDistMap p` is $2\sqrt{k}$-Lipschitz. -/
theorem lipschitzWith_two_mul_sqrt_catZeroDistMap {k : ℕ} (p : Fin k → X) :
    LipschitzWith (⟨2 * Real.sqrt k, by positivity⟩ : NNReal) (catZeroDistMap p) :=
  (lipschitzWith_catZeroDistMap p).weaken (by
    change Real.sqrt k ≤ 2 * Real.sqrt k
    linarith [Real.sqrt_nonneg k])

@[continuity, fun_prop]
theorem continuous_catZeroDistMap {k : ℕ} (p : Fin k → X) : Continuous (catZeroDistMap p) :=
  (lipschitzWith_catZeroDistMap p).continuous

/-- Maximum coordinate deviation $\max_i |d(p_i, z) - d(p_i, x)|$ of the distance map
`Metric.catZeroDistMap p` relative to $x$ (defined as $0$ when $k = 0$). -/
noncomputable def catZeroStrainerMaxDev {k : ℕ} (p : Fin k → X) (x z : X) : ℝ :=
  if hk : 0 < k then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
      (fun i ↦ |dist (p i) z - dist (p i) x|)
  else 0

theorem catZeroStrainerMaxDev_def {k : ℕ} (p : Fin k → X) (x z : X) :
    catZeroStrainerMaxDev p x z = if hk : 0 < k then
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
        (fun i ↦ |dist (p i) z - dist (p i) x|) else 0 := rfl

@[simp, grind =]
theorem catZeroStrainerMaxDev_zero (p : Fin 0 → X) (x z : X) :
    catZeroStrainerMaxDev p x z = 0 := by simp [catZeroStrainerMaxDev_def]

theorem catZeroStrainerMaxDev_nonneg {k : ℕ} (p : Fin k → X) (x z : X) :
    0 ≤ catZeroStrainerMaxDev p x z := by
  rw [catZeroStrainerMaxDev_def]
  split_ifs with hk
  · exact (abs_nonneg _).trans (Finset.le_sup'
      (f := fun i : Fin k ↦ |dist (p i) z - dist (p i) x|) (Finset.mem_univ ⟨0, hk⟩))
  · exact le_rfl

theorem abs_dist_sub_le_catZeroStrainerMaxDev {k : ℕ} (p : Fin k → X) (x z : X) (i : Fin k) :
    |dist (p i) z - dist (p i) x| ≤ catZeroStrainerMaxDev p x z := by
  have hk : 0 < k := i.pos
  simp only [catZeroStrainerMaxDev_def, hk, ↓reduceDIte]
  exact Finset.le_sup' (f := fun j : Fin k ↦ |dist (p j) z - dist (p j) x|) (Finset.mem_univ i)

theorem catZeroStrainerMaxDev_le_iff {k : ℕ} (p : Fin k → X) (x z : X) {c : ℝ} (hc : 0 ≤ c) :
    catZeroStrainerMaxDev p x z ≤ c ↔ ∀ i : Fin k, |dist (p i) z - dist (p i) x| ≤ c := by
  constructor
  · intro h i; exact (abs_dist_sub_le_catZeroStrainerMaxDev p x z i).trans h
  · intro h
    rw [catZeroStrainerMaxDev_def]
    split_ifs with hk
    · exact Finset.sup'_le _ _ fun i _ ↦ h i
    · exact hc

@[simp, grind =]
theorem catZeroStrainerMaxDev_self {k : ℕ} (p : Fin k → X) (x : X) :
    catZeroStrainerMaxDev p x x = 0 :=
  le_antisymm ((catZeroStrainerMaxDev_le_iff p x x le_rfl).mpr fun _ ↦ by simp)
    (catZeroStrainerMaxDev_nonneg p x x)

theorem catZeroStrainerMaxDev_eq_zero_iff {k : ℕ} (p : Fin k → X) (x z : X) :
    catZeroStrainerMaxDev p x z = 0 ↔ catZeroDistMap p z = catZeroDistMap p x := by
  constructor
  · intro h; ext i
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (h ▸ abs_dist_sub_le_catZeroStrainerMaxDev p x z i))
  · intro h
    refine le_antisymm ((catZeroStrainerMaxDev_le_iff p x z le_rfl).mpr fun i ↦ ?_)
      (catZeroStrainerMaxDev_nonneg p x z)
    have hi : dist (p i) z = dist (p i) x := congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v i) h
    rw [hi, sub_self, abs_zero]

theorem catZeroStrainerMaxDev_le_dist {k : ℕ} (p : Fin k → X) (x z : X) :
    catZeroStrainerMaxDev p x z ≤ dist z x :=
  (catZeroStrainerMaxDev_le_iff p x z dist_nonneg).mpr fun i ↦ by
    simpa only [dist_comm (p i) z, dist_comm (p i) x] using abs_dist_sub_le z x (p i)

/-- The maximum coordinate deviation $z \mapsto \max_i |d(p_i, z) - d(p_i, x)|$ is $1$-Lipschitz. -/
theorem lipschitzWith_one_catZeroStrainerMaxDev {k : ℕ} (p : Fin k → X) (x : X) :
    LipschitzWith 1 (fun z ↦ catZeroStrainerMaxDev p x z) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  have hstep (a b : X) : catZeroStrainerMaxDev p x a - catZeroStrainerMaxDev p x b ≤ dist a b := by
    rw [sub_le_iff_le_add]
    refine (catZeroStrainerMaxDev_le_iff p x a
      (add_nonneg (dist_nonneg (x := a) (y := b)) (catZeroStrainerMaxDev_nonneg p x b))).mpr
      fun i ↦ ?_
    have htri : |dist (p i) a - dist (p i) x| ≤
        |dist (p i) a - dist (p i) b| + |dist (p i) b - dist (p i) x| := by
      simpa only [sub_add_sub_cancel] using
        abs_add_le (dist (p i) a - dist (p i) b) (dist (p i) b - dist (p i) x)
    have h1 : |dist (p i) a - dist (p i) b| ≤ dist a b := by
      simpa only [dist_comm (p i) a, dist_comm (p i) b] using abs_dist_sub_le a b (p i)
    linarith [abs_dist_sub_le_catZeroStrainerMaxDev p x b i]
  exact ⟨by linarith [hstep z₂ z₁, dist_comm z₂ z₁], hstep z₁ z₂⟩

end DistanceMapsAndMaxDev

section Strainers

variable {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]

/-- Directions $v, \bar{v} \in \Sigma_x X$ are *opposite $\delta$-spherical directions* if
$d(v, w) + d(w, \bar{v}) < \pi + \delta$ for all $w \in \Sigma_x X$. -/
def IsOppositeDeltaSphericalDir {x : X} (δ : ℝ) (v vbar : SpaceOfDirections X x) : Prop :=
  ∀ w : SpaceOfDirections X x, dist v w + dist w vbar < Real.pi + δ

theorem isOppositeDeltaSphericalDir_def {x : X} (δ : ℝ) (v vbar : SpaceOfDirections X x) :
    IsOppositeDeltaSphericalDir δ v vbar =
      (∀ w : SpaceOfDirections X x, dist v w + dist w vbar < Real.pi + δ) := rfl

@[grind =]
theorem isOppositeDeltaSphericalDir_iff {x : X} {δ : ℝ} {v vbar : SpaceOfDirections X x} :
    IsOppositeDeltaSphericalDir δ v vbar ↔
      ∀ w : SpaceOfDirections X x, dist v w + dist w vbar < Real.pi + δ := Iff.rfl

/-- A direction $v \in \Sigma_x X$ is *$\delta$-spherical* if it admits an opposite
$\delta$-spherical direction $\bar{v} \in \Sigma_x X$. -/
def IsDeltaSphericalDir {x : X} (δ : ℝ) (v : SpaceOfDirections X x) : Prop :=
  ∃ vbar : SpaceOfDirections X x, IsOppositeDeltaSphericalDir δ v vbar

theorem isDeltaSphericalDir_def {x : X} (δ : ℝ) (v : SpaceOfDirections X x) :
    IsDeltaSphericalDir δ v =
      (∃ vbar : SpaceOfDirections X x, IsOppositeDeltaSphericalDir δ v vbar) := rfl

@[grind =] theorem isDeltaSphericalDir_iff {x : X} {δ : ℝ} {v : SpaceOfDirections X x} :
    IsDeltaSphericalDir δ v ↔
      ∃ vbar : SpaceOfDirections X x, IsOppositeDeltaSphericalDir δ v vbar := Iff.rfl

theorem IsOppositeDeltaSphericalDir.symm {x : X} {δ : ℝ} {v vbar : SpaceOfDirections X x}
    (h : IsOppositeDeltaSphericalDir δ v vbar) : IsOppositeDeltaSphericalDir δ vbar v := fun w ↦ by
  rw [dist_comm vbar w, dist_comm w v, add_comm]; exact h w

theorem IsOppositeDeltaSphericalDir.mono {x : X} {δ₁ δ₂ : ℝ} {v vbar : SpaceOfDirections X x}
    (h : IsOppositeDeltaSphericalDir δ₁ v vbar) (hδ : δ₁ ≤ δ₂) :
    IsOppositeDeltaSphericalDir δ₂ v vbar := fun w ↦ (h w).trans_le (by linarith)

theorem IsDeltaSphericalDir.mono {x : X} {δ₁ δ₂ : ℝ} {v : SpaceOfDirections X x}
    (h : IsDeltaSphericalDir δ₁ v) (hδ : δ₁ ≤ δ₂) : IsDeltaSphericalDir δ₂ v :=
  let ⟨vbar, hv⟩ := h; ⟨vbar, hv.mono hδ⟩

/-- Antipode diameter bound: any two antipodes $w_1, w_2$ of a $\delta$-spherical direction $v$
satisfy $d(w_1, w_2) < 2\delta$. -/
theorem IsOppositeDeltaSphericalDir.dist_antipodes_lt {x : X} {δ : ℝ}
    {v vbar w₁ w₂ : SpaceOfDirections X x} (h : IsOppositeDeltaSphericalDir δ v vbar)
    (hw₁ : Real.pi ≤ dist v w₁) (hw₂ : Real.pi ≤ dist v w₂) : dist w₁ w₂ < 2 * δ := by
  have h1 : dist w₁ vbar < δ := by linarith [h w₁]
  have h2 : dist w₂ vbar < δ := by linarith [h w₂]
  have htri := dist_triangle w₁ vbar w₂
  rw [dist_comm vbar w₂] at htri; linarith

/-- Quantitative angle transfer for a direction orthogonal to a $\delta$-spherical direction: if
$d(u, u') = \pi$ and $d(v, u), d(v, u') < \pi / 2 + \delta$, then both $v$ and its opposite
$\bar{v}$ lie within $2\delta$ of $\pi / 2$ from $u$ and $u'$. -/
theorem IsOppositeDeltaSphericalDir.angle_bounds_of_orthogonal {x : X} {δ : ℝ}
    {v vbar u u' : SpaceOfDirections X x} (h : IsOppositeDeltaSphericalDir δ v vbar)
    (hu : dist u u' = Real.pi) (hvu : dist v u < Real.pi / 2 + δ)
    (hvu' : dist v u' < Real.pi / 2 + δ) :
    Real.pi / 2 - δ < dist v u ∧ Real.pi / 2 - δ < dist v u' ∧
    dist vbar u < Real.pi / 2 + 2 * δ ∧ dist vbar u' < Real.pi / 2 + 2 * δ ∧
    Real.pi / 2 - 2 * δ < dist vbar u ∧ Real.pi / 2 - 2 * δ < dist vbar u' := by
  have htri_v : Real.pi ≤ dist v u + dist v u' := by
    have ht := dist_triangle u v u'; rw [hu, dist_comm u v] at ht; exact ht
  have hvu_lo : Real.pi / 2 - δ < dist v u := by linarith
  have hvu'_lo : Real.pi / 2 - δ < dist v u' := by linarith
  have hvbar_u : dist vbar u < Real.pi / 2 + 2 * δ := by
    have h1 := h u; rw [dist_comm u vbar] at h1; linarith
  have hvbar_u' : dist vbar u' < Real.pi / 2 + 2 * δ := by
    have h1 := h u'; rw [dist_comm u' vbar] at h1; linarith
  have htri_vbar : Real.pi ≤ dist vbar u + dist vbar u' := by
    have ht := dist_triangle u vbar u'; rw [hu, dist_comm u vbar] at ht; exact ht
  exact ⟨hvu_lo, hvu'_lo, hvbar_u, hvbar_u', by linarith, by linarith⟩

/-- Two $k$-tuples $v, \bar{v} : \mathrm{Fin}\, k \to \Sigma_x X$ are *opposite $\delta$-spherical
$k$-tuples* if each pair $(v_i, \bar{v}_i)$ is opposite $\delta$-spherical and all cross-angles
($i \ne j$) are strictly less than $\pi / 2 + \delta$. -/
def IsOppositeDeltaSphericalTuple {x : X} {k : ℕ} (δ : ℝ)
    (v vbar : Fin k → SpaceOfDirections X x) : Prop :=
  (∀ i, IsOppositeDeltaSphericalDir δ (v i) (vbar i)) ∧
  (∀ i j, i ≠ j → dist (v i) (vbar j) < Real.pi / 2 + δ ∧
    dist (v i) (v j) < Real.pi / 2 + δ ∧ dist (vbar i) (vbar j) < Real.pi / 2 + δ)

theorem isOppositeDeltaSphericalTuple_def {x : X} {k : ℕ} (δ : ℝ)
    (v vbar : Fin k → SpaceOfDirections X x) :
    IsOppositeDeltaSphericalTuple δ v vbar =
      ((∀ i, IsOppositeDeltaSphericalDir δ (v i) (vbar i)) ∧
      (∀ i j, i ≠ j → dist (v i) (vbar j) < Real.pi / 2 + δ ∧
        dist (v i) (v j) < Real.pi / 2 + δ ∧ dist (vbar i) (vbar j) < Real.pi / 2 + δ)) := rfl

@[grind =] theorem isOppositeDeltaSphericalTuple_iff {x : X} {k : ℕ} {δ : ℝ}
    {v vbar : Fin k → SpaceOfDirections X x} :
    IsOppositeDeltaSphericalTuple δ v vbar ↔
      (∀ i, IsOppositeDeltaSphericalDir δ (v i) (vbar i)) ∧
      (∀ i j, i ≠ j → dist (v i) (vbar j) < Real.pi / 2 + δ ∧
        dist (v i) (v j) < Real.pi / 2 + δ ∧ dist (vbar i) (vbar j) < Real.pi / 2 + δ) := Iff.rfl

/-- A $k$-tuple $v : \mathrm{Fin}\, k \to \Sigma_x X$ is a *$\delta$-spherical $k$-tuple* if it
admits an opposite $\delta$-spherical $k$-tuple. -/
def IsDeltaSphericalTuple {x : X} {k : ℕ} (δ : ℝ) (v : Fin k → SpaceOfDirections X x) : Prop :=
  ∃ vbar : Fin k → SpaceOfDirections X x, IsOppositeDeltaSphericalTuple δ v vbar

theorem isDeltaSphericalTuple_def {x : X} {k : ℕ} (δ : ℝ) (v : Fin k → SpaceOfDirections X x) :
    IsDeltaSphericalTuple δ v =
      (∃ vbar : Fin k → SpaceOfDirections X x, IsOppositeDeltaSphericalTuple δ v vbar) := rfl

@[grind =] theorem isDeltaSphericalTuple_iff {x : X} {k : ℕ} {δ : ℝ}
    {v : Fin k → SpaceOfDirections X x} : IsDeltaSphericalTuple δ v ↔
      ∃ vbar : Fin k → SpaceOfDirections X x, IsOppositeDeltaSphericalTuple δ v vbar := Iff.rfl

theorem IsOppositeDeltaSphericalTuple.symm {x : X} {k : ℕ} {δ : ℝ}
    {v vbar : Fin k → SpaceOfDirections X x} (h : IsOppositeDeltaSphericalTuple δ v vbar) :
    IsOppositeDeltaSphericalTuple δ vbar v :=
  ⟨fun i ↦ (h.1 i).symm, fun i j hij ↦
    ⟨by rw [dist_comm]; exact (h.2 j i hij.symm).1, (h.2 i j hij).2.2, (h.2 i j hij).2.1⟩⟩

theorem IsOppositeDeltaSphericalTuple.mono {x : X} {k : ℕ} {δ₁ δ₂ : ℝ}
    {v vbar : Fin k → SpaceOfDirections X x} (h : IsOppositeDeltaSphericalTuple δ₁ v vbar)
    (hδ : δ₁ ≤ δ₂) : IsOppositeDeltaSphericalTuple δ₂ v vbar :=
  ⟨fun i ↦ (h.1 i).mono hδ, fun i j hij ↦
    ⟨by linarith [(h.2 i j hij).1], by linarith [(h.2 i j hij).2.1],
      by linarith [(h.2 i j hij).2.2]⟩⟩

theorem IsDeltaSphericalTuple.mono {x : X} {k : ℕ} {δ₁ δ₂ : ℝ}
    {v : Fin k → SpaceOfDirections X x} (h : IsDeltaSphericalTuple δ₁ v) (hδ : δ₁ ≤ δ₂) :
    IsDeltaSphericalTuple δ₂ v := let ⟨vbar, hv⟩ := h; ⟨vbar, hv.mono hδ⟩

/-- A $k$-tuple $p : \mathrm{Fin}\, k \to X$ is a *$(k, \delta)$-strainer at $x$* if $p_i \ne x$
for all $i$ and the starting directions of $[x, p_i]$ form a $\delta$-spherical $k$-tuple in
$\Sigma_x X$. -/
def IsCATZeroStrainerAt {k : ℕ} (δ : ℝ) (p : Fin k → X) (x : X) : Prop :=
  ∃ hp : ∀ i, p i ≠ x, IsDeltaSphericalTuple δ (fun i ↦ catZeroDirection x (p i) (hp i))

theorem isCATZeroStrainerAt_def {k : ℕ} (δ : ℝ) (p : Fin k → X) (x : X) :
    IsCATZeroStrainerAt δ p x = (∃ hp : ∀ i, p i ≠ x,
      IsDeltaSphericalTuple δ (fun i ↦ catZeroDirection x (p i) (hp i))) := rfl

@[grind =] theorem isCATZeroStrainerAt_iff {k : ℕ} {δ : ℝ} {p : Fin k → X} {x : X} :
    IsCATZeroStrainerAt δ p x ↔ ∃ hp : ∀ i, p i ≠ x,
      IsDeltaSphericalTuple δ (fun i ↦ catZeroDirection x (p i) (hp i)) := Iff.rfl

/-- Two $k$-tuples $p, q : \mathrm{Fin}\, k \to X$ are *opposite $(k, \delta)$-strainers at $x$*
if their starting directions at $x$ form opposite $\delta$-spherical $k$-tuples. -/
def AreOppositeCATZeroStrainersAt {k : ℕ} (δ : ℝ) (p q : Fin k → X) (x : X) : Prop :=
  ∃ (hp : ∀ i, p i ≠ x) (hq : ∀ i, q i ≠ x),
    IsOppositeDeltaSphericalTuple δ (fun i ↦ catZeroDirection x (p i) (hp i))
      (fun i ↦ catZeroDirection x (q i) (hq i))

theorem areOppositeCATZeroStrainersAt_def {k : ℕ} (δ : ℝ) (p q : Fin k → X) (x : X) :
    AreOppositeCATZeroStrainersAt δ p q x = (∃ (hp : ∀ i, p i ≠ x) (hq : ∀ i, q i ≠ x),
      IsOppositeDeltaSphericalTuple δ (fun i ↦ catZeroDirection x (p i) (hp i))
        (fun i ↦ catZeroDirection x (q i) (hq i))) := rfl

@[grind =] theorem areOppositeCATZeroStrainersAt_iff {k : ℕ} {δ : ℝ} {p q : Fin k → X} {x : X} :
    AreOppositeCATZeroStrainersAt δ p q x ↔ ∃ (hp : ∀ i, p i ≠ x) (hq : ∀ i, q i ≠ x),
      IsOppositeDeltaSphericalTuple δ (fun i ↦ catZeroDirection x (p i) (hp i))
        (fun i ↦ catZeroDirection x (q i) (hq i)) := Iff.rfl

/-- A $k$-tuple $p$ is a *$(k, \delta)$-strainer on $A$* if it is a $(k, \delta)$-strainer at every
$x \in A$. -/
def IsCATZeroStrainerOn {k : ℕ} (δ : ℝ) (p : Fin k → X) (A : Set X) : Prop :=
  ∀ x ∈ A, IsCATZeroStrainerAt δ p x

theorem isCATZeroStrainerOn_def {k : ℕ} (δ : ℝ) (p : Fin k → X) (A : Set X) :
    IsCATZeroStrainerOn δ p A = (∀ x ∈ A, IsCATZeroStrainerAt δ p x) := rfl

@[grind =] theorem isCATZeroStrainerOn_iff {k : ℕ} {δ : ℝ} {p : Fin k → X} {A : Set X} :
    IsCATZeroStrainerOn δ p A ↔ ∀ x ∈ A, IsCATZeroStrainerAt δ p x := Iff.rfl

/-- Two $k$-tuples $p, q$ are *opposite $(k, \delta)$-strainers on $A$* if they are opposite
$(k, \delta)$-strainers at every $x \in A$. -/
def AreOppositeCATZeroStrainersOn {k : ℕ} (δ : ℝ) (p q : Fin k → X) (A : Set X) : Prop :=
  ∀ x ∈ A, AreOppositeCATZeroStrainersAt δ p q x

theorem areOppositeCATZeroStrainersOn_def {k : ℕ} (δ : ℝ) (p q : Fin k → X) (A : Set X) :
    AreOppositeCATZeroStrainersOn δ p q A =
      (∀ x ∈ A, AreOppositeCATZeroStrainersAt δ p q x) := rfl

@[grind =] theorem areOppositeCATZeroStrainersOn_iff {k : ℕ} {δ : ℝ} {p q : Fin k → X} {A : Set X} :
    AreOppositeCATZeroStrainersOn δ p q A ↔
      ∀ x ∈ A, AreOppositeCATZeroStrainersAt δ p q x := Iff.rfl

@[simp] theorem isCATZeroStrainerAt_zero (δ : ℝ) (p : Fin 0 → X) (x : X) :
    IsCATZeroStrainerAt δ p x :=
  ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

@[simp] theorem areOppositeCATZeroStrainersAt_zero (δ : ℝ) (p q : Fin 0 → X) (x : X) :
    AreOppositeCATZeroStrainersAt δ p q x :=
  ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

theorem IsCATZeroStrainerAt.mono {k : ℕ} {δ₁ δ₂ : ℝ} {p : Fin k → X} {x : X}
    (h : IsCATZeroStrainerAt δ₁ p x) (hδ : δ₁ ≤ δ₂) : IsCATZeroStrainerAt δ₂ p x :=
  let ⟨hp, ht⟩ := h; ⟨hp, ht.mono hδ⟩

theorem AreOppositeCATZeroStrainersAt.mono {k : ℕ} {δ₁ δ₂ : ℝ} {p q : Fin k → X} {x : X}
    (h : AreOppositeCATZeroStrainersAt δ₁ p q x) (hδ : δ₁ ≤ δ₂) :
    AreOppositeCATZeroStrainersAt δ₂ p q x := let ⟨hp, hq, ht⟩ := h; ⟨hp, hq, ht.mono hδ⟩

theorem AreOppositeCATZeroStrainersAt.symm {k : ℕ} {δ : ℝ} {p q : Fin k → X} {x : X}
    (h : AreOppositeCATZeroStrainersAt δ p q x) : AreOppositeCATZeroStrainersAt δ q p x :=
  let ⟨hp, hq, ht⟩ := h; ⟨hq, hp, ht.symm⟩

theorem AreOppositeCATZeroStrainersAt.isCATZeroStrainerAt_left {k : ℕ} {δ : ℝ} {p q : Fin k → X}
    {x : X} (h : AreOppositeCATZeroStrainersAt δ p q x) : IsCATZeroStrainerAt δ p x :=
  let ⟨hp, hq, ht⟩ := h; ⟨hp, fun i ↦ catZeroDirection x (q i) (hq i), ht⟩

theorem AreOppositeCATZeroStrainersAt.isCATZeroStrainerAt_right {k : ℕ} {δ : ℝ} {p q : Fin k → X}
    {x : X} (h : AreOppositeCATZeroStrainersAt δ p q x) : IsCATZeroStrainerAt δ q x :=
  h.symm.isCATZeroStrainerAt_left

theorem IsCATZeroStrainerOn.mono {k : ℕ} {δ₁ δ₂ : ℝ} {p : Fin k → X} {A : Set X}
    (h : IsCATZeroStrainerOn δ₁ p A) (hδ : δ₁ ≤ δ₂) : IsCATZeroStrainerOn δ₂ p A :=
  fun x hx ↦ (h x hx).mono hδ

theorem IsCATZeroStrainerOn.subset {k : ℕ} {δ : ℝ} {p : Fin k → X} {A B : Set X}
    (h : IsCATZeroStrainerOn δ p B) (hAB : A ⊆ B) : IsCATZeroStrainerOn δ p A :=
  fun x hx ↦ h x (hAB hx)

theorem AreOppositeCATZeroStrainersOn.mono {k : ℕ} {δ₁ δ₂ : ℝ} {p q : Fin k → X} {A : Set X}
    (h : AreOppositeCATZeroStrainersOn δ₁ p q A) (hδ : δ₁ ≤ δ₂) :
    AreOppositeCATZeroStrainersOn δ₂ p q A := fun x hx ↦ (h x hx).mono hδ

theorem AreOppositeCATZeroStrainersOn.subset {k : ℕ} {δ : ℝ} {p q : Fin k → X} {A B : Set X}
    (h : AreOppositeCATZeroStrainersOn δ p q B) (hAB : A ⊆ B) :
    AreOppositeCATZeroStrainersOn δ p q A := fun x hx ↦ h x (hAB hx)

/-- A positive radius $\sigma > 0$ is a *straining radius* for $(p, \delta)$ at $x$ if for every
$y \in B(x, \sigma)$ and every unit-distance opposite tuple $q$ at $x$, $p$ and $q$ are opposite
$(k, 3\delta)$-strainers on $B(y, \sigma)$. -/
def IsStrainingRadiusAt {k : ℕ} (δ : ℝ) (p : Fin k → X) (x : X) (σ : ℝ) : Prop :=
  0 < σ ∧ ∀ y ∈ ball x σ, ∀ q : Fin k → X,
    (∀ i, dist x (q i) = 1 ∧ ∃ (hp : p i ≠ x) (hq : q i ≠ x),
      dist (catZeroDirection x (p i) hp) (catZeroDirection x (q i) hq) = Real.pi) →
    AreOppositeCATZeroStrainersOn (3 * δ) p q (ball y σ)

theorem isStrainingRadiusAt_def {k : ℕ} (δ : ℝ) (p : Fin k → X) (x : X) (σ : ℝ) :
    IsStrainingRadiusAt δ p x σ = (0 < σ ∧ ∀ y ∈ ball x σ, ∀ q : Fin k → X,
      (∀ i, dist x (q i) = 1 ∧ ∃ (hp : p i ≠ x) (hq : q i ≠ x),
        dist (catZeroDirection x (p i) hp) (catZeroDirection x (q i) hq) = Real.pi) →
      AreOppositeCATZeroStrainersOn (3 * δ) p q (ball y σ)) := rfl

@[grind =] theorem isStrainingRadiusAt_iff {k : ℕ} {δ : ℝ} {p : Fin k → X} {x : X} {σ : ℝ} :
    IsStrainingRadiusAt δ p x σ ↔ 0 < σ ∧ ∀ y ∈ ball x σ, ∀ q : Fin k → X,
      (∀ i, dist x (q i) = 1 ∧ ∃ (hp : p i ≠ x) (hq : q i ≠ x),
        dist (catZeroDirection x (p i) hp) (catZeroDirection x (q i) hq) = Real.pi) →
      AreOppositeCATZeroStrainersOn (3 * δ) p q (ball y σ) := Iff.rfl

theorem IsStrainingRadiusAt.mono_radius {k : ℕ} {δ : ℝ} {p : Fin k → X} {x : X} {σ₁ σ₂ : ℝ}
    (h : IsStrainingRadiusAt δ p x σ₂) (hσ₁ : 0 < σ₁) (h12 : σ₁ ≤ σ₂) :
    IsStrainingRadiusAt δ p x σ₁ :=
  ⟨hσ₁, fun y hy q hq ↦ (h.2 y (ball_subset_ball h12 hy) q hq).subset (ball_subset_ball h12)⟩

/-- A $k$-tuple $p$ together with an additional point $q$ is an *extended $(k, \delta)$-strainer
at $x$* if $q \ne x$, $p$ is a $(k, \delta)$-strainer at $x$, and both $q$ and every opposite point
$q' \ne x$ ($\angle_x(q, q') = \pi$) make angle $< \pi / 2 + \delta$ with every $p_i$ at $x$. -/
def IsExtendedCATZeroStrainerAt {k : ℕ} (δ : ℝ) (p : Fin k → X) (q x : X) : Prop :=
  q ≠ x ∧ IsCATZeroStrainerAt δ p x ∧
    ∀ i : Fin k, catZeroAngle x q (p i) < Real.pi / 2 + δ ∧
      ∀ q' : X, q' ≠ x → catZeroAngle x q q' = Real.pi →
        catZeroAngle x q' (p i) < Real.pi / 2 + δ

theorem isExtendedCATZeroStrainerAt_def {k : ℕ} (δ : ℝ) (p : Fin k → X) (q x : X) :
    IsExtendedCATZeroStrainerAt δ p q x = (q ≠ x ∧ IsCATZeroStrainerAt δ p x ∧
      ∀ i : Fin k, catZeroAngle x q (p i) < Real.pi / 2 + δ ∧
        ∀ q' : X, q' ≠ x → catZeroAngle x q q' = Real.pi →
          catZeroAngle x q' (p i) < Real.pi / 2 + δ) := rfl

@[grind =] theorem isExtendedCATZeroStrainerAt_iff {k : ℕ} {δ : ℝ} {p : Fin k → X} {q x : X} :
    IsExtendedCATZeroStrainerAt δ p q x ↔ q ≠ x ∧ IsCATZeroStrainerAt δ p x ∧
      ∀ i : Fin k, catZeroAngle x q (p i) < Real.pi / 2 + δ ∧
        ∀ q' : X, q' ≠ x → catZeroAngle x q q' = Real.pi →
          catZeroAngle x q' (p i) < Real.pi / 2 + δ := Iff.rfl

/-- An extended $(k, \delta)$-strainer on a subset $A \subseteq X$. -/
def IsExtendedCATZeroStrainerOn {k : ℕ} (δ : ℝ) (p : Fin k → X) (q : X) (A : Set X) : Prop :=
  ∀ x ∈ A, IsExtendedCATZeroStrainerAt δ p q x

theorem isExtendedCATZeroStrainerOn_def {k : ℕ} (δ : ℝ) (p : Fin k → X) (q : X) (A : Set X) :
    IsExtendedCATZeroStrainerOn δ p q A = (∀ x ∈ A, IsExtendedCATZeroStrainerAt δ p q x) := rfl

@[grind =] theorem isExtendedCATZeroStrainerOn_iff {k : ℕ} {δ : ℝ} {p : Fin k → X} {q : X}
    {A : Set X} :
    IsExtendedCATZeroStrainerOn δ p q A ↔ ∀ x ∈ A, IsExtendedCATZeroStrainerAt δ p q x := Iff.rfl

/-- Equivalence characterizing `Metric.IsExtendedCATZeroStrainerAt` directly via antipodes in
`SpaceOfDirections X x`. -/
theorem isExtendedCATZeroStrainerAt_iff_spaceOfDirections {k : ℕ} {δ : ℝ} {p : Fin k → X}
    {q x : X} :
    IsExtendedCATZeroStrainerAt δ p q x ↔
      ∃ (hq : q ≠ x) (hp : ∀ i, p i ≠ x),
        IsDeltaSphericalTuple δ (fun i ↦ catZeroDirection x (p i) (hp i)) ∧
        ∀ i : Fin k,
          dist (catZeroDirection x q hq) (catZeroDirection x (p i) (hp i)) < Real.pi / 2 + δ ∧
          ∀ w : SpaceOfDirections X x, dist (catZeroDirection x q hq) w = Real.pi →
            dist w (catZeroDirection x (p i) (hp i)) < Real.pi / 2 + δ := by
  constructor
  · rintro ⟨hq, ⟨hp, htu⟩, hang⟩
    refine ⟨hq, hp, htu, fun i ↦ ⟨?_, fun w hw ↦ ?_⟩⟩
    · rw [dist_catZeroDirection_eq_catZeroAngle]; exact (hang i).1
    · obtain ⟨q', hq', rfl⟩ := catZeroDirection_surjective w
      rw [dist_catZeroDirection_eq_catZeroAngle] at hw ⊢; exact (hang i).2 q' hq' hw
  · rintro ⟨hq, hp, htu, hang⟩
    refine ⟨hq, ⟨hp, htu⟩, fun i ↦ ⟨?_, fun q' hq' hpi ↦ ?_⟩⟩
    · rw [← dist_catZeroDirection_eq_catZeroAngle hq (hp i)]; exact (hang i).1
    · rw [← dist_catZeroDirection_eq_catZeroAngle hq' (hp i)]
      exact (hang i).2 (catZeroDirection x q' hq')
        (by rw [dist_catZeroDirection_eq_catZeroAngle]; exact hpi)

@[simp] theorem isExtendedCATZeroStrainerAt_zero_iff (δ : ℝ) (p : Fin 0 → X) (q x : X) :
    IsExtendedCATZeroStrainerAt δ p q x ↔ q ≠ x :=
  ⟨fun h ↦ h.1, fun hq ↦ ⟨hq, isCATZeroStrainerAt_zero δ p x, fun i ↦ Fin.elim0 i⟩⟩

theorem IsExtendedCATZeroStrainerAt.mono {k : ℕ} {δ₁ δ₂ : ℝ} {p : Fin k → X} {q x : X}
    (h : IsExtendedCATZeroStrainerAt δ₁ p q x) (hδ : δ₁ ≤ δ₂) :
    IsExtendedCATZeroStrainerAt δ₂ p q x :=
  ⟨h.1, h.2.1.mono hδ, fun i ↦
    ⟨by linarith [(h.2.2 i).1], fun q' hq' hpi ↦ by linarith [(h.2.2 i).2 q' hq' hpi]⟩⟩

theorem IsExtendedCATZeroStrainerOn.mono {k : ℕ} {δ₁ δ₂ : ℝ} {p : Fin k → X} {q : X} {A : Set X}
    (h : IsExtendedCATZeroStrainerOn δ₁ p q A) (hδ : δ₁ ≤ δ₂) :
    IsExtendedCATZeroStrainerOn δ₂ p q A := fun x hx ↦ (h x hx).mono hδ

theorem IsExtendedCATZeroStrainerOn.subset {k : ℕ} {δ : ℝ} {p : Fin k → X} {q : X} {A B : Set X}
    (h : IsExtendedCATZeroStrainerOn δ p q B) (hAB : A ⊆ B) :
    IsExtendedCATZeroStrainerOn δ p q A := fun x hx ↦ h x (hAB hx)

/-- A positive radius $\sigma > 0$ is an *extended straining radius* for $(p, q, \delta)$ at $x$ if
it is a straining radius for $(p, \delta)$ at $x$ and $(p, q)$ is an extended
$(k, 2\delta)$-strainer on $B(y, \sigma)$ for every $y \in B(x, \sigma)$. -/
def IsExtendedStrainingRadiusAt {k : ℕ} (δ : ℝ) (p : Fin k → X) (q x : X) (σ : ℝ) : Prop :=
  IsStrainingRadiusAt δ p x σ ∧
    ∀ y ∈ ball x σ, IsExtendedCATZeroStrainerOn (2 * δ) p q (ball y σ)

theorem isExtendedStrainingRadiusAt_def {k : ℕ} (δ : ℝ) (p : Fin k → X) (q x : X) (σ : ℝ) :
    IsExtendedStrainingRadiusAt δ p q x σ = (IsStrainingRadiusAt δ p x σ ∧
      ∀ y ∈ ball x σ, IsExtendedCATZeroStrainerOn (2 * δ) p q (ball y σ)) := rfl

@[grind =] theorem isExtendedStrainingRadiusAt_iff {k : ℕ} {δ : ℝ} {p : Fin k → X} {q x : X}
    {σ : ℝ} : IsExtendedStrainingRadiusAt δ p q x σ ↔ IsStrainingRadiusAt δ p x σ ∧
      ∀ y ∈ ball x σ, IsExtendedCATZeroStrainerOn (2 * δ) p q (ball y σ) := Iff.rfl

theorem IsExtendedStrainingRadiusAt.mono_radius {k : ℕ} {δ : ℝ} {p : Fin k → X} {q x : X}
    {σ₁ σ₂ : ℝ} (h : IsExtendedStrainingRadiusAt δ p q x σ₂) (hσ₁ : 0 < σ₁) (h12 : σ₁ ≤ σ₂) :
    IsExtendedStrainingRadiusAt δ p q x σ₁ :=
  ⟨h.1.mono_radius hσ₁ h12, fun y hy ↦
    (h.2 y (ball_subset_ball h12 hy)).subset (ball_subset_ball h12)⟩

end Strainers

section StrainerWitnesses

/-- Positive witness in $\mathbb{R}^{n+1}$: for every $\delta > 0$, the standard basis points
$e_0, \dots, e_n$ form a $(n + 1, \delta)$-strainer at $0$. -/
theorem isCATZeroStrainerAt_euclidean_basis (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    IsCATZeroStrainerAt δ
      (fun i : Fin (n + 1) ↦ (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 1))))
      (0 : EuclideanSpace ℝ (Fin (n + 1))) := by
  let e : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) := fun i ↦ EuclideanSpace.single i 1
  have he_ne : ∀ i, e i ≠ 0 := fun i h ↦ by have := congrArg (‖·‖) h; simp [e] at this
  have hne_neg : ∀ i, -e i ≠ 0 := fun i h ↦ he_ne i (neg_eq_zero.mp h)
  let vbar : Fin (n + 1) → SpaceOfDirections (EuclideanSpace ℝ (Fin (n + 1))) 0 :=
    fun i ↦ catZeroDirection 0 (-e i) (hne_neg i)
  refine ⟨he_ne, vbar, fun i w ↦ ?_, fun i j hij ↦ ?_⟩
  · obtain ⟨q, _, rfl⟩ := catZeroDirection_surjective w
    rw [dist_catZeroDirection_eq_catZeroAngle, dist_catZeroDirection_eq_catZeroAngle,
      catZeroAngle_eq_innerProduct_angle, catZeroAngle_eq_innerProduct_angle,
      sub_zero, sub_zero, sub_zero, InnerProductGeometry.angle_comm q (-e i),
      InnerProductGeometry.angle_neg_left]
    change InnerProductGeometry.angle (e i) q + (Real.pi - InnerProductGeometry.angle (e i) q) < _
    linarith
  · have horth : ⟪e i, e j⟫ = 0 := by simp [e, PiLp.inner_apply, hij]
    have hvv : InnerProductGeometry.angle (e i) (e j) = Real.pi / 2 := by
      simp [InnerProductGeometry.angle, horth]
    have hvb : InnerProductGeometry.angle (e i) (-e j) = Real.pi / 2 := by
      rw [InnerProductGeometry.angle_neg_right, hvv]; ring
    have hbb : InnerProductGeometry.angle (-e i) (-e j) = Real.pi / 2 := by
      rw [InnerProductGeometry.angle_neg_neg, hvv]
    refine ⟨?_, ?_, ?_⟩
    · rw [dist_catZeroDirection_eq_catZeroAngle, catZeroAngle_eq_innerProduct_angle,
        sub_zero, sub_zero]; change InnerProductGeometry.angle (e i) (-e j) < _; linarith
    · rw [dist_catZeroDirection_eq_catZeroAngle, catZeroAngle_eq_innerProduct_angle,
        sub_zero, sub_zero]; change InnerProductGeometry.angle (e i) (e j) < _; linarith
    · rw [dist_catZeroDirection_eq_catZeroAngle, catZeroAngle_eq_innerProduct_angle,
        sub_zero, sub_zero, hbb]; linarith

/-- Positive witness in $\mathbb{R}^2$: the standard basis $(e_0, e_1)$ forms a
$(2, \delta)$-strainer at $0$ for every $\delta > 0$. -/
theorem isCATZeroStrainerAt_euclideanFin2_basis {δ : ℝ} (hδ : 0 < δ) :
    IsCATZeroStrainerAt δ
      (fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))
      (0 : EuclideanSpace ℝ (Fin 2)) :=
  isCATZeroStrainerAt_euclidean_basis 1 hδ

/-- Negative witness in $\mathbb{R}^2$: the duplicate pair $(e_0, e_0)$ is not a
$(2, 1 / 4)$-strainer at $0$. -/
theorem not_isCATZeroStrainerAt_euclideanFin2_dup :
    ¬ IsCATZeroStrainerAt (1 / 4)
      (fun _ : Fin 2 ↦ (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))
      (0 : EuclideanSpace ℝ (Fin 2)) := by
  rintro ⟨hp, vbar, hdir, hcross⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hneg_ne : -e₀ ≠ 0 := fun h ↦ hp 0 (neg_eq_zero.mp h)
  let a : SpaceOfDirections (EuclideanSpace ℝ (Fin 2)) 0 := catZeroDirection 0 (-e₀) hneg_ne
  have hpi : dist (catZeroDirection 0 e₀ (hp 0)) a = Real.pi := by
    rw [dist_catZeroDirection_eq_catZeroAngle, catZeroAngle_eq_innerProduct_angle,
      sub_zero, sub_zero, InnerProductGeometry.angle_neg_right,
      InnerProductGeometry.angle_self (hp 0), sub_zero]
  have h1 := hdir 1 a
  have h01 := (hcross 0 1 (by decide)).1
  have htri : dist (catZeroDirection 0 e₀ (hp 0)) a ≤
      dist (catZeroDirection 0 e₀ (hp 0)) (vbar 1) + dist (vbar 1) a := dist_triangle _ _ _
  rw [dist_comm (vbar 1) a] at htri
  have hpi' : dist (catZeroDirection 0 e₀ (hp 1)) a = Real.pi := hpi
  linarith [Real.pi_gt_three]

/-- Positive witness in $\mathbb{R}^2$: `(![e₀], e₁)` is an extended $(1, \delta)$-strainer at
`0` for every `δ > 0`. -/
theorem isExtendedCATZeroStrainerAt_euclideanFin2_basis {δ : ℝ} (hδ : 0 < δ) :
    IsExtendedCATZeroStrainerAt δ
      (fun _ : Fin 1 ↦ (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))
      (EuclideanSpace.single 1 (1 : ℝ)) (0 : EuclideanSpace ℝ (Fin 2)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀ : e₀ ≠ 0 := fun h ↦ by have := congrArg (‖·‖) h; simp [e₀] at this
  have he₁ : e₁ ≠ 0 := fun h ↦ by have := congrArg (‖·‖) h; simp [e₁] at this
  have h1 : IsCATZeroStrainerAt δ (fun _ : Fin 1 ↦ e₀) 0 := by
    obtain ⟨_, vbar2, hv1, _⟩ := isCATZeroStrainerAt_euclideanFin2_basis hδ
    have he₀' : ∀ _ : Fin 1, e₀ ≠ 0 := fun _ ↦ he₀
    exact ⟨he₀', fun _ ↦ vbar2 0, fun _ w ↦ by simpa [e₀] using hv1 0 w,
      fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
  have horth : ⟪e₁, e₀⟫ = 0 := by simp [e₀, e₁, PiLp.inner_apply]
  have hpi2 : InnerProductGeometry.angle e₁ e₀ = Real.pi / 2 := by
    simp [InnerProductGeometry.angle, horth]
  refine ⟨he₁, h1, fun _ ↦ ⟨?_, fun q' hq' hqq' ↦ ?_⟩⟩
  · rw [catZeroAngle_eq_innerProduct_angle, sub_zero, sub_zero]; linarith [hpi2]
  · rw [catZeroAngle_eq_innerProduct_angle, sub_zero, sub_zero] at hqq' ⊢
    obtain ⟨_, r, hr, rfl⟩ := InnerProductGeometry.angle_eq_pi_iff.mp hqq'
    rw [InnerProductGeometry.angle_smul_left_of_neg e₁ e₀ hr, InnerProductGeometry.angle_neg_left,
      hpi2]
    linarith

/-- Negative witness in $\mathbb{R}^2$: collinear `(![e₀], e₀)` is not an extended
$(1, 1/4)$-strainer at `0`. -/
theorem not_isExtendedCATZeroStrainerAt_euclideanFin2_collinear :
    ¬ IsExtendedCATZeroStrainerAt (1 / 4)
      (fun _ : Fin 1 ↦ (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))
      (EuclideanSpace.single 0 (1 : ℝ)) (0 : EuclideanSpace ℝ (Fin 2)) := by
  rintro ⟨he₀, -, h⟩
  have hneg : -EuclideanSpace.single 0 (1 : ℝ) ≠ (0 : EuclideanSpace ℝ (Fin 2)) :=
    neg_ne_zero.mpr he₀
  have hpi : catZeroAngle (0 : EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single 0 (1 : ℝ)) (-EuclideanSpace.single 0 (1 : ℝ)) = Real.pi := by
    rw [catZeroAngle_eq_innerProduct_angle, sub_zero, sub_zero,
      InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_self he₀, sub_zero]
  have hlt := (h 0).2 (-EuclideanSpace.single 0 1) hneg hpi
  rw [catZeroAngle_eq_innerProduct_angle, sub_zero, sub_zero,
    InnerProductGeometry.angle_neg_left, InnerProductGeometry.angle_self he₀, sub_zero] at hlt
  linarith [Real.pi_gt_three]

end StrainerWitnesses

/-! ### 4. External GCBA, Thurston, and Curvature-Improvement Hypotheses -/

section ExternalPillars

/-- Pointed rescaled tangent-cone splitting and straining-radius stability for sequences of
extended $(k, \delta_l)$-strainers drifting to infinity around points of a relatively compact
subset of a geodesically complete $\mathrm{CAT}(0)$ space. -/
def GCBARescaledTangentConeHypothesis (X : Type) [MetricSpace X] [TauCeti.IsCATZeroSpace X] :
    Prop :=
  ∀ [CompleteSpace X] [LocallyCompactSpace X] [SecondCountableTopology X],
    IsGeodesicallyComplete X →
  ∀ (k : ℕ) (V : Set X), IsCompact (closure V) →
  ∀ (δ ε : ℕ → ℝ) (x : ℕ → X) (p : ℕ → Fin k → X) (q : ℕ → X),
  (∀ l, 0 < δ l) → Tendsto δ atTop (𝓝 0) →
  ∀ (hε : ∀ l, 0 < ε l), Tendsto ε atTop (𝓝 0) →
  (∀ l, ∃ corr : Set (RescaledMetric (1 / ε l) (one_div_pos.mpr (hε l))
      ↥(closedBall (x l) (((l : ℝ) + 1) * ε l)) ×
      ↥(closedBall (MetricCone.vertex : MetricCone (SpaceOfDirections X (x l))) ((l : ℝ) + 1))),
    GromovHausdorff.IsMetricCorrespondence corr ∧
      ∀ a ∈ corr, ∀ b ∈ corr, |dist a.1 b.1 - dist a.2 b.2| ≤ 1 / ((l : ℝ) + 1)) →
  (∀ l, x l ∈ V) → (∀ l, IsExtendedCATZeroStrainerAt (δ l) (p l) (q l) (x l)) →
  (∀ (l : ℕ) (i : Fin k), ((l : ℝ) + 1) * ε l ≤ dist (p l i) (x l)) →
  (∀ l : ℕ, ((l : ℝ) + 1) * ε l ≤ dist (q l) (x l)) →
  ∃ (φ : ℕ → ℕ) (S' Binf : Type) (_ : MetricSpace S') (_ : CompactSpace S')
    (_ : IsCATKappaSpace 1 S') (v : S') (_ : MetricSpace Binf) (_ : CompactSpace Binf)
    (d : ℕ) (Cinf : ℝ) (η : ℕ → ℝ) (ρinf binf : Binf → ℝ) (Φinf : Binf → EuclideanSpace ℝ (Fin k))
    (α : ∀ l, RescaledMetric (1 / ε (φ l)) (one_div_pos.mpr (hε (φ l)))
      ↥(closedBall (x (φ l)) (2 * ε (φ l))) → Binf)
    (β : ∀ l, Binf → RescaledMetric (1 / ε (φ l)) (one_div_pos.mpr (hε (φ l)))
      ↥(closedBall (x (φ l)) (2 * ε (φ l)))),
    StrictMono φ ∧ 0 < Cinf ∧
    HasCoveringDimLE Binf d ∧ (∀ l, HasCoveringDimLE ↥(closedBall (x (φ l)) (2 * ε (φ l))) d) ∧
    (∀ u w, |ρinf u - ρinf w| ≤ dist u w) ∧
    (∀ u w, dist (Φinf u) (Φinf w) ≤ Real.sqrt k * dist u w) ∧
    (∀ u w, |binf u - binf w| ≤ dist u w) ∧
    Nonempty (↥(closedBall v (Real.pi / 2)) ≃ₜ
      {u : Binf | ρinf u = 1 ∧ Φinf u = 0 ∧ binf u ≤ 0}) ∧
    (∀ l, 0 < η l) ∧ Tendsto η atTop (𝓝 0) ∧
    (∀ l, (∀ a b, |dist (α l a) (α l b) - dist a b| ≤ η l) ∧
      (∀ u w, |dist (β l u) (β l w) - dist u w| ≤ η l) ∧
      (∀ a, dist (β l (α l a)) a ≤ η l) ∧ (∀ u, dist (α l (β l u)) u ≤ η l) ∧
      (∀ a, |(1 / ε (φ l)) * dist (x (φ l)) a.1.1 - ρinf (α l a)| ≤ η l) ∧
      (∀ a, dist ((1 / ε (φ l)) •
        (catZeroDistMap (p (φ l)) a.1.1 - catZeroDistMap (p (φ l)) (x (φ l))))
          (Φinf (α l a)) ≤ η l) ∧
      (∀ a, |(1 / ε (φ l)) * (dist (q (φ l)) a.1.1 - dist (q (φ l)) (x (φ l))) - binf (α l a)| ≤
        η l)) ∧
    (∀ t ∈ Icc (0 : ℝ) (1 / 4), ∀ u : Binf, |ρinf u - 1| ≤ t → ‖Φinf u‖ ≤ t →
      (∃ u' : Binf, ρinf u' = 1 ∧ Φinf u' = 0 ∧ dist u u' ≤ Cinf * t) ∧
      (binf u ≤ t → ∃ u' : Binf, ρinf u' = 1 ∧ Φinf u' = 0 ∧ binf u' ≤ 0 ∧ dist u u' ≤ Cinf * t) ∧
      (|binf u| ≤ t → ∃ u' : Binf, ρinf u' = 1 ∧ Φinf u' = 0 ∧ binf u' = 0 ∧
        dist u u' ≤ Cinf * t)) ∧
    (∀ t ∈ Icc (0 : ℝ) (1 / 4), ∀ u : Binf, ρinf u = 1 → Φinf u = 0 → binf u ≤ 0 →
      -t ≤ binf u → ∃ u' : Binf, ρinf u' = 1 ∧ Φinf u' = 0 ∧ binf u' = 0 ∧ dist u u' ≤ Cinf * t) ∧
    ∀ δ₀ : ℝ, 0 < δ₀ → ∃ r : ℝ, 0 < r ∧
      ∀ᶠ l in atTop,
        (∀ z (hz : z ∈ closedBall (x (φ l)) (2 * ε (φ l))),
          (∃ u : Binf, ρinf u = 1 ∧ Φinf u = 0 ∧ dist (α l ⟨⟨z, hz⟩⟩) u ≤ 2 * r) →
          IsStrainingRadiusAt δ₀ (Fin.cons (x (φ l)) (p (φ l))) z (r * ε (φ l))) ∧
        (∀ w (hw : w ∈ closedBall (x (φ l)) (2 * ε (φ l))),
          (∃ u : Binf, ρinf u = 1 ∧ Φinf u = 0 ∧ binf u = 0 ∧ dist (α l ⟨⟨w, hw⟩⟩) u ≤ 2 * r) →
          IsExtendedStrainingRadiusAt δ₀ (Fin.cons (x (φ l)) (p (φ l))) (q (φ l)) w
            (r * ε (φ l)))

/-- Definitional characterization of `Metric.GCBARescaledTangentConeHypothesis`. -/
theorem gcbaRescaledTangentConeHypothesis_def (X : Type) [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] :
    GCBARescaledTangentConeHypothesis X ↔
      ∀ [CompleteSpace X] [LocallyCompactSpace X] [SecondCountableTopology X],
        IsGeodesicallyComplete X →
      ∀ (k : ℕ) (V : Set X), IsCompact (closure V) →
      ∀ (δ ε : ℕ → ℝ) (x : ℕ → X) (p : ℕ → Fin k → X) (q : ℕ → X),
      (∀ l, 0 < δ l) → Tendsto δ atTop (𝓝 0) →
      ∀ (hε : ∀ l, 0 < ε l), Tendsto ε atTop (𝓝 0) →
      (∀ l, ∃ corr : Set (RescaledMetric (1 / ε l) (one_div_pos.mpr (hε l))
          ↥(closedBall (x l) (((l : ℝ) + 1) * ε l)) ×
          ↥(closedBall (MetricCone.vertex : MetricCone (SpaceOfDirections X (x l)))
            ((l : ℝ) + 1))),
        GromovHausdorff.IsMetricCorrespondence corr ∧
          ∀ a ∈ corr, ∀ b ∈ corr, |dist a.1 b.1 - dist a.2 b.2| ≤ 1 / ((l : ℝ) + 1)) →
      (∀ l, x l ∈ V) → (∀ l, IsExtendedCATZeroStrainerAt (δ l) (p l) (q l) (x l)) →
      (∀ (l : ℕ) (i : Fin k), ((l : ℝ) + 1) * ε l ≤ dist (p l i) (x l)) →
      (∀ l : ℕ, ((l : ℝ) + 1) * ε l ≤ dist (q l) (x l)) →
      ∃ (φ : ℕ → ℕ) (S' Binf : Type) (_ : MetricSpace S') (_ : CompactSpace S')
        (_ : IsCATKappaSpace 1 S') (v : S') (_ : MetricSpace Binf) (_ : CompactSpace Binf)
        (d : ℕ) (Cinf : ℝ) (η : ℕ → ℝ) (ρinf binf : Binf → ℝ)
        (Φinf : Binf → EuclideanSpace ℝ (Fin k))
        (α : ∀ l, RescaledMetric (1 / ε (φ l)) (one_div_pos.mpr (hε (φ l)))
          ↥(closedBall (x (φ l)) (2 * ε (φ l))) → Binf)
        (β : ∀ l, Binf → RescaledMetric (1 / ε (φ l)) (one_div_pos.mpr (hε (φ l)))
          ↥(closedBall (x (φ l)) (2 * ε (φ l)))),
        StrictMono φ ∧ 0 < Cinf ∧
        HasCoveringDimLE Binf d ∧ (∀ l, HasCoveringDimLE ↥(closedBall (x (φ l)) (2 * ε (φ l))) d) ∧
        (∀ u w, |ρinf u - ρinf w| ≤ dist u w) ∧
        (∀ u w, dist (Φinf u) (Φinf w) ≤ Real.sqrt k * dist u w) ∧
        (∀ u w, |binf u - binf w| ≤ dist u w) ∧
        Nonempty (↥(closedBall v (Real.pi / 2)) ≃ₜ
          {u : Binf | ρinf u = 1 ∧ Φinf u = 0 ∧ binf u ≤ 0}) ∧
        (∀ l, 0 < η l) ∧ Tendsto η atTop (𝓝 0) ∧
        (∀ l, (∀ a b, |dist (α l a) (α l b) - dist a b| ≤ η l) ∧
          (∀ u w, |dist (β l u) (β l w) - dist u w| ≤ η l) ∧
          (∀ a, dist (β l (α l a)) a ≤ η l) ∧ (∀ u, dist (α l (β l u)) u ≤ η l) ∧
          (∀ a, |(1 / ε (φ l)) * dist (x (φ l)) a.1.1 - ρinf (α l a)| ≤ η l) ∧
          (∀ a, dist ((1 / ε (φ l)) •
            (catZeroDistMap (p (φ l)) a.1.1 - catZeroDistMap (p (φ l)) (x (φ l))))
              (Φinf (α l a)) ≤ η l) ∧
          (∀ a, |(1 / ε (φ l)) * (dist (q (φ l)) a.1.1 - dist (q (φ l)) (x (φ l))) -
            binf (α l a)| ≤ η l)) ∧
        (∀ t ∈ Icc (0 : ℝ) (1 / 4), ∀ u : Binf, |ρinf u - 1| ≤ t → ‖Φinf u‖ ≤ t →
          (∃ u' : Binf, ρinf u' = 1 ∧ Φinf u' = 0 ∧ dist u u' ≤ Cinf * t) ∧
          (binf u ≤ t → ∃ u' : Binf, ρinf u' = 1 ∧ Φinf u' = 0 ∧ binf u' ≤ 0 ∧
            dist u u' ≤ Cinf * t) ∧
          (|binf u| ≤ t → ∃ u' : Binf, ρinf u' = 1 ∧ Φinf u' = 0 ∧ binf u' = 0 ∧
            dist u u' ≤ Cinf * t)) ∧
        (∀ t ∈ Icc (0 : ℝ) (1 / 4), ∀ u : Binf, ρinf u = 1 → Φinf u = 0 → binf u ≤ 0 →
          -t ≤ binf u → ∃ u' : Binf, ρinf u' = 1 ∧ Φinf u' = 0 ∧ binf u' = 0 ∧
            dist u u' ≤ Cinf * t) ∧
        ∀ δ₀ : ℝ, 0 < δ₀ → ∃ r : ℝ, 0 < r ∧
          ∀ᶠ l in atTop,
            (∀ z (hz : z ∈ closedBall (x (φ l)) (2 * ε (φ l))),
              (∃ u : Binf, ρinf u = 1 ∧ Φinf u = 0 ∧ dist (α l ⟨⟨z, hz⟩⟩) u ≤ 2 * r) →
              IsStrainingRadiusAt δ₀ (Fin.cons (x (φ l)) (p (φ l))) z (r * ε (φ l))) ∧
            (∀ w (hw : w ∈ closedBall (x (φ l)) (2 * ε (φ l))),
              (∃ u : Binf, ρinf u = 1 ∧ Φinf u = 0 ∧ binf u = 0 ∧ dist (α l ⟨⟨w, hw⟩⟩) u ≤ 2 * r) →
              IsExtendedStrainingRadiusAt δ₀ (Fin.cons (x (φ l)) (p (φ l))) (q (φ l)) w
                (r * ε (φ l))) := Iff.rfl

/-- **GCBA $\mathrm{CAT}(0)$ structure hypothesis** (bundling Lytchak–Stadler geodesic completeness
of $\mathrm{CAT}(0)$ homology manifolds of dimension $\ge 1$, Hu and Ontaneda ANR criteria,
Lytchak–Nagano strainer openness, straining radii, building blocks, $L$-openness, fiber
deformation retraction and first variation, homology-manifold fibers, finite strainer rank on
compact sets, rescaled ball tangent-cone GH approximation, and rescaled tangent-cone / Busemann
limit splitting). -/
def GCBACATZeroStructureHypothesis : Prop :=
  (∀ (Y : Type) [MetricSpace Y] [SecondCountableTopology Y],
    HasFiniteCoveringDim Y → LocallyContractibleSpace Y →
      TopologicalSpace.IsAbsoluteNeighborhoodRetractForMetrizable Y) ∧
  ∀ (X : Type) [MetricSpace X] [CompleteSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [TauCeti.IsCATZeroSpace X],
    (∀ n : ℕ, 1 ≤ n → PaperLib.TopologicalSpace.IsHomologyManifold n X →
          IsGeodesicallyComplete X) ∧
    (IsGeodesicallyComplete X → ∀ K : Set X, IsCompact K → HasFiniteCoveringDim ↥K) ∧
    TopologicalSpace.IsAbsoluteNeighborhoodRetractForMetrizable X ∧
    (IsGeodesicallyComplete X → ∀ (k : ℕ) (δ : ℝ), 0 < δ → ∀ p : Fin k → X,
      IsOpen {x : X | IsCATZeroStrainerAt δ p x} ∧
      ∃ σ : ↥{x : X | IsCATZeroStrainerAt δ p x} → ℝ,
        Continuous σ ∧ ∀ x, IsStrainingRadiusAt δ p x.1 (σ x)) ∧
    (IsGeodesicallyComplete X →
      (∀ (x : X) (δ : ℝ), 0 < δ →
        ∃ r : ℝ, 0 < r ∧ IsCATZeroStrainerOn δ (fun _ : Fin 1 ↦ x) (ball x r \ {x})) ∧
      (∀ (k : ℕ) (δ : ℝ), 0 < δ → ∀ (U : Set X), IsOpen U → ∀ (p : Fin k → X),
        IsCATZeroStrainerOn δ p U → ∀ z ∈ U,
        ∃ r : ℝ, 0 < r ∧ ∃ c : ℝ, 0 < c ∧ ∃ W : Set X, IsOpen W ∧ W ⊆ U ∧
          {y ∈ ball z r \ {z} | dist (catZeroDistMap p y) (catZeroDistMap p z) < c * dist z y} ⊆
            W ∧
          IsCATZeroStrainerOn (4 * δ) (Fin.cons z p) W)) ∧
    (IsGeodesicallyComplete X → ∀ (m : ℕ), 1 ≤ m → ∀ (δ : ℝ), 0 < δ →
      ∀ (U : Set X), IsOpen U → ∀ (p : Fin m → X) (hp : ∀ x ∈ U, ∀ i, p i ≠ x),
      (m = 1 ∨ (20 * ((m - 1 : ℕ) : ℝ) * δ ≤ 1 ∧
        ∀ x (hx : x ∈ U), ∃ vbar : Fin m → SpaceOfDirections X x,
          (∀ i, dist (catZeroDirection x (p i) (hp x hx i)) (vbar i) = Real.pi) ∧
          ∀ i j, i ≠ j →
            dist (catZeroDirection x (p i) (hp x hx i))
              (catZeroDirection x (p j) (hp x hx j)) < Real.pi / 2 + 3 * δ ∧
            dist (catZeroDirection x (p i) (hp x hx i)) (vbar j) < Real.pi / 2 + 3 * δ ∧
            dist (vbar i) (vbar j) < Real.pi / 2 + 3 * δ)) →
      IsLOpenMap (2 * Real.sqrt m) (fun x : U ↦ catZeroDistMap p x.1)) ∧
    (IsGeodesicallyComplete X → ∀ (k : ℕ) (δ : ℝ), 0 < δ → 64 * (k : ℝ) * δ ≤ 1 →
      ∀ (x : X) (p q : Fin k → X) (r : ℝ), 0 < r →
      AreOppositeCATZeroStrainersOn (2 * δ) p q (ball x r) →
      ∃ Φ : ↥(ball x r) × unitInterval → ↥(ball x r),
        Continuous Φ ∧ (∀ z, Φ (z, 0) = z) ∧
        (∀ z, catZeroDistMap p (Φ (z, 1)).1 = catZeroDistMap p x) ∧
        (∀ z, catZeroDistMap p z.1 = catZeroDistMap p x → ∀ t, Φ (z, t) = z) ∧
        (∀ z t, dist x (Φ (z, t)).1 ≤ dist x z.1) ∧
        (∀ z t, dist z.1 (Φ (z, t)).1 ≤ 8 * (k : ℝ) * catZeroStrainerMaxDev p x z.1) ∧
        ∀ o : X, o ∉ ball x r →
          (∀ z ∈ ball x r, ∀ o' : X, o' ≠ z → catZeroAngle z o o' = Real.pi → ∀ i : Fin k,
            catZeroAngle z o (p i) < Real.pi / 2 + 2 * δ ∧
            catZeroAngle z o' (p i) < Real.pi / 2 + 2 * δ ∧
            catZeroAngle z o (q i) < Real.pi / 2 + 4 * δ ∧
            catZeroAngle z o' (q i) < Real.pi / 2 + 4 * δ) →
          ∀ z t, |dist o z.1 - dist o (Φ (z, t)).1| ≤
            4 * δ * (8 * (k : ℝ) * catZeroStrainerMaxDev p x z.1)) ∧
    (IsGeodesicallyComplete X → ∀ (n k : ℕ) (δ : ℝ), 0 < δ → 20 * (k : ℝ) * δ < 1 →
      ∀ (U : Set X), IsOpen U → PaperLib.TopologicalSpace.IsHomologyManifold n ↥U →
      ∀ (p : Fin k → X), IsCATZeroStrainerOn δ p U → ∀ x ∈ U,
      PaperLib.TopologicalSpace.IsHomologyManifold (n - k)
        ↥{y : X | y ∈ U ∧ catZeroDistMap p y = catZeroDistMap p x}) ∧
    (IsGeodesicallyComplete X → ∀ V : Set X, IsCompact (closure V) →
      ∃ (d : ℕ) (δ_rank : ℝ), 0 < δ_rank ∧
        ∀ x ∈ V, ∀ k : ℕ, d < k → ∀ p : Fin k → X, ¬ IsCATZeroStrainerAt δ_rank p x) ∧
    (IsGeodesicallyComplete X → GCBARescaledTangentConeHypothesis X) ∧
    (IsGeodesicallyComplete X → ∀ (x : X) (R η : ℝ), 0 < R → 0 < η →
      ∃ ε₀ > 0, ∀ (ε : ℝ) (hε : 0 < ε), ε < ε₀ →
        ∃ corr : Set (RescaledMetric (1 / ε) (one_div_pos.mpr hε) ↥(closedBall x (R * ε)) ×
            ↥(closedBall (MetricCone.vertex : MetricCone (SpaceOfDirections X x)) R)),
          GromovHausdorff.IsMetricCorrespondence corr ∧
            ∀ a ∈ corr, ∀ b ∈ corr, |dist a.1 b.1 - dist a.2 b.2| ≤ η)

/-- Definitional characterization of `Metric.GCBACATZeroStructureHypothesis`. -/
theorem gcbaCATZeroStructureHypothesis_def :
    GCBACATZeroStructureHypothesis ↔
      (∀ (Y : Type) [MetricSpace Y] [SecondCountableTopology Y],
        HasFiniteCoveringDim Y → LocallyContractibleSpace Y →
          TopologicalSpace.IsAbsoluteNeighborhoodRetractForMetrizable Y) ∧
      ∀ (X : Type) [MetricSpace X] [CompleteSpace X] [LocallyCompactSpace X]
        [SecondCountableTopology X] [TauCeti.IsCATZeroSpace X],
        (∀ n : ℕ, 1 ≤ n → PaperLib.TopologicalSpace.IsHomologyManifold n X →
          IsGeodesicallyComplete X) ∧
        (IsGeodesicallyComplete X → ∀ K : Set X, IsCompact K → HasFiniteCoveringDim ↥K) ∧
        TopologicalSpace.IsAbsoluteNeighborhoodRetractForMetrizable X ∧
        (IsGeodesicallyComplete X → ∀ (k : ℕ) (δ : ℝ), 0 < δ → ∀ p : Fin k → X,
          IsOpen {x : X | IsCATZeroStrainerAt δ p x} ∧
          ∃ σ : ↥{x : X | IsCATZeroStrainerAt δ p x} → ℝ,
            Continuous σ ∧ ∀ x, IsStrainingRadiusAt δ p x.1 (σ x)) ∧
        (IsGeodesicallyComplete X →
          (∀ (x : X) (δ : ℝ), 0 < δ →
            ∃ r : ℝ, 0 < r ∧ IsCATZeroStrainerOn δ (fun _ : Fin 1 ↦ x) (ball x r \ {x})) ∧
          (∀ (k : ℕ) (δ : ℝ), 0 < δ → ∀ (U : Set X), IsOpen U → ∀ (p : Fin k → X),
            IsCATZeroStrainerOn δ p U → ∀ z ∈ U,
            ∃ r : ℝ, 0 < r ∧ ∃ c : ℝ, 0 < c ∧ ∃ W : Set X, IsOpen W ∧ W ⊆ U ∧
              {y ∈ ball z r \ {z} |
                dist (catZeroDistMap p y) (catZeroDistMap p z) < c * dist z y} ⊆ W ∧
              IsCATZeroStrainerOn (4 * δ) (Fin.cons z p) W)) ∧
        (IsGeodesicallyComplete X → ∀ (m : ℕ), 1 ≤ m → ∀ (δ : ℝ), 0 < δ →
          ∀ (U : Set X), IsOpen U → ∀ (p : Fin m → X) (hp : ∀ x ∈ U, ∀ i, p i ≠ x),
          (m = 1 ∨ (20 * ((m - 1 : ℕ) : ℝ) * δ ≤ 1 ∧
            ∀ x (hx : x ∈ U), ∃ vbar : Fin m → SpaceOfDirections X x,
              (∀ i, dist (catZeroDirection x (p i) (hp x hx i)) (vbar i) = Real.pi) ∧
              ∀ i j, i ≠ j →
                dist (catZeroDirection x (p i) (hp x hx i))
                  (catZeroDirection x (p j) (hp x hx j)) < Real.pi / 2 + 3 * δ ∧
                dist (catZeroDirection x (p i) (hp x hx i)) (vbar j) < Real.pi / 2 + 3 * δ ∧
                dist (vbar i) (vbar j) < Real.pi / 2 + 3 * δ)) →
          IsLOpenMap (2 * Real.sqrt m) (fun x : U ↦ catZeroDistMap p x.1)) ∧
        (IsGeodesicallyComplete X → ∀ (k : ℕ) (δ : ℝ), 0 < δ → 64 * (k : ℝ) * δ ≤ 1 →
          ∀ (x : X) (p q : Fin k → X) (r : ℝ), 0 < r →
          AreOppositeCATZeroStrainersOn (2 * δ) p q (ball x r) →
          ∃ Φ : ↥(ball x r) × unitInterval → ↥(ball x r),
            Continuous Φ ∧ (∀ z, Φ (z, 0) = z) ∧
            (∀ z, catZeroDistMap p (Φ (z, 1)).1 = catZeroDistMap p x) ∧
            (∀ z, catZeroDistMap p z.1 = catZeroDistMap p x → ∀ t, Φ (z, t) = z) ∧
            (∀ z t, dist x (Φ (z, t)).1 ≤ dist x z.1) ∧
            (∀ z t, dist z.1 (Φ (z, t)).1 ≤ 8 * (k : ℝ) * catZeroStrainerMaxDev p x z.1) ∧
            ∀ o : X, o ∉ ball x r →
              (∀ z ∈ ball x r, ∀ o' : X, o' ≠ z → catZeroAngle z o o' = Real.pi → ∀ i : Fin k,
                catZeroAngle z o (p i) < Real.pi / 2 + 2 * δ ∧
                catZeroAngle z o' (p i) < Real.pi / 2 + 2 * δ ∧
                catZeroAngle z o (q i) < Real.pi / 2 + 4 * δ ∧
                catZeroAngle z o' (q i) < Real.pi / 2 + 4 * δ) →
              ∀ z t, |dist o z.1 - dist o (Φ (z, t)).1| ≤
                4 * δ * (8 * (k : ℝ) * catZeroStrainerMaxDev p x z.1)) ∧
        (IsGeodesicallyComplete X → ∀ (n k : ℕ) (δ : ℝ), 0 < δ → 20 * (k : ℝ) * δ < 1 →
          ∀ (U : Set X), IsOpen U → PaperLib.TopologicalSpace.IsHomologyManifold n ↥U →
          ∀ (p : Fin k → X), IsCATZeroStrainerOn δ p U → ∀ x ∈ U,
          PaperLib.TopologicalSpace.IsHomologyManifold (n - k)
            ↥{y : X | y ∈ U ∧ catZeroDistMap p y = catZeroDistMap p x}) ∧
        (IsGeodesicallyComplete X → ∀ V : Set X, IsCompact (closure V) →
          ∃ (d : ℕ) (δ_rank : ℝ), 0 < δ_rank ∧
            ∀ x ∈ V, ∀ k : ℕ, d < k → ∀ p : Fin k → X, ¬ IsCATZeroStrainerAt δ_rank p x) ∧
        (IsGeodesicallyComplete X → GCBARescaledTangentConeHypothesis X) ∧
        (IsGeodesicallyComplete X → ∀ (x : X) (R η : ℝ), 0 < R → 0 < η →
          ∃ ε₀ > 0, ∀ (ε : ℝ) (hε : 0 < ε), ε < ε₀ →
            ∃ corr : Set (RescaledMetric (1 / ε) (one_div_pos.mpr hε) ↥(closedBall x (R * ε)) ×
                ↥(closedBall (MetricCone.vertex : MetricCone (SpaceOfDirections X x)) R)),
              GromovHausdorff.IsMetricCorrespondence corr ∧
                ∀ a ∈ corr, ∀ b ∈ corr, |dist a.1 b.1 - dist a.2 b.2| ≤ η) := Iff.rfl

/-- **Thurston $\mathrm{CAT}(0)$ $4$-manifold recognition hypothesis**: if every positive-radius
distance sphere around $o$ in a complete second-countable $\mathrm{CAT}(0)$ $4$-manifold $X$ is a
topological $3$-manifold, then $X \simeq_t \mathbb{R}^4$, every distance sphere $S(o, R)$ is
homotopy equivalent to $X \setminus \{o\}$, and every sphere contraction $S(o, R) \to S(o, r)$
whose point preimages lie in open subsets homeomorphic to $\mathbb{R}^3$ is a cell-like map. -/
def ThurstonCATZeroFourManifoldHypothesis : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [TauCeti.IsCATZeroSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] (o : X),
    (∀ R : ℝ, 0 < R → Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 3)) ↥(sphere o R))) →
    Nonempty (X ≃ₜ EuclideanSpace ℝ (Fin 4)) ∧
    (∀ R : ℝ, 0 < R → Nonempty (↥(sphere o R) ≃ₕ ↥({o}ᶜ : Set X))) ∧
    (∀ {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R),
      (∀ y : sphere o r, ∃ U : Set (sphere o R), IsOpen U ∧
        catZeroSphereBond o hr.le hrR ⁻¹' {y} ⊆ U ∧
        Nonempty (↥U ≃ₜ EuclideanSpace ℝ (Fin 3))) →
      TopologicalSpace.IsCellLikeMap (catZeroSphereBond o hr.le hrR))

/-- Definitional characterization of `Metric.ThurstonCATZeroFourManifoldHypothesis`. -/
theorem thurstonCATZeroFourManifoldHypothesis_def :
    ThurstonCATZeroFourManifoldHypothesis ↔
      ∀ (X : Type) [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
        [TauCeti.IsCATZeroSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] (o : X),
        (∀ R : ℝ, 0 < R → Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 3)) ↥(sphere o R))) →
        Nonempty (X ≃ₜ EuclideanSpace ℝ (Fin 4)) ∧
        (∀ R : ℝ, 0 < R → Nonempty (↥(sphere o R) ≃ₕ ↥({o}ᶜ : Set X))) ∧
        (∀ {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R),
          (∀ y : sphere o r, ∃ U : Set (sphere o R), IsOpen U ∧
            catZeroSphereBond o hr.le hrR ⁻¹' {y} ⊆ U ∧
            Nonempty (↥U ≃ₜ EuclideanSpace ℝ (Fin 3))) →
          TopologicalSpace.IsCellLikeMap (catZeroSphereBond o hr.le hrR)) := Iff.rfl

/-- **Lytchak–Stadler curvature-improvement hypothesis**: for every $\mathrm{CAT}(\kappa)$
$n$-manifold $X$, basepoint $o \in X$, and radius $R > 0$ (with $R < \pi / (2\sqrt{\kappa})$ if
$\kappa > 0$), the closed ball $\overline{B}(o, R)$ is homeomorphic to a closed ball
$\overline{B}(o', R')$ in a complete $\mathrm{CAT}(0)$ $n$-manifold $Y$ via a homeomorphism
preserving the open ball and boundary sphere. -/
def LytchakStadlerCurvatureImprovementHypothesis : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (X : Type) [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X],
    IsCATKappaSpace κ X →
    ∀ (o : X) (R : ℝ), 0 < R → (0 < κ → R < Real.pi / (2 * Real.sqrt κ)) →
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompleteSpace Y) (_ : SecondCountableTopology Y)
      (_ : TauCeti.IsCATZeroSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) Y)
      (o' : Y) (R' : ℝ) (_ : 0 < R') (e : ↥(closedBall o R) ≃ₜ ↥(closedBall o' R')),
      (∀ x : closedBall o R, x.1 ∈ ball o R ↔ (e x).1 ∈ ball o' R') ∧
      (∀ x : closedBall o R, x.1 ∈ sphere o R ↔ (e x).1 ∈ sphere o' R')

/-- Definitional characterization of `Metric.LytchakStadlerCurvatureImprovementHypothesis`. -/
theorem lytchakStadlerCurvatureImprovementHypothesis_def :
    LytchakStadlerCurvatureImprovementHypothesis ↔
      ∀ (n : ℕ) (κ : ℝ) (X : Type) [MetricSpace X] [SecondCountableTopology X]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) X],
        IsCATKappaSpace κ X →
        ∀ (o : X) (R : ℝ), 0 < R → (0 < κ → R < Real.pi / (2 * Real.sqrt κ)) →
        ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompleteSpace Y) (_ : SecondCountableTopology Y)
          (_ : TauCeti.IsCATZeroSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) Y)
          (o' : Y) (R' : ℝ) (_ : 0 < R') (e : ↥(closedBall o R) ≃ₜ ↥(closedBall o' R')),
          (∀ x : closedBall o R, x.1 ∈ ball o R ↔ (e x).1 ∈ ball o' R') ∧
          (∀ x : closedBall o R, x.1 ∈ sphere o R ↔ (e x).1 ∈ sphere o' R') := Iff.rfl

end ExternalPillars

end Metric

end
