/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Geometry.Euclidean.Volume.Measure

import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Domain Regularity, Euclidean Lipschitz Bridge, Outward Normals, and Separated Partitions

Under standard Lean axioms, geometric domain-regularity foundations in $\mathbb{R}^d$ for
higher-order elliptic
boundary-value systems:

1. **Euclidean coordinate-split isometry, `TauCeti` Lipschitz bridge, and surface measure**:
   constructs `TauCeti.PDE.euclideanSplitEquiv`, proves volume preservation, bridges
   `MeasureTheory.HasLipschitzBoundary` and `MeasureTheory.IsBoundedLipschitzDomain` to
   `Set.IsLipschitzDomainWith`, and compares `TauCeti.PDE.euclideanSurfaceMeasure` with
   `MeasureTheory.frontierSurfaceMeasure` (finiteness and positivity for all $d > 0$).
2. **Bounded $C^{k,\gamma}$ domains ($d \ge 2$)**: defines `TauCeti.PDE.IsBoundedCkHolderDomain`,
   its projection API, $C^{1,0}$ monotonicity, rigid-motion invariance, general-dimension ball
   witnesses ($d \ge 2$), and negative witnesses (`∅`, `Set.univ`, half-spaces).
3. **Boundary outward unit normals**: defines `TauCeti.PDE.IsBoundaryOutwardNormal` with unit norm,
   local interior/exterior rays, and orthogonality to $\partial\Omega$ via differentiable boundary
   tangent curves, proves the radial outward normal and its uniqueness on balls, and refutes the
   inward normal.
4. **Separated mixed and fluid–structure boundary partitions**: models separated Dirichlet–Neumann
   and fluid–structure domain decompositions as pure `Prop` predicates
   (`TauCeti.PDE.IsSeparatedBoundaryPartition`, `TauCeti.PDE.IsSeparatedFluidStructureDomain`)
   with induced fluid/solid mixed partitions and positive/negative witnesses.

## Main declarations

* `TauCeti.PDE.euclideanSplitEquiv`, `TauCeti.PDE.measurePreserving_euclideanSplitEquiv`,
  `TauCeti.PDE.HasLipschitzBoundary.isLipschitzDomainWith_image`,
  `TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image`,
  `TauCeti.PDE.euclideanSurfaceMeasure`,
  `TauCeti.PDE.euclideanSurfaceMeasure_eq_zero_iff_frontierSurfaceMeasure`,
  `TauCeti.PDE.euclideanSurfaceMeasure_pos_iff_frontierSurfaceMeasure`,
  `TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain`,
  `TauCeti.PDE.euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain`.
* `TauCeti.PDE.IsBoundedCkHolderDomain`,
  `TauCeti.PDE.IsBoundedCkHolderDomain.isBoundedCkHolderDomain_one_zero`,
  `TauCeti.PDE.isBoundedCkHolderDomain_image_iff`, `TauCeti.PDE.exists_hasCkHolderBoundary_ball`,
  `TauCeti.PDE.isBoundedCkHolderDomain_ball`, `TauCeti.PDE.not_isBoundedCkHolderDomain_empty`,
  `TauCeti.PDE.not_isBoundedCkHolderDomain_univ`,
  `TauCeti.PDE.not_isBoundedCkHolderDomain_euclideanUpperHalfSpace`.
* `TauCeti.PDE.IsBoundaryOutwardNormal`, `TauCeti.PDE.isBoundaryOutwardNormal_ball`,
  `TauCeti.PDE.isBoundaryOutwardNormal_ball_unique`,
  `TauCeti.PDE.not_isBoundaryOutwardNormal_neg_ball`.
* `TauCeti.PDE.IsSeparatedBoundaryPartition`, `TauCeti.PDE.IsSeparatedFluidStructureDomain`,
  `TauCeti.PDE.IsSeparatedFluidStructureDomain.isSeparatedBoundaryPartition_fluid`,
  `TauCeti.PDE.IsSeparatedFluidStructureDomain.isSeparatedBoundaryPartition_solid`,
  `TauCeti.PDE.isSeparatedBoundaryPartition_pureDirichlet`,
  `TauCeti.PDE.isSeparatedBoundaryPartition_pureNeumann`,
  `TauCeti.PDE.isSeparatedFluidStructureDomain_twoBalls`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### 1. Canonical Euclidean Split Isometry, Lipschitz Bridge, and Surface Measure -/

section CoordinateBridge

variable {d : ℕ}

private lemma tangentialCoord_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    tangentialCoord (c • x) = c • tangentialCoord x := by ext i; simp

private lemma verticalCoord_smul (hd : 0 < d) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    verticalCoord (c • x) = c * verticalCoord x := by simp [verticalCoord_apply_of_pos hd]

/-- Canonical linear isometry equivalence identifying $\mathbb{R}^d$ ($d > 0$) with
$\mathbb{R} \times \mathbb{R}^{d - 1}$ equipped with the $\ell^2$ product norm, sending $x$ to
`(verticalCoord x, tangentialCoord x)`. -/
def euclideanSplitEquiv (hd : 0 < d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) where
  toFun x := WithLp.toLp 2 (verticalCoord x, tangentialCoord x)
  invFun z := euclideanSplitJoin z.snd z.fst
  left_inv x := euclideanSplitJoin_tangentialCoord_verticalCoord x
  right_inv z := by
    apply WithLp.ofLp_injective 2; ext1
    · exact verticalCoord_euclideanSplitJoin hd z.snd z.fst
    · exact tangentialCoord_euclideanSplitJoin z.snd z.fst
  map_add' x y := by
    apply WithLp.ofLp_injective 2; ext1
    · exact verticalCoord_add x y
    · exact tangentialCoord_add x y
  map_smul' c x := by
    apply WithLp.ofLp_injective 2; ext1
    · exact verticalCoord_smul hd c x
    · exact tangentialCoord_smul c x
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    have hsq := norm_sq_euclideanSplitJoin hd (tangentialCoord x) (verticalCoord x)
    rw [euclideanSplitJoin_tangentialCoord_verticalCoord] at hsq
    change ‖verticalCoord x‖ ^ 2 + ‖tangentialCoord x‖ ^ 2 = ‖x‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs]; linarith

/-- Definitional unfolding of `euclideanSplitEquiv`. -/
theorem euclideanSplitEquiv_def (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanSplitEquiv hd x = WithLp.toLp 2 (verticalCoord x, tangentialCoord x) := by rfl

@[simp, grind =] theorem fst_euclideanSplitEquiv (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    (euclideanSplitEquiv hd x).fst = verticalCoord x := by rfl

@[simp, grind =] theorem snd_euclideanSplitEquiv (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    (euclideanSplitEquiv hd x).snd = tangentialCoord x := by rfl

@[simp, grind =] theorem euclideanSplitEquiv_symm_apply (hd : 0 < d)
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :
    (euclideanSplitEquiv hd).symm z = euclideanSplitJoin z.snd z.fst := by rfl

/-- The coordinate-split equivalence `euclideanSplitEquiv` preserves Lebesgue volume. -/
theorem measurePreserving_euclideanSplitEquiv (hd : 0 < d) :
    MeasurePreserving (euclideanSplitEquiv hd) volume volume :=
  (euclideanSplitEquiv hd).measurePreserving

/-- Every domain $\Omega \subseteq \mathbb{R}^d$ ($d > 0$) with a uniformly Lipschitz boundary
maps under `euclideanSplitEquiv` to a `TauCeti` Lipschitz domain `Set.IsLipschitzDomainWith`. -/
theorem HasLipschitzBoundary.isLipschitzDomainWith_image
    {r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : HasLipschitzBoundary r₀ M Ω) (hd : 0 < d) :
    ∃ L : ℝ≥0, (euclideanSplitEquiv hd '' Ω).IsLipschitzDomainWith L := by
  rcases hasLipschitzBoundary_iff.mp h with ⟨_, hr₀, hM, hopen, hcharts⟩
  refine ⟨M.toNNReal, ?_⟩
  let g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
    (euclideanSplitEquiv hd).toAffineIsometryEquiv
  change (g '' Ω).IsLipschitzDomainWith M.toNNReal
  rw [Set.isLipschitzDomainWith_image_iff g]
  refine ⟨hopen, fun z hz ↦ ?_⟩
  obtain ⟨C, hcent, h0, hlip, hmatch⟩ := hcharts z hz
  let e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
    (AffineIsometryEquiv.constVAdd ℝ _ (-C.center)).trans
      (C.rotation.toAffineIsometryEquiv.trans g)
  have he_symm : ∀ w, e.symm w = C.fromCoord ((euclideanSplitEquiv hd).symm w) := fun w ↦ by
    refine e.symm_apply_eq.mpr ?_
    simp only [e, g, AffineIsometryEquiv.coe_trans, Function.comp_apply,
      AffineIsometryEquiv.coe_constVAdd, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
      BoundaryGraphChart.fromCoord_apply, vadd_eq_add, neg_add_cancel_left,
      LinearIsometryEquiv.apply_symm_apply]
  have hlipW : LipschitzWith M.toNNReal C.profile :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM.le]; exact hlip a b
  rw [Set.isLipschitzDomainAtWith_iff]
  refine ⟨e, C.profile, (2 * M + 2) * r₀, r₀, by simp [e, g, hcent, vadd_eq_add], ?_⟩
  rw [Set.isLipschitzChartWith_iff]
  refine ⟨by positivity, hr₀, h0, hlipW, fun w hw ↦ ?_⟩
  rw [TauCeti.mem_normalCylinder] at hw
  let y : EuclideanSpace ℝ (Fin d) := (euclideanSplitEquiv hd).symm w
  have hy_cyl : y ∈ boundaryCylinder d r₀ M := by
    rw [mem_boundaryCylinder]
    simp only [y, euclideanSplitEquiv_symm_apply, tangentialCoord_euclideanSplitJoin,
      verticalCoord_euclideanSplitJoin hd, abs_lt]
    exact ⟨hw.2.2, hw.1, hw.2.1⟩
  rw [he_symm w, ← C.mem_image_toCoord]
  have hmem : y ∈ C.toCoord '' Ω ∩ boundaryCylinder d r₀ M ↔
      y ∈ {v | v ∈ boundaryCylinder d r₀ M ∧
        C.profile (tangentialCoord v) < verticalCoord v} := by
    rw [(BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1]
  simp only [mem_inter_iff, mem_ofPred_eq, y, euclideanSplitEquiv_symm_apply,
    tangentialCoord_euclideanSplitJoin, verticalCoord_euclideanSplitJoin hd] at hmem
  exact ⟨fun hΩ ↦ (hmem.mp ⟨hΩ, hy_cyl⟩).2, fun hlt ↦ (hmem.mpr ⟨hy_cyl, hlt⟩).1⟩

/-- Every bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$ ($d > 0$) maps under
`euclideanSplitEquiv` to a bounded `TauCeti` Lipschitz domain. -/
theorem IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (h : IsBoundedLipschitzDomain Ω) (hd : 0 < d) :
    ∃ L : ℝ≥0, (euclideanSplitEquiv hd '' Ω).IsLipschitzDomainWith L ∧
      Bornology.IsBounded (euclideanSplitEquiv hd '' Ω) := by
  rcases isBoundedLipschitzDomain_iff.mp h with ⟨hbdd, _, _, hL⟩
  obtain ⟨L, hLD⟩ := HasLipschitzBoundary.isLipschitzDomainWith_image hL hd
  exact ⟨L, hLD, (euclideanSplitEquiv hd).isometry.lipschitzWith.isBounded_image hbdd⟩

/-- Euclidean $(d - 1)$-dimensional Hausdorff surface measure restricted to $\partial\Omega$. -/
def euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier Ω)

/-- Definitional unfolding of `euclideanSurfaceMeasure`. -/
theorem euclideanSurfaceMeasure_def (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    euclideanSurfaceMeasure Ω =
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier Ω) := by rfl

@[simp, grind =] theorem euclideanSurfaceMeasure_apply (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) :
    euclideanSurfaceMeasure Ω s = μHE[d - 1] (s ∩ frontier Ω) := Measure.restrict_apply hs

/-- The total mass of `euclideanSurfaceMeasure Ω` equals $\mathcal{H}^{d-1}_{\mathrm{Euc}}
(\partial\Omega)$. -/
theorem euclideanSurfaceMeasure_univ (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    euclideanSurfaceMeasure Ω univ = μHE[d - 1] (frontier Ω) := by
  rw [euclideanSurfaceMeasure_def, Measure.restrict_apply_univ]

/-- `euclideanSurfaceMeasure Ω` vanishes on `s` iff `frontierSurfaceMeasure Ω` vanishes on `s`. -/
theorem euclideanSurfaceMeasure_eq_zero_iff_frontierSurfaceMeasure
    (Ω s : Set (EuclideanSpace ℝ (Fin d))) :
    euclideanSurfaceMeasure Ω s = 0 ↔ frontierSurfaceMeasure Ω s = 0 := by
  rw [euclideanSurfaceMeasure_def, frontierSurfaceMeasure_def,
    Measure.restrict_apply' isClosed_frontier.measurableSet,
    Measure.restrict_apply' isClosed_frontier.measurableSet,
    Measure.euclideanHausdorffMeasure_eq_zero_iff]

/-- `euclideanSurfaceMeasure Ω` is positive on `s` iff `frontierSurfaceMeasure Ω` is positive. -/
theorem euclideanSurfaceMeasure_pos_iff_frontierSurfaceMeasure
    (Ω s : Set (EuclideanSpace ℝ (Fin d))) :
    0 < euclideanSurfaceMeasure Ω s ↔ 0 < frontierSurfaceMeasure Ω s := by
  simp only [pos_iff_ne_zero, ne_eq, euclideanSurfaceMeasure_eq_zero_iff_frontierSurfaceMeasure]

private lemma hausdorffMeasure_ball_frontier_patch_lt_top_dim
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {r₀ M : ℝ} (hd : 0 < d) (hr₀ : 0 < r₀) (hM : 0 < M)
    (C : BoundaryGraphChart d)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin (d - 1)), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hmatch : C.MatchesCylinder r₀ M Ω) :
    μH[(d - 1 : ℕ)] (ball C.center r₀ ∩ frontier Ω) < ⊤ := by
  have hball_lt : μH[(d - 1 : ℕ)] (closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) r₀) < ⊤ := by
    rw [← Measure.euclideanHausdorffMeasure_lt_top_iff,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume (d - 1)]
    exact measure_closedBall_lt_top
  let Φ : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d) :=
    fun y' ↦ C.fromCoord (@euclideanSplitJoin d y' (C.profile y'))
  have hΦ_lip : LipschitzWith (1 + M.toNNReal) Φ := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [dist_eq_norm, dist_eq_norm]; dsimp only [Φ]
    rw [BoundaryGraphChart.fromCoord_apply, BoundaryGraphChart.fromCoord_apply,
      add_sub_add_left_eq_sub, ← map_sub, C.rotation.symm.norm_map]
    have hsplit : @euclideanSplitJoin d a (C.profile a) - @euclideanSplitJoin d b (C.profile b) =
        @euclideanSplitJoin d (a - b) (C.profile a - C.profile b) := by
      ext i; simp only [PiLp.sub_apply, euclideanSplitJoin_apply]; split_ifs <;> simp
    rw [hsplit]
    have hsq := norm_sq_euclideanSplitJoin hd (a - b) (C.profile a - C.profile b)
    have hp_sq : (C.profile a - C.profile b) ^ 2 ≤ (M * ‖a - b‖) ^ 2 := by
      rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hlip a b)
    have hle : ‖@euclideanSplitJoin d (a - b) (C.profile a - C.profile b)‖ ≤ (1 + M) * ‖a - b‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]; nlinarith [norm_nonneg (a - b)]
    simpa [NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal M hM.le] using hle
  have hsub : ball C.center r₀ ∩ frontier Ω ⊆ Φ '' closedBall 0 r₀ := fun z hz ↦ by
    rw [C.inter_ball_frontier_eq hmatch hr₀ hM.le, mem_ofPred_eq] at hz
    refine ⟨tangentialCoord (C.toCoord z), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      exact (mem_boundaryCylinder.mp
        (C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le hz.1)).1.le
    · dsimp only [Φ]
      rw [← hz.2, euclideanSplitJoin_tangentialCoord_verticalCoord (C.toCoord z),
        C.fromCoord_toCoord]
  refine (measure_mono hsub).trans_lt
    ((hΦ_lip.hausdorffMeasure_image_le (Nat.cast_nonneg (d - 1)) _).trans_lt ?_)
  rw [ENNReal.rpow_natCast]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hball_lt

private lemma not_isBounded_univ_euclidean (hd : 0 < d) :
    ¬ Bornology.IsBounded (univ : Set (EuclideanSpace ℝ (Fin d))) := fun hbdd ↦
  not_isBounded_euclideanUpperHalfSpace hd (hbdd.subset (subset_univ _))

private lemma frontier_nonempty_of_isBounded_isOpen_nonempty (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hbdd : Bornology.IsBounded Ω) (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) : (frontier Ω).Nonempty := by
  by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hclosed : IsClosed Ω := by
    rw [← frontier_subset_iff_isClosed, hempty]; exact empty_subset Ω
  rcases isClopen_iff.mp ⟨hclosed, hopen⟩ with rfl | rfl
  · exact hne.ne_empty rfl
  · exact not_isBounded_univ_euclidean hd hbdd

/-- Every bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$ has finite Euclidean
$(d - 1)$-dimensional frontier surface measure. -/
theorem euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω) :
    euclideanSurfaceMeasure Ω (frontier Ω) < ⊤ := by
  rw [euclideanSurfaceMeasure_apply Ω isClosed_frontier.measurableSet, inter_self,
    Measure.euclideanHausdorffMeasure_lt_top_iff]
  rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨hbdd, r₀, M, hL⟩
  rcases hasLipschitzBoundary_iff.mp hL with ⟨hd, hr₀, hM, _, hcharts⟩
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  have hK : IsCompact (frontier Ω) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans (closure_minimal hR isClosed_closedBall))
  choose C hC_cent _ hC_lip hC_match using fun x : frontier Ω ↦ hcharts x.1 x.2
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : frontier Ω ↦ ball x.1 r₀)
    (fun _ ↦ isOpen_ball) (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self hr₀⟩)
  have hcov : frontier Ω ⊆ ⋃ x ∈ t, ball (C x).center r₀ ∩ frontier Ω := fun z hz ↦ by
    rcases mem_iUnion₂.mp (ht hz) with ⟨x, hxt, hzb⟩
    rw [← hC_cent x] at hzb; exact mem_iUnion₂.mpr ⟨x, hxt, hzb, hz⟩
  exact (measure_mono hcov).trans_lt ((measure_biUnion_finset_le t _).trans_lt
    (ENNReal.sum_lt_top.mpr fun x _ ↦
      hausdorffMeasure_ball_frontier_patch_lt_top_dim hd hr₀ hM (C x) (hC_lip x) (hC_match x)))

/-- Every nonempty bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$ has strictly positive
Euclidean $(d - 1)$-dimensional frontier surface measure. -/
theorem euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    (hne : Ω.Nonempty) : 0 < euclideanSurfaceMeasure Ω (frontier Ω) := by
  rw [euclideanSurfaceMeasure_apply Ω isClosed_frontier.measurableSet, inter_self,
    pos_iff_ne_zero, ne_eq, Measure.euclideanHausdorffMeasure_eq_zero_iff,
    ← ne_eq, ← pos_iff_ne_zero]
  rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨hbdd, r₀, M, hL⟩
  rcases hasLipschitzBoundary_iff.mp hL with ⟨hd, hr₀, hM, hopen, hcharts⟩
  obtain ⟨x₀, hx₀⟩ := frontier_nonempty_of_isBounded_isOpen_nonempty hd hbdd hopen hne
  obtain ⟨C, _, hC0, hClip, hCmatch⟩ := hcharts x₀ hx₀
  have hpos_b : 0 < μH[(d - 1 : ℕ)] (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (r₀ / 2)) := by
    rw [pos_iff_ne_zero]; intro h0
    rw [← Measure.euclideanHausdorffMeasure_eq_zero_iff,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume (d - 1)] at h0
    exact (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin (d - 1))) (half_pos hr₀)).ne' h0
  let proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d - 1)) :=
    fun z ↦ tangentialCoord (C.toCoord z)
  have hproj_lip : LipschitzWith 1 proj := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hrot : C.toCoord a - C.toCoord b = C.rotation (a - b) := by
      rw [BoundaryGraphChart.toCoord_apply, BoundaryGraphChart.toCoord_apply, ← map_sub,
        sub_sub_sub_cancel_right]
    have hsub : proj a - proj b = tangentialCoord (C.rotation (a - b)) := by
      rw [← hrot]; ext i; simp [proj]
    rw [hsub]; exact (norm_tangentialCoord_le _).trans_eq (C.rotation.norm_map _)
  have hball_sub : ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (r₀ / 2) ⊆ proj '' frontier Ω := by
    intro y' hy'; rw [mem_ball_zero_iff] at hy'
    exact ⟨C.fromCoord (@euclideanSplitJoin d y' (C.profile y')),
      C.graphPoint_mem_frontier hd hr₀ hM.le hC0 hClip hCmatch
        (hy'.trans (half_lt_self hr₀)), by simp [proj]⟩
  have hle := (measure_mono (μ := μH[(d - 1 : ℕ)]) hball_sub).trans
    (hproj_lip.hausdorffMeasure_image_le (Nat.cast_nonneg (d - 1)) (frontier Ω))
  simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hle
  exact hpos_b.trans_le hle

end CoordinateBridge

/-! ### 2. Bounded $C^{k,\gamma}$ Domains in Arbitrary Dimension $d \ge 2$ -/

section BoundedCkHolderDomains

variable {d k : ℕ} {γ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- A subset $\Omega \subseteq \mathbb{R}^d$ ($d \ge 2$) is a bounded $C^{k,\gamma}$ domain if it
is bounded, nonempty, and admits uniform parameters $(r_0, M) \in (0, \infty)^2$ satisfying
`HasCkHolderBoundary`. -/
def IsBoundedCkHolderDomain (k : ℕ) (γ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  2 ≤ d ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧ ∃ r₀ M : ℝ, HasCkHolderBoundary k γ r₀ M Ω

/-- Definitional unfolding of `IsBoundedCkHolderDomain`. -/
theorem isBoundedCkHolderDomain_def (k : ℕ) (γ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsBoundedCkHolderDomain k γ Ω =
      (2 ≤ d ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
        ∃ r₀ M : ℝ, HasCkHolderBoundary k γ r₀ M Ω) := by rfl

@[simp, grind =] theorem isBoundedCkHolderDomain_iff :
    IsBoundedCkHolderDomain k γ Ω ↔
      2 ≤ d ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
        ∃ r₀ M : ℝ, HasCkHolderBoundary k γ r₀ M Ω := by rfl

/-- Every bounded $C^{k,\gamma}$ domain lies in ambient dimension $d \ge 2$. -/
theorem IsBoundedCkHolderDomain.two_le_dim (hΩ : IsBoundedCkHolderDomain k γ Ω) : 2 ≤ d := hΩ.1

/-- Every bounded $C^{k,\gamma}$ domain is metrically bounded. -/
theorem IsBoundedCkHolderDomain.isBounded (hΩ : IsBoundedCkHolderDomain k γ Ω) :
    Bornology.IsBounded Ω := hΩ.2.1

/-- Every bounded $C^{k,\gamma}$ domain is nonempty. -/
theorem IsBoundedCkHolderDomain.nonempty (hΩ : IsBoundedCkHolderDomain k γ Ω) :
    Ω.Nonempty := hΩ.2.2.1

/-- Every bounded $C^{k,\gamma}$ domain is open in $\mathbb{R}^d$. -/
theorem IsBoundedCkHolderDomain.isOpen (hΩ : IsBoundedCkHolderDomain k γ Ω) : IsOpen Ω := by
  rcases hΩ.2.2.2 with ⟨_, _, hck⟩; exact hck.isOpen

/-- Every bounded $C^{k,\gamma}$ domain is a bounded Lipschitz domain. -/
theorem IsBoundedCkHolderDomain.isBoundedLipschitzDomain (hΩ : IsBoundedCkHolderDomain k γ Ω) :
    IsBoundedLipschitzDomain Ω := by
  rcases hΩ with ⟨_, hbdd, _, r₀, M, hck⟩
  exact isBoundedLipschitzDomain_iff.mpr ⟨hbdd, r₀, M, hck.hasLipschitzBoundary⟩

/-- Every bounded $C^{k,\gamma}$ domain has finite Lebesgue volume. -/
theorem IsBoundedCkHolderDomain.volume_lt_top (hΩ : IsBoundedCkHolderDomain k γ Ω) :
    volume Ω < ⊤ := by
  obtain ⟨R, hR⟩ := hΩ.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  exact (measure_mono hR).trans_lt (isCompact_closedBall 0 R).measure_lt_top

/-- Every bounded $C^{k,\gamma}$ domain has strictly positive Lebesgue volume. -/
theorem IsBoundedCkHolderDomain.volume_pos (hΩ : IsBoundedCkHolderDomain k γ Ω) :
    0 < volume Ω := hΩ.isOpen.measure_pos volume hΩ.nonempty

/-- Every bounded $C^{k,\gamma}$ domain is in particular a bounded $C^{1,0}$ domain. -/
theorem IsBoundedCkHolderDomain.isBoundedCkHolderDomain_one_zero
    (hΩ : IsBoundedCkHolderDomain k γ Ω) : IsBoundedCkHolderDomain 1 0 Ω := by
  rcases hΩ with ⟨hd, hbdd, hne, r₀, M, hck⟩
  rcases hasCkHolderBoundary_iff.mp hck with ⟨hd0, hk, _, _, hr₀, hM, hopen, hcharts⟩
  refine ⟨hd, hbdd, hne, r₀, M, hasCkHolderBoundary_iff.mpr
    ⟨hd0, le_rfl, le_rfl, zero_le_one, hr₀, hM, hopen, fun z hz ↦ ?_⟩⟩
  obtain ⟨C, hcent, h0, hcd, hbd, _, hmatch⟩ := hcharts z hz
  exact ⟨C, hcent, h0, hcd.of_le (by exact_mod_cast hk),
    fun m hm x ↦ hbd m (hm.trans hk) x, fun hlt ↦ (lt_irrefl 0 hlt).elim, hmatch⟩

private lemma hasCkHolderBoundary_image {r₀ M : ℝ}
    (Q : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (h : HasCkHolderBoundary k γ r₀ M Ω) : HasCkHolderBoundary k γ r₀ M (Q '' Ω) := by
  rcases hasCkHolderBoundary_iff.mp h with ⟨hd0, hk, hγ₀, hγ₁, hr₀, hM, hopen, hcharts⟩
  refine hasCkHolderBoundary_iff.mpr
    ⟨hd0, hk, hγ₀, hγ₁, hr₀, hM, Q.toHomeomorph.isOpenMap _ hopen, fun w hw ↦ ?_⟩
  rw [← Q.coe_toHomeomorph, ← Q.toHomeomorph.image_frontier, Q.coe_toHomeomorph] at hw
  obtain ⟨z, hz, rfl⟩ := hw
  obtain ⟨C, hcent, h0, hcd, hbd, hhold, hmatch⟩ := hcharts z hz
  let C' : BoundaryGraphChart d :=
    { center := Q z, rotation := Q.linearIsometryEquiv.symm.trans C.rotation, profile := C.profile }
  have hto : ∀ x, C'.toCoord (Q x) = C.toCoord x := fun x ↦ by
    rw [BoundaryGraphChart.toCoord_apply, BoundaryGraphChart.toCoord_apply, hcent]
    change C.rotation (Q.linearIsometryEquiv.symm (Q x -ᵥ Q z)) = C.rotation (x -ᵥ z)
    rw [← Q.map_vsub x z, LinearIsometryEquiv.symm_apply_apply]
  have himg : ∀ S : Set (EuclideanSpace ℝ (Fin d)), C'.toCoord '' (Q '' S) = C.toCoord '' S :=
    fun S ↦ by rw [image_image]; exact image_congr fun x _ ↦ hto x
  refine ⟨C', rfl, h0, hcd, hbd, hhold, ?_⟩
  rw [BoundaryGraphChart.matchesCylinder_iff, ← Q.coe_toHomeomorph,
    ← Q.toHomeomorph.image_frontier, Q.coe_toHomeomorph, himg Ω, himg (frontier Ω)]
  exact BoundaryGraphChart.matchesCylinder_iff.mp hmatch

/-- Being a bounded $C^{k,\gamma}$ domain is invariant under ambient Euclidean affine isometries. -/
theorem isBoundedCkHolderDomain_image_iff
    (Q : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsBoundedCkHolderDomain k γ (Q '' Ω) ↔ IsBoundedCkHolderDomain k γ Ω := by
  have hb : Bornology.IsBounded (Q '' Ω) ↔ Bornology.IsBounded Ω :=
    ⟨fun h ↦ by simpa [image_image] using Q.symm.isometry.lipschitzWith.isBounded_image h,
      Q.isometry.lipschitzWith.isBounded_image⟩
  have hck : (∃ r₀ M : ℝ, HasCkHolderBoundary k γ r₀ M (Q '' Ω)) ↔
      (∃ r₀ M : ℝ, HasCkHolderBoundary k γ r₀ M Ω) := by
    refine ⟨fun ⟨r₀, M, h⟩ ↦ ⟨r₀, M, ?_⟩, fun ⟨r₀, M, h⟩ ↦ ⟨r₀, M, hasCkHolderBoundary_image Q h⟩⟩
    simpa [image_image] using hasCkHolderBoundary_image Q.symm h
  simp only [isBoundedCkHolderDomain_iff, hb, image_nonempty, hck]

private lemma exists_ckHolder_bound_of_eq_zero_outside_ball_dim {m : ℕ} {R : ℝ} (hγ₁ : γ ≤ 1)
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hzero : ∀ x : EuclideanSpace ℝ (Fin m), R ≤ ‖x‖ → ψ x = 0) :
    ∃ M : ℝ, 0 < M ∧
      (∀ j ≤ k, ∀ x : EuclideanSpace ℝ (Fin m), ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) ∧
      (0 < γ → ∀ a b : EuclideanSpace ℝ (Fin m),
        ‖iteratedFDeriv ℝ k ψ a - iteratedFDeriv ℝ k ψ b‖ ≤ M * ‖a - b‖ ^ γ) := by
  have hcs : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R) fun x hx ↦ by
      rw [mem_closedBall_zero_iff]; by_contra! hgt; exact hx (hzero x hgt.le)
  obtain ⟨C₁, _, hC₁⟩ := hcs.exists_bound_iteratedFDeriv hψ k
  have hψ_k : ContDiff ℝ 1 (iteratedFDeriv ℝ k ψ) := hψ.iteratedFDeriv_right (by simp)
  obtain ⟨C₂, hH, _⟩ := hψ_k.exists_holderWith_and_norm_le_of_hasCompactSupport
    (hcs.iteratedFDeriv k) (Real.toNNReal_le_iff_le_coe.mpr hγ₁)
  refine ⟨max C₁ C₂ + 1, by positivity, fun j hj x ↦
    (hC₁ j hj x).trans ((le_max_left _ _).trans (by linarith)), fun hγ₀ a b ↦ ?_⟩
  have hdist := hH.dist_le a b
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal γ hγ₀.le] at hdist
  exact hdist.trans (mul_le_mul_of_nonneg_right
    ((le_max_right C₁ C₂).trans (by linarith)) (Real.rpow_nonneg (norm_nonneg _) _))

private lemma exists_ball_hemisphere_profile_dim {m : ℕ} {R : ℝ} (hR : 0 < R) :
    ∃ ψ : EuclideanSpace ℝ (Fin m) → ℝ,
      ContDiff ℝ ∞ ψ ∧ ψ 0 = 0 ∧ (∀ y', R ≤ ‖y'‖ → ψ y' = 0) ∧
      ∀ y', ‖y'‖ < R / 2 → ψ y' = R - Real.sqrt (R ^ 2 - ‖y'‖ ^ 2) := by
  let β : ContDiffBump (0 : ℝ) := ⟨1 / 4, 9 / 16, by norm_num, by norm_num⟩
  let τ : EuclideanSpace ℝ (Fin m) → ℝ := fun y' ↦ R⁻¹ ^ 2 * ‖y'‖ ^ 2
  have hτ : ContDiff ℝ ∞ τ := contDiff_const.mul (contDiff_norm_sq ℝ)
  let rad : EuclideanSpace ℝ (Fin m) → ℝ := fun y' ↦ R ^ 2 - β (τ y') * ‖y'‖ ^ 2
  have hrad_diff : ContDiff ℝ ∞ rad :=
    contDiff_const.sub ((β.contDiff.comp hτ).mul (contDiff_norm_sq ℝ))
  have hrad_pos : ∀ y', 0 < rad y' := fun y' ↦ by
    dsimp only [rad]
    by_cases hlt : τ y' < 9 / 16
    · have hy' : ‖y'‖ ^ 2 < 9 / 16 * R ^ 2 := by
        have hm := mul_lt_mul_of_pos_right hlt (sq_pos_of_pos hR)
        have hc : R⁻¹ ^ 2 * ‖y'‖ ^ 2 * R ^ 2 = ‖y'‖ ^ 2 := by field_simp
        dsimp only [τ] at hm; linarith
      have hmul := mul_le_mul (β.le_one (x := τ y')) hy'.le (sq_nonneg _) zero_le_one
      nlinarith [sq_pos_of_pos hR]
    · have h0 : β (τ y') = 0 := β.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp [τ]; positivity)]
        exact not_lt.mp hlt)
      rw [h0, zero_mul, sub_zero]; exact sq_pos_of_pos hR
  let ψ : EuclideanSpace ℝ (Fin m) → ℝ := fun y' ↦ R - Real.sqrt (rad y')
  refine ⟨ψ, contDiff_const.sub (contDiff_iff_contDiffAt.mpr fun y' ↦
    hrad_diff.contDiffAt.sqrt (hrad_pos y').ne'), ?_, ?_, ?_⟩
  · have hb0 : β 0 = 1 := β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le)
    simp [ψ, rad, τ, hb0, Real.sqrt_sq hR.le]
  · intro y' hy'
    have hge : β.rOut ≤ dist (τ y') 0 := by
      rw [Real.dist_eq, sub_zero]
      have h1 : 1 ≤ τ y' := by
        have hsq := (sq_le_sq₀ hR.le (norm_nonneg _)).mpr hy'
        have hm := mul_le_mul_of_nonneg_left hsq (sq_nonneg R⁻¹)
        have hc : R⁻¹ ^ 2 * R ^ 2 = 1 := by field_simp
        dsimp only [τ]; linarith
      rw [abs_of_nonneg (by linarith)]; change (9 / 16 : ℝ) ≤ _; linarith
    simp [ψ, rad, β.zero_of_le_dist hge, Real.sqrt_sq hR.le]
  · intro y' hy'
    have hmem : τ y' ∈ closedBall 0 β.rIn := by
      rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp [τ]; positivity)]
      have hsq := (sq_lt_sq₀ (norm_nonneg _) (by positivity : 0 ≤ R / 2)).mpr hy'
      have hm := mul_lt_mul_of_pos_left hsq (sq_pos_of_pos (inv_pos.mpr hR))
      have hc : R⁻¹ ^ 2 * (R / 2) ^ 2 = 1 / 4 := by field_simp; ring
      change τ y' ≤ 1 / 4; dsimp only [τ]; linarith
    simp [ψ, rad, β.one_of_mem_closedBall hmem]

/-- Every open Euclidean ball $B(x_0, R) \subset \mathbb{R}^d$ ($d \ge 2$, $R > 0$) has a uniformly
$C^{k,\gamma}$ boundary for all $k \ge 1$ and $\gamma \in [0, 1]$. -/
theorem exists_hasCkHolderBoundary_ball {R : ℝ}
    (hd : 2 ≤ d) (hk : 1 ≤ k) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hR : 0 < R)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ r₀ M : ℝ, HasCkHolderBoundary k γ r₀ M (ball x₀ R) := by
  have hd_pos : 0 < d := by omega
  obtain ⟨ψ, hψ_smooth, hψ0, hψ_zero, hψ_cap⟩ :=
    exists_ball_hemisphere_profile_dim (m := d - 1) hR
  obtain ⟨M, hM_pos, hbd_M, hhold_M⟩ :=
    exists_ckHolder_bound_of_eq_zero_outside_ball_dim (k := k) (γ := γ) hγ₁ hψ_smooth hψ_zero
  let r₀ : ℝ := R / (4 * (2 * M + 2))
  have hr₀_pos : 0 < r₀ := div_pos hR (by positivity)
  have hr₀_half : r₀ ≤ R / 2 := div_le_div_of_nonneg_left hR.le zero_lt_two (by linarith)
  have hcyl_vert : (2 * M + 2) * r₀ = R / 4 := by
    have hne : (2 * M + 2 : ℝ) ≠ 0 := by positivity
    dsimp [r₀]; field_simp
  let e : EuclideanSpace ℝ (Fin d) := @euclideanSplitJoin d 0 (-1)
  have he_norm : ‖e‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg e) zero_le_one, norm_sq_euclideanSplitJoin hd_pos]; simp
  refine ⟨r₀, M, hasCkHolderBoundary_iff.mpr
    ⟨hd_pos, hk, hγ₀, hγ₁, hr₀_pos, hM_pos, isOpen_ball, fun z hz ↦ ?_⟩⟩
  rw [frontier_ball x₀ hR.ne', mem_sphere, dist_eq_norm] at hz
  let u : EuclideanSpace ℝ (Fin d) := R⁻¹ • (z - x₀)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hz, inv_mul_cancel₀ hR.ne']
  let Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (ℝ ∙ (u - e))ᗮ.reflection
  have hQz : Q (z - x₀) = R • e := by
    have hzu : z - x₀ = R • u := by simp [u, smul_smul, mul_inv_cancel₀ hR.ne']
    rw [hzu, map_smul, Submodule.reflection_sub (hu_norm.trans he_norm.symm)]
  let C : BoundaryGraphChart d := { center := z, rotation := Q, profile := ψ }
  refine ⟨C, rfl, hψ0, hψ_smooth.of_le (WithTop.coe_le_coe.mpr le_top), hbd_M, hhold_M, ?_⟩
  have hfrom_sq : ∀ y : EuclideanSpace ℝ (Fin d),
      dist (C.fromCoord y) x₀ ^ 2 = ‖tangentialCoord y‖ ^ 2 + (R - verticalCoord y) ^ 2 := by
    intro y
    have hsub : C.fromCoord y - x₀ = Q.symm (y + R • e) := by
      simp only [BoundaryGraphChart.fromCoord_apply, C, map_add, Q.symm_apply_eq.mpr hQz.symm]; abel
    have hsplit : y + R • e =
        @euclideanSplitJoin d (tangentialCoord y) (verticalCoord y - R) := by
      have hRe_t : tangentialCoord (R • e) = 0 := by ext i; simp [e, i.isLt]
      have hRe_v : verticalCoord (R • e) = -R := by
        rw [verticalCoord_smul hd_pos, verticalCoord_euclideanSplitJoin hd_pos]; ring
      rw [← euclideanSplitJoin_tangentialCoord_verticalCoord (y + R • e), tangentialCoord_add,
        verticalCoord_add, hRe_t, hRe_v, add_zero, sub_eq_add_neg]
    rw [dist_eq_norm, hsub, Q.symm.norm_map, hsplit, norm_sq_euclideanSplitJoin hd_pos]; ring
  have hcyl_iff : ∀ y ∈ boundaryCylinder d r₀ M,
      (dist (C.fromCoord y) x₀ < R ↔ ψ (tangentialCoord y) < verticalCoord y) ∧
      (dist (C.fromCoord y) x₀ = R ↔ verticalCoord y = ψ (tangentialCoord y)) := by
    intro y hy
    rcases mem_boundaryCylinder.mp hy with ⟨hty, hvy⟩
    have hty_half : ‖tangentialCoord y‖ < R / 2 := hty.trans_le hr₀_half
    have hvy_qtr : |verticalCoord y| < R / 4 := by rwa [hcyl_vert] at hvy
    have hvR_pos : 0 < R - verticalCoord y := by rw [abs_lt] at hvy_qtr; linarith
    have hrad_y : 0 < R ^ 2 - ‖tangentialCoord y‖ ^ 2 := by
      nlinarith [norm_nonneg (tangentialCoord y)]
    set S : ℝ := Real.sqrt (R ^ 2 - ‖tangentialCoord y‖ ^ 2)
    have hS_pos : 0 < S := Real.sqrt_pos.mpr hrad_y
    have hS_sq : S ^ 2 = R ^ 2 - ‖tangentialCoord y‖ ^ 2 := Real.sq_sqrt hrad_y.le
    have hψ_eq : ψ (tangentialCoord y) = R - S := hψ_cap _ hty_half
    have hd_sq := hfrom_sq y
    refine ⟨?_, ?_⟩
    · rw [← sq_lt_sq₀ dist_nonneg hR.le, hd_sq, hψ_eq]
      exact ⟨fun hlt ↦ by have := (sq_lt_sq₀ hvR_pos.le hS_pos.le).mp (by linarith); linarith,
        fun hlt ↦ by have := (sq_lt_sq₀ hvR_pos.le hS_pos.le).mpr (by linarith); linarith⟩
    · rw [← sq_eq_sq₀ dist_nonneg hR.le, hd_sq, hψ_eq]
      exact ⟨fun heq ↦ by have := (sq_eq_sq₀ hvR_pos.le hS_pos.le).mp (by linarith); linarith,
        fun heq ↦ by have := (sq_eq_sq₀ hvR_pos.le hS_pos.le).mpr (by linarith); linarith⟩
  rw [BoundaryGraphChart.matchesCylinder_iff, frontier_ball x₀ hR.ne']
  exact ⟨Set.ext fun y ↦ ⟨fun ⟨hm, hy⟩ ↦ ⟨hy, (hcyl_iff y hy).1.mp (C.mem_image_toCoord.mp hm)⟩,
      fun ⟨hy, hp⟩ ↦ ⟨C.mem_image_toCoord.mpr ((hcyl_iff y hy).1.mpr hp), hy⟩⟩,
    Set.ext fun y ↦ ⟨fun ⟨hm, hy⟩ ↦ ⟨hy, (hcyl_iff y hy).2.mp (C.mem_image_toCoord.mp hm)⟩,
      fun ⟨hy, hp⟩ ↦ ⟨C.mem_image_toCoord.mpr ((hcyl_iff y hy).2.mpr hp), hy⟩⟩⟩

/-- Positive witness: every open Euclidean ball $B(x_0, R) \subset \mathbb{R}^d$ ($d \ge 2$,
$R > 0$) is a bounded $C^{k,\gamma}$ domain for all $k \ge 1$ and $\gamma \in [0, 1]$. -/
theorem isBoundedCkHolderDomain_ball {R : ℝ}
    (hd : 2 ≤ d) (hk : 1 ≤ k) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hR : 0 < R)
    (x₀ : EuclideanSpace ℝ (Fin d)) : IsBoundedCkHolderDomain k γ (ball x₀ R) :=
  ⟨hd, isBounded_ball, ⟨x₀, mem_ball_self hR⟩,
    exists_hasCkHolderBoundary_ball hd hk hγ₀ hγ₁ hR x₀⟩

/-- Negative witness: the empty set is never a bounded $C^{k,\gamma}$ domain. -/
theorem not_isBoundedCkHolderDomain_empty :
    ¬ IsBoundedCkHolderDomain k γ (∅ : Set (EuclideanSpace ℝ (Fin d))) :=
  fun h ↦ h.nonempty.ne_empty rfl

/-- Negative witness: the whole space $\mathbb{R}^d$ is never a bounded $C^{k,\gamma}$ domain. -/
theorem not_isBoundedCkHolderDomain_univ :
    ¬ IsBoundedCkHolderDomain k γ (univ : Set (EuclideanSpace ℝ (Fin d))) :=
  fun h ↦ not_isBounded_univ_euclidean (by have := h.two_le_dim; omega) h.isBounded

/-- Negative witness: $\mathbb{R}^d_+$ is never a bounded $C^{k,\gamma}$ domain. -/
theorem not_isBoundedCkHolderDomain_euclideanUpperHalfSpace :
    ¬ IsBoundedCkHolderDomain k γ (euclideanUpperHalfSpace d) :=
  fun h ↦ not_isBounded_euclideanUpperHalfSpace (by have := h.two_le_dim; omega) h.isBounded

end BoundedCkHolderDomains

/-! ### 3. Boundary Outward Unit Normal -/

section BoundaryOutwardNormal

variable {d : ℕ}

/-- A vector field $\nu : \mathbb{R}^d \to \mathbb{R}^d$ is a boundary outward unit normal field
along $\partial\Omega$ if at every $x \in \partial\Omega$:
1. $\|\nu(x)\| = 1$;
2. there exists $\varepsilon > 0$ such that $x - t \nu(x) \in \Omega$ and
   $x + t \nu(x) \notin \overline{\Omega}$ for all $t \in (0, \varepsilon)$;
3. $\nu(x)$ is orthogonal to $\partial\Omega$ in the sense that every $\tau \perp \nu(x)$ is the
   velocity at $0$ of a differentiable curve in $\partial\Omega$ passing through $x$. -/
def IsBoundaryOutwardNormal (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ x ∈ frontier Ω, ‖ν x‖ = 1) ∧
    (∀ x ∈ frontier Ω, ∃ ε : ℝ, 0 < ε ∧
      ∀ t ∈ Ioo 0 ε, x - t • ν x ∈ Ω ∧ x + t • ν x ∉ closure Ω) ∧
    (∀ x ∈ frontier Ω, ∀ τ : EuclideanSpace ℝ (Fin d), ⟪τ, ν x⟫_ℝ = 0 →
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
        γ 0 = x ∧ HasDerivAt γ τ 0 ∧ ∀ᶠ r in 𝓝 (0 : ℝ), γ r ∈ frontier Ω)

/-- Definitional unfolding of `IsBoundaryOutwardNormal`. -/
theorem isBoundaryOutwardNormal_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsBoundaryOutwardNormal Ω ν =
      ((∀ x ∈ frontier Ω, ‖ν x‖ = 1) ∧
        (∀ x ∈ frontier Ω, ∃ ε : ℝ, 0 < ε ∧
          ∀ t ∈ Ioo 0 ε, x - t • ν x ∈ Ω ∧ x + t • ν x ∉ closure Ω) ∧
        (∀ x ∈ frontier Ω, ∀ τ : EuclideanSpace ℝ (Fin d), ⟪τ, ν x⟫_ℝ = 0 →
          ∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
            γ 0 = x ∧ HasDerivAt γ τ 0 ∧ ∀ᶠ r in 𝓝 (0 : ℝ), γ r ∈ frontier Ω)) := by rfl

@[simp, grind =] theorem isBoundaryOutwardNormal_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsBoundaryOutwardNormal Ω ν ↔
      (∀ x ∈ frontier Ω, ‖ν x‖ = 1) ∧
        (∀ x ∈ frontier Ω, ∃ ε : ℝ, 0 < ε ∧
          ∀ t ∈ Ioo 0 ε, x - t • ν x ∈ Ω ∧ x + t • ν x ∉ closure Ω) ∧
        (∀ x ∈ frontier Ω, ∀ τ : EuclideanSpace ℝ (Fin d), ⟪τ, ν x⟫_ℝ = 0 →
          ∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
            γ 0 = x ∧ HasDerivAt γ τ 0 ∧ ∀ᶠ r in 𝓝 (0 : ℝ), γ r ∈ frontier Ω) := by rfl

/-- Positive witness: on any open ball $B(x_0, R)$ ($R > 0$), $\nu(x) = R^{-1}(x - x_0)$ is a
boundary outward unit normal field. -/
theorem isBoundaryOutwardNormal_ball {R : ℝ} (hR : 0 < R) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsBoundaryOutwardNormal (ball x₀ R) (fun x ↦ R⁻¹ • (x - x₀)) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ⟨R, hR, fun t ht ↦ ?_⟩, fun x hx τ hτ ↦ ?_⟩
  · rw [frontier_ball x₀ hR.ne', mem_sphere, dist_eq_norm] at hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), hx, inv_mul_cancel₀ hR.ne']
  · rw [frontier_ball x₀ hR.ne', mem_sphere, dist_eq_norm] at hx
    rw [closure_ball x₀ hR.ne']
    have hsub : (x - t • (R⁻¹ • (x - x₀))) - x₀ = (1 - t * R⁻¹) • (x - x₀) := by
      rw [smul_smul, sub_smul, one_smul]; abel
    have hadd : (x + t • (R⁻¹ • (x - x₀))) - x₀ = (1 + t * R⁻¹) • (x - x₀) := by
      rw [smul_smul, add_smul, one_smul]; abel
    have htR_lt : t * R⁻¹ < 1 := (mul_inv_lt_iff₀ hR).mpr (by linarith [ht.2])
    have htR_pos : 0 < t * R⁻¹ := mul_pos ht.1 (inv_pos.mpr hR)
    exact ⟨by rw [mem_ball, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith), hx]; nlinarith,
      by rw [mem_closedBall, dist_eq_norm, hadd, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith), hx, not_le]; nlinarith⟩
  · rw [frontier_ball x₀ hR.ne', mem_sphere, dist_eq_norm] at hx
    have horth : ⟪τ, x - x₀⟫_ℝ = 0 := by
      rw [real_inner_smul_right] at hτ
      exact (mul_eq_zero.mp hτ).resolve_left (inv_ne_zero hR.ne')
    let s : ℝ → ℝ := fun r ↦ (Real.sqrt (R ^ 2 + (r * ‖τ‖) ^ 2))⁻¹ * R
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦ x₀ + s r • ((x - x₀) + r • τ)
    have hs0 : s 0 = 1 := by
      dsimp [s]
      rw [zero_mul, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hR.le, inv_mul_cancel₀ hR.ne']
    have hsderiv : HasDerivAt s 0 0 := by
      have hlin : HasDerivAt (fun r : ℝ ↦ r * ‖τ‖) ‖τ‖ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const ‖τ‖
      have h1 : HasDerivAt (fun r : ℝ ↦ R ^ 2 + (r * ‖τ‖) ^ 2) 0 0 := by
        simpa using (hlin.pow 2).const_add (R ^ 2)
      have hne0 : R ^ 2 + ((0 : ℝ) * ‖τ‖) ^ 2 ≠ 0 := by positivity
      have h2 : HasDerivAt (fun r : ℝ ↦ Real.sqrt (R ^ 2 + (r * ‖τ‖) ^ 2)) 0 0 := by
        simpa using h1.sqrt hne0
      have hne : Real.sqrt (R ^ 2 + ((0 : ℝ) * ‖τ‖) ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      simpa using ((hasDerivAt_inv hne).comp 0 h2).mul_const R
    have hvec : HasDerivAt (fun r : ℝ ↦ (x - x₀) + r • τ) τ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const τ).const_add (x - x₀)
    have hγderiv : HasDerivAt γ τ 0 := by
      simpa [γ, hs0] using (hsderiv.smul hvec).const_add x₀
    have hγ0 : γ 0 = x := by
      dsimp [γ]
      rw [hs0, one_smul, zero_smul, add_zero, add_sub_cancel]
    refine ⟨γ, hγ0, hγderiv, Filter.Eventually.of_forall fun r ↦ ?_⟩
    rw [frontier_ball x₀ hR.ne', mem_sphere, dist_eq_norm]
    have hsub : γ r - x₀ = s r • ((x - x₀) + r • τ) := add_sub_cancel_left _ _
    have hsq : ‖(x - x₀) + r • τ‖ ^ 2 = R ^ 2 + (r * ‖τ‖) ^ 2 := by
      rw [norm_add_sq_real, hx, real_inner_smul_right, real_inner_comm τ (x - x₀), horth,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hsqrt_pos : 0 < Real.sqrt (R ^ 2 + (r * ‖τ‖) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hs_pos : 0 < s r := mul_pos (inv_pos.mpr hsqrt_pos) hR
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos,
      ← Real.sqrt_sq (norm_nonneg ((x - x₀) + r • τ)), hsq]
    dsimp [s]
    rw [mul_right_comm, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]

/-- Uniqueness on open balls: every boundary outward unit normal field on $B(x_0, R)$ ($R > 0$)
agrees on $\partial B(x_0, R)$ with the radial outward unit normal $x \mapsto R^{-1}(x - x_0)$.
In particular, no oblique or discontinuous perturbation satisfies `IsBoundaryOutwardNormal`. -/
theorem isBoundaryOutwardNormal_ball_unique {R : ℝ} (hR : 0 < R)
    (x₀ : EuclideanSpace ℝ (Fin d))
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν : IsBoundaryOutwardNormal (ball x₀ R) ν)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier (ball x₀ R)) :
    ν x = R⁻¹ • (x - x₀) := by
  have hx_norm : ‖x - x₀‖ = R := by
    rwa [frontier_ball x₀ hR.ne', mem_sphere, dist_eq_norm] at hx
  have hν_norm : ‖ν x‖ = 1 := hν.1 x hx
  let c : ℝ := ⟪x - x₀, ν x⟫_ℝ
  let w : EuclideanSpace ℝ (Fin d) := (x - x₀) - c • ν x
  have hw_orth : ⟪w, ν x⟫_ℝ = 0 := by
    dsimp only [w, c]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm, one_pow,
      mul_one, sub_self]
  obtain ⟨γ, hγ0, hγd, hγf⟩ := hν.2.2 x hx w hw_orth
  have hsq : HasDerivAt (fun r : ℝ ↦ ‖γ r - x₀‖ ^ 2) (2 * ⟪x - x₀, w⟫_ℝ) 0 := by
    have h2 := (hγd.sub_const x₀).inner ℝ (hγd.sub_const x₀)
    rw [show (fun r : ℝ ↦ ⟪γ r - x₀, γ r - x₀⟫_ℝ) = fun r ↦ ‖γ r - x₀‖ ^ 2 from
      funext fun r ↦ real_inner_self_eq_norm_sq _] at h2
    exact h2.congr_deriv (by rw [hγ0, real_inner_comm w (x - x₀)]; ring)
  have hev : (fun r : ℝ ↦ ‖γ r - x₀‖ ^ 2) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ R ^ 2 :=
    hγf.mono fun r hr ↦ by
      rw [frontier_ball x₀ hR.ne', mem_sphere, dist_eq_norm] at hr; dsimp only; rw [hr]
  have h0 : 2 * ⟪x - x₀, w⟫_ℝ = 0 :=
    (hsq.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const 0 (R ^ 2))
  have hw_sq : ‖w‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    calc ⟪w, w⟫_ℝ = ⟪(x - x₀) - c • ν x, w⟫_ℝ := rfl
      _ = ⟪x - x₀, w⟫_ℝ - c * ⟪ν x, w⟫_ℝ := by rw [inner_sub_left, real_inner_smul_left]
      _ = 0 := by rw [real_inner_comm w (ν x), hw_orth, mul_zero, sub_zero]; linarith
  have hcol : x - x₀ = c • ν x := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hw_sq))
  have habs : |c| = R := by
    have hn := congrArg norm hcol
    rwa [hx_norm, norm_smul, Real.norm_eq_abs, hν_norm, mul_one, eq_comm] at hn
  rcases eq_or_eq_neg_of_abs_eq habs with hc | hc
  · rw [hcol, hc, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  · exfalso
    obtain ⟨ε, hε, hmem⟩ := hν.2.1 x hx
    have hin := (hmem (ε / 2) ⟨half_pos hε, half_lt_self hε⟩).1
    rw [mem_ball, dist_eq_norm] at hin
    have hvec : (x - (ε / 2) • ν x) - x₀ = (-(R + ε / 2)) • ν x := by
      calc (x - (ε / 2) • ν x) - x₀ = (x - x₀) - (ε / 2) • ν x := by abel
        _ = (-R) • ν x - (ε / 2) • ν x := by rw [hcol, hc]
        _ = (-(R + ε / 2)) • ν x := by rw [← sub_smul]; congr 1; ring
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith), hν_norm,
      mul_one] at hin
    linarith

/-- Negative witness: for $d > 0$ and $R > 0$, the inward radial unit normal
$\nu(x) = -R^{-1}(x - x_0)$ is not a boundary outward unit normal on $B(x_0, R)$. -/
theorem not_isBoundaryOutwardNormal_neg_ball (hd : 0 < d) {R : ℝ} (hR : 0 < R)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ¬ IsBoundaryOutwardNormal (ball x₀ R) (fun x ↦ -(R⁻¹ • (x - x₀))) := by
  intro h
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hx : x₀ + R • e0 ∈ frontier (ball x₀ R) := by
    rw [frontier_ball x₀ hR.ne', mem_sphere, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, abs_of_pos hR, he0, mul_one]
  obtain ⟨ε, hε, hmem⟩ := h.2.1 (x₀ + R • e0) hx
  have hin := (hmem (ε / 2) ⟨half_pos hε, half_lt_self hε⟩).1
  rw [mem_ball, dist_eq_norm] at hin
  have hvec : (x₀ + R • e0 - (ε / 2) • -(R⁻¹ • (x₀ + R • e0 - x₀))) - x₀ = (R + ε / 2) • e0 := by
    have hcoeff : ε / 2 * R⁻¹ * R = ε / 2 := by field_simp
    rw [add_sub_cancel_left, smul_neg, sub_neg_eq_add, smul_smul, smul_smul, hcoeff, add_smul]
    abel
  rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), he0, mul_one] at hin
  linarith

end BoundaryOutwardNormal

/-! ### 4. Separated Mixed Boundary Partitions and Fluid–Structure Decompositions -/

section SeparatedBoundaryPartitions

variable {d k : ℕ} {γ : ℝ} {Ω ΓD ΓN F S Γout Γ2 : Set (EuclideanSpace ℝ (Fin d))}

/-- Separated $C^{k,\gamma}$ mixed Dirichlet–Neumann boundary partition of $\Omega \subseteq
\mathbb{R}^d$ into closed disjoint boundary pieces $\Gamma_D$ and $\Gamma_N$ covering
$\partial\Omega$. -/
def IsSeparatedBoundaryPartition (k : ℕ) (γ : ℝ)
    (Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsBoundedCkHolderDomain k γ Ω ∧ IsClosed ΓD ∧ IsClosed ΓN ∧
    ΓD ∪ ΓN = frontier Ω ∧ Disjoint ΓD ΓN

/-- Definitional unfolding of `IsSeparatedBoundaryPartition`. -/
theorem isSeparatedBoundaryPartition_def (k : ℕ) (γ : ℝ)
    (Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))) :
    IsSeparatedBoundaryPartition k γ Ω ΓD ΓN =
      (IsBoundedCkHolderDomain k γ Ω ∧ IsClosed ΓD ∧ IsClosed ΓN ∧
        ΓD ∪ ΓN = frontier Ω ∧ Disjoint ΓD ΓN) := by rfl

@[simp, grind =] theorem isSeparatedBoundaryPartition_iff :
    IsSeparatedBoundaryPartition k γ Ω ΓD ΓN ↔
      IsBoundedCkHolderDomain k γ Ω ∧ IsClosed ΓD ∧ IsClosed ΓN ∧
        ΓD ∪ ΓN = frontier Ω ∧ Disjoint ΓD ΓN := by rfl

/-- The ambient domain of a separated boundary partition is a bounded $C^{k,\gamma}$ domain. -/
theorem IsSeparatedBoundaryPartition.isBoundedCkHolderDomain
    (h : IsSeparatedBoundaryPartition k γ Ω ΓD ΓN) : IsBoundedCkHolderDomain k γ Ω := h.1

/-- The ambient domain of a separated boundary partition is a bounded Lipschitz domain. -/
theorem IsSeparatedBoundaryPartition.isBoundedLipschitzDomain
    (h : IsSeparatedBoundaryPartition k γ Ω ΓD ΓN) : IsBoundedLipschitzDomain Ω :=
  h.1.isBoundedLipschitzDomain

/-- The Dirichlet boundary piece is closed. -/
theorem IsSeparatedBoundaryPartition.isClosed_dirichlet
    (h : IsSeparatedBoundaryPartition k γ Ω ΓD ΓN) : IsClosed ΓD := h.2.1

/-- The Neumann boundary piece is closed. -/
theorem IsSeparatedBoundaryPartition.isClosed_neumann
    (h : IsSeparatedBoundaryPartition k γ Ω ΓD ΓN) : IsClosed ΓN := h.2.2.1

/-- The Dirichlet and Neumann boundary pieces cover $\partial\Omega$. -/
theorem IsSeparatedBoundaryPartition.union_eq_frontier
    (h : IsSeparatedBoundaryPartition k γ Ω ΓD ΓN) : ΓD ∪ ΓN = frontier Ω := h.2.2.2.1

/-- The Dirichlet and Neumann boundary pieces are disjoint. -/
theorem IsSeparatedBoundaryPartition.disjoint
    (h : IsSeparatedBoundaryPartition k γ Ω ΓD ΓN) : Disjoint ΓD ΓN := h.2.2.2.2

/-- The Dirichlet boundary piece is contained in $\partial\Omega$. -/
theorem IsSeparatedBoundaryPartition.dirichlet_subset_frontier
    (h : IsSeparatedBoundaryPartition k γ Ω ΓD ΓN) : ΓD ⊆ frontier Ω :=
  h.union_eq_frontier ▸ subset_union_left

/-- The Neumann boundary piece is contained in $\partial\Omega$. -/
theorem IsSeparatedBoundaryPartition.neumann_subset_frontier
    (h : IsSeparatedBoundaryPartition k γ Ω ΓD ΓN) : ΓN ⊆ frontier Ω :=
  h.union_eq_frontier ▸ subset_union_right

/-- Every separated $C^{k,\gamma}$ boundary partition is a separated $C^{1,0}$ partition. -/
theorem IsSeparatedBoundaryPartition.mono_one_zero
    (h : IsSeparatedBoundaryPartition k γ Ω ΓD ΓN) : IsSeparatedBoundaryPartition 1 0 Ω ΓD ΓN :=
  ⟨h.1.isBoundedCkHolderDomain_one_zero, h.2⟩

/-- Positive witness: pure-Dirichlet separated boundary partition $(\partial\Omega, \emptyset)$. -/
theorem isSeparatedBoundaryPartition_pureDirichlet (hΩ : IsBoundedCkHolderDomain k γ Ω) :
    IsSeparatedBoundaryPartition k γ Ω (frontier Ω) ∅ :=
  ⟨hΩ, isClosed_frontier, isClosed_empty, union_empty _, disjoint_empty _⟩

/-- Positive witness: pure-Neumann separated boundary partition $(\emptyset, \partial\Omega)$. -/
theorem isSeparatedBoundaryPartition_pureNeumann (hΩ : IsBoundedCkHolderDomain k γ Ω) :
    IsSeparatedBoundaryPartition k γ Ω ∅ (frontier Ω) :=
  ⟨hΩ, isClosed_empty, isClosed_frontier, empty_union _, empty_disjoint _⟩

/-- Positive witness: pure-Dirichlet separated $C^{k,\gamma}$ partition on $B(x_0, R)$. -/
theorem isSeparatedBoundaryPartition_ball_pureDirichlet {R : ℝ}
    (hd : 2 ≤ d) (hk : 1 ≤ k) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hR : 0 < R)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsSeparatedBoundaryPartition k γ (ball x₀ R) (frontier (ball x₀ R)) ∅ :=
  isSeparatedBoundaryPartition_pureDirichlet (isBoundedCkHolderDomain_ball hd hk hγ₀ hγ₁ hR x₀)

/-- Positive witness: pure-Neumann separated $C^{k,\gamma}$ partition on $B(x_0, R)$. -/
theorem isSeparatedBoundaryPartition_ball_pureNeumann {R : ℝ}
    (hd : 2 ≤ d) (hk : 1 ≤ k) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hR : 0 < R)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsSeparatedBoundaryPartition k γ (ball x₀ R) ∅ (frontier (ball x₀ R)) :=
  isSeparatedBoundaryPartition_pureNeumann (isBoundedCkHolderDomain_ball hd hk hγ₀ hγ₁ hR x₀)

/-- Negative witness: overlapping $\Gamma_D = \Gamma_N = \partial B(0, 1)$ ($d \ge 2$) fails
`IsSeparatedBoundaryPartition`. -/
theorem not_isSeparatedBoundaryPartition_overlapping (hd : 2 ≤ d) (γ : ℝ) :
    ¬ IsSeparatedBoundaryPartition k γ (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
      (frontier (ball (0 : EuclideanSpace ℝ (Fin d)) 1))
      (frontier (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
  intro h
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he0 : e0 ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [frontier_ball 0 one_ne_zero, mem_sphere, dist_zero_right]; simp [e0]
  exact h.disjoint.le_bot ⟨he0, he0⟩

/-- Negative witness: incomplete $\Gamma_D = \Gamma_N = \emptyset$ on $B(0, 1)$ ($d \ge 2$) fails
`IsSeparatedBoundaryPartition`. -/
theorem not_isSeparatedBoundaryPartition_incomplete (hd : 2 ≤ d) (γ : ℝ) :
    ¬ IsSeparatedBoundaryPartition k γ (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ∅ ∅ := by
  intro h
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he0 : e0 ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [frontier_ball 0 one_ne_zero, mem_sphere, dist_zero_right]; simp [e0]
  rw [← h.union_eq_frontier, union_empty] at he0; exact he0

/-- Separated $C^{k,\gamma}$ coupled fluid–structure domain decomposition of $\Omega \subseteq
\mathbb{R}^d$ into disjoint bounded $C^{k,\gamma}$ fluid and solid subdomains $F, S \subseteq
\Omega$ with $\overline{\Omega} = \overline{F} \cup \overline{S}$, interface
$\Gamma_i = \partial F \cap \partial S$, closed separated fluid outflow
$\Gamma_{\mathrm{out}} \subseteq \partial F \setminus \partial S$ and fluid Dirichlet part
$\Gamma_D = \partial F \setminus (\Gamma_{\mathrm{out}} \cup \Gamma_i)$, and closed solid
clamping boundary $\Gamma_2 \subseteq \partial S \setminus \Gamma_i$ whose relative complement
$\partial S \setminus (\Gamma_2 \cup \Gamma_i)$ is also closed. -/
def IsSeparatedFluidStructureDomain (k : ℕ) (γ : ℝ)
    (Ω F S Γout Γ2 ΓD : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  F ⊆ Ω ∧ S ⊆ Ω ∧ Disjoint F S ∧ closure Ω = closure F ∪ closure S ∧
    IsBoundedCkHolderDomain k γ F ∧ IsBoundedCkHolderDomain k γ S ∧
    Γout ⊆ frontier F \ frontier S ∧ ΓD = frontier F \ (Γout ∪ (frontier F ∩ frontier S)) ∧
    IsClosed ΓD ∧ IsClosed Γout ∧ IsClosed Γ2 ∧ Γ2 ⊆ frontier S \ (frontier F ∩ frontier S) ∧
    IsClosed (frontier S \ (Γ2 ∪ (frontier F ∩ frontier S)))

/-- Definitional unfolding of `IsSeparatedFluidStructureDomain`. -/
theorem isSeparatedFluidStructureDomain_def (k : ℕ) (γ : ℝ)
    (Ω F S Γout Γ2 ΓD : Set (EuclideanSpace ℝ (Fin d))) :
    IsSeparatedFluidStructureDomain k γ Ω F S Γout Γ2 ΓD =
      (F ⊆ Ω ∧ S ⊆ Ω ∧ Disjoint F S ∧ closure Ω = closure F ∪ closure S ∧
        IsBoundedCkHolderDomain k γ F ∧ IsBoundedCkHolderDomain k γ S ∧
        Γout ⊆ frontier F \ frontier S ∧ ΓD = frontier F \ (Γout ∪ (frontier F ∩ frontier S)) ∧
        IsClosed ΓD ∧ IsClosed Γout ∧ IsClosed Γ2 ∧ Γ2 ⊆ frontier S \ (frontier F ∩ frontier S) ∧
        IsClosed (frontier S \ (Γ2 ∪ (frontier F ∩ frontier S)))) := by rfl

@[simp, grind =] theorem isSeparatedFluidStructureDomain_iff :
    IsSeparatedFluidStructureDomain k γ Ω F S Γout Γ2 ΓD ↔
      F ⊆ Ω ∧ S ⊆ Ω ∧ Disjoint F S ∧ closure Ω = closure F ∪ closure S ∧
        IsBoundedCkHolderDomain k γ F ∧ IsBoundedCkHolderDomain k γ S ∧
        Γout ⊆ frontier F \ frontier S ∧ ΓD = frontier F \ (Γout ∪ (frontier F ∩ frontier S)) ∧
        IsClosed ΓD ∧ IsClosed Γout ∧ IsClosed Γ2 ∧ Γ2 ⊆ frontier S \ (frontier F ∩ frontier S) ∧
        IsClosed (frontier S \ (Γ2 ∪ (frontier F ∩ frontier S))) := by rfl

/-- The fluid subdomain is a bounded $C^{k,\gamma}$ domain. -/
theorem IsSeparatedFluidStructureDomain.isBoundedCkHolderDomain_fluid
    (h : IsSeparatedFluidStructureDomain k γ Ω F S Γout Γ2 ΓD) :
    IsBoundedCkHolderDomain k γ F := h.2.2.2.2.1

/-- The solid subdomain is a bounded $C^{k,\gamma}$ domain. -/
theorem IsSeparatedFluidStructureDomain.isBoundedCkHolderDomain_solid
    (h : IsSeparatedFluidStructureDomain k γ Ω F S Γout Γ2 ΓD) :
    IsBoundedCkHolderDomain k γ S := h.2.2.2.2.2.1

/-- The fluid and solid subdomains are disjoint. -/
theorem IsSeparatedFluidStructureDomain.disjoint_fluid_solid
    (h : IsSeparatedFluidStructureDomain k γ Ω F S Γout Γ2 ΓD) : Disjoint F S := h.2.2.1

/-- The fluid subdomain has strictly positive Lebesgue volume. -/
theorem IsSeparatedFluidStructureDomain.volume_fluid_pos
    (h : IsSeparatedFluidStructureDomain k γ Ω F S Γout Γ2 ΓD) : 0 < volume F :=
  h.isBoundedCkHolderDomain_fluid.volume_pos

/-- The solid subdomain has strictly positive Lebesgue volume. -/
theorem IsSeparatedFluidStructureDomain.volume_solid_pos
    (h : IsSeparatedFluidStructureDomain k γ Ω F S Γout Γ2 ΓD) : 0 < volume S :=
  h.isBoundedCkHolderDomain_solid.volume_pos

/-- Every separated fluid–structure domain induces a separated $C^{k,\gamma}$ mixed boundary
partition of the fluid subdomain into $\Gamma_D \cup (\partial F \cap \partial S)$ and
$\Gamma_{\mathrm{out}}$. -/
theorem IsSeparatedFluidStructureDomain.isSeparatedBoundaryPartition_fluid
    (h : IsSeparatedFluidStructureDomain k γ Ω F S Γout Γ2 ΓD) :
    IsSeparatedBoundaryPartition k γ F (ΓD ∪ (frontier F ∩ frontier S)) Γout := by
  rcases h with ⟨_, _, _, _, hF, _, hout_sub, hΓD, hclD, hclOut, _, _, _⟩
  refine ⟨hF, hclD.union (isClosed_frontier.inter isClosed_frontier), hclOut, ?_, ?_⟩
  · ext x; rw [hΓD]; simp only [mem_union, mem_sdiff, mem_inter_iff]
    refine ⟨fun hx ↦ hx.elim (fun h1 ↦ h1.elim And.left And.left) fun ho ↦ (hout_sub ho).1,
      fun hxF ↦ ?_⟩
    by_cases hxOut : x ∈ Γout
    · exact Or.inr hxOut
    · by_cases hxS : x ∈ frontier S
      · exact Or.inl (Or.inr ⟨hxF, hxS⟩)
      · exact Or.inl (Or.inl ⟨hxF, fun hc ↦ hc.elim hxOut fun hi ↦ hxS hi.2⟩)
  · rw [disjoint_left]; intro x hx hxOut
    rcases hx with hxD | ⟨_, hxS⟩
    · rw [hΓD] at hxD; exact hxD.2 (Or.inl hxOut)
    · exact (hout_sub hxOut).2 hxS

/-- Every separated fluid–structure domain induces a separated $C^{k,\gamma}$ mixed boundary
partition of the solid subdomain into $\Gamma_2$ and $\partial S \setminus \Gamma_2$. -/
theorem IsSeparatedFluidStructureDomain.isSeparatedBoundaryPartition_solid
    (h : IsSeparatedFluidStructureDomain k γ Ω F S Γout Γ2 ΓD) :
    IsSeparatedBoundaryPartition k γ S Γ2 (frontier S \ Γ2) := by
  rcases h with ⟨_, _, _, _, _, hS, _, _, _, _, hcl2, hsub2, hclRest⟩
  have hsubS : Γ2 ⊆ frontier S := fun x hx ↦ (hsub2 hx).1
  have hrest_eq : frontier S \ Γ2 =
      (frontier S \ (Γ2 ∪ (frontier F ∩ frontier S))) ∪ (frontier F ∩ frontier S) := by
    ext x; simp only [mem_sdiff, mem_union, mem_inter_iff]
    refine ⟨fun ⟨hxS, hxn2⟩ ↦ ?_,
      fun hx ↦ hx.elim (fun ⟨hxS, hxn⟩ ↦ ⟨hxS, fun h2 ↦ hxn (Or.inl h2)⟩)
        (fun ⟨hxF, hxS⟩ ↦ ⟨hxS, fun h2 ↦ (hsub2 h2).2 ⟨hxF, hxS⟩⟩)⟩
    by_cases hxF : x ∈ frontier F
    · exact Or.inr ⟨hxF, hxS⟩
    · exact Or.inl ⟨hxS, fun hc ↦ hc.elim hxn2 fun hi ↦ hxF hi.1⟩
  refine ⟨hS, hcl2, ?_, union_sdiff_cancel hsubS, disjoint_sdiff_self_right⟩
  rw [hrest_eq]; exact hclRest.union (isClosed_frontier.inter isClosed_frontier)

/-- Positive witness: two disjoint unit balls centered at $-2 e_0$ and $2 e_0$ in $\mathbb{R}^d$
($d \ge 2$) form a separated $C^{k,\gamma}$ fluid–structure domain for all $k \ge 1$ and
$\gamma \in [0, 1]$. -/
theorem isSeparatedFluidStructureDomain_twoBalls
    (hd : 2 ≤ d) (hk : 1 ≤ k) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
    let F : Set (EuclideanSpace ℝ (Fin d)) := ball ((-2 : ℝ) • e0) 1
    let S : Set (EuclideanSpace ℝ (Fin d)) := ball ((2 : ℝ) • e0) 1
    IsSeparatedFluidStructureDomain k γ (F ∪ S) F S (frontier F) (frontier S) ∅ := by
  intro e0 F S
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hc_dist : dist ((-2 : ℝ) • e0) ((2 : ℝ) • e0) = 4 := by
    rw [dist_eq_norm, ← sub_smul]; norm_num [norm_smul, he0]
  have hdisj_clos : Disjoint (closure F) (closure S) := by
    rw [closure_ball _ one_ne_zero, closure_ball _ one_ne_zero, disjoint_iff_inter_eq_empty]
    ext x; simp only [mem_inter_iff, mem_closedBall, mem_empty_iff_false, iff_false, not_and]
    intro hxF hxS
    have htri : dist ((-2 : ℝ) • e0) ((2 : ℝ) • e0) ≤
        dist x ((-2 : ℝ) • e0) + dist x ((2 : ℝ) • e0) := by
      rw [dist_comm x ((-2 : ℝ) • e0)]; exact dist_triangle _ x _
    linarith
  have hint_empty : frontier F ∩ frontier S = ∅ := by
    rw [← disjoint_iff_inter_eq_empty]
    exact hdisj_clos.mono frontier_subset_closure frontier_subset_closure
  refine ⟨subset_union_left, subset_union_right,
    hdisj_clos.mono subset_closure subset_closure, closure_union,
    isBoundedCkHolderDomain_ball hd hk hγ₀ hγ₁ one_pos ((-2 : ℝ) • e0),
    isBoundedCkHolderDomain_ball hd hk hγ₀ hγ₁ one_pos ((2 : ℝ) • e0),
    ?_, ?_, isClosed_empty, isClosed_frontier, isClosed_frontier, ?_, ?_⟩
  · intro x hx
    exact ⟨hx, fun hxS ↦
      hdisj_clos.le_bot ⟨frontier_subset_closure hx, frontier_subset_closure hxS⟩⟩
  · rw [hint_empty, union_empty, sdiff_self]
  · rw [hint_empty, sdiff_empty]
  · rw [hint_empty, union_empty, sdiff_self]; exact isClosed_empty

/-- Negative witness: assigning $\Gamma_2 = \mathbb{R}^d$ never satisfies
`IsSeparatedFluidStructureDomain` because the solid subdomain $S$ is open and nonempty. -/
theorem not_isSeparatedFluidStructureDomain_univ_clamping :
    ¬ IsSeparatedFluidStructureDomain k γ Ω F S Γout univ ΓD := by
  intro h
  obtain ⟨x, hx⟩ := h.isBoundedCkHolderDomain_solid.nonempty
  have hmem : x ∈ frontier S := (h.2.2.2.2.2.2.2.2.2.2.2.1 (mem_univ x)).1
  rw [frontier, h.isBoundedCkHolderDomain_solid.isOpen.interior_eq] at hmem
  exact hmem.2 hx

end SeparatedBoundaryPartitions

end TauCeti.PDE

end
