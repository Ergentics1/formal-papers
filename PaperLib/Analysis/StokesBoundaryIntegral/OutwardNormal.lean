/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Intrinsic Geometric Outward Unit Normals and Boundary Graph-Chart Regularity

This module defines the canonical intrinsic geometric outward unit normal field
$\nu_\Omega : \mathbb{R}^d \to \mathbb{R}^d$ on domains $\Omega \subseteq \mathbb{R}^d$ and
establishes its uniqueness, explicit coordinate-graph formula, and $C^{k-1}$ regularity in local
boundary graph charts:

1. **Intrinsic geometric outward unit normal**: defines `TauCeti.PDE.IsOutwardUnitNormalAt` by unit
   norm, inward and outward ray transversality, and first-order tangential orthogonality along
   $\partial\Omega$, together with the canonical choice `TauCeti.PDE.domainOutwardUnitNormal`
   (vanishing
   whenever a unique outward unit normal does not exist, and in particular outside
   $\partial\Omega$).
2. **Uniqueness, graph-chart formula, and $C^{k-1}$ regularity**: proves that in any local $C^1$
   boundary graph chart (`MeasureTheory.BoundaryGraphChart.MatchesCylinder`), the vector
   $Q^{-1}((1 + \|\nabla\psi(y')\|^2)^{-1/2}(\nabla\psi(y'), -1))$ is the unique geometric outward
   unit normal at every graph point inside the chart cylinder, establishes $C^{k-1}$ regularity of
   the parametrized normal for $C^k$ profiles ($k \ge 1$), and deduces that
   `domainOutwardUnitNormal Ω` satisfies `IsBoundaryOutwardNormal` and is continuous along
   $\partial\Omega$ on bounded
   $C^{k,\gamma}$ domains.

## Main declarations

* `TauCeti.PDE.IsOutwardUnitNormalAt`, `TauCeti.PDE.isOutwardUnitNormalAt_def`,
  `TauCeti.PDE.isOutwardUnitNormalAt_iff`, `TauCeti.PDE.IsOutwardUnitNormalAt.mem_frontier`.
* `TauCeti.PDE.domainOutwardUnitNormal`, `TauCeti.PDE.domainOutwardUnitNormal_def`,
  `TauCeti.PDE.domainOutwardUnitNormal_eq_of_existsUnique`,
  `TauCeti.PDE.domainOutwardUnitNormal_eq_zero_of_notMem_frontier`.
* `TauCeti.PDE.isOutwardUnitNormalAt_boundaryGraphChart_iff`,
  `TauCeti.PDE.domainOutwardUnitNormal_boundaryGraphChart`,
  `TauCeti.PDE.isOutwardUnitNormalAt_domainOutwardUnitNormal_boundaryGraphChart`,
  `TauCeti.PDE.contDiffOn_domainOutwardUnitNormal_boundaryGraphChart`.
* `TauCeti.PDE.IsBoundedCkHolderDomain.isOutwardUnitNormalAt_domainOutwardUnitNormal`,
  `TauCeti.PDE.IsBoundedCkHolderDomain.norm_domainOutwardUnitNormal`,
  `TauCeti.PDE.IsBoundedCkHolderDomain.isBoundaryOutwardNormal_domainOutwardUnitNormal`,
  `TauCeti.PDE.IsBoundedCkHolderDomain.continuousOn_domainOutwardUnitNormal`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### 1. Coordinate-Split Algebra and Smoothness Helpers -/

section SplitHelpers

variable {d : ℕ}

/-- Joining zero tangential and zero vertical coordinates produces the zero vector in
$\mathbb{R}^d$. -/
@[simp]
theorem euclideanSplitJoin_zero_zero :
    @euclideanSplitJoin d 0 0 = 0 := by
  ext i; simp only [euclideanSplitJoin_apply, PiLp.zero_apply]; split_ifs <;> rfl

/-- Coordinatewise additivity of `MeasureTheory.euclideanSplitJoin`. -/
theorem euclideanSplitJoin_add (a b : EuclideanSpace ℝ (Fin (d - 1))) (u v : ℝ) :
    @euclideanSplitJoin d (a + b) (u + v) =
      @euclideanSplitJoin d a u + @euclideanSplitJoin d b v := by
  ext i; simp only [euclideanSplitJoin_apply, PiLp.add_apply]; split_ifs <;> rfl

/-- Coordinatewise subtractivity of `MeasureTheory.euclideanSplitJoin`. -/
theorem euclideanSplitJoin_sub (a b : EuclideanSpace ℝ (Fin (d - 1))) (u v : ℝ) :
    @euclideanSplitJoin d (a - b) (u - v) =
      @euclideanSplitJoin d a u - @euclideanSplitJoin d b v := by
  ext i; simp only [euclideanSplitJoin_apply, PiLp.sub_apply]; split_ifs <;> rfl

/-- Scalar homogeneity of `MeasureTheory.euclideanSplitJoin`. -/
theorem euclideanSplitJoin_smul (c : ℝ) (a : EuclideanSpace ℝ (Fin (d - 1))) (u : ℝ) :
    @euclideanSplitJoin d (c • a) (c * u) = c • @euclideanSplitJoin d a u := by
  ext i; simp only [euclideanSplitJoin_apply, PiLp.smul_apply, smul_eq_mul]; split_ifs <;> rfl

/-- Euclidean inner product of two split-joined vectors for $d > 0$. -/
theorem inner_euclideanSplitJoin_of_pos (hd : 0 < d)
    (a b : EuclideanSpace ℝ (Fin (d - 1))) (u v : ℝ) :
    ⟪@euclideanSplitJoin d a u, @euclideanSplitJoin d b v⟫_ℝ = ⟪a, b⟫_ℝ + u * v := by
  have heq := (euclideanSplitEquiv hd).inner_map_map
    (@euclideanSplitJoin d a u) (@euclideanSplitJoin d b v)
  rw [← heq]
  simp only [euclideanSplitEquiv_def, WithLp.prod_inner_apply,
    tangentialCoord_euclideanSplitJoin, verticalCoord_euclideanSplitJoin hd,
    RCLike.inner_apply, conj_trivial]
  ring

private def tangentialCoordCLM (hd : 0 < d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
  ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (d - 1)))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin (d - 1)))).toContinuousLinearMap).comp
    (euclideanSplitEquiv hd).toContinuousLinearMap

private lemma tangentialCoord_eq_CLM (hd : 0 < d) :
    (@tangentialCoord d) = ⇑(tangentialCoordCLM hd) := by
  funext x; simp [tangentialCoordCLM]

private def verticalCoordCLM (hd : 0 < d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin (d - 1)))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin (d - 1)))).toContinuousLinearMap).comp
    (euclideanSplitEquiv hd).toContinuousLinearMap

private lemma verticalCoord_eq_CLM (hd : 0 < d) :
    (@verticalCoord d) = ⇑(verticalCoordCLM hd) := by
  funext x; simp [verticalCoordCLM]

private def splitJoinCLM (hd : 0 < d) :
    (EuclideanSpace ℝ (Fin (d - 1)) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (euclideanSplitEquiv hd).symm.toContinuousLinearMap.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin (d - 1)))).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (d - 1))) ℝ).prod
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (d - 1))) ℝ)))

private lemma splitJoinCLM_apply (hd : 0 < d) (p : EuclideanSpace ℝ (Fin (d - 1)) × ℝ) :
    splitJoinCLM hd p = @euclideanSplitJoin d p.1 p.2 := by
  simp [splitJoinCLM, euclideanSplitEquiv_symm_apply]

/-- Smoothness of `MeasureTheory.tangentialCoord` on $\mathbb{R}^d$ ($d > 0$). -/
theorem contDiff_tangentialCoord (hd : 0 < d) :
    ContDiff ℝ ∞ (@tangentialCoord d) := by
  rw [tangentialCoord_eq_CLM hd]; exact (tangentialCoordCLM hd).contDiff

/-- Smoothness of `MeasureTheory.verticalCoord` on $\mathbb{R}^d$ ($d > 0$). -/
theorem contDiff_verticalCoord (hd : 0 < d) :
    ContDiff ℝ ∞ (@verticalCoord d) := by
  rw [verticalCoord_eq_CLM hd]; exact (verticalCoordCLM hd).contDiff

/-- Smoothness of `(p.1, p.2) ↦ euclideanSplitJoin p.1 p.2` for $d > 0$. -/
theorem contDiff_euclideanSplitJoin_pair (hd : 0 < d) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (d - 1)) × ℝ ↦
      @euclideanSplitJoin d p.1 p.2) := by
  have hfn : (fun p : EuclideanSpace ℝ (Fin (d - 1)) × ℝ ↦ @euclideanSplitJoin d p.1 p.2) =
      ⇑(splitJoinCLM hd) := funext fun p ↦ (splitJoinCLM_apply hd p).symm
  rw [hfn]; exact (splitJoinCLM hd).contDiff

/-- Continuity of the forward coordinate map `BoundaryGraphChart.toCoord`. -/
theorem continuous_boundaryGraphChart_toCoord (C : BoundaryGraphChart d) :
    Continuous C.toCoord := by
  rw [BoundaryGraphChart.toCoord_def]
  exact C.rotation.continuous.comp (continuous_id.sub continuous_const)

/-- Openness of `MeasureTheory.boundaryCylinder` in $\mathbb{R}^d$ ($d > 0$). -/
theorem isOpen_boundaryCylinder (hd : 0 < d) (r₀ M : ℝ) :
    IsOpen (boundaryCylinder d r₀ M) := by
  rw [boundaryCylinder_def]
  exact (isOpen_lt (contDiff_tangentialCoord hd).continuous.norm continuous_const).inter
    (isOpen_lt (continuous_abs.comp (continuous_verticalCoord d)) continuous_const)

end SplitHelpers

/-! ### 2. Intrinsic Geometric Outward Unit Normal -/

section OutwardUnitNormalDefs

variable {d : ℕ}

/-- A vector $\nu \in \mathbb{R}^d$ is a geometric outward unit normal to $\Omega \subseteq
\mathbb{R}^d$ at $x \in \mathbb{R}^d$ if $\|\nu\| = 1$, the inward ray $x - t \nu$ lies in
$\Omega$ while the outward ray $x + t \nu$ lies outside $\overline{\Omega}$ for small $t > 0$,
and $\nu$ is first-order orthogonal to $\partial\Omega$ at $x$:
$\lim_{y \to x,\, y \in \partial\Omega \setminus \{x\}} \langle y - x, \nu \rangle / \|y - x\|
= 0$. -/
def IsOutwardUnitNormalAt (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ‖ν‖ = 1 ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε, x - t • ν ∈ Ω ∧ x + t • ν ∉ closure Ω) ∧
    Filter.Tendsto (fun y ↦ ⟪y - x, ν⟫_ℝ / ‖y - x‖)
      (nhdsWithin x (frontier Ω \ {x})) (nhds 0)

/-- Definitional unfolding of `IsOutwardUnitNormalAt`. -/
theorem isOutwardUnitNormalAt_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ν x : EuclideanSpace ℝ (Fin d)) :
    IsOutwardUnitNormalAt Ω ν x =
      (‖ν‖ = 1 ∧
        (∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε, x - t • ν ∈ Ω ∧ x + t • ν ∉ closure Ω) ∧
        Filter.Tendsto (fun y ↦ ⟪y - x, ν⟫_ℝ / ‖y - x‖)
          (nhdsWithin x (frontier Ω \ {x})) (nhds 0)) := by rfl

@[simp, grind =]
theorem isOutwardUnitNormalAt_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ν x : EuclideanSpace ℝ (Fin d)} :
    IsOutwardUnitNormalAt Ω ν x ↔
      ‖ν‖ = 1 ∧
        (∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε, x - t • ν ∈ Ω ∧ x + t • ν ∉ closure Ω) ∧
        Filter.Tendsto (fun y ↦ ⟪y - x, ν⟫_ℝ / ‖y - x‖)
          (nhdsWithin x (frontier Ω \ {x})) (nhds 0) := by rfl

/-- Every geometric outward unit normal has Euclidean norm $1$. -/
theorem IsOutwardUnitNormalAt.norm_eq_one {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ν x : EuclideanSpace ℝ (Fin d)} (h : IsOutwardUnitNormalAt Ω ν x) : ‖ν‖ = 1 := h.1

/-- Every point admitting a geometric outward unit normal to $\Omega$ belongs to $\partial\Omega$.
-/
theorem IsOutwardUnitNormalAt.mem_frontier {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ν x : EuclideanSpace ℝ (Fin d)} (h : IsOutwardUnitNormalAt Ω ν x) : x ∈ frontier Ω := by
  rcases isOutwardUnitNormalAt_iff.mp h with ⟨hν, ⟨ε, hε, hray⟩, -⟩
  refine ⟨Metric.mem_closure_iff.mpr fun r hr ↦ ?_, fun hint ↦ ?_⟩
  · let t : ℝ := min (ε / 2) (r / 2)
    have ht0 : 0 < t := lt_min (half_pos hε) (half_pos hr)
    have htε : t < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have htr : t < r := (min_le_right _ _).trans_lt (half_lt_self hr)
    refine ⟨x - t • ν, (hray t ⟨ht0, htε⟩).1, ?_⟩
    rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg ht0.le, hν, mul_one]
    exact htr
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    let t : ℝ := min (ε / 2) (r / 2)
    have ht0 : 0 < t := lt_min (half_pos hε) (half_pos hr)
    have htε : t < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have htr : t < r := (min_le_right _ _).trans_lt (half_lt_self hr)
    have hmem : x + t • ν ∈ ball x r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht0.le, hν, mul_one]
      exact htr
    exact (hray t ⟨ht0, htε⟩).2 (subset_closure (hball hmem))

/-- Canonical geometric outward unit normal field $\nu_\Omega : \mathbb{R}^d \to \mathbb{R}^d$,
equal to the unique geometric outward unit normal to $\Omega$ at $x$ whenever one exists uniquely,
and $0$ otherwise. -/
def domainOutwardUnitNormal (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical exact if h : ∃! ν, IsOutwardUnitNormalAt Ω ν x then Classical.choose h.exists else 0

/-- Definitional `dite` unfolding of `domainOutwardUnitNormal`. -/
theorem domainOutwardUnitNormal_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    domainOutwardUnitNormal Ω x =
      @dite (EuclideanSpace ℝ (Fin d)) (∃! ν, IsOutwardUnitNormalAt Ω ν x)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h.exists) (fun _ ↦ 0) := by rfl

/-- When a unique geometric outward unit normal exists at $x$,
`domainOutwardUnitNormal Ω x` satisfies `IsOutwardUnitNormalAt`. -/
theorem isOutwardUnitNormalAt_domainOutwardUnitNormal_of_existsUnique
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (h : ∃! ν, IsOutwardUnitNormalAt Ω ν x) :
    IsOutwardUnitNormalAt Ω (domainOutwardUnitNormal Ω x) x := by
  rw [domainOutwardUnitNormal_def]
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h.exists

/-- When $\nu$ is the unique geometric outward unit normal to $\Omega$ at $x$,
`domainOutwardUnitNormal Ω x = ν`. -/
theorem domainOutwardUnitNormal_eq_of_existsUnique {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {x ν : EuclideanSpace ℝ (Fin d)} (h : ∃! w, IsOutwardUnitNormalAt Ω w x)
    (hν : IsOutwardUnitNormalAt Ω ν x) :
    domainOutwardUnitNormal Ω x = ν :=
  h.unique (isOutwardUnitNormalAt_domainOutwardUnitNormal_of_existsUnique h) hν

/-- Outside $\partial\Omega$, no vector satisfies `IsOutwardUnitNormalAt`, so
`domainOutwardUnitNormal Ω x = 0`. -/
theorem domainOutwardUnitNormal_eq_zero_of_notMem_frontier {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ frontier Ω) :
    domainOutwardUnitNormal Ω x = 0 := by
  have hno : ¬ ∃! ν, IsOutwardUnitNormalAt Ω ν x := fun ⟨ν, hν, _⟩ ↦ hx hν.mem_frontier
  rw [domainOutwardUnitNormal_def]
  simp only [hno, ↓reduceDIte]

/-- At every point $x \in \mathbb{R}^d$, $\|\nu_\Omega(x)\| \le 1$. -/
theorem norm_domainOutwardUnitNormal_le_one (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖domainOutwardUnitNormal Ω x‖ ≤ 1 := by
  classical
  rw [domainOutwardUnitNormal_def]
  split_ifs with h
  · exact (Classical.choose_spec h.exists).norm_eq_one.le
  · simp

end OutwardUnitNormalDefs

/-! ### 3. Uniqueness, Formula, and $C^{k-1}$ Regularity in Boundary Graph Charts -/

section GraphChartNormal

variable {d k : ℕ} {γ r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

private def chartNormalVec (C : BoundaryGraphChart d)
    (y' : EuclideanSpace ℝ (Fin (d - 1))) : EuclideanSpace ℝ (Fin d) :=
  C.rotation.symm
    ((Real.sqrt (1 + ‖∇ C.profile y'‖ ^ 2))⁻¹ •
      @euclideanSplitJoin d (∇ C.profile y') (-1))

private lemma norm_chartNormalVec (hd0 : 0 < d) (C : BoundaryGraphChart d)
    (y' : EuclideanSpace ℝ (Fin (d - 1))) :
    ‖chartNormalVec C y'‖ = 1 := by
  dsimp only [chartNormalVec]
  rw [C.rotation.symm.norm_map, norm_smul]
  set S : ℝ := Real.sqrt (1 + ‖∇ C.profile y'‖ ^ 2)
  have hpos : 0 < 1 + ‖∇ C.profile y'‖ ^ 2 := by positivity
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hpos
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le)]
  have hnorm_join : ‖@euclideanSplitJoin d (∇ C.profile y') (-1)‖ = S := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hS_pos.le, norm_sq_euclideanSplitJoin hd0,
      Real.sq_sqrt hpos.le]
    ring
  rw [hnorm_join, inv_mul_cancel₀ hS_pos.ne']

private lemma eq_chartNormalVec_of_isOutwardUnitNormalAt (hd0 : 0 < d)
    {C : BoundaryGraphChart d} (hC : C.MatchesCylinder r₀ M Ω)
    (hψ : ContDiffOn ℝ 1 C.profile (ball 0 r₀))
    {y' : EuclideanSpace ℝ (Fin (d - 1))} (hy' : y' ∈ ball 0 r₀)
    (hvert : |C.profile y'| < (2 * M + 2) * r₀) {ν : EuclideanSpace ℝ (Fin d)}
    (hν : IsOutwardUnitNormalAt Ω ν
      (C.center + C.rotation.symm (@euclideanSplitJoin d y' (C.profile y')))) :
    ν = chartNormalVec C y' := by
  rcases isOutwardUnitNormalAt_iff.mp hν with ⟨hν_norm, ⟨ε, hε, hray⟩, horth⟩
  rcases BoundaryGraphChart.matchesCylinder_iff.mp hC with ⟨hC_Ω, hC_fr⟩
  set y : EuclideanSpace ℝ (Fin d) := @euclideanSplitJoin d y' (C.profile y')
  set x : EuclideanSpace ℝ (Fin d) := C.center + C.rotation.symm y
  set g : EuclideanSpace ℝ (Fin (d - 1)) := ∇ C.profile y'
  set S : ℝ := Real.sqrt (1 + ‖g‖ ^ 2)
  set s : ℝ := S⁻¹
  have h1g_pos : 0 < 1 + ‖g‖ ^ 2 := by positivity
  have hS_pos : 0 < S := Real.sqrt_pos.mpr h1g_pos
  have hs_pos : 0 < s := inv_pos.mpr hS_pos
  have hS_sq : S ^ 2 = 1 + ‖g‖ ^ 2 := Real.sq_sqrt h1g_pos.le
  have hto_x : C.toCoord x = y := by
    have hx_fr : x = C.fromCoord y := (C.fromCoord_apply y).symm
    rw [hx_fr, C.toCoord_fromCoord]
  have hy_cyl : y ∈ boundaryCylinder d r₀ M := by
    rw [mem_boundaryCylinder, tangentialCoord_euclideanSplitJoin,
      verticalCoord_euclideanSplitJoin hd0]
    exact ⟨by simpa [mem_ball_zero_iff] using hy', hvert⟩
  have hψ_at : ContDiffAt ℝ 1 C.profile y' := hψ.contDiffAt (isOpen_ball.mem_nhds hy')
  have hfd_at : HasFDerivAt C.profile (toDual ℝ _ g) y' :=
    hasGradientAt_iff_hasFDerivAt.mp (hψ_at.differentiableAt one_ne_zero).hasGradientAt
  set u : EuclideanSpace ℝ (Fin d) := C.rotation ν
  set u' : EuclideanSpace ℝ (Fin (d - 1)) := tangentialCoord u
  set u_d : ℝ := verticalCoord u
  have hu_norm : ‖u‖ = 1 := by rwa [C.rotation.norm_map]
  have hu_sq : ‖u'‖ ^ 2 + u_d ^ 2 = 1 := by
    have hsq := norm_sq_euclideanSplitJoin hd0 u' u_d
    rw [euclideanSplitJoin_tangentialCoord_verticalCoord, hu_norm, one_pow] at hsq
    exact hsq.symm
  have hu_tang : u' + u_d • g = 0 := by
    refine ext_inner_right ℝ fun v' ↦ ?_
    rw [inner_zero_left]
    by_cases hv0 : v' = 0
    · simp [hv0]
    · let γc : ℝ → EuclideanSpace ℝ (Fin d) := fun h ↦
        C.center + C.rotation.symm (@euclideanSplitJoin d (y' + h • v') (C.profile (y' + h • v')))
      have hcont_aff : Continuous (fun h : ℝ ↦ y' + h • v') :=
        continuous_const.add (continuous_id.smul continuous_const)
      have haff0 : y' + (0 : ℝ) • v' = y' := by simp
      have hmem_ball_ev : ∀ᶠ h : ℝ in 𝓝 0, y' + h • v' ∈ ball 0 r₀ :=
        hcont_aff.continuousAt.preimage_mem_nhds (by rw [haff0]; exact isOpen_ball.mem_nhds hy')
      have hcont_prof0 : ContinuousAt (fun h : ℝ ↦ C.profile (y' + h • v')) 0 :=
        ContinuousAt.comp_of_eq hfd_at.continuousAt hcont_aff.continuousAt haff0
      have hvert_ev : ∀ᶠ h : ℝ in 𝓝 0, |C.profile (y' + h • v')| < (2 * M + 2) * r₀ :=
        ((continuous_abs.continuousAt.comp hcont_prof0).tendsto).eventually
          (Iio_mem_nhds (by dsimp; rw [haff0]; exact hvert))
      have hcont_γ0 : ContinuousAt γc 0 := by
        have hfn : γc = fun h ↦ C.center + C.rotation.symm
            ((fun p : EuclideanSpace ℝ (Fin (d - 1)) × ℝ ↦ @euclideanSplitJoin d p.1 p.2)
              (y' + h • v', C.profile (y' + h • v'))) := funext fun _ ↦ rfl
        rw [hfn]
        exact continuousAt_const.add (C.rotation.symm.continuous.continuousAt.comp
          ((contDiff_euclideanSplitJoin_pair hd0).continuous.continuousAt.comp
            (hcont_aff.continuousAt.prodMk hcont_prof0)))
      have hγ0 : γc 0 = x := by simp [γc, x, y]
      have hγ_fr : ∀ᶠ h : ℝ in 𝓝[>] 0, γc h ∈ frontier Ω \ {x} := by
        filter_upwards [nhdsWithin_le_nhds (hmem_ball_ev.and hvert_ev), self_mem_nhdsWithin]
          with h ⟨hb_h, hv_h⟩ (hh_pos : 0 < h)
        refine ⟨?_, ?_⟩
        · have hcyl_h : @euclideanSplitJoin d (y' + h • v') (C.profile (y' + h • v')) ∈
              boundaryCylinder d r₀ M := by
            rw [mem_boundaryCylinder, tangentialCoord_euclideanSplitJoin,
              verticalCoord_euclideanSplitJoin hd0]
            exact ⟨by simpa [mem_ball_zero_iff] using hb_h, hv_h⟩
          have hm : @euclideanSplitJoin d (y' + h • v') (C.profile (y' + h • v')) ∈
              {w | w ∈ boundaryCylinder d r₀ M ∧ verticalCoord w = C.profile (tangentialCoord w)} :=
            ⟨hcyl_h, by simp [hd0]⟩
          rw [← hC_fr, mem_inter_iff, C.mem_image_toCoord, BoundaryGraphChart.fromCoord_apply] at hm
          exact hm.1
        · intro heq
          have hto_eq : C.toCoord (γc h) = C.toCoord x := congrArg C.toCoord heq
          rw [show γc h = C.fromCoord
            (@euclideanSplitJoin d (y' + h • v') (C.profile (y' + h • v'))) from
            (C.fromCoord_apply _).symm, C.toCoord_fromCoord, hto_x] at hto_eq
          have htang_eq := congrArg tangentialCoord hto_eq
          simp only [y, tangentialCoord_euclideanSplitJoin, add_eq_left, smul_eq_zero] at htang_eq
          exact htang_eq.elim hh_pos.ne' hv0
      have horth_h : Tendsto (fun h : ℝ ↦ ⟪γc h - x, ν⟫_ℝ / ‖γc h - x‖) (𝓝[>] 0) (𝓝 0) :=
        horth.comp (tendsto_nhdsWithin_iff.mpr
          ⟨hγ0 ▸ hcont_γ0.mono_left nhdsWithin_le_nhds, hγ_fr⟩)
      have hderiv_prof : HasDerivAt (fun h : ℝ ↦ C.profile (y' + h • v')) ⟪g, v'⟫_ℝ 0 := by
        have hl : HasDerivAt (fun h : ℝ ↦ y' + h • v') v' 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v').const_add y'
        refine (hfd_at.comp_hasDerivAt_of_eq (0 : ℝ) hl haff0.symm).congr_deriv ?_
        simp [toDual_apply_apply]
      have hsub_ne : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ hh ↦ (mem_Ioi.mp hh).ne'
      have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ * (C.profile (y' + h • v') - C.profile y'))
          (𝓝[>] 0) (𝓝 ⟪g, v'⟫_ℝ) := by
        simpa [slope_def_field, div_eq_inv_mul] using
          hderiv_prof.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 hsub_ne)
      set W : EuclideanSpace ℝ (Fin d) := @euclideanSplitJoin d v' ⟪g, v'⟫_ℝ
      have hdiff_rot : ∀ h : ℝ, 0 < h →
          h⁻¹ • C.rotation (γc h - x) =
            @euclideanSplitJoin d v' (h⁻¹ * (C.profile (y' + h • v') - C.profile y')) := by
        intro h hh
        have hsub : γc h - x = C.rotation.symm
            (@euclideanSplitJoin d (h • v') (C.profile (y' + h • v') - C.profile y')) := by
          simp only [γc, x, y, add_sub_add_left_eq_sub, ← map_sub,
            ← euclideanSplitJoin_sub, add_sub_cancel_left]
        rw [hsub, C.rotation.apply_symm_apply, ← euclideanSplitJoin_smul, inv_smul_smul₀ hh.ne']
      have htend_vec : Tendsto (fun h : ℝ ↦ h⁻¹ • C.rotation (γc h - x)) (𝓝[>] 0) (𝓝 W) :=
        ((contDiff_euclideanSplitJoin_pair hd0).continuous.continuousAt.tendsto.comp
          (tendsto_const_nhds.prodMk_nhds hslope)).congr'
          (eventually_mem_nhdsWithin.mono fun h hh ↦ (hdiff_rot h hh).symm)
      have htend_norm : Tendsto (fun h : ℝ ↦ h⁻¹ * ‖γc h - x‖) (𝓝[>] 0) (𝓝 ‖W‖) := by
        refine (continuous_norm.continuousAt.tendsto.comp htend_vec).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        rw [Function.comp_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le),
          C.rotation.norm_map]
      have htend_in1 : Tendsto (fun h : ℝ ↦ h⁻¹ * ⟪γc h - x, ν⟫_ℝ) (𝓝[>] 0)
          (𝓝 ⟪u' + u_d • g, v'⟫_ℝ) := by
        have hW_u : ⟪W, u⟫_ℝ = ⟪u' + u_d • g, v'⟫_ℝ := by
          have hu_join : u = @euclideanSplitJoin d u' u_d :=
            (euclideanSplitJoin_tangentialCoord_verticalCoord u).symm
          rw [hu_join, inner_euclideanSplitJoin_of_pos hd0, inner_add_left, real_inner_smul_left,
            real_inner_comm v' u']
          ring
        rw [← hW_u]
        refine ((htend_vec.inner tendsto_const_nhds) :
            Tendsto (fun h : ℝ ↦ ⟪h⁻¹ • C.rotation (γc h - x), u⟫_ℝ) _ _).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h _
        rw [real_inner_smul_left, C.rotation.inner_map_map]
      have htend_in2 : Tendsto (fun h : ℝ ↦ h⁻¹ * ⟪γc h - x, ν⟫_ℝ) (𝓝[>] 0) (𝓝 0) := by
        have hm0 : Tendsto (fun h : ℝ ↦ (⟪γc h - x, ν⟫_ℝ / ‖γc h - x‖) * (h⁻¹ * ‖γc h - x‖))
            (𝓝[>] 0) (𝓝 (0 * ‖W‖)) := horth_h.mul htend_norm
        rw [zero_mul] at hm0
        refine hm0.congr' ?_
        filter_upwards [hγ_fr] with h ⟨_, hne⟩
        have hn0 : ‖γc h - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
        field_simp
      exact tendsto_nhds_unique htend_in1 htend_in2
  have hu'_eq : u' = (-u_d) • g := eq_neg_of_add_eq_zero_left hu_tang |>.trans (neg_smul _ _).symm
  have hud_nonpos : u_d ≤ 0 := by
    have hto_ray : Continuous (fun t : ℝ ↦ C.toCoord (x - t • ν)) :=
      (continuous_boundaryGraphChart_toCoord C).comp
        (continuous_const.sub (continuous_id.smul continuous_const))
    have hcyl_ev : ∀ᶠ t : ℝ in 𝓝 0, C.toCoord (x - t • ν) ∈ boundaryCylinder d r₀ M :=
      hto_ray.continuousAt.preimage_mem_nhds
        (by rw [zero_smul, sub_zero, hto_x]
            exact (isOpen_boundaryCylinder hd0 r₀ M).mem_nhds hy_cyl)
    have hl : HasDerivAt (fun t : ℝ ↦ y' - t • u') (-u') 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u').const_sub y'
    have hderiv_in : HasDerivAt (fun t : ℝ ↦ C.profile (y' - t • u')) ⟪g, -u'⟫_ℝ 0 := by
      refine (hfd_at.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).congr_deriv ?_
      simp [toDual_apply_apply]
    have hsub_ne : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ ht ↦ (mem_Ioi.mp ht).ne'
    have hslope_in : Tendsto (fun t : ℝ ↦ t⁻¹ * (C.profile (y' - t • u') - C.profile y'))
        (𝓝[>] 0) (𝓝 ⟪g, -u'⟫_ℝ) := by
      simpa [slope_def_field, div_eq_inv_mul] using
        hderiv_in.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 hsub_ne)
    have hle_lim : ⟪g, -u'⟫_ℝ ≤ -u_d := by
      refine le_of_tendsto hslope_in ?_
      filter_upwards [nhdsWithin_le_nhds hcyl_ev, Ioo_mem_nhdsGT hε] with t htcyl htIoo
      have hmemΩ : C.toCoord (x - t • ν) ∈ C.toCoord '' Ω ∩ boundaryCylinder d r₀ M :=
        ⟨⟨x - t • ν, (hray t htIoo).1, rfl⟩, htcyl⟩
      rw [hC_Ω, mem_ofPred_eq] at hmemΩ
      have hcoord : C.toCoord (x - t • ν) = @euclideanSplitJoin d (y' - t • u')
          (C.profile y' - t * u_d) := by
        have hrot : C.toCoord (x - t • ν) = y - t • u := by
          simp only [BoundaryGraphChart.toCoord_apply, x]
          rw [show C.center + C.rotation.symm y - t • ν - C.center =
            C.rotation.symm y - t • ν by abel, map_sub, map_smul, C.rotation.apply_symm_apply]
        have hu_join : u = @euclideanSplitJoin d u' u_d :=
          (euclideanSplitJoin_tangentialCoord_verticalCoord u).symm
        rw [hrot, hu_join, ← euclideanSplitJoin_smul, ← euclideanSplitJoin_sub]
      have hlt := hmemΩ.2
      rw [hcoord, tangentialCoord_euclideanSplitJoin, verticalCoord_euclideanSplitJoin hd0] at hlt
      rw [inv_mul_le_iff₀ htIoo.1]
      linarith
    rw [hu'_eq, neg_smul, neg_neg, real_inner_smul_right, real_inner_self_eq_norm_sq] at hle_lim
    nlinarith [sq_nonneg ‖g‖]
  have hud_sq : u_d ^ 2 = s ^ 2 := by
    rw [hu'_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hu_sq
    have h1 : u_d ^ 2 * (1 + ‖g‖ ^ 2) = 1 := by linarith
    have hs2 : s ^ 2 * (1 + ‖g‖ ^ 2) = 1 := by
      dsimp [s]; rw [inv_pow, hS_sq, inv_mul_cancel₀ h1g_pos.ne']
    exact mul_right_cancel₀ h1g_pos.ne' (h1.trans hs2.symm)
  have hud_eq : u_d = -s := by
    have habs : |u_d| = s := by
      rw [← sq_eq_sq₀ (abs_nonneg _) hs_pos.le, sq_abs]; exact hud_sq
    rw [abs_of_nonpos hud_nonpos] at habs; linarith
  have hu_eq : u = s • @euclideanSplitJoin d g (-1) := by
    rw [← euclideanSplitJoin_tangentialCoord_verticalCoord u]
    change @euclideanSplitJoin d u' u_d = s • @euclideanSplitJoin d g (-1)
    rw [hu'_eq, hud_eq, neg_neg, ← euclideanSplitJoin_smul, mul_neg_one]
  exact (C.rotation.symm_apply_eq.mpr hu_eq.symm).symm

private lemma isOutwardUnitNormalAt_chartNormalVec (hd0 : 0 < d)
    {C : BoundaryGraphChart d} (hC : C.MatchesCylinder r₀ M Ω)
    (hψ : ContDiffOn ℝ 1 C.profile (ball 0 r₀))
    {y' : EuclideanSpace ℝ (Fin (d - 1))} (hy' : y' ∈ ball 0 r₀)
    (hvert : |C.profile y'| < (2 * M + 2) * r₀) :
    IsOutwardUnitNormalAt Ω (chartNormalVec C y')
      (C.center + C.rotation.symm (@euclideanSplitJoin d y' (C.profile y'))) := by
  rcases BoundaryGraphChart.matchesCylinder_iff.mp hC with ⟨hC_Ω, hC_fr⟩
  set y : EuclideanSpace ℝ (Fin d) := @euclideanSplitJoin d y' (C.profile y')
  set x : EuclideanSpace ℝ (Fin d) := C.center + C.rotation.symm y
  set g : EuclideanSpace ℝ (Fin (d - 1)) := ∇ C.profile y'
  set S : ℝ := Real.sqrt (1 + ‖g‖ ^ 2)
  set s : ℝ := S⁻¹
  set ν₀ : EuclideanSpace ℝ (Fin d) := chartNormalVec C y'
  set w₀ : EuclideanSpace ℝ (Fin d) := s • @euclideanSplitJoin d g (-1)
  have h1g_pos : 0 < 1 + ‖g‖ ^ 2 := by positivity
  have hS_pos : 0 < S := Real.sqrt_pos.mpr h1g_pos
  have hs_pos : 0 < s := inv_pos.mpr hS_pos
  have hS_sq : S ^ 2 = 1 + ‖g‖ ^ 2 := Real.sq_sqrt h1g_pos.le
  have hs_mul : s * (1 + ‖g‖ ^ 2) = S := by rw [← hS_sq]; dsimp [s]; field_simp
  have hrot_ν₀ : C.rotation ν₀ = w₀ := C.rotation.apply_symm_apply w₀
  have hto_x : C.toCoord x = y := by
    have hx_fr : x = C.fromCoord y := (C.fromCoord_apply y).symm
    rw [hx_fr, C.toCoord_fromCoord]
  have hy_cyl : y ∈ boundaryCylinder d r₀ M := by
    rw [mem_boundaryCylinder, tangentialCoord_euclideanSplitJoin,
      verticalCoord_euclideanSplitJoin hd0]
    exact ⟨by simpa [mem_ball_zero_iff] using hy', hvert⟩
  have hψ_at : ContDiffAt ℝ 1 C.profile y' := hψ.contDiffAt (isOpen_ball.mem_nhds hy')
  have hfd_at : HasFDerivAt C.profile (toDual ℝ _ g) y' :=
    hasGradientAt_iff_hasFDerivAt.mp (hψ_at.differentiableAt one_ne_zero).hasGradientAt
  rw [isOutwardUnitNormalAt_iff]
  refine ⟨norm_chartNormalVec hd0 C y', ?_, ?_⟩
  · have hto_in : Continuous (fun t : ℝ ↦ C.toCoord (x - t • ν₀)) :=
      (continuous_boundaryGraphChart_toCoord C).comp
        (continuous_const.sub (continuous_id.smul continuous_const))
    have hto_out : Continuous (fun t : ℝ ↦ C.toCoord (x + t • ν₀)) :=
      (continuous_boundaryGraphChart_toCoord C).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have hcyl_in : ∀ᶠ t : ℝ in 𝓝 0, C.toCoord (x - t • ν₀) ∈ boundaryCylinder d r₀ M :=
      hto_in.continuousAt.preimage_mem_nhds
        (by rw [zero_smul, sub_zero, hto_x]
            exact (isOpen_boundaryCylinder hd0 r₀ M).mem_nhds hy_cyl)
    have hcyl_out : ∀ᶠ t : ℝ in 𝓝 0, C.toCoord (x + t • ν₀) ∈ boundaryCylinder d r₀ M :=
      hto_out.continuousAt.preimage_mem_nhds
        (by rw [zero_smul, add_zero, hto_x]
            exact (isOpen_boundaryCylinder hd0 r₀ M).mem_nhds hy_cyl)
    have hsub_ne : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ ht ↦ (mem_Ioi.mp ht).ne'
    have hderiv_minus : HasDerivAt (fun t : ℝ ↦ (C.profile y' + t * s) -
        C.profile (y' - (t * s) • g)) S 0 := by
      have hl1 : HasDerivAt (fun t : ℝ ↦ C.profile y' + t * s) s 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const s).const_add (C.profile y')
      have hl2 : HasDerivAt (fun t : ℝ ↦ y' - (t * s) • g) (-(s • g)) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const s).smul_const g).const_sub y'
      have hl3 : HasDerivAt (fun t : ℝ ↦ C.profile (y' - (t * s) • g)) (-s * ‖g‖ ^ 2) 0 := by
        refine (hfd_at.comp_hasDerivAt_of_eq (0 : ℝ) hl2 (by simp)).congr_deriv ?_
        simp only [toDual_apply_apply, inner_neg_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        ring
      exact (hl1.sub hl3).congr_deriv (by linarith [hs_mul])
    have hderiv_plus : HasDerivAt (fun t : ℝ ↦ C.profile (y' + (t * s) • g) -
        (C.profile y' - t * s)) S 0 := by
      have hl1 : HasDerivAt (fun t : ℝ ↦ C.profile y' - t * s) (-s) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const s).const_sub (C.profile y')
      have hl2 : HasDerivAt (fun t : ℝ ↦ y' + (t * s) • g) (s • g) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const s).smul_const g).const_add y'
      have hl3 : HasDerivAt (fun t : ℝ ↦ C.profile (y' + (t * s) • g)) (s * ‖g‖ ^ 2) 0 := by
        refine (hfd_at.comp_hasDerivAt_of_eq (0 : ℝ) hl2 (by simp)).congr_deriv ?_
        simp only [toDual_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
      exact (hl3.sub hl1).congr_deriv (by linarith [hs_mul])
    have hslope_m : Tendsto (fun t : ℝ ↦ t⁻¹ *
        ((C.profile y' + t * s) - C.profile (y' - (t * s) • g))) (𝓝[>] 0) (𝓝 S) := by
      simpa [slope_def_field, div_eq_inv_mul] using
        hderiv_minus.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 hsub_ne)
    have hslope_p : Tendsto (fun t : ℝ ↦ t⁻¹ *
        (C.profile (y' + (t * s) • g) - (C.profile y' - t * s))) (𝓝[>] 0) (𝓝 S) := by
      simpa [slope_def_field, div_eq_inv_mul] using
        hderiv_plus.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 hsub_ne)
    have hev_ray : ∀ᶠ t : ℝ in 𝓝[>] 0, x - t • ν₀ ∈ Ω ∧ x + t • ν₀ ∉ closure Ω := by
      filter_upwards [nhdsWithin_le_nhds (hcyl_in.and hcyl_out),
        hslope_m.eventually (Ioi_mem_nhds hS_pos),
        hslope_p.eventually (Ioi_mem_nhds hS_pos), self_mem_nhdsWithin]
        with t ⟨hcin, hcout⟩ hsm hsp (ht_pos : 0 < t)
      have hpos_m : 0 < (C.profile y' + t * s) - C.profile (y' - (t * s) • g) :=
        pos_of_mul_pos_right (by nlinarith) (inv_nonneg.mpr ht_pos.le)
      have hpos_p : 0 < C.profile (y' + (t * s) • g) - (C.profile y' - t * s) :=
        pos_of_mul_pos_right (by nlinarith) (inv_nonneg.mpr ht_pos.le)
      have hcoord_in : C.toCoord (x - t • ν₀) =
          @euclideanSplitJoin d (y' - (t * s) • g) (C.profile y' + t * s) := by
        simp only [BoundaryGraphChart.toCoord_apply, x]
        rw [show C.center + C.rotation.symm y - t • ν₀ - C.center =
          C.rotation.symm y - t • ν₀ by abel, map_sub, map_smul, C.rotation.apply_symm_apply,
          hrot_ν₀]
        dsimp [w₀, y]
        rw [smul_smul, ← euclideanSplitJoin_smul, ← euclideanSplitJoin_sub]
        ring_nf
      have hcoord_out : C.toCoord (x + t • ν₀) =
          @euclideanSplitJoin d (y' + (t * s) • g) (C.profile y' - t * s) := by
        simp only [BoundaryGraphChart.toCoord_apply, x]
        rw [show C.center + C.rotation.symm y + t • ν₀ - C.center =
          C.rotation.symm y + t • ν₀ by abel, map_add, map_smul, C.rotation.apply_symm_apply,
          hrot_ν₀]
        dsimp [w₀, y]
        rw [smul_smul, ← euclideanSplitJoin_smul, ← euclideanSplitJoin_add]
        ring_nf
      refine ⟨?_, ?_⟩
      · have hm : C.toCoord (x - t • ν₀) ∈
            {v | v ∈ boundaryCylinder d r₀ M ∧ C.profile (tangentialCoord v) < verticalCoord v} :=
          ⟨hcin, by rw [hcoord_in, tangentialCoord_euclideanSplitJoin,
            verticalCoord_euclideanSplitJoin hd0]; linarith⟩
        rw [← hC_Ω, mem_inter_iff, C.mem_image_toCoord, C.fromCoord_toCoord] at hm
        exact hm.1
      · intro hcl
        set z₀ : EuclideanSpace ℝ (Fin d) := x + t • ν₀
        have hz₀_tang : tangentialCoord (C.toCoord z₀) ∈ ball 0 r₀ := by
          rw [mem_ball_zero_iff]; exact (mem_boundaryCylinder.mp hcout).1
        have hcont_z : ContinuousAt (fun z ↦
            C.profile (tangentialCoord (C.toCoord z)) - verticalCoord (C.toCoord z)) z₀ := by
          have hc1 : ContinuousAt (fun z ↦ tangentialCoord (C.toCoord z)) z₀ :=
            ((contDiff_tangentialCoord hd0).continuous.comp
              (continuous_boundaryGraphChart_toCoord C)).continuousAt
          have hc2 : ContinuousAt (fun z ↦ C.profile (tangentialCoord (C.toCoord z))) z₀ :=
            ContinuousAt.comp_of_eq (hψ.contDiffAt (isOpen_ball.mem_nhds hz₀_tang)).continuousAt
              hc1 rfl
          exact hc2.sub ((continuous_verticalCoord d).comp
            (continuous_boundaryGraphChart_toCoord C)).continuousAt
        have hz₀_val : 0 < C.profile (tangentialCoord (C.toCoord z₀)) -
            verticalCoord (C.toCoord z₀) := by
          rw [hcoord_out, tangentialCoord_euclideanSplitJoin, verticalCoord_euclideanSplitJoin hd0]
          exact hpos_p
        have hnhds_z : {z | C.toCoord z ∈ boundaryCylinder d r₀ M ∧
            0 < C.profile (tangentialCoord (C.toCoord z)) - verticalCoord (C.toCoord z)} ∈
            𝓝 z₀ :=
          Filter.inter_mem
            ((continuous_boundaryGraphChart_toCoord C).continuousAt.preimage_mem_nhds
              ((isOpen_boundaryCylinder hd0 r₀ M).mem_nhds hcout))
            (hcont_z.eventually (Ioi_mem_nhds hz₀_val))
        obtain ⟨z, ⟨hz_cyl, hz_lt⟩, hz_Ω⟩ := mem_closure_iff_nhds.mp hcl _ hnhds_z
        have hm : C.toCoord z ∈ C.toCoord '' Ω ∩ boundaryCylinder d r₀ M := ⟨⟨z, hz_Ω, rfl⟩, hz_cyl⟩
        rw [hC_Ω, mem_ofPred_eq] at hm
        linarith [hm.2]
    rcases mem_nhdsGT_iff_exists_Ioo_subset.mp hev_ray with ⟨ε, hε, hsub⟩
    exact ⟨ε, hε, fun t ht ↦ hsub ht⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hεs : 0 < ε / (2 * s) := div_pos hε (by positivity)
    have hlittle := hfd_at.isLittleO.bound hεs
    have hcyl_x : ∀ᶠ z in 𝓝 x, C.toCoord z ∈ boundaryCylinder d r₀ M :=
      (continuous_boundaryGraphChart_toCoord C).continuousAt.preimage_mem_nhds
        (by rw [hto_x]; exact (isOpen_boundaryCylinder hd0 r₀ M).mem_nhds hy_cyl)
    have htang_x : ContinuousAt (fun z ↦ tangentialCoord (C.toCoord z)) x :=
      ((contDiff_tangentialCoord hd0).continuous.comp
        (continuous_boundaryGraphChart_toCoord C)).continuousAt
    have hfy : tangentialCoord (C.toCoord x) = y' := by simp [hto_x, y]
    have hlo_x : ∀ᶠ z in 𝓝 x,
        ‖C.profile (tangentialCoord (C.toCoord z)) - C.profile y' -
          (toDual ℝ _ g) (tangentialCoord (C.toCoord z) - y')‖ ≤
          (ε / (2 * s)) * ‖tangentialCoord (C.toCoord z) - y'‖ :=
      (ContinuousAt.tendsto htang_x).eventually (by rw [hfy]; exact hlittle)
    filter_upwards [nhdsWithin_le_nhds (hcyl_x.and hlo_x), self_mem_nhdsWithin]
      with z ⟨hz_cyl, hz_lo⟩ ⟨hz_fr, _⟩
    have hm : C.toCoord z ∈ C.toCoord '' frontier Ω ∩ boundaryCylinder d r₀ M :=
      ⟨⟨z, hz_fr, rfl⟩, hz_cyl⟩
    rw [hC_fr, mem_ofPred_eq] at hm
    set z' : EuclideanSpace ℝ (Fin (d - 1)) := tangentialCoord (C.toCoord z)
    have hto_z : C.toCoord z = @euclideanSplitJoin d z' (C.profile z') := by
      rw [← hm.2]; exact (euclideanSplitJoin_tangentialCoord_verticalCoord _).symm
    have hrot_diff : C.rotation (z - x) =
        @euclideanSplitJoin d (z' - y') (C.profile z' - C.profile y') := by
      have h1 : C.rotation (z - x) = C.toCoord z - C.toCoord x := by
        simp only [BoundaryGraphChart.toCoord_apply, ← map_sub, sub_sub_sub_cancel_right]
      rw [h1, hto_z, hto_x, ← euclideanSplitJoin_sub]
    have hnorm_ge : ‖z' - y'‖ ≤ ‖z - x‖ := by
      rw [← C.rotation.norm_map (z - x), hrot_diff]
      simpa [tangentialCoord_euclideanSplitJoin] using
        norm_tangentialCoord_le (@euclideanSplitJoin d (z' - y') (C.profile z' - C.profile y'))
    have hinner_eq : ⟪z - x, ν₀⟫_ℝ = s * (⟪z' - y', g⟫_ℝ - (C.profile z' - C.profile y')) := by
      rw [← C.rotation.inner_map_map (z - x) ν₀, hrot_diff, hrot_ν₀]
      dsimp [w₀]
      rw [← euclideanSplitJoin_smul, inner_euclideanSplitJoin_of_pos hd0, real_inner_smul_right]
      ring
    have hbound_lo :
        |C.profile z' - C.profile y' - ⟪g, z' - y'⟫_ℝ| ≤ (ε / (2 * s)) * ‖z' - y'‖ := by
      simpa [Real.norm_eq_abs, toDual_apply_apply] using hz_lo
    have hbound_num : |⟪z - x, ν₀⟫_ℝ| ≤ (ε / 2) * ‖z - x‖ := by
      have habs_eq : |⟪z' - y', g⟫_ℝ - (C.profile z' - C.profile y')| =
          |C.profile z' - C.profile y' - ⟪g, z' - y'⟫_ℝ| := by
        rw [real_inner_comm (z' - y') g, abs_sub_comm]
      rw [hinner_eq, abs_mul, abs_of_pos hs_pos, habs_eq]
      calc s * |C.profile z' - C.profile y' - ⟪g, z' - y'⟫_ℝ|
          ≤ s * ((ε / (2 * s)) * ‖z' - y'‖) := mul_le_mul_of_nonneg_left hbound_lo hs_pos.le
        _ = (ε / 2) * ‖z' - y'‖ := by field_simp
        _ ≤ (ε / 2) * ‖z - x‖ := mul_le_mul_of_nonneg_left hnorm_ge (half_pos hε).le
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg (norm_nonneg _)]
    by_cases hzx : ‖z - x‖ = 0
    · simp [hzx, hε]
    · have hzx_pos : 0 < ‖z - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzx)
      rw [div_lt_iff₀ hzx_pos]
      nlinarith

/-- **Uniqueness and explicit formula in a local $C^1$ boundary graph chart.** If
`C.MatchesCylinder r₀ M Ω` ($d \ge 2$), `C.profile` is $C^1$ on $B(0, r_0)$,
and $y' \in B(0, r_0)$ satisfies $|\psi(y')| < (2M + 2) r_0$, then at the boundary point
$x = z_* + Q^{-1}(y', \psi(y'))$, a vector $\nu \in \mathbb{R}^d$ satisfies
`IsOutwardUnitNormalAt Ω ν x` if and only if
$\nu = Q^{-1}((1 + \|\nabla\psi(y')\|^2)^{-1/2}(\nabla\psi(y'), -1))$. -/
theorem isOutwardUnitNormalAt_boundaryGraphChart_iff (hd : 2 ≤ d)
    {C : BoundaryGraphChart d} (hC : C.MatchesCylinder r₀ M Ω)
    (hψ : ContDiffOn ℝ 1 C.profile (ball 0 r₀))
    {y' : EuclideanSpace ℝ (Fin (d - 1))} (hy' : y' ∈ ball 0 r₀)
    (hvert : |C.profile y'| < (2 * M + 2) * r₀) {ν : EuclideanSpace ℝ (Fin d)} :
    IsOutwardUnitNormalAt Ω ν
        (C.center + C.rotation.symm (@euclideanSplitJoin d y' (C.profile y'))) ↔
      ν = C.rotation.symm
        ((Real.sqrt (1 + ‖∇ C.profile y'‖ ^ 2))⁻¹ •
          @euclideanSplitJoin d (∇ C.profile y') (-1)) := by
  have hd0 : 0 < d := Nat.lt_of_lt_of_le zero_lt_two hd
  exact ⟨eq_chartNormalVec_of_isOutwardUnitNormalAt hd0 hC hψ hy' hvert,
    fun h ↦ h ▸ isOutwardUnitNormalAt_chartNormalVec hd0 hC hψ hy' hvert⟩

/-- **Explicit formula for `domainOutwardUnitNormal` in a local $C^1$ boundary graph chart.** -/
theorem domainOutwardUnitNormal_boundaryGraphChart (hd : 2 ≤ d)
    {C : BoundaryGraphChart d} (hC : C.MatchesCylinder r₀ M Ω)
    (hψ : ContDiffOn ℝ 1 C.profile (ball 0 r₀))
    {y' : EuclideanSpace ℝ (Fin (d - 1))} (hy' : y' ∈ ball 0 r₀)
    (hvert : |C.profile y'| < (2 * M + 2) * r₀) :
    domainOutwardUnitNormal Ω
        (C.center + C.rotation.symm (@euclideanSplitJoin d y' (C.profile y'))) =
      C.rotation.symm
        ((Real.sqrt (1 + ‖∇ C.profile y'‖ ^ 2))⁻¹ •
          @euclideanSplitJoin d (∇ C.profile y') (-1)) := by
  have hexu : ∃! ν, IsOutwardUnitNormalAt Ω ν
      (C.center + C.rotation.symm (@euclideanSplitJoin d y' (C.profile y'))) := by
    refine ⟨chartNormalVec C y', ?_, fun w hw ↦ ?_⟩
    · exact (isOutwardUnitNormalAt_boundaryGraphChart_iff hd hC hψ hy' hvert).mpr rfl
    · exact (isOutwardUnitNormalAt_boundaryGraphChart_iff hd hC hψ hy' hvert).mp hw
  exact domainOutwardUnitNormal_eq_of_existsUnique hexu
    ((isOutwardUnitNormalAt_boundaryGraphChart_iff hd hC hψ hy' hvert).mpr rfl)

/-- At every graph point of a local $C^1$ boundary graph chart inside its cylinder,
`domainOutwardUnitNormal Ω` satisfies `IsOutwardUnitNormalAt`. -/
theorem isOutwardUnitNormalAt_domainOutwardUnitNormal_boundaryGraphChart (hd : 2 ≤ d)
    {C : BoundaryGraphChart d} (hC : C.MatchesCylinder r₀ M Ω)
    (hψ : ContDiffOn ℝ 1 C.profile (ball 0 r₀))
    {y' : EuclideanSpace ℝ (Fin (d - 1))} (hy' : y' ∈ ball 0 r₀)
    (hvert : |C.profile y'| < (2 * M + 2) * r₀) :
    IsOutwardUnitNormalAt Ω
      (domainOutwardUnitNormal Ω
        (C.center + C.rotation.symm (@euclideanSplitJoin d y' (C.profile y'))))
      (C.center + C.rotation.symm (@euclideanSplitJoin d y' (C.profile y'))) := by
  rw [domainOutwardUnitNormal_boundaryGraphChart hd hC hψ hy' hvert]
  exact (isOutwardUnitNormalAt_boundaryGraphChart_iff hd hC hψ hy' hvert).mpr rfl

/-- **$C^{k-1}$ regularity of the parametrized outward unit normal.** If `C.profile` is $C^k$ on
$B(0, r_0)$ ($k \ge 1$), then $y' \mapsto \nu_\Omega(z_* + Q^{-1}(y', \psi(y')))$ is of class
$C^{k-1}$ on $\{y' \in B(0, r_0) : |\psi(y')| < (2M + 2) r_0\}$. -/
theorem contDiffOn_domainOutwardUnitNormal_boundaryGraphChart (hd : 2 ≤ d) (hk : 1 ≤ k)
    {C : BoundaryGraphChart d} (hC : C.MatchesCylinder r₀ M Ω)
    (hψ : ContDiffOn ℝ k C.profile (ball 0 r₀)) :
    ContDiffOn ℝ (k - 1 : ℕ)
      (fun y' ↦ domainOutwardUnitNormal Ω
        (C.center + C.rotation.symm (@euclideanSplitJoin d y' (C.profile y'))))
      {y' ∈ ball 0 r₀ | |C.profile y'| < (2 * M + 2) * r₀} := by
  have hd0 : 0 < d := Nat.lt_of_lt_of_le zero_lt_two hd
  have hcd_vec : ContDiffOn ℝ (k - 1 : ℕ) (chartNormalVec C) (ball 0 r₀) := by
    intro y' hy'
    have hψ_at : ContDiffAt ℝ k C.profile y' := hψ.contDiffAt (isOpen_ball.mem_nhds hy')
    have hk_le : ((k - 1 : ℕ) + 1 : WithTop ℕ∞) ≤ k := by exact_mod_cast (Nat.sub_add_cancel hk).le
    have hgrad_cd : ContDiffAt ℝ (k - 1 : ℕ) (∇ C.profile) y' := hψ_at.gradient_right hk_le
    have hrad : ContDiffAt ℝ (k - 1 : ℕ) (fun z ↦ 1 + ‖∇ C.profile z‖ ^ 2) y' :=
      contDiffAt_const.add (((contDiff_norm_sq ℝ).contDiffAt).comp y' hgrad_cd)
    have hpos : 1 + ‖∇ C.profile y'‖ ^ 2 ≠ 0 := by positivity
    have hinv_sqrt : ContDiffAt ℝ (k - 1 : ℕ)
        (fun z ↦ (Real.sqrt (1 + ‖∇ C.profile z‖ ^ 2))⁻¹) y' :=
      (hrad.sqrt hpos).inv (Real.sqrt_ne_zero'.mpr (by positivity))
    have hjoin : ContDiffAt ℝ (k - 1 : ℕ)
        (fun z ↦ @euclideanSplitJoin d (∇ C.profile z) (-1)) y' :=
      ((contDiff_euclideanSplitJoin_pair hd0).of_le (by simp)).contDiffAt.comp y'
        (hgrad_cd.prodMk contDiffAt_const)
    exact (C.rotation.symm.contDiff.contDiffAt.comp y' (hinv_sqrt.smul hjoin)).contDiffWithinAt
  have hψ1 : ContDiffOn ℝ 1 C.profile (ball 0 r₀) := hψ.of_le (by exact_mod_cast hk)
  refine (hcd_vec.mono fun y' hy' ↦ (mem_ofPred_eq.mp hy').1).congr fun y' hy' ↦ ?_
  rcases mem_ofPred_eq.mp hy' with ⟨hy'1, hy'2⟩
  exact domainOutwardUnitNormal_boundaryGraphChart hd hC hψ1 hy'1 hy'2

/-- On a bounded $C^{k,\gamma}$ domain $\Omega \subseteq \mathbb{R}^d$,
`domainOutwardUnitNormal Ω x` is a geometric outward unit normal at every $x \in \partial\Omega$. -/
theorem IsBoundedCkHolderDomain.isOutwardUnitNormalAt_domainOutwardUnitNormal
    (hΩ : IsBoundedCkHolderDomain k γ Ω) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier Ω) :
    IsOutwardUnitNormalAt Ω (domainOutwardUnitNormal Ω x) x := by
  rcases isBoundedCkHolderDomain_iff.mp hΩ.isBoundedCkHolderDomain_one_zero with
    ⟨hd, _, _, r₀, M, hck⟩
  rcases hasCkHolderBoundary_iff.mp hck with ⟨_, _, _, _, hr₀, hM, _, hcharts⟩
  obtain ⟨C, hcent, h0, hcd, _, _, hmatch⟩ := hcharts x hx
  have hx_eq : C.center + C.rotation.symm (@euclideanSplitJoin d 0 (C.profile 0)) = x := by
    rw [hcent, h0, euclideanSplitJoin_zero_zero, map_zero, add_zero]
  have h0_vert : |C.profile 0| < (2 * M + 2) * r₀ := by rw [h0, abs_zero]; positivity
  have hres := isOutwardUnitNormalAt_domainOutwardUnitNormal_boundaryGraphChart hd hmatch
    hcd.contDiffOn (mem_ball_self hr₀) h0_vert
  rwa [hx_eq] at hres

/-- On a bounded $C^{k,\gamma}$ domain $\Omega \subseteq \mathbb{R}^d$, $\|\nu_\Omega(x)\| = 1$ at
every $x \in \partial\Omega$. -/
theorem IsBoundedCkHolderDomain.norm_domainOutwardUnitNormal
    (hΩ : IsBoundedCkHolderDomain k γ Ω) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier Ω) :
    ‖domainOutwardUnitNormal Ω x‖ = 1 :=
  (hΩ.isOutwardUnitNormalAt_domainOutwardUnitNormal hx).norm_eq_one

/-- On a bounded $C^{k,\gamma}$ domain $\Omega \subseteq \mathbb{R}^d$,
`domainOutwardUnitNormal Ω` satisfies `IsBoundaryOutwardNormal`. -/
theorem IsBoundedCkHolderDomain.isBoundaryOutwardNormal_domainOutwardUnitNormal
    (hΩ : IsBoundedCkHolderDomain k γ Ω) :
    IsBoundaryOutwardNormal Ω (domainOutwardUnitNormal Ω) := by
  rw [isBoundaryOutwardNormal_iff]
  refine ⟨fun x hx ↦ hΩ.norm_domainOutwardUnitNormal hx, fun x hx ↦ ?_, fun x hx τ hτ ↦ ?_⟩
  · exact (isOutwardUnitNormalAt_iff.mp (hΩ.isOutwardUnitNormalAt_domainOutwardUnitNormal hx)).2.1
  · rcases isBoundedCkHolderDomain_iff.mp hΩ.isBoundedCkHolderDomain_one_zero with
      ⟨hd, _, _, r₀, M, hck⟩
    have hd0 : 0 < d := Nat.lt_of_lt_of_le zero_lt_two hd
    rcases hasCkHolderBoundary_iff.mp hck with ⟨_, _, _, _, hr₀, hM, _, hcharts⟩
    obtain ⟨C, hcent, h0, hcd, _, _, hmatch⟩ := hcharts x hx
    have hx_eq : C.center + C.rotation.symm (@euclideanSplitJoin d 0 (C.profile 0)) = x := by
      rw [hcent, h0, euclideanSplitJoin_zero_zero, map_zero, add_zero]
    have h0_vert : |C.profile 0| < (2 * M + 2) * r₀ := by rw [h0, abs_zero]; positivity
    have hν_eq : domainOutwardUnitNormal Ω x = chartNormalVec C 0 := by
      have h := domainOutwardUnitNormal_boundaryGraphChart hd hmatch hcd.contDiffOn
        (mem_ball_self hr₀) h0_vert
      rwa [hx_eq] at h
    let w : EuclideanSpace ℝ (Fin d) := C.rotation τ
    let v' : EuclideanSpace ℝ (Fin (d - 1)) := tangentialCoord w
    let g : EuclideanSpace ℝ (Fin (d - 1)) := ∇ C.profile 0
    have hw_vert : verticalCoord w = ⟪g, v'⟫_ℝ := by
      have h1 : ⟪w, (Real.sqrt (1 + ‖g‖ ^ 2))⁻¹ • @euclideanSplitJoin d g (-1)⟫_ℝ = 0 := by
        rw [hν_eq, chartNormalVec] at hτ
        rw [← C.rotation.symm.inner_map_map w
          ((Real.sqrt (1 + ‖g‖ ^ 2))⁻¹ • @euclideanSplitJoin d g (-1)),
          map_smul]
        simpa [w, g] using hτ
      rw [real_inner_smul_right, mul_eq_zero] at h1
      have h2 : ⟪w, @euclideanSplitJoin d g (-1)⟫_ℝ = 0 :=
        h1.resolve_left (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')
      rw [← euclideanSplitJoin_tangentialCoord_verticalCoord w,
        inner_euclideanSplitJoin_of_pos hd0] at h2
      rw [real_inner_comm]
      linarith
    have hfd_at : HasFDerivAt C.profile (toDual ℝ (EuclideanSpace ℝ (Fin (d - 1))) g) 0 :=
      hasGradientAt_iff_hasFDerivAt.mp (hcd.differentiable one_ne_zero 0).hasGradientAt
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦
      C.center + C.rotation.symm (@euclideanSplitJoin d (r • v') (C.profile (r • v')))
    have hγ0 : γ 0 = x := by simp [γ, hcent, h0]
    have hderiv_lin : HasDerivAt (fun r : ℝ ↦ r • v') v' 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v'
    have hderiv_prof : HasDerivAt (fun r : ℝ ↦ C.profile (r • v')) (verticalCoord w) 0 := by
      have hcomp := hfd_at.comp_hasDerivAt_of_eq (0 : ℝ) hderiv_lin (by simp)
      refine hcomp.congr_deriv ?_
      rw [toDual_apply_apply, hw_vert]
    have hderiv_join : HasDerivAt
        (fun r : ℝ ↦ @euclideanSplitJoin d (r • v') (C.profile (r • v'))) w 0 := by
      have hfn : (fun r : ℝ ↦ @euclideanSplitJoin d (r • v') (C.profile (r • v'))) =
          fun r ↦ splitJoinCLM hd0 (r • v', C.profile (r • v')) :=
        funext fun r ↦ (splitJoinCLM_apply hd0 (r • v', C.profile (r • v'))).symm
      rw [hfn]
      have hpair := ((splitJoinCLM hd0).hasFDerivAt.comp (0 : ℝ)
        (hderiv_lin.hasFDerivAt.prodMk hderiv_prof.hasFDerivAt)).hasDerivAt
      refine hpair.congr_deriv ?_
      simp [splitJoinCLM_apply hd0, v', euclideanSplitJoin_tangentialCoord_verticalCoord]
    have hγderiv : HasDerivAt γ τ 0 := by
      have hrot := C.rotation.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) hderiv_join
      simpa [γ, w] using hrot.const_add C.center
    have hC_fr := (BoundaryGraphChart.matchesCylinder_iff.mp hmatch).2
    have hcont_lin : Continuous (fun r : ℝ ↦ r • v') := continuous_id.smul continuous_const
    have hball_ev : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), r • v' ∈ ball 0 r₀ :=
      hcont_lin.continuousAt.preimage_mem_nhds
        (by simpa using isOpen_ball.mem_nhds (mem_ball_self hr₀))
    have hcont_prof : ContinuousAt (fun r : ℝ ↦ C.profile (r • v')) 0 :=
      ContinuousAt.comp_of_eq hfd_at.continuousAt hcont_lin.continuousAt (by simp)
    have hvert_ev : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), |C.profile (r • v')| < (2 * M + 2) * r₀ :=
      (continuous_abs.continuousAt.comp hcont_prof).tendsto.eventually
        (Iio_mem_nhds (by simpa using h0_vert))
    refine ⟨γ, hγ0, hγderiv, ?_⟩
    filter_upwards [hball_ev, hvert_ev] with r hr_ball hr_vert
    have hcyl : @euclideanSplitJoin d (r • v') (C.profile (r • v')) ∈ boundaryCylinder d r₀ M := by
      rw [mem_boundaryCylinder, tangentialCoord_euclideanSplitJoin,
        verticalCoord_euclideanSplitJoin hd0]
      exact ⟨by simpa [mem_ball_zero_iff] using hr_ball, hr_vert⟩
    have hm : @euclideanSplitJoin d (r • v') (C.profile (r • v')) ∈
        {z | z ∈ boundaryCylinder d r₀ M ∧ verticalCoord z = C.profile (tangentialCoord z)} :=
      ⟨hcyl, by simp [hd0]⟩
    rw [← hC_fr, mem_inter_iff, C.mem_image_toCoord, BoundaryGraphChart.fromCoord_apply] at hm
    exact hm.1

/-- On a bounded $C^{k,\gamma}$ domain $\Omega \subseteq \mathbb{R}^d$,
`domainOutwardUnitNormal Ω` is continuous along $\partial\Omega$. -/
theorem IsBoundedCkHolderDomain.continuousOn_domainOutwardUnitNormal
    (hΩ : IsBoundedCkHolderDomain k γ Ω) :
    ContinuousOn (domainOutwardUnitNormal Ω) (frontier Ω) := by
  rcases isBoundedCkHolderDomain_iff.mp hΩ.isBoundedCkHolderDomain_one_zero with
    ⟨hd, _, _, r₀, M, hck⟩
  have hd0 : 0 < d := Nat.lt_of_lt_of_le zero_lt_two hd
  rcases hasCkHolderBoundary_iff.mp hck with ⟨_, _, _, _, hr₀, hM, _, hcharts⟩
  intro x hx
  obtain ⟨C, hcent, hprof0, hcd, _, _, hmatch⟩ := hcharts x hx
  let g_ext : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ chartNormalVec C (tangentialCoord (C.toCoord z))
  have hg_cont : Continuous g_ext := by
    have hgrad_c : Continuous (∇ C.profile) := hcd.continuous_gradient one_ne_zero
    have hsq_c : Continuous (fun y' ↦ 1 + ‖∇ C.profile y'‖ ^ 2) :=
      continuous_const.add ((continuous_norm.pow 2).comp hgrad_c)
    have hrad_c : Continuous (fun y' ↦ (Real.sqrt (1 + ‖∇ C.profile y'‖ ^ 2))⁻¹) :=
      (Real.continuous_sqrt.comp hsq_c).inv₀ fun _ ↦ Real.sqrt_ne_zero'.mpr (by positivity)
    have hjoin_c : Continuous (fun y' ↦ @euclideanSplitJoin d (∇ C.profile y') (-1)) :=
      (contDiff_euclideanSplitJoin_pair hd0).continuous.comp (hgrad_c.prodMk continuous_const)
    have hvec_c : Continuous (chartNormalVec C) :=
      C.rotation.symm.continuous.comp (hrad_c.smul hjoin_c)
    exact hvec_c.comp ((contDiff_tangentialCoord hd0).continuous.comp
      (continuous_boundaryGraphChart_toCoord C))
  refine hg_cont.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
  · have hball_nhds : ball C.center r₀ ∈ 𝓝 x := hcent ▸ isOpen_ball.mem_nhds (mem_ball_self hr₀)
    filter_upwards [nhdsWithin_le_nhds hball_nhds, self_mem_nhdsWithin] with z hzb hzfr
    have hmem : z ∈ ball C.center r₀ ∩ frontier Ω := ⟨hzb, hzfr⟩
    rw [C.inter_ball_frontier_eq hmatch hr₀ hM.le, mem_ofPred_eq] at hmem
    have hcyl := C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le hzb
    rcases mem_boundaryCylinder.mp hcyl with ⟨htang, hvert⟩
    rw [hmem.2] at hvert
    have hz_eq : C.center + C.rotation.symm
        (@euclideanSplitJoin d (tangentialCoord (C.toCoord z))
          (C.profile (tangentialCoord (C.toCoord z)))) = z := by
      rw [← hmem.2, euclideanSplitJoin_tangentialCoord_verticalCoord,
        ← C.fromCoord_apply, C.fromCoord_toCoord]
    have hout := domainOutwardUnitNormal_boundaryGraphChart hd hmatch hcd.contDiffOn
      (by rwa [mem_ball_zero_iff]) hvert
    rw [hz_eq] at hout
    exact hout
  · have h0 : tangentialCoord (C.toCoord x) = 0 := by
      ext i; simp [BoundaryGraphChart.toCoord_apply, hcent, tangentialCoord_apply]
    have hx_eq : C.center + C.rotation.symm (@euclideanSplitJoin d 0 (C.profile 0)) = x := by
      rw [hcent, hprof0, euclideanSplitJoin_zero_zero, map_zero, add_zero]
    have h0_vert : |C.profile 0| < (2 * M + 2) * r₀ := by rw [hprof0, abs_zero]; positivity
    have hout := domainOutwardUnitNormal_boundaryGraphChart hd hmatch hcd.contDiffOn
      (mem_ball_self hr₀) h0_vert
    rw [hx_eq] at hout
    dsimp [g_ext]
    rw [h0]
    exact hout

end GraphChartNormal

end TauCeti.PDE

end
