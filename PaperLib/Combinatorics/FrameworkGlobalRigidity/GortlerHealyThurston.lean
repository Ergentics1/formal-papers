module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.GenericRigidity
public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralGraph
public import PaperLib.Meta.Megatheorem

import PaperLib.Combinatorics.FrameworkGlobalRigidity.ConnellySufficiency
import Mathlib.Analysis.InnerProductSpace.Adjoint
import PaperLib.Combinatorics.FrameworkGlobalRigidity.GhtStressRank
import PaperLib.Combinatorics.FrameworkGlobalRigidity.JacksonJordanInductive

/-!
# Gortler--Healy--Thurston Stress-Matrix Characterization and Jackson--Jordán Planar Global Rigidity

This module establishes (under standard Lean axioms) base-case witnesses and hypothesis-sharpness
counterexamples for
generic Euclidean framework global rigidity, declares the canonical `megatheorem` pillars of
Gortler--Healy--Thurston (2010), Connelly (2005), and Jackson--Jordán (2005), and derives their
standard `@[megatheorem_corollary]` consequences on canonical `SimpleGraph` and `EuclideanSpace`
carriers:

1. **Base-case (under standard Lean axioms) witnesses and non-vacuity
   (`\label{prop:fgr-ght-jj-witnesses}`)**:
   - Complete-graph base cases $K_V$ on $|V| \ge d + 2$ vertices in $\mathbb{R}^d$: global rigidity
     together with a positive-semidefinite equilibrium stress achieving maximal rank
     $\mathrm{rank}(\Omega(\omega)) + d + 1 = |V|$.
   - Planar $K_4$ positive witness (`isVertexConnected_three_top_fin_four`,
     `rigidityRank_two_top_fin_four`, `isRedundantlyRigidGraph_top_fin_four_two`,
     `isGloballyRigid_top_fin_four_and_char`).
   - Planar diamond $K_4 \setminus \{e\}$ negative witness
     (`not_isVertexConnected_three_planarDiamondGraph`, `rigidityRank_two_planarDiamondGraph`,
     `isRigidityIndep_two_planarDiamondGraph`,
     `not_isRedundantlyRigidGraph_planarDiamondGraph_two`,
     `not_isGloballyRigid_planarDiamondGraph_of_isGenericConfig`).
   - Nontrivial positive and negative non-vacuity witnesses for
     `SimpleGraph.IsRedundantlyRigidGraph` and generic `EuclideanGeometry.IsGloballyRigid`.
2. **Under standard Lean axioms, hypothesis-sharpness counterexamples
   (`\label{prop:fgr-ght-jj-witnesses}`)**:
   - Sharpness of genericity (`IsGenericConfig`) for both Gortler--Healy--Thurston and
     Jackson--Jordán via the collinear unit-step $4$-cycle `collinearStepConfig` ($p(k) = (k, 0)$):
     universally globally rigid yet every equilibrium stress has rank $0$ or $2$ (never $1$), and
     $C_4$ fails both $3$-vertex-connectivity and redundant $2$-rigidity.
   - Sharpness of the vertex-count bounds $|V| \ge d + 2$ and $|V| \ge 4$ via $K_2$ and $K_3$ in
     $\mathbb{R}^2$.
   - Sharpness of the dimension bound $d \ge 1$ via the edgeless $2$-vertex graph in $\mathbb{R}^0$.
   - Sharpness of $|V| \ge d + 2$ and `IsGenericConfig` in Connelly's sufficiency theorem via
     $\overline{K}_3$ in $\mathbb{R}^2$ (`sharpness_card_ge_add_two_connelly`) and the collinear
     triangle plus isolated vertex $K_3 \sqcup K_1$ in $\mathbb{R}^2$ with a full-rank PSD stress
     (`sharpness_generic_connelly`).
3. **Canonical megatheorem pillars and consequences (`\label{thm:fgr-ght-stress-necessity}`,
   `\label{thm:fgr-connelly-generic-sufficiency}`, `\label{cor:fgr-ght-consequences}`,
   `\label{thm:fgr-jackson-jordan-planar}`, `\label{cor:fgr-jackson-jordan-consequences}`,
   `\label{rem:fgr-megatheorem-architecture}`)**:
   - `EuclideanGeometry.gortlerHealyThurston_exists_stressMatrix_rank` and
     `EuclideanGeometry.connelly_isGloballyRigid_of_stressMatrix_rank`, yielding the exact
     Connelly--Gortler--Healy--Thurston characterization (additive rank, subtraction rank, and
     affine-kernel equality), nonzero equilibrium stress existence, and $\mathcal{R}_d$-dependence.
   - `EuclideanGeometry.jacksonJordan_isGloballyRigid_iff`, yielding raw rank-equation, redundant
     infinitesimal rigidity, no-bridge, $\mathcal{R}_2$-connectedness, all-cardinalities generic
     invariance, and Laman-graph obstruction corollaries.

## Main declarations

* `SimpleGraph`: `isVertexConnected_three_top_fin_four`, `rigidityRank_two_top_fin_four`,
  `isRedundantlyRigidGraph_top_fin_four_two`, `not_isRedundantlyRigidGraph_cycleGraph_four_two`,
  `not_isVertexConnected_three_top_fin_three`, `not_isRedundantlyRigidGraph_top_fin_three_two`,
  `exists_nontrivial_isRedundantlyRigidGraph`, `exists_nontrivial_not_isRedundantlyRigidGraph`.
* `EuclideanGeometry` (under standard Lean axioms):
  `isGloballyRigid_top_and_exists_stressMatrix_rank`,
  `isGloballyRigid_top_fin_four_and_char`, `not_isVertexConnected_three_planarDiamondGraph`,
  `rigidityRank_two_planarDiamondGraph`, `isRigidityIndep_two_planarDiamondGraph`,
  `not_isRedundantlyRigidGraph_planarDiamondGraph_two`,
  `not_isGloballyRigid_planarDiamondGraph_of_isGenericConfig`,
  `exists_nontrivial_isGloballyRigid_isGenericConfig`,
  `exists_nontrivial_not_isGloballyRigid_isGenericConfig`, `collinearStepConfig`,
  `not_isGenericConfig_collinearStepConfig`,
  `isGloballyRigidIn_cycleGraph_four_collinearStepConfig`,
  `isGloballyRigid_cycleGraph_four_collinearStepConfig`,
  `rank_stressMatrix_eq_zero_or_two_collinearStepConfig`,
  `rank_stressMatrix_ne_one_collinearStepConfig`,
  `sharpness_card_gt_two_ght`, `sharpness_card_ge_four_jacksonJordan`, `sharpness_dim_pos_ght`,
  `sharpness_card_ge_add_two_connelly`, `sharpness_generic_connelly`.
* `EuclideanGeometry` (megatheorems and corollaries):
  `gortlerHealyThurston_exists_stressMatrix_rank`,
  `connelly_isGloballyRigid_of_stressMatrix_rank`,
  `gortlerHealyThurston_exists_stressMatrix_rank_eq_sub`,
  `isGloballyRigid_iff_exists_stressMatrix_rank`,
  `isGloballyRigid_iff_exists_stressMatrix_rank_eq_sub`,
  `isGloballyRigid_iff_exists_ker_stressMatrix_eq_range_stressAffineEvalMap`,
  `gortlerHealyThurston_exists_ker_stressMatrix_eq_range_stressAffineEvalMap`,
  `gortlerHealyThurston_exists_nonzero_isEquilibriumStress`,
  `gortlerHealyThurston_not_isRigidityIndep`,
  `gortlerHealyThurston_rigidityRank_lt_card_edgeSet`,
  `not_isGloballyRigid_of_isRigidityIndep`,
  `jacksonJordan_isGloballyRigid_iff`, `jacksonJordan_isGloballyRigid_iff_raw`,
  `jacksonJordan_isGloballyRigid_iff_isRedundantlyRigid`,
  `jacksonJordan_isGloballyRigid_iff_not_isRigidityBridge`,
  `jacksonJordan_isGloballyRigid_of_isVertexConnected_of_isRigidityConnected`,
  `jacksonJordan_isGloballyRigid_iff_of_isGenericConfig`,
  `jacksonJordan_not_isGloballyRigid_of_isLamanGraph`.
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace Matrix

/-! ### Section 1: standard Lean axioms Graph-Level Witnesses -/

namespace SimpleGraph

section StandardAxiomsGraphWitnesses

private lemma natCard_edgeSet_deleteEdges_singleton_add_one {V : Type*} [Finite V]
    (G : SimpleGraph V) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    Nat.card (G.deleteEdges {e}).edgeSet + 1 = Nat.card G.edgeSet := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  have heq : (G.deleteEdges {e}).edgeFinset = G.edgeFinset.erase e := by
    ext x
    simp [edgeSet_deleteEdges, Finset.mem_erase, and_comm]
  rw [Nat.card_eq_fintype_card, card_edgeSet, heq,
    Finset.card_erase_add_one (G.mem_edgeFinset.mpr he), Nat.card_eq_fintype_card, card_edgeSet]

private lemma rigidityRank_two_eq_five_of_isInfinitesimallyRigid {G : SimpleGraph (Fin 4)}
    (h : EuclideanGeometry.IsInfinitesimallyRigid G EuclideanGeometry.unitSquareConfig) :
    G.rigidityRank 2 = 5 := by
  have hspan : affineSpan ℝ (Set.range EuclideanGeometry.unitSquareConfig) = ⊤ :=
    EuclideanGeometry.inGeneralPosition_unitSquareConfig.affineSpan_eq_top (by decide)
  have hfr := (EuclideanGeometry.isInfinitesimallyRigid_iff_finrank_range_eq G hspan).mp h
  have hle := finrank_range_asimowRothRigidityMap_le_rigidityRank G
    EuclideanGeometry.unitSquareConfig
  have hub := G.rigidityRank_add_choose_le (d := 2) (by decide)
  have hch : (2 + 1).choose 2 = 3 := by decide
  rw [Fintype.card_fin] at hfr hub
  rw [hch] at hub
  omega

private lemma not_isVertexConnected_three_of_adj_zero {G : SimpleGraph (Fin 4)}
    (hadj0 : ∀ j : Fin 4, G.Adj 0 j → j = 1 ∨ j = 3) : ¬ G.IsVertexConnected 3 := by
  rw [isVertexConnected_iff]
  rintro ⟨_, hsep⟩
  let s : Set (Fin 4) := {1, 3}
  have hs_lt : s.encard < 3 := by
    have hcard : s.encard ≤ 1 + 1 := by
      simpa [s] using Set.encard_insert_le ({3} : Set (Fin 4)) (1 : Fin 4)
    exact lt_of_le_of_lt hcard (by norm_num)
  have h0 : (0 : Fin 4) ∈ sᶜ := by simp [s]
  have h2 : (2 : Fin 4) ∈ sᶜ := by simp [s]
  obtain ⟨w⟩ := hsep hs_lt ⟨0, h0⟩ ⟨2, h2⟩
  cases w with
  | cons hadj _ =>
    rename_i v _
    rcases hadj0 v.1 hadj with hv | hv
    · exact v.2 (by simp [s, hv])
    · exact v.2 (by simp [s, hv])

/-- The complete graph $K_4$ on `Fin 4` is $3$-vertex-connected. -/
theorem isVertexConnected_three_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).IsVertexConnected 3 := by
  rw [isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; norm_num, fun s _ u v ↦ ?_⟩
  by_cases huv : u = v
  · exact huv ▸ .rfl
  · exact Adj.reachable (Subtype.coe_ne_coe.mpr huv)

/-- The complete graph $K_4$ on `Fin 4` has generic $2$-rigidity rank $5$. -/
theorem rigidityRank_two_top_fin_four : (⊤ : SimpleGraph (Fin 4)).rigidityRank 2 = 5 :=
  rigidityRank_two_eq_five_of_isInfinitesimallyRigid
    EuclideanGeometry.isRedundantlyRigid_top_unitSquareConfig.isInfinitesimallyRigid

/-- The complete graph $K_4$ on `Fin 4` is redundantly $2$-rigid. -/
theorem isRedundantlyRigidGraph_top_fin_four_two :
    (⊤ : SimpleGraph (Fin 4)).IsRedundantlyRigidGraph 2 := by
  rw [isRedundantlyRigidGraph_two_iff, Fintype.card_fin]
  refine ⟨by decide, by rw [rigidityRank_two_top_fin_four], fun e he ↦ ?_⟩
  rw [rigidityRank_two_eq_five_of_isInfinitesimallyRigid
    (EuclideanGeometry.isRedundantlyRigid_top_unitSquareConfig.deleteEdges_singleton he)]

/-- The $4$-cycle $C_4$ on `Fin 4` has only $4 < 5$ edges and is not redundantly $2$-rigid. -/
theorem not_isRedundantlyRigidGraph_cycleGraph_four_two :
    ¬ (cycleGraph 4).IsRedundantlyRigidGraph 2 := by
  intro h
  rw [isRedundantlyRigidGraph_two_iff, Fintype.card_fin] at h
  have hle := rigidityRank_le_card_edgeSet (cycleGraph 4) 2
  have hcard : Nat.card (cycleGraph 4).edgeSet = 4 := by
    rw [Nat.card_eq_fintype_card, card_edgeSet]
    decide
  omega

/-- The triangle $K_3$ on `Fin 3` is not $3$-vertex-connected (it has only $3 < 4$ vertices). -/
theorem not_isVertexConnected_three_top_fin_three :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsVertexConnected 3 := by
  rw [isVertexConnected_iff, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  rintro ⟨h, _⟩
  norm_num at h

/-- The triangle $K_3$ on `Fin 3` is not redundantly $2$-rigid (deleting an edge leaves $2 < 3$
edges). -/
theorem not_isRedundantlyRigidGraph_top_fin_three_two :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsRedundantlyRigidGraph 2 := by
  intro h
  rw [isRedundantlyRigidGraph_two_iff, Fintype.card_fin] at h
  have he : s((0 : Fin 3), 1) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet := by decide
  have hrk := h.2.2 s(0, 1) he
  have hle := rigidityRank_le_card_edgeSet ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s(0, 1)}) 2
  have hcard : Nat.card ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s(0, 1)}).edgeSet + 1 =
      Nat.card (⊤ : SimpleGraph (Fin 3)).edgeSet :=
    natCard_edgeSet_deleteEdges_singleton_add_one (⊤ : SimpleGraph (Fin 3)) he
  have htop : Nat.card (⊤ : SimpleGraph (Fin 3)).edgeSet = 3 := by
    rw [Nat.card_eq_fintype_card, card_edgeSet]
    decide
  omega

/-- Non-vacuity witness: there exists a finite nontrivial redundantly $2$-rigid simple graph. -/
theorem exists_nontrivial_isRedundantlyRigidGraph :
    ∃ (V : Type) (_ : Nontrivial V) (_ : Fintype V) (G : SimpleGraph V),
      G.IsRedundantlyRigidGraph 2 :=
  ⟨Fin 4, inferInstance, inferInstance, ⊤, isRedundantlyRigidGraph_top_fin_four_two⟩

/-- Non-tautology witness: there exists a finite nontrivial simple graph that is not redundantly
$2$-rigid. -/
theorem exists_nontrivial_not_isRedundantlyRigidGraph :
    ∃ (V : Type) (_ : Nontrivial V) (_ : Fintype V) (G : SimpleGraph V),
      ¬ G.IsRedundantlyRigidGraph 2 :=
  ⟨Fin 4, inferInstance, inferInstance, cycleGraph 4,
    not_isRedundantlyRigidGraph_cycleGraph_four_two⟩

end StandardAxiomsGraphWitnesses

end SimpleGraph

/-! ### Section 2: standard Lean axioms Framework Witnesses and Hypothesis-Sharpness
Counterexamples -/

namespace EuclideanGeometry

section StandardAxiomsBaseCaseWitnesses

/-- Unconditional (under standard Lean axioms) complete-graph base case for Gortler--Healy--Thurston
and Connelly:
for every $d \in \mathbb{N}$, every finite vertex set $V$ with $|V| \ge d + 2$, and every generic
configuration $p \colon V \to \mathbb{R}^d$, $(K_V, p)$ is globally rigid and admits a
positive-semidefinite equilibrium stress whose stress matrix has maximal rank $|V| - d - 1$. -/
theorem isGloballyRigid_top_and_exists_stressMatrix_rank {V : Type*} [Fintype V]
    [DecidableEq V] {d : ℕ} (hV : d + 2 ≤ Fintype.card V)
    {p : V → EuclideanSpace ℝ (Fin d)} (hp : IsGenericConfig p) :
    IsGloballyRigid (⊤ : SimpleGraph V) p ∧
      ∃ ω : V → V → ℝ, IsEquilibriumStress (⊤ : SimpleGraph V) p ω ∧
        (stressMatrix ω).PosSemidef ∧ (stressMatrix ω).rank + d + 1 = Fintype.card V :=
  ⟨isGloballyRigid_top p,
    exists_isEquilibriumStress_top_posSemidef_rank_stressMatrix (hp.affineSpan_eq_top (by omega))⟩

/-- Unconditional (under standard Lean axioms) planar $K_4$ positive witness: for every planar
configuration
$p \colon \mathrm{Fin}\,4 \to \mathbb{R}^2$, $(K_4, p)$ is globally rigid and $K_4$ is both
$3$-vertex-connected and redundantly $2$-rigid. -/
theorem isGloballyRigid_top_fin_four_and_char (p : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    IsGloballyRigid (⊤ : SimpleGraph (Fin 4)) p ∧
      (⊤ : SimpleGraph (Fin 4)).IsVertexConnected 3 ∧
      (⊤ : SimpleGraph (Fin 4)).IsRedundantlyRigidGraph 2 :=
  ⟨isGloballyRigid_top p, SimpleGraph.isVertexConnected_three_top_fin_four,
    SimpleGraph.isRedundantlyRigidGraph_top_fin_four_two⟩

/-- The planar diamond graph $G_{\mathrm{diam}} = K_4 \setminus \{\{0, 2\}\}$ is not
$3$-vertex-connected (deleting $\{1, 3\}$ disconnects $0$ from $2$). -/
theorem not_isVertexConnected_three_planarDiamondGraph :
    ¬ planarDiamondGraph.IsVertexConnected 3 :=
  SimpleGraph.not_isVertexConnected_three_of_adj_zero fun j hj ↦ by
    rw [planarDiamondGraph_adj] at hj
    fin_cases j <;> revert hj <;> decide

/-- The planar diamond graph $G_{\mathrm{diam}} = K_4 \setminus \{\{0, 2\}\}$ has generic
$2$-rigidity rank $5$. -/
theorem rigidityRank_two_planarDiamondGraph : planarDiamondGraph.rigidityRank 2 = 5 :=
  SimpleGraph.rigidityRank_two_eq_five_of_isInfinitesimallyRigid
    isInfinitesimallyRigid_planarDiamondGraph_unitSquareConfig

/-- The planar diamond graph $G_{\mathrm{diam}} = K_4 \setminus \{\{0, 2\}\}$ is
$\mathcal{R}_2$-independent ($r_2(G_{\mathrm{diam}}) = 5 = |E_{G_{\mathrm{diam}}}|$). -/
theorem isRigidityIndep_two_planarDiamondGraph : planarDiamondGraph.IsRigidityIndep 2 := by
  rw [SimpleGraph.isRigidityIndep_iff_rigidityRank_eq_card_edgeSet,
    rigidityRank_two_planarDiamondGraph, natCard_edgeSet_planarDiamondGraph]

/-- The planar diamond graph $G_{\mathrm{diam}} = K_4 \setminus \{\{0, 2\}\}$ is not redundantly
$2$-rigid (deleting any edge leaves $4 < 5$ edges). -/
theorem not_isRedundantlyRigidGraph_planarDiamondGraph_two :
    ¬ planarDiamondGraph.IsRedundantlyRigidGraph 2 := by
  intro h
  rw [SimpleGraph.isRedundantlyRigidGraph_two_iff, Fintype.card_fin] at h
  have he : s((0 : Fin 4), 1) ∈ planarDiamondGraph.edgeSet := by simp
  have hrk := h.2.2 s(0, 1) he
  have hle := (planarDiamondGraph.deleteEdges {s(0, 1)}).rigidityRank_le_card_edgeSet 2
  have hcard := SimpleGraph.natCard_edgeSet_deleteEdges_singleton_add_one planarDiamondGraph he
  rw [natCard_edgeSet_planarDiamondGraph] at hcard
  omega

/-- The planar diamond graph $G_{\mathrm{diam}} = K_4 \setminus \{\{0, 2\}\}$ is not globally rigid
at any generic planar configuration $p \colon \mathrm{Fin}\,4 \to \mathbb{R}^2$. -/
theorem not_isGloballyRigid_planarDiamondGraph_of_isGenericConfig
    {p : Fin 4 → EuclideanSpace ℝ (Fin 2)} (hp : IsGenericConfig p) :
    ¬ IsGloballyRigid planarDiamondGraph p :=
  fun hglob ↦ not_isVertexConnected_three_planarDiamondGraph <| by
    have h3 : (2 + 1 : ℕ∞) = 3 := by norm_num
    rw [← h3]
    exact hglob.isVertexConnected (by decide : 1 ≤ 2)
      (by decide : 2 + 2 ≤ Fintype.card (Fin 4)) hp.inGeneralPosition

/-- Non-vacuity witness: there exists a finite nontrivial globally rigid generic planar
framework. -/
theorem exists_nontrivial_isGloballyRigid_isGenericConfig :
    ∃ (V : Type) (_ : Nontrivial V) (_ : Fintype V) (G : SimpleGraph V)
      (p : V → EuclideanSpace ℝ (Fin 2)), IsGenericConfig p ∧ IsGloballyRigid G p := by
  obtain ⟨p, hp⟩ := exists_isGenericConfig (Fin 4) 2
  exact ⟨Fin 4, inferInstance, inferInstance, ⊤, p, hp, isGloballyRigid_top p⟩

/-- Non-tautology witness: there exists a finite nontrivial generic planar framework with nonempty
edge set that is not globally rigid. -/
theorem exists_nontrivial_not_isGloballyRigid_isGenericConfig :
    ∃ (V : Type) (_ : Nontrivial V) (_ : Fintype V) (G : SimpleGraph V)
      (p : V → EuclideanSpace ℝ (Fin 2)),
      G.edgeSet.Nonempty ∧ IsGenericConfig p ∧ ¬ IsGloballyRigid G p := by
  obtain ⟨p, hp⟩ := exists_isGenericConfig (Fin 4) 2
  exact ⟨Fin 4, inferInstance, inferInstance, planarDiamondGraph, p, ⟨s(0, 1), by simp⟩, hp,
    not_isGloballyRigid_planarDiamondGraph_of_isGenericConfig hp⟩

end StandardAxiomsBaseCaseWitnesses

section StandardAxiomsSharpnessCounterexamples

/-- The collinear unit-step planar configuration $p(k) = (k, 0)$ on `Fin 4` in $\mathbb{R}^2$. -/
noncomputable def collinearStepConfig : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  fun k ↦ !₂[(k.val : ℝ), 0]

/-- Definitional unfolding of `EuclideanGeometry.collinearStepConfig`. -/
theorem collinearStepConfig_def (k : Fin 4) :
    collinearStepConfig k = !₂[(k.val : ℝ), 0] := rfl

/-- The first coordinate of `collinearStepConfig k` is `(k.val : ℝ)`. -/
@[simp, grind =] theorem collinearStepConfig_apply_zero (k : Fin 4) :
    collinearStepConfig k 0 = (k.val : ℝ) := by
  simp [collinearStepConfig]

/-- The second coordinate of `collinearStepConfig k` vanishes. -/
@[simp, grind =] theorem collinearStepConfig_apply_one (k : Fin 4) :
    collinearStepConfig k 1 = 0 := by
  simp [collinearStepConfig]

private lemma norm_collinearStepConfig_sub (i j : Fin 4) :
    ‖collinearStepConfig i - collinearStepConfig j‖ = |(i.val : ℝ) - (j.val : ℝ)| := by
  have hsq : ‖collinearStepConfig i - collinearStepConfig j‖ ^ 2 =
      ((i.val : ℝ) - (j.val : ℝ)) ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]

/-- The collinear unit-step configuration is not generic (its coordinates are rational). -/
theorem not_isGenericConfig_collinearStepConfig : ¬ IsGenericConfig collinearStepConfig :=
  not_isGenericConfig_of_apply_eq_ratCast (i := 0) (k := 0) (q := 0) (by simp)

/-- The collinear unit-step $4$-cycle $(C_4, p)$ is universally globally rigid: every
$C_4$-equivalent configuration in any real inner product space $W$ is congruent to $p$. -/
theorem isGloballyRigidIn_cycleGraph_four_collinearStepConfig
    (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] :
    IsGloballyRigidIn W (SimpleGraph.cycleGraph 4) collinearStepConfig := by
  intro q hq
  let u₁ : W := q 1 - q 0
  let u₂ : W := q 2 - q 1
  let u₃ : W := q 3 - q 2
  have hu₁ : ‖u₁‖ = 1 := by
    have h := (hq (show (SimpleGraph.cycleGraph 4).Adj 1 0 by decide)).symm
    rw [norm_collinearStepConfig_sub] at h
    norm_num at h
    exact h
  have hu₂ : ‖u₂‖ = 1 := by
    have h := (hq (show (SimpleGraph.cycleGraph 4).Adj 2 1 by decide)).symm
    rw [norm_collinearStepConfig_sub] at h
    norm_num at h
    exact h
  have hu₃ : ‖u₃‖ = 1 := by
    have h := (hq (show (SimpleGraph.cycleGraph 4).Adj 3 2 by decide)).symm
    rw [norm_collinearStepConfig_sub] at h
    norm_num at h
    exact h
  have hsum_eq : u₁ + u₂ + u₃ = q 3 - q 0 := by simp only [u₁, u₂, u₃]; abel
  have hsum_norm : ‖u₁ + u₂ + u₃‖ = 3 := by
    rw [hsum_eq]
    have h := (hq (show (SimpleGraph.cycleGraph 4).Adj 3 0 by decide)).symm
    rw [norm_collinearStepConfig_sub] at h
    norm_num at h
    exact h
  have hexp : ‖u₁ + u₂ + u₃‖ ^ 2 = ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + ‖u₃‖ ^ 2 +
      2 * (⟪u₁, u₂⟫_ℝ + ⟪u₂, u₃⟫_ℝ + ⟪u₁, u₃⟫_ℝ) := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left]
    ring
  rw [hsum_norm, hu₁, hu₂, hu₃] at hexp
  have h12 : ⟪u₁, u₂⟫_ℝ ≤ 1 := by
    simpa [hu₁, hu₂] using real_inner_le_norm u₁ u₂
  have h23 : ⟪u₂, u₃⟫_ℝ ≤ 1 := by
    simpa [hu₂, hu₃] using real_inner_le_norm u₂ u₃
  have h13 : ⟪u₁, u₃⟫_ℝ ≤ 1 := by
    simpa [hu₁, hu₃] using real_inner_le_norm u₁ u₃
  have heq12 : ⟪u₁, u₂⟫_ℝ = 1 := by linarith
  have heq23 : ⟪u₂, u₃⟫_ℝ = 1 := by linarith
  have hu₁₂ : u₁ = u₂ := by
    have h0 : ‖u₁ - u₂‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hu₁, hu₂, heq12]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  have hu₂₃ : u₂ = u₃ := by
    have h0 : ‖u₂ - u₃‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hu₂, hu₃, heq23]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  have hqk : ∀ k : Fin 4, q k - q 0 = (k.val : ℝ) • u₁ := fun k ↦ by
    fin_cases k
    · simp
    · simp [u₁]
    · change q 2 - q 0 = ((2 : ℕ) : ℝ) • u₁
      have h2 : q 2 - q 0 = u₁ + u₂ := by simp only [u₁, u₂]; abel
      rw [h2, ← hu₁₂]; norm_num; module
    · change q 3 - q 0 = ((3 : ℕ) : ℝ) • u₁
      rw [← hsum_eq, ← hu₁₂, ← hu₂₃, ← hu₁₂]; norm_num; module
  intro i j
  rw [norm_collinearStepConfig_sub, show q i - q j = (q i - q 0) - (q j - q 0) by abel,
    hqk i, hqk j, ← sub_smul, norm_smul, Real.norm_eq_abs, hu₁, mul_one]

/-- Sharpness of genericity: the non-generic collinear unit-step $4$-cycle $(C_4, p)$ is globally
rigid in $\mathbb{R}^2$. -/
theorem isGloballyRigid_cycleGraph_four_collinearStepConfig :
    IsGloballyRigid (SimpleGraph.cycleGraph 4) collinearStepConfig :=
  (isGloballyRigidIn_cycleGraph_four_collinearStepConfig
    (EuclideanSpace ℝ (Fin 2))).isGloballyRigid

/-- Every equilibrium stress $\omega \in \mathcal{S}(C_4, p)$ on the collinear unit-step
configuration satisfies $\mathrm{rank}(\Omega(\omega)) \in \{0, 2\}$. -/
theorem rank_stressMatrix_eq_zero_or_two_collinearStepConfig {ω : Fin 4 → Fin 4 → ℝ}
    (hω : IsEquilibriumStress (SimpleGraph.cycleGraph 4) collinearStepConfig ω) :
    (stressMatrix ω).rank = 0 ∨ (stressMatrix ω).rank = 2 := by
  have hdiag : ∀ i : Fin 4, ω i i = 0 := hω.1.diag_eq_zero
  have h02 : ω 0 2 = 0 := hω.1.eq_zero_of_not_adj (by decide)
  have h20 : ω 2 0 = 0 := hω.1.eq_zero_of_not_adj (by decide)
  have h13 : ω 1 3 = 0 := hω.1.eq_zero_of_not_adj (by decide)
  have h31 : ω 3 1 = 0 := hω.1.eq_zero_of_not_adj (by decide)
  have h10 : ω 1 0 = ω 0 1 := hω.1.symm 1 0
  have h21 : ω 2 1 = ω 1 2 := hω.1.symm 2 1
  have h32 : ω 3 2 = ω 2 3 := hω.1.symm 3 2
  have h30 : ω 3 0 = ω 0 3 := hω.1.symm 3 0
  have hbal : ∀ i : Fin 4, ∑ j : Fin 4, ω i j * ((i.val : ℝ) - (j.val : ℝ)) = 0 := fun i ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hω.2 i)
    simpa [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      PiLp.sub_apply] using h
  have hb0 := hbal 0; have hb1 := hbal 1; have hb2 := hbal 2
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    hdiag, h02, h20, h13, h10, h21] at hb0 hb1 hb2
  norm_num at hb0 hb1 hb2
  let c : ℝ := -ω 0 3
  have hw03 : ω 0 3 = -c := by dsimp [c]; ring
  have hw01 : ω 0 1 = 3 * c := by linarith
  have hw12 : ω 1 2 = 3 * c := by linarith
  have hw23 : ω 2 3 = 3 * c := by linarith
  by_cases hc : c = 0
  · left
    have hω0 : ω = 0 := funext fun i ↦ funext fun j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hdiag, h02, h20, h13, h31, h10, h21,
          h32, h30, hw03, hw01, hw12, hw23, hc]
    rw [hω0, rank_stressMatrix_zero]
  · right
    let M : Matrix (Fin 4) (Fin 4) ℝ := stressMatrix ω
    have hM20 : M 2 0 = 0 := by simp [M, stressMatrix_apply_of_ne, h20]
    have hM30 : M 3 0 = c := by simp [M, stressMatrix_apply_of_ne, h30, hw03]
    have hM21 : M 2 1 = -(3 * c) := by simp [M, stressMatrix_apply_of_ne, h21, hw12]
    have hM31 : M 3 1 = 0 := by simp [M, stressMatrix_apply_of_ne, h31]
    let v : Fin 2 → LinearMap.range M.mulVecLin := fun k ↦
      match k with
      | 0 => ⟨M *ᵥ Pi.single 0 1, ⟨Pi.single 0 1, rfl⟩⟩
      | 1 => ⟨M *ᵥ Pi.single 1 1, ⟨Pi.single 1 1, rfl⟩⟩
    have hv_li : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      have hcoord : ∀ r : Fin 4, a 0 * M r 0 + a 1 * M r 1 = 0 := fun r ↦ by
        have hr := congrArg (fun x : LinearMap.range M.mulVecLin ↦ x.1 r) ha
        simpa [v, Fin.sum_univ_two, Matrix.mulVec_single, mul_comm] using hr
      have hr3 := hcoord 3
      have hr2 := hcoord 2
      rw [hM30, hM31, mul_zero, add_zero] at hr3
      rw [hM20, hM21, mul_zero, zero_add] at hr2
      have ha0 : a 0 = 0 := (mul_eq_zero.mp hr3).resolve_right hc
      have ha1 : a 1 = 0 := (mul_eq_zero.mp hr2).resolve_right fun h ↦ hc (by linarith)
      intro i
      fin_cases i
      · exact ha0
      · exact ha1
    have hge2 : 2 ≤ M.rank := by
      simpa [Matrix.rank, Fintype.card_fin] using hv_li.fintype_card_le_finrank
    let kvec : Fin 2 → LinearMap.ker M.mulVecLin := fun i ↦
      match i with
      | 0 => ⟨fun _ ↦ 1, range_stressAffineEvalMap_le_ker_stressMatrix hω ⟨(0, 1), by
          ext x; simp⟩⟩
      | 1 => ⟨fun x ↦ (x.val : ℝ), range_stressAffineEvalMap_le_ker_stressMatrix hω
          ⟨(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2), 0), by ext x; simp⟩⟩
    have hk_li : LinearIndependent ℝ kvec := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      have h0 := congrArg (fun x : LinearMap.ker M.mulVecLin ↦ x.1 0) ha
      have h1 := congrArg (fun x : LinearMap.ker M.mulVecLin ↦ x.1 1) ha
      simp only [kvec, Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, Fin.val_zero, Fin.val_one,
        Nat.cast_zero, Nat.cast_one, mul_one, mul_zero, add_zero] at h0 h1
      intro i
      fin_cases i
      · exact h0
      · change a 1 = 0; linarith
    have hker_ge2 : 2 ≤ Module.finrank ℝ (LinearMap.ker M.mulVecLin) := by
      simpa [Fintype.card_fin] using hk_li.fintype_card_le_finrank
    have hrn : M.rank + Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 4 := by
      simpa [Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
        LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    change M.rank = 2
    omega

/-- Sharpness of genericity in Gortler--Healy--Thurston: on the globally rigid collinear
unit-step $4$-cycle $(C_4, p)$, no equilibrium stress achieves maximal rank $4 - 2 - 1 = 1$. -/
theorem rank_stressMatrix_ne_one_collinearStepConfig
    (ω : Fin 4 → Fin 4 → ℝ)
    (hω : IsEquilibriumStress (SimpleGraph.cycleGraph 4) collinearStepConfig ω) :
    (stressMatrix ω).rank + 2 + 1 ≠ 4 := by
  rcases rank_stressMatrix_eq_zero_or_two_collinearStepConfig hω with h | h <;> omega

/-- Sharpness of $|V| \ge d + 2$ in Gortler--Healy--Thurston: on $K_2$ in $\mathbb{R}^2$
($|V| = 2 < 4$), every generic framework $(K_2, p)$ is globally rigid, yet its unique equilibrium
stress is $\omega = 0$ with $\mathrm{rank}(\Omega(\omega)) + 2 + 1 = 3 \ne 2$. -/
theorem sharpness_card_gt_two_ght {p : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    (hp : IsGenericConfig p) :
    IsGloballyRigid (⊤ : SimpleGraph (Fin 2)) p ∧
      ∀ ω : Fin 2 → Fin 2 → ℝ, IsEquilibriumStress (⊤ : SimpleGraph (Fin 2)) p ω →
        ω = 0 ∧ (stressMatrix ω).rank + 2 + 1 ≠ Fintype.card (Fin 2) := by
  refine ⟨isGloballyRigid_top p, fun ω hω ↦ ?_⟩
  have hω0 : ω = 0 := (isEquilibriumStress_iff_eq_zero_of_card_le hp (by decide)).mp hω
  refine ⟨hω0, ?_⟩
  rw [hω0, rank_stressMatrix_zero, Fintype.card_fin]
  decide

/-- Sharpness of $|V| \ge 4$ in Jackson--Jordán (and of $|V| \ge d + 2$ in nonzero-stress
existence): on $K_3$ in $\mathbb{R}^2$, every generic framework $(K_3, p)$ is globally rigid, yet
its only equilibrium stress is $\omega = 0$ and $K_3$ fails both $3$-vertex-connectivity and
redundant $2$-rigidity. -/
theorem sharpness_card_ge_four_jacksonJordan {p : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hp : IsGenericConfig p) :
    IsGloballyRigid (⊤ : SimpleGraph (Fin 3)) p ∧
      (∀ ω : Fin 3 → Fin 3 → ℝ, IsEquilibriumStress (⊤ : SimpleGraph (Fin 3)) p ω → ω = 0) ∧
      ¬ (⊤ : SimpleGraph (Fin 3)).IsVertexConnected 3 ∧
      ¬ (⊤ : SimpleGraph (Fin 3)).IsRedundantlyRigidGraph 2 :=
  ⟨isGloballyRigid_top p,
    fun _ hω ↦ (isEquilibriumStress_iff_eq_zero_of_card_le hp (by decide)).mp hω,
    SimpleGraph.not_isVertexConnected_three_top_fin_three,
    SimpleGraph.not_isRedundantlyRigidGraph_top_fin_three_two⟩

/-- Sharpness of $1 \le d$ in Gortler--Healy--Thurston: in dimension $d = 0$, the edgeless graph
$\overline{K}_2$ on `Fin 2` satisfies $0 + 2 \le |\mathrm{Fin}\,2|$, its unique configuration
$p = 0$ is generic and globally rigid, yet every equilibrium stress $\omega$ vanishes and satisfies
$\mathrm{rank}(\Omega(\omega)) + 0 + 1 = 1 \ne 2$. -/
theorem sharpness_dim_pos_ght :
    let p : Fin 2 → EuclideanSpace ℝ (Fin 0) := 0
    0 + 2 ≤ Fintype.card (Fin 2) ∧ IsGenericConfig p ∧
      IsGloballyRigid (⊥ : SimpleGraph (Fin 2)) p ∧
      ∀ ω : Fin 2 → Fin 2 → ℝ, IsEquilibriumStress (⊥ : SimpleGraph (Fin 2)) p ω →
        (stressMatrix ω).rank + 0 + 1 ≠ Fintype.card (Fin 2) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · rw [isGenericConfig_iff, algebraicIndependent_iff]
    intro P hP
    have hPC : P = MvPolynomial.C (P.coeff 0) := by
      have heq := (MvPolynomial.isEmptyAlgEquiv ℚ (Fin 2 × Fin 0)).symm_apply_apply P
      simpa using heq.symm
    rw [hPC, MvPolynomial.aeval_C] at hP
    have h0 : P.coeff 0 = 0 := by simpa using hP
    rw [hPC, h0, map_zero]
  · intro q _ i j
    rw [Subsingleton.elim (q i) (0 : EuclideanSpace ℝ (Fin 0)),
      Subsingleton.elim (q j) (0 : EuclideanSpace ℝ (Fin 0))]
    simp
  · intro ω hω
    have hω0 : ω = 0 := funext₂ fun i j ↦ hω.1.eq_zero_of_not_adj (by simp)
    rw [hω0, rank_stressMatrix_zero, Fintype.card_fin]
    decide

/-- Sharpness of $|V| \ge d + 2$ in Connelly's sufficiency theorem: on the edgeless graph
$\overline{K}_3$ in $\mathbb{R}^2$ ($|V| = 3 < 4$), at any generic configuration $p$, the zero
stress $\omega = 0$ satisfies $\mathrm{rank}(\Omega(0)) + 2 + 1 = 3 = |V|$, yet
$(\overline{K}_3, p)$ is not globally rigid in $\mathbb{R}^2$. -/
theorem sharpness_card_ge_add_two_connelly {p : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hp : IsGenericConfig p) :
    1 ≤ 2 ∧ IsGenericConfig p ∧
      IsEquilibriumStress (⊥ : SimpleGraph (Fin 3)) p 0 ∧
      (stressMatrix (0 : Fin 3 → Fin 3 → ℝ)).rank + 2 + 1 = Fintype.card (Fin 3) ∧
      ¬ IsGloballyRigid (⊥ : SimpleGraph (Fin 3)) p := by
  refine ⟨by decide, hp, isEquilibriumStress_zero _ _,
    by rw [rank_stressMatrix_zero, Fintype.card_fin], fun hglob ↦ ?_⟩
  have htop : (⊥ : SimpleGraph (Fin 3)) = ⊤ :=
    (isGloballyRigid_iff_eq_top_of_card_le hp (by decide)).mp hglob
  have hadj : (⊥ : SimpleGraph (Fin 3)).Adj 0 1 := by rw [htop]; decide
  exact hadj

/-- Sharpness of `IsGenericConfig` in Connelly's sufficiency theorem: on the graph
$G = K_3 \sqcup K_1$ on `Fin 4` in $\mathbb{R}^2$, placing the triangle collinearly at
$(0, 0), (1, 0), (2, 0)$ and the isolated vertex at $(0, 1)$ gives a non-generic configuration with
full affine span $\mathbb{R}^2$ admitting a positive-semidefinite equilibrium stress $\omega$ of
maximal rank $\mathrm{rank}(\Omega(\omega)) + 2 + 1 = 4$, yet $(G, p)$ is not globally rigid. -/
theorem sharpness_generic_connelly :
    ∃ (G : SimpleGraph (Fin 4)) (p : Fin 4 → EuclideanSpace ℝ (Fin 2)) (ω : Fin 4 → Fin 4 → ℝ),
      1 ≤ 2 ∧ 2 + 2 ≤ Fintype.card (Fin 4) ∧
      affineSpan ℝ (Set.range p) = ⊤ ∧ ¬ IsGenericConfig p ∧
      IsEquilibriumStress G p ω ∧ (stressMatrix ω).PosSemidef ∧
      (stressMatrix ω).rank + 2 + 1 = Fintype.card (Fin 4) ∧
      ¬ IsGloballyRigid G p := by
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun i j ↦ i ≠ j ∧ i ≠ 3 ∧ j ≠ 3
      symm := ⟨fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h3, h2⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let p : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    match i with
    | 0 => WithLp.toLp 2 ![0, 0]
    | 1 => WithLp.toLp 2 ![1, 0]
    | 2 => WithLp.toLp 2 ![2, 0]
    | 3 => WithLp.toLp 2 ![0, 1]
  let ω : Fin 4 → Fin 4 → ℝ := fun i j ↦
    match i, j with
    | 0, 1 => 2
    | 1, 0 => 2
    | 1, 2 => 2
    | 2, 1 => 2
    | 0, 2 => -1
    | 2, 0 => -1
    | _, _ => 0
  let v : Fin 4 → ℝ := ![1, -2, 1, 0]
  have hmul : ∀ x : Fin 4 → ℝ, (stressMatrix ω).mulVec x = (dotProduct v x) • v := by
    intro x
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, stressMatrix_def, ω, v] <;> ring
  have hspan : affineSpan ℝ (Set.range p) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hp0 : p 0 ∈ affineSpan ℝ (Set.range p) := subset_affineSpan ℝ _ ⟨0, rfl⟩
    have hp1 : p 1 ∈ affineSpan ℝ (Set.range p) := subset_affineSpan ℝ _ ⟨1, rfl⟩
    have hp3 : p 3 ∈ affineSpan ℝ (Set.range p) := subset_affineSpan ℝ _ ⟨3, rfl⟩
    have hdir1 : p 1 -ᵥ p 0 ∈ (affineSpan ℝ (Set.range p)).direction :=
      AffineSubspace.vsub_mem_direction hp1 hp0
    have hdir3 : p 3 -ᵥ p 0 ∈ (affineSpan ℝ (Set.range p)).direction :=
      AffineSubspace.vsub_mem_direction hp3 hp0
    have hx : x = (x 0 • (p 1 -ᵥ p 0) + x 1 • (p 3 -ᵥ p 0)) +ᵥ p 0 := by
      ext k; fin_cases k <;> simp [p]
    rw [hx]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.add_mem _ (Submodule.smul_mem _ _ hdir1) (Submodule.smul_mem _ _ hdir3)) hp0
  have hnotgen : ¬ IsGenericConfig p :=
    not_isGenericConfig_of_apply_eq_ratCast (i := (0 : Fin 4)) (k := (0 : Fin 2)) (q := 0)
      (by simp [p])
  have hstress : IsEquilibriumStress G p ω := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> rfl
    · intro i j hnot
      fin_cases i <;> fin_cases j <;> simp [G, ω] at hnot ⊢
    · intro i
      fin_cases i <;>
        (ext k; fin_cases k <;> simp [Fin.sum_univ_four, ω, p]) <;> norm_num
  have hpsd : (stressMatrix ω).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [stressMatrix_def, ω]
    · rw [hmul, dotProduct_smul, smul_eq_mul, star_trivial, dotProduct_comm x v]
      exact mul_self_nonneg (dotProduct v x)
  have hrank : (stressMatrix ω).rank = 1 := by
    have hle : (stressMatrix ω).rank ≤ 1 := by
      have hsub : LinearMap.range (Matrix.mulVecLin (stressMatrix ω)) ≤ Submodule.span ℝ {v} := by
        rintro _ ⟨x, rfl⟩
        change (stressMatrix ω).mulVec x ∈ Submodule.span ℝ {v}
        rw [hmul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      exact (Submodule.finrank_mono hsub).trans (by
        simpa using finrank_span_le_card ({v} : Set (Fin 4 → ℝ)))
    have hne : (stressMatrix ω).rank ≠ 0 := by
      intro h0
      have hbot : LinearMap.range (Matrix.mulVecLin (stressMatrix ω)) = ⊥ :=
        Submodule.finrank_eq_zero.mp h0
      have hmem : (stressMatrix ω).mulVec (Pi.single 0 1) ∈
          LinearMap.range (Matrix.mulVecLin (stressMatrix ω)) := ⟨Pi.single 0 1, rfl⟩
      rw [hbot, Submodule.mem_bot, hmul] at hmem
      have hval := congrArg (fun f : Fin 4 → ℝ ↦ f 0) hmem
      simp [dotProduct, Fin.sum_univ_four, v] at hval
    omega
  have hnotglob : ¬ IsGloballyRigid G p := by
    intro hglob
    let q : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦
      if i = 3 then WithLp.toLp 2 ![0, 2] else p i
    have heq : AreFrameworkEquivalent G p q := by
      intro i j hij
      simp [q, hij.2.1, hij.2.2]
    have hcong := hglob q heq 3 0
    have hp30 : ‖p 3 - p 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, p]
    have hq30 : ‖q 3 - q 0‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, q, p]; norm_num
    have hsq : ‖p 3 - p 0‖ ^ 2 = ‖q 3 - q 0‖ ^ 2 := congrArg (· ^ 2) hcong
    linarith
  exact ⟨G, p, ω, by decide, by decide, hspan, hnotgen, hstress, hpsd, by rw [hrank]; decide,
    hnotglob⟩

end StandardAxiomsSharpnessCounterexamples

/-! ### Section 3: Gortler--Healy--Thurston and Connelly Pillars and Corollaries -/

section GortlerHealyThurstonAndConnelly

/-- **Gortler--Healy--Thurston generic stress-matrix necessity theorem**
(Gortler--Healy--Thurston, *Amer. J. Math.* 132(4) (2010), Theorem 1.14): for $d \ge 1$,
$|V| \ge d + 2$, and a generic configuration $p \colon V \to \mathbb{R}^d$, if $(G, p)$ is globally
rigid in $\mathbb{R}^d$, then there exists an equilibrium stress $\omega \in \mathcal{S}(G, p)$
whose stress matrix achieves maximal rank $\mathrm{rank}(\Omega(\omega)) + d + 1 = |V|$. -/
theorem gortlerHealyThurston_exists_stressMatrix_rank {V : Type*} [Fintype V]
    [DecidableEq V] {d : ℕ} {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hd : 1 ≤ d) (hV : d + 2 ≤ Fintype.card V) (hp : IsGenericConfig p)
    (hglob : IsGloballyRigid G p) :
    ∃ ω : V → V → ℝ, IsEquilibriumStress G p ω ∧
      (stressMatrix ω).rank + d + 1 = Fintype.card V :=
  gortlerHealyThurston_exists_stressMatrix_rank_aux hd hV hp hglob

/-- **Connelly's generic stress-matrix sufficiency theorem**
(Connelly, *Discrete Comput. Geom.* 33(4) (2005), Theorem 1.1): for $d \ge 1$, $|V| \ge d + 2$,
and a generic configuration $p \colon V \to \mathbb{R}^d$, if there exists an equilibrium stress
$\omega \in \mathcal{S}(G, p)$ whose stress matrix satisfies
$\mathrm{rank}(\Omega(\omega)) + d + 1 = |V|$, then $(G, p)$ is globally rigid in $\mathbb{R}^d$. -/
theorem connelly_isGloballyRigid_of_stressMatrix_rank {V : Type*} [Fintype V]
    [DecidableEq V] {d : ℕ} {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hd : 1 ≤ d) (hV : d + 2 ≤ Fintype.card V) (hp : IsGenericConfig p)
    {ω : V → V → ℝ} (hω : IsEquilibriumStress G p ω)
    (hrank : (stressMatrix ω).rank + d + 1 = Fintype.card V) :
    IsGloballyRigid G p := by
  classical
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hdeg : ∀ v : V, d + 1 ≤ G.degree v :=
    minDegree_ge_of_stressMatrix_rank hV hp hω hrank
  have hdir : HasRigidEdgeDirections G p :=
    hasRigidEdgeDirections_of_minDegree_ge hd hdeg hp
  have hspan : affineSpan ℝ (Set.range p) = ⊤ := hp.affineSpan_eq_top (by omega)
  have hker_eq := ker_stressMatrix_eq_range_stressAffineEvalMap hspan hω (by omega)
  intro q hpq
  have hωq : IsEquilibriumStress G q ω :=
    isEquilibriumStress_of_areFrameworkEquivalent_of_isGenericConfig hp hpq hω
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hq_aff : ∀ r : Fin d, ∃ φ : (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) × ℝ,
      stressAffineEvalMap p φ = fun i : V ↦ q i r := fun r ↦ by
    let proj_r : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := (innerSL ℝ (b r)).toLinearMap
    have hker : stressMatrix ω *ᵥ (proj_r ∘ q) = 0 :=
      hωq.isFrameworkStress.isEquilibriumStress_iff_dual_mulVec_eq_zero.mp hωq proj_r
    have hmem : (fun i : V ↦ q i r) ∈ LinearMap.ker (Matrix.mulVecLin (stressMatrix ω)) := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      have hproj : (proj_r ∘ q) = fun i : V ↦ q i r := by
        ext i
        simp [proj_r, b, PiLp.inner_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
      rw [← hproj]
      exact hker
    rwa [hker_eq] at hmem
  choose φ hφ using hq_aff
  let M : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    ∑ r : Fin d, LinearMap.smulRight (φ r).1 (b r)
  let t : EuclideanSpace ℝ (Fin d) := ∑ r : Fin d, (φ r).2 • b r
  have hqM : ∀ i : V, q i = M (p i) + t := fun i ↦ by
    have hqi : q i = ∑ r : Fin d, q i r • b r := by simpa [b] using (b.sum_repr (q i)).symm
    rw [hqi, LinearMap.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr_i := congr_fun (hφ r) i
    rw [stressAffineEvalMap_apply] at hr_i
    rw [LinearMap.smulRight_apply, ← add_smul, hr_i]
  let S : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.adjoint M ∘ₗ M - LinearMap.id
  have hS_eq : ∀ x y : EuclideanSpace ℝ (Fin d), ⟪x, S y⟫_ℝ = ⟪M x, M y⟫_ℝ - ⟪x, y⟫_ℝ :=
    fun x y ↦ by
      simp only [S, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
        inner_sub_right, LinearMap.adjoint_inner_right]
  have hS_symm : S.IsSymmetric := fun x y ↦ by
    rw [real_inner_comm y (S x), hS_eq y x, hS_eq x y, real_inner_comm (M x) (M y),
      real_inner_comm x y]
  have hdiff : ∀ i j : V, ⟪p i - p j, S (p i - p j)⟫_ℝ =
      ‖q i - q j‖ ^ 2 - ‖p i - p j‖ ^ 2 := fun i j ↦ by
    have hqsub : q i - q j = M (p i - p j) := by
      rw [hqM i, hqM j, add_sub_add_right_eq_sub, ← map_sub]
    rw [hS_eq, ← hqsub, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hadj : ∀ ⦃i j : V⦄, G.Adj i j → ⟪p i - p j, S (p i - p j)⟫_ℝ = 0 := fun i j hij ↦ by
    rw [hdiff i j, hpq hij, sub_self]
  have hall := hdir S hS_symm hadj
  exact areFrameworkCongruent_iff_norm_sub_sq_eq.mpr fun i j ↦ by linarith [hall i j, hdiff i j]

/-- Subtraction form $\mathrm{rank}(\Omega(\omega)) = |V| - d - 1$ of Gortler--Healy--Thurston
stress-matrix necessity. -/
theorem gortlerHealyThurston_exists_stressMatrix_rank_eq_sub {V : Type*} [Fintype V]
    [DecidableEq V] {d : ℕ} {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hd : 1 ≤ d) (hV : d + 2 ≤ Fintype.card V) (hp : IsGenericConfig p)
    (hglob : IsGloballyRigid G p) :
    ∃ ω : V → V → ℝ, IsEquilibriumStress G p ω ∧
      (stressMatrix ω).rank = Fintype.card V - d - 1 := by
  obtain ⟨ω, hω, hrank⟩ := gortlerHealyThurston_exists_stressMatrix_rank hd hV hp hglob
  exact ⟨ω, hω, by omega⟩

/-- Full Connelly--Gortler--Healy--Thurston characterization (additive rank form): for $d \ge 1$,
$|V| \ge d + 2$, and generic $p \colon V \to \mathbb{R}^d$, $(G, p)$ is globally rigid iff there
exists an equilibrium stress $\omega$ with $\mathrm{rank}(\Omega(\omega)) + d + 1 = |V|$. -/
@[megatheorem_corollary]
theorem isGloballyRigid_iff_exists_stressMatrix_rank {V : Type*} [Fintype V]
    [DecidableEq V] {d : ℕ} {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hd : 1 ≤ d) (hV : d + 2 ≤ Fintype.card V) (hp : IsGenericConfig p) :
    IsGloballyRigid G p ↔
      ∃ ω : V → V → ℝ, IsEquilibriumStress G p ω ∧
        (stressMatrix ω).rank + d + 1 = Fintype.card V :=
  ⟨gortlerHealyThurston_exists_stressMatrix_rank hd hV hp,
    fun ⟨_, hω, hrank⟩ ↦ connelly_isGloballyRigid_of_stressMatrix_rank hd hV hp hω hrank⟩

/-- Full Connelly--Gortler--Healy--Thurston characterization (subtraction rank form). -/
@[megatheorem_corollary]
theorem isGloballyRigid_iff_exists_stressMatrix_rank_eq_sub {V : Type*} [Fintype V]
    [DecidableEq V] {d : ℕ} {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hd : 1 ≤ d) (hV : d + 2 ≤ Fintype.card V) (hp : IsGenericConfig p) :
    IsGloballyRigid G p ↔
      ∃ ω : V → V → ℝ, IsEquilibriumStress G p ω ∧
        (stressMatrix ω).rank = Fintype.card V - d - 1 := by
  rw [isGloballyRigid_iff_exists_stressMatrix_rank hd hV hp]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ by omega

/-- Full Connelly--Gortler--Healy--Thurston kernel characterization: for $d \ge 1$,
$|V| \ge d + 2$, and generic $p \colon V \to \mathbb{R}^d$, $(G, p)$ is globally rigid iff there
exists an equilibrium stress $\omega$ with $\ker(\Omega(\omega)) = \mathrm{im}(A_p)$. -/
@[megatheorem_corollary]
theorem isGloballyRigid_iff_exists_ker_stressMatrix_eq_range_stressAffineEvalMap {V : Type*}
    [Fintype V] [DecidableEq V] {d : ℕ} {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hd : 1 ≤ d) (hV : d + 2 ≤ Fintype.card V) (hp : IsGenericConfig p) :
    IsGloballyRigid G p ↔
      ∃ ω : V → V → ℝ, IsEquilibriumStress G p ω ∧
        LinearMap.ker (Matrix.mulVecLin (stressMatrix ω)) =
          LinearMap.range (stressAffineEvalMap p) := by
  have hspan : affineSpan ℝ (Set.range p) = ⊤ := hp.affineSpan_eq_top (by omega)
  rw [isGloballyRigid_iff_exists_stressMatrix_rank hd hV hp]
  refine exists_congr fun ω ↦ and_congr_right fun hω ↦ ⟨fun hrank ↦ ?_, fun hker ↦ ?_⟩
  · exact ker_stressMatrix_eq_range_stressAffineEvalMap hspan hω (by omega)
  · have hrn : (stressMatrix ω).rank +
        Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (stressMatrix ω))) = Fintype.card V := by
      simpa [Matrix.rank, Module.finrank_fintype_fun_eq_card] using
        LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (stressMatrix ω))
    rw [hker, finrank_range_stressAffineEvalMap_of_affineSpan_eq_top hspan] at hrn
    omega

/-- Every globally rigid generic framework $(G, p)$ in $\mathbb{R}^d$ ($d \ge 1$, $|V| \ge d + 2$)
admits an equilibrium stress whose stress-matrix kernel equals $\mathrm{im}(A_p)$. -/
theorem gortlerHealyThurston_exists_ker_stressMatrix_eq_range_stressAffineEvalMap {V : Type*}
    [Fintype V] [DecidableEq V] {d : ℕ} {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hd : 1 ≤ d) (hV : d + 2 ≤ Fintype.card V) (hp : IsGenericConfig p)
    (hglob : IsGloballyRigid G p) :
    ∃ ω : V → V → ℝ, IsEquilibriumStress G p ω ∧
      LinearMap.ker (Matrix.mulVecLin (stressMatrix ω)) =
        LinearMap.range (stressAffineEvalMap p) := by
  obtain ⟨ω, hω, hrank⟩ := gortlerHealyThurston_exists_stressMatrix_rank hd hV hp hglob
  exact ⟨ω, hω, ker_stressMatrix_eq_range_stressAffineEvalMap
    (hp.affineSpan_eq_top (by omega)) hω (by omega)⟩

/-- Every globally rigid generic framework $(G, p)$ in $\mathbb{R}^d$ ($d \ge 1$, $|V| \ge d + 2$)
admits a nonzero equilibrium stress. -/
theorem gortlerHealyThurston_exists_nonzero_isEquilibriumStress {V : Type*} [Fintype V]
    {d : ℕ} {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hd : 1 ≤ d) (hV : d + 2 ≤ Fintype.card V) (hp : IsGenericConfig p)
    (hglob : IsGloballyRigid G p) :
    ∃ ω : V → V → ℝ, IsEquilibriumStress G p ω ∧ ω ≠ 0 := by
  classical
  obtain ⟨ω, hω, hrank⟩ := gortlerHealyThurston_exists_stressMatrix_rank hd hV hp hglob
  refine ⟨ω, hω, fun h0 ↦ ?_⟩
  rw [h0, rank_stressMatrix_zero] at hrank
  omega

/-- Every globally rigid generic framework $(G, p)$ in $\mathbb{R}^d$ ($d \ge 1$, $|V| \ge d + 2$)
has an $\mathcal{R}_d$-dependent underlying graph. -/
theorem gortlerHealyThurston_not_isRigidityIndep {V : Type*} [Fintype V]
    {d : ℕ} {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hd : 1 ≤ d) (hV : d + 2 ≤ Fintype.card V) (hp : IsGenericConfig p)
    (hglob : IsGloballyRigid G p) : ¬ G.IsRigidityIndep d := by
  obtain ⟨ω, hω, hne⟩ := gortlerHealyThurston_exists_nonzero_isEquilibriumStress hd hV hp hglob
  rw [G.isRigidityIndep_iff_forall_isEquilibriumStress_eq_zero hp]
  exact fun h ↦ hne (h ω hω)

/-- Every globally rigid generic framework $(G, p)$ in $\mathbb{R}^d$ ($d \ge 1$, $|V| \ge d + 2$)
satisfies strict rank deficiency $r_d(G) < |E_G|$. -/
theorem gortlerHealyThurston_rigidityRank_lt_card_edgeSet {V : Type*} [Fintype V]
    {d : ℕ} {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hd : 1 ≤ d) (hV : d + 2 ≤ Fintype.card V) (hp : IsGenericConfig p)
    (hglob : IsGloballyRigid G p) : G.rigidityRank d < Nat.card G.edgeSet := by
  have hle := G.rigidityRank_le_card_edgeSet d
  have hne : G.rigidityRank d ≠ Nat.card G.edgeSet :=
    mt (G.isRigidityIndep_iff_rigidityRank_eq_card_edgeSet d).mpr
      (gortlerHealyThurston_not_isRigidityIndep hd hV hp hglob)
  omega

/-- Contrapositive for $\mathcal{R}_d$-independent graphs: no $\mathcal{R}_d$-independent graph on
$|V| \ge d + 2$ vertices ($d \ge 1$) is generically globally rigid in $\mathbb{R}^d$. -/
theorem not_isGloballyRigid_of_isRigidityIndep {V : Type*} [Fintype V]
    {d : ℕ} {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hd : 1 ≤ d) (hV : d + 2 ≤ Fintype.card V) (hp : IsGenericConfig p)
    (hind : G.IsRigidityIndep d) : ¬ IsGloballyRigid G p :=
  fun hglob ↦ gortlerHealyThurston_not_isRigidityIndep hd hV hp hglob hind

end GortlerHealyThurstonAndConnelly

/-! ### Section 4: Jackson--Jordán Planar Characterization and Corollaries -/

section JacksonJordanPlanar

/-- **Jackson--Jordán planar generic global rigidity characterization**
(Jackson--Jordán, *J. Combin. Theory Ser. B* 94(1) (2005), Theorem 6.2): for a finite simple graph
$G$ on $|V| \ge 4$ vertices and a generic planar configuration $p \colon V \to \mathbb{R}^2$,
$(G, p)$ is globally rigid in $\mathbb{R}^2$ if and only if $G$ is $3$-vertex-connected and
redundantly $2$-rigid. -/
theorem jacksonJordan_isGloballyRigid_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    (hV : 4 ≤ Fintype.card V) (hp : IsGenericConfig p) :
    IsGloballyRigid G p ↔ G.IsVertexConnected 3 ∧ G.IsRedundantlyRigidGraph 2 :=
  jacksonJordan_isGloballyRigid_iff_proof hV hp

/-- Raw rank-equation form of Jackson--Jordán planar generic global rigidity. -/
theorem jacksonJordan_isGloballyRigid_iff_raw {V : Type*} [Fintype V]
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    (hV : 4 ≤ Fintype.card V) (hp : IsGenericConfig p) :
    IsGloballyRigid G p ↔
      G.IsVertexConnected 3 ∧ G.rigidityRank 2 + 3 = 2 * Fintype.card V ∧
        ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).rigidityRank 2 + 3 = 2 * Fintype.card V := by
  rw [jacksonJordan_isGloballyRigid_iff hV hp, SimpleGraph.isRedundantlyRigidGraph_two_iff,
    and_iff_right (by omega : 3 ≤ Fintype.card V)]

/-- Redundant infinitesimal rigidity form of Jackson--Jordán planar generic global rigidity. -/
theorem jacksonJordan_isGloballyRigid_iff_isRedundantlyRigid {V : Type*} [Fintype V]
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    (hV : 4 ≤ Fintype.card V) (hp : IsGenericConfig p) :
    IsGloballyRigid G p ↔ G.IsVertexConnected 3 ∧ IsRedundantlyRigid G p := by
  rw [jacksonJordan_isGloballyRigid_iff hV hp,
    G.isRedundantlyRigidGraph_iff_isRedundantlyRigid (by omega) hp]

/-- No-bridge form of Jackson--Jordán planar generic global rigidity. -/
theorem jacksonJordan_isGloballyRigid_iff_not_isRigidityBridge {V : Type*} [Fintype V]
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    (hV : 4 ≤ Fintype.card V) (hp : IsGenericConfig p) :
    IsGloballyRigid G p ↔
      G.IsVertexConnected 3 ∧ G.rigidityRank 2 + 3 = 2 * Fintype.card V ∧
        ∀ e ∈ G.edgeSet, ¬ G.IsRigidityBridge 2 e := by
  have hch : (2 + 1).choose 2 = 3 := by decide
  rw [jacksonJordan_isGloballyRigid_iff hV hp,
    SimpleGraph.isRedundantlyRigidGraph_iff_not_isRigidityBridge, hch,
    and_iff_right (by omega : 3 ≤ Fintype.card V)]

/-- $\mathcal{R}_2$-connectedness sufficiency: if $|V| \ge 4$, $G$ is $3$-vertex-connected,
$r_2(G) + 3 = 2|V|$, and $G$ is $\mathcal{R}_2$-connected, then $(G, p)$ is globally rigid in
$\mathbb{R}^2$ for every generic configuration $p \colon V \to \mathbb{R}^2$. -/
theorem jacksonJordan_isGloballyRigid_of_isVertexConnected_of_isRigidityConnected
    {V : Type*} [Fintype V] {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    (hV : 4 ≤ Fintype.card V) (hp : IsGenericConfig p) (hconn : G.IsVertexConnected 3)
    (hrk : G.rigidityRank 2 + 3 = 2 * Fintype.card V) (hrc : G.IsRigidityConnected 2) :
    IsGloballyRigid G p :=
  (jacksonJordan_isGloballyRigid_iff hV hp).mpr
    ⟨hconn, SimpleGraph.IsRedundantlyRigidGraph.of_isRigidityConnected
      (by omega) (by simpa [show (2 + 1).choose 2 = 3 by decide] using hrk) hrc⟩

/-- Generic invariance of planar global rigidity across all finite vertex counts $|V| \in
\mathbb{N}$: for any two generic configurations $p, q \colon V \to \mathbb{R}^2$, $(G, p)$ is
globally rigid in $\mathbb{R}^2$ iff $(G, q)$ is globally rigid in $\mathbb{R}^2$. -/
theorem jacksonJordan_isGloballyRigid_iff_of_isGenericConfig {V : Type*} [Finite V]
    (G : SimpleGraph V) {p q : V → EuclideanSpace ℝ (Fin 2)}
    (hp : IsGenericConfig p) (hq : IsGenericConfig q) :
    IsGloballyRigid G p ↔ IsGloballyRigid G q := by
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hV : 4 ≤ Fintype.card V
  · rw [jacksonJordan_isGloballyRigid_iff hV hp, jacksonJordan_isGloballyRigid_iff hV hq]
  · rw [isGloballyRigid_iff_eq_top_of_card_le hp (by omega),
      isGloballyRigid_iff_eq_top_of_card_le hq (by omega)]

/-- Laman obstruction: no Laman graph on $|V| \ge 4$ vertices is globally rigid in $\mathbb{R}^2$
at any generic configuration $p \colon V \to \mathbb{R}^2$. -/
theorem jacksonJordan_not_isGloballyRigid_of_isLamanGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    (hV : 4 ≤ Fintype.card V) (hp : IsGenericConfig p) (hL : G.IsLamanGraph) :
    ¬ IsGloballyRigid G p := by
  rw [jacksonJordan_isGloballyRigid_iff_raw hV hp]
  rintro ⟨_, _, hdel⟩
  have hedge : Nat.card G.edgeSet = 2 * Fintype.card V - 3 := hL.2.2
  obtain ⟨⟨e, he_set⟩⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card G.edgeSet)).1
  have hrk := hdel e he_set
  have hle := (G.deleteEdges {e}).rigidityRank_le_card_edgeSet 2
  have hcard_del := SimpleGraph.natCard_edgeSet_deleteEdges_singleton_add_one G he_set
  omega

end JacksonJordanPlanar

end EuclideanGeometry
