module

public import PaperLib.Combinatorics.ElectricalNetwork.ConductanceBridge
public import PaperLib.Probability.RandomWalk.GamblerRuin.HitBefore
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

import PaperLib.Combinatorics.ElectricalNetwork.SpanningTrees
import PaperLib.Probability.CoveringHittingTimes.TailBounds
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Weighted Uniform Spanning Trees and Kirchhoff's Effective-Resistance Edge Law

Weighted uniform spanning tree (WUST) probability theory on finite simple graphs `G : SimpleGraph V`
(Kirchhoff 1847; Pemantle 1991; Lyons--Peres *Probability on Trees and Networks* §4.1--4.2):
weighted spanning-tree partition functions and marginals, path-contracted Matrix--Tree identities,
grounded Cramer--escape determinant factorizations, Kirchhoff's weighted effective-resistance edge
law, maximum-degree edge-inclusion lower bounds, and concrete `Fin 2` / `Fin 3` witnesses.

## Main declarations

- `SimpleGraph.weightedConductance`, `SimpleGraph.isConductanceNetwork_weightedConductance`,
  `SimpleGraph.isIrreducible_conductanceKernel_weightedConductance`: symmetric conductance network
  and irreducible Markov kernel induced by `(G, w)`.
- `SimpleGraph.spanningTrees`, `SimpleGraph.spanningTreeWeight`,
  `SimpleGraph.spanningTreePartitionFun`, `SimpleGraph.wustEdgeProb`, `SimpleGraph.wustPathProb`,
  `SimpleGraph.wustPathEdgeProb`, `SimpleGraph.wustPathEdgeProb_eq_sum_wustPathProb`: WUST
  combinatorial and marginal probability API on `SimpleGraph V`.
- `SimpleGraph.edgeWeightedLapMatrix`, `SimpleGraph.setGroundedLapMatrix`,
  `SimpleGraph.groundedLapMatrix_det_congr`, `SimpleGraph.det_groundedLapMatrix_path`,
  `SimpleGraph.det_groundedLapMatrix_singleton`, `SimpleGraph.det_groundedLapMatrix_insert`,
  `SimpleGraph.det_groundedLapMatrix_pos`: grounded Laplacian Matrix--Tree and Cramer--escape
  determinant identities.
- `SimpleGraph.hittingAfter_ne_top_weightedConductance`,
  `SimpleGraph.vertexConductance_mul_escape_pos`,
  `SimpleGraph.one_sub_sum_hitBeforeProb_eq_escape`, `SimpleGraph.wustEdgeProb_eq_div_escape`,
  `SimpleGraph.wustEdgeProb_eq_mul_effectiveResistance`,
  `SimpleGraph.wustEdgeProb_ge_div_maxDegree`: almost-sure hitting and escape helpers, Kirchhoff's
  weighted edge-inclusion theorem, and maximum-degree lower bound.
- `SimpleGraph.spanningTrees_bot_fin_two`, `SimpleGraph.spanningTrees_top_fin_three_card`,
  `SimpleGraph.wustEdgeProb_top_fin_three`: concrete `Fin 2` and `Fin 3` witnesses.
-/

public section

open MeasureTheory ProbabilityTheory Set Matrix TauCeti.Probability
open scoped ENNReal NNReal Graph

namespace SimpleGraph

section WeightedSpanningTrees
variable {V : Type*}

/-- Symmetric nonnegative conductance kernel `V → V → ℝ≥0` induced by `(G, w)`. -/
noncomputable def weightedConductance (G : SimpleGraph V) (w : Sym2 V → ℝ) (x y : V) : ℝ≥0 :=
  @ite ℝ≥0 (G.Adj x y) (Classical.propDecidable _) (Real.toNNReal (w s(x, y))) 0

theorem weightedConductance_def (G : SimpleGraph V) (w : Sym2 V → ℝ) (x y : V) :
    G.weightedConductance w x y =
      @ite ℝ≥0 (G.Adj x y) (Classical.propDecidable _) (Real.toNNReal (w s(x, y))) 0 := by
  unfold weightedConductance; rfl

@[simp, grind =] theorem weightedConductance_of_adj {G : SimpleGraph V} {w : Sym2 V → ℝ} {x y : V}
    (h : G.Adj x y) : G.weightedConductance w x y = Real.toNNReal (w s(x, y)) := by
  classical simp [weightedConductance_def, h]

@[simp, grind =] theorem weightedConductance_of_not_adj {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {x y : V} (h : ¬ G.Adj x y) : G.weightedConductance w x y = 0 := by
  classical simp [weightedConductance_def, h]

@[grind =] theorem weightedConductance_self (G : SimpleGraph V) (w : Sym2 V → ℝ) (x : V) :
    G.weightedConductance w x x = 0 := weightedConductance_of_not_adj (G.loopless.irrefl x)

/-- `G.weightedConductance w` is always a symmetric conductance network. -/
theorem isConductanceNetwork_weightedConductance (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    IsConductanceNetwork (G.weightedConductance w) :=
  isConductanceNetwork_iff.mpr fun x y ↦ by
    by_cases h : G.Adj x y
    · rw [weightedConductance_of_adj h, weightedConductance_of_adj h.symm, Sym2.eq_swap]
    · rw [weightedConductance_of_not_adj h, weightedConductance_of_not_adj fun hyx ↦ h hyx.symm]

/-- Unit edge weights recover `G.unitConductance`. -/
@[simp, grind =] theorem weightedConductance_one (G : SimpleGraph V) :
    G.weightedConductance (fun _ ↦ 1) = G.unitConductance := by
  ext x y; by_cases h : G.Adj x y <;> simp [h]

/-- Vertex conductance of `G.weightedConductance w` equals the incident edge-weight sum. -/
theorem vertexConductance_weightedConductance [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (u : V) :
    vertexConductance (G.weightedConductance w) u = ∑ v ∈ G.neighborFinset u, w s(u, v) := by
  rw [vertexConductance_def, ← Finset.sum_subset (Finset.subset_univ (G.neighborFinset u))]
  · refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hadj := (G.mem_neighborFinset u v).mp hv
    rw [weightedConductance_of_adj hadj, Real.coe_toNNReal _ (hw _ (G.mem_edgeSet.mpr hadj))]
  · exact fun v _ hv ↦ NNReal.coe_eq_zero.mpr
      (weightedConductance_of_not_adj fun hadj ↦ hv ((G.mem_neighborFinset u v).mpr hadj))

/-- When `w ≤ 1` on `G.edgeSet`, every vertex conductance is at most `G.maxDegree`. -/
theorem vertexConductance_weightedConductance_le_maxDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, w e ≤ 1) (u : V) :
    vertexConductance (G.weightedConductance w) u ≤ (G.maxDegree : ℝ) := by
  rw [vertexConductance_def, ← Finset.sum_subset (Finset.subset_univ (G.neighborFinset u))]
  · refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun v hv ↦ ?_).trans ?_
    · have hadj := (G.mem_neighborFinset u v).mp hv
      rw [weightedConductance_of_adj hadj]
      exact Real.toNNReal_le_one.mpr (hw _ (G.mem_edgeSet.mpr hadj))
    · simpa [G.card_neighborFinset_eq_degree] using
        (Nat.cast_le.mpr (G.degree_le_maxDegree u) : (G.degree u : ℝ) ≤ G.maxDegree)
  · exact fun v _ hv ↦ NNReal.coe_eq_zero.mpr
      (weightedConductance_of_not_adj fun hadj ↦ hv ((G.mem_neighborFinset u v).mpr hadj))

/-- The finite set of spanning trees `{T : SimpleGraph V | T ≤ G ∧ T.IsTree}` of `G`. -/
noncomputable def spanningTrees [Fintype V] (G : SimpleGraph V) : Finset (SimpleGraph V) := by
  classical exact ({T : SimpleGraph V | T ≤ G ∧ T.IsTree} : Set (SimpleGraph V)).toFinset

theorem spanningTrees_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.spanningTrees = Finset.univ.filter (fun T : SimpleGraph V ↦
      @Decidable.decide (T ≤ G ∧ T.IsTree) (Classical.propDecidable _)) := by
  ext T; unfold spanningTrees; simp

@[simp, grind =] theorem mem_spanningTrees_iff [Fintype V] {G T : SimpleGraph V} :
    T ∈ G.spanningTrees ↔ T ≤ G ∧ T.IsTree := by unfold spanningTrees; simp

/-- A disconnected finite simple graph has no spanning trees. -/
theorem spanningTrees_eq_empty_of_not_connected [Fintype V] {G : SimpleGraph V}
    (h : ¬ G.Connected) : G.spanningTrees = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hT ↦
    h ((mem_spanningTrees_iff.mp hT).2.connected.mono (mem_spanningTrees_iff.mp hT).1)

/-- Every finite connected simple graph has at least one spanning tree. -/
theorem Connected.spanningTrees_nonempty [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    G.spanningTrees.Nonempty :=
  let ⟨T, hTG, hT⟩ := hG.exists_isTree_le; ⟨T, mem_spanningTrees_iff.mpr ⟨hTG, hT⟩⟩

/-- Product weight `∏ e ∈ T.edgeFinset, w e` of the edges of a finite simple graph `T`. -/
noncomputable def spanningTreeWeight [Fintype V] (T : SimpleGraph V) (w : Sym2 V → ℝ) : ℝ := by
  classical exact ∏ e ∈ T.edgeSet.toFinset, w e

theorem spanningTreeWeight_def [Fintype V] (T : SimpleGraph V) [Fintype T.edgeSet]
    (w : Sym2 V → ℝ) : T.spanningTreeWeight w = ∏ e ∈ T.edgeFinset, w e := by
  classical unfold spanningTreeWeight; exact Finset.prod_congr (by ext e; simp) fun _ _ ↦ rfl

/-- Nonnegativity of `T.spanningTreeWeight w` when `w ≥ 0` on `T.edgeSet`. -/
theorem spanningTreeWeight_nonneg [Fintype V] {T : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ T.edgeSet, 0 ≤ w e) : 0 ≤ T.spanningTreeWeight w := by
  unfold spanningTreeWeight; exact Finset.prod_nonneg fun e he ↦ hw e (by simpa using he)

/-- Strict positivity of `T.spanningTreeWeight w` when `0 < w` on `T.edgeSet`. -/
theorem spanningTreeWeight_pos [Fintype V] {T : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ T.edgeSet, 0 < w e) : 0 < T.spanningTreeWeight w := by
  unfold spanningTreeWeight; exact Finset.prod_pos fun e he ↦ hw e (by simpa using he)

@[simp, grind =] theorem spanningTreeWeight_one [Fintype V] (T : SimpleGraph V) :
    T.spanningTreeWeight (fun _ ↦ 1) = 1 := by unfold spanningTreeWeight; simp

/-- Spanning-tree partition function `Z_G(w) = ∑ T ∈ G.spanningTrees, T.spanningTreeWeight w`. -/
noncomputable def spanningTreePartitionFun [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) : ℝ :=
  ∑ T ∈ G.spanningTrees, T.spanningTreeWeight w

theorem spanningTreePartitionFun_def [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    G.spanningTreePartitionFun w = ∑ T ∈ G.spanningTrees, T.spanningTreeWeight w := by
  unfold spanningTreePartitionFun; rfl

/-- Nonnegativity of `G.spanningTreePartitionFun w` when `w ≥ 0` on `G.edgeSet`. -/
theorem spanningTreePartitionFun_nonneg [Fintype V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) : 0 ≤ G.spanningTreePartitionFun w :=
  Finset.sum_nonneg fun _ hT ↦
    spanningTreeWeight_nonneg fun e he ↦ hw e (edgeSet_mono (mem_spanningTrees_iff.mp hT).1 he)

/-- Strict positivity of `G.spanningTreePartitionFun w` on a connected graph with `0 < w`. -/
theorem Connected.spanningTreePartitionFun_pos [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) : 0 < G.spanningTreePartitionFun w :=
  Finset.sum_pos (fun _ hT ↦ spanningTreeWeight_pos fun e he ↦
    hw e (edgeSet_mono (mem_spanningTrees_iff.mp hT).1 he)) hG.spanningTrees_nonempty

@[simp, grind =] theorem spanningTreePartitionFun_one [Fintype V] (G : SimpleGraph V) :
    G.spanningTreePartitionFun (fun _ ↦ 1) = (G.spanningTrees.card : ℝ) := by
  simp [spanningTreePartitionFun_def]

/-- Marginal WUST edge-inclusion probability on `(G, w)`. -/
noncomputable def wustEdgeProb [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (e : Sym2 V) : ℝ :=
  (∑ T ∈ G.spanningTrees,
      @ite ℝ (e ∈ T.edgeSet) (Classical.propDecidable _) (T.spanningTreeWeight w) 0) /
    G.spanningTreePartitionFun w

theorem wustEdgeProb_def [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (e : Sym2 V) :
    G.wustEdgeProb w e = (∑ T ∈ G.spanningTrees,
      @ite ℝ (e ∈ T.edgeSet) (Classical.propDecidable _) (T.spanningTreeWeight w) 0) /
        G.spanningTreePartitionFun w := by
  unfold wustEdgeProb; rfl

/-- Filtered-sum form of `G.wustEdgeProb w e` over spanning trees of `G` containing `e`. -/
theorem wustEdgeProb_eq_sum_filter [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (e : Sym2 V)
    [DecidablePred fun T : SimpleGraph V ↦ e ∈ T.edgeSet] :
    G.wustEdgeProb w e = (∑ T ∈ G.spanningTrees with e ∈ T.edgeSet, T.spanningTreeWeight w) /
        G.spanningTreePartitionFun w := by
  rw [wustEdgeProb_def, Finset.sum_filter]; congr 1
  exact Finset.sum_congr rfl fun T _ ↦ by by_cases h : e ∈ T.edgeSet <;> simp [h]

/-- Nonnegativity of `G.wustEdgeProb w e` when `w ≥ 0` on `G.edgeSet`. -/
theorem wustEdgeProb_nonneg [Fintype V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ a ∈ G.edgeSet, 0 ≤ w a) (e : Sym2 V) : 0 ≤ G.wustEdgeProb w e := by
  rw [wustEdgeProb_def]
  refine div_nonneg (Finset.sum_nonneg fun T hT ↦ ?_) (spanningTreePartitionFun_nonneg hw)
  split_ifs <;> [exact spanningTreeWeight_nonneg fun a ha ↦
    hw a (edgeSet_mono (mem_spanningTrees_iff.mp hT).1 ha); exact le_rfl]

/-- Upper bound `G.wustEdgeProb w e ≤ 1` when `w ≥ 0` on `G.edgeSet`. -/
theorem wustEdgeProb_le_one [Fintype V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ a ∈ G.edgeSet, 0 ≤ w a) (e : Sym2 V) : G.wustEdgeProb w e ≤ 1 := by
  rw [wustEdgeProb_def]
  rcases eq_or_lt_of_le (spanningTreePartitionFun_nonneg hw) with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · rw [div_le_one hpos, spanningTreePartitionFun_def]
    refine Finset.sum_le_sum fun T hT ↦ ?_
    split_ifs <;> [exact le_rfl; exact spanningTreeWeight_nonneg fun a ha ↦
      hw a (edgeSet_mono (mem_spanningTrees_iff.mp hT).1 ha)]

/-- WUST probability that a random spanning tree `T` contains `p.edgeSet`. -/
noncomputable def wustPathProb [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) {N F : V}
    (p : G.Walk N F) : ℝ :=
  (∑ T ∈ G.spanningTrees,
      @ite ℝ (p.edgeSet ⊆ T.edgeSet) (Classical.propDecidable _) (T.spanningTreeWeight w) 0) /
    G.spanningTreePartitionFun w

theorem wustPathProb_def [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) {N F : V}
    (p : G.Walk N F) : G.wustPathProb w p = (∑ T ∈ G.spanningTrees,
      @ite ℝ (p.edgeSet ⊆ T.edgeSet) (Classical.propDecidable _) (T.spanningTreeWeight w) 0) /
        G.spanningTreePartitionFun w := by
  unfold wustPathProb; rfl

/-- Marginal WUST probability that `e` lies on the unique path from `N` to `F` in `T`. -/
noncomputable def wustPathEdgeProb [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (N F : V)
    (e : Sym2 V) : ℝ :=
  (∑ T ∈ G.spanningTrees,
      @ite ℝ (∃ hT : T.IsTree, e ∈ (hT.existsUnique_path N F).choose.edges)
        (Classical.propDecidable _) (T.spanningTreeWeight w) 0) / G.spanningTreePartitionFun w

theorem wustPathEdgeProb_def [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (N F : V)
    (e : Sym2 V) : G.wustPathEdgeProb w N F e = (∑ T ∈ G.spanningTrees,
      @ite ℝ (∃ hT : T.IsTree, e ∈ (hT.existsUnique_path N F).choose.edges)
        (Classical.propDecidable _) (T.spanningTreeWeight w) 0) /
      G.spanningTreePartitionFun w := by
  unfold wustPathEdgeProb; rfl

/-- Filtered-sum form of `G.wustPathEdgeProb w N F e` over spanning trees of `G` whose unique
`N`-to-`F` path contains `e`. -/
theorem wustPathEdgeProb_eq_sum_filter [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (N F : V)
    (e : Sym2 V) [DecidablePred fun T : SimpleGraph V ↦
      ∃ hT : T.IsTree, e ∈ (hT.existsUnique_path N F).choose.edges] :
    G.wustPathEdgeProb w N F e =
      (∑ T ∈ G.spanningTrees with ∃ hT : T.IsTree, e ∈ (hT.existsUnique_path N F).choose.edges,
          T.spanningTreeWeight w) / G.spanningTreePartitionFun w := by
  rw [wustPathEdgeProb_def, Finset.sum_filter]; congr 1
  exact Finset.sum_congr rfl fun T _ ↦ by
    by_cases h : ∃ hT : T.IsTree, e ∈ (hT.existsUnique_path N F).choose.edges <;> simp [h]

private lemma isPath_edgeSet_subset_tree_iff {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    {N F : V} {p : G.Walk N F} (hp : p.IsPath) :
    p.edgeSet ⊆ T.edgeSet ↔ (hT.existsUnique_path N F).choose.mapLe hTG = p := by
  refine ⟨fun hsub ↦ ?_, fun heq a ha ↦ ?_⟩
  · have hpT_mem : ∀ a ∈ p.edges, a ∈ T.edgeSet := fun a ha ↦ hsub (p.mem_edgeSet.mpr ha)
    let pT : T.Walk N F := p.transfer T hpT_mem
    rw [← (hT.existsUnique_path N F).choose_spec.2 pT (hp.transfer hpT_mem),
      ← Walk.transfer_eq_mapLe pT (fun a ha ↦ edgeSet_mono hTG (pT.edges_subset_edgeSet ha)) hTG,
      Walk.transfer_transfer, Walk.transfer_self]
  · rw [← heq, Walk.mem_edgeSet, Walk.mapLe, Walk.edges_map, Hom.coe_ofLE,
      Sym2.map_id, List.map_id_fun, id_eq] at ha
    exact (hT.existsUnique_path N F).choose.edges_subset_edgeSet ha

/-- Decomposition of `wustPathEdgeProb` over simple `G`-paths `p : G.Path N F` containing `e`. -/
theorem wustPathEdgeProb_eq_sum_wustPathProb [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) (N F : V) (e : Sym2 V) :
    G.wustPathEdgeProb w N F e =
      ∑ p ∈ Finset.univ.filter (fun p : G.Path N F ↦ e ∈ p.1.edges), G.wustPathProb w p.1 := by
  classical
  simp_rw [wustPathProb_def]; rw [← Finset.sum_div, wustPathEdgeProb_def, Finset.sum_comm]
  congr 1; refine Finset.sum_congr rfl fun T hT ↦ ?_
  obtain ⟨hTG, hTtree⟩ := mem_spanningTrees_iff.mp hT
  let qT := (hTtree.existsUnique_path N F).choose
  let pT : G.Path N F := ⟨qT.mapLe hTG, (hTtree.existsUnique_path N F).choose_spec.1.mapLe hTG⟩
  have hpT_edges : pT.1.edges = qT.edges := by
    simp [pT, Walk.mapLe, Walk.edges_map, Hom.coe_ofLE, Sym2.map_id]
  simp_rw [show ∀ p : G.Path N F,
      @ite ℝ (p.1.edgeSet ⊆ T.edgeSet) (Classical.propDecidable _) (T.spanningTreeWeight w) 0 =
        if p = pT then T.spanningTreeWeight w else 0 from fun p ↦
    if_congr ((isPath_edgeSet_subset_tree_iff hTG hTtree p.2).trans
      ⟨fun h ↦ Subtype.ext h.symm, fun h ↦ (congrArg Subtype.val h).symm⟩) rfl rfl]
  by_cases he : e ∈ qT.edges
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hTtree, he⟩ h,
      Finset.sum_eq_single pT (fun p _ hp ↦ ite_eq_right hp)
        (fun h ↦ absurd (by simp [hpT_edges, he]) h), ite_eq_left rfl]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h fun ⟨_, he'⟩ ↦ he he']
    refine (Finset.sum_eq_zero fun p hp ↦ ite_eq_right fun h ↦ ?_).symm
    subst h; exact he (hpT_edges ▸ (Finset.mem_filter.mp hp).2)

/-- For an edge `G.Adj u v`, `wustEdgeProb` equals `wustPathProb` along `huv.toWalk`. -/
theorem wustEdgeProb_eq_wustPathProb_adj [Fintype V] {G : SimpleGraph V} (w : Sym2 V → ℝ)
    {u v : V} (huv : G.Adj u v) : G.wustEdgeProb w s(u, v) = G.wustPathProb w huv.toWalk := by
  classical
  rw [wustEdgeProb_def, wustPathProb_def]; congr 1
  exact Finset.sum_congr rfl fun T _ ↦
    if_congr (by simp [Walk.edgeSet_cons, Walk.edgeSet_nil]) rfl rfl

end WeightedSpanningTrees

section PrincipalMinorMatrixTree
variable {V : Type*}

/-- Weighted graph Laplacian matrix `L_{G, w} : Matrix V V ℝ` of `(G, w)`. -/
noncomputable def edgeWeightedLapMatrix [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    Matrix V V ℝ := by
  classical exact fun x y ↦ if x = y then ∑ z ∈ (G.neighborSet x).toFinset, w s(x, z)
    else if G.Adj x y then -w s(x, y) else 0

theorem edgeWeightedLapMatrix_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (x y : V) :
    G.edgeWeightedLapMatrix w x y = @ite ℝ (x = y) (Classical.propDecidable _)
      (∑ z ∈ G.neighborFinset x, w s(x, z)) (if G.Adj x y then -w s(x, y) else 0) := by
  unfold edgeWeightedLapMatrix; by_cases hxy : x = y
  · subst hxy; simp only [↓reduceIte]
    exact Finset.sum_congr (by ext z; simp [mem_neighborFinset]) fun _ _ ↦ rfl
  · simp only [hxy, ↓reduceIte]; by_cases hadj : G.Adj x y <;> simp [hadj]

@[simp, grind =] theorem weightedLapMatrix_apply_self [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) (x : V) :
    G.edgeWeightedLapMatrix w x x = ∑ z ∈ G.neighborFinset x, w s(x, z) := by
  rw [edgeWeightedLapMatrix_def]; simp

theorem edgeWeightedLapMatrix_apply_of_ne [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) {x y : V} (hxy : x ≠ y) :
    G.edgeWeightedLapMatrix w x y = if G.Adj x y then -w s(x, y) else 0 := by
  rw [edgeWeightedLapMatrix_def]; simp [hxy]

/-- Principal submatrix `L_{G, w}[Sᶜ]` obtained by grounding boundary vertices `S : Set V`. -/
noncomputable def setGroundedLapMatrix [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (S : Set V) : Matrix {x : V // x ∉ S} {x : V // x ∉ S} ℝ :=
  (G.edgeWeightedLapMatrix w).submatrix Subtype.val Subtype.val

theorem setGroundedLapMatrix_def [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (S : Set V) :
    G.setGroundedLapMatrix w S = (G.edgeWeightedLapMatrix w).submatrix Subtype.val Subtype.val := by
  unfold setGroundedLapMatrix; rfl

@[simp, grind =] theorem groundedLapMatrix_apply [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (S : Set V) (x y : {x : V // x ∉ S}) :
    G.setGroundedLapMatrix w S x y = G.edgeWeightedLapMatrix w x.1 y.1 := by
  unfold setGroundedLapMatrix; rfl

private lemma ofSimpleGraph_restrict_eq {G H : SimpleGraph V} (hHG : H ≤ G) :
    (Graph.ofSimpleGraph G).restrict H.edgeSet = Graph.ofSimpleGraph H :=
  Graph.ext (by simp) fun _ _ _ ↦ by
    simp only [Graph.restrict_isLink, Graph.ofSimpleGraph_isLink]
    exact ⟨fun ⟨heH, hxy, _⟩ ↦ ⟨hxy, heH⟩, fun ⟨hxy, heH⟩ ↦ ⟨heH, hxy, edgeSet_mono hHG heH⟩⟩

private lemma ofSimpleGraph_reachable_iff {G : SimpleGraph V} {x y : V} :
    (Graph.ofSimpleGraph G).Reachable x y ↔ G.Reachable x y := by
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
  · obtain ⟨-, ⟨w⟩⟩ := Graph.reachable_def.mp hr; clear hr; induction w with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons _ he _ ih => exact ((Graph.ofSimpleGraph_adj_iff _ _).mp ⟨_, he⟩).reachable.trans ih
  · obtain ⟨w⟩ := hr; induction w with
    | nil => exact Graph.Reachable.refl (by simp)
    | cons hab _ ih =>
      exact ((Graph.ofSimpleGraph_adj_iff _ _).mpr hab).choose_spec.reachable.trans ih

private lemma ofSimpleGraph_connected_iff {G : SimpleGraph V} :
    (Graph.ofSimpleGraph G).Connected ↔ G.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨fun ⟨⟨v₀, _⟩, hr⟩ ↦ ?_, fun hG ↦ ?_⟩
  · have : Nonempty V := ⟨v₀⟩
    exact SimpleGraph.Connected.mk fun x y ↦
      ofSimpleGraph_reachable_iff.mp (hr (Set.mem_univ _) (Set.mem_univ _))
  · obtain ⟨v₀⟩ := hG.nonempty
    exact ⟨⟨v₀, by simp⟩, fun x y _ _ ↦ ofSimpleGraph_reachable_iff.mpr (hG.preconnected x y)⟩

private lemma ofSimpleGraph_spanningTreeSets_iff [Fintype V] {G : SimpleGraph V}
    {S : Set (Sym2 V)} :
    S ∈ (Graph.ofSimpleGraph G).spanningTreeSets ↔ ∃ T ∈ G.spanningTrees, T.edgeSet = S := by
  classical
  have hcardV : V(Graph.ofSimpleGraph G).ncard = Fintype.card V := by
    rw [Graph.vertexSet_ofSimpleGraph, Set.ncard_univ, Nat.card_eq_fintype_card]
  have : Finite V(Graph.ofSimpleGraph G) := Set.toFinite _
  have : Finite E(Graph.ofSimpleGraph G) := Set.toFinite _
  rw [Graph.mem_spanningTreeSets_iff_connected_and_ncard, Graph.edgeSet_ofSimpleGraph, hcardV]
  refine ⟨fun ⟨hSG, hconn, hcard⟩ ↦ ?_, fun ⟨T, hT, hTS⟩ ↦ ?_⟩
  · let T : SimpleGraph V := SimpleGraph.fromEdgeSet S
    have hTS : T.edgeSet = S := by
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      ext e; exact ⟨And.left, fun heS ↦ ⟨heS, G.not_isDiag_of_mem_edgeSet (hSG heS)⟩⟩
    have hTG : T ≤ G := SimpleGraph.edgeSet_subset_edgeSet.mp (hTS.symm ▸ hSG)
    exact ⟨T, mem_spanningTrees_iff.mpr ⟨hTG, SimpleGraph.isTree_iff_connected_and_card.mpr
      ⟨ofSimpleGraph_connected_iff.mp (by rwa [← ofSimpleGraph_restrict_eq hTG, hTS]),
        by rwa [hTS, Nat.card_coe_set_eq, Nat.card_eq_fintype_card]⟩⟩, hTS⟩
  · obtain ⟨hTG, hTtree⟩ := mem_spanningTrees_iff.mp hT; subst hTS
    rw [ofSimpleGraph_restrict_eq hTG, ofSimpleGraph_connected_iff]
    exact ⟨edgeSet_mono hTG, hTtree.connected,
      by simpa [Nat.card_eq_fintype_card] using hTtree.ncard_edgeSet_add_one⟩

private lemma ofSimpleGraph_weightedLaplacian_eq [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (x y : V(Graph.ofSimpleGraph G)) :
    (Graph.ofSimpleGraph G).weightedLaplacian w x y = G.edgeWeightedLapMatrix w x.1 y.1 := by
  classical
  let hfinE : G.edgeSet.Finite := Set.toFinite G.edgeSet; by_cases hxy : x = y
  · subst hxy
    rw [Graph.weightedLaplacian_apply_self, weightedLapMatrix_apply_self,
      Graph.edgeSet_ofSimpleGraph, finsum_mem_eq_finite_toFinset_sum _ hfinE, ← Finset.sum_filter]
    refine (Finset.sum_nbij (fun z ↦ s(x.1, z)) (fun z hz ↦ ?_) (fun _ _ _ _ h ↦ ?_)
        (fun e he ↦ ?_) (fun _ _ ↦ rfl)).symm
    · have hadj := (G.mem_neighborFinset x.1 z).mp hz
      rw [Finset.mem_filter, hfinE.mem_toFinset]
      exact ⟨G.mem_edgeSet.mpr hadj, ⟨z, hadj.ne.symm, rfl, G.mem_edgeSet.mpr hadj⟩⟩
    · exact (Sym2.eq_iff.mp h).elim And.right fun ⟨h1, h2⟩ ↦ h2.trans h1
    · rw [Finset.mem_coe, Finset.mem_filter, hfinE.mem_toFinset] at he
      obtain ⟨_, z, _, hez, heG⟩ := he
      exact ⟨z, (G.mem_neighborFinset x.1 z).mpr (G.mem_edgeSet.mp (hez ▸ heG)), hez.symm⟩
  · have hxy' : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    rw [Graph.weightedLaplacian_apply_of_ne _ _ hxy, edgeWeightedLapMatrix_apply_of_ne G w hxy',
      Graph.edgeSet_ofSimpleGraph, finsum_mem_eq_finite_toFinset_sum _ hfinE]
    by_cases hadj : G.Adj x.1 y.1
    · rw [ite_eq_left hadj, Finset.sum_eq_single s(x.1, y.1)
          (fun e _ hne ↦ ite_eq_right fun hlk ↦
            hne ((Graph.ofSimpleGraph_isLink G e x.1 y.1).mp hlk).1)
          (fun h ↦ absurd (hfinE.mem_toFinset.mpr (G.mem_edgeSet.mpr hadj)) h),
        ite_eq_left ((Graph.ofSimpleGraph_isLink G _ x.1 y.1).mpr ⟨rfl, G.mem_edgeSet.mpr hadj⟩)]
    · rw [ite_eq_right hadj, Finset.sum_eq_zero fun e _ ↦ ite_eq_right fun hlk ↦ by
          obtain ⟨heq, heG⟩ := (Graph.ofSimpleGraph_isLink G e x.1 y.1).mp hlk
          exact hadj (G.mem_edgeSet.mp (heq ▸ heG)), neg_zero]

private lemma isForest_restrict_path (G : SimpleGraph V) {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) : ((Graph.ofSimpleGraph G).restrict p.edgeSet).IsForest := by
  classical
  let H := Graph.ofSimpleGraph G; induction p with
  | @nil a =>
    rw [show H.restrict (Walk.nil (G := G) (u := a)).edgeSet = Graph.noEdge Set.univ (Sym2 V) from
      Graph.ext (by simp [H]) fun _ _ _ ↦ by simp [H]]
    exact Graph.isForest_noEdge Set.univ
  | @cons a b c hab q ih =>
    have ha_not : a ∉ q.support := ((Walk.cons_isPath_iff hab q).mp hp).2
    rw [show H.restrict (Walk.cons hab q).edgeSet = H.restrict (insert s(a, b) q.edgeSet) by
      simp [Walk.edgeSet_cons], Graph.isForest_def]
    intro x cyc hcyc; by_cases hmem : s(a, b) ∈ cyc.edges
    · have hlk_ab : (H.restrict (insert s(a, b) q.edgeSet)).IsLink s(a, b) a b :=
        ⟨Set.mem_insert _ _, rfl, G.mem_edgeSet.mpr hab⟩
      have hne_mem : s(a, b) ∉ q.edgeSet := fun hm ↦
        ha_not (Walk.fst_mem_support_of_mem_edges q (q.mem_edgeSet.mp hm))
      have hnb : ¬ (H.restrict (insert s(a, b) q.edgeSet)).IsBridge s(a, b) :=
        fun hbr ↦ hbr.notMem_edges_of_isCycle hcyc hmem
      rw [hlk_ab.isBridge_iff_not_reachable_deleteEdges, not_not,
        show (H.restrict (insert s(a, b) q.edgeSet)).deleteEdges {s(a, b)} = H.restrict q.edgeSet
          from Graph.ext (by simp) fun _ _ _ ↦ ⟨fun ⟨⟨he, hlk⟩, hne⟩ ↦ ⟨he.resolve_left hne, hlk⟩,
            fun ⟨he, hlk⟩ ↦ ⟨⟨Or.inr he, hlk⟩, fun h ↦ hne_mem (h ▸ he)⟩⟩] at hnb
      obtain ⟨-, ⟨w⟩⟩ := Graph.reachable_def.mp hnb; cases w with
      | nil => exact hab.ne rfl
      | cons _ he _ =>
        exact ha_not (Walk.fst_mem_support_of_mem_edges q (he.2.1 ▸ q.mem_edgeSet.mp he.1))
    · have hle := H.restrict_mono_right (Set.subset_insert s(a, b) q.edgeSet)
      have hsub_e : ∀ e, e ∈ cyc.edges → e ∈ E(H.restrict q.edgeSet) := fun e he ↦ by
        have h1 := cyc.edges_subset_edgeSet he; rw [Graph.edgeSet_restrict] at h1 ⊢
        exact ⟨h1.1, h1.2.resolve_left fun heq ↦ hmem (heq ▸ he)⟩
      exact Graph.isForest_def.mp (ih hp.of_cons) (cyc.transfer hle hsub_e)
        ((Graph.Walk.isCycle_transfer hle cyc hsub_e).mpr hcyc)

private lemma det_groundedLapMatrix_path_eq_contract [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) :
    (G.setGroundedLapMatrix w {x | x ∈ p.support}).det =
      ∑ᶠ S ∈ ((Graph.ofSimpleGraph G).contractEdges p.edgeSet).spanningTreeSets, ∏ᶠ e ∈ S, w e := by
  classical
  let H := Graph.ofSimpleGraph G; let C : Set (Sym2 V) := p.edgeSet; let Hc := H.contractEdges C
  have : Finite E(Hc) := by
    rw [Graph.edgeSet_contractEdges]; exact (Set.toFinite E(H)).sdiff.to_subtype
  have : Finite V(Hc) := by
    rw [Graph.vertexSet_contractEdges]; exact ((Set.toFinite V(H)).image _).to_subtype
  let _ : Fintype V(Hc) := Fintype.ofFinite _
  have hreach_p : ∀ x ∈ p.support, (H.restrict C).Reachable x v := fun x hx ↦ by
    have hwalk : ∀ {a b : V} (r : G.Walk a b), (∀ e ∈ r.edges, e ∈ C) →
        (H.restrict C).Reachable a b := fun r ↦ by
      induction r with
      | nil => exact fun _ ↦ Graph.Reachable.refl (by simp [H])
      | @cons a b _ hab _ ih =>
        intro hr
        have hlk : (H.restrict C).IsLink s(a, b) a b := ⟨hr _ (by simp), rfl, G.mem_edgeSet.mpr hab⟩
        exact hlk.reachable.trans (ih fun e he ↦ hr e (by simp [he]))
    exact hwalk (p.dropUntil x hx) fun a ha ↦
      p.mem_edgeSet.mpr (Walk.edges_dropUntil_subset_edges p hx ha)
  have hproj_iff : ∀ x y : V,
      H.contractProj C x = H.contractProj C y ↔ x = y ∨ (x ∈ p.support ∧ y ∈ p.support) := by
    intro x y; rw [H.contractProj_eq_iff_reachable_restrict (by simp [H])]
    refine ⟨fun hr ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ Graph.Reachable.refl (by simp [H]))
      fun ⟨hx, hy⟩ ↦ (hreach_p x hx).trans (hreach_p y hy).symm⟩
    obtain ⟨-, ⟨w'⟩⟩ := Graph.reachable_def.mp hr; cases w' with
    | nil => exact Or.inl rfl
    | @cons _ _ _ e he w'' =>
      have ha := Walk.fst_mem_support_of_mem_edges p (he.2.1 ▸ p.mem_edgeSet.mp he.1)
      have hy_end : ∀ {a' b' : V} (r : (H.restrict C).Walk a' b'),
          a' ∈ p.support → b' ∈ p.support := fun r ↦ by
        induction r with
        | nil => exact id
        | @cons _ _ _ _ he' _ ih' =>
          exact fun _ ↦ ih' (Walk.snd_mem_support_of_mem_edges p
            (he'.2.1 ▸ p.mem_edgeSet.mp he'.1))
      exact Or.inr ⟨ha, hy_end (Graph.Walk.cons e he w'') ha⟩
  let vc : V(Hc) := ⟨H.contractProj C v, Graph.contractProj_mem_vertexSet (by simp [H])⟩
  have hproj_notMem : ∀ x ∉ p.support, ∀ y : V, H.contractProj C x = H.contractProj C y ↔ x = y :=
    fun x hx y ↦ by rw [hproj_iff]; exact ⟨fun h ↦ h.elim id fun h' ↦ absurd h'.1 hx, Or.inl⟩
  let eV : {x : V // x ∉ {z | z ∈ p.support}} ≃ {z : V(Hc) // z ≠ vc} :=
    Equiv.ofBijective
      (fun x ↦ ⟨⟨H.contractProj C x.1, Graph.contractProj_mem_vertexSet (by simp [H])⟩, fun h ↦
        x.2 (by rw [Set.mem_ofPred_eq, (hproj_notMem x.1 x.2 v).mp (congrArg Subtype.val h)]
                exact p.end_mem_support)⟩)
      ⟨fun x y hxy ↦ Subtype.ext ((hproj_notMem x.1 x.2 y.1).mp (congrArg (fun t ↦ t.1.1) hxy)),
       fun z ↦ by
        obtain ⟨a, _, haz⟩ : ∃ a ∈ V(H), H.contractProj C a = z.1.1 := by simpa [Hc, H] using z.1.2
        exact ⟨⟨a, fun ha ↦ z.2 (Subtype.ext (haz.symm.trans
          ((hproj_iff a v).mpr (Or.inr ⟨ha, p.end_mem_support⟩))))⟩, Subtype.ext (Subtype.ext haz)⟩⟩
  let hfinEH : E(H).Finite := Set.toFinite E(H); let hfinEC : (E(H) \ C).Finite := Set.toFinite _
  have hsubEC : hfinEC.toFinset ⊆ hfinEH.toFinset := fun _ he ↦
    hfinEH.mem_toFinset.mpr (hfinEC.mem_toFinset.mp he).1
  have hnoC : ∀ {x : V}, x ∉ p.support → ∀ {e : Sym2 V}, e ∈ hfinEH.toFinset →
      e ∉ hfinEC.toFinset → ∀ b : V, ¬ H.IsLink e x b := fun {x} hx {e} he hnot b hlk ↦ by
    have heC : e ∈ C := by
      by_contra hnc; exact hnot (hfinEC.mem_toFinset.mpr ⟨hfinEH.mem_toFinset.mp he, hnc⟩)
    exact hx (Walk.fst_mem_support_of_mem_edges p
      (((Graph.ofSimpleGraph_isLink G e x b).mp hlk).1 ▸ p.mem_edgeSet.mp heC))
  have hmemV : ∀ a : V, a ∈ V(H) := fun a ↦ (Graph.vertexSet_ofSimpleGraph G).symm ▸ Set.mem_univ a
  have hmat_eq : G.setGroundedLapMatrix w {x | x ∈ p.support} =
      (Hc.reducedLaplacian w vc).submatrix eV eV := Matrix.ext fun x y ↦ by
    change G.edgeWeightedLapMatrix w x.1 y.1 = Hc.weightedLaplacian w (eV x).1 (eV y).1
    rw [← ofSimpleGraph_weightedLaplacian_eq G w ⟨x.1, hmemV x.1⟩ ⟨y.1, hmemV y.1⟩]
    by_cases hxy : x = y
    · subst hxy
      rw [Graph.weightedLaplacian_apply_self, Graph.weightedLaplacian_apply_self,
        Graph.edgeSet_contractEdges, finsum_mem_eq_finite_toFinset_sum _ hfinEH,
        finsum_mem_eq_finite_toFinset_sum _ hfinEC, ← Finset.sum_subset hsubEC]
      · refine Finset.sum_congr rfl fun e he ↦ if_congr ?_ rfl rfl
        change H.IsNonloopAt e x.1 ↔ Hc.IsNonloopAt e (H.contractProj C x.1)
        refine ⟨fun ⟨b, hbx, hlk⟩ ↦ ⟨H.contractProj C b,
            fun h ↦ hbx ((hproj_notMem x.1 x.2 b).mp h.symm).symm,
            (H.contractEdges_isLink C e _ _).mpr
              ⟨x.1, b, hlk, (hfinEC.mem_toFinset.mp he).2, rfl, rfl⟩⟩, fun ⟨_, hux, hlk⟩ ↦ ?_⟩
        obtain ⟨a, b, hab, _, hax, hbu⟩ := (H.contractEdges_isLink C e _ _).mp hlk
        obtain rfl : x.1 = a := (hproj_notMem x.1 x.2 a).mp hax.symm
        exact ⟨b, fun hbx ↦ hux (hbu.symm.trans (hbx ▸ hax)), hab⟩
      · exact fun e he hnot ↦ ite_eq_right fun ⟨b, _, hlk⟩ ↦ hnoC x.2 he hnot b hlk
    · rw [Graph.weightedLaplacian_apply_of_ne H w (fun h ↦ hxy (Subtype.ext (Subtype.mk.inj h))),
        Graph.weightedLaplacian_apply_of_ne _ _ (fun h ↦ hxy (eV.injective (Subtype.ext h))),
        Graph.edgeSet_contractEdges, finsum_mem_eq_finite_toFinset_sum _ hfinEH,
        finsum_mem_eq_finite_toFinset_sum _ hfinEC]
      congr 1; rw [← Finset.sum_subset hsubEC]
      · refine Finset.sum_congr rfl fun e he ↦ if_congr ?_ rfl rfl
        rw [show Hc.IsLink e (eV x).1.1 (eV y).1.1 ↔
          Hc.IsLink e (H.contractProj C x.1) (H.contractProj C y.1) from Iff.rfl,
          H.contractEdges_isLink]
        refine ⟨fun hab ↦ ⟨x.1, y.1, hab, (hfinEC.mem_toFinset.mp he).2, rfl, rfl⟩,
          fun ⟨a, b, hab, _, hax, hby⟩ ↦ ?_⟩
        rwa [← (hproj_notMem x.1 x.2 a).mp hax.symm, ← (hproj_notMem y.1 y.2 b).mp hby.symm] at hab
      · exact fun e he hnot ↦ ite_eq_right fun hlk ↦ hnoC x.2 he hnot y.1 hlk
  rw [hmat_eq, Matrix.det_submatrix_equiv_self eV, Hc.det_reducedLaplacian_eq_finsum_finprod w vc]

/-- **Path-contracted Matrix--Tree identity** for any simple path `p : G.Walk u v` (`p.IsPath`). -/
theorem det_groundedLapMatrix_path [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    (∏ e ∈ p.edges.toFinset, w e) * (G.setGroundedLapMatrix w {x | x ∈ p.support}).det =
      ∑ T ∈ G.spanningTrees,
        @ite ℝ (p.edgeSet ⊆ T.edgeSet) (Classical.propDecidable _) (T.spanningTreeWeight w) 0 := by
  classical
  let H := Graph.ofSimpleGraph G; let C : Set (Sym2 V) := p.edgeSet; let Hc := H.contractEdges C
  have : Finite E(H) := Set.toFinite _
  have : Finite E(Hc) := by
    rw [Graph.edgeSet_contractEdges]; exact (Set.toFinite E(H)).sdiff.to_subtype
  have hC_indep : H.cycleMatroid.Indep C := Graph.cycleMatroid_indep_iff.mpr
    ⟨fun e he ↦ p.edges_subset_edgeSet (p.mem_edgeSet.mp he), isForest_restrict_path G hp⟩
  rw [det_groundedLapMatrix_path_eq_contract G w p]
  by_cases hG : G.Connected
  · have hH : H.Connected := ofSimpleGraph_connected_iff.mpr hG
    have hHc : Hc.Connected := (H.contractEdges_connected_iff C).mpr hH
    have hbij_set : ∀ S : Set (Sym2 V),
        S ∈ Hc.spanningTreeSets ↔ Disjoint S C ∧ S ∪ C ∈ H.spanningTreeSets := fun S ↦ by
      rw [hHc.mem_spanningTreeSets_iff_isBase, hH.mem_spanningTreeSets_iff_isBase,
        Graph.cycleMatroid_contractEdges, hC_indep.contract_isBase_iff, and_comm]
    let hfinST := Hc.finite_spanningTreeSets
    have hfrom : ∀ S ∈ hfinST.toFinset,
        SimpleGraph.fromEdgeSet (S ∪ C) ∈ G.spanningTrees ∧
          (SimpleGraph.fromEdgeSet (S ∪ C)).edgeSet = S ∪ C := fun S hS ↦ by
      obtain ⟨T, hT, hTS⟩ := ofSimpleGraph_spanningTreeSets_iff.mp
        ((hbij_set S).mp (hfinST.mem_toFinset.mp hS)).2
      have hEq : SimpleGraph.fromEdgeSet (S ∪ C) = T := by
        rw [← hTS, SimpleGraph.fromEdgeSet_edgeSet]
      exact ⟨hEq ▸ hT, hEq ▸ hTS⟩
    rw [finsum_mem_eq_finite_toFinset_sum _ hfinST, Finset.mul_sum,
      show (∑ S ∈ hfinST.toFinset, (∏ e ∈ p.edges.toFinset, w e) * ∏ᶠ e ∈ S, w e) =
        ∑ S ∈ hfinST.toFinset, ∏ᶠ e ∈ S ∪ C, w e from Finset.sum_congr rfl fun S hS ↦ by
          rw [finprod_mem_union ((hbij_set S).mp (hfinST.mem_toFinset.mp hS)).1
            (Set.toFinite S) (Set.toFinite C), mul_comm]
          congr 1; rw [finprod_mem_eq_finite_toFinset_prod _ (Set.toFinite C)]
          exact Finset.prod_congr (by ext e; simp [C]) fun _ _ ↦ rfl,
      ← Finset.sum_filter]
    refine Finset.sum_nbij (fun S ↦ SimpleGraph.fromEdgeSet (S ∪ C))
        (fun S hS ↦ Finset.mem_filter.mpr
          ⟨(hfrom S hS).1, by rw [(hfrom S hS).2]; exact Set.subset_union_right⟩)
        (fun S₁ hS₁ S₂ hS₂ hEq ↦ ?_) (fun T hT ↦ ?_) (fun S hS ↦ ?_)
    · have hUC : S₁ ∪ C = S₂ ∪ C := by
        rw [← (hfrom S₁ hS₁).2, ← (hfrom S₂ hS₂).2]; exact congrArg SimpleGraph.edgeSet hEq
      ext e
      exact ⟨fun he₁ ↦ (show e ∈ S₂ ∪ C from hUC ▸ Or.inl he₁).resolve_right
          (Set.disjoint_left.mp ((hbij_set S₁).mp (hfinST.mem_toFinset.mp hS₁)).1 he₁),
        fun he₂ ↦ (show e ∈ S₁ ∪ C from hUC.symm ▸ Or.inl he₂).resolve_right
          (Set.disjoint_left.mp ((hbij_set S₂).mp (hfinST.mem_toFinset.mp hS₂)).1 he₂)⟩
    · rw [Finset.mem_coe, Finset.mem_filter] at hT
      exact ⟨T.edgeSet \ C, hfinST.mem_toFinset.mpr ((hbij_set _).mpr ⟨Set.disjoint_sdiff_left,
          by rw [Set.sdiff_union_of_subset hT.2]
             exact ofSimpleGraph_spanningTreeSets_iff.mpr ⟨T, hT.1, rfl⟩⟩),
        by dsimp only; rw [Set.sdiff_union_of_subset hT.2, SimpleGraph.fromEdgeSet_edgeSet]⟩
    · unfold spanningTreeWeight
      rw [finprod_mem_eq_finite_toFinset_prod _ (Set.toFinite (S ∪ C))]
      exact Finset.prod_congr
        (by ext e; simp only [Set.mem_toFinset, Set.Finite.mem_toFinset, (hfrom S hS).2])
        fun _ _ ↦ rfl
  · rw [Graph.spanningTreeSets_eq_empty_of_not_connected fun h ↦
        hG (ofSimpleGraph_connected_iff.mp ((H.contractEdges_connected_iff C).mp h)),
      finsum_mem_empty, mul_zero, spanningTrees_eq_empty_of_not_connected hG, Finset.sum_empty]

/-- Extensional congruence for grounded Laplacian determinants along equal boundary sets `S = T`. -/
theorem groundedLapMatrix_det_congr [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) {S T : Set V} [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)] (h : S = T) :
    (G.setGroundedLapMatrix w S).det = (G.setGroundedLapMatrix w T).det := by
  let e : {x : V // x ∉ S} ≃ {x : V // x ∉ T} :=
    ⟨fun x ↦ ⟨x.1, h ▸ x.2⟩, fun x ↦ ⟨x.1, h.symm ▸ x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [show G.setGroundedLapMatrix w S = (G.setGroundedLapMatrix w T).submatrix e e from
    Matrix.ext fun _ _ ↦ rfl, Matrix.det_submatrix_equiv_self e]

/-- **Kirchhoff's weighted Matrix--Tree theorem** at root vertex `r : V`. -/
theorem det_groundedLapMatrix_singleton [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) (r : V) :
    (G.setGroundedLapMatrix w {r}).det = G.spanningTreePartitionFun w := by
  have hp := det_groundedLapMatrix_path G w (Walk.IsPath.nil : (Walk.nil : G.Walk r r).IsPath)
  have hsupp : {x : V | x ∈ (Walk.nil : G.Walk r r).support} = {r} := by ext x; simp
  rw [Walk.edges_nil, List.toFinset_nil, Finset.prod_empty, one_mul,
    groundedLapMatrix_det_congr G w hsupp] at hp
  rw [hp, spanningTreePartitionFun_def]
  exact Finset.sum_congr rfl fun T _ ↦ by simp [Walk.edgeSet_nil]

end PrincipalMinorMatrixTree

section GroundedCramerAndKirchhoff
variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

private lemma markovChainLaw_shift_one_real (κ : Kernel V V) [IsMarkovKernel κ]
    {E : Set (ℕ → V)} (hEm : MeasurableSet E) (x : V) :
    (markovChainLaw (Measure.dirac x) κ).real ((shift V)^[1] ⁻¹' E) =
      ∑ y : V, (κ x).real {y} * (markovChainLaw (Measure.dirac y) κ).real E := by
  have hP : markovChainLaw (Measure.dirac x) κ ((shift V)^[1] ⁻¹' E) =
      ∑ y : V, κ.markovChainKernel y E * (κ x) {y} := by
    rw [← Measure.map_apply (measurable_shift_iterate 1) hEm,
      Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind κ.measurable,
      Measure.markovChainLaw_eq_comp,
      Measure.bind_apply hEm κ.markovChainKernel.measurable.aemeasurable, lintegral_fintype]
  rw [Measure.real, hP,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [ENNReal.toReal_mul, Kernel.markovChainKernel_apply, mul_comm, Measure.real, Measure.real]

private lemma hittingAfter_zero_eq_one_of_notMem {S : Type*} {A : Set S} {ω : ℕ → S}
    (hω : ω 0 ∉ A) :
    hittingAfter (fun k ω ↦ ω k) A 0 ω = hittingAfter (fun k ω ↦ ω k) A 1 ω := by
  apply WithTop.eq_of_forall_le_coe_iff; intro m
  rw [hittingAfter_le_iff (i := m), hittingAfter_le_iff (i := m)]
  refine ⟨fun ⟨j, ⟨_, hjm⟩, hjA⟩ ↦ ?_, fun ⟨j, ⟨_, hjm⟩, hjA⟩ ↦ ⟨j, ⟨Nat.zero_le j, hjm⟩, hjA⟩⟩
  rcases eq_or_ne j 0 with rfl | hj0
  · exact absurd hjA hω
  · exact ⟨j, ⟨Nat.pos_of_ne_zero hj0, hjm⟩, hjA⟩

private lemma reaches_conductanceKernel_of_adj {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) {x y : V} (hxy : G.Adj x y) :
    (conductanceKernel (G.weightedConductance w)).Reaches x y := by
  apply Kernel.reaches_of_pos
  have hwpos : 0 < w s(x, y) := hw _ (G.mem_edgeSet.mpr hxy)
  have hdeg : 0 < vertexConductance (G.weightedConductance w) x := by
    have hle := le_vertexConductance (G.weightedConductance w) x y
    rw [weightedConductance_of_adj hxy, Real.coe_toNNReal _ hwpos.le] at hle; linarith
  rw [conductanceKernel_apply_singleton_of_pos hdeg, weightedConductance_of_adj hxy,
    Real.coe_toNNReal _ hwpos.le, ENNReal.ofReal_pos]
  exact div_pos hwpos hdeg

/-- `conductanceKernel (G.weightedConductance w)` is `Measure.count`-irreducible when `0 < w`. -/
theorem isIrreducible_conductanceKernel_weightedConductance {G : SimpleGraph V} (hG : G.Connected)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) :
    Kernel.IsIrreducible Measure.count (conductanceKernel (G.weightedConductance w)) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]; intro x y; obtain ⟨p⟩ := hG.preconnected x y
  induction p with
  | nil => exact Kernel.Reaches.refl _
  | cons hadj _ ih => exact (reaches_conductanceKernel_of_adj hw hadj).trans ih

/-- On a connected finite graph with `0 < w` on `G.edgeSet`, the conductance random walk hits any
nonempty target `B ⊆ V` in finite time almost surely from every vertex `x : V`. -/
theorem hittingAfter_ne_top_weightedConductance {G : SimpleGraph V} (hG : G.Connected)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {B : Set V} (hB : B.Nonempty) (x : V) :
    markovChainLaw (Measure.dirac x) (conductanceKernel (G.weightedConductance w))
      {ω | hittingAfter (fun k ω ↦ ω k) B 0 ω ≠ ⊤} = 1 := by
  let κ := conductanceKernel (G.weightedConductance w)
  let _ := isIrreducible_conductanceKernel_weightedConductance hG hw; obtain ⟨b₀, hb₀⟩ := hB
  have hmean : κ.meanSetHittingTime {b₀} x ≠ ⊤ := by
    rw [Kernel.meanSetHittingTime_singleton]; exact κ.meanHittingTime_ne_top_of_isIrreducible x b₀
  have hhit0 :=
    κ.hittingAfter_ne_top_of_meanSetHittingTime_ne_top (measurableSet_singleton b₀) hmean
  exact le_antisymm prob_le_one (hhit0.symm.le.trans (measure_mono fun ω hω ↦
    ne_top_of_le_ne_top hω (hittingAfter_apply_anti _ 0 ω (Set.singleton_subset_iff.mpr hb₀))))

/-- Positivity of `π_w(a) * ℙ_a(τ_B < τ_a^+)` for nonempty `B ⊆ V` and `a ∉ B`. -/
theorem vertexConductance_mul_escape_pos {G : SimpleGraph V} (hG : G.Connected)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {B : Set V} (hB : B.Nonempty) {a : V}
    (haB : a ∉ B) :
    0 < vertexConductance (G.weightedConductance w) a *
      (markovChainLaw (Measure.dirac a) (conductanceKernel (G.weightedConductance w))).real
        {ω | hittingAfter (fun k ω ↦ ω k) B 0 ω < hittingAfter (fun k ω ↦ ω k) {a} 1 ω} := by
  let _ := isIrreducible_conductanceKernel_weightedConductance hG hw
  have hc := isConductanceNetwork_weightedConductance G w; obtain ⟨b₀, hb₀⟩ := hB
  have hab : a ≠ b₀ := fun h ↦ haB (h ▸ hb₀)
  have hpos0 : 0 < effectiveConductance (G.weightedConductance w) {a} {b₀} :=
    effectiveConductance_singleton_pos_of_meanHittingTime_ne_top hc hab
      (fun x ↦ (conductanceKernel _).meanHittingTime_ne_top_of_isIrreducible x a)
      (fun x ↦ (conductanceKernel _).meanHittingTime_ne_top_of_isIrreducible x b₀)
  rw [effectiveConductance_singleton_eq_mul_escape hc (Set.mem_singleton_iff.not.mpr hab)
    (fun x ↦ hittingAfter_ne_top_weightedConductance hG hw ⟨b₀, Or.inr rfl⟩ x)] at hpos0
  exact lt_of_lt_of_le hpos0 (mul_le_mul_of_nonneg_left
    (measureReal_mono fun ω hω ↦ lt_of_le_of_lt
      (hittingAfter_apply_anti _ 0 ω (Set.singleton_subset_iff.mpr hb₀)) hω)
    (vertexConductance_nonneg _ a))

/-- First-step escape identity `1 - ∑ y, κ(a, {y}) * ℙ_y(τ_a < τ_B) = ℙ_a(τ_B < τ_a^+)`. -/
theorem one_sub_sum_hitBeforeProb_eq_escape (κ : Kernel V V) [IsMarkovKernel κ]
    {a : V} {B : Set V} (haB : a ∉ B)
    (hhit : ∀ x : V, markovChainLaw (Measure.dirac x) κ
      {ω | hittingAfter (fun k ω ↦ ω k) ({a} ∪ B) 0 ω ≠ ⊤} = 1) :
    1 - ∑ y : V, (κ a).real {y} * κ.hitBeforeProb {a} B y =
      (markovChainLaw (Measure.dirac a) κ).real
        {ω | hittingAfter (fun k ω ↦ ω k) B 0 ω < hittingAfter (fun k ω ↦ ω k) {a} 1 ω} := by
  have hB : MeasurableSet B := B.to_countable.measurableSet
  have ha : MeasurableSet ({a} : Set V) := measurableSet_singleton a
  have hcomp : ∀ y : V, κ.hitBeforeProb B {a} y = 1 - κ.hitBeforeProb {a} B y := fun y ↦
    eq_sub_of_add_eq' (κ.hitBeforeProb_add_symm_eq_one ha hB
      (Set.disjoint_singleton_left.mpr haB) (hhit y))
  have hsum1 : ∑ y : V, (κ a).real {y} = 1 := by
    rw [(by simp : (1 : ℝ) = ∫ _ : V, (1 : ℝ) ∂(κ a)), integral_fintype Integrable.of_finite]
    simp [smul_eq_mul]
  have hae : ({ω : ℕ → V | hittingAfter (fun k ω ↦ ω k) B 0 ω <
        hittingAfter (fun k ω ↦ ω k) {a} 1 ω} : Set (ℕ → V)) =ᵐ[
      markovChainLaw (Measure.dirac a) κ] ((shift V)^[1] ⁻¹' hitBeforeEvent B {a}) := by
    filter_upwards [κ.ae_eval_zero_eq_self a] with ω hω0
    simp only [Set.mem_preimage, mem_hitBeforeEvent_iff, Function.iterate_one]
    rw [hittingAfter_zero_eq_one_of_notMem (hω0.symm ▸ haB),
      Kernel.hittingAfter_one_eq_one_add_shift, Kernel.hittingAfter_one_eq_one_add_shift]
    cases hittingAfter (fun k ω ↦ ω k) B 0 (shift V ω) <;>
      cases hittingAfter (fun k ω ↦ ω k) {a} 0 (shift V ω) <;> simp
  rw [show 1 - ∑ y : V, (κ a).real {y} * κ.hitBeforeProb {a} B y =
      ∑ y : V, (κ a).real {y} * κ.hitBeforeProb B {a} y by
        simp_rw [hcomp, mul_sub, Finset.sum_sub_distrib, mul_one, hsum1],
    measureReal_congr hae, markovChainLaw_shift_one_real κ (measurableSet_hitBeforeEvent hB ha) a]
  simp_rw [Kernel.hitBeforeProb_def]

private lemma det_updateRow_single_self {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (v : n) :
    (A.updateRow v (Pi.single v 1)).det =
      (A.submatrix (Subtype.val : {x : n // x ≠ v} → n) Subtype.val).det := by
  let m := Fintype.card {x : n // x ≠ v}
  let e' : Fin m ≃ {x : n // x ≠ v} := (Fintype.equivFin {x : n // x ≠ v}).symm
  let e : Fin (m + 1) ≃ n :=
    ⟨Fin.cases v fun i ↦ (e' i).1, fun x ↦ if hx : x = v then 0 else (e'.symm ⟨x, hx⟩).succ,
     fun i ↦ Fin.cases (by simp) (fun j ↦ by simp [(e' j).2]) i,
     fun x ↦ by by_cases hx : x = v <;> simp [hx]⟩
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := (A.updateRow v (Pi.single v 1)).submatrix e e
  rw [← Matrix.det_submatrix_equiv_self e (A.updateRow v (Pi.single v 1))]
  change B.det = _; rw [Matrix.det_succ_row_zero B]
  have h0 : ∀ j : Fin (m + 1), j ≠ 0 → B 0 j = 0 := fun j hj ↦ by
    simp [B, show e 0 = v from rfl, show e j ≠ v from fun h ↦ hj (e.injective h)]
  rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [h0 j hj]) (by simp),
    show B 0 0 = 1 by simp [B, e],
    show B.submatrix Fin.succ (Fin.succAbove 0) =
      (A.submatrix (Subtype.val : {x : n // x ≠ v} → n) Subtype.val).submatrix e' e' from
      Matrix.ext fun i j ↦ by simp [B, e, updateRow_ne (e' i).2],
    Matrix.det_submatrix_equiv_self e']; simp

private lemma groundedLapMatrix_mulVec_hitBefore [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {B : Set V}
    [DecidablePred (· ∈ B)] (hB : B.Nonempty) (a : {x : V // x ∉ B}) :
    let κ := conductanceKernel (G.weightedConductance w)
    let esc := (markovChainLaw (Measure.dirac a.1) κ).real
      {ω | hittingAfter (fun k ω ↦ ω k) B 0 ω < hittingAfter (fun k ω ↦ ω k) {a.1} 1 ω}
    (G.setGroundedLapMatrix w B) *ᵥ
        (fun x : {x : V // x ∉ B} ↦
          κ.hitBeforeProb {a.1} B x.1 / (vertexConductance (G.weightedConductance w) a.1 * esc)) =
      Pi.single a 1 := by
  classical
  intro κ esc; have hw0 : ∀ e ∈ G.edgeSet, 0 ≤ w e := fun e he ↦ (hw e he).le
  have hpos := vertexConductance_mul_escape_pos hG hw hB a.2
  have hhitAB : ∀ x, markovChainLaw (Measure.dirac x) κ
      {ω | hittingAfter (fun k ω ↦ ω k) ({a.1} ∪ B) 0 ω ≠ ⊤} = 1 := fun x ↦
    hittingAfter_ne_top_weightedConductance hG hw (by obtain ⟨b, hb⟩ := hB; exact ⟨b, Or.inr hb⟩) x
  ext x
  have hdegx : 0 < vertexConductance (G.weightedConductance w) x.1 := by
    obtain ⟨b₀, hb₀⟩ := hB; obtain ⟨p⟩ := hG.preconnected x.1 b₀; cases p with
    | nil => exact absurd hb₀ x.2
    | @cons _ z _ hxz _ =>
      have hle := le_vertexConductance (G.weightedConductance w) x.1 z
      rw [weightedConductance_of_adj hxz,
        Real.coe_toNNReal _ (hw0 _ (G.mem_edgeSet.mpr hxz))] at hle
      linarith [hw _ (G.mem_edgeSet.mpr hxz)]
  let f : V → ℝ := fun y ↦ κ.hitBeforeProb {a.1} B y
  have hrow : (∑ y : {y : V // y ∉ B}, G.edgeWeightedLapMatrix w x.1 y.1 * f y.1) =
      vertexConductance (G.weightedConductance w) x.1 *
        (f x.1 - ∑ y : V, (κ x.1).real {y} * f y) := by
    have hfull : (∑ y : {y : V // y ∉ B}, G.edgeWeightedLapMatrix w x.1 y.1 * f y.1) =
        ∑ y : V, G.edgeWeightedLapMatrix w x.1 y * f y := by
      let g : V → ℝ := fun y ↦ G.edgeWeightedLapMatrix w x.1 y * f y
      change (∑ y : {y : V // y ∉ B}, g y.1) = ∑ y : V, g y
      rw [← Finset.sum_subtype (Finset.univ.filter (fun y : V ↦ y ∉ B)) (by simp)]
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
      simp [g, f, κ.hitBeforeProb_of_mem_right B.to_countable.measurableSet (by simpa using hy)]
    have hsplit2 : (∑ y : V, vertexConductance (G.weightedConductance w) x.1 *
          ((κ x.1).real {y} * f y)) =
        ∑ y ∈ Finset.univ.erase x.1,
          vertexConductance (G.weightedConductance w) x.1 * ((κ x.1).real {y} * f y) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x.1)]
      have hself : (κ x.1).real {x.1} = 0 := by
        rw [conductanceKernel_real_singleton_of_pos hdegx, weightedConductance_self,
          NNReal.coe_zero, zero_div]
      simp [hself]
    rw [hfull, ← Finset.add_sum_erase _ _ (Finset.mem_univ x.1), mul_sub, Finset.mul_sum, hsplit2,
      weightedLapMatrix_apply_self, ← vertexConductance_weightedConductance G hw0 x.1,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [edgeWeightedLapMatrix_apply_of_ne G w (Finset.mem_erase.mp hy).1.symm,
      conductanceKernel_real_singleton_of_pos hdegx, ← mul_assoc, mul_div_cancel₀ _ hdegx.ne']
    by_cases hadj : G.Adj x.1 y
    · rw [ite_eq_left hadj, weightedConductance_of_adj hadj,
        Real.coe_toNNReal _ (hw0 _ (G.mem_edgeSet.mpr hadj))]; ring
    · rw [ite_eq_right hadj, weightedConductance_of_not_adj hadj, NNReal.coe_zero]; ring
  have hmul : (G.setGroundedLapMatrix w B *ᵥ
      (fun y : {y : V // y ∉ B} ↦
        f y.1 / (vertexConductance (G.weightedConductance w) a.1 * esc))) x =
      (∑ y : {y : V // y ∉ B}, G.edgeWeightedLapMatrix w x.1 y.1 * f y.1) /
        (vertexConductance (G.weightedConductance w) a.1 * esc) := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_div_assoc]
  change (G.setGroundedLapMatrix w B *ᵥ (fun y : {y : V // y ∉ B} ↦
    f y.1 / (vertexConductance (G.weightedConductance w) a.1 * esc))) x = _
  rw [hmul, hrow]; by_cases hxa : x = a
  · subst hxa
    rw [show f x.1 = 1 from κ.hitBeforeProb_of_mem_left (measurableSet_singleton x.1)
        B.to_countable.measurableSet (Set.mem_singleton x.1) x.2,
      one_sub_sum_hitBeforeProb_eq_escape κ x.2 hhitAB, div_self hpos.ne', Pi.single_eq_same]
  · have hharm : f x.1 = ∑ y : V, (κ x.1).real {y} * f y := by
      dsimp only [f]
      rw [κ.hitBeforeProb_eq_integral (measurableSet_singleton a.1) B.to_countable.measurableSet
        (by simp [show x.1 ≠ a.1 from fun h ↦ hxa (Subtype.ext h), x.2]),
        integral_fintype Integrable.of_finite]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_eq_mul]
    rw [hharm, sub_self, mul_zero, zero_div, Pi.single_eq_of_ne hxa]

/-- **Grounded Laplacian Cramer--escape factorization** for nonempty `B ⊆ V` and `a ∉ B`. -/
theorem det_groundedLapMatrix_insert [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {B : Set V} [DecidablePred (· ∈ B)]
    (hB : B.Nonempty) {a : V} (haB : a ∉ B) :
    (G.setGroundedLapMatrix w B).det =
      vertexConductance (G.weightedConductance w) a *
        (markovChainLaw (Measure.dirac a) (conductanceKernel (G.weightedConductance w))).real
          {ω | hittingAfter (fun k ω ↦ ω k) B 0 ω < hittingAfter (fun k ω ↦ ω k) {a} 1 ω} *
        (G.setGroundedLapMatrix w (insert a B)).det := by
  let c := G.weightedConductance w; let κ := conductanceKernel c
  let a' : {x : V // x ∉ B} := ⟨a, haB⟩
  let esc := (markovChainLaw (Measure.dirac a) κ).real
    {ω | hittingAfter (fun k ω ↦ ω k) B 0 ω < hittingAfter (fun k ω ↦ ω k) {a} 1 ω}
  let M := G.setGroundedLapMatrix w B
  let u : {x : V // x ∉ B} → ℝ := fun x ↦ κ.hitBeforeProb {a} B x.1 / (vertexConductance c a * esc)
  have hMu : M *ᵥ u = Pi.single a' 1 := groundedLapMatrix_mulVec_hitBefore hG hw hB a'
  have hcoord : M.det * u a' = M.adjugate a' a' := by
    have h1 := congrFun (hMu ▸ (show M.adjugate *ᵥ (M *ᵥ u) = M.det • u by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec])) a'
    rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul] at h1; exact h1.symm
  have hua' : u a' = (vertexConductance c a * esc)⁻¹ := by
    simp [u, a', κ.hitBeforeProb_of_mem_left (measurableSet_singleton a)
      B.to_countable.measurableSet (Set.mem_singleton a) haB, one_div]
  have hpos := vertexConductance_mul_escape_pos hG hw hB haB
  let eIns : {x : {y : V // y ∉ B} // x ≠ a'} ≃ {x : V // x ∉ insert a B} :=
    ⟨fun x ↦ ⟨x.1.1, fun h ↦ (Set.mem_insert_iff.mp h).elim
        (fun hx ↦ x.2 (Subtype.ext hx)) x.1.2⟩,
     fun x ↦ ⟨⟨x.1, fun hxB ↦ x.2 (Set.mem_insert_of_mem a hxB)⟩,
        fun h ↦ x.2 (Set.mem_insert_iff.mpr (Or.inl (congrArg Subtype.val h)))⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hua', show M.adjugate a' a' = (G.setGroundedLapMatrix w (insert a B)).det by
    rw [Matrix.adjugate_apply, det_updateRow_single_self,
      show M.submatrix (Subtype.val : {x : {y : V // y ∉ B} // x ≠ a'} → {y : V // y ∉ B})
        Subtype.val = (G.setGroundedLapMatrix w (insert a B)).submatrix eIns eIns from
        Matrix.ext fun _ _ ↦ rfl, Matrix.det_submatrix_equiv_self eIns]] at hcoord
  have hEq := congrArg (fun t ↦ (vertexConductance c a * esc) * t) hcoord
  rwa [mul_left_comm, mul_inv_cancel₀ hpos.ne', mul_one] at hEq

/-- Every grounded Laplacian determinant `det(L_{G, w}[Bᶜ])` for nonempty `B ⊆ V` is positive. -/
theorem det_groundedLapMatrix_pos [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {B : Set V} [DecidablePred (· ∈ B)]
    (hB : B.Nonempty) : 0 < (G.setGroundedLapMatrix w B).det := by
  obtain ⟨r, hr⟩ := hB; let S : Finset V := Finset.univ.filter fun x ↦ x ∈ B ∧ x ≠ r
  rw [groundedLapMatrix_det_congr G w (by
    ext x; simp only [S, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun hx ↦ by by_cases hxr : x = r <;> simp [hxr, hx],
      fun h ↦ h.elim (fun hxr ↦ hxr ▸ hr) And.left⟩ : B = insert r (S : Set V))]
  induction S using Finset.induction_on with
  | empty =>
    rw [groundedLapMatrix_det_congr G w (by simp : insert r ((∅ : Finset V) : Set V) = {r}),
      det_groundedLapMatrix_singleton]
    exact hG.spanningTreePartitionFun_pos hw
  | @insert a s has ih =>
    by_cases har : a = r
    · subst har
      rw [groundedLapMatrix_det_congr G w (by ext x; simp :
        insert a ((insert a s : Finset V) : Set V) = insert a (s : Set V))]; exact ih
    · have ha_not : a ∉ insert r (s : Set V) := by simp [har, has]
      have hfac := det_groundedLapMatrix_insert hG hw ⟨r, Set.mem_insert r _⟩ ha_not
      have hpos_fac := vertexConductance_mul_escape_pos hG hw ⟨r, Set.mem_insert r _⟩ ha_not
      rw [groundedLapMatrix_det_congr G w (by ext x; simp [or_left_comm] :
        insert r ((insert a s : Finset V) : Set V) = insert a (insert r (s : Set V)))]
      nlinarith

/-- **Kirchhoff's weighted edge-inclusion theorem (escape-probability form).** -/
theorem wustEdgeProb_eq_div_escape {G : SimpleGraph V} (hG : G.Connected) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) {u v : V} (huv : G.Adj u v) :
    G.wustEdgeProb w s(u, v) =
      w s(u, v) / (vertexConductance (G.weightedConductance w) u *
        (markovChainLaw (Measure.dirac u) (conductanceKernel (G.weightedConductance w))).real
          {ω | hittingAfter (fun k ω ↦ ω k) {v} 0 ω < hittingAfter (fun k ω ↦ ω k) {u} 1 ω}) := by
  classical
  have hpath := det_groundedLapMatrix_path G w
    (Walk.IsPath.cons Walk.IsPath.nil (by simp [huv.ne]) : huv.toWalk.IsPath)
  have hsum_eq : (∑ T ∈ G.spanningTrees,
        @ite ℝ (huv.toWalk.edgeSet ⊆ T.edgeSet) (Classical.propDecidable _)
          (T.spanningTreeWeight w) 0) =
      ∑ T ∈ G.spanningTrees,
        @ite ℝ (s(u, v) ∈ T.edgeSet) (Classical.propDecidable _) (T.spanningTreeWeight w) 0 :=
    Finset.sum_congr rfl fun T _ ↦
      if_congr (by simp [Walk.edgeSet_cons, Walk.edgeSet_nil]) rfl rfl
  rw [show (∏ e ∈ huv.toWalk.edges.toFinset, w e) = w s(u, v) by simp [Walk.edges_cons],
    groundedLapMatrix_det_congr G w (by ext x; simp :
      ({x : V | x ∈ huv.toWalk.support} : Set V) = insert u {v}), hsum_eq] at hpath
  have hdet_pos : 0 < (G.setGroundedLapMatrix w (insert u {v})).det :=
    det_groundedLapMatrix_pos hG hw ⟨v, Or.inr rfl⟩
  have hfac := det_groundedLapMatrix_insert hG hw (Set.singleton_nonempty v)
    (Set.mem_singleton_iff.not.mpr huv.ne)
  rw [det_groundedLapMatrix_singleton] at hfac
  have hpos_esc := vertexConductance_mul_escape_pos hG hw (Set.singleton_nonempty v)
    (Set.mem_singleton_iff.not.mpr huv.ne)
  rw [wustEdgeProb_def, ← hpath, hfac]; field_simp [hpos_esc.ne', hdet_pos.ne']

/-- **Kirchhoff's weighted effective-resistance theorem.** -/
theorem wustEdgeProb_eq_mul_effectiveResistance {G : SimpleGraph V} (hG : G.Connected)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {u v : V} (huv : G.Adj u v) :
    G.wustEdgeProb w s(u, v) =
      w s(u, v) * ProbabilityTheory.effectiveResistance (G.weightedConductance w) u v := by
  rw [wustEdgeProb_eq_div_escape hG hw huv,
    ← effectiveConductance_singleton_eq_mul_escape (isConductanceNetwork_weightedConductance G w)
      (Set.mem_singleton_iff.not.mpr huv.ne)
      (fun x ↦ hittingAfter_ne_top_weightedConductance hG hw ⟨v, Or.inr rfl⟩ x),
    ProbabilityTheory.effectiveResistance_def, div_eq_mul_inv]

/-- **Maximum-degree lower bound on WUST edge inclusion** for `0 < w ≤ 1` on `G.edgeSet`. -/
theorem wustEdgeProb_ge_div_maxDegree {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {w : Sym2 V → ℝ} (hw_pos : ∀ e ∈ G.edgeSet, 0 < w e) (hw_le : ∀ e ∈ G.edgeSet, w e ≤ 1)
    {u v : V} (huv : G.Adj u v) :
    w s(u, v) / (G.maxDegree : ℝ) ≤ G.wustEdgeProb w s(u, v) := by
  rw [wustEdgeProb_eq_div_escape hG hw_pos huv]
  refine div_le_div_of_nonneg_left (hw_pos _ (G.mem_edgeSet.mpr huv)).le
    (vertexConductance_mul_escape_pos hG hw_pos (Set.singleton_nonempty v)
      (Set.mem_singleton_iff.not.mpr huv.ne)) ?_
  exact (mul_le_mul_of_nonneg_left measureReal_le_one (vertexConductance_nonneg _ u)).trans
    ((mul_one _).le.trans (vertexConductance_weightedConductance_le_maxDegree G hw_le u))

end GroundedCramerAndKirchhoff

section Witnesses

/-- Negative witness: the disconnected graph `⊥ : SimpleGraph (Fin 2)` has no spanning trees. -/
theorem spanningTrees_bot_fin_two : (⊥ : SimpleGraph (Fin 2)).spanningTrees = ∅ :=
  spanningTrees_eq_empty_of_not_connected fun h ↦ by
    obtain ⟨p⟩ := h.preconnected 0 1; cases p with | cons hadj _ => exact hadj

private lemma weightedLapMatrix_top_fin_three_self (x : Fin 3) :
    (⊤ : SimpleGraph (Fin 3)).edgeWeightedLapMatrix (fun _ ↦ 1) x x = 2 := by
  rw [weightedLapMatrix_apply_self, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (by fin_cases x <;> decide : ((⊤ : SimpleGraph (Fin 3)).neighborFinset x).card = 2)

/-- Concrete witness: `⊤ : SimpleGraph (Fin 3)` has `3` spanning trees. -/
theorem spanningTrees_top_fin_three_card : (⊤ : SimpleGraph (Fin 3)).spanningTrees.card = 3 := by
  have hdet := det_groundedLapMatrix_singleton (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) 0
  rw [spanningTreePartitionFun_one] at hdet
  let e2 : Fin 2 ≃ {x : Fin 3 // x ∉ ({0} : Set (Fin 3))} :=
    ⟨fun i ↦ if i = 0 then ⟨1, by simp⟩ else ⟨2, by simp⟩, fun x ↦ if x.1 = 1 then 0 else 1,
     fun i ↦ by fin_cases i <;> rfl,
     fun ⟨x, hx⟩ ↦ by fin_cases x <;> [exact absurd (Set.mem_singleton 0) hx; rfl; rfl]⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    ((⊤ : SimpleGraph (Fin 3)).setGroundedLapMatrix (fun _ ↦ 1) {0}).submatrix e2 e2
  have hA : A.det = ((⊤ : SimpleGraph (Fin 3)).spanningTrees.card : ℝ) := by
    rw [Matrix.det_submatrix_equiv_self e2, hdet]
  rw [Matrix.det_fin_two] at hA; have h00 : A 0 0 = 2 := weightedLapMatrix_top_fin_three_self 1
  have h11 : A 1 1 = 2 := weightedLapMatrix_top_fin_three_self 2
  have hoff : ∀ {x y : Fin 3}, x ≠ y →
      (⊤ : SimpleGraph (Fin 3)).edgeWeightedLapMatrix (fun _ ↦ 1) x y = -1 := fun h ↦ by
    rw [edgeWeightedLapMatrix_apply_of_ne _ _ h]; simp [h]
  have h01 : A 0 1 = -1 := hoff (by decide); have h10 : A 1 0 = -1 := hoff (by decide)
  rw [h00, h11, h01, h10] at hA
  exact_mod_cast (by linarith : ((⊤ : SimpleGraph (Fin 3)).spanningTrees.card : ℝ) = 3)

/-- Concrete witness: under unit weights on `⊤ : SimpleGraph (Fin 3)`, `wustEdgeProb = 2 / 3`. -/
theorem wustEdgeProb_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).wustEdgeProb (fun _ ↦ 1) s(0, 2) = 2 / 3 := by
  have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by decide
  have hp := det_groundedLapMatrix_path (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1)
    (Walk.IsPath.cons Walk.IsPath.nil (by decide) : hadj.toWalk.IsPath)
  let _ : Unique {x : Fin 3 // x ∉ ({x | x ∈ hadj.toWalk.support} : Set (Fin 3))} :=
    { default := ⟨1, by simp [Walk.support_cons]⟩
      uniq := fun ⟨x, hx⟩ ↦ by fin_cases x <;> simp [Walk.support_cons] at hx ⊢ }
  rw [wustEdgeProb_eq_wustPathProb_adj _ hadj, wustPathProb_def, ← hp, Matrix.det_unique,
    show ((⊤ : SimpleGraph (Fin 3)).setGroundedLapMatrix (fun _ ↦ 1)
      {x | x ∈ hadj.toWalk.support}) default default = 2 from
        weightedLapMatrix_top_fin_three_self 1,
    spanningTreePartitionFun_one, spanningTrees_top_fin_three_card]; simp

end Witnesses

end SimpleGraph

end
