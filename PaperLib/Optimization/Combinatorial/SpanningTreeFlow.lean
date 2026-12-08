module

public import PaperLib.Optimization.Combinatorial.SpanningTree
public import Mathlib.Basic.Real.Basic

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Single-Commodity Flow Formulations for Spanning Trees

This module develops the single-commodity flow (SCF) extended integer and linear programming
formulations for spanning trees on finite simple graphs `G : SimpleGraph V` (`s : V` fixed root):

1. **Discrete flow conservation and cut divergence on `G.Dart`**: `SimpleGraph.dartNetInflow`,
   linearity (`dartNetInflow_zero`, `dartNetInflow_add`), the cut-flow divergence identity
   `SimpleGraph.sum_dartNetInflow_eq_cut_sub`, and global balance
   `SimpleGraph.sum_dartNetInflow_univ`.
2. **Root demand and SCF constraints**: `SimpleGraph.rootFlowDemand` (`-(|V| - 1)` at `s`, `+1`
   elsewhere), `SimpleGraph.IsRootedFlowConserving`, `SimpleGraph.IsDartCapacityCoupled`,
   `SimpleGraph.IsBinaryOn`, `SimpleGraph.IsSpanningTreeFlowFeasible`,
   `SimpleGraph.IsSpanningTreeLpFeasible`, support/active edge finsets
   (`SimpleGraph.activeEdgeFinset`, `SimpleGraph.activeSupportFinset`), `{0, 1}`-indicators
   (`SimpleGraph.edgeIndicator`), and linear edge objectives (`SimpleGraph.edgeCostSum`).
3. **Forward construction (`treeFlow`)**: every spanning tree `T` of `G` induces a nonnegative,
   unidirectional, capacity-coupled, rooted flow-conserving dart flow `G.treeFlow T s` sending
   subtree cardinalities away from `s` (`SimpleGraph.isSpanningTreeFlowFeasible_treeFlow`).
4. **Cut-set connectedness, spanning tree extraction, and flow cancellation**: any LP-feasible pair
   `(x, y)` has a connected positive-support subgraph
   (`SimpleGraph.connected_fromEdgeSet_activeSupportFinset`), so any integer-feasible `(x, y)`
   contains a spanning tree `T ⊆ G.activeEdgeFinset y` (extracted via
   `SimpleGraph.Connected.isSpanningTree_kruskalFinset`), with equality
   `PaperLib.SimpleGraph.IsSpanningTree G (G.activeEdgeFinset y)` under
   `|activeEdgeFinset y| = |V| - 1`, `∑ y = |V| - 1`, or strict positivity of edge costs at an
   integer optimum; opposite-arc cancellation `SimpleGraph.cancelOppositeFlow` enforces
   unidirectionality while preserving feasibility.
5. **Separation witnesses on `Fin 3` ($K_3$)**: integer and real optimal witnesses for
   `optSpanningTreeFinThree` (cost `3`), a cyclic feasible (and zero-cost optimal) witness `y ≡ 1`
   whose active subgraph is not a tree, and a fractional LP witness `y ≡ 1/2` with
   `∑ y = 3/2 < 2 = |V| - 1`.

## Main declarations

* `SimpleGraph.dartNetInflow`, `SimpleGraph.dartNetInflow_def`, `SimpleGraph.dartNetInflow_zero`,
  `SimpleGraph.dartNetInflow_add`, `SimpleGraph.sum_dartNetInflow_eq_cut_sub`,
  `SimpleGraph.sum_dartNetInflow_univ`.
* `SimpleGraph.rootFlowDemand`, `SimpleGraph.rootFlowDemand_def`, `SimpleGraph.rootFlowDemand_self`,
  `SimpleGraph.rootFlowDemand_of_ne`, `SimpleGraph.sum_rootFlowDemand_eq_zero`,
  `SimpleGraph.IsRootedFlowConserving`, `SimpleGraph.IsDartCapacityCoupled`,
  `SimpleGraph.isDartCapacityCoupled_iff_forall_edge`,
  `SimpleGraph.isDartCapacityCoupled_iff_forall_adj`, `SimpleGraph.IsBinaryOn`,
  `SimpleGraph.IsSpanningTreeFlowFeasible`, `SimpleGraph.IsSpanningTreeLpFeasible`,
  `SimpleGraph.IsSpanningTreeFlowFeasible.isSpanningTreeLpFeasible`,
  `SimpleGraph.activeEdgeFinset`, `SimpleGraph.activeSupportFinset`,
  `SimpleGraph.activeEdgeFinset_eq_activeSupportFinset`, `SimpleGraph.edgeIndicator`,
  `SimpleGraph.edgeCostSum`, `SimpleGraph.edgeCostSum_edgeIndicator`.
* `SimpleGraph.treeFlow`, `SimpleGraph.treeFlow_def`, `SimpleGraph.treeFlow_nonneg`,
  `SimpleGraph.treeFlow_eq_zero_of_notMem`, `SimpleGraph.treeFlow_complement_symm`,
  `SimpleGraph.isDartCapacityCoupled_treeFlow_edgeIndicator`,
  `SimpleGraph.isRootedFlowConserving_treeFlow`, `SimpleGraph.isSpanningTreeFlowFeasible_treeFlow`.
* `SimpleGraph.connected_fromEdgeSet_activeSupportFinset`,
  `SimpleGraph.connected_fromEdgeSet_activeEdgeFinset`,
  `SimpleGraph.exists_isSpanningTree_subset_activeEdgeFinset`,
  `SimpleGraph.exists_isSpanningTree_subset_and_cost_le`,
  `SimpleGraph.isSpanningTree_activeEdgeFinset_of_card_eq`,
  `SimpleGraph.isSpanningTree_activeEdgeFinset_of_sum_eq`,
  `SimpleGraph.isSpanningTree_activeEdgeFinset_of_isMinCost_of_pos`,
  `SimpleGraph.connected_iff_exists_isSpanningTreeFlowFeasible`,
  `SimpleGraph.cancelOppositeFlow`, `SimpleGraph.cancelOppositeFlow_unidirectional`,
  `SimpleGraph.isSpanningTreeFlowFeasible_cancelOppositeFlow`.
* `SimpleGraph.cyclicWitnessFlowFinThree`,
  `SimpleGraph.exists_isSpanningTreeFlowFeasible_opt_fin_three`,
  `SimpleGraph.exists_isSpanningTreeFlowFeasible_not_isTree_fin_three`,
  `SimpleGraph.exists_isSpanningTreeLpFeasible_fractional_fin_three`.
-/

@[expose] public section

open scoped BigOperators

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### Discrete flow conservation and cut divergence on `G.Dart` -/

section FlowConservation

variable {V R : Type*} [DecidableEq V] [AddCommGroup R]

/-- Net inflow of a dart flow `x : G.Dart → R` at vertex `v`: total incoming dart flow minus
total outgoing dart flow. -/
def dartNetInflow (G : SimpleGraph V) [Fintype G.Dart] (x : G.Dart → R) (v : V) : R :=
  (∑ d : G.Dart, if d.snd = v then x d else 0) - (∑ d : G.Dart, if d.fst = v then x d else 0)

/-- Definitional formula for `SimpleGraph.dartNetInflow`. -/
theorem dartNetInflow_def (G : SimpleGraph V) [Fintype G.Dart] (x : G.Dart → R) (v : V) :
    G.dartNetInflow x v = (∑ d : G.Dart, if d.snd = v then x d else 0) -
      (∑ d : G.Dart, if d.fst = v then x d else 0) := rfl

/-- The zero dart flow has zero net inflow at every vertex. -/
@[simp, grind =] theorem dartNetInflow_zero (G : SimpleGraph V) [Fintype G.Dart] (v : V) :
    G.dartNetInflow (0 : G.Dart → R) v = 0 := by simp [dartNetInflow_def]

/-- Net inflow is additive in the dart flow vector. -/
@[simp, grind =] theorem dartNetInflow_add (G : SimpleGraph V) [Fintype G.Dart]
    (x₁ x₂ : G.Dart → R) (v : V) :
    G.dartNetInflow (x₁ + x₂) v = G.dartNetInflow x₁ v + G.dartNetInflow x₂ v := by
  have hsplit : ∀ (p : G.Dart → Prop) [DecidablePred p],
      (∑ d : G.Dart, if p d then (x₁ + x₂) d else 0) =
        (∑ d : G.Dart, if p d then x₁ d else 0) + (∑ d : G.Dart, if p d then x₂ d else 0) := by
    intro p _; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ ↦ by by_cases hp : p d <;> simp [hp]
  rw [dartNetInflow_def, dartNetInflow_def, dartNetInflow_def, hsplit, hsplit]; abel

/-- **Cut-Flow Divergence Identity**: for any vertex subset `C : Finset V`, summing the net
inflow of `x` over `C` cancels internal darts and equals total flow entering `C` minus total
flow leaving `C`. -/
theorem sum_dartNetInflow_eq_cut_sub (G : SimpleGraph V) [Fintype G.Dart] (x : G.Dart → R)
    (C : Finset V) : ∑ v ∈ C, G.dartNetInflow x v =
      (∑ d : G.Dart, if d.fst ∉ C ∧ d.snd ∈ C then x d else 0) -
        (∑ d : G.Dart, if d.fst ∈ C ∧ d.snd ∉ C then x d else 0) := by
  simp only [dartNetInflow_def, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (s := C)]
  have hin : (∑ d : G.Dart, ∑ v ∈ C, if d.snd = v then x d else 0) =
      (∑ d : G.Dart, if d.fst ∈ C ∧ d.snd ∈ C then x d else 0) +
        (∑ d : G.Dart, if d.fst ∉ C ∧ d.snd ∈ C then x d else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases h1 : d.fst ∈ C <;> by_cases h2 : d.snd ∈ C <;> simp [h1, h2]
  have hout : (∑ d : G.Dart, ∑ v ∈ C, if d.fst = v then x d else 0) =
      (∑ d : G.Dart, if d.fst ∈ C ∧ d.snd ∈ C then x d else 0) +
        (∑ d : G.Dart, if d.fst ∈ C ∧ d.snd ∉ C then x d else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases h1 : d.fst ∈ C <;> by_cases h2 : d.snd ∈ C <;> simp [h1, h2]
  rw [hin, hout, add_sub_add_left_eq_sub]

/-- Summing net inflow over all vertices of a finite graph yields `0`. -/
theorem sum_dartNetInflow_univ [Fintype V] (G : SimpleGraph V) [Fintype G.Dart]
    (x : G.Dart → R) : ∑ v : V, G.dartNetInflow x v = 0 := by
  simpa using G.sum_dartNetInflow_eq_cut_sub x Finset.univ

end FlowConservation

/-! ### Root demand and single-commodity flow (SCF) constraints -/

section RootDemand

/-- Rooted spanning-tree flow demand at vertex `v` for root `s`: `-(|V| - 1)` at `s` and `+1`
at every `v ≠ s`. -/
def rootFlowDemand (V : Type*) [Fintype V] [DecidableEq V] (R : Type*) [Ring R] (s v : V) : R :=
  if v = s then -((Fintype.card V - 1 : ℕ) : R) else 1

/-- Definitional formula for `SimpleGraph.rootFlowDemand`. -/
theorem rootFlowDemand_def (V : Type*) [Fintype V] [DecidableEq V] (R : Type*) [Ring R]
    (s v : V) : rootFlowDemand V R s v = if v = s then -((Fintype.card V - 1 : ℕ) : R) else 1 := rfl

/-- At the root `s`, `rootFlowDemand V R s s = -(|V| - 1)`. -/
@[simp, grind =] theorem rootFlowDemand_self (V : Type*) [Fintype V] [DecidableEq V] (R : Type*)
    [Ring R] (s : V) : rootFlowDemand V R s s = -((Fintype.card V - 1 : ℕ) : R) := by
  simp [rootFlowDemand_def]

/-- At any non-root vertex `v ≠ s`, `rootFlowDemand V R s v = 1`. -/
@[simp, grind =] theorem rootFlowDemand_of_ne (V : Type*) [Fintype V] [DecidableEq V] (R : Type*)
    [Ring R] {s v : V} (hv : v ≠ s) : rootFlowDemand V R s v = 1 := by
  simp [rootFlowDemand_def, hv]

/-- Root demands are globally balanced: `∑ v : V, rootFlowDemand V R s v = 0`. -/
theorem sum_rootFlowDemand_eq_zero (V : Type*) [Fintype V] [DecidableEq V] (R : Type*) [Ring R]
    (s : V) : ∑ v : V, rootFlowDemand V R s v = 0 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s), rootFlowDemand_self]
  have hsum : ∑ v ∈ Finset.univ.erase s, rootFlowDemand V R s v =
      ((Fintype.card V - 1 : ℕ) : R) := by
    calc
      ∑ v ∈ Finset.univ.erase s, rootFlowDemand V R s v
        = ∑ _v ∈ Finset.univ.erase s, (1 : R) :=
          Finset.sum_congr rfl fun v hv ↦ rootFlowDemand_of_ne V R (Finset.ne_of_mem_erase hv)
      _ = ((Finset.univ.erase s).card : R) := by simp
      _ = ((Fintype.card V - 1 : ℕ) : R) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ]
  rw [hsum, neg_add_cancel]

end RootDemand

section ScfPredicates

variable {V R : Type*}

/-- A dart flow `x : G.Dart → R` is *rooted flow-conserving* at root `s` if every vertex `v`
receives net inflow `rootFlowDemand V R s v` (`-(|V| - 1)` at `s` and `+1` at all `v ≠ s`). -/
def IsRootedFlowConserving (G : SimpleGraph V) [Fintype V] [DecidableEq V] [Fintype G.Dart]
    [Ring R] (s : V) (x : G.Dart → R) : Prop :=
  ∀ v : V, G.dartNetInflow x v = rootFlowDemand V R s v

/-- Definitional equality for `SimpleGraph.IsRootedFlowConserving`. -/
theorem isRootedFlowConserving_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [Fintype G.Dart]
    [Ring R] (s : V) (x : G.Dart → R) :
    G.IsRootedFlowConserving s x = (∀ v : V, G.dartNetInflow x v = rootFlowDemand V R s v) := rfl

/-- Characterization of `SimpleGraph.IsRootedFlowConserving`. -/
@[simp, grind =] theorem isRootedFlowConserving_iff {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [Fintype G.Dart] [Ring R] {s : V} {x : G.Dart → R} :
    G.IsRootedFlowConserving s x ↔ ∀ v : V, G.dartNetInflow x v = rootFlowDemand V R s v := Iff.rfl

/-- A dart flow `x : G.Dart → R` is *capacity-coupled* to an edge vector `y : Sym2 V → R` if
`x d ≤ (|V| - 1) * y d.edge` for every dart `d : G.Dart`. -/
def IsDartCapacityCoupled (G : SimpleGraph V) [Fintype V] [Ring R] [LE R]
    (x : G.Dart → R) (y : Sym2 V → R) : Prop :=
  ∀ d : G.Dart, x d ≤ ((Fintype.card V - 1 : ℕ) : R) * y d.edge

/-- Definitional equality for `SimpleGraph.IsDartCapacityCoupled`. -/
theorem isDartCapacityCoupled_def (G : SimpleGraph V) [Fintype V] [Ring R] [LE R]
    (x : G.Dart → R) (y : Sym2 V → R) : G.IsDartCapacityCoupled x y =
      (∀ d : G.Dart, x d ≤ ((Fintype.card V - 1 : ℕ) : R) * y d.edge) := rfl

/-- Characterization of `SimpleGraph.IsDartCapacityCoupled`. -/
@[simp, grind =] theorem isDartCapacityCoupled_iff {G : SimpleGraph V} [Fintype V] [Ring R] [LE R]
    {x : G.Dart → R} {y : Sym2 V → R} : G.IsDartCapacityCoupled x y ↔
      ∀ d : G.Dart, x d ≤ ((Fintype.card V - 1 : ℕ) : R) * y d.edge := Iff.rfl

/-- Edge-indexed form of dart capacity coupling over `G.edgeFinset`. -/
theorem isDartCapacityCoupled_iff_forall_edge (G : SimpleGraph V) [Fintype V] [Fintype G.edgeSet]
    [Ring R] [LE R] {x : G.Dart → R} {y : Sym2 V → R} : G.IsDartCapacityCoupled x y ↔
      ∀ e ∈ G.edgeFinset, ∀ d : G.Dart, d.edge = e →
        x d ≤ ((Fintype.card V - 1 : ℕ) : R) * y e :=
  ⟨fun h _ _ d hde ↦ hde ▸ h d, fun h d ↦ h d.edge (mem_edgeFinset.mpr d.edge_mem) d rfl⟩

/-- Adjacency-indexed form of dart capacity coupling over `G.Adj u v`. -/
theorem isDartCapacityCoupled_iff_forall_adj (G : SimpleGraph V) [Fintype V] [Ring R] [LE R]
    {x : G.Dart → R} {y : Sym2 V → R} : G.IsDartCapacityCoupled x y ↔
      ∀ ⦃u v : V⦄ (hadj : G.Adj u v),
        x ⟨(u, v), hadj⟩ ≤ ((Fintype.card V - 1 : ℕ) : R) * y s(u, v) :=
  ⟨fun h _ _ hadj ↦ h ⟨(_, _), hadj⟩, fun h ⟨⟨_, _⟩, hadj⟩ ↦ h hadj⟩

/-- An edge vector `y : Sym2 V → R` is *binary on* `E : Finset (Sym2 V)` if every `e ∈ E`
satisfies `y e = 0 ∨ y e = 1`. -/
def IsBinaryOn [Zero R] [One R] (E : Finset (Sym2 V)) (y : Sym2 V → R) : Prop :=
  ∀ e ∈ E, y e = 0 ∨ y e = 1

/-- Definitional equality for `SimpleGraph.IsBinaryOn`. -/
theorem isBinaryOn_def [Zero R] [One R] (E : Finset (Sym2 V)) (y : Sym2 V → R) :
    IsBinaryOn E y = (∀ e ∈ E, y e = 0 ∨ y e = 1) := rfl

/-- Characterization of `SimpleGraph.IsBinaryOn`. -/
@[simp, grind =] theorem isBinaryOn_iff [Zero R] [One R] {E : Finset (Sym2 V)} {y : Sym2 V → R} :
    IsBinaryOn E y ↔ ∀ e ∈ E, y e = 0 ∨ y e = 1 := Iff.rfl

/-- A pair `(x, y)` is *spanning tree flow feasible* from root `s` if `x` is rooted
flow-conserving at `s`, capacity-coupled to `y`, nonnegative on all darts, and `y` is binary on
`G.edgeFinset`. -/
def IsSpanningTreeFlowFeasible (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Ring R] [LE R] (s : V) (x : G.Dart → R) (y : Sym2 V → R) : Prop :=
  G.IsRootedFlowConserving s x ∧ G.IsDartCapacityCoupled x y ∧
    (∀ d : G.Dart, 0 ≤ x d) ∧ IsBinaryOn G.edgeFinset y

/-- Definitional equality for `SimpleGraph.IsSpanningTreeFlowFeasible`. -/
theorem isSpanningTreeFlowFeasible_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Ring R] [LE R] (s : V) (x : G.Dart → R) (y : Sym2 V → R) :
    G.IsSpanningTreeFlowFeasible s x y = (G.IsRootedFlowConserving s x ∧
      G.IsDartCapacityCoupled x y ∧ (∀ d : G.Dart, 0 ≤ x d) ∧ IsBinaryOn G.edgeFinset y) := rfl

/-- Characterization of `SimpleGraph.IsSpanningTreeFlowFeasible`. -/
@[simp, grind =] theorem isSpanningTreeFlowFeasible_iff {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Ring R] [LE R] {s : V} {x : G.Dart → R} {y : Sym2 V → R} :
    G.IsSpanningTreeFlowFeasible s x y ↔ G.IsRootedFlowConserving s x ∧
      G.IsDartCapacityCoupled x y ∧ (∀ d : G.Dart, 0 ≤ x d) ∧ IsBinaryOn G.edgeFinset y := Iff.rfl

/-- A pair `(x, y)` is *LP feasible* for the single-commodity flow formulation from root `s` if
`x` is rooted flow-conserving at `s`, capacity-coupled to `y`, nonnegative on all darts, and
satisfies `0 ≤ y e ∧ y e ≤ 1` for every `e ∈ G.edgeFinset`. -/
def IsSpanningTreeLpFeasible (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Ring R] [LE R] (s : V) (x : G.Dart → R) (y : Sym2 V → R) : Prop :=
  G.IsRootedFlowConserving s x ∧ G.IsDartCapacityCoupled x y ∧
    (∀ d : G.Dart, 0 ≤ x d) ∧ ∀ e ∈ G.edgeFinset, 0 ≤ y e ∧ y e ≤ 1

/-- Definitional equality for `SimpleGraph.IsSpanningTreeLpFeasible`. -/
theorem isSpanningTreeLpFeasible_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Ring R] [LE R] (s : V) (x : G.Dart → R) (y : Sym2 V → R) :
    G.IsSpanningTreeLpFeasible s x y = (G.IsRootedFlowConserving s x ∧ G.IsDartCapacityCoupled x y ∧
      (∀ d : G.Dart, 0 ≤ x d) ∧ ∀ e ∈ G.edgeFinset, 0 ≤ y e ∧ y e ≤ 1) := rfl

/-- Characterization of `SimpleGraph.IsSpanningTreeLpFeasible`. -/
@[simp, grind =] theorem isSpanningTreeLpFeasible_iff {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Ring R] [LE R] {s : V} {x : G.Dart → R} {y : Sym2 V → R} :
    G.IsSpanningTreeLpFeasible s x y ↔ G.IsRootedFlowConserving s x ∧ G.IsDartCapacityCoupled x y ∧
      (∀ d : G.Dart, 0 ≤ x d) ∧ ∀ e ∈ G.edgeFinset, 0 ≤ y e ∧ y e ≤ 1 := Iff.rfl

/-- Every integer-feasible SCF pair `(x, y)` is LP-feasible. -/
theorem IsSpanningTreeFlowFeasible.isSpanningTreeLpFeasible {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Ring R] [PartialOrder R] [IsOrderedRing R]
    {s : V} {x : G.Dart → R} {y : Sym2 V → R} (h : G.IsSpanningTreeFlowFeasible s x y) :
    G.IsSpanningTreeLpFeasible s x y := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun e he ↦ ?_⟩
  rcases h.2.2.2 e he with h0 | h1 <;> [rw [h0]; rw [h1]] <;> simp [zero_le_one]

end ScfPredicates

section ActiveEdgeSupport

variable {V R : Type*}

/-- The finset of edges of `G` assigned value `1` by `y : Sym2 V → R`. -/
noncomputable def activeEdgeFinset (G : SimpleGraph V) [Fintype G.edgeSet] [One R]
    (y : Sym2 V → R) : Finset (Sym2 V) := by classical exact G.edgeFinset.filter (fun e ↦ y e = 1)

/-- Definitional formula for `SimpleGraph.activeEdgeFinset`. -/
theorem activeEdgeFinset_def (G : SimpleGraph V) [Fintype G.edgeSet] [One R]
    (y : Sym2 V → R) [DecidablePred fun e : Sym2 V ↦ y e = 1] :
    G.activeEdgeFinset y = G.edgeFinset.filter (fun e ↦ y e = 1) := by
  classical dsimp only [activeEdgeFinset]; exact Finset.filter_congr_decidable ..

/-- Membership characterization for `SimpleGraph.activeEdgeFinset`. -/
@[simp, grind =] theorem mem_activeEdgeFinset_iff {G : SimpleGraph V} [Fintype G.edgeSet] [One R]
    {y : Sym2 V → R} {e : Sym2 V} : e ∈ G.activeEdgeFinset y ↔ e ∈ G.edgeFinset ∧ y e = 1 := by
  classical rw [activeEdgeFinset_def, Finset.mem_filter]

/-- `G.activeEdgeFinset y` is a subset of `G.edgeFinset`. -/
theorem activeEdgeFinset_subset_edgeFinset (G : SimpleGraph V) [Fintype G.edgeSet] [One R]
    (y : Sym2 V → R) : G.activeEdgeFinset y ⊆ G.edgeFinset := fun _ he ↦
  (mem_activeEdgeFinset_iff.mp he).1

/-- The finset of edges of `G` assigned strictly positive value by `y : Sym2 V → R`. -/
noncomputable def activeSupportFinset (G : SimpleGraph V) [Fintype G.edgeSet] [Zero R] [LT R]
    (y : Sym2 V → R) : Finset (Sym2 V) := by classical exact G.edgeFinset.filter (fun e ↦ 0 < y e)

/-- Definitional formula for `SimpleGraph.activeSupportFinset`. -/
theorem activeSupportFinset_def (G : SimpleGraph V) [Fintype G.edgeSet] [Zero R] [LT R]
    (y : Sym2 V → R) [DecidablePred fun e : Sym2 V ↦ 0 < y e] :
    G.activeSupportFinset y = G.edgeFinset.filter (fun e ↦ 0 < y e) := by
  classical dsimp only [activeSupportFinset]; exact Finset.filter_congr_decidable ..

/-- Membership characterization for `SimpleGraph.activeSupportFinset`. -/
@[simp, grind =] theorem mem_activeSupportFinset_iff {G : SimpleGraph V} [Fintype G.edgeSet]
    [Zero R] [LT R] {y : Sym2 V → R} {e : Sym2 V} :
    e ∈ G.activeSupportFinset y ↔ e ∈ G.edgeFinset ∧ 0 < y e := by
  classical rw [activeSupportFinset_def, Finset.mem_filter]

/-- `G.activeSupportFinset y` is a subset of `G.edgeFinset`. -/
theorem activeSupportFinset_subset_edgeFinset (G : SimpleGraph V) [Fintype G.edgeSet] [Zero R]
    [LT R] (y : Sym2 V → R) : G.activeSupportFinset y ⊆ G.edgeFinset := fun _ he ↦
  (mem_activeSupportFinset_iff.mp he).1

/-- When `0 < (1 : R)`, `G.activeEdgeFinset y ⊆ G.activeSupportFinset y`. -/
theorem activeEdgeFinset_subset_activeSupportFinset (G : SimpleGraph V) [Fintype G.edgeSet]
    [Ring R] [PartialOrder R] [IsStrictOrderedRing R] (y : Sym2 V → R) :
    G.activeEdgeFinset y ⊆ G.activeSupportFinset y := fun _ he ↦
  let ⟨heG, he1⟩ := mem_activeEdgeFinset_iff.mp he
  mem_activeSupportFinset_iff.mpr ⟨heG, he1 ▸ zero_lt_one⟩

/-- When `y` is binary on `G.edgeFinset` and `0 < (1 : R)`, the `1`-edges and strictly positive
edges of `y` coincide. -/
theorem activeEdgeFinset_eq_activeSupportFinset {G : SimpleGraph V} [Fintype G.edgeSet]
    [Ring R] [PartialOrder R] [IsStrictOrderedRing R] {y : Sym2 V → R}
    (hbin : IsBinaryOn G.edgeFinset y) : G.activeEdgeFinset y = G.activeSupportFinset y := by
  refine Finset.Subset.antisymm (G.activeEdgeFinset_subset_activeSupportFinset y) fun e he ↦ ?_
  obtain ⟨heG, hepos⟩ := mem_activeSupportFinset_iff.mp he
  rcases hbin e heG with h0 | h1
  · exact absurd (h0 ▸ hepos) (lt_irrefl 0)
  · exact mem_activeEdgeFinset_iff.mpr ⟨heG, h1⟩

/-- `{0, 1}`-indicator vector of a finite edge set `T : Finset (Sym2 V)`. -/
def edgeIndicator [DecidableEq V] [Zero R] [One R] (T : Finset (Sym2 V)) (e : Sym2 V) : R :=
  if e ∈ T then 1 else 0

/-- Definitional equality for `SimpleGraph.edgeIndicator`. -/
theorem edgeIndicator_def [DecidableEq V] [Zero R] [One R] (T : Finset (Sym2 V)) :
    (edgeIndicator T : Sym2 V → R) = fun e ↦ if e ∈ T then 1 else 0 := rfl

/-- Pointwise evaluation of `SimpleGraph.edgeIndicator`. -/
@[simp, grind =] theorem edgeIndicator_apply [DecidableEq V] [Zero R] [One R] (T : Finset (Sym2 V))
    (e : Sym2 V) : (edgeIndicator T e : R) = if e ∈ T then 1 else 0 := rfl

/-- Any `{0, 1}`-indicator vector is binary on every finset `E`. -/
theorem isBinaryOn_edgeIndicator [DecidableEq V] [Zero R] [One R] (E T : Finset (Sym2 V)) :
    IsBinaryOn E (edgeIndicator T : Sym2 V → R) := fun e _ ↦ by by_cases he : e ∈ T <;> simp [he]

/-- When `(T : Set (Sym2 V)) ⊆ G.edgeSet` and `(1 : R) ≠ 0`,
`G.activeEdgeFinset (edgeIndicator T) = T`. -/
theorem activeEdgeFinset_edgeIndicator [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    [Zero R] [One R] [NeZero (1 : R)] {T : Finset (Sym2 V)}
    (hT : (T : Set (Sym2 V)) ⊆ G.edgeSet) :
    G.activeEdgeFinset (edgeIndicator T : Sym2 V → R) = T := by
  ext e
  rw [mem_activeEdgeFinset_iff, edgeIndicator_apply]
  refine ⟨fun ⟨_, he⟩ ↦ ?_, fun heT ↦ ⟨mem_edgeFinset.mpr (hT heT), ite_eq_left heT⟩⟩
  by_cases heT : e ∈ T
  · exact heT
  · rw [ite_eq_right heT] at he
    exact absurd he.symm one_ne_zero

/-- When `(T : Set (Sym2 V)) ⊆ G.edgeSet` and `0 < (1 : R)`,
`G.activeSupportFinset (edgeIndicator T) = T`. -/
theorem activeSupportFinset_edgeIndicator [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    [Ring R] [PartialOrder R] [IsStrictOrderedRing R] {T : Finset (Sym2 V)}
    (hT : (T : Set (Sym2 V)) ⊆ G.edgeSet) :
    G.activeSupportFinset (edgeIndicator T : Sym2 V → R) = T := by
  rw [← activeEdgeFinset_eq_activeSupportFinset (isBinaryOn_edgeIndicator G.edgeFinset T)]
  exact activeEdgeFinset_edgeIndicator hT

/-- Total edge cost `∑ e ∈ G.edgeFinset, c e * y e` of an edge vector `y : Sym2 V → R`. -/
def edgeCostSum (G : SimpleGraph V) [Fintype G.edgeSet] [Ring R] (c y : Sym2 V → R) : R :=
  ∑ e ∈ G.edgeFinset, c e * y e

/-- Definitional formula for `SimpleGraph.edgeCostSum`. -/
theorem edgeCostSum_def (G : SimpleGraph V) [Fintype G.edgeSet] [Ring R] (c y : Sym2 V → R) :
    G.edgeCostSum c y = ∑ e ∈ G.edgeFinset, c e * y e :=
  rfl

/-- Evaluating `G.edgeCostSum c` on the indicator of `T ⊆ G.edgeSet` recovers `∑ e ∈ T, c e`. -/
theorem edgeCostSum_edgeIndicator [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    [Ring R] (c : Sym2 V → R) {T : Finset (Sym2 V)} (hT : (T : Set (Sym2 V)) ⊆ G.edgeSet) :
    G.edgeCostSum c (edgeIndicator T) = ∑ e ∈ T, c e := by
  rw [edgeCostSum_def]
  have hsub : T ⊆ G.edgeFinset := fun e he ↦ mem_edgeFinset.mpr (hT he)
  calc
    ∑ e ∈ G.edgeFinset, c e * edgeIndicator T e
      = ∑ e ∈ G.edgeFinset, (if e ∈ T then c e else 0) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          by_cases he : e ∈ T <;> simp [he]
    _ = ∑ e ∈ T, c e := by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hsub]

/-- For a binary edge vector `y`, `G.edgeCostSum c y` equals `∑ e ∈ G.activeEdgeFinset y, c e`. -/
theorem edgeCostSum_eq_sum_activeEdgeFinset {G : SimpleGraph V} [Fintype G.edgeSet] [Ring R]
    [Nontrivial R] (c : Sym2 V → R) {y : Sym2 V → R} (hbin : IsBinaryOn G.edgeFinset y) :
    G.edgeCostSum c y = ∑ e ∈ G.activeEdgeFinset y, c e := by
  classical
  rw [edgeCostSum_def, activeEdgeFinset_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rcases hbin e he with h0 | h1
  · simp [h0, zero_ne_one]
  · simp [h1]

end ActiveEdgeSupport

/-! ### Tree-to-flow forward construction -/

section TreeToFlow

variable {V R : Type*} [Fintype V] [DecidableEq V]

/-- Canonical dart flow induced by a spanning tree `T` rooted at `s`: sends
`|(V, T).edgeSide d.snd d.fst|` units of flow along each tree dart `d` oriented away from `s`,
and `0` elsewhere. -/
noncomputable def treeFlow [Ring R] (G : SimpleGraph V) (T : Finset (Sym2 V)) (s : V)
    (d : G.Dart) : R := by
  classical exact
    if d.edge ∈ T ∧ s ∈ (fromEdgeSet (T : Set (Sym2 V))).edgeSide d.fst d.snd then
      ((fromEdgeSet (T : Set (Sym2 V))).edgeSide d.snd d.fst).card
    else 0

/-- Definitional formula for `SimpleGraph.treeFlow`. -/
theorem treeFlow_def [Ring R] (G : SimpleGraph V) (T : Finset (Sym2 V)) (s : V) (d : G.Dart)
    [Decidable (d.edge ∈ T ∧ s ∈ (fromEdgeSet (T : Set (Sym2 V))).edgeSide d.fst d.snd)] :
    (G.treeFlow T s d : R) =
      if d.edge ∈ T ∧ s ∈ (fromEdgeSet (T : Set (Sym2 V))).edgeSide d.fst d.snd then
        (((fromEdgeSet (T : Set (Sym2 V))).edgeSide d.snd d.fst).card : R)
      else 0 := by
  classical
  dsimp only [treeFlow]
  exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Every entry of `G.treeFlow T s` is nonnegative. -/
theorem treeFlow_nonneg [Ring R] [PartialOrder R] [IsOrderedRing R] (G : SimpleGraph V)
    (T : Finset (Sym2 V)) (s : V) (d : G.Dart) :
    0 ≤ (G.treeFlow T s d : R) := by
  classical
  rw [treeFlow_def]
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

/-- `G.treeFlow T s` vanishes on darts whose underlying edge does not belong to `T`. -/
theorem treeFlow_eq_zero_of_notMem [Ring R] {G : SimpleGraph V} {T : Finset (Sym2 V)} {s : V}
    {d : G.Dart} (hd : d.edge ∉ T) : (G.treeFlow T s d : R) = 0 := by
  classical
  rw [treeFlow_def, ite_eq_right (fun h ↦ hd h.1)]

/-- On any acyclic edge set `T`, `G.treeFlow T s` is unidirectional on every edge: at least one
of `d` and `d.symm` carries zero flow. -/
theorem treeFlow_complement_symm [Ring R] {G : SimpleGraph V} {T : Finset (Sym2 V)}
    (hT : (fromEdgeSet (T : Set (Sym2 V))).IsAcyclic) (s : V) (d : G.Dart) :
    (G.treeFlow T s d : R) = 0 ∨ (G.treeFlow T s d.symm : R) = 0 := by
  classical
  by_cases hd : d.edge ∈ T
  · have hadj : (fromEdgeSet (T : Set (Sym2 V))).Adj d.fst d.snd := by
      rw [fromEdgeSet_adj]; exact ⟨hd, d.fst_ne_snd⟩
    have hbr := isAcyclic_iff_forall_adj_isBridge.mp hT hadj
    by_cases hs : s ∈ (fromEdgeSet (T : Set (Sym2 V))).edgeSide d.fst d.snd
    · refine Or.inr ?_
      rw [treeFlow_def, ite_eq_right]
      rintro ⟨_, hs'⟩
      exact Finset.disjoint_left.mp hbr.disjoint_edgeSide hs hs'
    · refine Or.inl ?_
      rw [treeFlow_def, ite_eq_right (fun h ↦ hs h.2)]
  · exact Or.inl (treeFlow_eq_zero_of_notMem hd)

/-- On any acyclic edge set `T`, `G.treeFlow T s` is capacity-coupled to `edgeIndicator T`. -/
theorem isDartCapacityCoupled_treeFlow_edgeIndicator [Ring R] [PartialOrder R] [IsOrderedRing R]
    {G : SimpleGraph V} {T : Finset (Sym2 V)} (hT : (fromEdgeSet (T : Set (Sym2 V))).IsAcyclic)
    (s : V) :
    G.IsDartCapacityCoupled (G.treeFlow T s : G.Dart → R) (edgeIndicator T) := by
  classical
  intro d
  by_cases hd : d.edge ∈ T
  · rw [edgeIndicator_apply, ite_eq_left hd, mul_one, treeFlow_def]
    split_ifs with hcond
    · have hadj : (fromEdgeSet (T : Set (Sym2 V))).Adj d.fst d.snd := by
        rw [fromEdgeSet_adj]; exact ⟨hd, d.fst_ne_snd⟩
      have hbr := isAcyclic_iff_forall_adj_isBridge.mp hT hadj.symm
      have hsub : (fromEdgeSet (T : Set (Sym2 V))).edgeSide d.snd d.fst ⊆
          Finset.univ.erase d.fst := by
        intro x hx
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
        rintro rfl
        exact hbr.notMem_edgeSide hx
      have hcard : ((fromEdgeSet (T : Set (Sym2 V))).edgeSide d.snd d.fst).card ≤
          Fintype.card V - 1 := by
        simpa [Finset.card_erase_of_mem (Finset.mem_univ d.fst)] using Finset.card_le_card hsub
      exact Nat.mono_cast hcard
    · exact Nat.cast_nonneg _
  · rw [treeFlow_eq_zero_of_notMem hd, edgeIndicator_apply, ite_eq_right hd, mul_zero]

omit [DecidableEq V] in
private lemma isChild_iff_adj_and_mem_edgeSide {H : SimpleGraph V} (hH : H.IsTree) (s u v : V) :
    hH.IsChild s u v ↔ H.Adj u v ∧ s ∈ H.edgeSide u v := by
  refine ⟨fun hc ↦ ⟨hc.adj, ?_⟩, fun ⟨hadj, hs⟩ ↦ ?_⟩
  · have hnot : ∀ e ∈ (hH.uniquePath s u).edges, e ∉ ({s(u, v)} : Set (Sym2 V)) := by
      intro e he hmem
      obtain rfl := Set.mem_singleton_iff.mp hmem
      have hv_anc : hH.IsAncestor s v u :=
        (hH.isAncestor_def s v u).mpr ((hH.uniquePath s u).snd_mem_support_of_mem_edges he)
      exact hc.ne (hH.isAncestor_antisymm hc.isAncestor hv_anc)
    have hdel : (H.deleteEdges {s(u, v)}).Walk s u :=
      (hH.uniquePath s u).toDeleteEdges {s(u, v)} hnot
    exact mem_edgeSide.mpr hdel.reachable.symm
  · rcases (hH.adj_iff_isChild_or_isChild (o := s)).mp hadj with hc | hc
    · exact hc
    · have hs' : s ∈ H.edgeSide v u := by
        have hnot : ∀ e ∈ (hH.uniquePath s v).edges, e ∉ ({s(v, u)} : Set (Sym2 V)) := by
          intro e he hmem
          obtain rfl := Set.mem_singleton_iff.mp hmem
          have hu_anc : hH.IsAncestor s u v :=
            (hH.isAncestor_def s u v).mpr ((hH.uniquePath s v).snd_mem_support_of_mem_edges he)
          exact hc.ne (hH.isAncestor_antisymm hc.isAncestor hu_anc)
        exact mem_edgeSide.mpr (((hH.uniquePath s v).toDeleteEdges {s(v, u)} hnot).reachable.symm)
      have hbr := isAcyclic_iff_forall_adj_isBridge.mp hH.isAcyclic hadj
      exact absurd hs' (Finset.disjoint_left.mp hbr.disjoint_edgeSide hs)

omit [DecidableEq V] in
private lemma mem_edgeSide_iff_mem_sector_of_isChild {H : SimpleGraph V} (hH : H.IsTree)
    {s u v x : V} (hc : hH.IsChild s u v) : x ∈ H.edgeSide v u ↔ x ∈ hH.sector s v := by
  classical
  have hs : s ∈ H.edgeSide u v := ((isChild_iff_adj_and_mem_edgeSide hH s u v).mp hc).2
  have hbr := isAcyclic_iff_forall_adj_isBridge.mp hH.isAcyclic hc.adj
  have hcompl : (H.edgeSide u v)ᶜ = H.edgeSide v u := hbr.compl_edgeSide hH.connected.preconnected
  rw [← hcompl, Finset.mem_compl,
    ← (hH.uniquePath_isPath s x).mem_edges_iff_notMem_edgeSide hH.isAcyclic hs]
  refine ⟨fun he ↦ ?_, fun hx ↦ ?_⟩
  · rw [hH.mem_sector_iff, hH.isAncestor_def]
    exact (hH.uniquePath s x).snd_mem_support_of_mem_edges he
  · have hv_supp : v ∈ (hH.uniquePath s x).support :=
      (hH.isAncestor_def s v x).mp (hH.mem_sector_iff.mp hx)
    have happ := hH.uniquePath_append_of_mem_support hv_supp
    have hcat : (hH.uniquePath s u).concat hc.adj = hH.uniquePath s v :=
      (hH.isAcyclic.path_concat (hH.uniquePath_isPath s u) (hH.uniquePath_isPath s v)
        hc.adj hc.isAncestor).symm
    rw [← happ, ← hcat, Walk.edges_append, Walk.edges_concat, List.mem_append]
    exact Or.inl (by simp)

omit [Fintype V] [DecidableEq V] in
private lemma sum_children_card_sector_add_one [Finite V] {H : SimpleGraph V} (hH : H.IsTree)
    (s u : V) :
    (∑ c ∈ (Set.toFinite (hH.children s u)).toFinset,
        (Set.toFinite (hH.sector s c)).toFinset.card) + 1 =
      (Set.toFinite (hH.sector s u)).toFinset.card := by
  classical
  have := Fintype.ofFinite V
  let S : Finset V := (Set.toFinite (hH.sector s u)).toFinset
  let C : Finset V := (Set.toFinite (hH.children s u)).toFinset
  have h1 : ∑ c ∈ C, (Set.toFinite (hH.sector s c)).toFinset.card =
      ∑ c : hH.children s u, Fintype.card (hH.sector s c.1) := by
    have heq : (∑ c ∈ C, (Set.toFinite (hH.sector s c)).toFinset.card) =
        ∑ c ∈ C.attach, (Set.toFinite (hH.sector s c.1)).toFinset.card :=
      (Finset.sum_attach C (fun c ↦ (Set.toFinite (hH.sector s c)).toFinset.card)).symm
    rw [heq]
    refine Fintype.sum_equiv
      { toFun := fun c ↦ ⟨c.1, (Set.Finite.mem_toFinset _).mp c.2⟩
        invFun := fun c ↦ ⟨c.1, (Set.Finite.mem_toFinset _).mpr c.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl } _ _ fun c ↦ ?_
    simp
  have h2 : ∑ c : hH.children s u, Fintype.card (hH.sector s c.1) =
      Fintype.card {v : V // v ∈ hH.sector s u ∧ v ≠ u} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (hH.sigmaChildrenSectorEquiv s u)
  have h3 : Fintype.card {v : V // v ∈ hH.sector s u ∧ v ≠ u} = (S.erase u).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun v ↦ ⟨v.1, Finset.mem_erase.mpr ⟨v.2.2, (Set.Finite.mem_toFinset _).mpr v.2.1⟩⟩
        invFun := fun v ↦ ⟨v.1, (Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase v.2),
          (Finset.mem_erase.mp v.2).1⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
  have huS : u ∈ S := (Set.Finite.mem_toFinset _).mpr (hH.self_mem_sector s u)
  rw [h1, h2, h3, Finset.card_erase_add_one huS]

/-- Any spanning tree `T` of `G` induces a rooted flow-conserving dart flow `G.treeFlow T s`. -/
theorem isRootedFlowConserving_treeFlow [Ring R] {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Finset (Sym2 V)} (hT : IsSpanningTree G T) (s : V) :
    G.IsRootedFlowConserving s (G.treeFlow T s : G.Dart → R) := by
  classical
  intro v
  let H : SimpleGraph V := fromEdgeSet (T : Set (Sym2 V))
  have hH : H.IsTree := (isSpanningTree_iff.mp hT).2
  have hTG : (T : Set (Sym2 V)) ⊆ G.edgeSet := (isSpanningTree_iff.mp hT).1
  have hHG : H ≤ G := G.fromEdgeSet_le.mpr (Set.sdiff_subset.trans hTG)
  have hHT : H.edgeSet = (T : Set (Sym2 V)) := edgeSet_fromEdgeSet_of_subset hTG
  have hd_child : ∀ d : G.Dart, (d.edge ∈ T ∧ s ∈ H.edgeSide d.fst d.snd) ↔
      hH.IsChild s d.fst d.snd := by
    intro d
    rw [isChild_iff_adj_and_mem_edgeSide hH]
    refine ⟨fun ⟨hdT, hs⟩ ↦ ⟨?_, hs⟩, fun ⟨hadj, hs⟩ ↦ ⟨?_, hs⟩⟩
    · rw [← mem_edgeSet, hHT]; exact hdT
    · change s(d.fst, d.snd) ∈ T
      rw [← Finset.mem_coe, ← hHT]
      exact H.mem_edgeSet.mpr hadj
  have hcard_side : ∀ {u w : V}, hH.IsChild s u w →
      (H.edgeSide w u).card = (Set.toFinite (hH.sector s w)).toFinset.card := by
    intro u w hcw
    congr 1; ext x
    rw [Set.Finite.mem_toFinset]
    exact mem_edgeSide_iff_mem_sector_of_isChild hH hcw
  have hout : (∑ d : G.Dart, if d.fst = v then (G.treeFlow T s d : R) else 0) =
      (((Set.toFinite (hH.sector s v)).toFinset.card - 1 : ℕ) : R) := by
    have hsum_eq : (∑ d : G.Dart, if d.fst = v then (G.treeFlow T s d : R) else 0) =
        ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v ∧ hH.IsChild s v d.snd),
          ((Set.toFinite (hH.sector s d.snd)).toFinset.card : R) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases hf : d.fst = v
      · subst hf
        by_cases hc : hH.IsChild s d.fst d.snd
        · rw [ite_eq_left rfl, ite_eq_left ⟨rfl, hc⟩, treeFlow_def,
            ite_eq_left ((hd_child d).mpr hc), hcard_side hc]
        · rw [ite_eq_left rfl, ite_eq_right (fun h ↦ hc h.2), treeFlow_def,
            ite_eq_right (mt (hd_child d).mp hc)]
      · simp [hf]
    have hbij : ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v ∧ hH.IsChild s v d.snd),
          ((Set.toFinite (hH.sector s d.snd)).toFinset.card : R) =
        ∑ c ∈ (Set.toFinite (hH.children s v)).toFinset,
          ((Set.toFinite (hH.sector s c)).toFinset.card : R) := by
      refine Finset.sum_bij (fun d _ ↦ d.snd) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro d hd
        rw [Finset.mem_filter] at hd
        rw [Set.Finite.mem_toFinset, hH.mem_children_iff]
        exact hd.2.2
      · intro d₁ hd₁ d₂ hd₂ hsnd
        rw [Finset.mem_filter] at hd₁ hd₂
        exact Dart.ext _ _ (Prod.ext (hd₁.2.1.trans hd₂.2.1.symm) hsnd)
      · intro c hc
        rw [Set.Finite.mem_toFinset, hH.mem_children_iff] at hc
        refine ⟨⟨(v, c), hHG hc.adj⟩, ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, rfl, hc⟩
    have hnat := sum_children_card_sector_add_one hH s v
    rw [hsum_eq, hbij, ← Nat.cast_sum, Nat.eq_sub_of_add_eq hnat]
  rw [dartNetInflow_def, hout]
  by_cases hv : v = s
  · subst hv
    have hin0 : (∑ d : G.Dart, if d.snd = v then (G.treeFlow T v d : R) else 0) = 0 := by
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      split_ifs with hsnd
      · rw [treeFlow_def, ite_eq_right]
        intro hcond
        have hc := (hd_child d).mp hcond
        exact hc.ne_root hsnd
      · rfl
    have hsec : (Set.toFinite (hH.sector v v)).toFinset.card = Fintype.card V := by
      have huniv : (Set.toFinite (hH.sector v v)).toFinset = Finset.univ := by
        ext x; simp
      rw [huniv, Finset.card_univ]
    rw [hin0, hsec, zero_sub, rootFlowDemand_self]
  · let w : V := hH.treeParent s v
    have hw : hH.IsChild s w v := hH.isChild_treeParent hv
    let d₀ : G.Dart := ⟨(w, v), hHG hw.adj⟩
    have hin_eq : (∑ d : G.Dart, if d.snd = v then (G.treeFlow T s d : R) else 0) =
        ((Set.toFinite (hH.sector s v)).toFinset.card : R) := by
      have hterm : ∀ d : G.Dart,
          (if d.snd = v then (G.treeFlow T s d : R) else 0) =
            if d = d₀ then ((Set.toFinite (hH.sector s v)).toFinset.card : R) else 0 := by
        intro d
        by_cases hd0 : d = d₀
        · subst hd0
          rw [ite_eq_left rfl, ite_eq_left rfl, treeFlow_def,
            ite_eq_left ((hd_child _).mpr hw), hcard_side hw]
        · rw [ite_eq_right hd0]
          split_ifs with hsnd
          · rw [treeFlow_def, ite_eq_right]
            intro hcond
            have hc := (hd_child d).mp hcond
            have hfst : d.fst = w := ((hH.treeParent_eq_iff hv).mpr (hsnd ▸ hc)).symm
            exact hd0 (Dart.ext _ _ (Prod.ext hfst hsnd))
          · rfl
      rw [Finset.sum_congr rfl fun d _ ↦ hterm d, Finset.sum_ite_eq']
      simp
    have hpos : 1 ≤ (Set.toFinite (hH.sector s v)).toFinset.card :=
      Finset.card_pos.mpr ⟨v, (Set.Finite.mem_toFinset _).mpr (hH.self_mem_sector s v)⟩
    have hcast : (((Set.toFinite (hH.sector s v)).toFinset.card - 1 : ℕ) : R) + 1 =
        ((Set.toFinite (hH.sector s v)).toFinset.card : R) := by
      rw [← Nat.cast_one (R := R), ← Nat.cast_add, Nat.sub_add_cancel hpos]
    rw [hin_eq, ← hcast, add_sub_cancel_left, rootFlowDemand_of_ne V R hv]

/-- **Forward Tree-to-Flow Theorem**: every spanning tree `T` of `G` produces a feasible pair
`(G.treeFlow T s, edgeIndicator T)` for `G.IsSpanningTreeFlowFeasible` from any root `s`. -/
theorem isSpanningTreeFlowFeasible_treeFlow [Ring R] [PartialOrder R] [IsOrderedRing R]
    {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (Sym2 V)}
    (hT : IsSpanningTree G T) (s : V) :
    G.IsSpanningTreeFlowFeasible s (G.treeFlow T s : G.Dart → R) (edgeIndicator T) :=
  ⟨isRootedFlowConserving_treeFlow hT s,
    isDartCapacityCoupled_treeFlow_edgeIndicator (isSpanningTree_iff.mp hT).2.isAcyclic s,
    fun d ↦ G.treeFlow_nonneg T s d,
    isBinaryOn_edgeIndicator G.edgeFinset T⟩

end TreeToFlow

/-! ### Cut-set connectedness, spanning tree extraction, and flow cancellation -/

section ExtractionAndCharacterization

variable {V R : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **LP Cut-Set Connectedness**: for any LP-feasible pair `(x, y)` of the single-commodity flow
formulation from root `s`, the positive-support subgraph `fromEdgeSet (G.activeSupportFinset y)`
is connected. -/
theorem connected_fromEdgeSet_activeSupportFinset {s : V} {x : G.Dart → R} {y : Sym2 V → R}
    (h : G.IsSpanningTreeLpFeasible s x y) :
    (fromEdgeSet (G.activeSupportFinset y : Set (Sym2 V))).Connected := by
  classical
  let H : SimpleGraph V := fromEdgeSet (G.activeSupportFinset y : Set (Sym2 V))
  have hHG : (G.activeSupportFinset y : Set (Sym2 V)) ⊆ G.edgeSet := fun e he ↦
    mem_edgeFinset.mp (G.activeSupportFinset_subset_edgeFinset y (Finset.mem_coe.mp he))
  have hHedge : H.edgeSet = (G.activeSupportFinset y : Set (Sym2 V)) :=
    edgeSet_fromEdgeSet_of_subset hHG
  refine (connected_iff_exists_forall_reachable H).mpr ⟨s, fun v ↦ ?_⟩
  by_contra hnr
  let C : Finset V := Finset.univ.filter (fun w ↦ ¬ H.Reachable s w)
  have hsC : s ∉ C := by simp [C, Reachable.rfl]
  have hvC : v ∈ C := by simp [C, hnr]
  have hpos_lhs : 0 < ∑ w ∈ C, G.dartNetInflow x w := by
    have hsum1 : ∑ w ∈ C, G.dartNetInflow x w = (C.card : R) := by
      calc
        ∑ w ∈ C, G.dartNetInflow x w
          = ∑ w ∈ C, rootFlowDemand V R s w := Finset.sum_congr rfl fun w _ ↦ h.1 w
        _ = ∑ _w ∈ C, (1 : R) := Finset.sum_congr rfl fun w hw ↦
            rootFlowDemand_of_ne V R (fun hws ↦ hsC (hws ▸ hw))
        _ = (C.card : R) := by simp
    rw [hsum1]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v, hvC⟩)
  have hcut := G.sum_dartNetInflow_eq_cut_sub x C
  have hin0 : (∑ d : G.Dart, if d.fst ∉ C ∧ d.snd ∈ C then x d else 0) = 0 := by
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    split_ifs with hcross
    · have hreach1 : H.Reachable s d.fst := by
        simpa [C] using hcross.1
      have hreach2 : ¬ H.Reachable s d.snd := by
        simpa [C] using hcross.2
      have hnadj : ¬ H.Adj d.fst d.snd := fun hadj ↦ hreach2 (hreach1.trans hadj.reachable)
      have hnot_supp : d.edge ∉ G.activeSupportFinset y := by
        intro hmem
        apply hnadj
        rw [← mem_edgeSet, hHedge]
        exact Finset.mem_coe.mpr hmem
      have hle0 : y d.edge ≤ 0 := by
        by_contra hgt
        exact hnot_supp (mem_activeSupportFinset_iff.mpr
          ⟨mem_edgeFinset.mpr d.edge_mem, lt_of_not_ge hgt⟩)
      have hy0 : y d.edge = 0 :=
        le_antisymm hle0 (h.2.2.2 d.edge (mem_edgeFinset.mpr d.edge_mem)).1
      have hxle : x d ≤ 0 := by
        simpa [hy0] using h.2.1 d
      exact le_antisymm hxle (h.2.2.1 d)
    · rfl
  have hout0 : 0 ≤ ∑ d : G.Dart, if d.fst ∈ C ∧ d.snd ∉ C then x d else 0 := by
    refine Finset.sum_nonneg fun d _ ↦ ?_
    split_ifs
    · exact h.2.2.1 d
    · exact le_rfl
  rw [hcut, hin0, zero_sub] at hpos_lhs
  linarith

/-- For any integer-feasible SCF pair `(x, y)`, the active edge subgraph
`fromEdgeSet (G.activeEdgeFinset y)` is connected. -/
theorem connected_fromEdgeSet_activeEdgeFinset {s : V} {x : G.Dart → R} {y : Sym2 V → R}
    (h : G.IsSpanningTreeFlowFeasible s x y) :
    (fromEdgeSet (G.activeEdgeFinset y : Set (Sym2 V))).Connected := by
  rw [G.activeEdgeFinset_eq_activeSupportFinset h.2.2.2]
  exact connected_fromEdgeSet_activeSupportFinset h.isSpanningTreeLpFeasible

/-- **Spanning Tree Extraction**: every integer-feasible SCF pair `(x, y)` contains a spanning
tree `T ⊆ G.activeEdgeFinset y` of `G`. -/
theorem exists_isSpanningTree_subset_activeEdgeFinset {s : V} {x : G.Dart → R} {y : Sym2 V → R}
    (h : G.IsSpanningTreeFlowFeasible s x y) :
    ∃ T ⊆ G.activeEdgeFinset y, IsSpanningTree G T := by
  classical
  let H : SimpleGraph V := fromEdgeSet (G.activeEdgeFinset y : Set (Sym2 V))
  have hHG : (G.activeEdgeFinset y : Set (Sym2 V)) ⊆ G.edgeSet := fun e he ↦
    mem_edgeFinset.mp (G.activeEdgeFinset_subset_edgeFinset y (Finset.mem_coe.mp he))
  have hHedge : H.edgeSet = (G.activeEdgeFinset y : Set (Sym2 V)) :=
    edgeSet_fromEdgeSet_of_subset hHG
  have hconn : H.Connected := connected_fromEdgeSet_activeEdgeFinset h
  let τ : Fin H.edgeFinset.card ≃ ↥H.edgeFinset :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe H.edgeFinset)).symm
  let T : Finset (Sym2 V) := H.kruskalFinset τ
  have hTH : IsSpanningTree H T := hconn.isSpanningTree_kruskalFinset τ
  have hT_sub : T ⊆ G.activeEdgeFinset y := fun e he ↦ by
    have heH : e ∈ H.edgeSet := (isSpanningTree_iff.mp hTH).1 (Finset.mem_coe.mpr he)
    rwa [hHedge, Finset.mem_coe] at heH
  refine ⟨T, hT_sub,
    isSpanningTree_iff.mpr ⟨fun e he ↦ hHG (hT_sub he), (isSpanningTree_iff.mp hTH).2⟩⟩

/-- Under nonnegative edge costs, every integer-feasible SCF pair `(x, y)` contains a spanning
tree `T ⊆ G.activeEdgeFinset y` of cost at most `G.edgeCostSum c y`. -/
theorem exists_isSpanningTree_subset_and_cost_le {c : Sym2 V → R}
    (hc : ∀ e ∈ G.edgeFinset, 0 ≤ c e) {s : V} {x : G.Dart → R} {y : Sym2 V → R}
    (h : G.IsSpanningTreeFlowFeasible s x y) :
    ∃ T ⊆ G.activeEdgeFinset y, IsSpanningTree G T ∧ ∑ e ∈ T, c e ≤ G.edgeCostSum c y := by
  obtain ⟨T, hTsub, hT⟩ := exists_isSpanningTree_subset_activeEdgeFinset h
  refine ⟨T, hTsub, hT, ?_⟩
  rw [G.edgeCostSum_eq_sum_activeEdgeFinset c h.2.2.2]
  exact Finset.sum_le_sum_of_subset_of_nonneg hTsub fun e he _ ↦
    hc e (G.activeEdgeFinset_subset_edgeFinset y he)

/-- If `(x, y)` is integer-feasible and `G.activeEdgeFinset y` has cardinality `|V| - 1`, then
`G.activeEdgeFinset y` is itself a spanning tree of `G`. -/
theorem isSpanningTree_activeEdgeFinset_of_card_eq {s : V} {x : G.Dart → R} {y : Sym2 V → R}
    (h : G.IsSpanningTreeFlowFeasible s x y)
    (hcard : (G.activeEdgeFinset y).card = Fintype.card V - 1) :
    IsSpanningTree G (G.activeEdgeFinset y) := by
  obtain ⟨T, hTsub, hT⟩ := exists_isSpanningTree_subset_activeEdgeFinset h
  have hTeq : T = G.activeEdgeFinset y :=
    Finset.eq_of_subset_of_card_le hTsub (by rw [hT.card_eq, hcard])
  rwa [← hTeq]

/-- If `(x, y)` is integer-feasible and `∑ e ∈ G.edgeFinset, y e = |V| - 1`, then
`G.activeEdgeFinset y` is itself a spanning tree of `G`. -/
theorem isSpanningTree_activeEdgeFinset_of_sum_eq {s : V} {x : G.Dart → R} {y : Sym2 V → R}
    (h : G.IsSpanningTreeFlowFeasible s x y)
    (hsum : ∑ e ∈ G.edgeFinset, y e = ((Fintype.card V - 1 : ℕ) : R)) :
    IsSpanningTree G (G.activeEdgeFinset y) := by
  have hcard_cast : ((G.activeEdgeFinset y).card : R) = ((Fintype.card V - 1 : ℕ) : R) := by
    have heq : ∑ e ∈ G.edgeFinset, y e = ∑ e ∈ G.edgeFinset, (1 : R) * y e := by simp
    have hcost := G.edgeCostSum_eq_sum_activeEdgeFinset (fun _ ↦ (1 : R)) h.2.2.2
    rw [edgeCostSum_def] at hcost
    simpa [← heq, hsum] using hcost.symm
  exact isSpanningTree_activeEdgeFinset_of_card_eq h (Nat.cast_injective hcard_cast)

/-- Under strictly positive edge costs, any integer-feasible SCF pair `(x, y)` minimizing
`G.edgeCostSum c` has `PaperLib.SimpleGraph.IsSpanningTree G (G.activeEdgeFinset y)`. -/
theorem isSpanningTree_activeEdgeFinset_of_isMinCost_of_pos {c : Sym2 V → R}
    (hc : ∀ e ∈ G.edgeFinset, 0 < c e) {s : V} {x : G.Dart → R} {y : Sym2 V → R}
    (h : G.IsSpanningTreeFlowFeasible s x y)
    (hmin : ∀ (x' : G.Dart → R) (y' : Sym2 V → R),
      G.IsSpanningTreeFlowFeasible s x' y' → G.edgeCostSum c y ≤ G.edgeCostSum c y') :
    IsSpanningTree G (G.activeEdgeFinset y) := by
  obtain ⟨T, hTsub, hT⟩ := exists_isSpanningTree_subset_activeEdgeFinset h
  have hle := hmin (G.treeFlow T s) (edgeIndicator T) (isSpanningTreeFlowFeasible_treeFlow hT s)
  rw [G.edgeCostSum_eq_sum_activeEdgeFinset c h.2.2.2,
    G.edgeCostSum_edgeIndicator c (isSpanningTree_iff.mp hT).1] at hle
  have hsdiff : (G.activeEdgeFinset y \ T).Nonempty → False := by
    intro hne
    have hpos : 0 < ∑ e ∈ G.activeEdgeFinset y \ T, c e :=
      Finset.sum_pos (fun e he ↦
        hc e (G.activeEdgeFinset_subset_edgeFinset y (Finset.sdiff_subset he))) hne
    have hsplit : ∑ e ∈ G.activeEdgeFinset y, c e =
        ∑ e ∈ G.activeEdgeFinset y \ T, c e + ∑ e ∈ T, c e := by
      rw [← Finset.sum_sdiff hTsub, add_comm]
    linarith
  have hempty : G.activeEdgeFinset y \ T = ∅ := Finset.not_nonempty_iff_eq_empty.mp (by
    intro hne; exact hsdiff hne)
  have hTeq : T = G.activeEdgeFinset y :=
    Finset.Subset.antisymm hTsub (Finset.sdiff_eq_empty_iff_subset.mp hempty)
  rwa [← hTeq]

/-- A finite simple graph `G` is connected iff it admits a feasible single-commodity flow pair
`(x, y)` from any chosen root `s : V`. -/
theorem connected_iff_exists_isSpanningTreeFlowFeasible (s : V) :
    G.Connected ↔ ∃ (x : G.Dart → R) (y : Sym2 V → R), G.IsSpanningTreeFlowFeasible s x y := by
  refine ⟨fun hG ↦ ?_, fun ⟨x, y, h⟩ ↦ ?_⟩
  · classical
    let τ : Fin G.edgeFinset.card ≃ ↥G.edgeFinset :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe G.edgeFinset)).symm
    let T : Finset (Sym2 V) := G.kruskalFinset τ
    have hT : IsSpanningTree G T := hG.isSpanningTree_kruskalFinset τ
    exact ⟨G.treeFlow T s, edgeIndicator T, isSpanningTreeFlowFeasible_treeFlow hT s⟩
  · obtain ⟨_, _, hT⟩ := exists_isSpanningTree_subset_activeEdgeFinset h
    exact hT.connected_graph

end ExtractionAndCharacterization

section FlowCancellation

/-- Opposite-dart flow cancellation `d ↦ max (x d - x d.symm) 0`, eliminating antiparallel
flow while preserving net vertex inflows and feasibility. -/
def cancelOppositeFlow {V R : Type*} {G : SimpleGraph V} [AddCommGroup R] [LinearOrder R]
    (x : G.Dart → R) (d : G.Dart) : R :=
  max (x d - x d.symm) 0

/-- Definitional equality for `SimpleGraph.cancelOppositeFlow`. -/
theorem cancelOppositeFlow_def {V R : Type*} {G : SimpleGraph V} [AddCommGroup R] [LinearOrder R]
    (x : G.Dart → R) : cancelOppositeFlow x = fun d ↦ max (x d - x d.symm) 0 := rfl

/-- Pointwise evaluation of `SimpleGraph.cancelOppositeFlow`. -/
@[simp, grind =] theorem cancelOppositeFlow_apply {V R : Type*} {G : SimpleGraph V}
    [AddCommGroup R] [LinearOrder R] (x : G.Dart → R) (d : G.Dart) :
    cancelOppositeFlow x d = max (x d - x d.symm) 0 := rfl

/-- `cancelOppositeFlow x` is unidirectional on every edge: at least one of `d` and `d.symm`
carries zero flow. -/
theorem cancelOppositeFlow_unidirectional {V R : Type*} {G : SimpleGraph V} [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] (x : G.Dart → R) (d : G.Dart) :
    cancelOppositeFlow x d = 0 ∨ cancelOppositeFlow x d.symm = 0 := by
  simp only [cancelOppositeFlow_apply, Dart.symm_symm]
  rcases le_total (x d) (x d.symm) with h | h
  · exact Or.inl (max_eq_right (sub_nonpos.mpr h))
  · exact Or.inr (max_eq_right (sub_nonpos.mpr h))

private lemma dartNetInflow_eq_sum_sub_symm {V R : Type*} {G : SimpleGraph V} [Fintype G.Dart]
    [DecidableEq V] [AddCommGroup R] (x : G.Dart → R) (v : V) :
    G.dartNetInflow x v = ∑ d : G.Dart, if d.snd = v then x d - x d.symm else 0 := by
  rw [dartNetInflow_def]
  let e : G.Dart ≃ G.Dart := ⟨Dart.symm, Dart.symm, Dart.symm_symm, Dart.symm_symm⟩
  have hsymm : (∑ d : G.Dart, if d.fst = v then x d else 0) =
      ∑ d : G.Dart, if d.snd = v then x d.symm else 0 :=
    Fintype.sum_equiv e _ _ fun d ↦ by simp [e]
  rw [hsymm, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun d _ ↦ by by_cases h : d.snd = v <;> simp [h]

/-- Opposite-dart flow cancellation preserves `G.IsSpanningTreeFlowFeasible`. -/
theorem isSpanningTreeFlowFeasible_cancelOppositeFlow {V R : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {s : V} {x : G.Dart → R} {y : Sym2 V → R}
    (h : G.IsSpanningTreeFlowFeasible s x y) :
    G.IsSpanningTreeFlowFeasible s (cancelOppositeFlow x) y := by
  refine ⟨fun v ↦ ?_, fun d ↦ ?_, fun d ↦ le_max_right _ _, h.2.2.2⟩
  · rw [dartNetInflow_eq_sum_sub_symm]
    have hpt : ∀ d : G.Dart, cancelOppositeFlow x d - cancelOppositeFlow x d.symm =
        x d - x d.symm := fun d ↦ by
      simp only [cancelOppositeFlow_apply, Dart.symm_symm]
      rcases le_total (x d) (x d.symm) with hle | hle
      · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle), zero_sub, neg_sub]
      · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle), sub_zero]
    calc
      ∑ d : G.Dart, (if d.snd = v then cancelOppositeFlow x d - cancelOppositeFlow x d.symm else 0)
        = ∑ d : G.Dart, (if d.snd = v then x d - x d.symm else 0) :=
          Finset.sum_congr rfl fun d _ ↦ by split_ifs <;> [exact hpt d; rfl]
      _ = G.dartNetInflow x v := (dartNetInflow_eq_sum_sub_symm x v).symm
      _ = rootFlowDemand V R s v := h.1 v
  · refine max_le ((sub_le_self (x d) (h.2.2.1 d.symm)).trans (h.2.1 d)) ?_
    have hy0 : 0 ≤ y d.edge := by
      rcases h.2.2.2 d.edge (mem_edgeFinset.mpr d.edge_mem) with h0 | h1
      · rw [h0]
      · rw [h1]; exact zero_le_one
    exact mul_nonneg (Nat.cast_nonneg _) hy0

end FlowCancellation

/-! ### Non-vacuity and separation witnesses on `Fin 3` ($K_3$) -/

section Witnesses

/-- Cyclic witness flow on `⊤ : SimpleGraph (Fin 3)` sending `1` unit along darts `(0, 1)` and
`(0, 2)` and `0` along all other darts. -/
def cyclicWitnessFlowFinThree (R : Type*) [Zero R] [One R]
    (d : (⊤ : SimpleGraph (Fin 3)).Dart) : R :=
  if d.fst = 0 ∧ (d.snd = 1 ∨ d.snd = 2) then 1 else 0

/-- Definitional equality for `SimpleGraph.cyclicWitnessFlowFinThree`. -/
theorem cyclicWitnessFlowFinThree_def (R : Type*) [Zero R] [One R] :
    cyclicWitnessFlowFinThree R =
      fun d : (⊤ : SimpleGraph (Fin 3)).Dart ↦
        if d.fst = 0 ∧ (d.snd = 1 ∨ d.snd = 2) then (1 : R) else 0 :=
  rfl

/-- Pointwise evaluation of `SimpleGraph.cyclicWitnessFlowFinThree`. -/
@[simp, grind =]
theorem cyclicWitnessFlowFinThree_apply (R : Type*) [Zero R] [One R]
    (d : (⊤ : SimpleGraph (Fin 3)).Dart) :
    cyclicWitnessFlowFinThree R d =
      if d.fst = 0 ∧ (d.snd = 1 ∨ d.snd = 2) then 1 else 0 :=
  rfl

private lemma edgeFinset_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).edgeFinset = {s(0, 1), s(0, 2), s(1, 2)} := by
  decide

private lemma sum_edgeFinset_top_fin_three {R : Type*} [AddCommMonoid R]
    (f : Sym2 (Fin 3) → R) :
    ∑ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset, f e =
      f s(0, 1) + f s(0, 2) + f s(1, 2) := by
  rw [edgeFinset_top_fin_three, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  abel

private lemma sum_dart_top_fin_three {R : Type*} [AddCommMonoid R]
    (f : (⊤ : SimpleGraph (Fin 3)).Dart → R) :
    ∑ d : (⊤ : SimpleGraph (Fin 3)).Dart, f d =
      (f ⟨(0, 1), by decide⟩ + f ⟨(0, 2), by decide⟩) +
      (f ⟨(1, 0), by decide⟩ + f ⟨(1, 2), by decide⟩) +
      (f ⟨(2, 0), by decide⟩ + f ⟨(2, 1), by decide⟩) := by
  let toFin : (⊤ : SimpleGraph (Fin 3)).Dart → Fin 6 := fun d ↦
    match d.fst, d.snd with
    | 0, 1 => 0 | 0, 2 => 1 | 1, 0 => 2 | 1, 2 => 3 | 2, 0 => 4 | _, _ => 5
  let ofFin : Fin 6 → (⊤ : SimpleGraph (Fin 3)).Dart
    | 0 => ⟨(0, 1), by decide⟩ | 1 => ⟨(0, 2), by decide⟩ | 2 => ⟨(1, 0), by decide⟩
    | 3 => ⟨(1, 2), by decide⟩ | 4 => ⟨(2, 0), by decide⟩ | 5 => ⟨(2, 1), by decide⟩
  let e : Fin 6 ≃ (⊤ : SimpleGraph (Fin 3)).Dart :=
    { toFun := ofFin
      invFun := toFin
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := by
        rintro ⟨⟨a, b⟩, hab⟩
        fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | rfl }
  have he : ∑ d : (⊤ : SimpleGraph (Fin 3)).Dart, f d = ∑ i : Fin 6, f (e i) :=
    Fintype.sum_equiv e.symm _ _ fun d ↦ by simp
  rw [he, Fin.sum_univ_six]
  simp only [e, ofFin]
  abel

private lemma isRootedFlowConserving_cyclicWitnessFlowFinThree {R : Type*} [Ring R] :
    (⊤ : SimpleGraph (Fin 3)).IsRootedFlowConserving (0 : Fin 3) (cyclicWitnessFlowFinThree R) := by
  intro v; rw [dartNetInflow_def, sum_dart_top_fin_three, sum_dart_top_fin_three]
  fin_cases v <;> simp [cyclicWitnessFlowFinThree_apply]; norm_num

private lemma cyclicWitnessFlowFinThree_nonneg {R : Type*} [Ring R] [PartialOrder R]
    [IsOrderedRing R] (d : (⊤ : SimpleGraph (Fin 3)).Dart) :
    0 ≤ cyclicWitnessFlowFinThree R d := by
  rcases d with ⟨⟨a, b⟩, hab⟩
  fin_cases a <;> fin_cases b <;>
    first | exact absurd rfl hab | simp [cyclicWitnessFlowFinThree_apply, zero_le_one]

private lemma isSpanningTreeFlowFeasible_cyclic_fin_three {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {y : Sym2 (Fin 3) → R}
    (hy_bin : IsBinaryOn (⊤ : SimpleGraph (Fin 3)).edgeFinset y)
    (hy_bound : ∀ d : (⊤ : SimpleGraph (Fin 3)).Dart, 1 ≤ ((2 : ℕ) : R) * y d.edge) :
    (⊤ : SimpleGraph (Fin 3)).IsSpanningTreeFlowFeasible (0 : Fin 3)
      (cyclicWitnessFlowFinThree R) y := by
  refine ⟨isRootedFlowConserving_cyclicWitnessFlowFinThree, fun d ↦ ?_,
    cyclicWitnessFlowFinThree_nonneg, hy_bin⟩
  have hcap : ((Fintype.card (Fin 3) - 1 : ℕ) : R) = ((2 : ℕ) : R) := by simp
  rw [hcap]; rcases d with ⟨⟨a, b⟩, hab⟩; fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · simpa [cyclicWitnessFlowFinThree_apply] using hy_bound ⟨(0, 1), hab⟩
  · simpa [cyclicWitnessFlowFinThree_apply] using hy_bound ⟨(0, 2), hab⟩
  · simpa [cyclicWitnessFlowFinThree_apply] using le_trans zero_le_one (hy_bound ⟨(1, 0), hab⟩)
  · exact absurd rfl hab
  · simpa [cyclicWitnessFlowFinThree_apply] using le_trans zero_le_one (hy_bound ⟨(1, 2), hab⟩)
  · simpa [cyclicWitnessFlowFinThree_apply] using le_trans zero_le_one (hy_bound ⟨(2, 0), hab⟩)
  · simpa [cyclicWitnessFlowFinThree_apply] using le_trans zero_le_one (hy_bound ⟨(2, 1), hab⟩)
  · exact absurd rfl hab

/-- **Positive Witness on `Fin 3` ($K_3$)**: `optSpanningTreeFinThree` induces a feasible SCF pair
of optimal cost `3` on both `ℤ` and `ℝ` under `triangleEdgeCost`. -/
theorem exists_isSpanningTreeFlowFeasible_opt_fin_three :
    let G : SimpleGraph (Fin 3) := ⊤
    let T := optSpanningTreeFinThree
    let cR : Sym2 (Fin 3) → ℝ := fun e ↦ (triangleEdgeCost e : ℝ)
    G.IsSpanningTreeFlowFeasible (0 : Fin 3) (G.treeFlow T 0 : G.Dart → ℤ) (edgeIndicator T) ∧
      G.edgeCostSum triangleEdgeCost (edgeIndicator T) = 3 ∧
      (∀ (x : G.Dart → ℤ) (y : Sym2 (Fin 3) → ℤ),
        G.IsSpanningTreeFlowFeasible (0 : Fin 3) x y →
        G.edgeCostSum triangleEdgeCost (edgeIndicator T) ≤ G.edgeCostSum triangleEdgeCost y) ∧
      G.IsSpanningTreeFlowFeasible (0 : Fin 3) (G.treeFlow T 0 : G.Dart → ℝ) (edgeIndicator T) ∧
      G.edgeCostSum cR (edgeIndicator T) = 3 := by
  have hT := isSpanningTree_optSpanningTreeFinThree
  have hc_pos_Z : ∀ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset, 0 ≤ triangleEdgeCost e := by decide
  have hcostZ : (⊤ : SimpleGraph (Fin 3)).edgeCostSum triangleEdgeCost
      (edgeIndicator optSpanningTreeFinThree) = 3 := by
    rw [edgeCostSum_edgeIndicator triangleEdgeCost hT.1, optSpanningTreeFinThree_def,
      Finset.sum_pair (by decide)]
    decide
  have hcostR : (⊤ : SimpleGraph (Fin 3)).edgeCostSum (fun e ↦ (triangleEdgeCost e : ℝ))
      (edgeIndicator optSpanningTreeFinThree) = 3 := by
    rw [edgeCostSum_edgeIndicator _ hT.1, optSpanningTreeFinThree_def,
      Finset.sum_pair (by decide)]
    simp [triangleEdgeCost_apply]; norm_num
  refine ⟨isSpanningTreeFlowFeasible_treeFlow hT 0, hcostZ, fun x y hxy ↦ ?_,
    isSpanningTreeFlowFeasible_treeFlow hT 0, hcostR⟩
  obtain ⟨T', -, hT', hle⟩ := exists_isSpanningTree_subset_and_cost_le hc_pos_Z hxy
  have hT'_sub : T' ⊆ ({s(0, 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))) := by
    rw [← edgeFinset_top_fin_three]
    exact fun e he ↦ mem_edgeFinset.mpr ((isSpanningTree_iff.mp hT').1 he)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT'.card_eq
  have hpair : ∀ u ∈ ({s(0, 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))),
      ∀ v ∈ ({s(0, 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))),
        u ≠ v → (3 : ℤ) ≤ triangleEdgeCost u + triangleEdgeCost v := by decide
  have hsum_ge : (3 : ℤ) ≤ ∑ e ∈ ({a, b} : Finset (Sym2 (Fin 3))), triangleEdgeCost e := by
    rw [Finset.sum_pair hab]; exact hpair a (hT'_sub (by simp)) b (hT'_sub (by simp)) hab
  linarith

/-- **Negative Witness (Cyclic / Zero-Cost Optimal Non-Tree) on `Fin 3` ($K_3$)**:
`y ≡ 1` paired with `cyclicWitnessFlowFinThree` is `IsSpanningTreeFlowFeasible` (and optimal
under zero edge costs) on both `ℤ` and `ℝ`, while `fromEdgeSet (activeEdgeFinset y)` is not a
tree. -/
theorem exists_isSpanningTreeFlowFeasible_not_isTree_fin_three :
    let G : SimpleGraph (Fin 3) := ⊤
    let yZ : Sym2 (Fin 3) → ℤ := fun _ ↦ 1
    let yR : Sym2 (Fin 3) → ℝ := fun _ ↦ 1
    G.IsSpanningTreeFlowFeasible (0 : Fin 3) (cyclicWitnessFlowFinThree ℤ) yZ ∧
      (∀ (x' : G.Dart → ℤ) (y' : Sym2 (Fin 3) → ℤ),
        G.IsSpanningTreeFlowFeasible (0 : Fin 3) x' y' →
        G.edgeCostSum (fun _ ↦ 0) yZ ≤ G.edgeCostSum (fun _ ↦ 0) y') ∧
      ¬ (fromEdgeSet (G.activeEdgeFinset yZ : Set (Sym2 (Fin 3)))).IsTree ∧
      G.IsSpanningTreeFlowFeasible (0 : Fin 3) (cyclicWitnessFlowFinThree ℝ) yR ∧
      (∀ (x' : G.Dart → ℝ) (y' : Sym2 (Fin 3) → ℝ),
        G.IsSpanningTreeFlowFeasible (0 : Fin 3) x' y' →
        G.edgeCostSum (fun _ ↦ 0) yR ≤ G.edgeCostSum (fun _ ↦ 0) y') ∧
      ¬ (fromEdgeSet (G.activeEdgeFinset yR : Set (Sym2 (Fin 3)))).IsTree := by
  have hfeasZ : (⊤ : SimpleGraph (Fin 3)).IsSpanningTreeFlowFeasible (0 : Fin 3)
      (cyclicWitnessFlowFinThree ℤ) (fun _ ↦ 1) :=
    isSpanningTreeFlowFeasible_cyclic_fin_three (fun _ _ ↦ Or.inr rfl) (fun _ ↦ by norm_num)
  have hfeasR : (⊤ : SimpleGraph (Fin 3)).IsSpanningTreeFlowFeasible (0 : Fin 3)
      (cyclicWitnessFlowFinThree ℝ) (fun _ ↦ 1) :=
    isSpanningTreeFlowFeasible_cyclic_fin_three (fun _ _ ↦ Or.inr rfl) (fun _ ↦ by norm_num)
  have hnot_tree : ∀ {R : Type} [One R],
      ¬ (fromEdgeSet ((⊤ : SimpleGraph (Fin 3)).activeEdgeFinset (fun _ ↦ (1 : R)) :
        Set (Sym2 (Fin 3)))).IsTree := by
    intro R _ htree
    have heq : (⊤ : SimpleGraph (Fin 3)).activeEdgeFinset (fun _ ↦ (1 : R)) =
        (⊤ : SimpleGraph (Fin 3)).edgeFinset := by ext e; simp
    rw [heq, coe_edgeFinset, fromEdgeSet_edgeSet] at htree
    exact not_isAcyclic_top_fin_three htree.isAcyclic
  exact ⟨hfeasZ, fun _ y' _ ↦ by simp [edgeCostSum_def], hnot_tree,
    hfeasR, fun _ y' _ ↦ by simp [edgeCostSum_def], hnot_tree⟩

/-- **Negative Witness (Fractional LP Integrality Gap) on `Fin 3` ($K_3$)**:
`y ≡ 1 / 2` paired with `cyclicWitnessFlowFinThree ℝ` is LP-feasible over `ℝ` with total edge
mass `∑ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset, y e = 3 / 2 < 2 = |V| - 1`, and fails
integer feasibility. -/
theorem exists_isSpanningTreeLpFeasible_fractional_fin_three :
    let G : SimpleGraph (Fin 3) := ⊤
    let y : Sym2 (Fin 3) → ℝ := fun _ ↦ (1 / 2 : ℝ)
    G.IsSpanningTreeLpFeasible (0 : Fin 3) (cyclicWitnessFlowFinThree ℝ) y ∧
      ¬ G.IsSpanningTreeFlowFeasible (0 : Fin 3) (cyclicWitnessFlowFinThree ℝ) y ∧
      ∑ e ∈ G.edgeFinset, y e = (3 / 2 : ℝ) ∧
      ∑ e ∈ G.edgeFinset, y e < ((Fintype.card (Fin 3) - 1 : ℕ) : ℝ) := by
  let y : Sym2 (Fin 3) → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hcap : (⊤ : SimpleGraph (Fin 3)).IsDartCapacityCoupled (cyclicWitnessFlowFinThree ℝ) y := by
    intro d
    have hcap2 : ((Fintype.card (Fin 3) - 1 : ℕ) : ℝ) = 2 := by norm_num
    rw [hcap2]; rcases d with ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hab | simp [cyclicWitnessFlowFinThree_apply, y]
  have hlp : (⊤ : SimpleGraph (Fin 3)).IsSpanningTreeLpFeasible (0 : Fin 3)
      (cyclicWitnessFlowFinThree ℝ) y :=
    ⟨isRootedFlowConserving_cyclicWitnessFlowFinThree, hcap, cyclicWitnessFlowFinThree_nonneg,
      fun _ _ ↦ ⟨by norm_num [y], by norm_num [y]⟩⟩
  have hnot_int : ¬ (⊤ : SimpleGraph (Fin 3)).IsSpanningTreeFlowFeasible (0 : Fin 3)
      (cyclicWitnessFlowFinThree ℝ) y := by
    intro hf
    rcases hf.2.2.2 s(0, 1) (by rw [mem_edgeFinset, mem_edgeSet, top_adj]; decide) with h0 | h1 <;>
      norm_num [y] at *
  have hsum : ∑ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset, y e = (3 / 2 : ℝ) := by
    rw [sum_edgeFinset_top_fin_three]; norm_num [y]
  exact ⟨hlp, hnot_int, hsum, by rw [hsum]; norm_num⟩

end Witnesses

end SimpleGraph

end
