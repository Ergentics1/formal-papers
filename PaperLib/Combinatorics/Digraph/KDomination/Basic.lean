module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Domination.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Directed $k$-Domination, Minimal $k$-Dominating Sets, Redundancy, and ILP Formulation

Foundational theory of $k$-domination in directed graphs (`Digraph V`, permitting self-loops) on
arbitrary and finite vertex types, together with its undirected simple-graph specialization, integer
linear programming (ILP) characterization, and concrete sharpness witnesses:

1. **Set-level $k$-coverage, $k$-domination, minimality, and redundancy**:
   `Digraph.kCoveredSet` (measured via `Set.encard` so infinite in-neighborhoods never collapse to
   `0`), `Digraph.IsKDominatingSet`, `Digraph.IsMinimalKDominatingSet`,
   `Digraph.IsRedundantVertex`, and `Digraph.redundantSet`, with monotonicity in both `X` and `D`,
   antitonicity in `k`, boundary laws at `k = 0`, `k = 1`, `X = ∅`, and `X = Set.univ`, and the
   equivalence `Digraph.isMinimalKDominatingSet_iff_redundantSet_eq_empty`.
2. **Finite neighborhood finsets, finite $k$-domination, and the $k$-domination number**:
   classical-backed `Finset V` neighborhoods (`Digraph.outNbrFinset`,
   `Digraph.inNbrFinset`, `Digraph.closedOutNbrFinset`, `Digraph.closedInNbrFinset`)
   with decidable-relation bridge lemmas, `Digraph.kCoveredFinset`,
   `Digraph.IsKDominatingFinset`, `Digraph.IsMinimalKDominatingFinset` (with greedy subset
   extraction `Digraph.exists_isMinimalKDominatingFinset_subset`), and the $k$-domination number
   `Digraph.kDominationNumber` with attainment by minimal $k$-dominating finsets, monotonicity,
   boundary bounds, and isomorphism invariance (`Digraph.Iso.isKDominatingFinset_image_iff`,
   `Digraph.Iso.kDominationNumber_eq`).
3. **Simple graph specialization**:
   `SimpleGraph.kCoveredSet`, `SimpleGraph.IsKDominatingSet`, and `SimpleGraph.kDominationNumber`
   via `SimpleGraph.toDigraph`, agreeing with `SimpleGraph.IsDominatingSet` and
   `SimpleGraph.dominationNumber` at `k = 1`.
4. **Integer linear programming characterization**:
   `Digraph.IsKDominatingILP`, equivalence `Digraph.isKDominatingILP_iff_isKDominatingFinset` with
   indicator vectors of $k$-dominating finsets, objective lower bound
   `Digraph.kDominationNumber_le_sum_of_isKDominatingILP`, and attainment
   `Digraph.exists_isKDominatingILP_sum_eq`.
5. **Nontrivial concrete witnesses on `Digraph.cycleFinThree`**:
   exact $k$-domination numbers `Digraph.kDominationNumber_cycleFinThree_one` (`= 2`) and
   `Digraph.kDominationNumber_cycleFinThree_two` (`= 3`), and non-hereditary redundancy witness
   `Digraph.exists_redundantSet_pair_not_kDominating_cycleFinThree` where two distinct vertices
   are individually redundant in `X` yet removing both destroys $1$-domination.

## Main declarations

- `Digraph.kCoveredSet`, `Digraph.IsKDominatingSet`, `Digraph.IsMinimalKDominatingSet`,
  `Digraph.IsRedundantVertex`, `Digraph.redundantSet`,
  `Digraph.isMinimalKDominatingSet_iff_redundantSet_eq_empty`
- `Digraph.outNbrFinset`, `Digraph.inNbrFinset`, `Digraph.closedOutNbrFinset`,
  `Digraph.closedInNbrFinset`, `Digraph.kCoveredFinset`, `Digraph.IsKDominatingFinset`,
  `Digraph.IsMinimalKDominatingFinset`, `Digraph.exists_isMinimalKDominatingFinset_subset`
- `Digraph.kDominationNumber`, `Digraph.exists_isKDominatingFinset_card_eq_kDominationNumber`,
  `Digraph.exists_isMinimalKDominatingFinset_card_eq_kDominationNumber`,
  `Digraph.Iso.isKDominatingFinset_image_iff`, `Digraph.Iso.kDominationNumber_eq`
- `SimpleGraph.kCoveredSet`, `SimpleGraph.IsKDominatingSet`, `SimpleGraph.kDominationNumber`,
  `SimpleGraph.isKDominatingSet_one_iff`, `SimpleGraph.kDominationNumber_one_eq_dominationNumber`
- `Digraph.IsKDominatingILP`, `Digraph.isKDominatingILP_iff_isKDominatingFinset`,
  `Digraph.kDominationNumber_le_sum_of_isKDominatingILP`, `Digraph.exists_isKDominatingILP_sum_eq`
- `Digraph.kDominationNumber_cycleFinThree_one`, `Digraph.kDominationNumber_cycleFinThree_two`,
  `Digraph.exists_redundantSet_pair_not_kDominating_cycleFinThree`
-/

@[expose] public section

namespace Digraph

/-! ### 1. Set-Level $k$-Coverage, $k$-Domination, Minimality, and Redundancy -/

section SetLevel

variable {V W : Type*}

/-- The set of vertices `k`-covered by `X` in a digraph `D`: every vertex in `X`, together with
every vertex having at least `k` in-neighbors in `X` (measured with `Set.encard`). -/
def kCoveredSet (D : Digraph V) (k : ℕ) (X : Set V) : Set V :=
  {v | v ∈ X ∨ (k : ℕ∞) ≤ (D.inNeighborSet v ∩ X).encard}

/-- Definitional unfolding of `Digraph.kCoveredSet`. -/
lemma kCoveredSet_def (D : Digraph V) (k : ℕ) (X : Set V) :
    D.kCoveredSet k X = {v | v ∈ X ∨ (k : ℕ∞) ≤ (D.inNeighborSet v ∩ X).encard} := rfl

/-- Membership characterization for `Digraph.kCoveredSet`. -/
@[simp, grind =] theorem mem_kCoveredSet_iff {D : Digraph V} {k : ℕ} {X : Set V} {v : V} :
    v ∈ D.kCoveredSet k X ↔ v ∈ X ∨ (k : ℕ∞) ≤ (D.inNeighborSet v ∩ X).encard := .rfl

/-- Every vertex in `X` is `k`-covered by `X`. -/
theorem subset_kCoveredSet (D : Digraph V) (k : ℕ) (X : Set V) :
    X ⊆ D.kCoveredSet k X := fun _ hv ↦ .inl hv

/-- `k`-coverage is monotone with respect to subset inclusion of the dominating set `X`. -/
@[gcongr, mono] theorem kCoveredSet_mono (D : Digraph V) (k : ℕ) {X Y : Set V} (hXY : X ⊆ Y) :
    D.kCoveredSet k X ⊆ D.kCoveredSet k Y := by
  intro v hv
  rcases hv with hvX | hcard
  · exact .inl (hXY hvX)
  · exact .inr (hcard.trans (Set.encard_le_encard (Set.inter_subset_inter_right _ hXY)))

/-- `k`-coverage is monotone with respect to spanning subdigraph inclusion. -/
@[gcongr] theorem kCoveredSet_mono_left {D₁ D₂ : Digraph V} (hD : D₁ ≤ D₂) (k : ℕ)
    (X : Set V) : D₁.kCoveredSet k X ⊆ D₂.kCoveredSet k X := by
  intro v hv
  rcases hv with hvX | hcard
  · exact .inl hvX
  · exact .inr (hcard.trans (Set.encard_le_encard
      (Set.inter_subset_inter_left X fun _ hu ↦ hD hu)))

/-- `k`-coverage is antitone in the threshold parameter `k`. -/
theorem kCoveredSet_anti_k (D : Digraph V) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (X : Set V) :
    D.kCoveredSet k₂ X ⊆ D.kCoveredSet k₁ X := by
  intro v hv
  rcases hv with hvX | hcard
  · exact .inl hvX
  · exact .inr (le_trans (Nat.cast_le.mpr hk) hcard)

/-- For `k = 1`, `X` covers `v` iff `v ∈ X` or `v` has at least one in-neighbor in `X`. -/
theorem kCoveredSet_one (D : Digraph V) (X : Set V) :
    D.kCoveredSet 1 X = {v | v ∈ X ∨ ∃ u ∈ X, D.Adj u v} := by
  ext v
  simp only [mem_kCoveredSet_iff, Nat.cast_one, Set.one_le_encard_iff_nonempty,
    Set.inter_nonempty, mem_inNeighborSet_iff, Set.mem_ofPred_eq, and_comm]

/-- The full vertex set `Set.univ` `k`-covers all vertices for every `k`. -/
@[simp] theorem kCoveredSet_univ (D : Digraph V) (k : ℕ) :
    D.kCoveredSet k Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (D.subset_kCoveredSet k Set.univ)

/-- Every vertex subset `0`-covers all vertices in `D`. -/
@[simp] theorem kCoveredSet_zero (D : Digraph V) (X : Set V) :
    D.kCoveredSet 0 X = Set.univ := by
  ext v; simp

/-- For `0 < k`, the empty set `k`-covers no vertices. -/
@[simp] theorem kCoveredSet_empty_of_pos (D : Digraph V) {k : ℕ} (hk : 0 < k) :
    D.kCoveredSet k ∅ = ∅ := by
  ext v
  simp only [mem_kCoveredSet_iff, Set.mem_empty_iff_false, Set.inter_empty, Set.encard_empty,
    nonpos_iff_eq_zero, Nat.cast_eq_zero, false_or]
  exact iff_false_intro (Nat.ne_of_gt hk)

/-- A vertex subset `X` is a **`k`-dominating set** of `D` if it `k`-covers every vertex of `V`. -/
def IsKDominatingSet (D : Digraph V) (k : ℕ) (X : Set V) : Prop :=
  D.kCoveredSet k X = Set.univ

/-- Definitional unfolding of `Digraph.IsKDominatingSet`. -/
lemma isKDominatingSet_def (D : Digraph V) (k : ℕ) (X : Set V) :
    D.IsKDominatingSet k X = (D.kCoveredSet k X = Set.univ) := rfl

/-- Pointwise characterization of `Digraph.IsKDominatingSet`. -/
@[simp, grind =] theorem isKDominatingSet_iff {D : Digraph V} {k : ℕ} {X : Set V} :
    D.IsKDominatingSet k X ↔ ∀ v : V, v ∈ X ∨ (k : ℕ∞) ≤ (D.inNeighborSet v ∩ X).encard :=
  Set.eq_univ_iff_forall

/-- The full vertex set `Set.univ` is a `k`-dominating set for every `k`. -/
theorem isKDominatingSet_univ (D : Digraph V) (k : ℕ) : D.IsKDominatingSet k Set.univ := by
  simp

/-- Any superset of a `k`-dominating set is `k`-dominating. -/
theorem IsKDominatingSet.mono {D : Digraph V} {k : ℕ} {X Y : Set V}
    (hX : D.IsKDominatingSet k X) (hXY : X ⊆ Y) : D.IsKDominatingSet k Y :=
  Set.eq_univ_of_univ_subset (hX ▸ D.kCoveredSet_mono k hXY)

/-- Adding directed arcs preserves `k`-dominating sets. -/
theorem IsKDominatingSet.of_le {D₁ D₂ : Digraph V} {k : ℕ} {X : Set V}
    (hX : D₁.IsKDominatingSet k X) (hD : D₁ ≤ D₂) : D₂.IsKDominatingSet k X :=
  Set.eq_univ_of_univ_subset (hX ▸ D₁.kCoveredSet_mono_left hD k X)

/-- Every `k₂`-dominating set is also `k₁`-dominating whenever `k₁ ≤ k₂`. -/
theorem IsKDominatingSet.anti_k {D : Digraph V} {k₁ k₂ : ℕ} {X : Set V}
    (hX : D.IsKDominatingSet k₂ X) (hk : k₁ ≤ k₂) : D.IsKDominatingSet k₁ X :=
  Set.eq_univ_of_univ_subset (hX ▸ D.kCoveredSet_anti_k hk X)

/-- A set `X` is `1`-dominating in `D` iff every vertex outside `X` has an in-neighbor in `X`. -/
theorem isKDominatingSet_one_iff {D : Digraph V} {X : Set V} :
    D.IsKDominatingSet 1 X ↔ ∀ v : V, v ∉ X → ∃ u ∈ X, D.Adj u v := by
  rw [isKDominatingSet_def, kCoveredSet_one, Set.eq_univ_iff_forall]
  refine forall_congr' fun v ↦ ?_
  simp only [Set.mem_ofPred_eq, or_iff_not_imp_left]

/-- A `k`-dominating set `X` is **minimal** if removing any single vertex destroys
`k`-domination. -/
def IsMinimalKDominatingSet (D : Digraph V) (k : ℕ) (X : Set V) : Prop :=
  D.IsKDominatingSet k X ∧ ∀ v ∈ X, ¬ D.IsKDominatingSet k (X \ {v})

/-- Definitional unfolding of `Digraph.IsMinimalKDominatingSet`. -/
lemma isMinimalKDominatingSet_def (D : Digraph V) (k : ℕ) (X : Set V) :
    D.IsMinimalKDominatingSet k X =
      (D.IsKDominatingSet k X ∧ ∀ v ∈ X, ¬ D.IsKDominatingSet k (X \ {v})) := rfl

/-- Logical characterization of `Digraph.IsMinimalKDominatingSet`. -/
theorem isMinimalKDominatingSet_iff {D : Digraph V} {k : ℕ} {X : Set V} :
    D.IsMinimalKDominatingSet k X ↔
      D.IsKDominatingSet k X ∧ ∀ v ∈ X, ¬ D.IsKDominatingSet k (X \ {v}) := .rfl

/-- A vertex `v` is **`k`-redundant** in `X` if `v ∈ X` and `X \ {v}` remains `k`-dominating. -/
def IsRedundantVertex (D : Digraph V) (k : ℕ) (X : Set V) (v : V) : Prop :=
  v ∈ X ∧ D.IsKDominatingSet k (X \ {v})

/-- Definitional unfolding of `Digraph.IsRedundantVertex`. -/
lemma isRedundantVertex_def (D : Digraph V) (k : ℕ) (X : Set V) (v : V) :
    D.IsRedundantVertex k X v = (v ∈ X ∧ D.IsKDominatingSet k (X \ {v})) := rfl

/-- Logical characterization of `Digraph.IsRedundantVertex`. -/
theorem isRedundantVertex_iff {D : Digraph V} {k : ℕ} {X : Set V} {v : V} :
    D.IsRedundantVertex k X v ↔ v ∈ X ∧ D.IsKDominatingSet k (X \ {v}) := .rfl

/-- The set of `k`-redundant vertices in `X` with respect to `D`. -/
def redundantSet (D : Digraph V) (k : ℕ) (X : Set V) : Set V :=
  {v | D.IsRedundantVertex k X v}

/-- Definitional unfolding of `Digraph.redundantSet`. -/
lemma redundantSet_def (D : Digraph V) (k : ℕ) (X : Set V) :
    D.redundantSet k X = {v | D.IsRedundantVertex k X v} := rfl

/-- Membership characterization for `Digraph.redundantSet`. -/
@[simp, grind =] theorem mem_redundantSet_iff {D : Digraph V} {k : ℕ} {X : Set V} {v : V} :
    v ∈ D.redundantSet k X ↔ D.IsRedundantVertex k X v := .rfl

/-- Every `k`-redundant vertex of `X` belongs to `X`. -/
theorem redundantSet_subset (D : Digraph V) (k : ℕ) (X : Set V) :
    D.redundantSet k X ⊆ X := fun _ hv ↦ hv.1

/-- `X` is a minimal `k`-dominating set iff `X` is `k`-dominating and has no `k`-redundant
vertices. -/
theorem isMinimalKDominatingSet_iff_redundantSet_eq_empty {D : Digraph V} {k : ℕ} {X : Set V} :
    D.IsMinimalKDominatingSet k X ↔ D.IsKDominatingSet k X ∧ D.redundantSet k X = ∅ := by
  rw [isMinimalKDominatingSet_iff, Set.eq_empty_iff_forall_notMem]
  simp [isRedundantVertex_iff]

/-- A `k`-dominating set `X` is minimal iff its set of `k`-redundant vertices is empty. -/
theorem IsKDominatingSet.isMinimalKDominatingSet_iff_redundantSet_eq_empty
    {D : Digraph V} {k : ℕ} {X : Set V} (hX : D.IsKDominatingSet k X) :
    D.IsMinimalKDominatingSet k X ↔ D.redundantSet k X = ∅ := by
  rw [Digraph.isMinimalKDominatingSet_iff_redundantSet_eq_empty, and_iff_right hX]

end SetLevel

/-! ### 2. Finite Neighborhood Finsets, Finite $k$-Domination, and $k$-Domination Number -/

section FiniteLevel

variable {V W : Type*}

/-- The out-neighborhood of `v` in `D` as a `Finset V`, defined without requiring `[DecidableEq V]`
or `[DecidableRel D.Adj]` in the signature. -/
noncomputable def outNbrFinset [Fintype V] (D : Digraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter fun w ↦ D.Adj v w

/-- Bridge lemma identifying `D.outNbrFinset v` with `Finset.univ.filter (D.Adj v)` when
`D.Adj` is decidable. -/
lemma outNbrFinset_def [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) :
    D.outNbrFinset v = Finset.univ.filter fun w ↦ D.Adj v w := by
  classical ext w; simp [outNbrFinset]

/-- Coercing `D.outNbrFinset v` to `Set V` yields `D.outNeighborSet v`. -/
@[simp, norm_cast] theorem coe_outNbrFinset [Fintype V] (D : Digraph V) (v : V) :
    (D.outNbrFinset v : Set V) = D.outNeighborSet v := by
  classical ext w; simp [outNbrFinset]

/-- Membership characterization for `Digraph.outNbrFinset`. -/
@[simp, grind =] theorem mem_outNbrFinset_iff [Fintype V] {D : Digraph V} {v w : V} :
    w ∈ D.outNbrFinset v ↔ D.Adj v w := by
  classical simp [outNbrFinset]

/-- The cardinality of `D.outNbrFinset v` equals `D.outDegree v`. -/
theorem card_outNbrFinset_eq [Fintype V] (D : Digraph V) (v : V) :
    (D.outNbrFinset v).card = D.outDegree v := by
  classical
  rw [D.outDegree_eq_card_filter v, outNbrFinset_def]

/-- The in-neighborhood of `v` in `D` as a `Finset V`, defined without requiring `[DecidableEq V]`
or `[DecidableRel D.Adj]` in the signature. -/
noncomputable def inNbrFinset [Fintype V] (D : Digraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter fun u ↦ D.Adj u v

/-- Bridge lemma identifying `D.inNbrFinset v` with `Finset.univ.filter (fun u ↦ D.Adj u v)`
when `D.Adj` is decidable. -/
lemma inNbrFinset_def [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) :
    D.inNbrFinset v = Finset.univ.filter fun u ↦ D.Adj u v := by
  classical ext u; simp [inNbrFinset]

/-- Coercing `D.inNbrFinset v` to `Set V` yields `D.inNeighborSet v`. -/
@[simp, norm_cast] theorem coe_inNbrFinset [Fintype V] (D : Digraph V) (v : V) :
    (D.inNbrFinset v : Set V) = D.inNeighborSet v := by
  classical ext u; simp [inNbrFinset]

/-- Membership characterization for `Digraph.inNbrFinset`. -/
@[simp, grind =] theorem mem_inNbrFinset_iff [Fintype V] {D : Digraph V} {u v : V} :
    u ∈ D.inNbrFinset v ↔ D.Adj u v := by
  classical simp [inNbrFinset]

/-- The cardinality of `D.inNbrFinset v` equals `D.inDegree v`. -/
theorem card_inNbrFinset_eq [Fintype V] (D : Digraph V) (v : V) :
    (D.inNbrFinset v).card = D.inDegree v := by
  classical
  rw [D.inDegree_eq_card_filter v, inNbrFinset_def]

/-- The closed out-neighborhood `{v} ∪ N⁺(v)` of `v` in `D` as a `Finset V`. -/
noncomputable def closedOutNbrFinset [Fintype V] (D : Digraph V) (v : V) : Finset V := by
  classical exact insert v (D.outNbrFinset v)

/-- Bridge lemma identifying `D.closedOutNbrFinset v` with `insert v (D.outNbrFinset v)`
given `[DecidableEq V]`. -/
lemma closedOutNbrFinset_def [Fintype V] [DecidableEq V] (D : Digraph V) (v : V) :
    D.closedOutNbrFinset v = insert v (D.outNbrFinset v) := by
  classical ext w; simp [closedOutNbrFinset]

/-- Coercing `D.closedOutNbrFinset v` to `Set V` yields `insert v (D.outNeighborSet v)`. -/
@[simp, norm_cast] theorem coe_closedOutNbrFinset [Fintype V] (D : Digraph V) (v : V) :
    (D.closedOutNbrFinset v : Set V) = insert v (D.outNeighborSet v) := by
  classical ext w; simp [closedOutNbrFinset]

/-- Membership characterization for `Digraph.closedOutNbrFinset`. -/
@[simp, grind =] theorem mem_closedOutNbrFinset_iff [Fintype V] {D : Digraph V} {v w : V} :
    w ∈ D.closedOutNbrFinset v ↔ w = v ∨ D.Adj v w := by
  classical simp [closedOutNbrFinset]

/-- The closed in-neighborhood `{v} ∪ N⁻(v)` of `v` in `D` as a `Finset V`. -/
noncomputable def closedInNbrFinset [Fintype V] (D : Digraph V) (v : V) : Finset V := by
  classical exact insert v (D.inNbrFinset v)

/-- Bridge lemma identifying `D.closedInNbrFinset v` with `insert v (D.inNbrFinset v)`
given `[DecidableEq V]`. -/
lemma closedInNbrFinset_def [Fintype V] [DecidableEq V] (D : Digraph V) (v : V) :
    D.closedInNbrFinset v = insert v (D.inNbrFinset v) := by
  classical ext u; simp [closedInNbrFinset]

/-- Coercing `D.closedInNbrFinset v` to `Set V` yields `insert v (D.inNeighborSet v)`. -/
@[simp, norm_cast] theorem coe_closedInNbrFinset [Fintype V] (D : Digraph V) (v : V) :
    (D.closedInNbrFinset v : Set V) = insert v (D.inNeighborSet v) := by
  classical ext u; simp [closedInNbrFinset]

/-- Membership characterization for `Digraph.closedInNbrFinset`. -/
@[simp, grind =] theorem mem_closedInNbrFinset_iff [Fintype V] {D : Digraph V} {u v : V} :
    u ∈ D.closedInNbrFinset v ↔ u = v ∨ D.Adj u v := by
  classical simp [closedInNbrFinset]

/-- The finset of vertices `k`-covered by a finset `X` in a finite digraph `D`. -/
noncomputable def kCoveredFinset [Fintype V] (D : Digraph V) (k : ℕ) (X : Finset V) :
    Finset V := by
  classical exact Finset.univ.filter fun v ↦ v ∈ X ∨ k ≤ (D.inNbrFinset v ∩ X).card

/-- Bridge lemma expressing `D.kCoveredFinset k X` via `Finset.filter` given `[DecidableEq V]`. -/
lemma kCoveredFinset_def [Fintype V] [DecidableEq V] (D : Digraph V) (k : ℕ) (X : Finset V) :
    D.kCoveredFinset k X =
      Finset.univ.filter fun v ↦ v ∈ X ∨ k ≤ (D.inNbrFinset v ∩ X).card := by
  ext v
  simp only [kCoveredFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  congr!

/-- Coercing `D.kCoveredFinset k X` to `Set V` yields `D.kCoveredSet k (X : Set V)`. -/
@[simp, norm_cast] theorem coe_kCoveredFinset [Fintype V] (D : Digraph V) (k : ℕ)
    (X : Finset V) : (D.kCoveredFinset k X : Set V) = D.kCoveredSet k (X : Set V) := by
  classical
  ext v
  simp only [Finset.mem_coe, kCoveredFinset_def, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mem_kCoveredSet_iff, ← coe_inNbrFinset, ← Finset.coe_inter,
    Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
  simp only [Finset.mem_coe]

/-- Set-cardinality membership characterization for `Digraph.kCoveredFinset` without requiring
`[DecidableEq V]`. -/
theorem mem_kCoveredFinset_iff_encard [Fintype V] {D : Digraph V} {k : ℕ} {X : Finset V}
    {v : V} :
    v ∈ D.kCoveredFinset k X ↔
      v ∈ X ∨ (k : ℕ∞) ≤ ((D.inNbrFinset v : Set V) ∩ X).encard := by
  rw [← Finset.mem_coe, coe_kCoveredFinset, mem_kCoveredSet_iff, coe_inNbrFinset,
    Finset.mem_coe]

/-- Membership characterization for `Digraph.kCoveredFinset`. -/
@[simp, grind =] theorem mem_kCoveredFinset_iff [Fintype V] [DecidableEq V] {D : Digraph V}
    {k : ℕ} {X : Finset V} {v : V} :
    v ∈ D.kCoveredFinset k X ↔ v ∈ X ∨ k ≤ (D.inNbrFinset v ∩ X).card := by
  simp only [kCoveredFinset_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every vertex in `X` lies in `D.kCoveredFinset k X`. -/
theorem subset_kCoveredFinset [Fintype V] (D : Digraph V) (k : ℕ) (X : Finset V) :
    X ⊆ D.kCoveredFinset k X := fun _ hv ↦ mem_kCoveredFinset_iff_encard.mpr (.inl hv)

/-- `k`-coverage on finsets is monotone with respect to finset inclusion. -/
@[gcongr, mono] theorem kCoveredFinset_mono [Fintype V] (D : Digraph V) (k : ℕ)
    {X Y : Finset V} (hXY : X ⊆ Y) : D.kCoveredFinset k X ⊆ D.kCoveredFinset k Y := by
  rw [← Finset.coe_subset, coe_kCoveredFinset, coe_kCoveredFinset]
  exact D.kCoveredSet_mono k hXY

/-- The full vertex finset `Finset.univ` `k`-covers all vertices for every `k`. -/
@[simp] theorem kCoveredFinset_univ [Fintype V] (D : Digraph V) (k : ℕ) :
    D.kCoveredFinset k Finset.univ = Finset.univ :=
  Finset.eq_univ_of_forall fun v ↦ D.subset_kCoveredFinset k Finset.univ (Finset.mem_univ v)

/-- For `k = 1`, `D.kCoveredFinset 1 X` equals the union of closed out-neighborhoods of `X`. -/
theorem kCoveredFinset_one [Fintype V] [DecidableEq V] (D : Digraph V) (X : Finset V) :
    D.kCoveredFinset 1 X = X.biUnion D.closedOutNbrFinset := by
  ext v
  rw [mem_kCoveredFinset_iff, Nat.succ_le_iff, Finset.card_pos, Finset.mem_biUnion]
  simp only [Finset.Nonempty, Finset.mem_inter, mem_inNbrFinset_iff,
    mem_closedOutNbrFinset_iff]
  exact ⟨fun h ↦ h.elim (fun hv ↦ ⟨v, hv, .inl rfl⟩) fun ⟨u, huv, huX⟩ ↦ ⟨u, huX, .inr huv⟩,
    fun ⟨u, huX, h⟩ ↦ h.elim (fun hvu ↦ .inl (hvu ▸ huX)) fun huv ↦ .inr ⟨u, huv, huX⟩⟩

/-- A finset `X` is a **`k`-dominating finset** of `D` if `D.kCoveredFinset k X = Finset.univ`. -/
def IsKDominatingFinset [Fintype V] (D : Digraph V) (k : ℕ) (X : Finset V) : Prop :=
  D.kCoveredFinset k X = Finset.univ

/-- Definitional unfolding of `Digraph.IsKDominatingFinset`. -/
lemma isKDominatingFinset_def [Fintype V] (D : Digraph V) (k : ℕ) (X : Finset V) :
    D.IsKDominatingFinset k X = (D.kCoveredFinset k X = Finset.univ) := rfl

/-- A finset `X` is `k`-dominating iff its coercion `(X : Set V)` is a `k`-dominating set. -/
theorem isKDominatingFinset_iff_coe [Fintype V] (D : Digraph V) (k : ℕ) (X : Finset V) :
    D.IsKDominatingFinset k X ↔ D.IsKDominatingSet k (X : Set V) := by
  rw [isKDominatingFinset_def, isKDominatingSet_def, ← coe_kCoveredFinset,
    ← Finset.coe_univ, Finset.coe_inj]

/-- Pointwise characterization of `Digraph.IsKDominatingFinset`. -/
theorem isKDominatingFinset_iff [Fintype V] [DecidableEq V] {D : Digraph V} {k : ℕ}
    {X : Finset V} :
    D.IsKDominatingFinset k X ↔ ∀ v : V, v ∈ X ∨ k ≤ (D.inNbrFinset v ∩ X).card := by
  rw [isKDominatingFinset_def, Finset.eq_univ_iff_forall]
  simp only [mem_kCoveredFinset_iff]

/-- Decidability of `k`-domination for finsets in a finite decidable digraph. -/
instance decidablePredIsKDominatingFinset [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (k : ℕ) : DecidablePred (D.IsKDominatingFinset k) := fun X ↦
  decidable_of_iff'
    (∀ v : V, v ∈ X ∨ k ≤ ((Finset.univ.filter fun u ↦ D.Adj u v) ∩ X).card)
    (by simp only [isKDominatingFinset_iff, inNbrFinset_def])

/-- `Finset.univ` is a `k`-dominating finset for every `k`. -/
theorem isKDominatingFinset_univ [Fintype V] (D : Digraph V) (k : ℕ) :
    D.IsKDominatingFinset k Finset.univ := D.kCoveredFinset_univ k

/-- Any superset finset of a `k`-dominating finset is `k`-dominating. -/
theorem IsKDominatingFinset.mono [Fintype V] {D : Digraph V} {k : ℕ} {X Y : Finset V}
    (hX : D.IsKDominatingFinset k X) (hXY : X ⊆ Y) : D.IsKDominatingFinset k Y :=
  (D.isKDominatingFinset_iff_coe k Y).mpr
    (((D.isKDominatingFinset_iff_coe k X).mp hX).mono hXY)

/-- Adding directed arcs preserves `k`-dominating finsets. -/
theorem IsKDominatingFinset.of_le [Fintype V] {D₁ D₂ : Digraph V} {k : ℕ} {X : Finset V}
    (hX : D₁.IsKDominatingFinset k X) (hD : D₁ ≤ D₂) : D₂.IsKDominatingFinset k X :=
  (D₂.isKDominatingFinset_iff_coe k X).mpr
    (((D₁.isKDominatingFinset_iff_coe k X).mp hX).of_le hD)

/-- Every `k₂`-dominating finset is also `k₁`-dominating whenever `k₁ ≤ k₂`. -/
theorem IsKDominatingFinset.anti_k [Fintype V] {D : Digraph V} {k₁ k₂ : ℕ} {X : Finset V}
    (hX : D.IsKDominatingFinset k₂ X) (hk : k₁ ≤ k₂) : D.IsKDominatingFinset k₁ X :=
  (D.isKDominatingFinset_iff_coe k₁ X).mpr
    (((D.isKDominatingFinset_iff_coe k₂ X).mp hX).anti_k hk)

/-- A `k`-dominating finset `X` is **minimal** if erasing any element yields a non-`k`-dominating
finset. -/
def IsMinimalKDominatingFinset [Fintype V] (D : Digraph V) (k : ℕ) (X : Finset V) : Prop := by
  classical exact D.IsKDominatingFinset k X ∧ ∀ v ∈ X, ¬ D.IsKDominatingFinset k (X.erase v)

/-- Bridge lemma expressing `Digraph.IsMinimalKDominatingFinset` using the ambient `[DecidableEq V]`
instance. -/
lemma isMinimalKDominatingFinset_def [Fintype V] [DecidableEq V] (D : Digraph V) (k : ℕ)
    (X : Finset V) :
    D.IsMinimalKDominatingFinset k X =
      (D.IsKDominatingFinset k X ∧ ∀ v ∈ X, ¬ D.IsKDominatingFinset k (X.erase v)) := by
  classical simp only [IsMinimalKDominatingFinset]; convert rfl

/-- Logical characterization of `Digraph.IsMinimalKDominatingFinset`. -/
theorem isMinimalKDominatingFinset_iff [Fintype V] [DecidableEq V] (D : Digraph V) (k : ℕ)
    (X : Finset V) :
    D.IsMinimalKDominatingFinset k X ↔
      D.IsKDominatingFinset k X ∧ ∀ v ∈ X, ¬ D.IsKDominatingFinset k (X.erase v) :=
  Iff.of_eq (D.isMinimalKDominatingFinset_def k X)

/-- Decidability of minimal `k`-domination for finsets in a finite decidable digraph. -/
instance decidablePredIsMinimalKDominatingFinset [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (k : ℕ) : DecidablePred (D.IsMinimalKDominatingFinset k) := fun X ↦
  decidable_of_iff'
    (D.IsKDominatingFinset k X ∧ ∀ v ∈ X, ¬ D.IsKDominatingFinset k (X.erase v))
    (D.isMinimalKDominatingFinset_iff k X)

/-- Every minimal `k`-dominating finset is `k`-dominating. -/
theorem IsMinimalKDominatingFinset.isKDominatingFinset [Fintype V] {D : Digraph V} {k : ℕ}
    {X : Finset V} (hX : D.IsMinimalKDominatingFinset k X) : D.IsKDominatingFinset k X := by
  classical exact (D.isMinimalKDominatingFinset_iff k X).mp hX |>.1

/-- A finset `X` is a minimal `k`-dominating finset iff `(X : Set V)` is a minimal
`k`-dominating set. -/
theorem isMinimalKDominatingFinset_iff_coe [Fintype V] (D : Digraph V) (k : ℕ) (X : Finset V) :
    D.IsMinimalKDominatingFinset k X ↔ D.IsMinimalKDominatingSet k (X : Set V) := by
  classical
  rw [isMinimalKDominatingFinset_def, isMinimalKDominatingSet_iff, isKDominatingFinset_iff_coe]
  simp only [Finset.mem_coe, isKDominatingFinset_iff_coe, Finset.coe_erase]

/-- Every `k`-dominating finset `X` contains a minimal `k`-dominating subfinset `Y ⊆ X`. -/
theorem exists_isMinimalKDominatingFinset_subset [Fintype V] (D : Digraph V) (k : ℕ)
    {X : Finset V} (hX : D.IsKDominatingFinset k X) :
    ∃ Y ⊆ X, D.IsMinimalKDominatingFinset k Y := by
  classical
  induction hcard : X.card using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    by_cases hmin : D.IsMinimalKDominatingFinset k X
    · exact ⟨X, Finset.Subset.rfl, hmin⟩
    · have hex : ∃ v ∈ X, D.IsKDominatingFinset k (X.erase v) := by
        by_contra hnone
        push Not at hnone
        exact hmin ((D.isMinimalKDominatingFinset_iff k X).mpr ⟨hX, hnone⟩)
      obtain ⟨v, hvX, hdom⟩ := hex
      have hlt : (X.erase v).card < n := hcard ▸ Finset.card_erase_lt_of_mem hvX
      obtain ⟨Y, hYX, hYmin⟩ := ih (X.erase v).card hlt hdom rfl
      exact ⟨Y, hYX.trans (Finset.erase_subset v X), hYmin⟩

/-- The **`k`-domination number** $\gamma_k(D)$ of a finite digraph `D`: the minimum cardinality of
a `k`-dominating finset in `D`. -/
noncomputable def kDominationNumber [Fintype V] (D : Digraph V) (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ X : Finset V, D.IsKDominatingFinset k X ∧ X.card = m}

/-- Definitional unfolding of `Digraph.kDominationNumber`. -/
lemma kDominationNumber_def [Fintype V] (D : Digraph V) (k : ℕ) :
    D.kDominationNumber k =
      sInf {m : ℕ | ∃ X : Finset V, D.IsKDominatingFinset k X ∧ X.card = m} := rfl

/-- Every finite digraph admits a `k`-dominating finset achieving `D.kDominationNumber k`. -/
theorem exists_isKDominatingFinset_card_eq_kDominationNumber [Fintype V] (D : Digraph V)
    (k : ℕ) : ∃ X : Finset V, D.IsKDominatingFinset k X ∧ X.card = D.kDominationNumber k := by
  rw [kDominationNumber_def]
  exact Nat.sInf_mem (s := {m : ℕ | ∃ X : Finset V, D.IsKDominatingFinset k X ∧ X.card = m})
    ⟨Fintype.card V, Finset.univ, D.isKDominatingFinset_univ k, Finset.card_univ⟩

/-- The `k`-domination number of `D` is at most the cardinality of any `k`-dominating finset. -/
theorem kDominationNumber_le_of_isKDominatingFinset [Fintype V] {D : Digraph V} {k : ℕ}
    {X : Finset V} (hX : D.IsKDominatingFinset k X) : D.kDominationNumber k ≤ X.card := by
  rw [kDominationNumber_def]
  exact Nat.sInf_le ⟨X, hX, rfl⟩

/-- The `k`-domination number of `D` is at most `Fintype.card V`. -/
theorem kDominationNumber_le_card [Fintype V] (D : Digraph V) (k : ℕ) :
    D.kDominationNumber k ≤ Fintype.card V :=
  (D.kDominationNumber_le_of_isKDominatingFinset (D.isKDominatingFinset_univ k)).trans_eq
    Finset.card_univ

/-- Every finite digraph admits a minimal `k`-dominating finset achieving
`D.kDominationNumber k`. -/
theorem exists_isMinimalKDominatingFinset_card_eq_kDominationNumber [Fintype V] (D : Digraph V)
    (k : ℕ) :
    ∃ X : Finset V, D.IsMinimalKDominatingFinset k X ∧ X.card = D.kDominationNumber k := by
  obtain ⟨X, hX, hcard⟩ := D.exists_isKDominatingFinset_card_eq_kDominationNumber k
  obtain ⟨Y, hYX, hYmin⟩ := D.exists_isMinimalKDominatingFinset_subset k hX
  have hle : D.kDominationNumber k ≤ Y.card :=
    D.kDominationNumber_le_of_isKDominatingFinset hYmin.isKDominatingFinset
  have hge : Y.card ≤ D.kDominationNumber k := hcard ▸ Finset.card_le_card hYX
  exact ⟨Y, hYmin, le_antisymm hge hle⟩

/-- Adding directed arcs cannot increase the `k`-domination number. -/
theorem kDominationNumber_anti [Fintype V] {D₁ D₂ : Digraph V} (hD : D₁ ≤ D₂) (k : ℕ) :
    D₂.kDominationNumber k ≤ D₁.kDominationNumber k := by
  obtain ⟨X, hX, hcard⟩ := D₁.exists_isKDominatingFinset_card_eq_kDominationNumber k
  exact (D₂.kDominationNumber_le_of_isKDominatingFinset (hX.of_le hD)).trans_eq hcard

/-- The `k`-domination number is monotone nondecreasing in `k`. -/
theorem kDominationNumber_mono_k [Fintype V] (D : Digraph V) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    D.kDominationNumber k₁ ≤ D.kDominationNumber k₂ := by
  obtain ⟨X, hX, hcard⟩ := D.exists_isKDominatingFinset_card_eq_kDominationNumber k₂
  exact (D.kDominationNumber_le_of_isKDominatingFinset (hX.anti_k hk)).trans_eq hcard

/-- On an empty vertex type, the `k`-domination number is `0`. -/
@[simp] theorem kDominationNumber_of_isEmpty [Fintype V] [IsEmpty V] (D : Digraph V) (k : ℕ) :
    D.kDominationNumber k = 0 :=
  Nat.eq_zero_of_le_zero ((D.kDominationNumber_le_card k).trans_eq Fintype.card_eq_zero)

/-- On a nonempty vertex type, `1 ≤ D.kDominationNumber k` whenever `1 ≤ k`. -/
theorem one_le_kDominationNumber_of_nonempty [Fintype V] [Nonempty V] (D : Digraph V) {k : ℕ}
    (hk : 1 ≤ k) : 1 ≤ D.kDominationNumber k := by
  classical
  obtain ⟨X, hX, hcard⟩ := D.exists_isKDominatingFinset_card_eq_kDominationNumber k
  rw [← hcard]
  refine Finset.card_pos.mpr ?_
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  subst hempty
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv := (isKDominatingFinset_iff.mp hX) v
  rw [Finset.inter_empty, Finset.card_empty] at hv
  simp only [Finset.notMem_empty, false_or] at hv
  omega

private lemma isKDominatingSet_image_imp {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {k : ℕ} {X : Set V} (hX : D.IsKDominatingSet k X) : E.IsKDominatingSet k (φ '' X) := by
  rw [isKDominatingSet_iff]
  intro w
  obtain ⟨v, rfl⟩ := φ.surjective w
  rcases (isKDominatingSet_iff.mp hX) v with hvX | hcard
  · exact .inl ⟨v, hvX, rfl⟩
  · refine .inr (hcard.trans_eq ?_)
    rw [← φ.injective.encard_image]
    congr 1
    ext u
    simp only [Set.mem_image, Set.mem_inter_iff, mem_inNeighborSet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, ⟨hxv, hxX⟩, rfl⟩
      exact ⟨φ.map_rel_iff.mpr hxv, x, hxX, rfl⟩
    · rintro ⟨huv, x, hxX, rfl⟩
      exact ⟨x, ⟨φ.map_rel_iff.mp huv, hxX⟩, rfl⟩

/-- Digraph isomorphisms preserve and reflect `k`-dominating sets under set image. -/
theorem Iso.isKDominatingSet_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {k : ℕ} {X : Set V} : E.IsKDominatingSet k (φ '' X) ↔ D.IsKDominatingSet k X := by
  refine ⟨fun h ↦ ?_, isKDominatingSet_image_imp φ⟩
  have heq : φ.symm '' (φ '' X) = X := by
    rw [Set.image_image]
    ext v
    simp
  simpa [heq] using isKDominatingSet_image_imp φ.symm h

/-- Digraph isomorphisms preserve and reflect `k`-dominating finsets under `Finset.map`. -/
theorem Iso.isKDominatingFinset_map_iff [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {k : ℕ} {X : Finset V} :
    E.IsKDominatingFinset k (X.map φ.toEquiv.toEmbedding) ↔ D.IsKDominatingFinset k X := by
  simpa [isKDominatingFinset_iff_coe, Finset.coe_map] using
    (Iso.isKDominatingSet_image_iff φ (k := k) (X := (X : Set V)))

/-- Digraph isomorphisms preserve and reflect `k`-dominating finsets under `Finset.image`. -/
theorem Iso.isKDominatingFinset_image_iff [Fintype V] [Fintype W] [DecidableEq W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {k : ℕ} {X : Finset V} :
    E.IsKDominatingFinset k (X.image φ) ↔ D.IsKDominatingFinset k X := by
  simpa [isKDominatingFinset_iff_coe, Finset.coe_image] using
    (Iso.isKDominatingSet_image_iff φ (k := k) (X := (X : Set V)))

/-- Digraph isomorphisms preserve the `k`-domination number. -/
theorem Iso.kDominationNumber_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (k : ℕ) : D.kDominationNumber k = E.kDominationNumber k := by
  rw [kDominationNumber_def, kDominationNumber_def]
  congr 1; ext m
  refine ⟨fun ⟨X, hX, hc⟩ ↦ ⟨X.map φ.toEquiv.toEmbedding,
      (Iso.isKDominatingFinset_map_iff φ).mpr hX, by simpa using hc⟩,
    fun ⟨Y, hY, hc⟩ ↦ ⟨Y.map φ.symm.toEquiv.toEmbedding,
      (Iso.isKDominatingFinset_map_iff φ.symm).mpr hY, by simpa using hc⟩⟩

end FiniteLevel

end Digraph

/-! ### 3. Simple Graph $k$-Domination Specialization -/

namespace SimpleGraph

section KDomination

variable {V : Type*}

private lemma toDigraph_inNeighborSet_eq (G : SimpleGraph V) (v : V) :
    G.toDigraph.inNeighborSet v = G.neighborSet v := by
  ext u
  simp [G.adj_comm]

/-- The set of vertices `k`-covered by `X` in a simple graph `G`, defined via its bidirected
digraph `G.toDigraph`. -/
def kCoveredSet (G : SimpleGraph V) (k : ℕ) (X : Set V) : Set V :=
  G.toDigraph.kCoveredSet k X

/-- Definitional unfolding of `SimpleGraph.kCoveredSet`. -/
lemma kCoveredSet_def (G : SimpleGraph V) (k : ℕ) (X : Set V) :
    G.kCoveredSet k X = G.toDigraph.kCoveredSet k X := rfl

/-- Membership characterization for `SimpleGraph.kCoveredSet`. -/
@[simp, grind =] theorem mem_kCoveredSet_iff {G : SimpleGraph V} {k : ℕ} {X : Set V} {v : V} :
    v ∈ G.kCoveredSet k X ↔ v ∈ X ∨ (k : ℕ∞) ≤ (G.neighborSet v ∩ X).encard := by
  rw [kCoveredSet_def, Digraph.mem_kCoveredSet_iff, G.toDigraph_inNeighborSet_eq v]

/-- A vertex subset `X` is a **`k`-dominating set** of a simple graph `G` if it is `k`-dominating
in `G.toDigraph`. -/
def IsKDominatingSet (G : SimpleGraph V) (k : ℕ) (X : Set V) : Prop :=
  G.toDigraph.IsKDominatingSet k X

/-- Definitional unfolding of `SimpleGraph.IsKDominatingSet`. -/
lemma isKDominatingSet_def (G : SimpleGraph V) (k : ℕ) (X : Set V) :
    G.IsKDominatingSet k X = G.toDigraph.IsKDominatingSet k X := rfl

/-- Pointwise characterization of `SimpleGraph.IsKDominatingSet`. -/
@[simp, grind =] theorem isKDominatingSet_iff {G : SimpleGraph V} {k : ℕ} {X : Set V} :
    G.IsKDominatingSet k X ↔ ∀ v : V, v ∈ X ∨ (k : ℕ∞) ≤ (G.neighborSet v ∩ X).encard := by
  rw [isKDominatingSet_def, Digraph.isKDominatingSet_iff]
  simp_rw [G.toDigraph_inNeighborSet_eq]

/-- The **`k`-domination number** $\gamma_k(G)$ of a finite simple graph `G`. -/
noncomputable def kDominationNumber [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  G.toDigraph.kDominationNumber k

/-- Definitional unfolding of `SimpleGraph.kDominationNumber`. -/
lemma kDominationNumber_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.kDominationNumber k = G.toDigraph.kDominationNumber k := rfl

/-- For `k = 1`, `SimpleGraph.IsKDominatingSet 1 X` coincides with `SimpleGraph.IsDominatingSet X`.
-/
theorem isKDominatingSet_one_iff (G : SimpleGraph V) (X : Set V) :
    G.IsKDominatingSet 1 X ↔ G.IsDominatingSet X := by
  rw [isKDominatingSet_def, Digraph.isKDominatingSet_one_iff, SimpleGraph.isDominatingSet_iff]
  refine forall_congr' fun v ↦ ?_
  simp only [SimpleGraph.toDigraph_adj, or_iff_not_imp_left]
  exact ⟨fun h hv ↦ let ⟨u, hu, huv⟩ := h hv; ⟨u, hu, huv.symm⟩,
    fun h hv ↦ let ⟨u, hu, hvu⟩ := h hv; ⟨u, hu, hvu.symm⟩⟩

/-- For `k = 1`, `SimpleGraph.kDominationNumber 1` equals `SimpleGraph.dominationNumber`. -/
theorem kDominationNumber_one_eq_dominationNumber [Fintype V] (G : SimpleGraph V) :
    G.kDominationNumber 1 = G.dominationNumber := by
  rw [kDominationNumber_def, Digraph.kDominationNumber_def, G.dominationNumber_def]
  congr 1; ext m
  simp only [Digraph.isKDominatingFinset_iff_coe, ← isKDominatingSet_def, isKDominatingSet_one_iff]

end KDomination

end SimpleGraph

/-! ### 4. Integer Linear Programming (ILP) Characterization -/

namespace Digraph

section ILP

variable {V : Type*}

/-- Feasibility predicate for the integer linear programming formulation of `k`-domination on a
finite digraph `D`: `x : V → ℤ` takes binary values in `{0, 1}` and satisfies
`k ≤ k * x v + ∑ u ∈ D.inNbrFinset v, x u` at every vertex `v`. -/
def IsKDominatingILP [Fintype V] (D : Digraph V) (k : ℕ) (x : V → ℤ) : Prop :=
  (∀ v, x v = 0 ∨ x v = 1) ∧ ∀ v, (k : ℤ) ≤ (k : ℤ) * x v + ∑ u ∈ D.inNbrFinset v, x u

/-- Definitional unfolding of `Digraph.IsKDominatingILP`. -/
lemma isKDominatingILP_def [Fintype V] (D : Digraph V) (k : ℕ) (x : V → ℤ) :
    D.IsKDominatingILP k x =
      ((∀ v, x v = 0 ∨ x v = 1) ∧
        ∀ v, (k : ℤ) ≤ (k : ℤ) * x v + ∑ u ∈ D.inNbrFinset v, x u) := rfl

private lemma sum_inNbrFinset_eq_card_inter [Fintype V] [DecidableEq V] (D : Digraph V)
    (X : Finset V) {x : V → ℤ} (hx1 : ∀ v ∈ X, x v = 1) (hx0 : ∀ v ∉ X, x v = 0) (v : V) :
    ∑ u ∈ D.inNbrFinset v, x u = ((D.inNbrFinset v ∩ X).card : ℤ) := by
  have hx : ∀ u, x u = if u ∈ X then (1 : ℤ) else 0 := fun u ↦ by
    split_ifs with hu; exacts [hx1 u hu, hx0 u hu]
  simp_rw [hx, Finset.sum_boole, Finset.filter_mem_eq_inter]

/-- Feasible vectors of the `k`-domination ILP are precisely the `{0, 1}` indicator functions of
`k`-dominating finsets. -/
theorem isKDominatingILP_iff_isKDominatingFinset [Fintype V] (D : Digraph V) (k : ℕ)
    (x : V → ℤ) :
    D.IsKDominatingILP k x ↔
      ∃ X : Finset V, D.IsKDominatingFinset k X ∧ (∀ v ∈ X, x v = 1) ∧ (∀ v ∉ X, x v = 0) := by
  classical
  rw [isKDominatingILP_def]
  constructor
  · rintro ⟨hbin, hineq⟩
    let X : Finset V := Finset.univ.filter fun v ↦ x v = 1
    have hx1 : ∀ v ∈ X, x v = 1 := fun v hv ↦ (Finset.mem_filter.mp hv).2
    have hx0 : ∀ v ∉ X, x v = 0 := fun v hv ↦ by
      have hne : x v ≠ 1 := fun h1 ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1⟩)
      exact (hbin v).resolve_right hne
    refine ⟨X, isKDominatingFinset_iff.mpr fun v ↦ ?_, hx1, hx0⟩
    have hv_ineq := hineq v
    rw [sum_inNbrFinset_eq_card_inter D X hx1 hx0 v] at hv_ineq
    by_cases hv : v ∈ X
    · exact .inl hv
    · refine .inr ?_
      rw [hx0 v hv, mul_zero, zero_add] at hv_ineq
      exact Int.ofNat_le.mp hv_ineq
  · rintro ⟨X, hX, hx1, hx0⟩
    refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
    · by_cases hv : v ∈ X
      · exact .inr (hx1 v hv)
      · exact .inl (hx0 v hv)
    · rw [sum_inNbrFinset_eq_card_inter D X hx1 hx0 v]
      rcases (isKDominatingFinset_iff.mp hX) v with hv | hcard
      · rw [hx1 v hv, mul_one]
        omega
      · by_cases hv : v ∈ X
        · rw [hx1 v hv, mul_one]
          omega
        · rw [hx0 v hv, mul_zero, zero_add]
          exact Int.ofNat_le.mpr hcard

/-- Indicator-function specialization of `Digraph.isKDominatingILP_iff_isKDominatingFinset`. -/
theorem isKDominatingILP_ite_iff [Fintype V] [DecidableEq V] (D : Digraph V) (k : ℕ)
    (X : Finset V) :
    D.IsKDominatingILP k (fun v ↦ if v ∈ X then 1 else 0) ↔ D.IsKDominatingFinset k X := by
  rw [isKDominatingILP_iff_isKDominatingFinset]
  refine ⟨?_, fun hX ↦ ⟨X, hX, fun v hv ↦ by simp [hv], fun v hv ↦ by simp [hv]⟩⟩
  rintro ⟨Y, hY, hy1, hy0⟩
  have hXY : X = Y := Finset.ext fun v ↦ by
    by_cases hvX : v ∈ X <;> by_cases hvY : v ∈ Y
    · simp [hvX, hvY]
    · have h0 := hy0 v hvY; simp [hvX] at h0
    · have h1 := hy1 v hvY; simp [hvX] at h1
    · simp [hvX, hvY]
  exact hXY ▸ hY

/-- Every feasible solution `x` to the `k`-domination ILP has coordinate sum at least
`D.kDominationNumber k`. -/
theorem kDominationNumber_le_sum_of_isKDominatingILP [Fintype V] {D : Digraph V} {k : ℕ}
    {x : V → ℤ} (hx : D.IsKDominatingILP k x) : (D.kDominationNumber k : ℤ) ≤ ∑ v, x v := by
  classical
  obtain ⟨X, hX, hx1, hx0⟩ := (D.isKDominatingILP_iff_isKDominatingFinset k x).mp hx
  have hsum : ∑ v, x v = (X.card : ℤ) := by
    have hxite : ∀ v, x v = if v ∈ X then (1 : ℤ) else 0 := fun v ↦ by
      split_ifs with hv; exacts [hx1 v hv, hx0 v hv]
    simp_rw [hxite, Finset.sum_boole, Finset.filter_univ_mem]
  rw [hsum]
  exact Int.ofNat_le.mpr (D.kDominationNumber_le_of_isKDominatingFinset hX)

/-- There exists a feasible solution `x` to the `k`-domination ILP whose coordinate sum equals
`D.kDominationNumber k`. -/
theorem exists_isKDominatingILP_sum_eq [Fintype V] (D : Digraph V) (k : ℕ) :
    ∃ x : V → ℤ, D.IsKDominatingILP k x ∧ ∑ v, x v = D.kDominationNumber k := by
  classical
  obtain ⟨X, hX, hcard⟩ := D.exists_isKDominatingFinset_card_eq_kDominationNumber k
  refine ⟨fun v ↦ if v ∈ X then 1 else 0,
    (D.isKDominatingILP_iff_isKDominatingFinset k _).mpr
      ⟨X, hX, fun v hv ↦ by simp [hv], fun v hv ↦ by simp [hv]⟩, ?_⟩
  simp_rw [Finset.sum_boole, Finset.filter_univ_mem, hcard]

end ILP

/-! ### 5. Nontrivial Concrete Witnesses on `cycleFinThree` -/

section Witnesses

private lemma cycleFinThree_inNbrFinset_zero :
    cycleFinThree.inNbrFinset 0 = {2} := by
  ext u; fin_cases u <;> simp

private lemma cycleFinThree_inNbrFinset_one :
    cycleFinThree.inNbrFinset 1 = {0} := by
  ext u; fin_cases u <;> simp

private lemma cycleFinThree_inNbrFinset_two :
    cycleFinThree.inNbrFinset 2 = {1} := by
  ext u; fin_cases u <;> simp

private lemma card_cycleFinThree_inNbrFinset (v : Fin 3) :
    (cycleFinThree.inNbrFinset v).card = 1 := by
  fin_cases v <;>
    simp [cycleFinThree_inNbrFinset_zero, cycleFinThree_inNbrFinset_one,
      cycleFinThree_inNbrFinset_two]

/-- Exact $1$-domination number witness: the directed $3$-cycle `cycleFinThree` has
$\gamma_1(\vec{C}_3) = 2$. -/
theorem kDominationNumber_cycleFinThree_one : cycleFinThree.kDominationNumber 1 = 2 := by
  refine le_antisymm ?_ ?_
  · have hdom : cycleFinThree.IsKDominatingFinset 1 ({0, 1} : Finset (Fin 3)) := by
      rw [isKDominatingFinset_iff]
      intro v
      fin_cases v
      · exact .inl (by simp)
      · exact .inl (by simp)
      · refine .inr ?_
        change 1 ≤ (cycleFinThree.inNbrFinset 2 ∩ {0, 1}).card
        rw [cycleFinThree_inNbrFinset_two]
        decide
    exact (cycleFinThree.kDominationNumber_le_of_isKDominatingFinset hdom).trans_eq (by decide)
  · obtain ⟨X, hX, hcard⟩ := cycleFinThree.exists_isKDominatingFinset_card_eq_kDominationNumber 1
    rw [← hcard]
    by_contra hlt
    have hle : X.card ≤ 1 := Nat.lt_succ_iff.mp (Nat.not_le.mp hlt)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · obtain rfl := Finset.card_eq_zero.mp h0
      have hv0 := (isKDominatingFinset_iff.mp hX) 0
      simp at hv0
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      fin_cases a
      · have hv2 := (isKDominatingFinset_iff.mp hX) 2
        rw [cycleFinThree_inNbrFinset_two] at hv2
        simp at hv2
      · have hv0 := (isKDominatingFinset_iff.mp hX) 0
        rw [cycleFinThree_inNbrFinset_zero] at hv0
        simp at hv0
      · have hv1 := (isKDominatingFinset_iff.mp hX) 1
        rw [cycleFinThree_inNbrFinset_one] at hv1
        simp at hv1

/-- Exact $2$-domination number witness: because every vertex of `cycleFinThree` has indegree `1`,
its $2$-domination number is $\gamma_2(\vec{C}_3) = 3$. -/
theorem kDominationNumber_cycleFinThree_two : cycleFinThree.kDominationNumber 2 = 3 := by
  refine le_antisymm ((cycleFinThree.kDominationNumber_le_card 2).trans_eq (by decide)) ?_
  obtain ⟨X, hX, hcard⟩ := cycleFinThree.exists_isKDominatingFinset_card_eq_kDominationNumber 2
  have huniv : X = Finset.univ := Finset.eq_univ_iff_forall.mpr fun v ↦ by
    rcases (isKDominatingFinset_iff.mp hX) v with hv | h2
    · exact hv
    · have hle : (cycleFinThree.inNbrFinset v ∩ X).card ≤ 1 :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq
          (card_cycleFinThree_inNbrFinset v)
      omega
  rw [← hcard, huniv, Finset.card_univ, Fintype.card_fin]

private lemma isKDominatingSet_one_cycleFinThree_univ_sdiff (a : Fin 3) :
    cycleFinThree.IsKDominatingSet 1 (Set.univ \ {a}) := by
  rw [isKDominatingSet_iff]
  intro v
  by_cases hva : v = a
  · subst hva
    refine .inr ?_
    rw [Nat.cast_one, Set.one_le_encard_iff_nonempty]
    refine ⟨v + 2, ?_, Set.mem_univ _, ?_⟩
    · rw [mem_inNeighborSet_iff]
      fin_cases v <;> simp
    · fin_cases v <;> decide
  · exact .inl ⟨Set.mem_univ v, hva⟩

/-- Every vertex of `Fin 3` is $1$-redundant in `Set.univ` for `cycleFinThree`. -/
theorem redundantSet_cycleFinThree_one_univ :
    cycleFinThree.redundantSet 1 Set.univ = Set.univ := by
  ext v
  simp only [mem_redundantSet_iff, isRedundantVertex_iff, Set.mem_univ, true_and, iff_true]
  exact isKDominatingSet_one_cycleFinThree_univ_sdiff v

/-- The $1$-redundant set of `Set.univ` in `cycleFinThree` has `Set.encard` equal to `3`. -/
theorem encard_redundantSet_cycleFinThree_one_univ :
    (cycleFinThree.redundantSet 1 Set.univ).encard = 3 := by
  rw [redundantSet_cycleFinThree_one_univ, Set.encard_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin]
  rfl

/-- Redundancy is not jointly hereditary: in `cycleFinThree` with `k = 1` and `X = Set.univ`,
the distinct vertices `0` and `1` both belong to `cycleFinThree.redundantSet 1 X` (which has
cardinality `3 ≥ 2`), yet `X \ {0, 1}` is not $1$-dominating. -/
theorem exists_redundantSet_pair_not_kDominating_cycleFinThree :
    ∃ (X : Set (Fin 3)) (v w : Fin 3),
      v ≠ w ∧
      v ∈ cycleFinThree.redundantSet 1 X ∧
      w ∈ cycleFinThree.redundantSet 1 X ∧
      2 ≤ (cycleFinThree.redundantSet 1 X).encard ∧
      ¬ cycleFinThree.IsKDominatingSet 1 (X \ {v, w}) := by
  refine ⟨Set.univ, 0, 1, by decide, ?_, ?_, ?_, ?_⟩
  · rw [redundantSet_cycleFinThree_one_univ]; trivial
  · rw [redundantSet_cycleFinThree_one_univ]; trivial
  · rw [encard_redundantSet_cycleFinThree_one_univ]; norm_num
  · intro hdom
    have hv1 := (isKDominatingSet_iff.mp hdom) 1
    rcases hv1 with ⟨_, hnot⟩ | hcard
    · exact hnot (by simp)
    · rw [Nat.cast_one, Set.one_le_encard_iff_nonempty] at hcard
      obtain ⟨u, hadj, _, hnot⟩ := hcard
      rw [mem_inNeighborSet_iff, cycleFinThree_adj] at hadj
      rcases hadj with ⟨rfl, _⟩ | ⟨_, h12⟩ | ⟨_, h10⟩
      · exact hnot (by simp)
      · exact absurd h12 (by decide)
      · exact absurd h10 (by decide)

end Witnesses

end Digraph
