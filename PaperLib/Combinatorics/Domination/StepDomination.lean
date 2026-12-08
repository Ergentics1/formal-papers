module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Distance Spheres, $k$-Step Domination, and Connected Domination

Set-to-vertex distance layers (`SimpleGraph.stepNeighborSet`), $k$-step dominating sets
(`SimpleGraph.IsStepDominatingSet`), connected $k$-step and ordinary connected dominating sets
(`SimpleGraph.IsConnectedStepDominatingSet`, `SimpleGraph.IsConnectedDominatingSet`), extended
connected domination numbers (`SimpleGraph.connectedStepDominationNumber`,
`SimpleGraph.connectedDominationNumber`), and sharp metric bounds on graph radius and diameter,
including the universal half-order radius bound $\mathrm{rad}(G) \le \lfloor |V| / 2 \rfloor$ on
finite connected simple graphs.

## Main declarations

- **Vertex-to-set distance and $k$-step open neighborhoods**:
  `SimpleGraph.edistToSet_empty`, `SimpleGraph.edistToSet_eq_zero_iff`,
  `SimpleGraph.edistToSet_singleton`, `SimpleGraph.edistToSet_univ`,
  `SimpleGraph.edistToSet_anti`, `SimpleGraph.edistToSet_anti_graph`,
  `SimpleGraph.exists_mem_edist_eq_edistToSet`, `SimpleGraph.edistToSet_le_add_edist`,
  `SimpleGraph.Adj.edistToSet_le_add_one`, `SimpleGraph.Iso.edistToSet_image`,
  `SimpleGraph.stepNeighborSet`, `SimpleGraph.stepNeighborFinset`,
  `SimpleGraph.mem_stepNeighborSet`, `SimpleGraph.stepNeighborSet_empty`,
  `SimpleGraph.stepNeighborSet_zero`, `SimpleGraph.stepNeighborSet_one`,
  `SimpleGraph.stepNeighborSet_singleton`, `SimpleGraph.stepNeighborSet_one_singleton`,
  `SimpleGraph.disjoint_stepNeighborSet`, `SimpleGraph.exists_adj_mem_stepNeighborSet`,
  `SimpleGraph.adj_mem_stepNeighborSet_succ`, `SimpleGraph.adj_mem_stepNeighborSet`,
  `SimpleGraph.disjoint_insert_neighborSet_of_mem_stepNeighborSet_three`,
  `SimpleGraph.disjoint_closedNeighborSet_of_mem_stepNeighborSet_three`.
- **$k$-step and connected $k$-step dominating sets**:
  `SimpleGraph.IsStepDominatingSet`, `SimpleGraph.IsConnectedStepDominatingSet`,
  `SimpleGraph.IsConnectedDominatingSet`, `SimpleGraph.isStepDominatingSet_zero_iff`,
  `SimpleGraph.isStepDominatingSet_one_iff`, `SimpleGraph.isConnectedStepDominatingSet_one_iff`,
  `SimpleGraph.IsStepDominatingSet.mono_step`, `SimpleGraph.IsStepDominatingSet.mono`,
  `SimpleGraph.IsStepDominatingSet.of_le`, `SimpleGraph.Iso.connected_induce_image_iff`,
  `SimpleGraph.Iso.isStepDominatingSet_image_iff`,
  `SimpleGraph.Iso.isConnectedStepDominatingSet_image_iff`,
  `SimpleGraph.Iso.isConnectedDominatingSet_image_iff`,
  `SimpleGraph.IsStepDominatingSet.union_stepNeighborSet_two`,
  `SimpleGraph.IsStepDominatingSet.card_toFinset_add_card_stepNeighborFinset_two`,
  `SimpleGraph.IsStepDominatingSet.card_add_card_stepNeighborFinset_two`,
  `SimpleGraph.Connected.isStepDominatingSet_iff_stepNeighborSet_succ_eq_empty`,
  `SimpleGraph.Connected.isStepDominatingSet_two_iff_stepNeighborSet_three_eq_empty`,
  `SimpleGraph.IsConnectedStepDominatingSet.connected`,
  `SimpleGraph.IsConnectedStepDominatingSet.nonempty`,
  `SimpleGraph.Connected.isConnectedStepDominatingSet_univ`,
  `SimpleGraph.Connected.isConnectedDominatingSet_univ`,
  `SimpleGraph.connected_induce_singleton`, `SimpleGraph.Connected.induce_insert_of_adj`.
- **Connected $k$-step domination numbers**:
  `SimpleGraph.connectedStepDominationNumber`, `SimpleGraph.connectedDominationNumber`,
  `SimpleGraph.connectedDominationNumber_eq`, `SimpleGraph.Iso.connectedStepDominationNumber_eq`,
  `SimpleGraph.Iso.connectedDominationNumber_eq`,
  `SimpleGraph.connectedStepDominationNumber_anti_step`,
  `SimpleGraph.connectedStepDominationNumber_eq_top_of_not_connected`,
  `SimpleGraph.Connected.connectedStepDominationNumber_ne_top`,
  `SimpleGraph.Connected.connectedDominationNumber_ne_top`,
  `SimpleGraph.Connected.exists_isConnectedStepDominatingSet_card_eq`,
  `SimpleGraph.Connected.exists_isConnectedDominatingSet_card_eq`,
  `SimpleGraph.Connected.one_le_toNat_connectedStepDominationNumber`,
  `SimpleGraph.Connected.dominationNumber_le_toNat_connectedDominationNumber`.
- **Metric bounds and benchmarks**:
  `SimpleGraph.IsStepDominatingSet.radius_le`,
  `SimpleGraph.IsConnectedStepDominatingSet.radius_le`,
  `SimpleGraph.IsConnectedStepDominatingSet.toNat_radius_le`,
  `SimpleGraph.IsStepDominatingSet.ediam_le`,
  `SimpleGraph.IsConnectedStepDominatingSet.ediam_le`,
  `SimpleGraph.Connected.ediam_induce_add_one_le_encard`,
  `SimpleGraph.Connected.ediam_induce_le_encard_sub_one`,
  `SimpleGraph.IsConnectedStepDominatingSet.diam_le_card_sub_one_add`,
  `SimpleGraph.IsConnectedStepDominatingSet.diam_le_card_add_three`,
  `SimpleGraph.Connected.diam_le_toNat_connectedStepDominationNumber_two_add_three`,
  `SimpleGraph.IsTree.toNat_radius_le_diam_add_one_div_two`,
  `SimpleGraph.Connected.toNat_radius_le_card_div_two`,
  `SimpleGraph.Connected.cast_toNat_radius_le_card_div_two`,
  `SimpleGraph.IsConnectedStepDominatingSet.toNat_radius_le_card_div_two_add`,
  `SimpleGraph.IsConnectedStepDominatingSet.cast_toNat_radius_le_card_div_two_add`,
  `SimpleGraph.connectedDominationNumber_pathGraph_four`,
  `SimpleGraph.connectedStepDominationNumber_two_pathGraph_four`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Extended Vertex-to-Set Distance and $k$-Step Open Neighborhoods -/

section StepNeighborhoods

variable {V W : Type*}

/-- Extended distance from any vertex to the empty set is `⊤`. -/
@[simp] theorem edistToSet_empty (G : SimpleGraph V) (x : V) : G.edistToSet x ∅ = ⊤ := by
  rw [edistToSet_def]; simp

/-- Extended distance from `x` to `S` is `0` if and only if `x ∈ S`. -/
@[simp, grind =] theorem edistToSet_eq_zero_iff {G : SimpleGraph V} {x : V} {S : Set V} :
    G.edistToSet x S = 0 ↔ x ∈ S := by
  refine ⟨fun h0 ↦ ?_, fun hx ↦
    le_antisymm ((edistToSet_le_of_mem hx).trans_eq G.edist_self) zero_le⟩
  by_contra hx
  have h1 : (1 : ℕ∞) ≤ G.edistToSet x S :=
    le_edistToSet_iff.mpr fun y hy ↦
      Order.one_le_iff_pos.mpr (G.edist_pos_of_ne fun hxy ↦ hx (hxy ▸ hy))
  rw [h0] at h1; exact absurd h1 (by decide)

/-- Extended distance to a singleton `{v}` equals `G.edist x v`. -/
@[simp] theorem edistToSet_singleton (G : SimpleGraph V) (x v : V) :
    G.edistToSet x {v} = G.edist x v := by rw [edistToSet_def]; simp

/-- Extended distance to `Set.univ` is always `0`. -/
@[simp] theorem edistToSet_univ (G : SimpleGraph V) (x : V) : G.edistToSet x Set.univ = 0 :=
  edistToSet_eq_zero_iff.mpr (Set.mem_univ x)

/-- `SimpleGraph.edistToSet` is antitone in the target vertex set. -/
theorem edistToSet_anti {G : SimpleGraph V} {x : V} {S₁ S₂ : Set V} (h : S₁ ⊆ S₂) :
    G.edistToSet x S₂ ≤ G.edistToSet x S₁ :=
  le_edistToSet_iff.mpr fun _ hy ↦ edistToSet_le_of_mem (h hy)

/-- `SimpleGraph.edistToSet` is antitone in the graph ordering. -/
theorem edistToSet_anti_graph {G H : SimpleGraph V} (h : G ≤ H) (x : V) (S : Set V) :
    H.edistToSet x S ≤ G.edistToSet x S :=
  le_edistToSet_iff.mpr fun y hy ↦
    (edistToSet_le_of_mem hy).trans (edist_anti (u := x) (v := y) h)

/-- Whenever `G.edistToSet x S ≠ ⊤`, some vertex in `S` attains the minimum distance from `x`. -/
theorem exists_mem_edist_eq_edistToSet {G : SimpleGraph V} {x : V} {S : Set V}
    (h : G.edistToSet x S ≠ ⊤) : ∃ y ∈ S, G.edist x y = G.edistToSet x S := by
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp h
  by_contra! hall
  have hle : ((k + 1 : ℕ) : ℕ∞) ≤ G.edistToSet x S :=
    le_edistToSet_iff.mpr fun y hy ↦ by
      have hlt : (k : ℕ∞) < G.edist x y :=
        lt_of_le_of_ne (hk.trans_le (edistToSet_le_of_mem hy)) (hk.trans_ne (hall y hy).symm)
      simpa using Order.add_one_le_of_lt hlt
  rw [← hk, Nat.cast_le] at hle; omega

/-- Triangle inequality relating `edistToSet` at two vertices via `G.edist u v`. -/
theorem edistToSet_le_add_edist (G : SimpleGraph V) (u v : V) (S : Set V) :
    G.edistToSet u S ≤ G.edist u v + G.edistToSet v S := by
  by_cases hv : G.edistToSet v S = ⊤
  · simp [hv]
  · obtain ⟨y, hy, hvy⟩ := exists_mem_edist_eq_edistToSet hv
    exact (edistToSet_le_of_mem hy).trans (G.edist_triangle.trans_eq (by rw [hvy]))

/-- Adjacent vertices have vertex-to-set extended distances differing by at most `1`. -/
theorem Adj.edistToSet_le_add_one {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) (S : Set V) :
    G.edistToSet u S ≤ G.edistToSet v S + 1 := by
  calc G.edistToSet u S ≤ G.edist u v + G.edistToSet v S := G.edistToSet_le_add_edist u v S
    _ = 1 + G.edistToSet v S := by rw [edist_eq_one_iff_adj.mpr hadj]
    _ = G.edistToSet v S + 1 := add_comm _ _

/-- Graph isomorphisms preserve extended distance to vertex sets. -/
@[simp] theorem Iso.edistToSet_image {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (x : V)
    (S : Set V) : H.edistToSet (e x) (e '' S) = G.edistToSet x S := by
  rw [edistToSet_def, edistToSet_def, iInf_image]
  exact iInf_congr fun y ↦ iInf_congr fun _ ↦ e.edist_eq x y

/-- The $k$-step open neighborhood $N_G^k(S) = \{x \in V \mid \mathrm{edist}_G(x, S) = k\}$ of a
vertex set `S` in `G`. -/
def stepNeighborSet (G : SimpleGraph V) (k : ℕ) (S : Set V) : Set V :=
  {x : V | G.edistToSet x S = (k : ℕ∞)}

theorem stepNeighborSet_def (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    G.stepNeighborSet k S = {x : V | G.edistToSet x S = (k : ℕ∞)} := rfl

@[simp, grind =] theorem mem_stepNeighborSet {G : SimpleGraph V} {k : ℕ} {S : Set V} {x : V} :
    x ∈ G.stepNeighborSet k S ↔ G.edistToSet x S = (k : ℕ∞) := Iff.rfl

@[simp] theorem stepNeighborSet_empty (G : SimpleGraph V) (k : ℕ) : G.stepNeighborSet k ∅ = ∅ := by
  ext x; simp

@[simp] theorem stepNeighborSet_zero (G : SimpleGraph V) (S : Set V) :
    G.stepNeighborSet 0 S = S := by ext x; simp

/-- The $1$-step open neighborhood $N_G^1(S)$ equals $N_G(S) \setminus S$. -/
theorem stepNeighborSet_one (G : SimpleGraph V) (S : Set V) :
    G.stepNeighborSet 1 S = G.setNeighborSet S \ S := by
  ext x
  simp only [mem_stepNeighborSet, Nat.cast_one, Set.mem_sdiff, mem_setNeighborSet]
  refine ⟨fun h1 ↦ ⟨?_, fun hx ↦ zero_ne_one ((edistToSet_eq_zero_iff.mpr hx).symm.trans h1)⟩, ?_⟩
  · obtain ⟨y, hy, hxy⟩ := exists_mem_edist_eq_edistToSet (by rw [h1]; exact ENat.one_ne_top)
    exact ⟨y, hy, (edist_eq_one_iff_adj.mp (hxy.trans h1)).symm⟩
  · rintro ⟨⟨y, hy, hadj⟩, hx⟩
    have hle : G.edistToSet x S ≤ 1 :=
      (edistToSet_le_of_mem hy).trans_eq (edist_eq_one_iff_adj.mpr hadj.symm)
    have hge : 1 ≤ G.edistToSet x S :=
      Order.one_le_iff_ne_zero.mpr (edistToSet_eq_zero_iff.not.mpr hx)
    exact le_antisymm hle hge

/-- For a singleton `{v}`, $N_G^k(\{v\})$ coincides with `G.metricSphere v k`. -/
theorem stepNeighborSet_singleton (G : SimpleGraph V) (k : ℕ) (v : V) :
    G.stepNeighborSet k {v} = G.metricSphere v k := by ext x; simp [edist_comm]

/-- For a singleton `{v}`, $N_G^1(\{v\})$ coincides with the open neighborhood `G.neighborSet v`. -/
theorem stepNeighborSet_one_singleton (G : SimpleGraph V) (v : V) :
    G.stepNeighborSet 1 {v} = G.neighborSet v := by ext x; simp [edist_comm]

/-- Distinct distance layers $N_G^{k_1}(S)$ and $N_G^{k_2}(S)$ are disjoint. -/
theorem disjoint_stepNeighborSet {G : SimpleGraph V} {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) (S : Set V) :
    Disjoint (G.stepNeighborSet k₁ S) (G.stepNeighborSet k₂ S) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (Nat.cast_injective (hx₁.symm.trans hx₂))

/-- For `0 < k`, a set `S` is disjoint from its $k$-step open neighborhood $N_G^k(S)$. -/
theorem disjoint_self_stepNeighborSet_of_pos {G : SimpleGraph V} {k : ℕ} (hk : 0 < k)
    (S : Set V) : Disjoint S (G.stepNeighborSet k S) := by
  simpa [stepNeighborSet_zero] using G.disjoint_stepNeighborSet hk.ne S

/-- Graph isomorphisms transport $k$-step open neighborhoods covariantly. -/
theorem Iso.image_stepNeighborSet {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ)
    (S : Set V) : e '' G.stepNeighborSet k S = H.stepNeighborSet k (e '' S) := by
  ext y; refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩; simpa [mem_stepNeighborSet] using hx
  · rw [mem_stepNeighborSet, ← e.edistToSet_image, e.apply_symm_apply]; exact hy

/-- Every vertex in $N_G^{k+1}(S)$ is adjacent to at least one vertex in $N_G^k(S)$ (obtained as the
first step along a shortest walk to `S`). -/
theorem exists_adj_mem_stepNeighborSet {G : SimpleGraph V} {k : ℕ} {S : Set V} {v : V}
    (hv : v ∈ G.stepNeighborSet (k + 1) S) : ∃ u ∈ G.stepNeighborSet k S, G.Adj v u := by
  have hne : G.edistToSet v S ≠ ⊤ := by rw [mem_stepNeighborSet.mp hv]; exact ENat.natCast_ne_top _
  obtain ⟨s, hs, hvs⟩ := exists_mem_edist_eq_edistToSet hne
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe (hvs.trans (mem_stepNeighborSet.mp hv))
  cases p with
  | nil => simp at hp
  | @cons _ u _ hadj q =>
    have hq : q.length = k := by simpa [Walk.length_cons] using hp
    have hle : G.edistToSet u S ≤ (k : ℕ∞) :=
      (edistToSet_le_of_mem hs).trans (q.edist_le.trans_eq (by rw [hq]))
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle)
    have hmk : m ≤ k := Nat.cast_le.mp (hm.trans_le hle)
    have hkm : k ≤ m := by
      have hstep := hadj.edistToSet_le_add_one S
      rw [mem_stepNeighborSet.mp hv, ← hm] at hstep
      have hstep' : k + 1 ≤ m + 1 := by exact_mod_cast hstep
      omega
    refine ⟨u, ?_, hadj⟩
    rw [mem_stepNeighborSet, ← hm, Nat.le_antisymm hmk hkm]

/-- Nonemptiness propagates downward across distance layers: if $N_G^m(S) \ne \emptyset$ and
`n ≤ m`, then $N_G^n(S) \ne \emptyset$. -/
theorem stepNeighborSet_nonempty_of_le {G : SimpleGraph V} {n m : ℕ} (hnm : n ≤ m) {S : Set V}
    (hm : (G.stepNeighborSet m S).Nonempty) : (G.stepNeighborSet n S).Nonempty := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero => exact hm
  | succ d ih =>
    obtain ⟨v, hv⟩ := hm; rw [← Nat.add_assoc] at hv
    obtain ⟨u, hu, _⟩ := exists_adj_mem_stepNeighborSet hv
    exact ih (Nat.le_add_right n d) ⟨u, hu⟩

/-- Any neighbor of a vertex in $N_G^{k+1}(S)$ belongs to
$N_G^k(S) \cup N_G^{k+1}(S) \cup N_G^{k+2}(S)$. -/
theorem adj_mem_stepNeighborSet_succ {G : SimpleGraph V} {k : ℕ} {S : Set V} {v w : V}
    (hv : v ∈ G.stepNeighborSet (k + 1) S) (hadj : G.Adj v w) :
    w ∈ G.stepNeighborSet k S ∪ G.stepNeighborSet (k + 1) S ∪ G.stepNeighborSet (k + 2) S := by
  have hw_le : G.edistToSet w S ≤ ((k + 2 : ℕ) : ℕ∞) := by
    have h := hadj.symm.edistToSet_le_add_one S
    rw [mem_stepNeighborSet.mp hv] at h; exact h.trans_eq (by norm_cast)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hw_le)
  have h1 : m ≤ k + 2 := Nat.cast_le.mp (hm.trans_le hw_le)
  have h2 : k ≤ m := by
    have hstep := hadj.edistToSet_le_add_one S
    rw [mem_stepNeighborSet.mp hv, ← hm] at hstep
    have hstep' : k + 1 ≤ m + 1 := by exact_mod_cast hstep
    omega
  have hm_cases : m = k ∨ m = k + 1 ∨ m = k + 2 := by omega
  rcases hm_cases with rfl | rfl | rfl
  · exact Or.inl (Or.inl hm.symm)
  · exact Or.inl (Or.inr hm.symm)
  · exact Or.inr hm.symm

/-- Any neighbor of a vertex in $N_G^k(S)$ belongs to
$N_G^{k-1}(S) \cup N_G^k(S) \cup N_G^{k+1}(S)$. -/
theorem adj_mem_stepNeighborSet {G : SimpleGraph V} {k : ℕ} {S : Set V} {v w : V}
    (hv : v ∈ G.stepNeighborSet k S) (hadj : G.Adj v w) :
    w ∈ G.stepNeighborSet (k - 1) S ∪ G.stepNeighborSet k S ∪ G.stepNeighborSet (k + 1) S := by
  cases k with
  | zero =>
    have hw_le : G.edistToSet w S ≤ 1 := by
      simpa [mem_stepNeighborSet.mp hv] using hadj.symm.edistToSet_le_add_one S
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top ENat.one_ne_top hw_le)
    have hm1 : m ≤ 1 := Nat.cast_le.mp (hm.trans_le (by simpa using hw_le))
    have hm_cases : m = 0 ∨ m = 1 := by omega
    rcases hm_cases with rfl | rfl
    · exact Or.inl (Or.inl hm.symm)
    · exact Or.inr hm.symm
  | succ k => exact adj_mem_stepNeighborSet_succ hv hadj

/-- If $v \in N_G^3(S)$, its closed neighborhood `insert v (G.neighborSet v)` is disjoint from
$S \cup N_G^1(S)$. -/
theorem disjoint_insert_neighborSet_of_mem_stepNeighborSet_three {G : SimpleGraph V} {S : Set V}
    {v : V} (hv : v ∈ G.stepNeighborSet 3 S) :
    Disjoint (insert v (G.neighborSet v)) (S ∪ G.stepNeighborSet 1 S) := by
  refine Set.disjoint_left.mpr fun x hx hS1 ↦ ?_
  have hge2 : (2 : ℕ∞) ≤ G.edistToSet x S := by
    rcases Set.mem_insert_iff.mp hx with rfl | hadj
    · rw [mem_stepNeighborSet.mp hv]; decide
    · have hstep := hadj.edistToSet_le_add_one S
      rw [mem_stepNeighborSet.mp hv] at hstep
      by_cases htop : G.edistToSet x S = ⊤
      · simp [htop]
      · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp htop
        rw [← hm] at hstep ⊢
        have hm3 : 3 ≤ m + 1 := by exact_mod_cast hstep
        have hm2 : 2 ≤ m := by omega
        exact_mod_cast hm2
  have hle1 : G.edistToSet x S ≤ 1 := by
    rcases hS1 with hx0 | hx1
    · rw [edistToSet_eq_zero_iff.mpr hx0]; exact zero_le
    · exact (mem_stepNeighborSet.mp hx1).trans_le le_rfl
  exact absurd (hge2.trans hle1) (by decide)

/-- `SimpleGraph.closedNeighborSet` form of
`disjoint_insert_neighborSet_of_mem_stepNeighborSet_three`. -/
theorem disjoint_closedNeighborSet_of_mem_stepNeighborSet_three {G : SimpleGraph V} {S : Set V}
    {v : V} (hv : v ∈ G.stepNeighborSet 3 S) :
    Disjoint (G.closedNeighborSet v) (S ∪ G.stepNeighborSet 1 S) := by
  rw [closedNeighborSet_def]; exact disjoint_insert_neighborSet_of_mem_stepNeighborSet_three hv

/-- The $k$-step open neighborhood $N_G^k(S)$ of `S` in a finite graph `G` as a `Finset V`. -/
noncomputable def stepNeighborFinset [Fintype V] (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    Finset V := by classical exact Finset.univ.filter (· ∈ G.stepNeighborSet k S)

theorem stepNeighborFinset_def [Fintype V] (G : SimpleGraph V) (k : ℕ) (S : Set V)
    [DecidablePred (· ∈ G.stepNeighborSet k S)] :
    G.stepNeighborFinset k S = Finset.univ.filter (· ∈ G.stepNeighborSet k S) := by
  ext x; simp [stepNeighborFinset]

@[simp, norm_cast] theorem coe_stepNeighborFinset [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (S : Set V) : (G.stepNeighborFinset k S : Set V) = G.stepNeighborSet k S := by
  ext x; simp [stepNeighborFinset]

@[simp, grind =] theorem mem_stepNeighborFinset [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {S : Set V} {x : V} :
    x ∈ G.stepNeighborFinset k S ↔ G.edistToSet x S = (k : ℕ∞) := by simp [stepNeighborFinset]

@[simp] theorem stepNeighborFinset_empty [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.stepNeighborFinset k ∅ = ∅ := by ext x; simp

theorem stepNeighborFinset_zero [Fintype V] (G : SimpleGraph V) (S : Set V) [Fintype S] :
    G.stepNeighborFinset 0 S = S.toFinset := by ext x; simp

@[simp] theorem stepNeighborFinset_zero_coe [Fintype V] (G : SimpleGraph V) (D : Finset V) :
    G.stepNeighborFinset 0 (D : Set V) = D := by ext x; simp

/-- Distinct finite distance layers are disjoint as finsets. -/
theorem disjoint_stepNeighborFinset [Fintype V] {G : SimpleGraph V} {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂)
    (S : Set V) : Disjoint (G.stepNeighborFinset k₁ S) (G.stepNeighborFinset k₂ S) := by
  rw [← Finset.disjoint_coe, coe_stepNeighborFinset, coe_stepNeighborFinset]
  exact G.disjoint_stepNeighborSet hne S

/-- Graph isomorphisms preserve the cardinality of `SimpleGraph.stepNeighborFinset`. -/
theorem Iso.card_stepNeighborFinset [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) (S : Set V) :
    (H.stepNeighborFinset k (e '' S)).card = (G.stepNeighborFinset k S).card := by
  have heq : H.stepNeighborFinset k (e '' S) =
      (G.stepNeighborFinset k S).map e.toEquiv.toEmbedding := by
    rw [← Finset.coe_inj, Finset.coe_map, coe_stepNeighborFinset, coe_stepNeighborFinset]
    exact (e.image_stepNeighborSet k S).symm
  rw [heq, Finset.card_map]

end StepNeighborhoods

/-! ### 2. $k$-Step Dominating Sets and Connected $k$-Step Dominating Sets -/

section StepDomination

variable {V W : Type*}

/-- A vertex set `D` is a **$k$-step dominating set** of `G` if every vertex of `G` lies at
extended distance at most `k` from `D`. -/
def IsStepDominatingSet (G : SimpleGraph V) (k : ℕ) (D : Set V) : Prop :=
  ∀ v : V, G.edistToSet v D ≤ (k : ℕ∞)

/-- A vertex set `D` is a **connected $k$-step dominating set** of `G` if it induces a connected
subgraph `G.induce D` and $k$-step dominates `G`. -/
def IsConnectedStepDominatingSet (G : SimpleGraph V) (k : ℕ) (D : Set V) : Prop :=
  (G.induce D).Connected ∧ G.IsStepDominatingSet k D

/-- A vertex set `D` is a **connected dominating set** of `G` if it induces a connected subgraph
`G.induce D` and dominates `G`. -/
def IsConnectedDominatingSet (G : SimpleGraph V) (D : Set V) : Prop :=
  (G.induce D).Connected ∧ G.IsDominatingSet D

theorem isStepDominatingSet_def (G : SimpleGraph V) (k : ℕ) (D : Set V) :
    G.IsStepDominatingSet k D = (∀ v : V, G.edistToSet v D ≤ (k : ℕ∞)) := rfl

@[grind =] theorem isStepDominatingSet_iff {G : SimpleGraph V} {k : ℕ} {D : Set V} :
    G.IsStepDominatingSet k D ↔ ∀ v : V, G.edistToSet v D ≤ (k : ℕ∞) := Iff.rfl

theorem isConnectedStepDominatingSet_def (G : SimpleGraph V) (k : ℕ) (D : Set V) :
    G.IsConnectedStepDominatingSet k D =
      ((G.induce D).Connected ∧ G.IsStepDominatingSet k D) := rfl

@[grind =] theorem isConnectedStepDominatingSet_iff {G : SimpleGraph V} {k : ℕ} {D : Set V} :
    G.IsConnectedStepDominatingSet k D ↔
      (G.induce D).Connected ∧ G.IsStepDominatingSet k D := Iff.rfl

theorem isConnectedDominatingSet_def (G : SimpleGraph V) (D : Set V) :
    G.IsConnectedDominatingSet D = ((G.induce D).Connected ∧ G.IsDominatingSet D) := rfl

@[grind =] theorem isConnectedDominatingSet_iff {G : SimpleGraph V} {D : Set V} :
    G.IsConnectedDominatingSet D ↔ (G.induce D).Connected ∧ G.IsDominatingSet D := Iff.rfl

@[simp] theorem isStepDominatingSet_univ (G : SimpleGraph V) (k : ℕ) :
    G.IsStepDominatingSet k Set.univ := fun v ↦ (G.edistToSet_univ v).trans_le zero_le

@[simp] theorem isStepDominatingSet_empty_iff (G : SimpleGraph V) (k : ℕ) :
    G.IsStepDominatingSet k ∅ ↔ IsEmpty V :=
  ⟨fun h ↦ ⟨fun v ↦
    ENat.natCast_ne_top k (top_unique ((G.edistToSet_empty v).symm.trans_le (h v)))⟩,
    fun _ v ↦ isEmptyElim v⟩

/-- A set $0$-step dominates `G` if and only if it equals `Set.univ`. -/
@[simp] theorem isStepDominatingSet_zero_iff (G : SimpleGraph V) (D : Set V) :
    G.IsStepDominatingSet 0 D ↔ D = Set.univ := by
  simp [isStepDominatingSet_iff, Set.eq_univ_iff_forall]

/-- A set $1$-step dominates `G` if and only if it is an ordinary dominating set of `G`. -/
@[simp] theorem isStepDominatingSet_one_iff (G : SimpleGraph V) (D : Set V) :
    G.IsStepDominatingSet 1 D ↔ G.IsDominatingSet D := by
  rw [isStepDominatingSet_iff, isDominatingSet_iff]
  refine ⟨fun h u ↦ or_iff_not_imp_left.mpr fun hu ↦ ?_, fun h v ↦ ?_⟩
  · have h1 : G.edistToSet u D ≤ 1 := by simpa using h u
    obtain ⟨v, hv, huv⟩ := exists_mem_edist_eq_edistToSet (ne_top_of_le_ne_top ENat.one_ne_top h1)
    have hpos : 1 ≤ G.edist u v :=
      Order.one_le_iff_pos.mpr (G.edist_pos_of_ne fun heq ↦ hu (heq ▸ hv))
    exact ⟨v, hv, edist_eq_one_iff_adj.mp (le_antisymm (huv.trans_le h1) hpos)⟩
  · rcases h v with hv | ⟨w, hw, hadj⟩
    · simp [edistToSet_eq_zero_iff.mpr hv]
    · exact (edistToSet_le_of_mem hw).trans_eq (edist_eq_one_iff_adj.mpr hadj)

/-- Connected $1$-step domination coincides with connected domination. -/
@[simp] theorem isConnectedStepDominatingSet_one_iff (G : SimpleGraph V) (D : Set V) :
    G.IsConnectedStepDominatingSet 1 D ↔ G.IsConnectedDominatingSet D :=
  and_congr_right' (G.isStepDominatingSet_one_iff D)

/-- Increasing `k` preserves $k$-step domination. -/
theorem IsStepDominatingSet.mono_step {G : SimpleGraph V} {k₁ k₂ : ℕ} {D : Set V}
    (hD : G.IsStepDominatingSet k₁ D) (hk : k₁ ≤ k₂) : G.IsStepDominatingSet k₂ D :=
  fun v ↦ (hD v).trans (Nat.cast_le.mpr hk)

/-- Enlarging `D` preserves $k$-step domination. -/
theorem IsStepDominatingSet.mono {G : SimpleGraph V} {k : ℕ} {D₁ D₂ : Set V}
    (hD : G.IsStepDominatingSet k D₁) (hsub : D₁ ⊆ D₂) : G.IsStepDominatingSet k D₂ :=
  fun v ↦ (edistToSet_anti hsub).trans (hD v)

/-- Adding edges preserves $k$-step domination. -/
theorem IsStepDominatingSet.of_le {G H : SimpleGraph V} {k : ℕ} {D : Set V}
    (hD : G.IsStepDominatingSet k D) (hGH : G ≤ H) : H.IsStepDominatingSet k D :=
  fun v ↦ (edistToSet_anti_graph hGH v D).trans (hD v)

/-- Increasing `k` preserves connected $k$-step domination. -/
theorem IsConnectedStepDominatingSet.mono_step {G : SimpleGraph V} {k₁ k₂ : ℕ} {D : Set V}
    (hD : G.IsConnectedStepDominatingSet k₁ D) (hk : k₁ ≤ k₂) :
    G.IsConnectedStepDominatingSet k₂ D := ⟨hD.1, hD.2.mono_step hk⟩

/-- Adding edges preserves connected $k$-step domination. -/
theorem IsConnectedStepDominatingSet.of_le {G H : SimpleGraph V} {k : ℕ} {D : Set V}
    (hD : G.IsConnectedStepDominatingSet k D) (hGH : G ≤ H) :
    H.IsConnectedStepDominatingSet k D :=
  ⟨hD.1.mono fun _ _ hadj ↦ hGH hadj, hD.2.of_le hGH⟩

/-- Adding edges preserves connected domination. -/
theorem IsConnectedDominatingSet.of_le {G H : SimpleGraph V} {D : Set V}
    (hD : G.IsConnectedDominatingSet D) (hGH : G ≤ H) : H.IsConnectedDominatingSet D :=
  ⟨hD.1.mono fun _ _ hadj ↦ hGH hadj, hD.2.of_le hGH⟩

private def isoInduceImage {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (D : Set V) :
    G.induce D ≃g H.induce (e '' D) where
  toFun x := ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨e.symm y.1, by obtain ⟨x, hx, hxy⟩ := y.2; simpa [← hxy] using hx⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := e.map_adj_iff

/-- Graph isomorphisms preserve connectivity of induced subgraphs on image sets. -/
theorem Iso.connected_induce_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (D : Set V) : (G.induce D).Connected ↔ (H.induce (e '' D)).Connected :=
  (isoInduceImage e D).connected_iff

/-- Graph isomorphisms preserve $k$-step dominating sets. -/
theorem Iso.isStepDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) (D : Set V) : H.IsStepDominatingSet k (e '' D) ↔ G.IsStepDominatingSet k D := by
  refine ⟨fun h v ↦ by simpa using h (e v), fun h w ↦ ?_⟩
  have hw := h (e.symm w); rwa [← e.edistToSet_image, e.apply_symm_apply] at hw

/-- Graph isomorphisms preserve connected $k$-step dominating sets. -/
theorem Iso.isConnectedStepDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) (D : Set V) :
    H.IsConnectedStepDominatingSet k (e '' D) ↔ G.IsConnectedStepDominatingSet k D :=
  and_congr (e.connected_induce_image_iff D).symm (e.isStepDominatingSet_image_iff k D)

/-- Graph isomorphisms preserve connected dominating sets. -/
theorem Iso.isConnectedDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (D : Set V) :
    H.IsConnectedDominatingSet (e '' D) ↔ G.IsConnectedDominatingSet D := by
  rw [← isConnectedStepDominatingSet_one_iff, ← isConnectedStepDominatingSet_one_iff]
  exact e.isConnectedStepDominatingSet_image_iff 1 D

/-- `D` is a $k$-step dominating set of `G` if and only if the distance spheres
$N_G^0(D), \dots, N_G^k(D)$ cover `V`. -/
theorem isStepDominatingSet_iff_biUnion_stepNeighborSet_eq_univ (G : SimpleGraph V) (k : ℕ)
    (D : Set V) : G.IsStepDominatingSet k D ↔ (⋃ i ≤ k, G.stepNeighborSet i D) = Set.univ := by
  simp only [isStepDominatingSet_iff, Set.eq_univ_iff_forall, Set.mem_iUnion, mem_stepNeighborSet]
  refine forall_congr' fun v ↦ ⟨fun hv ↦ ?_, fun ⟨i, hi, hvi⟩ ↦ hvi ▸ Nat.cast_le.mpr hi⟩
  obtain ⟨i, hi⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hv)
  exact ⟨i, Nat.cast_le.mp (hi.trans_le hv), hi.symm⟩

/-- `D` $2$-step dominates `G` if and only if $D \cup N_G^1(D) \cup N_G^2(D) = V$. -/
theorem isStepDominatingSet_two_iff_union_eq_univ (G : SimpleGraph V) (D : Set V) :
    G.IsStepDominatingSet 2 D ↔ D ∪ G.stepNeighborSet 1 D ∪ G.stepNeighborSet 2 D = Set.univ := by
  rw [isStepDominatingSet_iff_biUnion_stepNeighborSet_eq_univ]
  refine Eq.congr_left (Set.ext fun v ↦ ?_)
  simp only [Set.mem_iUnion, Set.mem_union, mem_stepNeighborSet]
  refine ⟨fun ⟨i, hi, hvi⟩ ↦ ?_, ?_⟩
  · have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi' with rfl | rfl | rfl
    · exact Or.inl (Or.inl (edistToSet_eq_zero_iff.mp hvi))
    · exact Or.inl (Or.inr hvi)
    · exact Or.inr hvi
  · rintro ((hv0 | hv1) | hv2)
    · exact ⟨0, by omega, edistToSet_eq_zero_iff.mpr hv0⟩
    · exact ⟨1, by omega, hv1⟩
    · exact ⟨2, by omega, hv2⟩

/-- For any $2$-step dominating set `D`, $D \cup N_G^1(D) \cup N_G^2(D) = V$. -/
theorem IsStepDominatingSet.union_stepNeighborSet_two {G : SimpleGraph V} {D : Set V}
    (hD : G.IsStepDominatingSet 2 D) :
    D ∪ G.stepNeighborSet 1 D ∪ G.stepNeighborSet 2 D = Set.univ :=
  (G.isStepDominatingSet_two_iff_union_eq_univ D).mp hD

/-- $D \cup N_G^1(D)$ is disjoint from $N_G^2(D)$. -/
theorem disjoint_union_stepNeighborSet_two (G : SimpleGraph V) (D : Set V) :
    Disjoint (D ∪ G.stepNeighborSet 1 D) (G.stepNeighborSet 2 D) :=
  (G.disjoint_self_stepNeighborSet_of_pos (by omega) D).union_left
    (G.disjoint_stepNeighborSet (by omega) D)

/-- Cardinality partition of `V` induced by a $2$-step dominating set `D` on a finite graph. -/
theorem IsStepDominatingSet.card_toFinset_add_card_stepNeighborFinset_two [Fintype V]
    {G : SimpleGraph V} {D : Set V} [Fintype D] (hD : G.IsStepDominatingSet 2 D) :
    D.toFinset.card + (G.stepNeighborFinset 1 D).card + (G.stepNeighborFinset 2 D).card =
      Fintype.card V := by
  classical
  have hd01 : Disjoint D.toFinset (G.stepNeighborFinset 1 D) := by
    rw [← Finset.disjoint_coe, Set.coe_toFinset, coe_stepNeighborFinset]
    exact G.disjoint_self_stepNeighborSet_of_pos (by omega) D
  have hd012 : Disjoint (D.toFinset ∪ G.stepNeighborFinset 1 D) (G.stepNeighborFinset 2 D) := by
    rw [← Finset.disjoint_coe, Finset.coe_union, Set.coe_toFinset, coe_stepNeighborFinset,
      coe_stepNeighborFinset]
    exact G.disjoint_union_stepNeighborSet_two D
  have huniv : D.toFinset ∪ G.stepNeighborFinset 1 D ∪ G.stepNeighborFinset 2 D = Finset.univ := by
    rw [← Finset.coe_inj]
    simp only [Finset.coe_union, Set.coe_toFinset, coe_stepNeighborFinset, Finset.coe_univ]
    exact hD.union_stepNeighborSet_two
  rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd012, huniv,
    Finset.card_univ]

/-- `Finset` cardinality partition of `V` for a $2$-step dominating finset `D`. -/
theorem IsStepDominatingSet.card_add_card_stepNeighborFinset_two [Fintype V] {G : SimpleGraph V}
    {D : Finset V} (hD : G.IsStepDominatingSet 2 (D : Set V)) :
    D.card + (G.stepNeighborFinset 1 (D : Set V)).card +
      (G.stepNeighborFinset 2 (D : Set V)).card = Fintype.card V := by
  classical simpa using hD.card_toFinset_add_card_stepNeighborFinset_two

/-- In a connected graph `G`, a nonempty vertex set `D` is $k$-step dominating if and only if
$N_G^{k+1}(D) = \emptyset$. -/
theorem Connected.isStepDominatingSet_iff_stepNeighborSet_succ_eq_empty {G : SimpleGraph V}
    (hG : G.Connected) {D : Set V} (hD : D.Nonempty) (k : ℕ) :
    G.IsStepDominatingSet k D ↔ G.stepNeighborSet (k + 1) D = ∅ := by
  refine ⟨fun hdom ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_, fun hemp w ↦ ?_⟩
  · have hle := hdom x; rw [mem_stepNeighborSet.mp hx, Nat.cast_le] at hle; omega
  · obtain ⟨d₀, hd₀⟩ := hD
    have hne : G.edistToSet w D ≠ ⊤ :=
      ne_top_of_le_ne_top (edist_ne_top_iff_reachable.mpr (hG w d₀))
        (edistToSet_le_of_mem hd₀)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
    rw [← hm, Nat.cast_le]; by_contra! hlt
    exact (stepNeighborSet_nonempty_of_le (Nat.succ_le_of_lt hlt) ⟨w, hm.symm⟩).ne_empty hemp

/-- In a connected graph `G`, a nonempty vertex set `D` is $2$-step dominating if and only if
$N_G^3(D) = \emptyset$. -/
theorem Connected.isStepDominatingSet_two_iff_stepNeighborSet_three_eq_empty {G : SimpleGraph V}
    (hG : G.Connected) {D : Set V} (hD : D.Nonempty) :
    G.IsStepDominatingSet 2 D ↔ G.stepNeighborSet 3 D = ∅ :=
  hG.isStepDominatingSet_iff_stepNeighborSet_succ_eq_empty hD 2

/-- Every connected $k$-step dominating set is nonempty. -/
theorem IsConnectedStepDominatingSet.nonempty {G : SimpleGraph V} {k : ℕ} {D : Set V}
    (hD : G.IsConnectedStepDominatingSet k D) : D.Nonempty :=
  Set.nonempty_coe_sort.mp hD.1.nonempty

/-- Every connected dominating set is nonempty. -/
theorem IsConnectedDominatingSet.nonempty {G : SimpleGraph V} {D : Set V}
    (hD : G.IsConnectedDominatingSet D) : D.Nonempty :=
  ((G.isConnectedStepDominatingSet_one_iff D).mpr hD).nonempty

/-- If `G` admits a connected $k$-step dominating set, then `G` itself is connected. -/
theorem IsConnectedStepDominatingSet.connected {G : SimpleGraph V} {k : ℕ} {D : Set V}
    (hD : G.IsConnectedStepDominatingSet k D) : G.Connected := by
  obtain ⟨d₀, _⟩ := hD.nonempty
  refine (connected_iff G).mpr ⟨fun u v ↦ ?_, ⟨d₀⟩⟩
  obtain ⟨d₁, hd₁, hu₁⟩ := exists_mem_edist_eq_edistToSet
    (ne_top_of_le_ne_top (ENat.natCast_ne_top k) (hD.2 u))
  obtain ⟨d₂, hd₂, hv₂⟩ := exists_mem_edist_eq_edistToSet
    (ne_top_of_le_ne_top (ENat.natCast_ne_top k) (hD.2 v))
  have hru : G.Reachable u d₁ := reachable_of_edist_ne_top
    (hu₁ ▸ ne_top_of_le_ne_top (ENat.natCast_ne_top k) (hD.2 u))
  have hrv : G.Reachable v d₂ := reachable_of_edist_ne_top
    (hv₂ ▸ ne_top_of_le_ne_top (ENat.natCast_ne_top k) (hD.2 v))
  have hd : G.Reachable d₁ d₂ := (hD.1 ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩).map (Embedding.induce D).toHom
  exact (hru.trans hd).trans hrv.symm

/-- If `G` admits a connected dominating set, then `G` itself is connected. -/
theorem IsConnectedDominatingSet.connected {G : SimpleGraph V} {D : Set V}
    (hD : G.IsConnectedDominatingSet D) : G.Connected :=
  ((G.isConnectedStepDominatingSet_one_iff D).mpr hD).connected

/-- In a connected graph `G`, `Set.univ` is a connected $k$-step dominating set for every `k`. -/
theorem Connected.isConnectedStepDominatingSet_univ {G : SimpleGraph V} (hG : G.Connected)
    (k : ℕ) : G.IsConnectedStepDominatingSet k Set.univ :=
  ⟨G.induceUnivIso.connected_iff.mpr hG, G.isStepDominatingSet_univ k⟩

/-- In a connected graph `G`, `Set.univ` is a connected dominating set. -/
theorem Connected.isConnectedDominatingSet_univ {G : SimpleGraph V} (hG : G.Connected) :
    G.IsConnectedDominatingSet Set.univ :=
  ⟨G.induceUnivIso.connected_iff.mpr hG, G.isDominatingSet_univ⟩

/-- Every singleton `{v}` induces a connected subgraph of `G`. -/
theorem connected_induce_singleton (G : SimpleGraph V) (v : V) :
    (G.induce ({v} : Set V)).Connected := Connected.of_subsingleton

/-- Adjoining a vertex `x` adjacent to an existing vertex `d ∈ D` preserves connectedness of
`G.induce D`. -/
theorem Connected.induce_insert_of_adj {G : SimpleGraph V} {D : Set V}
    (hD : (G.induce D).Connected) {d x : V} (hd : d ∈ D) (hadj : G.Adj d x) :
    (G.induce (insert x D)).Connected := by
  let d' : (insert x D : Set V) := ⟨d, Set.mem_insert_of_mem x hd⟩
  have hreach : ∀ y : (insert x D : Set V), (G.induce (insert x D)).Reachable d' y := by
    rintro ⟨y, rfl | hy⟩
    · by_cases hdx : d = y
      · subst hdx; exact Reachable.refl _
      · exact Adj.reachable hadj
    · exact (hD ⟨d, hd⟩ ⟨y, hy⟩).map (G.induceHomOfLE (Set.subset_insert x D)).toHom
  exact (connected_iff _).mpr ⟨fun a b ↦ (hreach a).symm.trans (hreach b), ⟨d'⟩⟩

end StepDomination

/-! ### 3. Connected $k$-Step Domination Number $\gamma_{\mathrm{c}}^k(G)$ and
$\gamma_{\mathrm{c}}(G)$ -/

section ConnectedDominationNumber

variable {V W : Type*}

/-- The **connected $k$-step domination number** $\gamma_{\mathrm{c}}^k(G) \in \mathbb{N}\infty$,
defined as the infimum of `D.encard` over all connected $k$-step dominating sets `D` of `G`
(evaluating to `⊤` when `G` is disconnected). -/
noncomputable def connectedStepDominationNumber (G : SimpleGraph V) (k : ℕ) : ℕ∞ :=
  ⨅ D ∈ {D : Set V | G.IsConnectedStepDominatingSet k D}, D.encard

/-- The **connected domination number** $\gamma_{\mathrm{c}}(G) := \gamma_{\mathrm{c}}^1(G) \in
\mathbb{N}\infty$ of `G`. -/
noncomputable def connectedDominationNumber (G : SimpleGraph V) : ℕ∞ :=
  G.connectedStepDominationNumber 1

theorem connectedStepDominationNumber_def (G : SimpleGraph V) (k : ℕ) :
    G.connectedStepDominationNumber k =
      ⨅ D ∈ {D : Set V | G.IsConnectedStepDominatingSet k D}, D.encard := rfl

theorem connectedDominationNumber_def (G : SimpleGraph V) :
    G.connectedDominationNumber = G.connectedStepDominationNumber 1 := rfl

/-- Characterization of `SimpleGraph.connectedDominationNumber` as the infimum over
`SimpleGraph.IsConnectedDominatingSet`. -/
theorem connectedDominationNumber_eq (G : SimpleGraph V) :
    G.connectedDominationNumber =
      ⨅ D ∈ {D : Set V | G.IsConnectedDominatingSet D}, D.encard := by
  rw [connectedDominationNumber_def, connectedStepDominationNumber_def]
  simp_rw [Set.mem_ofPred_eq, isConnectedStepDominatingSet_one_iff]

/-- Every connected $k$-step dominating set bounds `G.connectedStepDominationNumber k`
from above. -/
theorem IsConnectedStepDominatingSet.connectedStepDominationNumber_le {G : SimpleGraph V} {k : ℕ}
    {D : Set V} (hD : G.IsConnectedStepDominatingSet k D) :
    G.connectedStepDominationNumber k ≤ D.encard := iInf₂_le D hD

/-- `Finset` cardinality upper bound on `G.connectedStepDominationNumber k`. -/
theorem IsConnectedStepDominatingSet.connectedStepDominationNumber_le_card {G : SimpleGraph V}
    {k : ℕ} {D : Finset V} (hD : G.IsConnectedStepDominatingSet k (D : Set V)) :
    G.connectedStepDominationNumber k ≤ D.card := by
  simpa using hD.connectedStepDominationNumber_le

/-- `ℕ`-valued upper bound on `(G.connectedStepDominationNumber k).toNat` from a connected
$k$-step dominating finset `D`. -/
theorem IsConnectedStepDominatingSet.toNat_connectedStepDominationNumber_le {G : SimpleGraph V}
    {k : ℕ} {D : Finset V} (hD : G.IsConnectedStepDominatingSet k (D : Set V)) :
    (G.connectedStepDominationNumber k).toNat ≤ D.card :=
  ENat.toNat_le_of_le_natCast hD.connectedStepDominationNumber_le_card

/-- Every connected dominating set bounds `G.connectedDominationNumber` from above. -/
theorem IsConnectedDominatingSet.connectedDominationNumber_le {G : SimpleGraph V} {D : Set V}
    (hD : G.IsConnectedDominatingSet D) : G.connectedDominationNumber ≤ D.encard :=
  ((G.isConnectedStepDominatingSet_one_iff D).mpr hD).connectedStepDominationNumber_le

/-- `Finset` cardinality upper bound on `G.connectedDominationNumber`. -/
theorem IsConnectedDominatingSet.connectedDominationNumber_le_card {G : SimpleGraph V}
    {D : Finset V} (hD : G.IsConnectedDominatingSet (D : Set V)) :
    G.connectedDominationNumber ≤ D.card := by simpa using hD.connectedDominationNumber_le

/-- `ℕ`-valued upper bound on `G.connectedDominationNumber.toNat` from a connected dominating
finset `D`. -/
theorem IsConnectedDominatingSet.toNat_connectedDominationNumber_le {G : SimpleGraph V}
    {D : Finset V} (hD : G.IsConnectedDominatingSet (D : Set V)) :
    G.connectedDominationNumber.toNat ≤ D.card :=
  ENat.toNat_le_of_le_natCast hD.connectedDominationNumber_le_card

/-- Graph isomorphisms preserve `SimpleGraph.connectedStepDominationNumber`. -/
theorem Iso.connectedStepDominationNumber_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) :
    G.connectedStepDominationNumber k = H.connectedStepDominationNumber k := by
  refine le_antisymm
    (le_iInf₂ fun T hT ↦
      ((e.symm.isConnectedStepDominatingSet_image_iff k T).mpr hT).connectedStepDominationNumber_le
        |>.trans_eq (e.symm.injective.encard_image T))
    (le_iInf₂ fun D hD ↦
      ((e.isConnectedStepDominatingSet_image_iff k D).mpr hD).connectedStepDominationNumber_le
        |>.trans_eq (e.injective.encard_image D))

/-- Graph isomorphisms preserve `SimpleGraph.connectedDominationNumber`. -/
theorem Iso.connectedDominationNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.connectedDominationNumber = H.connectedDominationNumber :=
  e.connectedStepDominationNumber_eq 1

/-- `SimpleGraph.connectedStepDominationNumber` is antitone in the step parameter `k`. -/
theorem connectedStepDominationNumber_anti_step (G : SimpleGraph V) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    G.connectedStepDominationNumber k₂ ≤ G.connectedStepDominationNumber k₁ :=
  le_iInf₂ fun _ hD ↦ (hD.mono_step hk).connectedStepDominationNumber_le

/-- Disconnected graphs have extended connected $k$-step domination number `⊤`. -/
theorem connectedStepDominationNumber_eq_top_of_not_connected {G : SimpleGraph V}
    (h : ¬ G.Connected) (k : ℕ) : G.connectedStepDominationNumber k = ⊤ := by
  rw [connectedStepDominationNumber_def]; simp only [Set.mem_ofPred_eq, iInf_eq_top]
  exact fun _ hD ↦ absurd hD.connected h

/-- Disconnected graphs have extended connected domination number `⊤`. -/
theorem connectedDominationNumber_eq_top_of_not_connected {G : SimpleGraph V}
    (h : ¬ G.Connected) : G.connectedDominationNumber = ⊤ :=
  connectedStepDominationNumber_eq_top_of_not_connected h 1

/-- Unconditional lower bound `1 ≤ G.connectedStepDominationNumber k`. -/
theorem one_le_connectedStepDominationNumber (G : SimpleGraph V) (k : ℕ) :
    1 ≤ G.connectedStepDominationNumber k :=
  le_iInf₂ fun _ hD ↦ Set.one_le_encard_iff_nonempty.mpr hD.nonempty

/-- Unconditional lower bound `1 ≤ G.connectedDominationNumber`. -/
theorem one_le_connectedDominationNumber (G : SimpleGraph V) :
    1 ≤ G.connectedDominationNumber := G.one_le_connectedStepDominationNumber 1

/-- On a finite connected graph, `G.connectedStepDominationNumber k` is at most `Fintype.card V`. -/
theorem Connected.connectedStepDominationNumber_le_card [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (k : ℕ) : G.connectedStepDominationNumber k ≤ Fintype.card V := by
  simpa [ENat.card_eq_coe_fintype_card] using
    (hG.isConnectedStepDominatingSet_univ k).connectedStepDominationNumber_le

/-- On a finite connected graph, `G.connectedStepDominationNumber k` is finite (`≠ ⊤`). -/
theorem Connected.connectedStepDominationNumber_ne_top [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (k : ℕ) : G.connectedStepDominationNumber k ≠ ⊤ := by
  have := Fintype.ofFinite V
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hG.connectedStepDominationNumber_le_card k)

/-- On a finite connected graph, `G.connectedDominationNumber` is finite (`≠ ⊤`). -/
theorem Connected.connectedDominationNumber_ne_top [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) : G.connectedDominationNumber ≠ ⊤ :=
  hG.connectedStepDominationNumber_ne_top 1

/-- Casting `(G.connectedStepDominationNumber k).toNat` back to `ℕ∞` on a finite connected graph. -/
theorem Connected.coe_toNat_connectedStepDominationNumber [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (k : ℕ) :
    ((G.connectedStepDominationNumber k).toNat : ℕ∞) = G.connectedStepDominationNumber k :=
  ENat.natCast_toNat (hG.connectedStepDominationNumber_ne_top k)

/-- Casting `G.connectedDominationNumber.toNat` back to `ℕ∞` on a finite connected graph. -/
theorem Connected.coe_toNat_connectedDominationNumber [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    (G.connectedDominationNumber.toNat : ℕ∞) = G.connectedDominationNumber :=
  hG.coe_toNat_connectedStepDominationNumber 1

/-- On a finite connected graph, `1 ≤ (G.connectedStepDominationNumber k).toNat`. -/
theorem Connected.one_le_toNat_connectedStepDominationNumber [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (k : ℕ) : 1 ≤ (G.connectedStepDominationNumber k).toNat :=
  ENat.toNat_le_toNat (G.one_le_connectedStepDominationNumber k)
    (hG.connectedStepDominationNumber_ne_top k)

/-- On a finite connected graph, `1 ≤ G.connectedDominationNumber.toNat`. -/
theorem Connected.one_le_toNat_connectedDominationNumber [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) : 1 ≤ G.connectedDominationNumber.toNat :=
  hG.one_le_toNat_connectedStepDominationNumber 1

/-- Every finite connected graph admits a connected $k$-step dominating finset achieving
`G.connectedStepDominationNumber k`. -/
theorem Connected.exists_isConnectedStepDominatingSet_card_eq [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (k : ℕ) :
    ∃ D : Finset V, G.IsConnectedStepDominatingSet k (D : Set V) ∧
      D.card = (G.connectedStepDominationNumber k).toNat ∧
      (D.card : ℕ∞) = G.connectedStepDominationNumber k := by
  have := Fintype.ofFinite V
  classical
  have : Nonempty {D : Set V // G.IsConnectedStepDominatingSet k D} :=
    ⟨⟨Set.univ, hG.isConnectedStepDominatingSet_univ k⟩⟩
  obtain ⟨⟨D₀, hD₀⟩, hmin⟩ :=
    ENat.exists_eq_iInf fun x : {D : Set V // G.IsConnectedStepDominatingSet k D} ↦ x.1.encard
  have hmin' : D₀.encard = G.connectedStepDominationNumber k := by
    simpa [connectedStepDominationNumber_def, iInf_subtype'] using hmin
  have hcast : (D₀.toFinset.card : ℕ∞) = G.connectedStepDominationNumber k := by
    simpa [Set.encard_eq_coe_toFinset_card] using hmin'
  exact ⟨D₀.toFinset, by simpa using hD₀,
    (congrArg ENat.toNat hcast).symm ▸ (ENat.toNat_natCast D₀.toFinset.card), hcast⟩

/-- Every finite connected graph admits a connected dominating finset achieving
`G.connectedDominationNumber`. -/
theorem Connected.exists_isConnectedDominatingSet_card_eq [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∃ D : Finset V, G.IsConnectedDominatingSet (D : Set V) ∧
      D.card = G.connectedDominationNumber.toNat ∧
      (D.card : ℕ∞) = G.connectedDominationNumber := by
  obtain ⟨D, hD, hnat, henat⟩ := hG.exists_isConnectedStepDominatingSet_card_eq 1
  exact ⟨D, (G.isConnectedStepDominatingSet_one_iff _).mp hD, hnat, henat⟩

/-- On a finite connected graph, the ordinary domination number never exceeds the connected
domination number. -/
theorem Connected.dominationNumber_le_toNat_connectedDominationNumber [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.dominationNumber ≤ G.connectedDominationNumber.toNat := by
  obtain ⟨D, hD, hcard, _⟩ := hG.exists_isConnectedDominatingSet_card_eq
  exact hcard ▸ G.dominationNumber_le_of_isDominatingSet hD.2

end ConnectedDominationNumber

/-! ### 4. Metric Bounds: Radius, Diameter, and Half-Order Radius Bound -/

section MetricBounds

variable {V : Type*}

private lemma connected_radius_ne_top {α : Type*} [Finite α] {G : SimpleGraph α}
    (hG : G.Connected) : G.radius ≠ ⊤ :=
  have := hG.nonempty
  G.radius_ne_top_iff.mpr hG

private lemma connected_ediam_ne_top {α : Type*} [Finite α] {G : SimpleGraph α}
    (hG : G.Connected) : G.ediam ≠ ⊤ :=
  have := hG.nonempty
  G.connected_iff_ediam_ne_top.mp hG

/-- For any $k$-step dominating set `D` of `G`, `G.radius ≤ (G.induce D).radius + k`. -/
theorem IsStepDominatingSet.radius_le {G : SimpleGraph V} {k : ℕ} {D : Set V}
    (hD : G.IsStepDominatingSet k D) : G.radius ≤ (G.induce D).radius + (k : ℕ∞) := by
  rcases isEmpty_or_nonempty D with hE | hN
  · rw [(G.induce D).radius_eq_top_of_isEmpty, top_add]; exact le_top
  · obtain ⟨d₀, hd₀⟩ := (G.induce D).exists_eccent_eq_radius
    refine G.radius_le_eccent (u := d₀.1) |>.trans ?_
    rw [← hd₀, eccent_le_iff]; intro x
    obtain ⟨y, hy, hxy⟩ := exists_mem_edist_eq_edistToSet
      (ne_top_of_le_ne_top (ENat.natCast_ne_top k) (hD x))
    calc G.edist d₀.1 x
        ≤ G.edist d₀.1 y + G.edist y x := G.edist_triangle
      _ = G.edist d₀.1 y + G.edist x y := by rw [edist_comm (u := y) (v := x)]
      _ ≤ (G.induce D).edist d₀ ⟨y, hy⟩ + (k : ℕ∞) :=
          add_le_add ((Embedding.induce D).toHom.edist_le d₀ ⟨y, hy⟩) (hxy.trans_le (hD x))
      _ ≤ (G.induce D).eccent d₀ + (k : ℕ∞) := add_le_add edist_le_eccent le_rfl

/-- For any connected $k$-step dominating set `D` of `G`, `G.radius ≤ (G.induce D).radius + k`. -/
theorem IsConnectedStepDominatingSet.radius_le {G : SimpleGraph V} {k : ℕ} {D : Set V}
    (hD : G.IsConnectedStepDominatingSet k D) : G.radius ≤ (G.induce D).radius + (k : ℕ∞) :=
  hD.2.radius_le

/-- `ℕ`-valued radius bound for a connected $k$-step dominating set on a finite graph. -/
theorem IsConnectedStepDominatingSet.toNat_radius_le [Finite V] {G : SimpleGraph V} {k : ℕ}
    {D : Set V} (hD : G.IsConnectedStepDominatingSet k D) :
    G.radius.toNat ≤ (G.induce D).radius.toNat + k := by
  have hne : (G.induce D).radius + (k : ℕ∞) ≠ ⊤ :=
    WithTop.add_ne_top.mpr ⟨connected_radius_ne_top hD.1, ENat.natCast_ne_top k⟩
  have hle := ENat.toNat_le_toNat hD.radius_le hne
  rwa [ENat.toNat_add (connected_radius_ne_top hD.1) (ENat.natCast_ne_top k),
    ENat.toNat_natCast] at hle

/-- For any $k$-step dominating set `D` of `G`, `G.ediam ≤ (G.induce D).ediam + 2 * k`. -/
theorem IsStepDominatingSet.ediam_le {G : SimpleGraph V} {k : ℕ} {D : Set V}
    (hD : G.IsStepDominatingSet k D) : G.ediam ≤ (G.induce D).ediam + ((2 * k : ℕ) : ℕ∞) := by
  refine ediam_le_of_edist_le fun u v ↦ ?_
  obtain ⟨d₁, hd₁, hu₁⟩ := exists_mem_edist_eq_edistToSet
    (ne_top_of_le_ne_top (ENat.natCast_ne_top k) (hD u))
  obtain ⟨d₂, hd₂, hv₂⟩ := exists_mem_edist_eq_edistToSet
    (ne_top_of_le_ne_top (ENat.natCast_ne_top k) (hD v))
  have hk₁ : G.edist u d₁ ≤ (k : ℕ∞) := hu₁.trans_le (hD u)
  have hk₂ : G.edist v d₂ ≤ (k : ℕ∞) := hv₂.trans_le (hD v)
  calc G.edist u v
      ≤ G.edist u d₁ + G.edist d₁ v := G.edist_triangle
    _ ≤ G.edist u d₁ + (G.edist d₁ d₂ + G.edist d₂ v) := add_le_add le_rfl G.edist_triangle
    _ = G.edist d₁ d₂ + (G.edist u d₁ + G.edist v d₂) := by
        rw [edist_comm (u := d₂) (v := v), add_left_comm, add_comm (G.edist u d₁)]
    _ ≤ (G.induce D).edist ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ + ((k : ℕ∞) + (k : ℕ∞)) :=
        add_le_add ((Embedding.induce D).toHom.edist_le ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩)
          (add_le_add hk₁ hk₂)
    _ ≤ (G.induce D).ediam + ((2 * k : ℕ) : ℕ∞) := by
        refine add_le_add edist_le_ediam ?_; rw [two_mul, Nat.cast_add]

/-- For any connected $k$-step dominating set `D`, `G.ediam ≤ (G.induce D).ediam + 2 * k`. -/
theorem IsConnectedStepDominatingSet.ediam_le {G : SimpleGraph V} {k : ℕ} {D : Set V}
    (hD : G.IsConnectedStepDominatingSet k D) :
    G.ediam ≤ (G.induce D).ediam + ((2 * k : ℕ) : ℕ∞) := hD.2.ediam_le

/-- Whenever `G.induce D` is connected, `(G.induce D).ediam + 1 ≤ D.encard`. -/
theorem Connected.ediam_induce_add_one_le_encard {G : SimpleGraph V} {D : Set V}
    (hconn : (G.induce D).Connected) : (G.induce D).ediam + 1 ≤ D.encard := by
  have : Nonempty D := hconn.nonempty
  have hpair : ∀ x y : D, (G.induce D).edist x y + 1 ≤ D.encard := fun x y ↦ by
    obtain ⟨p, hp, hlen⟩ := hconn.exists_path_of_dist x y
    have hcard := hp.support_nodup.length_le_enatCard
    rw [Walk.length_support, ENat.card_coe_set_eq, hlen] at hcard
    simpa [Nat.cast_add, (hconn x y).coe_dist_eq_edist] using hcard
  by_cases htop : (G.induce D).ediam = ⊤
  · rw [htop, top_add]; refine le_of_forall_lt fun b hb ↦ ?_
    obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp hb.ne
    obtain ⟨x, y, hxy⟩ := ediam_eq_top.mp htop m (ENat.natCast_lt_top m)
    exact lt_of_lt_of_le (lt_of_lt_of_le hxy le_self_add) (hpair x y)
  · obtain ⟨x, y, hxy⟩ := (G.induce D).exists_edist_eq_ediam_of_ne_top htop
    exact hxy ▸ hpair x y

/-- Whenever `G.induce D` is connected, `(G.induce D).ediam ≤ D.encard - 1`. -/
theorem Connected.ediam_induce_le_encard_sub_one {G : SimpleGraph V} {D : Set V}
    (hconn : (G.induce D).Connected) : (G.induce D).ediam ≤ D.encard - 1 := by
  have hle := Connected.ediam_induce_add_one_le_encard hconn
  by_cases htop : D.encard = ⊤
  · simp [htop]
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hn] at hle ⊢
    have hed : (G.induce D).ediam ≠ ⊤ := fun h ↦ by simp [h] at hle
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hed
    rw [← hm] at hle ⊢
    have hmn : m + 1 ≤ n := by exact_mod_cast hle
    have hsub : m ≤ n - 1 := by omega
    exact_mod_cast hsub

/-- Every connected $k$-step dominating finset is nonempty (`1 ≤ D.card`). -/
theorem IsConnectedStepDominatingSet.one_le_card {G : SimpleGraph V} {k : ℕ} {D : Finset V}
    (hD : G.IsConnectedStepDominatingSet k (D : Set V)) : 1 ≤ D.card :=
  Finset.one_le_card.mpr (Finset.coe_nonempty.mp hD.nonempty)

/-- Diameter bound for a connected $k$-step dominating finset `D`:
`G.diam ≤ (D.card - 1) + 2 * k`. -/
theorem IsConnectedStepDominatingSet.diam_le_card_sub_one_add {G : SimpleGraph V}
    {k : ℕ} {D : Finset V} (hD : G.IsConnectedStepDominatingSet k (D : Set V)) :
    G.diam ≤ (D.card - 1) + 2 * k := by
  have hed : G.ediam ≤ (((D.card - 1) + 2 * k : ℕ) : ℕ∞) := by
    calc G.ediam
        ≤ (G.induce (D : Set V)).ediam + ((2 * k : ℕ) : ℕ∞) := hD.ediam_le
      _ ≤ (D : Set V).encard - 1 + ((2 * k : ℕ) : ℕ∞) :=
          add_le_add (Connected.ediam_induce_le_encard_sub_one hD.1) le_rfl
      _ = (((D.card - 1) + 2 * k : ℕ) : ℕ∞) := by
          rw [Set.encard_coe_eq_coe_finsetCard]; norm_cast
  exact ENat.toNat_le_of_le_natCast hed

/-- For a connected $2$-step dominating finset `D`, `G.diam ≤ D.card + 3`. -/
theorem IsConnectedStepDominatingSet.diam_le_card_add_three {G : SimpleGraph V}
    {D : Finset V} (hD : G.IsConnectedStepDominatingSet 2 (D : Set V)) :
    G.diam ≤ D.card + 3 := by
  have h1 := hD.one_le_card; have hd := hD.diam_le_card_sub_one_add; omega

/-- On a finite connected graph,
`G.diam ≤ ((G.connectedStepDominationNumber k).toNat - 1) + 2 * k`. -/
theorem Connected.diam_le_toNat_connectedStepDominationNumber_sub_one_add [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (k : ℕ) :
    G.diam ≤ ((G.connectedStepDominationNumber k).toNat - 1) + 2 * k := by
  obtain ⟨D, hD, hcard, _⟩ := hG.exists_isConnectedStepDominatingSet_card_eq k
  exact hcard ▸ hD.diam_le_card_sub_one_add

/-- On a finite connected graph, `G.diam ≤ G.connectedDominationNumber.toNat + 1`. -/
theorem Connected.diam_le_toNat_connectedDominationNumber_add_one [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.diam ≤ G.connectedDominationNumber.toNat + 1 := by
  have h1 := hG.one_le_toNat_connectedDominationNumber
  have hd := hG.diam_le_toNat_connectedStepDominationNumber_sub_one_add 1
  rw [connectedDominationNumber_def] at h1 ⊢; omega

/-- On a finite connected graph, `G.diam ≤ (G.connectedStepDominationNumber 2).toNat + 3`. -/
theorem Connected.diam_le_toNat_connectedStepDominationNumber_two_add_three [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.diam ≤ (G.connectedStepDominationNumber 2).toNat + 3 := by
  obtain ⟨D, hD, hcard, _⟩ := hG.exists_isConnectedStepDominatingSet_card_eq 2
  exact hcard ▸ hD.diam_le_card_add_three

private lemma isTree_dist_eq_length_of_isPath {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    {q : T.Walk u v} (hq : q.IsPath) : T.dist u v = q.length := by
  obtain ⟨s, hs, hlen⟩ := (hT.connected u v).exists_path_of_dist
  have heq : q = s :=
    congrArg Subtype.val ((hT.isAcyclic.subsingleton_path u v).elim ⟨q, hq⟩ ⟨s, hs⟩)
  exact heq ▸ hlen.symm

private lemma isPath_append_of_only_meet_at_mid {G : SimpleGraph V} {a z b : V}
    {q₁ : G.Walk a z} {q₂ : G.Walk z b} (hq₁ : q₁.IsPath) (hq₂ : q₂.IsPath)
    (hmeet : ∀ u ∈ q₂.support, u ∈ q₁.support → u = z) : (q₁.append q₂).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
  refine ⟨hq₁.support_nodup, hq₂.support_nodup.tail, fun u hu₁ hu₂ ↦ ?_⟩
  have huz : u = z := hmeet u (List.tail_subset _ hu₂) hu₁; subst huz
  have hnd := hq₂.support_nodup
  rw [← q₂.cons_tail_support, List.nodup_cons] at hnd; exact hnd.1 hu₂

/-- In every finite tree `T`, `T.radius.toNat ≤ (T.diam + 1) / 2`. -/
theorem IsTree.toNat_radius_le_diam_add_one_div_two [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) : T.radius.toNat ≤ (T.diam + 1) / 2 := by
  classical
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨x, y, hxy⟩ := T.exists_dist_eq_diam
  obtain ⟨p, hp, hplen⟩ := (hT.connected x y).exists_path_of_dist
  let d := T.diam
  have hd : p.length = d := hplen.trans hxy
  let c := p.getVert (d / 2)
  let pL : T.Walk x c := p.take (d / 2)
  let pR : T.Walk c y := p.drop (d / 2)
  have hp_eq : pL.append pR = p := p.append_take_drop_eq (d / 2)
  have hpL_len : pL.length = d / 2 := by simp [pL, hd, Nat.div_le_self]
  have hpR_len : pR.length = d - d / 2 := by simp [pR, hd]
  have hcw : ∀ w : V, T.dist c w ≤ (d + 1) / 2 := fun w ↦ by
    obtain ⟨z, hz_fin, hz_min⟩ :=
      p.support.toFinset.exists_min_image (fun z ↦ T.dist z w)
        ⟨x, List.mem_toFinset.mpr p.start_mem_support⟩
    have hz : z ∈ p.support := List.mem_toFinset.mp hz_fin
    obtain ⟨r, hr, hr_len⟩ := (hT.connected z w).exists_path_of_dist
    have hmeet : ∀ u ∈ r.support, u ∈ p.support → u = z := fun u hur hup ↦ by
      have hlen_eq : r.length = (r.takeUntil u hur).length + (r.dropUntil u hur).length := by
        have hspec := congrArg Walk.length (r.take_spec hur)
        rw [Walk.length_append] at hspec; exact hspec.symm
      have hmin_u : r.length ≤ (r.dropUntil u hur).length :=
        hr_len.trans_le ((hz_min u (List.mem_toFinset.mpr hup)).trans (T.dist_le _))
      exact (Walk.length_eq_zero_iff.mp (by omega) : (r.takeUntil u hur).Nil).eq.symm
    rcases (Walk.mem_support_append_iff pL pR).mp (hp_eq.symm ▸ hz) with hzL | hzR
    · let a := pL.takeUntil z hzL
      let b := pL.dropUntil z hzL
      have hbpR_eq : a.append (b.append pR) = p := by
        rw [Walk.append_assoc, pL.take_spec hzL, hp_eq]
      have hbpR_path : (b.append pR).IsPath := (hbpR_eq ▸ hp).of_append_right
      have hbpR_sub : (b.append pR).reverse.support ⊆ p.support := fun u hu ↦ by
        rw [Walk.support_reverse, List.mem_reverse] at hu; rw [← hbpR_eq]
        exact (Walk.mem_support_append_iff a (b.append pR)).mpr (Or.inr hu)
      have hyw_path : ((b.append pR).reverse.append r).IsPath :=
        isPath_append_of_only_meet_at_mid hbpR_path.reverse hr
          fun u hur hub ↦ hmeet u hur (hbpR_sub hub)
      have hyw_dist : T.dist y w = b.length + (d - d / 2) + r.length := by
        rw [isTree_dist_eq_length_of_isPath hT hyw_path]
        simp [Walk.length_append, Walk.length_reverse, hpR_len, Nat.add_comm (d - d / 2) b.length]
      have hyw_le : T.dist y w ≤ d := T.dist_le_diam (connected_ediam_ne_top hT.connected)
      have hcw_le : T.dist c w ≤ b.length + r.length := by
        simpa [Walk.length_append, Walk.length_reverse] using T.dist_le (b.reverse.append r)
      omega
    · let b := pR.takeUntil z hzR
      let e := pR.dropUntil z hzR
      have hpLb_eq : (pL.append b).append e = p := by
        rw [← Walk.append_assoc, pR.take_spec hzR, hp_eq]
      have hpLb_path : (pL.append b).IsPath := (hpLb_eq ▸ hp).of_append_left
      have hpLb_sub : (pL.append b).support ⊆ p.support := fun u hu ↦ by
        rw [← hpLb_eq]; exact (Walk.mem_support_append_iff (pL.append b) e).mpr (Or.inl hu)
      have hxw_path : ((pL.append b).append r).IsPath :=
        isPath_append_of_only_meet_at_mid hpLb_path hr
          fun u hur hub ↦ hmeet u hur (hpLb_sub hub)
      have hxw_dist : T.dist x w = d / 2 + b.length + r.length := by
        rw [isTree_dist_eq_length_of_isPath hT hxw_path]; simp [Walk.length_append, hpL_len]
      have hxw_le : T.dist x w ≤ d := T.dist_le_diam (connected_ediam_ne_top hT.connected)
      have hcw_le : T.dist c w ≤ b.length + r.length := by
        simpa [Walk.length_append] using T.dist_le (b.append r)
      omega
  have hecc : T.eccent c ≤ (((d + 1) / 2 : ℕ) : ℕ∞) :=
    (T.eccent_le_iff c _).mpr fun w ↦ by
      rw [← (hT.connected c w).coe_dist_eq_edist, Nat.cast_le]; exact hcw w
  exact ENat.toNat_le_of_le_natCast (T.radius_le_eccent.trans hecc)

/-- **Half-order radius bound**: every finite connected simple graph `G` satisfies
`G.radius.toNat ≤ Fintype.card V / 2`. -/
theorem Connected.toNat_radius_le_card_div_two [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : G.radius.toNat ≤ Fintype.card V / 2 := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  have hrad_le : G.radius ≤ T.radius := iInf_mono fun u ↦ iSup_mono fun v ↦ edist_anti hTG
  have htoNat : G.radius.toNat ≤ T.radius.toNat :=
    ENat.toNat_le_toNat hrad_le (connected_radius_ne_top hT.connected)
  have hdiam_card : T.diam + 1 ≤ Fintype.card V := by
    have : Nonempty V := hT.connected.nonempty
    obtain ⟨x, y, hxy⟩ := T.exists_dist_eq_diam
    obtain ⟨p, hp, hplen⟩ := (hT.connected x y).exists_path_of_dist
    have hcard := hp.support_nodup.length_le_enatCard
    rw [Walk.length_support, ENat.card_eq_coe_fintype_card, hplen, hxy, Nat.cast_le] at hcard
    exact hcard
  exact htoNat.trans
    (hT.toNat_radius_le_diam_add_one_div_two.trans (Nat.div_le_div_right hdiam_card))

/-- Real-valued half-order radius bound: every finite connected simple graph `G` satisfies
`(G.radius.toNat : ℝ) ≤ (Fintype.card V : ℝ) / 2`. -/
theorem Connected.cast_toNat_radius_le_card_div_two [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : (G.radius.toNat : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
  have hnat : 2 * G.radius.toNat ≤ Fintype.card V := by
    have h := hG.toNat_radius_le_card_div_two; omega
  have hreal : (2 : ℝ) * (G.radius.toNat : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hnat
  linarith

/-- Combining the induced-radius step bound with the half-order radius bound yields
`G.radius.toNat ≤ D.card / 2 + k` for any connected $k$-step dominating finset `D`. -/
theorem IsConnectedStepDominatingSet.toNat_radius_le_card_div_two_add [Finite V]
    {G : SimpleGraph V} {k : ℕ} {D : Finset V}
    (hD : G.IsConnectedStepDominatingSet k (D : Set V)) :
    G.radius.toNat ≤ D.card / 2 + k := by
  have := Fintype.ofFinite V
  classical
  have hind : (G.induce (D : Set V)).radius.toNat ≤ D.card / 2 := by
    simpa [Fintype.card_coe] using hD.1.toNat_radius_le_card_div_two
  exact hD.toNat_radius_le.trans (Nat.add_le_add_right hind k)

/-- Real-valued combined radius bound `(G.radius.toNat : ℝ) ≤ (D.card : ℝ) / 2 + k` for any
connected $k$-step dominating finset `D`. -/
theorem IsConnectedStepDominatingSet.cast_toNat_radius_le_card_div_two_add [Finite V]
    {G : SimpleGraph V} {k : ℕ} {D : Finset V}
    (hD : G.IsConnectedStepDominatingSet k (D : Set V)) :
    (G.radius.toNat : ℝ) ≤ (D.card : ℝ) / 2 + k := by
  have := Fintype.ofFinite V
  classical
  have hstep : (G.radius.toNat : ℝ) ≤ ((G.induce (D : Set V)).radius.toNat : ℝ) + k := by
    exact_mod_cast hD.toNat_radius_le
  have hind : ((G.induce (D : Set V)).radius.toNat : ℝ) ≤ (D.card : ℝ) / 2 := by
    simpa [Fintype.card_coe] using hD.1.cast_toNat_radius_le_card_div_two
  linarith

end MetricBounds

/-! ### 5. Nontrivial Benchmarks -/

section Benchmarks

/-- Positive nontrivial witness for `IsConnectedStepDominatingSet`: on any nontrivial type `V`,
`Set.univ` is a nontrivial connected $k$-step dominating set of `⊤`. -/
theorem exists_isConnectedStepDominatingSet_nontrivial {V : Type*} [Nontrivial V] (k : ℕ) :
    ∃ D : Set V, D.Nontrivial ∧ (⊤ : SimpleGraph V).IsConnectedStepDominatingSet k D :=
  ⟨Set.univ, Set.nontrivial_univ, connected_top.isConnectedStepDominatingSet_univ k⟩

/-- Negative nontrivial witness for `IsConnectedStepDominatingSet`: on any nontrivial type `V`,
`Set.univ` is nontrivial yet is never a connected $k$-step dominating set of `⊥`. -/
theorem exists_not_isConnectedStepDominatingSet_nontrivial {V : Type*} [Nontrivial V] (k : ℕ) :
    ∃ D : Set V, D.Nontrivial ∧ ¬ (⊥ : SimpleGraph V).IsConnectedStepDominatingSet k D := by
  refine ⟨Set.univ, Set.nontrivial_univ, fun h ↦ ?_⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  obtain ⟨p⟩ := h.connected x y
  cases p with
  | nil => exact hxy rfl
  | cons ha _ => exact ha

/-- The path graph `pathGraph 4` ($P_4$) has connected domination number `2`. -/
theorem connectedDominationNumber_pathGraph_four :
    (pathGraph 4).connectedDominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · let D : Finset (Fin 4) := {1, 2}
    have hconn : ((pathGraph 4).induce (D : Set (Fin 4))).Connected := by
      have heq : (D : Set (Fin 4)) = insert (2 : Fin 4) ({1} : Set (Fin 4)) := by
        ext x; simp [D, or_comm]
      rw [heq]
      exact ((pathGraph 4).connected_induce_singleton 1).induce_insert_of_adj
        (Set.mem_singleton 1) (by decide)
    have hdom : (pathGraph 4).IsDominatingSet (D : Set (Fin 4)) :=
      isDominatingSet_iff.mpr fun u ↦ by
        fin_cases u
        · exact Or.inr ⟨1, by simp [D], by decide⟩
        · exact Or.inl (by simp [D])
        · exact Or.inl (by simp [D])
        · exact Or.inr ⟨2, by simp [D], by decide⟩
    exact (IsConnectedDominatingSet.connectedDominationNumber_le_card ⟨hconn, hdom⟩).trans_eq
      (by decide)
  · obtain ⟨D, hD, _, henat⟩ :=
      (connected_pathGraph_add_one 3).exists_isConnectedDominatingSet_card_eq
    rw [← henat]
    have hne1 : D.card ≠ 1 := fun hc1 ↦ by
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
      have hnot : ∀ u : Fin 4, u ≠ v → (pathGraph 4).Adj u v := fun u hu ↦ by
        obtain ⟨w, hw, hadj⟩ :=
          (isDominatingSet_iff.mp hD.2 u).resolve_left (by simpa using hu)
        rwa [Finset.mem_singleton.mp (Finset.mem_coe.mp hw)] at hadj
      fin_cases v
      · exact absurd (hnot 3 (by decide)) (by decide)
      · exact absurd (hnot 3 (by decide)) (by decide)
      · exact absurd (hnot 0 (by decide)) (by decide)
      · exact absurd (hnot 0 (by decide)) (by decide)
    have h1 : 1 ≤ D.card := Finset.one_le_card.mpr (Finset.coe_nonempty.mp hD.nonempty)
    have h2 : 2 ≤ D.card := by omega
    exact_mod_cast h2

/-- The path graph `pathGraph 4` ($P_4$) has connected $2$-step domination number `1`. -/
theorem connectedStepDominationNumber_two_pathGraph_four :
    (pathGraph 4).connectedStepDominationNumber 2 = 1 := by
  refine le_antisymm ?_ ((pathGraph 4).one_le_connectedStepDominationNumber 2)
  let D : Finset (Fin 4) := {1}
  have hconn : ((pathGraph 4).induce (D : Set (Fin 4))).Connected := by
    rw [Finset.coe_singleton]; exact (pathGraph 4).connected_induce_singleton 1
  have hdom : (pathGraph 4).IsStepDominatingSet 2 (D : Set (Fin 4)) := fun u ↦ by
    have hle : (pathGraph 4).edist u 1 ≤ 2 := by
      fin_cases u
      · exact (edist_le (by decide : (pathGraph 4).Adj 0 1).toWalk).trans (by decide)
      · simp
      · exact (edist_le (by decide : (pathGraph 4).Adj 2 1).toWalk).trans (by decide)
      · exact (edist_le (Walk.cons (by decide : (pathGraph 4).Adj 3 2)
          (by decide : (pathGraph 4).Adj 2 1).toWalk)).trans (by decide)
    exact (edistToSet_le_of_mem (by simp [D] : (1 : Fin 4) ∈ (D : Set (Fin 4)))).trans hle
  exact (IsConnectedStepDominatingSet.connectedStepDominationNumber_le_card ⟨hconn, hdom⟩).trans_eq
    (by decide)

/-- Tightness witness for the half-order radius bound: `(pathGraph 4).radius.toNat = 2 = 4 / 2`. -/
theorem toNat_radius_pathGraph_four_eq_card_div_two :
    (pathGraph 4).radius.toNat = Fintype.card (Fin 4) / 2 := by
  have hconn4 : (pathGraph 4).Connected := connected_pathGraph_add_one 3
  refine le_antisymm hconn4.toNat_radius_le_card_div_two ?_
  have h2le : (2 : ℕ∞) ≤ (pathGraph 4).radius := by
    refine le_iInf fun u ↦ ?_
    let v : Fin 4 := if u.val ≤ 1 then 3 else 0
    have hgt : (1 : ℕ∞) < (pathGraph 4).edist u v := by
      rw [lt_iff_not_ge, edist_le_one_iff_adj_or_eq]
      fin_cases u <;> decide
    have hle : (2 : ℕ∞) ≤ (pathGraph 4).edist u v := by
      simpa [one_add_one_eq_two] using Order.add_one_le_of_lt hgt
    exact hle.trans edist_le_eccent
  have h2 : 2 ≤ (pathGraph 4).radius.toNat := by
    simpa using ENat.toNat_le_toNat h2le (connected_radius_ne_top hconn4)
  rw [Fintype.card_fin]
  exact h2

/-- Disconnected benchmark: the edgeless graph on `Fin 2` has connected domination number `⊤`. -/
theorem connectedDominationNumber_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).connectedDominationNumber = ⊤ :=
  connectedDominationNumber_eq_top_of_not_connected not_connected_bot

end Benchmarks

end SimpleGraph
