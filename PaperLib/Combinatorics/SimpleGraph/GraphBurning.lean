module

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BallPath
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Closed Metric Balls, Graph Burning, and Path Burning Numbers

This module develops closed extended-metric balls, multi-round burned vertex sets, burning
sequences, and the burning number $\beta(G)$ of finite simple graphs (`SimpleGraph V`), together
with ball-volume lower bounds, exact evaluations on edgeless, complete, and path graphs, and
nontrivial positive and negative witnesses:

1. **Closed metric balls (`SimpleGraph.closedBallFinset`)**: finite closed balls
   $\Gamma_k(x) = \{y \in V \mid \mathrm{edist}_G(x, y) \le k\}$ defined without `[DecidableEq V]`
   binders, set coercions to `G.ball x (k + 1)`, connected and reachable reductions to `G.dist`,
   radius/supergraph monotonicity, and isomorphism cardinality invariance.
2. **Burned sets and burning sequences (`SimpleGraph.burnedFinset`, `SimpleGraph.IsBurningSeq`)**:
   multi-round burned sets $\bigcup_{k < m} \Gamma_{m - 1 - k}(x_k)$, successor-length unions,
   cardinality subadditivity, extended-distance / connected-distance / `Set.iUnion` /
   `Finset.biUnion` characterizations, supergraph monotonicity, isomorphism transport, and padding.
3. **Burning number and volume lower bounds (`SimpleGraph.burningNumber`)**: minimum burning length
   $\beta(G)$, `IsLeast` and order characterizations, $\beta(G) \le |V|$, characterizations of
   $\beta(G) = 0$ and $\beta(G) = 1$, supergraph antitonicity, isomorphism invariance, and uniform
   or ball-regular volume lower bounds $(b + 1)|\Gamma_b(v)| < |V| \implies b + 1 < \beta(G)$.
4. **Exact evaluations (`⊥`, `⊤`, `pathGraph`) and `[Nontrivial]` witnesses**: exact distances and
   ball bounds on `SimpleGraph.pathGraph`, $\beta(\bot_V) = |V|$, $\beta(K_V) = 2$ on
   `[Nontrivial V]`, Bonato--Janssen--Roshanbin's $\beta(P_n) = \lceil\sqrt{n}\rceil$, disconnected
   refutation of unguarded $\lceil\sqrt{|V|}\rceil$ on $\overline{K}_3$, and `pathGraph 4`
   witnesses.

## Main declarations

- `SimpleGraph.closedBallFinset`, `SimpleGraph.coe_closedBallFinset_eq_ball_succ`,
  `SimpleGraph.Connected.closedBallFinset_eq_filter_dist_le`,
  `SimpleGraph.Iso.card_closedBallFinset`
- `SimpleGraph.burnedFinset`, `SimpleGraph.card_burnedFinset_le_sum`, `SimpleGraph.IsBurningSeq`,
  `SimpleGraph.IsBurningSeq.mono_graph`, `SimpleGraph.Iso.isBurningSeq_iff`,
  `SimpleGraph.IsBurningSeq.exists_of_le`
- `SimpleGraph.burningNumber`, `SimpleGraph.isLeast_burningNumber`,
  `SimpleGraph.isLeast_burningNumber_iUnion`, `SimpleGraph.isLeast_burningNumber_biUnion`,
  `SimpleGraph.burningNumber_le_card`, `SimpleGraph.burningNumber_eq_zero_iff`,
  `SimpleGraph.burningNumber_eq_one_iff`, `SimpleGraph.burningNumber_anti`,
  `SimpleGraph.Iso.burningNumber_eq`
- `SimpleGraph.card_burnedFinset_succ_le_mul_of_forall_card_closedBallFinset_le`,
  `SimpleGraph.lt_burningNumber_of_forall_mul_card_closedBallFinset_lt`,
  `SimpleGraph.lt_burningNumber_of_mul_card_closedBallFinset_lt`
- `SimpleGraph.dist_pathGraph`, `SimpleGraph.burningNumber_bot`,
  `SimpleGraph.burningNumber_emptyGraph`, `SimpleGraph.burningNumber_top_of_nontrivial`,
  `SimpleGraph.burningNumber_completeGraph_of_nontrivial`, `SimpleGraph.burningNumber_pathGraph`,
  `SimpleGraph.exists_nontrivial_isBurningSeq`, `SimpleGraph.exists_nontrivial_not_isBurningSeq`
-/

@[expose] public section

namespace SimpleGraph

/-! ### Closed Metric Balls -/

section ClosedBallFinset
variable {V W : Type*} [Fintype V]

/-- The finite closed metric ball $\Gamma_k(x) = \{y \in V \mid \mathrm{edist}_G(x, y) \le k\}$
of radius `k : ℕ` centered at `x : V` in a finite simple graph `G : SimpleGraph V`. -/
noncomputable def closedBallFinset (G : SimpleGraph V) (x : V) (k : ℕ) : Finset V := by
  classical exact Finset.univ.filter fun y ↦ G.edist x y ≤ k

/-- Explicit `Finset.filter` characterization of `SimpleGraph.closedBallFinset`. -/
theorem closedBallFinset_def (G : SimpleGraph V) (x : V) (k : ℕ) :
    G.closedBallFinset x k = Finset.univ.filter fun y ↦ G.edist x y ≤ k := by
  ext y; simp [closedBallFinset]

/-- A vertex `y` belongs to `G.closedBallFinset x k` if and only if `G.edist x y ≤ k`. -/
@[simp, grind =] theorem mem_closedBallFinset {G : SimpleGraph V} {x y : V} {k : ℕ} :
    y ∈ G.closedBallFinset x k ↔ G.edist x y ≤ k := by simp [closedBallFinset]

/-- Coercing `SimpleGraph.closedBallFinset` to `Set V` yields `{y : V | G.edist x y ≤ k}`. -/
theorem coe_closedBallFinset_eq_setOf_edist_le (G : SimpleGraph V) (x : V) (k : ℕ) :
    (G.closedBallFinset x k : Set V) = {y : V | G.edist x y ≤ k} := by ext y; simp

/-- Coercing `SimpleGraph.closedBallFinset` of radius `k` to `Set V` coincides with Mathlib's open
extended-metric ball `G.ball x (k + 1)`. -/
theorem coe_closedBallFinset_eq_ball_succ (G : SimpleGraph V) (x : V) (k : ℕ) :
    (G.closedBallFinset x k : Set V) = G.ball x (k + 1) := by
  ext y
  rw [Finset.mem_coe, mem_closedBallFinset, mem_ball, edist_comm,
    ENat.lt_add_one_iff (ENat.natCast_ne_top k)]

/-- When `y` is reachable from `x` in `G`, membership in `G.closedBallFinset x k` is equivalent to
the natural-number graph-distance bound `G.dist x y ≤ k`. -/
theorem Reachable.mem_closedBallFinset_iff {G : SimpleGraph V} {x y : V} (hr : G.Reachable x y)
    {k : ℕ} : y ∈ G.closedBallFinset x k ↔ G.dist x y ≤ k := by
  rw [mem_closedBallFinset, ← hr.coe_dist_eq_edist, Nat.cast_le]

/-- On a connected finite simple graph `G`, membership in `G.closedBallFinset x k` is equivalent to
`G.dist x y ≤ k`. -/
theorem Connected.mem_closedBallFinset_iff {G : SimpleGraph V} (hG : G.Connected) {x y : V}
    {k : ℕ} : y ∈ G.closedBallFinset x k ↔ G.dist x y ≤ k := (hG x y).mem_closedBallFinset_iff

/-- On a connected finite simple graph `G`, coercing `G.closedBallFinset x k` to `Set V` yields
`{y : V | G.dist x y ≤ k}`. -/
theorem Connected.coe_closedBallFinset_eq_setOf_dist_le {G : SimpleGraph V} (hG : G.Connected)
    (x : V) (k : ℕ) : (G.closedBallFinset x k : Set V) = {y : V | G.dist x y ≤ k} := by
  ext y; simp [hG.mem_closedBallFinset_iff]

/-- On a connected finite simple graph `G`, `G.closedBallFinset x k` equals the filter of vertices
at `SimpleGraph.dist` at most `k` from `x`. -/
theorem Connected.closedBallFinset_eq_filter_dist_le {G : SimpleGraph V} (hG : G.Connected)
    (x : V) (k : ℕ) : G.closedBallFinset x k = Finset.univ.filter fun y ↦ G.dist x y ≤ k := by
  ext y; simp [hG.mem_closedBallFinset_iff]

/-- The closed ball of radius `0` centered at `x` is the singleton `{x}`. -/
@[simp]
theorem closedBallFinset_zero (G : SimpleGraph V) (x : V) : G.closedBallFinset x 0 = {x} := by
  ext y
  simp only [mem_closedBallFinset, Nat.cast_zero, nonpos_iff_eq_zero, edist_eq_zero_iff,
    Finset.mem_singleton]
  exact eq_comm

/-- Every vertex belongs to its own closed ball of any radius `k : ℕ`. -/
theorem self_mem_closedBallFinset (G : SimpleGraph V) (x : V) (k : ℕ) :
    x ∈ G.closedBallFinset x k := by simp

/-- Every closed ball `G.closedBallFinset x k` is nonempty. -/
theorem closedBallFinset_nonempty (G : SimpleGraph V) (x : V) (k : ℕ) :
    (G.closedBallFinset x k).Nonempty := ⟨x, G.self_mem_closedBallFinset x k⟩

/-- Every closed ball has positive cardinality. -/
theorem one_le_card_closedBallFinset (G : SimpleGraph V) (x : V) (k : ℕ) :
    1 ≤ (G.closedBallFinset x k).card := Finset.one_le_card.mpr (G.closedBallFinset_nonempty x k)

/-- Closed-ball membership is symmetric in the center and target vertex. -/
theorem mem_closedBallFinset_comm {G : SimpleGraph V} {x y : V} {k : ℕ} :
    y ∈ G.closedBallFinset x k ↔ x ∈ G.closedBallFinset y k := by simp [edist_comm]

/-- The closed ball of radius `1` around `x` equals `insert x (G.neighborFinset x)`. -/
theorem closedBallFinset_one_eq_insert_neighborFinset [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) : G.closedBallFinset x 1 = insert x (G.neighborFinset x) := by
  ext y; simp [edist_le_one_iff_adj_or_eq, mem_neighborFinset, eq_comm, or_comm]

/-- `G.closedBallFinset x k` covers `V` iff every vertex has extended distance `≤ k` from `x`. -/
theorem closedBallFinset_eq_univ_iff {G : SimpleGraph V} {x : V} {k : ℕ} :
    G.closedBallFinset x k = Finset.univ ↔ ∀ y : V, G.edist x y ≤ k := by simp [Finset.ext_iff]

/-- Closed balls are monotone with respect to the radius. -/
@[gcongr] theorem closedBallFinset_mono {G : SimpleGraph V} {x : V} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    G.closedBallFinset x k₁ ⊆ G.closedBallFinset x k₂ := fun _ hy ↦
  mem_closedBallFinset.mpr ((mem_closedBallFinset.mp hy).trans (Nat.cast_le.mpr hk))

/-- Closed-ball cardinalities are monotone with respect to the radius. -/
theorem card_closedBallFinset_mono {G : SimpleGraph V} {x : V} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (G.closedBallFinset x k₁).card ≤ (G.closedBallFinset x k₂).card :=
  Finset.card_le_card (closedBallFinset_mono hk)

/-- Adding edges to a simple graph enlarges closed metric balls. -/
@[gcongr] theorem closedBallFinset_mono_graph {G G' : SimpleGraph V} {x : V} {k : ℕ} (h : G ≤ G') :
    G.closedBallFinset x k ⊆ G'.closedBallFinset x k := fun _ hy ↦
  mem_closedBallFinset.mpr ((edist_anti h).trans (mem_closedBallFinset.mp hy))

/-- On the edgeless graph `⊥`, every closed ball around `x` collapses to `{x}`. -/
@[simp]
theorem closedBallFinset_bot (x : V) (k : ℕ) : (⊥ : SimpleGraph V).closedBallFinset x k = {x} := by
  ext y; by_cases hxy : x = y
  · subst hxy; simp
  · simp [edist_bot_of_ne hxy, Ne.symm hxy]

/-- On the complete graph `⊤`, every closed ball of positive radius covers `Finset.univ`. -/
theorem closedBallFinset_top_of_pos (x : V) {k : ℕ} (hk : 0 < k) :
    (⊤ : SimpleGraph V).closedBallFinset x k = Finset.univ := by
  ext y; by_cases hxy : x = y
  · subst hxy; simp
  · simp only [mem_closedBallFinset, edist_top_of_ne hxy, Finset.mem_univ, iff_true]
    exact_mod_cast hk

section Iso
variable [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

/-- Graph isomorphisms preserve and reflect membership in closed metric balls. -/
theorem Iso.mem_closedBallFinset_iff (e : G ≃g H) {x y : V} {k : ℕ} :
    e y ∈ H.closedBallFinset (e x) k ↔ y ∈ G.closedBallFinset x k := by simp

/-- A graph isomorphism maps `G.closedBallFinset x k` onto `H.closedBallFinset (e x) k`. -/
theorem Iso.closedBallFinset_map (e : G ≃g H) (x : V) (k : ℕ) :
    (G.closedBallFinset x k).map e.toEquiv.toEmbedding = H.closedBallFinset (e x) k := by
  ext y; rw [Finset.mem_map]
  refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  · rintro ⟨z, hz, rfl⟩; exact e.mem_closedBallFinset_iff.mpr hz
  · rwa [← e.mem_closedBallFinset_iff, e.apply_symm_apply]

/-- Graph isomorphisms preserve closed-ball cardinalities. -/
@[simp] theorem Iso.card_closedBallFinset (e : G ≃g H) (x : V) (k : ℕ) :
    (H.closedBallFinset (e x) k).card = (G.closedBallFinset x k).card := by
  rw [← e.closedBallFinset_map, Finset.card_map]
end Iso
end ClosedBallFinset

/-! ### Burned Sets and Burning Sequences -/

section BurnedFinsetAndBurningSeq
variable {V W : Type*} [Fintype V]

/-- The finite set of vertices burned after `m` rounds by the fire-source sequence
`x : Fin m → V`, namely $\bigcup_{k < m} \Gamma_{m - 1 - k}(x_k)$. -/
noncomputable def burnedFinset (G : SimpleGraph V) (m : ℕ) (x : Fin m → V) : Finset V := by
  classical exact Finset.univ.biUnion fun k : Fin m ↦ G.closedBallFinset (x k) (m - 1 - k.val)

/-- Explicit `Finset.biUnion` expansion of `SimpleGraph.burnedFinset`. -/
theorem burnedFinset_def [DecidableEq V] (G : SimpleGraph V) (m : ℕ) (x : Fin m → V) :
    G.burnedFinset m x =
      Finset.univ.biUnion fun k : Fin m ↦ G.closedBallFinset (x k) (m - 1 - k.val) := by
  ext y; simp [burnedFinset]

/-- A vertex `y` belongs to `G.burnedFinset m x` if and only if some round `k : Fin m` satisfies
`G.edist (x k) y ≤ (m - 1 - k.val : ℕ)`. -/
@[simp, grind =] theorem mem_burnedFinset {G : SimpleGraph V} {m : ℕ} {x : Fin m → V} {y : V} :
    y ∈ G.burnedFinset m x ↔ ∃ k : Fin m, G.edist (x k) y ≤ (m - 1 - k.val : ℕ) := by
  simp [burnedFinset]

/-- A vertex `y` belongs to `G.burnedFinset m x` if and only if `y` lies in the closed ball
`G.closedBallFinset (x k) (m - 1 - k.val)` for some round `k : Fin m`. -/
theorem mem_burnedFinset_iff_exists_mem_closedBallFinset {G : SimpleGraph V} {m : ℕ}
    {x : Fin m → V} {y : V} :
    y ∈ G.burnedFinset m x ↔ ∃ k : Fin m, y ∈ G.closedBallFinset (x k) (m - 1 - k.val) := by simp

/-- On a connected finite simple graph `G`, `y ∈ G.burnedFinset m x` holds if and only if
`G.dist (x k) y ≤ m - 1 - k.val` for some round `k : Fin m`. -/
theorem Connected.mem_burnedFinset_iff {G : SimpleGraph V} (hG : G.Connected) {m : ℕ}
    {x : Fin m → V} {y : V} :
    y ∈ G.burnedFinset m x ↔ ∃ k : Fin m, G.dist (x k) y ≤ m - 1 - k.val := by
  simp_rw [mem_burnedFinset_iff_exists_mem_closedBallFinset, hG.mem_closedBallFinset_iff]

/-- Zero rounds of burning burn no vertices. -/
@[simp] theorem burnedFinset_zero (G : SimpleGraph V) (x : Fin 0 → V) : G.burnedFinset 0 x = ∅ := by
  ext y; simp

/-- After a single round (`m = 1`), the burned set is the singleton `{x 0}`. -/
theorem burnedFinset_one (G : SimpleGraph V) (x : Fin 1 → V) : G.burnedFinset 1 x = {x 0} := by
  ext y; simp only [mem_burnedFinset, Finset.mem_singleton]
  refine ⟨?_, fun hy ↦ ⟨0, by simp [hy]⟩⟩
  rintro ⟨k, hk⟩; rw [Fin.eq_zero k] at hk
  simp only [Fin.val_zero, Nat.sub_self, Nat.cast_zero, nonpos_iff_eq_zero, edist_eq_zero_iff] at hk
  exact hk.symm

/-- For `m = b + 1`, `G.burnedFinset (b + 1) x` is the `Finset.biUnion` of the closed balls
`G.closedBallFinset (x k) (b - k.val)` over `k : Fin (b + 1)`. -/
theorem burnedFinset_succ_eq_biUnion [DecidableEq V] (G : SimpleGraph V) (b : ℕ)
    (x : Fin (b + 1) → V) :
    G.burnedFinset (b + 1) x =
      Finset.univ.biUnion fun k : Fin (b + 1) ↦ G.closedBallFinset (x k) (b - k.val) := by
  rw [burnedFinset_def]; rfl

/-- Coercing `G.burnedFinset m x` to `Set V` gives the indexed union of closed balls. -/
theorem coe_burnedFinset (G : SimpleGraph V) (m : ℕ) (x : Fin m → V) :
    (G.burnedFinset m x : Set V) =
      ⋃ k : Fin m, (G.closedBallFinset (x k) (m - 1 - k.val) : Set V) := by ext y; simp

/-- Coercing `G.burnedFinset (b + 1) x` to `Set V` gives $\bigcup_{k = 0}^b \Gamma_{b - k}(x_k)$. -/
theorem coe_burnedFinset_succ (G : SimpleGraph V) (b : ℕ) (x : Fin (b + 1) → V) :
    (G.burnedFinset (b + 1) x : Set V) =
      ⋃ k : Fin (b + 1), (G.closedBallFinset (x k) (b - k.val) : Set V) := by ext y; simp

/-- Every chosen fire center `x k` belongs to `G.burnedFinset m x`. -/
theorem center_mem_burnedFinset (G : SimpleGraph V) {m : ℕ} (x : Fin m → V) (k : Fin m) :
    x k ∈ G.burnedFinset m x := mem_burnedFinset.mpr ⟨k, by simp⟩

/-- Each round ball `G.closedBallFinset (x k) (m - 1 - k.val)` lies in `G.burnedFinset m x`. -/
theorem closedBallFinset_subset_burnedFinset (G : SimpleGraph V) {m : ℕ} (x : Fin m → V)
    (k : Fin m) : G.closedBallFinset (x k) (m - 1 - k.val) ⊆ G.burnedFinset m x :=
  fun _ hy ↦ mem_burnedFinset_iff_exists_mem_closedBallFinset.mpr ⟨k, hy⟩

/-- Adding edges to a simple graph enlarges the burned vertex set of any sequence. -/
@[gcongr]
theorem burnedFinset_mono_graph {G G' : SimpleGraph V} {m : ℕ} {x : Fin m → V} (h : G ≤ G') :
    G.burnedFinset m x ⊆ G'.burnedFinset m x := fun _ hy ↦
  let ⟨k, hk⟩ := mem_burnedFinset.mp hy
  mem_burnedFinset.mpr ⟨k, (edist_anti h).trans hk⟩

/-- Subadditivity bound on `(G.burnedFinset m x).card` by the sum of closed-ball cardinalities. -/
theorem card_burnedFinset_le_sum (G : SimpleGraph V) (m : ℕ) (x : Fin m → V) :
    (G.burnedFinset m x).card ≤ ∑ k : Fin m, (G.closedBallFinset (x k) (m - 1 - k.val)).card := by
  classical rw [burnedFinset_def]; exact Finset.card_biUnion_le

/-- Successor-length subadditivity bound on `(G.burnedFinset (b + 1) x).card`. -/
theorem card_burnedFinset_succ_le_sum (G : SimpleGraph V) (b : ℕ) (x : Fin (b + 1) → V) :
    (G.burnedFinset (b + 1) x).card ≤
      ∑ k : Fin (b + 1), (G.closedBallFinset (x k) (b - k.val)).card :=
  G.card_burnedFinset_le_sum (b + 1) x

/-- A sequence `x : Fin m → V` is a burning sequence of length `m` for `G` if its burned vertex set
after `m` rounds equals `Finset.univ`. -/
def IsBurningSeq (G : SimpleGraph V) (m : ℕ) (x : Fin m → V) : Prop :=
  G.burnedFinset m x = Finset.univ

/-- Definitional expansion of `SimpleGraph.IsBurningSeq`. -/
theorem isBurningSeq_def (G : SimpleGraph V) (m : ℕ) (x : Fin m → V) :
    G.IsBurningSeq m x = (G.burnedFinset m x = Finset.univ) := rfl

/-- A sequence `x : Fin m → V` is a burning sequence for `G` if and only if every vertex of `V`
belongs to `G.burnedFinset m x`. -/
theorem isBurningSeq_iff_forall_mem {G : SimpleGraph V} {m : ℕ} {x : Fin m → V} :
    G.IsBurningSeq m x ↔ ∀ y : V, y ∈ G.burnedFinset m x := by simp [IsBurningSeq, Finset.ext_iff]

/-- Extended-distance characterization of `SimpleGraph.IsBurningSeq`: `x : Fin m → V` burns `G`
if and only if every `y : V` satisfies `G.edist (x k) y ≤ (m - 1 - k.val : ℕ)` for some
`k : Fin m`. -/
@[simp, grind =] theorem isBurningSeq_iff {G : SimpleGraph V} {m : ℕ} {x : Fin m → V} :
    G.IsBurningSeq m x ↔ ∀ y : V, ∃ k : Fin m, G.edist (x k) y ≤ (m - 1 - k.val : ℕ) := by
  simp [isBurningSeq_iff_forall_mem]

/-- On a connected finite simple graph `G`, `x : Fin m → V` is a burning sequence iff every
`y : V` lies within `SimpleGraph.dist` at most `m - 1 - k.val` of some `x k`. -/
theorem Connected.isBurningSeq_iff {G : SimpleGraph V} (hG : G.Connected) {m : ℕ} {x : Fin m → V} :
    G.IsBurningSeq m x ↔ ∀ y : V, ∃ k : Fin m, G.dist (x k) y ≤ m - 1 - k.val := by
  simp_rw [isBurningSeq_iff_forall_mem, hG.mem_burnedFinset_iff]

/-- A sequence of length `0` burns `G` if and only if `V` is empty. -/
theorem isBurningSeq_zero_iff {G : SimpleGraph V} {x : Fin 0 → V} :
    G.IsBurningSeq 0 x ↔ IsEmpty V := by simp [isEmpty_iff]

/-- A sequence of length `1` burns `G` if and only if every vertex of `V` equals `x 0`. -/
theorem isBurningSeq_one_iff {G : SimpleGraph V} {x : Fin 1 → V} :
    G.IsBurningSeq 1 x ↔ ∀ y : V, y = x 0 := by
  rw [IsBurningSeq, burnedFinset_one, Finset.ext_iff]; simp

/-- For `m = b + 1`, `x : Fin (b + 1) → V` burns `G` iff every `y : V` satisfies
`G.edist (x k) y ≤ b - k.val` for some `k : Fin (b + 1)`. -/
theorem isBurningSeq_succ_iff {G : SimpleGraph V} {b : ℕ} {x : Fin (b + 1) → V} :
    G.IsBurningSeq (b + 1) x ↔ ∀ y : V, ∃ k : Fin (b + 1), G.edist (x k) y ≤ (b - k.val : ℕ) :=
  isBurningSeq_iff

/-- On a connected finite simple graph `G`, `x : Fin (b + 1) → V` burns `G` iff every `y : V`
satisfies `G.dist (x k) y ≤ b - k.val` for some `k : Fin (b + 1)`. -/
theorem Connected.isBurningSeq_succ_iff {G : SimpleGraph V} (hG : G.Connected) {b : ℕ}
    {x : Fin (b + 1) → V} :
    G.IsBurningSeq (b + 1) x ↔ ∀ y : V, ∃ k : Fin (b + 1), G.dist (x k) y ≤ b - k.val :=
  hG.isBurningSeq_iff

/-- Set-union characterization of burning sequences of length `b + 1`: `G.IsBurningSeq (b + 1) x`
holds if and only if $\bigcup_{k = 0}^b \Gamma_{b - k}(x_k) = V$. -/
theorem isBurningSeq_succ_iff_iUnion_eq_univ {G : SimpleGraph V} {b : ℕ} {x : Fin (b + 1) → V} :
    G.IsBurningSeq (b + 1) x ↔
      (⋃ k : Fin (b + 1), (G.closedBallFinset (x k) (b - k.val) : Set V)) = Set.univ := by
  rw [IsBurningSeq, ← Finset.coe_inj, Finset.coe_univ, coe_burnedFinset_succ]

/-- `Finset.biUnion` characterization of burning sequences of length `b + 1`. -/
theorem isBurningSeq_succ_iff_biUnion_univ_eq_univ [DecidableEq V] {G : SimpleGraph V} {b : ℕ}
    {x : Fin (b + 1) → V} :
    G.IsBurningSeq (b + 1) x ↔
      Finset.univ.biUnion (fun k : Fin (b + 1) ↦ G.closedBallFinset (x k) (b - k.val)) =
        Finset.univ := by rw [IsBurningSeq, burnedFinset_succ_eq_biUnion]

/-- Natural-range `Finset.biUnion` characterization of burning sequences indexed by `f : ℕ → V`. -/
theorem isBurningSeq_succ_iff_biUnion_range_eq_univ [DecidableEq V] {G : SimpleGraph V} {b : ℕ}
    {f : ℕ → V} :
    G.IsBurningSeq (b + 1) (fun k : Fin (b + 1) ↦ f k.val) ↔
      (Finset.range (b + 1)).biUnion (fun k ↦ G.closedBallFinset (f k) (b - k)) = Finset.univ := by
  rw [isBurningSeq_succ_iff_biUnion_univ_eq_univ, Finset.ext_iff, Finset.ext_iff]
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_range, true_and, iff_true]
  exact ⟨fun h y ↦ let ⟨k, hk⟩ := h y; ⟨k.val, k.isLt, hk⟩,
    fun h y ↦ let ⟨k, hk_lt, hk⟩ := h y; ⟨⟨k, hk_lt⟩, hk⟩⟩

/-- If the first `r ≤ b + 1` centers of `f : ℕ → V` already cover `Finset.univ` with balls of
radii `b - k`, then `fun k : Fin (b + 1) ↦ f k.val` is a burning sequence of length `b + 1`. -/
theorem isBurningSeq_succ_of_biUnion_range_eq_univ [DecidableEq V] {G : SimpleGraph V} {r b : ℕ}
    (hr : r ≤ b + 1) {f : ℕ → V}
    (hcov : (Finset.range r).biUnion (fun k ↦ G.closedBallFinset (f k) (b - k)) = Finset.univ) :
    G.IsBurningSeq (b + 1) (fun k : Fin (b + 1) ↦ f k.val) := by
  rw [isBurningSeq_succ_iff_biUnion_range_eq_univ, ← Finset.univ_subset_iff, ← hcov]
  intro y hy; simp only [Finset.mem_biUnion, Finset.mem_range] at hy ⊢
  obtain ⟨k, hk_lt, hk⟩ := hy; exact ⟨k, hk_lt.trans_le hr, hk⟩

/-- Spanning supergraphs preserve burning sequences of the same length. -/
theorem IsBurningSeq.mono_graph {G G' : SimpleGraph V} {m : ℕ} {x : Fin m → V} (h : G ≤ G')
    (hx : G.IsBurningSeq m x) : G'.IsBurningSeq m x := by
  rw [IsBurningSeq, ← Finset.univ_subset_iff, ← hx]; exact burnedFinset_mono_graph h

/-- Padding a burning sequence of length `m` to any length `m' ≥ m` whenever `Nonempty V` or
`m = m'`. (When `IsEmpty V` and `0 = m < m'`, `Fin m' → V` is uninhabited.) -/
theorem IsBurningSeq.exists_of_le_of_nonempty_or_eq {G : SimpleGraph V} {m m' : ℕ}
    {x : Fin m → V} (hx : G.IsBurningSeq m x) (hm : m ≤ m') (hne : Nonempty V ∨ m = m') :
    ∃ x' : Fin m' → V, G.IsBurningSeq m' x' := by
  rcases hne with ⟨⟨v₀⟩⟩ | rfl
  · refine ⟨fun j ↦ if hj : j.val < m then x ⟨j.val, hj⟩ else v₀, isBurningSeq_iff.mpr fun y ↦ ?_⟩
    obtain ⟨k, hk⟩ := isBurningSeq_iff.mp hx y
    refine ⟨⟨k.val, k.isLt.trans_le hm⟩, ?_⟩
    simp only [k.isLt, ↓reduceDIte]
    exact hk.trans (Nat.cast_le.mpr (by omega))
  · exact ⟨x, hx⟩

/-- On `[Nonempty V]`, any burning sequence of length `m` extends to any length `m' ≥ m`. -/
theorem IsBurningSeq.exists_of_le [Nonempty V] {G : SimpleGraph V} {m m' : ℕ} {x : Fin m → V}
    (hx : G.IsBurningSeq m x) (hm : m ≤ m') : ∃ x' : Fin m' → V, G.IsBurningSeq m' x' :=
  hx.exists_of_le_of_nonempty_or_eq hm (.inl ‹Nonempty V›)

section Iso
variable [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

/-- Graph isomorphisms transport burned vertex sets via `Finset.map`. -/
theorem Iso.burnedFinset_map (e : G ≃g H) (m : ℕ) (x : Fin m → V) :
    (G.burnedFinset m x).map e.toEquiv.toEmbedding = H.burnedFinset m (e ∘ x) := by
  ext y; rw [Finset.mem_map]
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨k, hk⟩ := mem_burnedFinset.mp hz
    exact mem_burnedFinset.mpr ⟨k, by simpa using hk⟩
  · obtain ⟨k, hk⟩ := mem_burnedFinset.mp hy
    refine ⟨e.symm y, mem_burnedFinset.mpr ⟨k, ?_⟩, e.apply_symm_apply y⟩
    calc
      G.edist (x k) (e.symm y) = H.edist (e (x k)) (e (e.symm y)) := (e.edist_eq _ _).symm
      _ = H.edist ((e ∘ x) k) y := by simp
      _ ≤ (m - 1 - k.val : ℕ) := hk

/-- Graph isomorphisms preserve cardinalities of burned vertex sets. -/
@[simp] theorem Iso.card_burnedFinset (e : G ≃g H) (m : ℕ) (x : Fin m → V) :
    (H.burnedFinset m (e ∘ x)).card = (G.burnedFinset m x).card := by
  rw [← e.burnedFinset_map, Finset.card_map]

/-- Graph isomorphisms preserve burning sequences under composition of centers. -/
theorem Iso.isBurningSeq_iff (e : G ≃g H) {m : ℕ} {x : Fin m → V} :
    H.IsBurningSeq m (e ∘ x) ↔ G.IsBurningSeq m x := by
  simp only [SimpleGraph.isBurningSeq_iff]
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨k, hk⟩ := h (e y); exact ⟨k, by simpa using hk⟩
  · obtain ⟨k, hk⟩ := h (e.symm y)
    exact ⟨k, by simpa [e.apply_symm_apply] using (e.edist_eq (x k) (e.symm y)).trans_le hk⟩
end Iso
end BurnedFinsetAndBurningSeq

/-! ### Burning Number and Ball-Volume Lower Bounds -/

section BurningNumber
variable {V W : Type*} [Fintype V]

/-- The burning number $\beta(G)$ of a finite simple graph `G : SimpleGraph V`, defined as the
least natural number `m` admitting a burning sequence `x : Fin m → V`. -/
noncomputable def burningNumber (G : SimpleGraph V) : ℕ :=
  sInf {m : ℕ | ∃ x : Fin m → V, G.IsBurningSeq m x}

/-- Definitional expansion of `SimpleGraph.burningNumber`. -/
theorem burningNumber_def (G : SimpleGraph V) :
    G.burningNumber = sInf {m : ℕ | ∃ x : Fin m → V, G.IsBurningSeq m x} := rfl

/-- Enumerating all `Fintype.card V` vertices produces a burning sequence of length
`Fintype.card V` on any finite simple graph `G` (guarding `sInf` nonemptiness). -/
theorem exists_isBurningSeq_card (G : SimpleGraph V) :
    ∃ x : Fin (Fintype.card V) → V, G.IsBurningSeq (Fintype.card V) x := by
  let e := (Fintype.equivFin V).symm
  exact ⟨e, isBurningSeq_iff.mpr fun y ↦ ⟨e.symm y, by simp [e]⟩⟩

/-- Every finite simple graph `G` admits an optimal burning sequence of length `G.burningNumber`. -/
theorem exists_isBurningSeq_burningNumber (G : SimpleGraph V) :
    ∃ x : Fin G.burningNumber → V, G.IsBurningSeq G.burningNumber x :=
  show G.burningNumber ∈ {m : ℕ | ∃ x : Fin m → V, G.IsBurningSeq m x} from
    Nat.sInf_mem ⟨Fintype.card V, G.exists_isBurningSeq_card⟩

/-- Any burning sequence of length `m` yields the upper bound `G.burningNumber ≤ m`. -/
theorem burningNumber_le_of_isBurningSeq {G : SimpleGraph V} {m : ℕ} {x : Fin m → V}
    (hx : G.IsBurningSeq m x) : G.burningNumber ≤ m := Nat.sInf_le ⟨x, hx⟩

/-- `G.burningNumber` is the least natural number `m` admitting a burning sequence of length `m`. -/
theorem isLeast_burningNumber (G : SimpleGraph V) :
    IsLeast {m : ℕ | ∃ x : Fin m → V, G.IsBurningSeq m x} G.burningNumber :=
  ⟨G.exists_isBurningSeq_burningNumber, fun _ ⟨_, hx⟩ ↦ G.burningNumber_le_of_isBurningSeq hx⟩

/-- No sequence of length strictly less than `G.burningNumber` burns `G`. -/
theorem not_isBurningSeq_of_lt_burningNumber {G : SimpleGraph V} {m : ℕ}
    (hm : m < G.burningNumber) (x : Fin m → V) : ¬ G.IsBurningSeq m x :=
  fun hx ↦ hm.not_ge (G.burningNumber_le_of_isBurningSeq hx)

/-- Unconditional lower-bound characterization: `m ≤ G.burningNumber` holds iff no shorter
sequence `m' < m` burns `G`. -/
theorem le_burningNumber_iff {G : SimpleGraph V} {m : ℕ} :
    m ≤ G.burningNumber ↔ ∀ m' < m, ∀ x : Fin m' → V, ¬ G.IsBurningSeq m' x := by
  refine ⟨fun hm m' hm' x ↦ not_isBurningSeq_of_lt_burningNumber (hm'.trans_le hm) x, fun h ↦ ?_⟩
  by_contra! hlt
  obtain ⟨x, hx⟩ := G.exists_isBurningSeq_burningNumber
  exact h G.burningNumber hlt x hx

/-- Unconditional upper-bound characterization: `G.burningNumber ≤ m` holds iff some length
`m' ≤ m` admits a burning sequence. -/
theorem burningNumber_le_iff_exists_le {G : SimpleGraph V} {m : ℕ} :
    G.burningNumber ≤ m ↔ ∃ m' ≤ m, ∃ x : Fin m' → V, G.IsBurningSeq m' x :=
  ⟨fun hm ↦ ⟨G.burningNumber, hm, G.exists_isBurningSeq_burningNumber⟩,
    fun ⟨_, hm', _, hx⟩ ↦ (G.burningNumber_le_of_isBurningSeq hx).trans hm'⟩

/-- On a nonempty finite vertex type `V`, `G.burningNumber ≤ m` holds iff `G` admits a burning
sequence of exact length `m`. -/
theorem burningNumber_le_iff [Nonempty V] {G : SimpleGraph V} {m : ℕ} :
    G.burningNumber ≤ m ↔ ∃ x : Fin m → V, G.IsBurningSeq m x := by
  refine ⟨fun hm ↦ ?_, fun ⟨_, hx⟩ ↦ G.burningNumber_le_of_isBurningSeq hx⟩
  obtain ⟨x, hx⟩ := G.exists_isBurningSeq_burningNumber
  exact hx.exists_of_le hm

/-- On a nonempty finite vertex type `V`, `m < G.burningNumber` holds iff no sequence of length
`m` burns `G`. -/
theorem lt_burningNumber_iff [Nonempty V] {G : SimpleGraph V} {m : ℕ} :
    m < G.burningNumber ↔ ∀ x : Fin m → V, ¬ G.IsBurningSeq m x := by
  rw [← not_le, burningNumber_le_iff, not_exists]

/-- The burning number of any finite simple graph is at most `Fintype.card V`. -/
theorem burningNumber_le_card (G : SimpleGraph V) : G.burningNumber ≤ Fintype.card V :=
  let ⟨_, hx⟩ := G.exists_isBurningSeq_card
  G.burningNumber_le_of_isBurningSeq hx

/-- If every vertex lies within extended distance `b` of `x`, then `G.burningNumber ≤ b + 1`. -/
theorem burningNumber_le_succ_of_forall_edist_le {G : SimpleGraph V} {x : V} {b : ℕ}
    (h : ∀ y : V, G.edist x y ≤ b) : G.burningNumber ≤ b + 1 :=
  G.burningNumber_le_of_isBurningSeq (x := fun _ ↦ x)
    (isBurningSeq_succ_iff.mpr fun y ↦ ⟨0, by simpa using h y⟩)

/-- The burning number of `G` equals `0` if and only if `V` is empty. -/
@[simp]
theorem burningNumber_eq_zero_iff {G : SimpleGraph V} : G.burningNumber = 0 ↔ IsEmpty V := by
  refine ⟨fun h0 ↦ ?_, fun _ ↦ ?_⟩
  · have hmem := G.exists_isBurningSeq_burningNumber
    rw [h0] at hmem; obtain ⟨_, hx⟩ := hmem
    exact isBurningSeq_zero_iff.mp hx
  · exact Nat.eq_zero_of_le_zero (G.burningNumber_le_card.trans Fintype.card_eq_zero.le)

/-- On an empty vertex type, the burning number of `G` is `0`. -/
theorem burningNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : G.burningNumber = 0 :=
  burningNumber_eq_zero_iff.mpr ‹IsEmpty V›

/-- Every finite simple graph on a nonempty vertex type has positive burning number. -/
theorem burningNumber_pos [Nonempty V] (G : SimpleGraph V) : 0 < G.burningNumber :=
  Nat.pos_of_ne_zero (burningNumber_eq_zero_iff.not.mpr (not_isEmpty_of_nonempty V))

/-- Every finite simple graph on a nonempty vertex type has burning number at least `1`. -/
theorem one_le_burningNumber [Nonempty V] (G : SimpleGraph V) : 1 ≤ G.burningNumber :=
  G.burningNumber_pos

/-- On a nonempty finite simple graph `G`, `G.burningNumber` is the least length `b + 1` over all
sequences `x : Fin (b + 1) → V` whose closed balls cover `Set.univ`. -/
theorem isLeast_burningNumber_iUnion [Nonempty V] (G : SimpleGraph V) : IsLeast
      {m : ℕ | ∃ (b : ℕ) (x : Fin (b + 1) → V),
        m = b + 1 ∧
          (⋃ k : Fin (b + 1), (G.closedBallFinset (x k) (b - k.val) : Set V)) = Set.univ}
      G.burningNumber := by
  refine ⟨?_, fun _ ⟨_, _, hmb, hcov⟩ ↦ ?_⟩
  · obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero G.burningNumber_pos.ne'
    have hmem := G.exists_isBurningSeq_burningNumber
    rw [hb] at hmem; obtain ⟨x, hx⟩ := hmem
    exact ⟨b, x, hb, isBurningSeq_succ_iff_iUnion_eq_univ.mp hx⟩
  · subst hmb
    exact G.burningNumber_le_of_isBurningSeq (isBurningSeq_succ_iff_iUnion_eq_univ.mpr hcov)

/-- On a nonempty finite simple graph `G` with `[DecidableEq V]`, `G.burningNumber` is the least
length `b + 1` over all sequences `x : Fin (b + 1) → V` whose closed balls have `Finset.biUnion`
equal to `Finset.univ`. -/
theorem isLeast_burningNumber_biUnion [DecidableEq V] [Nonempty V] (G : SimpleGraph V) : IsLeast
      {m : ℕ | ∃ (b : ℕ) (x : Fin (b + 1) → V),
        m = b + 1 ∧
          Finset.univ.biUnion (fun k : Fin (b + 1) ↦ G.closedBallFinset (x k) (b - k.val)) =
            Finset.univ}
      G.burningNumber := by
  refine ⟨?_, fun _ ⟨_, _, hmb, hcov⟩ ↦ ?_⟩
  · obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero G.burningNumber_pos.ne'
    have hmem := G.exists_isBurningSeq_burningNumber
    rw [hb] at hmem; obtain ⟨x, hx⟩ := hmem
    exact ⟨b, x, hb, isBurningSeq_succ_iff_biUnion_univ_eq_univ.mp hx⟩
  · subst hmb
    exact G.burningNumber_le_of_isBurningSeq (isBurningSeq_succ_iff_biUnion_univ_eq_univ.mpr hcov)

/-- The burning number of `G` equals `1` if and only if `V` has exactly one vertex
(`Nonempty V ∧ Subsingleton V`). -/
theorem burningNumber_eq_one_iff {G : SimpleGraph V} :
    G.burningNumber = 1 ↔ Nonempty V ∧ Subsingleton V := by
  refine ⟨fun h1 ↦ ?_, fun ⟨_, hsub⟩ ↦ ?_⟩
  · have hmem := G.exists_isBurningSeq_burningNumber
    rw [h1] at hmem; obtain ⟨x, hx⟩ := hmem
    have hall := isBurningSeq_one_iff.mp hx
    exact ⟨⟨x 0⟩, ⟨fun a b ↦ (hall a).trans (hall b).symm⟩⟩
  · exact le_antisymm
      (G.burningNumber_le_card.trans (Fintype.card_le_one_iff_subsingleton.mpr hsub))
      G.one_le_burningNumber

/-- The burning number of `G` equals `1` if and only if `Fintype.card V = 1`. -/
theorem burningNumber_eq_one_iff_card_eq_one {G : SimpleGraph V} :
    G.burningNumber = 1 ↔ Fintype.card V = 1 := by
  rw [burningNumber_eq_one_iff, Fintype.card_eq_one_iff_nonempty_unique]
  exact ⟨fun ⟨⟨v⟩, hsub⟩ ↦ ⟨⟨⟨v⟩, fun y ↦ hsub.elim y v⟩⟩,
    fun ⟨⟨⟨v⟩, hv⟩⟩ ↦ ⟨⟨v⟩, ⟨fun a b ↦ (hv a).trans (hv b).symm⟩⟩⟩

/-- Every finite simple graph on a `[Nontrivial V]` vertex type has burning number at least `2`. -/
theorem two_le_burningNumber [Nontrivial V] (G : SimpleGraph V) : 2 ≤ G.burningNumber := by
  have h0 : G.burningNumber ≠ 0 := G.burningNumber_pos.ne'
  have h1 : G.burningNumber ≠ 1 := fun h ↦ not_subsingleton V (burningNumber_eq_one_iff.mp h).2
  omega

/-- Adding edges to a finite simple graph cannot increase its burning number. -/
@[gcongr] theorem burningNumber_anti {G G' : SimpleGraph V} (h : G ≤ G') :
    G'.burningNumber ≤ G.burningNumber := let ⟨_, hx⟩ := G.exists_isBurningSeq_burningNumber
  G'.burningNumber_le_of_isBurningSeq (hx.mono_graph h)

section Iso
variable [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

-- `@[simp]` omitted on `Iso.burningNumber_eq` because `e : G ≃g H` does not occur on the LHS
-- (`simpNF`).
/-- Graph isomorphisms preserve the burning number. -/
theorem Iso.burningNumber_eq (e : G ≃g H) : G.burningNumber = H.burningNumber := by
  refine le_antisymm ?_ ?_
  · obtain ⟨y, hy⟩ := H.exists_isBurningSeq_burningNumber
    exact G.burningNumber_le_of_isBurningSeq (e.symm.isBurningSeq_iff.mpr hy)
  · obtain ⟨x, hx⟩ := G.exists_isBurningSeq_burningNumber
    exact H.burningNumber_le_of_isBurningSeq (e.isBurningSeq_iff.mpr hx)

/-- Pulling a finite simple graph back along a vertex equivalence preserves `burningNumber`. -/
@[simp] theorem burningNumber_comap_equiv (f : V ≃ W) (H : SimpleGraph W) :
    (H.comap f).burningNumber = H.burningNumber :=
  Iso.burningNumber_eq { toEquiv := f, map_rel_iff' := Iff.rfl }

/-- Pushing a finite simple graph forward along a vertex equivalence preserves `burningNumber`. -/
theorem burningNumber_map_equiv (f : V ≃ W) (G : SimpleGraph V) :
    (G.map f.toEmbedding).burningNumber = G.burningNumber := (Iso.map f G).symm.burningNumber_eq
end Iso

/-! #### Ball-Volume Lower Bounds and Square-Root Ceiling Bridges -/

/-- If every radius-`b` closed ball in `G` has cardinality at most `C`, then any sequence of
length `b + 1` burns at most `(b + 1) * C` vertices. -/
theorem card_burnedFinset_succ_le_mul_of_forall_card_closedBallFinset_le
    {G : SimpleGraph V} {b C : ℕ}
    (hball : ∀ v : V, (G.closedBallFinset v b).card ≤ C) (x : Fin (b + 1) → V) :
    (G.burnedFinset (b + 1) x).card ≤ (b + 1) * C := by
  calc
    (G.burnedFinset (b + 1) x).card
      ≤ ∑ k : Fin (b + 1), (G.closedBallFinset (x k) (b - k.val)).card :=
        G.card_burnedFinset_succ_le_sum b x
    _ ≤ ∑ k : Fin (b + 1), (G.closedBallFinset (x k) b).card :=
        Finset.sum_le_sum fun k _ ↦ card_closedBallFinset_mono (Nat.sub_le b k.val)
    _ ≤ ∑ _k : Fin (b + 1), C := Finset.sum_le_sum fun k _ ↦ hball (x k)
    _ = (b + 1) * C := by simp

/-- If `(b + 1) * (G.closedBallFinset v b).card < Fintype.card V` for every vertex `v : V`, then
every sequence of length `b + 1` leaves at least one vertex unburned. -/
theorem card_burnedFinset_succ_lt_card_of_forall_mul_card_closedBallFinset_lt
    {G : SimpleGraph V} {b : ℕ}
    (hball : ∀ v : V, (b + 1) * (G.closedBallFinset v b).card < Fintype.card V)
    (x : Fin (b + 1) → V) :
    (G.burnedFinset (b + 1) x).card < Fintype.card V := by
  have hmul : (b + 1) * (G.burnedFinset (b + 1) x).card < (b + 1) * Fintype.card V := by
    calc
      (b + 1) * (G.burnedFinset (b + 1) x).card
        ≤ (b + 1) * ∑ k : Fin (b + 1), (G.closedBallFinset (x k) (b - k.val)).card :=
          Nat.mul_le_mul_left (b + 1) (G.card_burnedFinset_succ_le_sum b x)
      _ ≤ (b + 1) * ∑ k : Fin (b + 1), (G.closedBallFinset (x k) b).card :=
          Nat.mul_le_mul_left (b + 1)
            (Finset.sum_le_sum fun k _ ↦ card_closedBallFinset_mono (Nat.sub_le b k.val))
      _ = ∑ k : Fin (b + 1), (b + 1) * (G.closedBallFinset (x k) b).card := Finset.mul_sum _ _ _
      _ < ∑ _k : Fin (b + 1), Fintype.card V :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hball (x k)
      _ = (b + 1) * Fintype.card V := by simp
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Uniform ball-volume lower bound: on a nonempty finite simple graph `G`, if
`(b + 1) * (G.closedBallFinset v b).card < Fintype.card V` for every `v : V`, then
`b + 1 < G.burningNumber`. -/
theorem lt_burningNumber_of_forall_mul_card_closedBallFinset_lt [Nonempty V]
    {G : SimpleGraph V} {b : ℕ}
    (hball : ∀ v : V, (b + 1) * (G.closedBallFinset v b).card < Fintype.card V) :
    b + 1 < G.burningNumber := by
  rw [lt_burningNumber_iff]; intro x hx
  have hlt := card_burnedFinset_succ_lt_card_of_forall_mul_card_closedBallFinset_lt hball x
  rw [hx, Finset.card_univ] at hlt; exact lt_irrefl _ hlt

/-- Ball-regular volume lower bound: if every radius-`b` closed ball in `G` has the same
cardinality as `G.closedBallFinset v₀ b` and
`(b + 1) * (G.closedBallFinset v₀ b).card < Fintype.card V`, then `b + 1 < G.burningNumber`. -/
theorem lt_burningNumber_of_mul_card_closedBallFinset_lt {G : SimpleGraph V} {v₀ : V} {b : ℕ}
    (hreg : ∀ v : V, (G.closedBallFinset v b).card = (G.closedBallFinset v₀ b).card)
    (hlt : (b + 1) * (G.closedBallFinset v₀ b).card < Fintype.card V) :
    b + 1 < G.burningNumber := by
  have : Nonempty V := ⟨v₀⟩
  exact lt_burningNumber_of_forall_mul_card_closedBallFinset_lt fun v ↦ hreg v ▸ hlt

private lemma ceil_sqrt_natCast_le_iff {n k : ℕ} : ⌈Real.sqrt (n : ℝ)⌉₊ ≤ k ↔ n ≤ k ^ 2 := by
  rw [Nat.ceil_le, Real.sqrt_le_iff]
  simp only [Nat.cast_nonneg, true_and]
  exact_mod_cast Iff.rfl

private lemma lt_ceil_sqrt_natCast_iff {n k : ℕ} : k < ⌈Real.sqrt (n : ℝ)⌉₊ ↔ k ^ 2 < n := by
  rw [← not_le, ceil_sqrt_natCast_le_iff, not_le]

/-- `⌈Real.sqrt (Fintype.card V : ℝ)⌉₊ ≤ G.burningNumber` holds if and only if
`Fintype.card V ≤ G.burningNumber ^ 2`. -/
theorem ceil_sqrt_card_le_burningNumber_iff {G : SimpleGraph V} :
    ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊ ≤ G.burningNumber ↔
      Fintype.card V ≤ G.burningNumber ^ 2 := ceil_sqrt_natCast_le_iff

/-- `G.burningNumber < ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊` holds if and only if
`G.burningNumber ^ 2 < Fintype.card V`. -/
theorem burningNumber_lt_ceil_sqrt_card_iff {G : SimpleGraph V} :
    G.burningNumber < ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊ ↔
      G.burningNumber ^ 2 < Fintype.card V := lt_ceil_sqrt_natCast_iff
end BurningNumber

/-! ### Exact Evaluations (`⊥`, `⊤`, `pathGraph`) and `[Nontrivial]` Witnesses -/

section ExtremalAndPathGraphs
section BotAndTop
variable {V : Type*} [Fintype V]

/-- On the edgeless graph `⊥`, no fire spreads beyond its initial source, so the burning number
equals `Fintype.card V`. -/
@[simp] theorem burningNumber_bot : (⊥ : SimpleGraph V).burningNumber = Fintype.card V := by
  refine le_antisymm (burningNumber_le_card _) ?_
  obtain ⟨x, hx⟩ := (⊥ : SimpleGraph V).exists_isBurningSeq_burningNumber
  have hcard : Fintype.card V = ((⊥ : SimpleGraph V).burnedFinset _ x).card := by
    rw [hx, Finset.card_univ]
  calc
    Fintype.card V = ((⊥ : SimpleGraph V).burnedFinset _ x).card := hcard
    _ ≤ ∑ k : Fin (⊥ : SimpleGraph V).burningNumber,
          ((⊥ : SimpleGraph V).closedBallFinset (x k) (_ - 1 - k.val)).card :=
        card_burnedFinset_le_sum _ _ x
    _ = (⊥ : SimpleGraph V).burningNumber := by simp

-- `@[simp]` omitted: `simp` already simplifies `(emptyGraph V).burningNumber` via
-- `emptyGraph_eq_bot` and `burningNumber_bot`.
/-- On `SimpleGraph.emptyGraph V`, the burning number equals `Fintype.card V`. -/
theorem burningNumber_emptyGraph : (emptyGraph V).burningNumber = Fintype.card V :=
  burningNumber_bot

/-- On a complete graph `⊤` over any `[Nontrivial V]` finite vertex type, the burning number is
`2`. -/
@[simp] theorem burningNumber_top_of_nontrivial [Nontrivial V] :
    (⊤ : SimpleGraph V).burningNumber = 2 := by
  refine le_antisymm ?_ (two_le_burningNumber _)
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  refine burningNumber_le_succ_of_forall_edist_le (x := v₀) (b := 1) fun y ↦ ?_
  by_cases hvy : v₀ = y
  · subst hvy; simp
  · simp [edist_top_of_ne hvy]

-- `@[simp]` omitted: `simp` already simplifies `(completeGraph V).burningNumber` via
-- `completeGraph_eq_top` and `burningNumber_top_of_nontrivial`.
/-- On `SimpleGraph.completeGraph V` over any `[Nontrivial V]` finite vertex type, the burning
number is `2`. -/
theorem burningNumber_completeGraph_of_nontrivial [Nontrivial V] :
    (completeGraph V).burningNumber = 2 := burningNumber_top_of_nontrivial

/-- Unconditional formula for the burning number of `⊤ : SimpleGraph V` across empty, singleton,
and nontrivial finite vertex types: `(⊤ : SimpleGraph V).burningNumber = min (Fintype.card V) 2`. -/
theorem burningNumber_top : (⊤ : SimpleGraph V).burningNumber = min (Fintype.card V) 2 := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · rw [burningNumber_eq_zero_iff.mpr hE, Fintype.card_eq_zero]; rfl
  · by_cases hsub : Subsingleton V
    · have hcard : Fintype.card V = 1 :=
        le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr hsub) Fintype.card_pos
      rw [burningNumber_eq_one_iff.mpr ⟨hNE, hsub⟩, hcard]; rfl
    · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
      rw [burningNumber_top_of_nontrivial, Nat.min_eq_right Fintype.one_lt_card]
end BotAndTop

section PathGraph
/-- Exact natural-number graph distance on `SimpleGraph.pathGraph n`: for `u, v : Fin n`,
`(pathGraph n).dist u v = |(u : ℤ) - (v : ℤ)|`. -/
@[simp] theorem dist_pathGraph {n : ℕ} (u v : Fin n) :
    (pathGraph n).dist u v = Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) := by
  rw [dist, edist_pathGraph, ENat.toNat_natCast]
  omega

/-- Membership in a closed `k`-ball of `SimpleGraph.pathGraph n` via `|x - y| ≤ k`. -/
theorem mem_closedBallFinset_pathGraph {n : ℕ} {x y : Fin n} {k : ℕ} :
    y ∈ (pathGraph n).closedBallFinset x k ↔ Int.natAbs ((x.val : ℤ) - (y.val : ℤ)) ≤ k := by
  rw [mem_closedBallFinset, edist_pathGraph, Nat.cast_le]
  omega

/-- Every closed ball of radius `k` in `pathGraph n` contains at most `2 * k + 1` vertices. -/
theorem card_closedBallFinset_pathGraph_le {n : ℕ} (x : Fin n) (k : ℕ) :
    ((pathGraph n).closedBallFinset x k).card ≤ 2 * k + 1 := by
  let emb : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hsub :
      ((pathGraph n).closedBallFinset x k).map emb ⊆ Finset.Icc (x.val - k) (x.val + k) := by
    intro a ha; rcases Finset.mem_map.mp ha with ⟨y, hy, rfl⟩
    rw [mem_closedBallFinset_pathGraph] at hy
    change y.val ∈ Finset.Icc (x.val - k) (x.val + k); rw [Finset.mem_Icc]; omega
  calc
    ((pathGraph n).closedBallFinset x k).card
      = (((pathGraph n).closedBallFinset x k).map emb).card := (Finset.card_map _).symm
    _ ≤ (Finset.Icc (x.val - k) (x.val + k)).card := Finset.card_le_card hsub
    _ ≤ 2 * k + 1 := by rw [Nat.card_Icc]; omega

private lemma sum_range_two_mul_add_one (m : ℕ) : (∑ i ∈ Finset.range m, (2 * i + 1)) = m ^ 2 := by
  induction m with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, ih]; ring

private lemma sum_fin_two_mul_rev_add_one (m : ℕ) :
    (∑ k : Fin m, (2 * (m - 1 - k.val) + 1)) = m ^ 2 := by
  rw [← sum_range_two_mul_add_one m, ← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ ?_
  simp only [Fin.revPerm_apply, Fin.val_rev]; omega

/-- Any sequence of `m` fire sources on `pathGraph n` burns at most `m ^ 2` vertices. -/
theorem card_burnedFinset_pathGraph_le_sq {n m : ℕ} (x : Fin m → Fin n) :
    ((pathGraph n).burnedFinset m x).card ≤ m ^ 2 := by
  calc
    ((pathGraph n).burnedFinset m x).card
      ≤ ∑ k : Fin m, ((pathGraph n).closedBallFinset (x k) (m - 1 - k.val)).card :=
        card_burnedFinset_le_sum _ m x
    _ ≤ ∑ k : Fin m, (2 * (m - 1 - k.val) + 1) :=
        Finset.sum_le_sum fun k _ ↦ card_closedBallFinset_pathGraph_le (x k) _
    _ = m ^ 2 := sum_fin_two_mul_rev_add_one m

/-- Canonical clamped odd-interval center sequence on `pathGraph n` (`0 < n`) of length `b + 1`,
placing round `k` at `min ((b - k) ^ 2 + (b - k)) (n - 1)`. -/
def pathBurningSeq {n : ℕ} (hn : 0 < n) (b : ℕ) (k : Fin (b + 1)) : Fin n :=
  ⟨min ((b - k.val) ^ 2 + (b - k.val)) (n - 1), by omega⟩

/-- Underlying `ℕ` value of the `k`-th fire center in `SimpleGraph.pathBurningSeq hn b`. -/
@[simp] theorem val_pathBurningSeq {n : ℕ} (hn : 0 < n) (b : ℕ) (k : Fin (b + 1)) :
    (pathBurningSeq hn b k).val = min ((b - k.val) ^ 2 + (b - k.val)) (n - 1) := rfl

/-- Whenever `0 < n` and `n ≤ (b + 1) ^ 2`, `SimpleGraph.pathBurningSeq` burns `pathGraph n` in
`b + 1` rounds. -/
theorem isBurningSeq_pathBurningSeq {n : ℕ} (hn : 0 < n) {b : ℕ} (hnb : n ≤ (b + 1) ^ 2) :
    (pathGraph n).IsBurningSeq (b + 1) (pathBurningSeq hn b) := by
  rw [isBurningSeq_succ_iff]; intro y
  let i := Nat.sqrt y.val
  have hi_le_sq : i ^ 2 ≤ y.val := by dsimp [i]; simpa [sq] using Nat.sqrt_le y.val
  have hy_lt_succ_sq : y.val < i ^ 2 + 2 * i + 1 := by
    have hlt : y.val < (i + 1) ^ 2 := by dsimp [i]; simpa [sq] using Nat.lt_succ_sqrt y.val
    linarith
  have hi_le_b : i ≤ b := by
    by_contra! hbi
    have hle : (b + 1) ^ 2 ≤ i ^ 2 := Nat.pow_le_pow_left hbi 2
    have hy_lt : y.val < n := y.isLt
    omega
  refine ⟨⟨b - i, by omega⟩, ?_⟩
  rw [edist_pathGraph, Nat.cast_le, val_pathBurningSeq]
  have hsub : b - (b - i) = i := by omega
  rw [hsub]
  have hy_lt : y.val < n := y.isLt
  rcases le_total (i ^ 2 + i) (n - 1) with hmin | hmin
  · rw [Nat.min_eq_left hmin]; omega
  · rw [Nat.min_eq_right hmin]; omega

/-- Bonato--Janssen--Roshanbin path burning theorem: for every `n : ℕ` (including `n = 0`), the
burning number of `SimpleGraph.pathGraph n` equals `⌈Real.sqrt (n : ℝ)⌉₊`. -/
@[simp] theorem burningNumber_pathGraph (n : ℕ) :
    (pathGraph n).burningNumber = ⌈Real.sqrt (n : ℝ)⌉₊ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine le_antisymm ?_ ?_
    · have hm_pos : 0 < ⌈Real.sqrt (n : ℝ)⌉₊ := by
        rw [Nat.ceil_pos, Real.sqrt_pos]; exact_mod_cast hn
      obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
      rw [hb]
      exact burningNumber_le_of_isBurningSeq
        (isBurningSeq_pathBurningSeq hn (ceil_sqrt_natCast_le_iff.mp hb.le))
    · rw [ceil_sqrt_natCast_le_iff]
      obtain ⟨x, hx⟩ := (pathGraph n).exists_isBurningSeq_burningNumber
      have hcard : n = ((pathGraph n).burnedFinset _ x).card := by
        rw [hx, Finset.card_univ, Fintype.card_fin]
      exact hcard.trans_le (card_burnedFinset_pathGraph_le_sq x)

/-- Integer-ceiling form of `SimpleGraph.burningNumber_pathGraph` for all `n : ℕ`. -/
theorem coe_burningNumber_pathGraph (n : ℕ) :
    ((pathGraph n).burningNumber : ℤ) = ⌈Real.sqrt (n : ℝ)⌉ := by
  rw [burningNumber_pathGraph, Int.natCast_ceil_eq_ceil (Real.sqrt_nonneg _)]
end PathGraph

/-! ### Separation and `[Nontrivial]` Witnesses -/

section Witnesses
/-- Disconnected counterexample to an unguarded $\beta(G) \le \lceil\sqrt{|V|}\rceil$ bound: the
edgeless $3$-vertex graph `emptyGraph (Fin 3)` has burning number $3 > 2 = \lceil\sqrt{3}\rceil$. -/
theorem ceil_sqrt_three_lt_burningNumber_emptyGraph_three :
    ⌈Real.sqrt (3 : ℝ)⌉₊ < (emptyGraph (Fin 3)).burningNumber := by
  have hceil : ⌈Real.sqrt (3 : ℝ)⌉₊ ≤ 2 := ceil_sqrt_natCast_le_iff.mpr (by decide)
  rw [burningNumber_emptyGraph, Fintype.card_fin]; omega

/-- Exact burning number of the $4$-vertex path graph: `(pathGraph 4).burningNumber = 2`. -/
theorem burningNumber_pathGraph_four : (pathGraph 4).burningNumber = 2 := by
  rw [burningNumber_pathGraph]
  exact le_antisymm (ceil_sqrt_natCast_le_iff.mpr (by decide))
    (lt_ceil_sqrt_natCast_iff.mpr (by decide))

private lemma isBurningSeq_pathGraph_four :
    (pathGraph 4).IsBurningSeq 2 (pathBurningSeq (by decide) 1) :=
  isBurningSeq_pathBurningSeq (by decide) (by decide)

private lemma not_isBurningSeq_pathGraph_four_const_zero :
    ¬ (pathGraph 4).IsBurningSeq 2 (fun _ ↦ 0) := by
  rw [isBurningSeq_iff]; push Not
  refine ⟨3, fun k ↦ ?_⟩
  fin_cases k <;> simp [edist_pathGraph]

private lemma not_isBurningSeq_pathGraph_four_one (x : Fin 1 → Fin 4) :
    ¬ (pathGraph 4).IsBurningSeq 1 x :=
  not_isBurningSeq_of_lt_burningNumber (by rw [burningNumber_pathGraph_four]; decide) x

/-- Positive `[Nontrivial]` witness for `SimpleGraph.IsBurningSeq` on `pathGraph 4` (`Fin 4`). -/
theorem exists_nontrivial_isBurningSeq :
    ∃ x : Fin 2 → Fin 4, Nontrivial (Fin 4) ∧ (pathGraph 4).IsBurningSeq 2 x :=
  ⟨pathBurningSeq (by decide) 1, inferInstance, isBurningSeq_pathGraph_four⟩

/-- Negative `[Nontrivial]` witness for `SimpleGraph.IsBurningSeq` on `pathGraph 4` (`Fin 4`),
exhibiting both a non-burning sequence of optimal length `2` and impossibility of length-`1`
burning on `pathGraph 4`. -/
theorem exists_nontrivial_not_isBurningSeq :
    (∃ x : Fin 2 → Fin 4, Nontrivial (Fin 4) ∧ ¬ (pathGraph 4).IsBurningSeq 2 x) ∧
      ∀ x : Fin 1 → Fin 4, ¬ (pathGraph 4).IsBurningSeq 1 x :=
  ⟨⟨fun _ ↦ 0, inferInstance, not_isBurningSeq_pathGraph_four_const_zero⟩,
    not_isBurningSeq_pathGraph_four_one⟩
end Witnesses
end ExtremalAndPathGraphs
end SimpleGraph
