module

public import PaperLib.Combinatorics.Digraph.Boundary
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Optimization.Control.Controllability.Hautus

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Structural Observability of Digraph-Supported Systems and Spanning In-Forests

This module develops core structural observability concepts for linear discrete-time systems whose
state matrix is supported on a directed graph, together with spanning reachability in-forests,
reflexive observable realizations with prescribed diagonal spectrum, and sink-SCC necessity, under
standard Lean axioms:

- **Core notions**: `Matrix.IsSupportedOnDigraph` (`A u v ≠ 0 → G.Adj v u`),
  `Matrix.sensedVertices`, `Matrix.IsStructurallyObservable`, and `Digraph.IsStructurallyFullRank`
  (existence of a spanning `1`-factor, characterized by existence of a nonsingular realization,
  `Digraph.isStructurallyFullRank_iff_exists_det_ne_zero`).
- **Spanning reachability in-forests**: `Digraph.ReachabilityForest`,
  `Digraph.exists_reachabilityForest`, and reusable path and downward-induction lemmas
  (`Digraph.ReachabilityForest.dist_iterate_parent`, `iterate_parent_mem`,
  `iterate_parent_not_mem`, `path`, `self_mem_path`, `child_not_mem_path`,
  `unique_child_on_path`, `eq_root_of_mem_target_of_mem_path`, `downward_induction`,
  `exists_max_dist_support`), together with forest-weighted realizations
  (`Matrix.reflexiveForestEdgeWeight`, `Matrix.reflexiveForestMatrix`,
  `Matrix.reflexiveForestMatrix_diag`, `Matrix.reflexiveForestMatrix_det`,
  `Matrix.reflexiveForestMatrix_charpoly`, `Matrix.reflexiveForestMatrix_spectrum`,
  `Matrix.reflexiveForestMatrix_spectrum_complex`).
- **Reflexive realization with prescribed spectrum**:
  `Matrix.exists_reflexive_observable_realization` builds a nonsingular observable realization on
  any reflexive digraph with reachability to sensed vertices using a spanning in-forest and
  prescribed injective nonzero diagonal entries `d`, guaranteeing diagonal entries `d`,
  characteristic polynomial `∏ v, (X - C (d v))`, and real and complex spectrum equal to the
  range of `d`.
- **Sink-SCC necessity and concrete witness**: `Matrix.not_isObservable_of_sink_scc_unsensed`,
  `Matrix.not_isStructurallyObservable_of_sink_scc_unsensed`, and
  `Matrix.not_isStructurallyObservable_unsensed_sink_fin_two`.
-/

public section

/-! ### Core Definitions -/

namespace Matrix

/-- A square matrix `A` is supported on a digraph `G` if every nonzero entry `A u v ≠ 0`
corresponds to a directed arc `v → u` in `G`. -/
def IsSupportedOnDigraph {V R : Type*} [Zero R] (G : Digraph V) (A : Matrix V V R) : Prop :=
  ∀ u v : V, A u v ≠ 0 → G.Adj v u

/-- Definitional unfolding of `Matrix.IsSupportedOnDigraph`. -/
theorem isSupportedOnDigraph_def {V R : Type*} [Zero R] (G : Digraph V) (A : Matrix V V R) :
    A.IsSupportedOnDigraph G = ∀ u v : V, A u v ≠ 0 → G.Adj v u := by rfl

/-- Characterization of digraph support entrywise. -/
@[simp]
theorem isSupportedOnDigraph_iff {V R : Type*} [Zero R] {G : Digraph V} {A : Matrix V V R} :
    A.IsSupportedOnDigraph G ↔ ∀ u v : V, A u v ≠ 0 → G.Adj v u := .rfl

/-- The set of vertices sensed by an output matrix `H`, i.e., columns of `H` having at least one
nonzero entry. -/
def sensedVertices {S V R : Type*} [Zero R] (H : Matrix S V R) : Set V :=
  {v : V | ∃ i : S, H i v ≠ 0}

/-- Definitional unfolding of `Matrix.sensedVertices`. -/
theorem sensedVertices_def {S V R : Type*} [Zero R] (H : Matrix S V R) :
    sensedVertices H = {v : V | ∃ i : S, H i v ≠ 0} := by rfl

/-- Membership in `Matrix.sensedVertices`. -/
@[simp]
theorem mem_sensedVertices_iff {S V R : Type*} [Zero R] {H : Matrix S V R} {v : V} :
    v ∈ sensedVertices H ↔ ∃ i : S, H i v ≠ 0 := .rfl

/-- A digraph `G` paired with a real sensing matrix `H` is structurally observable if there exists
a real state matrix `A` supported on `G` such that `(A, H)` is observable. -/
def IsStructurallyObservable {S V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (H : Matrix S V ℝ) : Prop :=
  ∃ A : Matrix V V ℝ, A.IsSupportedOnDigraph G ∧ A.IsObservable H

/-- Definitional unfolding of `Matrix.IsStructurallyObservable`. -/
theorem isStructurallyObservable_def {S V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (H : Matrix S V ℝ) :
    IsStructurallyObservable G H =
      ∃ A : Matrix V V ℝ, A.IsSupportedOnDigraph G ∧ A.IsObservable H := by rfl

/-- Characterization of structural observability via a supported observable realization. -/
@[simp]
theorem isStructurallyObservable_iff {S V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {H : Matrix S V ℝ} :
    IsStructurallyObservable G H ↔
      ∃ A : Matrix V V ℝ, A.IsSupportedOnDigraph G ∧ A.IsObservable H := .rfl

end Matrix

namespace Digraph

/-- A digraph `G` is structurally full-rank if it admits a spanning `1`-factor `σ`, i.e., a
permutation `σ` of its vertex set with `G.Adj v (σ v)` for every vertex `v`. -/
def IsStructurallyFullRank {V : Type*} (G : Digraph V) : Prop :=
  ∃ σ : Equiv.Perm V, G.IsOneFactor σ

/-- Definitional unfolding of `Digraph.IsStructurallyFullRank`. -/
theorem isStructurallyFullRank_def {V : Type*} (G : Digraph V) :
    G.IsStructurallyFullRank = ∃ σ : Equiv.Perm V, G.IsOneFactor σ := by rfl

/-- Characterization of structural full rank via existence of a spanning `1`-factor. -/
@[simp]
theorem isStructurallyFullRank_iff {V : Type*} {G : Digraph V} :
    G.IsStructurallyFullRank ↔ ∃ σ : Equiv.Perm V, G.IsOneFactor σ := .rfl

/-- Every reflexive digraph is structurally full-rank via the identity permutation. -/
theorem IsStructurallyFullRank.of_isReflexive {V : Type*} {G : Digraph V}
    (h : G.IsReflexive) : G.IsStructurallyFullRank := ⟨1, fun v ↦ h.adj_self v⟩

/-- Every vertex in a structurally full-rank digraph has at least one outgoing neighbor. -/
theorem IsStructurallyFullRank.exists_adj_out {V : Type*} {G : Digraph V}
    (h : G.IsStructurallyFullRank) (v : V) : ∃ u : V, G.Adj v u :=
  let ⟨σ, hσ⟩ := h; ⟨σ v, hσ v⟩

/-- A finite digraph is structurally full-rank if and only if it supports a real matrix with
nonzero determinant. -/
theorem isStructurallyFullRank_iff_exists_det_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) :
    G.IsStructurallyFullRank ↔
      ∃ A : Matrix V V ℝ, A.IsSupportedOnDigraph G ∧ A.det ≠ 0 := by
  constructor
  · rintro ⟨σ, hσ⟩
    let P : Matrix V V ℝ := Matrix.of fun u v ↦ if u = σ v then (1 : ℝ) else 0
    refine ⟨P, fun u v huv ↦ ?_, ?_⟩
    · simp only [P, Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
        Classical.not_not] at huv
      subst huv; exact hσ v
    · rw [Matrix.det_apply, Finset.sum_eq_single σ]
      · have h1 : (∏ i : V, P (σ i) i) = 1 := Finset.prod_eq_one fun i _ ↦
          (Matrix.of_apply _ _ _).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
        rw [h1]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      · intro τ _ hτ
        obtain ⟨i, hi⟩ : ∃ i : V, τ i ≠ σ i := by
          by_contra hall; push Not at hall; exact hτ (Equiv.ext hall)
        have h0 : P (τ i) i = 0 :=
          (Matrix.of_apply _ _ _).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hi)
        rw [Finset.prod_eq_zero (f := fun j ↦ P (τ j) j) (Finset.mem_univ i) h0, smul_zero]
      · intro h; exact absurd (Finset.mem_univ σ) h
  · rintro ⟨A, hsupp, hdet⟩
    rw [Matrix.det_apply] at hdet
    obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
    refine ⟨σ, fun v ↦ ?_⟩
    have hprod : (∏ i : V, A (σ i) i) ≠ 0 := fun hz ↦ hσ (by rw [hz, smul_zero])
    exact hsupp (σ v) v fun hz ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ v) hz)

/-! ### Spanning Reachability In-Forests -/

/-- A spanning in-forest of a digraph `G` rooted at a target vertex set `U`: every vertex `a` has
a nonnegative distance `dist a` to `U` (zero precisely on `U`), and every vertex `a ∉ U` has a
parent `parent a` along an outgoing arc of `G` strictly decreasing `dist` by `1`. -/
structure ReachabilityForest {V : Type*} (G : Digraph V) (U : Set V) where
  /-- Shortest-path distance from each vertex to the root set `U`. -/
  dist : V → ℕ
  /-- Parent pointer along an outgoing arc of `G` for vertices outside `U`. -/
  parent : V → V
  /-- Distance is zero if and only if the vertex belongs to `U`. -/
  dist_eq_zero_iff : ∀ a, dist a = 0 ↔ a ∈ U
  /-- For every vertex outside `U`, there is a directed arc to its parent. -/
  parent_adj : ∀ {a}, a ∉ U → G.Adj a (parent a)
  /-- Stepping to the parent strictly decreases distance by `1`. -/
  dist_parent : ∀ {a}, a ∉ U → dist (parent a) + 1 = dist a

private def ReachIn {V : Type*} (G : Digraph V) : ℕ → V → V → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ∃ c, G.Adj a c ∧ ReachIn G n c b

private lemma exists_reachIn {V : Type*} (G : Digraph V) (U : Set V)
    (hreach : ∀ a : V, ∃ u ∈ U, Relation.ReflTransGen G.Adj a u) (a : V) :
    ∃ n : ℕ, ∃ u ∈ U, ReachIn G n a u := by
  obtain ⟨u, hu, h⟩ := hreach a
  suffices ∀ {x y : V}, Relation.ReflTransGen G.Adj x y → ∃ n, ReachIn G n x y from
    let ⟨n, hn⟩ := this h; ⟨n, u, hu, hn⟩
  intro x y hxy; induction hxy using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head hac _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, _, hac, hn⟩

/-- Every digraph `G` in which every vertex reaches a target set `U` admits a spanning
reachability in-forest rooted at `U`. -/
theorem exists_reachabilityForest {V : Type*} (G : Digraph V) (U : Set V)
    (hreach : ∀ a : V, ∃ u ∈ U, Relation.ReflTransGen G.Adj a u) :
    Nonempty (G.ReachabilityForest U) := by
  classical
  let d : V → ℕ := fun a ↦ Nat.find (exists_reachIn G U hreach a)
  have hd0 : ∀ a, d a = 0 ↔ a ∈ U := fun a ↦ by
    refine ⟨fun h0 ↦ ?_, fun ha ↦ Nat.le_zero.mp (Nat.find_min' _ ⟨a, ha, rfl⟩)⟩
    have hspec := Nat.find_spec (exists_reachIn G U hreach a)
    rw [show Nat.find (exists_reachIn G U hreach a) = 0 from h0] at hspec
    obtain ⟨u, hu, heq⟩ := hspec; exact heq ▸ hu
  have hex : ∀ {a : V}, a ∉ U → ∃ c : V, G.Adj a c ∧ d c + 1 = d a := fun {a} ha ↦ by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by rwa [ne_eq, hd0])
    have hspec : ∃ u ∈ U, ReachIn G (d a) a u := Nat.find_spec (exists_reachIn G U hreach a)
    rw [hk] at hspec; obtain ⟨u, hu, c, hac, hcu⟩ := hspec
    refine ⟨c, hac, ?_⟩
    have hle : d c ≤ k := Nat.find_min' _ ⟨u, hu, hcu⟩
    have hge : k ≤ d c := by
      by_contra hlt; push Not at hlt
      obtain ⟨w, hw, hcw⟩ := Nat.find_spec (exists_reachIn G U hreach c)
      have : d a ≤ d c + 1 := Nat.find_min' _ ⟨w, hw, c, hac, hcw⟩
      omega
    omega
  let p : V → V := fun a ↦ if h : a ∉ U then (hex h).choose else a
  refine ⟨⟨d, p, hd0, fun {a} ha ↦ ?_, fun {a} ha ↦ ?_⟩⟩
  · simp only [p, ha, not_false_eq_true, ↓reduceDIte]; exact (hex ha).choose_spec.1
  · simp only [p, ha, not_false_eq_true, ↓reduceDIte]; exact (hex ha).choose_spec.2

namespace ReachabilityForest

variable {V : Type*} {G : Digraph V} {U : Set V} (F : G.ReachabilityForest U)

/-- Iterating the parent pointer `j ≤ F.dist a` times decreases the distance by `j`. -/
theorem dist_iterate_parent (a : V) :
    ∀ j ≤ F.dist a, F.dist (F.parent^[j] a) + j = F.dist a := by
  intro j; induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj; have hprev := ih (Nat.le_of_succ_le hj)
    have hne : F.parent^[j] a ∉ U := fun hm ↦ by
      have h0 := (F.dist_eq_zero_iff _).mpr hm; omega
    rw [Function.iterate_succ_apply']
    have := F.dist_parent hne; omega

/-- Iterating the parent pointer `F.dist a` times lands in the target set `U`. -/
theorem iterate_parent_mem (a : V) : F.parent^[F.dist a] a ∈ U := by
  rw [← F.dist_eq_zero_iff]
  have := F.dist_iterate_parent a _ le_rfl; omega

/-- Every strict prefix iterate `j < F.dist a` along the parent chain lies outside `U`. -/
theorem iterate_parent_not_mem {a : V} {j : ℕ} (hj : j < F.dist a) :
    F.parent^[j] a ∉ U := fun hm ↦ by
  have h0 := (F.dist_eq_zero_iff _).mpr hm
  have := F.dist_iterate_parent a j hj.le; omega

/-- The directed forest path from `a₀` to its root in `U`. -/
def path (a₀ : V) : Set V :=
  {w : V | ∃ j ≤ F.dist a₀, F.parent^[j] a₀ = w}

/-- Definitional unfolding of `Digraph.ReachabilityForest.path`. -/
theorem path_def (a₀ : V) :
    F.path a₀ = {w : V | ∃ j ≤ F.dist a₀, F.parent^[j] a₀ = w} := by rfl

/-- Membership characterization for `Digraph.ReachabilityForest.path`. -/
@[simp]
theorem mem_path_iff (a₀ w : V) :
    w ∈ F.path a₀ ↔ ∃ j ≤ F.dist a₀, F.parent^[j] a₀ = w := .rfl

/-- Every vertex belongs to its own forest path. -/
theorem self_mem_path (a₀ : V) : a₀ ∈ F.path a₀ :=
  ⟨0, Nat.zero_le _, rfl⟩

/-- Any child of a vertex outside `F.path a₀` also lies outside `F.path a₀`. -/
theorem child_not_mem_path {a₀ w v : V} (hw : w ∉ F.path a₀) (hv : v ∉ U)
    (hp : F.parent v = w) : v ∉ F.path a₀ := by
  rintro ⟨j, hj, rfl⟩
  have hdj := F.dist_iterate_parent a₀ j hj
  have hpos : F.dist (F.parent^[j] a₀) ≠ 0 := by rwa [ne_eq, F.dist_eq_zero_iff]
  exact hw ⟨j + 1, by omega, by rw [Function.iterate_succ_apply', hp]⟩

/-- A vertex on `F.path a₀` whose parent is the `(j + 1)`-th iterate must be the `j`-th iterate. -/
theorem unique_child_on_path {a₀ : V} {j : ℕ} (hj : j < F.dist a₀) {v : V} (hv : v ∉ U)
    (hp : F.parent v = F.parent^[j + 1] a₀) (hmem : v ∈ F.path a₀) :
    v = F.parent^[j] a₀ := by
  obtain ⟨m, hm, rfl⟩ := hmem
  have hdm := F.dist_iterate_parent a₀ m hm
  have hdj1 := F.dist_iterate_parent a₀ (j + 1) hj
  have hstep := F.dist_parent hv
  rw [hp] at hstep; exact congrArg (fun n ↦ F.parent^[n] a₀) (by omega)

/-- The only vertex of `U` lying on `F.path a₀` is the root `F.parent^[F.dist a₀] a₀`. -/
theorem eq_root_of_mem_target_of_mem_path {a₀ u : V} (hu : u ∈ U) (hmem : u ∈ F.path a₀) :
    u = F.parent^[F.dist a₀] a₀ := by
  obtain ⟨m, hm, rfl⟩ := hmem
  have hdm := F.dist_iterate_parent a₀ m hm
  have hd0 := (F.dist_eq_zero_iff _).mpr hu
  exact congrArg (fun n ↦ F.parent^[n] a₀) (by omega)

/-- Downward induction over vertices outside `F.path a₀`, from leaves toward the roots. -/
theorem downward_induction [Finite V] (a₀ : V) (P : V → Prop)
    (hstep : ∀ w : V, w ∉ F.path a₀ → (∀ v : V, v ∉ U → F.parent v = w → P v) → P w) :
    ∀ w : V, w ∉ F.path a₀ → P w := by
  have : Fintype V := Fintype.ofFinite V
  let M := Finset.univ.sup F.dist
  have hbound : ∀ v : V, F.dist v ≤ M :=
    fun v ↦ Finset.le_sup (f := F.dist) (Finset.mem_univ v)
  suffices haux : ∀ k : ℕ, ∀ w : V, M - F.dist w = k → w ∉ F.path a₀ → P w from
    fun w hw ↦ haux _ w rfl hw
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro w hk hw; refine hstep w hw fun v hv hpar ↦ ?_
    have hd := F.dist_parent hv; rw [hpar] at hd; have := hbound v
    exact ih _ (by omega) v rfl (F.child_not_mem_path hw hv hpar)

/-- Every nonzero function on a finite vertex set attains a maximum forest distance on its
support. -/
theorem exists_max_dist_support {β : Type*} [Finite V] [Zero β] {f : V → β} (hf : f ≠ 0) :
    ∃ u₀ : V, f u₀ ≠ 0 ∧ ∀ v : V, f v ≠ 0 → F.dist v ≤ F.dist u₀ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let nz : Finset V := Finset.univ.filter fun v ↦ f v ≠ 0
  have hnz : nz.Nonempty := by
    obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by by_contra hall; push Not at hall; exact hf (funext hall)
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  obtain ⟨u₀, hu₀, hmax⟩ := Finset.exists_max_image nz F.dist hnz
  exact ⟨u₀, (Finset.mem_filter.mp hu₀).2,
    fun v hv ↦ hmax v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)⟩

end ReachabilityForest

end Digraph

/-! ### Forest-Weighted Realizations and Reflexive Observable Realization -/

namespace Matrix

private lemma det_eq_prod_diag_of_dist_lt {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (dist : V → ℕ) (B : Matrix V V R)
    (hstrict : ∀ u v : V, u ≠ v → B u v ≠ 0 → dist u < dist v) :
    B.det = ∏ v : V, B v v := by
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm V)]
  · simp
  · intro σ _ hσ
    suffices ∃ v : V, B (σ v) v = 0 by
      obtain ⟨v, hv⟩ := this
      rw [Finset.prod_eq_zero (f := fun i ↦ B (σ i) i) (Finset.mem_univ v) hv, smul_zero]
    by_contra hall; push Not at hall
    have hle : ∀ v : V, dist (σ v) ≤ dist v := fun v ↦ by
      by_cases heq : σ v = v
      · rw [heq]
      · exact (hstrict (σ v) v heq (hall v)).le
    obtain ⟨v₀, hv₀⟩ : ∃ v : V, σ v ≠ v := by
      by_contra h1; push Not at h1; exact hσ (Equiv.ext h1)
    have hlt : ∑ v : V, dist (σ v) < ∑ v : V, dist v :=
      Finset.sum_lt_sum (fun v _ ↦ hle v)
        ⟨v₀, Finset.mem_univ v₀, hstrict (σ v₀) v₀ hv₀ (hall v₀)⟩
    have heq : ∑ v : V, dist (σ v) = ∑ v : V, dist v := Equiv.sum_comp σ dist
    omega
  · intro h; exact absurd (Finset.mem_univ 1) h

section ForestMatrix

variable {V : Type*} {G : Digraph V} {U : Set V} (F : G.ReachabilityForest U)

/-- Indicator weight of the directed parent edge `v → u` in a reachability in-forest `F`. -/
noncomputable def reflexiveForestEdgeWeight (u v : V) : ℝ := by
  classical
  exact if v ∉ U ∧ F.parent v = u then 1 else 0

/-- `reflexiveForestEdgeWeight F u v` equals `1` precisely when `v ∉ U` has parent `u`. -/
theorem reflexiveForestEdgeWeight_eq_one_iff (u v : V) :
    reflexiveForestEdgeWeight F u v = 1 ↔ v ∉ U ∧ F.parent v = u := by
  classical
  unfold reflexiveForestEdgeWeight; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h1 ↦ absurd h1 zero_ne_one, fun h' ↦ absurd h' h⟩

/-- `reflexiveForestEdgeWeight F u v` equals `0` precisely when `v ∉ U ∧ F.parent v = u` fails. -/
theorem reflexiveForestEdgeWeight_eq_zero_iff (u v : V) :
    reflexiveForestEdgeWeight F u v = 0 ↔ ¬ (v ∉ U ∧ F.parent v = u) := by
  classical
  unfold reflexiveForestEdgeWeight; split_ifs with h
  · exact ⟨fun h1 ↦ absurd h1 one_ne_zero, fun h' ↦ absurd h h'⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- No vertex is its own forest parent, so every diagonal forest edge weight vanishes. -/
@[simp]
theorem reflexiveForestEdgeWeight_self (v : V) : reflexiveForestEdgeWeight F v v = 0 :=
  (reflexiveForestEdgeWeight_eq_zero_iff F v v).mpr fun ⟨hv, hp⟩ ↦ by
    have h := F.dist_parent hv; rw [hp] at h; omega

/-- If `X` vanishes on all forest children of `u`, then the forest-weighted sum at `u` is `0`. -/
theorem reflexiveForestEdgeWeight_sum_eq_zero {M : Type*} [Fintype V] [AddCommGroup M]
    [Module ℂ M] (u : V) (X : V → M)
    (hzero : ∀ v : V, v ∉ U → F.parent v = u → X v = 0) :
    ∑ v : V, (reflexiveForestEdgeWeight F u v : ℂ) • X v = 0 := by
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  by_cases hc : v ∉ U ∧ F.parent v = u
  · rw [hzero v hc.1 hc.2, smul_zero]
  · rw [(reflexiveForestEdgeWeight_eq_zero_iff F u v).mpr hc, Complex.ofReal_zero, zero_smul]

/-- Along `F.path u₀`, if `X` vanishes off the path, the forest-weighted sum at
`F.parent^[j + 1] u₀` collapses to the single term at `F.parent^[j] u₀`. -/
theorem reflexiveForestEdgeWeight_sum_eq_single_on_path {M : Type*} [Fintype V] [AddCommGroup M]
    [Module ℂ M] {u₀ : V} {j : ℕ} (hj : j < F.dist u₀) (X : V → M)
    (hoff : ∀ v : V, v ∉ F.path u₀ → X v = 0) :
    ∑ v : V, (reflexiveForestEdgeWeight F (F.parent^[j + 1] u₀) v : ℂ) • X v =
      X (F.parent^[j] u₀) := by
  classical
  rw [Finset.sum_eq_single (F.parent^[j] u₀)]
  · rw [(reflexiveForestEdgeWeight_eq_one_iff F _ _).mpr
      ⟨F.iterate_parent_not_mem hj, (Function.iterate_succ_apply' F.parent j u₀).symm⟩,
      Complex.ofReal_one, one_smul]
  · intro v _ hvne
    by_cases hc : v ∉ U ∧ F.parent v = F.parent^[j + 1] u₀
    · rw [hoff v fun hm ↦ hvne (F.unique_child_on_path hj hc.1 hc.2 hm), smul_zero]
    · rw [(reflexiveForestEdgeWeight_eq_zero_iff F _ v).mpr hc, Complex.ofReal_zero, zero_smul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- The diagonal-plus-in-forest real matrix associated with a reachability forest `F` and diagonal
entries `d : V → ℝ`. -/
noncomputable def reflexiveForestMatrix [DecidableEq V] (d : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ (if u = v then d v else 0) + reflexiveForestEdgeWeight F u v

/-- Entrywise formula for `Matrix.reflexiveForestMatrix`. -/
@[simp]
theorem reflexiveForestMatrix_apply [DecidableEq V] (d : V → ℝ) (u v : V) :
    reflexiveForestMatrix F d u v =
      (if u = v then d v else 0) + reflexiveForestEdgeWeight F u v := by rfl

/-- The diagonal entries of `reflexiveForestMatrix F d` are precisely `d`. -/
theorem reflexiveForestMatrix_diag [DecidableEq V] (d : V → ℝ) (v : V) :
    reflexiveForestMatrix F d v v = d v := by
  simp [reflexiveForestMatrix_apply]

private lemma reflexiveForestMatrix_dist_lt_of_ne [DecidableEq V] (d : V → ℝ) {u v : V}
    (hne : u ≠ v) (huv : reflexiveForestMatrix F d u v ≠ 0) : F.dist u < F.dist v := by
  rw [reflexiveForestMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_add] at huv
  have hc : v ∉ U ∧ F.parent v = u := by
    by_contra hnot; exact huv ((reflexiveForestEdgeWeight_eq_zero_iff F u v).mpr hnot)
  have h := F.dist_parent hc.1; rw [hc.2] at h; omega

/-- On a reflexive digraph `G`, `reflexiveForestMatrix F d` is supported on `G`. -/
theorem reflexiveForestMatrix_isSupportedOnDigraph [DecidableEq V] (hrefl : G.IsReflexive)
    (d : V → ℝ) : (reflexiveForestMatrix F d).IsSupportedOnDigraph G := fun u v huv ↦ by
  rw [reflexiveForestMatrix_apply] at huv
  by_cases heq : u = v
  · subst heq; exact hrefl.adj_self u
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq, zero_add] at huv
    have hc : v ∉ U ∧ F.parent v = u := by
      by_contra hnot; exact huv ((reflexiveForestEdgeWeight_eq_zero_iff F u v).mpr hnot)
    rw [← hc.2]; exact F.parent_adj hc.1

/-- Action of the complexified `reflexiveForestMatrix F d` on a vector `x : V → ℂ`. -/
theorem reflexiveForestMatrix_mulVec_complex [Fintype V] [DecidableEq V] (d : V → ℝ)
    (x : V → ℂ) (u : V) :
    ((reflexiveForestMatrix F d).map (algebraMap ℝ ℂ) *ᵥ x) u =
      (d u : ℂ) * x u + ∑ v : V, (reflexiveForestEdgeWeight F u v : ℂ) • x v := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, reflexiveForestMatrix_apply,
    Complex.coe_algebraMap, Complex.ofReal_add, add_mul, Finset.sum_add_distrib, smul_eq_mul]
  congr 1; rw [Finset.sum_eq_single u]
  · simp
  · intro v _ hvu; simp [Ne.symm hvu]
  · intro hu; exact absurd (Finset.mem_univ u) hu

/-- Because `reflexiveForestMatrix F d` is strictly triangular with respect to forest distance,
its determinant equals the product of its diagonal entries `∏ v, d v`. -/
theorem reflexiveForestMatrix_det [Fintype V] [DecidableEq V] (d : V → ℝ) :
    (reflexiveForestMatrix F d).det = ∏ v : V, d v := by
  rw [det_eq_prod_diag_of_dist_lt F.dist (reflexiveForestMatrix F d)
    fun u v hne huv ↦ reflexiveForestMatrix_dist_lt_of_ne F d hne huv]
  exact Finset.prod_congr rfl fun v _ ↦ reflexiveForestMatrix_diag F d v

/-- If every diagonal entry `d v` is nonzero, then `reflexiveForestMatrix F d` is nonsingular. -/
theorem reflexiveForestMatrix_det_ne_zero [Fintype V] [DecidableEq V] {d : V → ℝ}
    (hd0 : ∀ v, d v ≠ 0) : (reflexiveForestMatrix F d).det ≠ 0 := by
  rw [reflexiveForestMatrix_det]
  exact Finset.prod_ne_zero_iff.mpr fun v _ ↦ hd0 v

/-- The characteristic polynomial of `reflexiveForestMatrix F d` splits linearly over its
prescribed diagonal entries `d`. -/
theorem reflexiveForestMatrix_charpoly [Fintype V] [DecidableEq V] (d : V → ℝ) :
    (reflexiveForestMatrix F d).charpoly = ∏ v : V, (Polynomial.X - Polynomial.C (d v)) := by
  rw [Matrix.charpoly, det_eq_prod_diag_of_dist_lt F.dist (reflexiveForestMatrix F d).charmatrix]
  · exact Finset.prod_congr rfl fun v _ ↦ by
      rw [Matrix.charmatrix_apply_eq, reflexiveForestMatrix_diag]
  · intro u v hne huv
    rw [Matrix.charmatrix_apply_ne _ _ _ hne] at huv
    exact reflexiveForestMatrix_dist_lt_of_ne F d hne fun h0 ↦ by rw [h0] at huv; simp at huv

/-- The real spectrum of `reflexiveForestMatrix F d` equals the range of its diagonal entries
`d`. -/
theorem reflexiveForestMatrix_spectrum [Fintype V] [DecidableEq V] (d : V → ℝ) :
    spectrum ℝ (reflexiveForestMatrix F d) = Set.range d := by
  ext r
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, reflexiveForestMatrix_charpoly,
    Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

/-- The complex spectrum of the complexified `reflexiveForestMatrix F d` equals the image of its
prescribed real diagonal entries `d`. -/
theorem reflexiveForestMatrix_spectrum_complex [Fintype V] [DecidableEq V] (d : V → ℝ) :
    spectrum ℂ ((reflexiveForestMatrix F d).map (algebraMap ℝ ℂ)) =
      Set.range fun v : V ↦ (d v : ℂ) := by
  have hcp : ((reflexiveForestMatrix F d).map (algebraMap ℝ ℂ)).charpoly =
      ∏ v : V, (Polynomial.X - Polynomial.C (d v : ℂ)) := by
    rw [Matrix.charpoly, det_eq_prod_diag_of_dist_lt F.dist]
    · exact Finset.prod_congr rfl fun v _ ↦ by
        rw [Matrix.charmatrix_apply_eq, Matrix.map_apply, reflexiveForestMatrix_diag,
          Complex.coe_algebraMap]
    · intro u v hne huv
      rw [Matrix.charmatrix_apply_ne _ _ _ hne, Matrix.map_apply] at huv
      exact reflexiveForestMatrix_dist_lt_of_ne F d hne fun h0 ↦ by rw [h0] at huv; simp at huv
  ext z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, hcp,
    Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

end ForestMatrix

/-- Every reflexive digraph in which every vertex can reach a sensed vertex admits a nonsingular
observable real matrix realization with prescribed injective nonzero diagonal entries `d`, whose
characteristic polynomial is `∏ v, (X - C (d v))` and whose real and complex spectra equal the
range of `d`. -/
theorem exists_reflexive_observable_realization {S V : Type*} [Fintype V] [DecidableEq V]
    [Finite S] {G : Digraph V} {H : Matrix S V ℝ} (hrefl : G.IsReflexive)
    (hreach : ∀ v : V, ∃ u ∈ sensedVertices H, Relation.ReflTransGen G.Adj v u)
    (d : V → ℝ) (hd : Function.Injective d) (hd0 : ∀ v, d v ≠ 0) :
    ∃ A : Matrix V V ℝ,
      A.IsSupportedOnDigraph G ∧ A.det ≠ 0 ∧ A.IsObservable H ∧
        (∀ v : V, A v v = d v) ∧
        A.charpoly = ∏ v : V, (Polynomial.X - Polynomial.C (d v)) ∧
        spectrum ℝ A = Set.range d ∧
        spectrum ℂ (A.map (algebraMap ℝ ℂ)) = Set.range fun v : V ↦ (d v : ℂ) := by
  classical
  obtain ⟨F⟩ := G.exists_reachabilityForest (sensedVertices H) hreach
  refine ⟨reflexiveForestMatrix F d, reflexiveForestMatrix_isSupportedOnDigraph F hrefl d,
    reflexiveForestMatrix_det_ne_zero F hd0, ?_, reflexiveForestMatrix_diag F d,
    reflexiveForestMatrix_charpoly F d, reflexiveForestMatrix_spectrum F d,
    reflexiveForestMatrix_spectrum_complex F d⟩
  rw [Matrix.isObservable_real_iff_pbh]
  intro lam x hx heig
  obtain ⟨u₀, hxu₀, hmax⟩ := F.exists_max_dist_support hx
  have hlam : lam = (d u₀ : ℂ) := by
    have heq := congr_fun heig u₀
    rw [reflexiveForestMatrix_mulVec_complex, Pi.smul_apply, smul_eq_mul,
      reflexiveForestEdgeWeight_sum_eq_zero F u₀ x fun v hv hp ↦ by
        by_contra hvne; have hs := F.dist_parent hv
        rw [hp] at hs; have := hmax v hvne; omega, add_zero] at heq
    exact (mul_right_cancel₀ hxu₀ heq).symm
  have hoff : ∀ w : V, w ∉ F.path u₀ → x w = 0 := by
    refine F.downward_induction u₀ (fun w ↦ x w = 0) fun w hw hchildren ↦ ?_
    have hheq := congr_fun heig w
    rw [reflexiveForestMatrix_mulVec_complex, Pi.smul_apply, smul_eq_mul, hlam,
      reflexiveForestEdgeWeight_sum_eq_zero F w x hchildren, add_zero] at hheq
    have hne : w ≠ u₀ := fun h ↦ by subst h; exact hw (F.self_mem_path w)
    have hdiff : ((d w : ℂ) - (d u₀ : ℂ)) ≠ 0 := fun h0 ↦
      hne (hd (Complex.ofReal_injective (sub_eq_zero.mp h0)))
    exact (mul_eq_zero.mp (by linear_combination hheq :
      ((d w : ℂ) - (d u₀ : ℂ)) * x w = 0)).resolve_left hdiff
  have hon : ∀ j ≤ F.dist u₀, x (F.parent^[j] u₀) ≠ 0 := by
    intro j; induction j with
    | zero => intro _; exact hxu₀
    | succ j ih =>
      intro hj; have hprev := ih (Nat.le_of_succ_le hj)
      have hheq := congr_fun heig (F.parent^[j + 1] u₀)
      rw [reflexiveForestMatrix_mulVec_complex, Pi.smul_apply, smul_eq_mul, hlam,
        reflexiveForestEdgeWeight_sum_eq_single_on_path F hj x hoff] at hheq
      intro hxw; rw [hxw, mul_zero, zero_add, mul_zero] at hheq; exact hprev hheq
  let r := F.parent^[F.dist u₀] u₀
  have hxr : x r ≠ 0 := hon _ le_rfl
  obtain ⟨i₀, hi₀⟩ := F.iterate_parent_mem u₀
  intro hHx; have h0 := congr_fun hHx i₀
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
    Pi.zero_apply] at h0
  rw [Finset.sum_eq_single r] at h0
  · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hi₀) hxr h0
  · intro v _ hvr
    by_cases hvU : v ∈ sensedVertices H
    · rw [hoff v fun hm ↦ hvr (F.eq_root_of_mem_target_of_mem_path hvU hm), mul_zero]
    · have hH0 : H i₀ v = 0 := by by_contra hne; exact hvU ⟨i₀, hne⟩
      rw [hH0, Complex.ofReal_zero, zero_mul]
  · intro hr; exact absurd (Finset.mem_univ r) hr

/-! ### Sink-SCC Necessity and Concrete Witness -/

/-- If a sink strongly connected component `C` of `G` contains no sensed vertex of `H`, then no
matrix `A` supported on `G` can make `(A, H)` observable. -/
theorem not_isObservable_of_sink_scc_unsensed
    {S V R : Type*} [Fintype V] [DecidableEq V] [CommRing R] [Nontrivial R]
    {G : Digraph V} {H : Matrix S V R} {A : Matrix V V R} (hsupp : A.IsSupportedOnDigraph G)
    {C : G.SCC} (hC : C.IsSink) (hunsensed : Disjoint C.carrier (sensedVertices H)) :
    ¬ A.IsObservable H := fun hobs ↦ by
  rw [Matrix.isObservable_iff_forall_eq_zero] at hobs
  obtain ⟨v₀, hv₀⟩ := C.carrier_nonempty; let x : V → R := Pi.single v₀ 1
  have hinv : ∀ k : ℕ, ∀ v : V, v ∉ C.carrier → ((A ^ k) *ᵥ x) v = 0 := by
    intro k; induction k with
    | zero =>
      intro v hv; simp only [pow_zero, Matrix.one_mulVec, x]
      exact Pi.single_eq_of_ne (fun h ↦ hv (by subst h; exact hv₀)) 1
    | succ k ih =>
      intro u hu; rw [pow_succ', ← Matrix.mulVec_mulVec]
      change ∑ v : V, A u v * ((A ^ k) *ᵥ x) v = 0
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases hv : v ∈ C.carrier
      · have hA0 : A u v = 0 := by
          by_contra hne; exact hu (hC.mem_carrier_of_adj hv (hsupp u v hne))
        rw [hA0, zero_mul]
      · rw [ih v hv, mul_zero]
  have hzero : ∀ k : ℕ, (H * A ^ k) *ᵥ x = 0 := fun k ↦ by
    ext i; rw [← Matrix.mulVec_mulVec, Pi.zero_apply]
    change ∑ v : V, H i v * ((A ^ k) *ᵥ x) v = 0
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hv : v ∈ C.carrier
    · have hH0 : H i v = 0 := by by_contra hne; exact Set.disjoint_left.mp hunsensed hv ⟨i, hne⟩
      rw [hH0, zero_mul]
    · rw [hinv k v hv, mul_zero]
  have h10 := congr_fun (hobs x hzero) v₀
  simp only [x, Pi.single_eq_same, Pi.zero_apply] at h10; exact one_ne_zero h10

/-- If a sink strongly connected component `C` of `G` contains no sensed vertex of `H`, then
`(G, H)` is not structurally observable. -/
theorem not_isStructurallyObservable_of_sink_scc_unsensed
    {S V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V} {H : Matrix S V ℝ}
    {C : G.SCC} (hC : C.IsSink) (hunsensed : Disjoint C.carrier (sensedVertices H)) :
    ¬ IsStructurallyObservable G H := fun ⟨_, hsupp, hobs⟩ ↦
  not_isObservable_of_sink_scc_unsensed hsupp hC hunsensed hobs

/-- Concrete witness: the reflexive `2`-vertex digraph `0 → 1` (with self-loops) sensed only at
vertex `0` has an unsensed sink SCC `{1}` and is therefore not structurally observable. -/
theorem not_isStructurallyObservable_unsensed_sink_fin_two :
    ∃ (G : Digraph (Fin 2)) (H : Matrix Unit (Fin 2) ℝ),
      G.IsReflexive ∧ (sensedVertices H).Nonempty ∧ ¬ IsStructurallyObservable G H := by
  let G : Digraph (Fin 2) := ⟨fun u v ↦ u ≤ v⟩
  let H : Matrix Unit (Fin 2) ℝ := Matrix.of fun _ v ↦ if v = 0 then 1 else 0
  have hrefl : G.IsReflexive := fun _ ↦ le_rfl
  have hne : (sensedVertices H).Nonempty := ⟨0, (), by simp [H]⟩
  have hsink : (G.toSCC 1).carrier = {1} ∧ (G.toSCC 1).IsSink := by
    refine Digraph.isSink_of_closed_adj
      (fun u hu w hw ↦ by subst hu; subst hw; exact .refl)
      (fun u hu w huw ↦ ?_) (Set.mem_singleton 1)
    rw [Set.mem_singleton_iff] at hu ⊢; subst hu; exact Fin.le_antisymm (Fin.le_last w) huw
  have hdisj : Disjoint (G.toSCC 1).carrier (sensedVertices H) := by
    rw [hsink.1, Set.disjoint_singleton_left]; rintro ⟨⟨⟩, h⟩; simp [H] at h
  exact ⟨G, H, hrefl, hne, not_isStructurallyObservable_of_sink_scc_unsensed hsink.2 hdisj⟩

end Matrix

end
