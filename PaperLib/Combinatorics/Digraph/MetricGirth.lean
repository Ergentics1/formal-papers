module

public import PaperLib.Combinatorics.Digraph.BipartiteCycle

/-!
# Directed Distance and Extended Digirth

This module develops the extended directed distance (`Digraph.edist`) and extended directed girth
(`Digraph.egirth`) for directed graphs (`Digraph V`, permitting self-loops unless looplessness is
assumed explicitly) on arbitrary universe-polymorphic vertex types `V`, using `TauCeti.ArrowWalk
D.AdjHom` and `ℕ∞`:

1. **Extended directed distance (`Digraph.edist`)**:
   the `ℕ∞`-valued infimum of lengths of directed walks from `u` to `v` (`⊤` when `v` is not
   reachable from `u`), its zero/positivity/adjacency characterizations, reachability equivalences
   with `Relation.ReflTransGen D.Adj`, realization by simple directed paths (`ArrowWalk.IsPath`),
   the directed triangle inequality, monotonicity along homomorphisms and spanning subdigraphs,
   converse duality `D.reverse.edist u v = D.edist v u`, and isomorphism invariance.
2. **Extended digirth (`Digraph.egirth`)**:
   the `ℕ∞`-valued infimum of lengths of directed cycles (`ArrowWalk.IsCycle`), lower bounds
   `1 ≤ D.egirth` and `2 ≤ D.egirth` under `IsLoopless`, cycle extraction from positive-length
   closed walks (`Digraph.exists_isCycle_length_le_of_closed_walk` and
   `Digraph.egirth_le_length_of_closed_walk`), acyclicity characterization
   `D.egirth = ⊤ ↔ D.IsAcyclic`, order characterizations `le_egirth_iff`, `lt_egirth_iff`, and
   `egirth_le_iff_exists_isCycle`, attainment by a shortest directed cycle when `D.egirth ≠ ⊤`,
   antitonicity under spanning subdigraph inclusion and induced subdigraphs, converse and
   isomorphism invariance, equivalence with `Digraph.IndexedCycle` and
   `Digraph.HasDirectedCycleOfLengthLe`, and the arc-distance digirth bound
   `D.egirth ≤ 1 + D.edist v u`.
3. **Non-vacuity and sharpness witnesses**:
   explicit calculations on the directed 3-cycle on `Fin 3`, the empty digraph `⊥` on `Fin 3`, and
   a looped digraph on `Fin 2` witnessing sharpness of `IsLoopless.two_le_egirth`.

## Main declarations

- `Digraph.edist`, `Digraph.edist_self`, `Digraph.edist_eq_zero_iff`, `Digraph.edist_pos_of_ne`,
  `Digraph.edist_le_length`, `Digraph.edist_le_of_adj`, `Digraph.edist_eq_one_of_adj_of_ne`,
  `Digraph.edist_ne_top_iff_reflTransGen`, `Digraph.edist_eq_top_iff_not_reflTransGen`,
  `Digraph.edist_le_iff_exists_arrowWalk`, `Digraph.edist_le_iff_exists_isPath`,
  `Digraph.exists_isPath_length_eq_of_edist_eq_coe`, `Digraph.edist_triangle`,
  `Digraph.edist_anti`, `Digraph.edist_reverse`, `Digraph.Iso.edist_eq`
- `Digraph.egirth`, `Digraph.IsLoopless.two_le_length_of_isCycle`,
  `Digraph.IsLoopless.two_le_egirth`, `Digraph.egirth_le_length_of_isCycle`,
  `Digraph.exists_isCycle_length_le_of_closed_walk`, `Digraph.egirth_le_length_of_closed_walk`,
  `Digraph.egirth_eq_top_iff_isAcyclic`, `Digraph.egirth_ne_top_iff_not_isAcyclic`,
  `Digraph.le_egirth_iff`, `Digraph.lt_egirth_iff`, `Digraph.egirth_le_iff_exists_isCycle`,
  `Digraph.exists_isCycle_length_eq_egirth_of_ne_top`, `Digraph.egirth_anti`,
  `Digraph.egirth_le_egirth_induce`, `Digraph.egirth_reverse`, `Digraph.Iso.egirth_eq`,
  `Digraph.egirth_bot`, `Digraph.exists_isCycle_length_eq_iff_nonempty_indexedCycle`,
  `Digraph.egirth_le_natCast_iff_hasDirectedCycleOfLengthLe`,
  `Digraph.egirth_le_one_add_edist_of_adj`
- `Digraph.exists_fin_three_egirth_three_and_edist`,
  `Digraph.egirth_bot_fin_three_and_edist_bot_fin_three`,
  `Digraph.exists_fin_two_not_isLoopless_egirth_one`
-/

@[expose] public section

open Function Relation

namespace Digraph

section Helpers
variable {V : Type*}

/-- Reverse a directed walk in `D` into a directed walk of the same length in `D.reverse`. -/
private def reverseArrowWalk {D : Digraph V} {u : V} :
    ∀ {v : V}, TauCeti.ArrowWalk D.AdjHom u v → TauCeti.ArrowWalk D.reverse.AdjHom v u
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil _
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e =>
    ((TauCeti.ArrowWalk.nil _).cons ⟨reverse_adj.mpr e.down⟩).comp (reverseArrowWalk p)

private theorem length_reverseArrowWalk {D : Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) :
    (reverseArrowWalk p).length = p.length := by
  induction p with
  | nil => rfl
  | @cons x y q e ih =>
    let s : TauCeti.ArrowWalk D.reverse.AdjHom y x :=
      (TauCeti.ArrowWalk.nil (Q := D.reverse.AdjHom) y).cons ⟨reverse_adj.mpr e.down⟩
    have hcomp : (s.comp (reverseArrowWalk q)).length = s.length + (reverseArrowWalk q).length :=
      @Quiver.Path.length_comp V ⟨D.reverse.AdjHom⟩ y x s u (reverseArrowWalk q)
    change (s.comp (reverseArrowWalk q)).length = TauCeti.ArrowWalk.length q + 1
    rw [hcomp, ih]
    change 1 + TauCeti.ArrowWalk.length q = TauCeti.ArrowWalk.length q + 1
    omega

private theorem vertices_reverseArrowWalk {D : Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) :
    (reverseArrowWalk p).vertices = p.vertices.reverse := by
  induction p with
  | nil => rfl
  | @cons x y q e ih =>
    let e' : D.reverse.AdjHom y x := ⟨reverse_adj.mpr e.down⟩
    change (((TauCeti.ArrowWalk.nil y).cons e').comp (reverseArrowWalk q)).vertices =
      (TauCeti.ArrowWalk.cons q e).vertices.reverse
    rw [TauCeti.ArrowWalk.vertices_nil_cons_comp, ih, TauCeti.ArrowWalk.vertices_cons,
      List.concat_eq_append, List.reverse_append, List.reverse_singleton, List.singleton_append]

private theorem isCycle_reverseArrowWalk {D : Digraph V} {v : V}
    {c : TauCeti.ArrowWalk D.AdjHom v v} (hc : c.IsCycle) :
    (reverseArrowWalk c).IsCycle := by
  rw [TauCeti.ArrowWalk.isCycle_def] at hc ⊢
  refine ⟨by rw [length_reverseArrowWalk]; exact hc.1, ?_⟩
  rw [vertices_reverseArrowWalk]
  cases c with
  | nil => exact (Nat.lt_irrefl 0 hc.1).elim
  | @cons x _ q e =>
    have hqne : TauCeti.ArrowWalk.vertices q ≠ [] :=
      @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ v x q
    have hqhead : TauCeti.ArrowWalk.vertices q = v :: (TauCeti.ArrowWalk.vertices q).tail := by
      conv_lhs => rw [← List.cons_head_tail hqne]
      rw [@Quiver.Path.vertices_head_eq V ⟨D.AdjHom⟩ v x q hqne]
    have hcv : (TauCeti.ArrowWalk.cons (Q := D.AdjHom) q e).vertices =
        v :: ((TauCeti.ArrowWalk.vertices q).tail ++ [v]) := by
      conv_lhs => rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, hqhead]
      rfl
    have htail : ((TauCeti.ArrowWalk.vertices q).tail ++ [v]).Nodup := by
      have h2 := hc.2
      rw [hcv] at h2
      exact h2
    rw [hcv, List.reverse_cons, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.cons_append, List.tail_cons]
    rw [List.nodup_append] at htail ⊢
    refine ⟨List.nodup_reverse.mpr htail.1, List.nodup_singleton v, fun a ha b hb ↦ ?_⟩
    exact htail.2.2 a (List.mem_reverse.mp ha) b hb

private theorem length_le_of_nodup_arrows_subset {D : Digraph V} {u v u' v' : V}
    {p : TauCeti.ArrowWalk D.AdjHom u v} {q : TauCeti.ArrowWalk D.AdjHom u' v'}
    (hp : p.arrows.Nodup) (hsub : p.arrows ⊆ q.arrows) : p.length ≤ q.length := by
  classical
  rw [← TauCeti.ArrowWalk.length_arrows p, ← TauCeti.ArrowWalk.length_arrows q]
  exact (hp.subperm hsub).length_le

end Helpers

section ExtendedDistance
variable {V : Type*}

/-- The extended directed distance from `u` to `v` in a digraph `D`: the infimum in `ℕ∞` of the
lengths of all directed walks from `u` to `v`, equal to `⊤` when `v` is not reachable from `u`. -/
noncomputable def edist (D : Digraph V) (u v : V) : ℕ∞ :=
  ⨅ p : TauCeti.ArrowWalk D.AdjHom u v, (p.length : ℕ∞)

/-- Definitional unfolding of `Digraph.edist`. -/
lemma edist_def (D : Digraph V) (u v : V) :
    D.edist u v = ⨅ p : TauCeti.ArrowWalk D.AdjHom u v, (p.length : ℕ∞) := rfl

/-- The extended directed distance from `u` to `v` is at most the length of any directed walk
from `u` to `v`. -/
theorem edist_le_length {D : Digraph V} {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) :
    D.edist u v ≤ p.length :=
  iInf_le (fun p : TauCeti.ArrowWalk D.AdjHom u v ↦ (p.length : ℕ∞)) p

/-- The extended directed distance from `u` to `v` is `0` if and only if `u = v`. -/
@[simp] theorem edist_eq_zero_iff {D : Digraph V} {u v : V} : D.edist u v = 0 ↔ u = v := by
  rw [edist_def, ENat.iInf_eq_zero]
  constructor
  · rintro ⟨p, hp⟩
    exact @Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ u v p (Nat.cast_eq_zero.mp hp)
  · rintro rfl
    exact ⟨TauCeti.ArrowWalk.nil u, rfl⟩

/-- The extended directed distance from a vertex to itself is `0`. -/
@[simp] theorem edist_self (D : Digraph V) (v : V) : D.edist v v = 0 :=
  edist_eq_zero_iff.mpr rfl

/-- Distinct vertices have positive extended directed distance. -/
theorem edist_pos_of_ne {D : Digraph V} {u v : V} (hne : u ≠ v) : 0 < D.edist u v :=
  pos_iff_ne_zero.mpr (edist_eq_zero_iff.not.mpr hne)

/-- If `D` has an arc from `u` to `v`, then `D.edist u v ≤ 1`. -/
theorem edist_le_of_adj {D : Digraph V} {u v : V} (h : D.Adj u v) : D.edist u v ≤ 1 := by
  simpa using edist_le_length ((TauCeti.ArrowWalk.nil u).cons ⟨h⟩)

/-- If `D` has an arc from `u` to `v` with `u ≠ v`, then `D.edist u v = 1`. -/
theorem edist_eq_one_of_adj_of_ne {D : Digraph V} {u v : V} (h : D.Adj u v) (hne : u ≠ v) :
    D.edist u v = 1 :=
  le_antisymm (edist_le_of_adj h) (Order.one_le_iff_pos.mpr (edist_pos_of_ne hne))

/-- The extended directed distance from `u` to `v` is finite if and only if `v` is reachable from
`u` via `Relation.ReflTransGen D.Adj`. -/
theorem edist_ne_top_iff_reflTransGen {D : Digraph V} {u v : V} :
    D.edist u v ≠ ⊤ ↔ ReflTransGen D.Adj u v := by
  rw [edist_def, ENat.iInf_natCast_ne_top, nonempty_arrowWalk_iff_reflTransGen]

/-- The extended directed distance from `u` to `v` is `⊤` if and only if `v` is not reachable from
`u` via `Relation.ReflTransGen D.Adj`. -/
theorem edist_eq_top_iff_not_reflTransGen {D : Digraph V} {u v : V} :
    D.edist u v = ⊤ ↔ ¬ ReflTransGen D.Adj u v := by
  rw [← not_iff_not, not_not]
  exact edist_ne_top_iff_reflTransGen

/-- Whenever `D.edist u v ≠ ⊤`, the extended directed distance is attained by some directed walk. -/
theorem exists_arrowWalk_length_eq_edist_of_ne_top {D : Digraph V} {u v : V}
    (h : D.edist u v ≠ ⊤) :
    ∃ p : TauCeti.ArrowWalk D.AdjHom u v, (p.length : ℕ∞) = D.edist u v := by
  have : Nonempty (TauCeti.ArrowWalk D.AdjHom u v) :=
    nonempty_arrowWalk_iff_reflTransGen.mpr (edist_ne_top_iff_reflTransGen.mp h)
  exact ENat.exists_eq_iInf (fun p : TauCeti.ArrowWalk D.AdjHom u v ↦ (p.length : ℕ∞))

/-- For `n : ℕ`, `D.edist u v ≤ n` holds if and only if there is a directed walk from `u` to `v`
of length at most `n`. -/
theorem edist_le_iff_exists_arrowWalk {D : Digraph V} {u v : V} {n : ℕ} :
    D.edist u v ≤ n ↔ ∃ p : TauCeti.ArrowWalk D.AdjHom u v, p.length ≤ n := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hp⟩ ↦ (edist_le_length p).trans (Nat.cast_le.mpr hp)⟩
  have hne : D.edist u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) h
  obtain ⟨p, hp⟩ := exists_arrowWalk_length_eq_edist_of_ne_top hne
  exact ⟨p, Nat.cast_le.mp (hp.trans_le h)⟩

/-- For `n : ℕ`, `D.edist u v ≤ n` holds if and only if there is a simple directed path
(`TauCeti.ArrowWalk.IsPath`) from `u` to `v` of length at most `n`. -/
theorem edist_le_iff_exists_isPath {D : Digraph V} {u v : V} {n : ℕ} :
    D.edist u v ≤ n ↔ ∃ p : TauCeti.ArrowWalk D.AdjHom u v, p.IsPath ∧ p.length ≤ n := by
  rw [edist_le_iff_exists_arrowWalk]
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨p, _, hp⟩ ↦ ⟨p, hp⟩⟩
  obtain ⟨p', hp', hsub⟩ := p.exists_isPath_arrows_subset
  exact ⟨p', hp', (length_le_of_nodup_arrows_subset hp'.nodup_arrows hsub).trans hp⟩

/-- Whenever `D.edist u v = (n : ℕ∞)`, there is a simple directed path from `u` to `v` of exact
length `n`. -/
theorem exists_isPath_length_eq_of_edist_eq_coe {D : Digraph V} {u v : V} {n : ℕ}
    (h : D.edist u v = n) :
    ∃ p : TauCeti.ArrowWalk D.AdjHom u v, p.IsPath ∧ p.length = n := by
  obtain ⟨p, hp, hle⟩ := edist_le_iff_exists_isPath.mp h.le
  have hge : n ≤ p.length := Nat.cast_le.mp (h ▸ edist_le_length p)
  exact ⟨p, hp, le_antisymm hle hge⟩

/-- The extended directed distance from `u` to `v` equals `1` if and only if `D.Adj u v` and
`u ≠ v`. -/
theorem edist_eq_one_iff {D : Digraph V} {u v : V} : D.edist u v = 1 ↔ D.Adj u v ∧ u ≠ v := by
  refine ⟨fun h ↦ ?_, fun ⟨hadj, hne⟩ ↦ edist_eq_one_of_adj_of_ne hadj hne⟩
  have hne : u ≠ v := by
    rintro rfl
    simp at h
  obtain ⟨p, -, hp⟩ := exists_isPath_length_eq_of_edist_eq_coe (n := 1) (by simpa using h)
  cases p with
  | nil => simp at hp
  | @cons x _ q e =>
    have hq : TauCeti.ArrowWalk.length q = 0 := by simpa using hp
    have hux : u = x := @Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ u x q hq
    exact ⟨hux ▸ e.down, hne⟩

/-- In a loopless digraph, `D.edist u v = 1` holds if and only if `D.Adj u v`. -/
theorem IsLoopless.edist_eq_one_iff_adj {D : Digraph V} (hD : D.IsLoopless) {u v : V} :
    D.edist u v = 1 ↔ D.Adj u v :=
  edist_eq_one_iff.trans ⟨And.left, fun h ↦ ⟨h, hD.ne_of_adj h⟩⟩

/-- **Directed triangle inequality**: `D.edist u w ≤ D.edist u v + D.edist v w`. -/
theorem edist_triangle (D : Digraph V) (u v w : V) : D.edist u w ≤ D.edist u v + D.edist v w := by
  rw [edist_def, edist_def]
  refine ENat.le_iInf_add_iInf fun p q ↦ ?_
  rw [← Nat.cast_add, ← @Quiver.Path.length_comp V ⟨D.AdjHom⟩ u v p w q]
  exact edist_le_length (p.comp q)

/-- Digraph homomorphisms do not increase extended directed distance. -/
theorem Hom.edist_le {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Hom E) (u v : V) :
    E.edist (φ u) (φ v) ≤ D.edist u v := by
  rw [edist_def]
  refine le_iInf fun p ↦ ?_
  rw [← φ.length_mapArrowWalk p]
  exact edist_le_length (φ.mapArrowWalk p)

/-- Extended directed distance is antitone with respect to spanning subdigraph inclusion. -/
@[gcongr] theorem edist_anti {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (u v : V) :
    D₂.edist u v ≤ D₁.edist u v :=
  Hom.edist_le (⟨id, fun hadj ↦ h hadj⟩ : D₁.Hom D₂) u v

/-- Reversing all arcs swaps the arguments of `Digraph.edist`. -/
theorem edist_reverse (D : Digraph V) (u v : V) : D.reverse.edist u v = D.edist v u := by
  have hle : ∀ (E : Digraph V) (x y : V), E.reverse.edist x y ≤ E.edist y x := by
    intro E x y
    rw [edist_def]
    refine le_iInf fun p ↦ ?_
    rw [← length_reverseArrowWalk p]
    exact edist_le_length (reverseArrowWalk p)
  exact le_antisymm (hle D u v) (by simpa [reverse_reverse] using hle D.reverse v u)

/-- Digraph isomorphisms preserve extended directed distance. -/
theorem Iso.edist_eq {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (u v : V) :
    E.edist (φ u) (φ v) = D.edist u v :=
  le_antisymm (Hom.edist_le φ.toRelEmbedding.toRelHom u v) <| by
    simpa using Hom.edist_le φ.symm.toRelEmbedding.toRelHom (φ u) (φ v)

/-- In the empty digraph `⊥`, distinct vertices are at extended distance `⊤`. -/
theorem edist_bot_of_ne {u v : V} (hne : u ≠ v) : (⊥ : Digraph V).edist u v = ⊤ := by
  rw [edist_eq_top_iff_not_reflTransGen]
  intro h
  cases h with
  | refl => exact hne rfl
  | tail _ hadj => exact hadj

end ExtendedDistance

section ExtendedDigirth
variable {V : Type*}

/-- The extended digirth (directed girth) of a digraph `D`: the infimum in `ℕ∞` of the lengths of
all directed cycles (`TauCeti.ArrowWalk.IsCycle`) in `D`, equal to `⊤` when `D` is acyclic. -/
noncomputable def egirth (D : Digraph V) : ℕ∞ :=
  ⨅ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v) (_ : c.IsCycle), (c.length : ℕ∞)

/-- Definitional unfolding of `Digraph.egirth`. -/
lemma egirth_def (D : Digraph V) :
    D.egirth = ⨅ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v) (_ : c.IsCycle), (c.length : ℕ∞) :=
  rfl

/-- Lower-bound characterization of `Digraph.egirth`: `n ≤ D.egirth` if and only if every directed
cycle in `D` has length at least `n`. -/
theorem le_egirth_iff {D : Digraph V} {n : ℕ∞} :
    n ≤ D.egirth ↔ ∀ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v), c.IsCycle → n ≤ c.length := by
  simp only [egirth_def, le_iInf_iff]

/-- The extended digirth of a digraph is at most the length of any directed cycle in it. -/
theorem egirth_le_length_of_isCycle {D : Digraph V} {v : V} {c : TauCeti.ArrowWalk D.AdjHom v v}
    (hc : c.IsCycle) : D.egirth ≤ c.length :=
  le_egirth_iff.mp le_rfl v c hc

/-- Every digraph has extended digirth at least `1`. -/
theorem one_le_egirth (D : Digraph V) : 1 ≤ D.egirth :=
  le_egirth_iff.mpr fun _ c hc ↦ by exact_mod_cast ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1

/-- Every directed cycle in a loopless digraph has length at least `2`. -/
theorem IsLoopless.two_le_length_of_isCycle {D : Digraph V} (hD : D.IsLoopless) {v : V}
    {c : TauCeti.ArrowWalk D.AdjHom v v} (hc : c.IsCycle) : 2 ≤ c.length := by
  have hpos : 0 < c.length := ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1
  cases c with
  | nil => exact (Nat.lt_irrefl 0 hpos).elim
  | @cons x _ p e =>
    cases p with
    | nil => exact (hD v e.down).elim
    | cons q _ =>
      change 2 ≤ TauCeti.ArrowWalk.length q + 1 + 1
      omega

/-- Every loopless digraph has extended digirth at least `2`. -/
theorem IsLoopless.two_le_egirth {D : Digraph V} (hD : D.IsLoopless) : 2 ≤ D.egirth :=
  le_egirth_iff.mpr fun _ _ hc ↦ by exact_mod_cast hD.two_le_length_of_isCycle hc

/-- Every closed directed walk of positive length contains a directed cycle at the same base vertex
of length at most the length of the walk. -/
theorem exists_isCycle_length_le_of_closed_walk {D : Digraph V} {v : V}
    (p : TauCeti.ArrowWalk D.AdjHom v v) (hp : 0 < p.length) :
    ∃ c : TauCeti.ArrowWalk D.AdjHom v v, c.IsCycle ∧ c.length ≤ p.length := by
  obtain ⟨c, hc, hsub⟩ := p.exists_isCycle_arrows_subset hp
  exact ⟨c, hc, length_le_of_nodup_arrows_subset hc.nodup_arrows hsub⟩

/-- The extended digirth of `D` is at most the length of any positive-length closed directed walk
in `D`. -/
theorem egirth_le_length_of_closed_walk {D : Digraph V} {v : V}
    (p : TauCeti.ArrowWalk D.AdjHom v v) (hp : 0 < p.length) : D.egirth ≤ p.length := by
  obtain ⟨c, hc, hlen⟩ := exists_isCycle_length_le_of_closed_walk p hp
  exact (egirth_le_length_of_isCycle hc).trans (Nat.cast_le.mpr hlen)

/-- A digraph has infinite extended digirth (`D.egirth = ⊤`) if and only if it is acyclic. -/
@[simp] theorem egirth_eq_top_iff_isAcyclic {D : Digraph V} : D.egirth = ⊤ ↔ D.IsAcyclic := by
  rw [eq_top_iff, le_egirth_iff, isAcyclic_iff_not_exists_isCycle]
  simp only [top_le_iff, ENat.natCast_ne_top, imp_false, not_exists]

/-- A digraph has finite extended digirth (`D.egirth ≠ ⊤`) if and only if it is not acyclic. -/
theorem egirth_ne_top_iff_not_isAcyclic {D : Digraph V} : D.egirth ≠ ⊤ ↔ ¬ D.IsAcyclic :=
  egirth_eq_top_iff_isAcyclic.not

/-- Whenever `D.egirth ≠ ⊤`, there exists a directed cycle in `D` whose length equals `D.egirth`. -/
theorem exists_isCycle_length_eq_egirth_of_ne_top {D : Digraph V} (h : D.egirth ≠ ⊤) :
    ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v), c.IsCycle ∧ (c.length : ℕ∞) = D.egirth := by
  let S := Σ v : V, {c : TauCeti.ArrowWalk D.AdjHom v v // c.IsCycle}
  have heg : D.egirth = ⨅ x : S, (x.2.1.length : ℕ∞) := by
    simp only [egirth_def, iInf_sigma', iInf_subtype', S]
  rw [heg] at h ⊢
  have : Nonempty S := ENat.iInf_natCast_ne_top.mp h
  obtain ⟨⟨v, c, hc⟩, hlen⟩ := ENat.exists_eq_iInf (fun x : S ↦ (x.2.1.length : ℕ∞))
  exact ⟨v, c, hc, hlen⟩

/-- For `n : ℕ`, `D.egirth ≤ n` holds if and only if `D` contains a directed cycle of length at
most `n`. -/
theorem egirth_le_iff_exists_isCycle {D : Digraph V} {n : ℕ} :
    D.egirth ≤ n ↔ ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v), c.IsCycle ∧ c.length ≤ n := by
  refine ⟨fun h ↦ ?_, fun ⟨v, c, hc, hlen⟩ ↦
    (egirth_le_length_of_isCycle hc).trans (Nat.cast_le.mpr hlen)⟩
  have hne : D.egirth ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) h
  obtain ⟨v, c, hc, hlen⟩ := exists_isCycle_length_eq_egirth_of_ne_top hne
  exact ⟨v, c, hc, Nat.cast_le.mp (hlen.trans_le h)⟩

/-- For `n : ℕ`, `n < D.egirth` holds if and only if every directed cycle in `D` has length
strictly greater than `n`. -/
theorem lt_egirth_iff {D : Digraph V} {n : ℕ} :
    (n : ℕ∞) < D.egirth ↔
      ∀ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v), c.IsCycle → n < c.length := by
  rw [← not_le, egirth_le_iff_exists_isCycle]
  push Not
  rfl

/-- An injective digraph homomorphism `φ : D.Hom E` satisfies `E.egirth ≤ D.egirth`. -/
theorem Hom.egirth_le_of_injective {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Hom E)
    (hinj : Injective φ) : E.egirth ≤ D.egirth := by
  rw [le_egirth_iff]
  intro v c hc
  have hmap : (φ.mapArrowWalk c).IsCycle := by
    rw [TauCeti.ArrowWalk.isCycle_def] at hc ⊢
    refine ⟨by rw [φ.length_mapArrowWalk]; exact hc.1, ?_⟩
    rw [φ.vertices_mapArrowWalk, ← List.map_tail]
    exact hc.2.map hinj
  rw [← φ.length_mapArrowWalk c]
  exact egirth_le_length_of_isCycle hmap

/-- Extended digirth is antitone with respect to spanning subdigraph inclusion. -/
@[gcongr] theorem egirth_anti {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) : D₂.egirth ≤ D₁.egirth :=
  Hom.egirth_le_of_injective (⟨id, fun hadj ↦ h hadj⟩ : D₁.Hom D₂) injective_id

/-- Inducing a subdigraph on `S` cannot decrease the extended digirth. -/
theorem egirth_le_egirth_induce (D : Digraph V) (S : Set V) : D.egirth ≤ (D.induce S).egirth :=
  Hom.egirth_le_of_injective (⟨Subtype.val, fun hadj ↦ induce_adj.mp hadj⟩ : (D.induce S).Hom D)
    Subtype.val_injective

/-- Arc reversal preserves the extended digirth. -/
theorem egirth_reverse (D : Digraph V) : D.reverse.egirth = D.egirth := by
  have hle : ∀ E : Digraph V, E.reverse.egirth ≤ E.egirth := by
    intro E
    rw [le_egirth_iff]
    intro v c hc
    rw [← length_reverseArrowWalk c]
    exact egirth_le_length_of_isCycle (isCycle_reverseArrowWalk hc)
  exact le_antisymm (hle D) (by simpa [reverse_reverse] using hle D.reverse)

/-- Digraph isomorphisms preserve the extended digirth. -/
theorem Iso.egirth_eq {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    E.egirth = D.egirth :=
  le_antisymm (Hom.egirth_le_of_injective φ.toRelEmbedding.toRelHom φ.injective)
    (Hom.egirth_le_of_injective φ.symm.toRelEmbedding.toRelHom φ.symm.injective)

/-- The empty digraph `⊥` has extended digirth `⊤`. -/
@[simp] theorem egirth_bot : (⊥ : Digraph V).egirth = ⊤ :=
  egirth_eq_top_iff_isAcyclic.mpr isAcyclic_bot

/-- For `1 ≤ t`, `D` admits a directed cycle (`TauCeti.ArrowWalk.IsCycle`) of length `t` if and
only if `D` admits an `IndexedCycle` of length `t`. -/
theorem exists_isCycle_length_eq_iff_nonempty_indexedCycle {D : Digraph V} {t : ℕ} (ht : 1 ≤ t) :
    (∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v), c.IsCycle ∧ c.length = t) ↔
      Nonempty (D.IndexedCycle t) := by
  constructor
  · rintro ⟨v, c, hc, rfl⟩
    obtain ⟨_, hnodup⟩ := (TauCeti.ArrowWalk.isCycle_def c).mp hc
    have hclen : c.vertices.length = c.length + 1 :=
      @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ v v c
    have htlen : c.vertices.tail.length = c.length := by
      rw [List.length_tail, hclen]; omega
    have hchain := List.isChain_iff_getElem.mp (isChain_vertices c)
    refine ⟨⟨fun i ↦ c.vertices.tail[i.val]'(by omega), ?_, fun i ↦ ?_⟩⟩
    · intro i j hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij)
    · have hi : i.val < c.length := i.isLt
      simp only [List.getElem_tail]
      by_cases hlast : i.val + 1 < c.length
      · have hmod : (i.val + 1) % c.length = i.val + 1 := Nat.mod_eq_of_lt hlast
        simpa only [hmod] using hchain (i.val + 1) (by omega)
      · have hieq : i.val + 1 = c.length := by omega
        have hmod : (i.val + 1) % c.length = 0 := by rw [hieq, Nat.mod_self]
        have hne : c.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ v v c
        have h0 : c.vertices[0]'(by omega) = v :=
          @Quiver.Path.getElem_vertices_zero V ⟨D.AdjHom⟩ v v c
        have hlastv : c.vertices[c.length]'(by omega) = v := by
          have hgl := @Quiver.Path.vertices_getLast V ⟨D.AdjHom⟩ v v c hne
          rw [List.getLast_eq_getElem] at hgl
          simpa [hclen] using hgl
        have h01 : D.Adj v (c.vertices[1]'(by omega)) := by
          have := hchain 0 (by omega)
          rwa [h0] at this
        have hidx1 : c.vertices[i.val + 1]'(by omega) = v := by
          simpa only [hieq] using hlastv
        have hidx2 : c.vertices[(i.val + 1) % c.length + 1]'(by omega) =
            c.vertices[1]'(by omega) := by
          simp only [hmod, Nat.zero_add]
        rw [hidx1, hidx2]
        exact h01
  · rintro ⟨C⟩
    have ht0 : 0 < t := ht
    let f : Fin (t + 1) → V := fun i ↦ C.vertex ⟨i.val % t, Nat.mod_lt _ ht0⟩
    let l : List V := List.ofFn f
    have hl_len : l.length = t + 1 := List.length_ofFn
    have hl_get : ∀ (k : ℕ) (hk : k < l.length),
        l[k] = C.vertex ⟨k % t, Nat.mod_lt _ ht0⟩ := fun k hk ↦ by
      change (List.ofFn f)[k]'(by omega) = f ⟨k, by omega⟩
      exact List.getElem_ofFn (by omega)
    have hl_chain : l.IsChain D.Adj := by
      rw [List.isChain_iff_getElem]
      intro k hk
      have hkt : k < t := by omega
      rw [hl_get k (by omega), hl_get (k + 1) hk]
      have hmod : (⟨k % t, Nat.mod_lt _ ht0⟩ : Fin t) = ⟨k, hkt⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hkt)
      rw [hmod]
      exact C.adj_step ⟨k, hkt⟩
    have hl_head : l.head? = some (C.vertex ⟨0, ht0⟩) := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), hl_get 0 (by omega)]
      simp only [Nat.zero_mod]
    have hl_last : l.getLast? = some (C.vertex ⟨0, ht0⟩) := by
      rw [List.getLast?_eq_getElem?, hl_len, Nat.add_sub_cancel,
        List.getElem?_eq_getElem (by omega : t < l.length), hl_get t (by omega)]
      simp only [Nat.mod_self]
    let c : TauCeti.ArrowWalk D.AdjHom (C.vertex ⟨0, ht0⟩) (C.vertex ⟨0, ht0⟩) :=
      (arrowWalkEquiv D (C.vertex ⟨0, ht0⟩) (C.vertex ⟨0, ht0⟩)).symm
        ⟨l, hl_chain, hl_head, hl_last⟩
    have hc_verts : c.vertices = l := vertices_arrowWalkEquiv_symm_apply _
    have hc_len : c.length = t := by
      have h : c.vertices.length = c.length + 1 :=
        @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ _ _ c
      rw [hc_verts, hl_len] at h
      omega
    have htail_eq :
        l.tail = List.ofFn (fun i : Fin t ↦ C.vertex ⟨(i.val + 1) % t, Nat.mod_lt _ ht0⟩) := by
      refine List.ext_getElem (by simp [hl_len]) fun i hi₁ hi₂ ↦ ?_
      rw [List.length_ofFn] at hi₂
      rw [List.getElem_tail, hl_get (i + 1) (by omega), List.getElem_ofFn]
    have hsucc_inj : Injective (fun i : Fin t ↦ (⟨(i.val + 1) % t, Nat.mod_lt _ ht0⟩ : Fin t)) := by
      intro i j hij
      have hval : (i.val + 1) % t = (j.val + 1) % t := congrArg Fin.val hij
      have hi := i.isLt
      have hj := j.isLt
      ext
      by_cases hil : i.val + 1 < t <;> by_cases hjl : j.val + 1 < t
      · rw [Nat.mod_eq_of_lt hil, Nat.mod_eq_of_lt hjl] at hval; omega
      · rw [Nat.mod_eq_of_lt hil, show j.val + 1 = t by omega, Nat.mod_self] at hval; omega
      · rw [show i.val + 1 = t by omega, Nat.mod_self, Nat.mod_eq_of_lt hjl] at hval; omega
      · omega
    have hc_nodup : c.vertices.tail.Nodup := by
      rw [hc_verts, htail_eq]
      exact List.nodup_ofFn.mpr (C.injective.comp hsucc_inj)
    exact ⟨C.vertex ⟨0, ht0⟩, c,
      (TauCeti.ArrowWalk.isCycle_def c).mpr ⟨by omega, hc_nodup⟩, hc_len⟩

/-- `D.egirth ≤ (l : ℕ∞)` holds if and only if `D` contains a directed cycle of length at most `l`
in the sense of `Digraph.HasDirectedCycleOfLengthLe`. -/
theorem egirth_le_natCast_iff_hasDirectedCycleOfLengthLe {D : Digraph V} {l : ℕ} :
    D.egirth ≤ (l : ℕ∞) ↔ D.HasDirectedCycleOfLengthLe l := by
  rw [egirth_le_iff_exists_isCycle, hasDirectedCycleOfLengthLe_iff]
  constructor
  · rintro ⟨v, c, hc, hlen⟩
    have hpos : 1 ≤ c.length := ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1
    exact ⟨c.length, hpos, hlen,
      (exists_isCycle_length_eq_iff_nonempty_indexedCycle hpos).mp ⟨v, c, hc, rfl⟩⟩
  · rintro ⟨t, ht1, htl, hC⟩
    obtain ⟨v, c, hc, hlen⟩ := (exists_isCycle_length_eq_iff_nonempty_indexedCycle ht1).mpr hC
    exact ⟨v, c, hc, hlen ▸ htl⟩

/-- **Arc-distance digirth bound**: if `D` contains an arc `(u, v)`, then
`D.egirth ≤ 1 + D.edist v u`. -/
theorem egirth_le_one_add_edist_of_adj {D : Digraph V} {u v : V} (h : D.Adj u v) :
    D.egirth ≤ 1 + D.edist v u := by
  rw [edist_def, ENat.add_iInf]
  refine le_iInf fun p ↦ ?_
  have hle := egirth_le_length_of_closed_walk (p.cons ⟨h⟩) (Nat.succ_pos _)
  have hcast : (((p.cons ⟨h⟩).length : ℕ) : ℕ∞) = 1 + (p.length : ℕ∞) := by
    change ((p.length + 1 : ℕ) : ℕ∞) = 1 + (p.length : ℕ∞)
    rw [Nat.cast_add, Nat.cast_one, add_comm]
  exact hcast ▸ hle

end ExtendedDigirth

section Witnesses

/-- Nontrivial witness on `Fin 3`: the directed 3-cycle `0 → 1 → 2 → 0` is loopless, has extended
digirth `3`, and satisfies `edist 0 1 = 1`, `edist 0 2 = 2`, and `edist 2 0 = 1`. -/
theorem exists_fin_three_egirth_three_and_edist :
    ∃ D : Digraph (Fin 3), D.IsLoopless ∧ D.egirth = 3 ∧
      D.edist 0 1 = 1 ∧ D.edist 0 2 = 2 ∧ D.edist 2 0 = 1 := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ v = u + 1⟩
  have hloop : D.IsLoopless := by
    intro v
    change v ≠ v + 1
    fin_cases v <;> decide
  have h01 : D.edist 0 1 = 1 := edist_eq_one_of_adj_of_ne rfl (by decide)
  have h20 : D.edist 2 0 = 1 := edist_eq_one_of_adj_of_ne rfl (by decide)
  have h02 : D.edist 0 2 = 2 := by
    refine le_antisymm ?_ ?_
    · let p : TauCeti.ArrowWalk D.AdjHom 0 2 :=
        ((TauCeti.ArrowWalk.nil 0).cons ⟨(rfl : (1 : Fin 3) = 0 + 1)⟩).cons
          ⟨(rfl : (2 : Fin 3) = 1 + 1)⟩
      exact (edist_le_length p).trans_eq rfl
    · by_contra hlt
      have hle1 : D.edist 0 2 ≤ 1 := by
        have hlt' : D.edist 0 2 < (2 : ℕ) := lt_of_not_ge hlt
        exact Order.le_of_lt_add_one hlt'
      obtain ⟨p, hp⟩ := edist_le_iff_exists_arrowWalk.mp hle1
      cases p with
      | @cons x _ q e =>
        have hq : TauCeti.ArrowWalk.length q = 0 := by
          change TauCeti.ArrowWalk.length q + 1 ≤ 1 at hp
          omega
        have hx : (0 : Fin 3) = x := @Quiver.Path.eq_of_length_zero (Fin 3) ⟨D.AdjHom⟩ 0 x q hq
        have hadj : D.Adj 0 2 := hx ▸ e.down
        exact absurd hadj (by decide : ¬ (2 : Fin 3) = 0 + 1)
  have heg : D.egirth = 3 := by
    refine le_antisymm ?_ ?_
    · have hle := egirth_le_one_add_edist_of_adj (D := D) (u := 2) (v := 0) rfl
      rw [h02] at hle
      exact hle
    · rw [le_egirth_iff]
      intro v c hc
      have h2 : 2 ≤ c.length := hloop.two_le_length_of_isCycle hc
      have hne2 : c.length ≠ 2 := by
        intro hlen
        cases c with
        | nil => simp at hlen
        | @cons x _ p e =>
          cases p with
          | nil => simp at hlen
          | @cons y _ q e' =>
            have hq : TauCeti.ArrowWalk.length q = 0 := by
              change TauCeti.ArrowWalk.length q + 1 + 1 = 2 at hlen
              omega
            have hvy : v = y := @Quiver.Path.eq_of_length_zero (Fin 3) ⟨D.AdjHom⟩ v y q hq
            have h1 : x = v + 1 := hvy ▸ e'.down
            have h2' : v = x + 1 := e.down
            rw [h1] at h2'
            fin_cases v <;> exact absurd h2' (by decide)
      exact_mod_cast show 3 ≤ c.length by omega
  exact ⟨D, hloop, heg, h01, h02, h20⟩

/-- On the nontrivial carrier `Fin 3`, the empty digraph `⊥` has infinite extended digirth and
infinite extended directed distance between distinct vertices. -/
theorem egirth_bot_fin_three_and_edist_bot_fin_three :
    (⊥ : Digraph (Fin 3)).egirth = ⊤ ∧ (⊥ : Digraph (Fin 3)).edist 0 1 = ⊤ :=
  ⟨egirth_bot, edist_bot_of_ne (by decide)⟩

/-- Sharpness witness on `Fin 2`: without `IsLoopless`, a digraph with a self-loop attains
extended digirth `1`. -/
theorem exists_fin_two_not_isLoopless_egirth_one :
    ∃ D : Digraph (Fin 2), ¬ D.IsLoopless ∧ D.egirth = 1 := by
  let D : Digraph (Fin 2) := ⟨fun u v ↦ u = 0 ∧ v = 0⟩
  refine ⟨D, fun h ↦ h 0 ⟨rfl, rfl⟩, le_antisymm ?_ (one_le_egirth D)⟩
  have hc : ((TauCeti.ArrowWalk.nil (Q := D.AdjHom) (0 : Fin 2)).cons ⟨⟨rfl, rfl⟩⟩).IsCycle :=
    TauCeti.ArrowWalk.isCycle_loop (Q := D.AdjHom) ⟨⟨rfl, rfl⟩⟩
  simpa using egirth_le_length_of_isCycle hc

end Witnesses

end Digraph
