module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import TauCeti.Combinatorics.Digraph.ArrowWalk

/-!
# Backtrack Counting, Nonbacktracking Walks, and Backtrack-Downweighted Walk Recurrences

This module develops the general theory of backtrack multiplicity, nonbacktracking walks, and
backtrack-downweighted walk-counting matrices on directed graphs (`Digraph V`, permitting self-loops
as well as unidirectional and reciprocal arcs), uniting Bowen–Lanford nonbacktracking walk
enumeration with the parametric backtrack-downweighted walk recurrences of Arrigo–Higham–Noferini:

1. **Backtrack multiplicity and nonbacktracking walks (`TauCeti.ArrowWalk.backtrackCount`,
   `TauCeti.ArrowWalk.IsNonbacktracking`)**:
   classical-decidability-free recursive backtrack counting along any arrow family
   `Q : V → V → Type*`, the vertex-index cardinality identity
   `TauCeti.ArrowWalk.backtrackCount_eq_card_filter`, length bound
   `TauCeti.ArrowWalk.backtrackCount_le_length`, and equivalence between `IsNonbacktracking` and
   vanishing backtrack count.
2. **Walk reversal, fixed-length walk enumeration, and simple-graph adjacency bridge**:
   `SimpleGraph.adjMatrix_toDigraph`; converse walk reversal `Digraph.arrowWalkReverse` and
   `Digraph.arrowWalkReverseEquiv` reversing vertex lists while preserving length, backtrack count,
   and `IsNonbacktracking`; fixed-length walk subtype `Digraph.WalkOfLength` with peeling
   equivalences `Digraph.walkOfLengthZeroEquiv` and `Digraph.walkOfLengthSuccEquiv`, canonical
   `Fintype` instance, and matrix-power walk-counting formula `Digraph.adjMatrix_pow_apply`.
3. **Reciprocal adjacency, return-degree diagonal, and backtrack walk matrices**:
   `Digraph.recipAdjMatrix`, `Digraph.returnDegMatrix`, `Digraph.backtrackWalkMatrix`, and
   `Digraph.nonbacktrackingWalkMatrix`, with specialization laws at `θ = 0` and `θ = 1`, ring
   homomorphism functoriality, converse/transpose duality, and ordered-semiring monotonicity.
4. **Unconditional four-term right and left recurrences and structural specializations**:
   initial evaluations `Digraph.backtrackWalkMatrix_zero`, `Digraph.backtrackWalkMatrix_one`, and
   `Digraph.backtrackWalkMatrix_two`; unconditional order-$3$ four-term recurrences
   `Digraph.backtrackWalkMatrix_add_three` and `Digraph.backtrackWalkMatrix_add_three_left` over
   any `CommRing R` (requiring no `IsLoopless` hypothesis); Bowen–Lanford `θ = 0` specializations;
   three-term symmetric reductions (`Digraph.IsSymmetric.backtrackWalkMatrix_add_three`,
   `SimpleGraph.backtrackWalkMatrix_toDigraph_add_three`); oriented collapse to matrix powers
   (`Digraph.IsOriented.backtrackWalkMatrix_eq_pow`,
   `Digraph.IsOriented.nonbacktrackingWalkMatrix_eq_pow`); and strict separation witnesses on
   `Digraph.directedCycleTwo` over `ℚ`.

## Main declarations

- `TauCeti.ArrowWalk.backtrackCount`, `TauCeti.ArrowWalk.backtrackCount_eq_card_filter`,
  `TauCeti.ArrowWalk.backtrackCount_le_length`, `TauCeti.ArrowWalk.IsNonbacktracking`,
  `TauCeti.ArrowWalk.isNonbacktracking_iff_backtrackCount_eq_zero`
- `SimpleGraph.adjMatrix_toDigraph`
- `Digraph.arrowWalkReverse`, `Digraph.arrowWalkReverseEquiv`, `Digraph.WalkOfLength`,
  `Digraph.walkOfLengthZeroEquiv`, `Digraph.walkOfLengthSuccEquiv`,
  `Digraph.instFintypeWalkOfLength`, `Digraph.adjMatrix_pow_apply`
- `Digraph.recipAdjMatrix`, `Digraph.returnDegMatrix`, `Digraph.backtrackWalkMatrix`,
  `Digraph.nonbacktrackingWalkMatrix`, `Digraph.backtrackWalkMatrix_zero_weight`,
  `Digraph.backtrackWalkMatrix_one_weight`, `Digraph.map_backtrackWalkMatrix`,
  `Digraph.backtrackWalkMatrix_reverse`, `Digraph.nonbacktrackingWalkMatrix_reverse`,
  `Digraph.backtrackWalkMatrix_apply_nonneg`, `Digraph.backtrackWalkMatrix_apply_mono`
- `Digraph.backtrackWalkMatrix_zero`, `Digraph.backtrackWalkMatrix_one`,
  `Digraph.backtrackWalkMatrix_two`, `Digraph.backtrackWalkMatrix_add_three`,
  `Digraph.backtrackWalkMatrix_add_three_left`, `Digraph.nonbacktrackingWalkMatrix_zero`,
  `Digraph.nonbacktrackingWalkMatrix_one`, `Digraph.nonbacktrackingWalkMatrix_two`,
  `Digraph.nonbacktrackingWalkMatrix_add_three`, `Digraph.nonbacktrackingWalkMatrix_add_three_left`,
  `Digraph.IsSymmetric.backtrackWalkMatrix_add_three`,
  `SimpleGraph.backtrackWalkMatrix_toDigraph_add_three`,
  `Digraph.IsOriented.backtrackWalkMatrix_eq_pow`,
  `Digraph.IsOriented.nonbacktrackingWalkMatrix_eq_pow`,
  `Digraph.exists_directedCycleTwo_isNonbacktracking_witnesses`,
  `Digraph.directedCycleTwo_backtrackWalkMatrix_strict_separation`
-/

@[expose] public section

open Finset Function
open scoped Matrix

namespace TauCeti.ArrowWalk
section BacktrackCount
variable {V : Type*} {Q : V → V → Type*}

/-- The backtrack multiplicity of a directed walk `p` along an arrow family `Q`, defined
recursively without `[DecidableEq V]` by counting two-step subwalks `u → v → w` with `u = w`. -/
noncomputable def backtrackCount {s : V} : ∀ {t : V}, ArrowWalk Q s t → ℕ
  | _, @Quiver.Path.nil _ .(_) _ => 0
  | _, @Quiver.Path.cons _ .(_) _ _ w p₁ _ =>
    backtrackCount p₁ +
      match p₁ with
      | @Quiver.Path.nil _ .(_) _ => 0
      | @Quiver.Path.cons _ .(_) _ u _ _ _ =>
        @ite _ (u = w) (Classical.propDecidable (u = w)) 1 0

/-- The empty walk `nil s` has zero backtracks. -/
@[simp] theorem backtrackCount_nil (s : V) : (nil s : ArrowWalk Q s s).backtrackCount = 0 := rfl

/-- Any single-arrow walk `(nil s).cons e` has zero backtracks. -/
@[simp] theorem backtrackCount_singleton {s t : V} (e : Q s t) :
    ((nil s).cons e).backtrackCount = 0 := rfl

/-- Appending two consecutive arrows `e₁ : Q u v` and `e₂ : Q v w` increments `backtrackCount` by
`1` if `u = w` and `0` otherwise. -/
@[simp] theorem backtrackCount_cons_cons [DecidableEq V] {s u v w : V} (p : ArrowWalk Q s u)
    (e₁ : Q u v) (e₂ : Q v w) :
    ((p.cons e₁).cons e₂).backtrackCount =
      (p.cons e₁).backtrackCount + if u = w then 1 else 0 := by
  change (p.cons e₁).backtrackCount + @ite _ (u = w) (Classical.propDecidable (u = w)) 1 0 = _
  congr 1; split_ifs <;> rfl

/-- Appending `e₂ : Q v w` after `e₁ : Q u v` with `u = w` increases `backtrackCount` by `1`. -/
theorem backtrackCount_cons_cons_of_eq {s u v w : V} (p : ArrowWalk Q s u) (e₁ : Q u v)
    (e₂ : Q v w) (h : u = w) :
    ((p.cons e₁).cons e₂).backtrackCount = (p.cons e₁).backtrackCount + 1 := by
  classical simp [backtrackCount_cons_cons, h]

/-- Appending `e₂ : Q v w` after `e₁ : Q u v` with `u ≠ w` preserves `backtrackCount`. -/
theorem backtrackCount_cons_cons_of_ne {s u v w : V} (p : ArrowWalk Q s u) (e₁ : Q u v)
    (e₂ : Q v w) (h : u ≠ w) :
    ((p.cons e₁).cons e₂).backtrackCount = (p.cons e₁).backtrackCount := by
  classical simp [backtrackCount_cons_cons, h]

private lemma card_filter_backtrack_congr [DecidableEq V] {l₁ l₂ : List V} (h : l₁ = l₂) :
    #(univ.filter fun i : Fin l₁.length ↦
        ∃ hi : i.1 + 2 < l₁.length, l₁[i.1] = l₁[i.1 + 2]'hi) =
      #(univ.filter fun i : Fin l₂.length ↦
        ∃ hi : i.1 + 2 < l₂.length, l₂[i.1] = l₂[i.1 + 2]'hi) := by subst h; rfl

private lemma card_filter_backtrack_append [DecidableEq V] (l : List V) (hl : l ≠ []) (v w : V) :
    #(univ.filter fun i : Fin ((l ++ [v]) ++ [w]).length ↦
        ∃ hi : i.1 + 2 < ((l ++ [v]) ++ [w]).length,
          ((l ++ [v]) ++ [w])[i.1] = ((l ++ [v]) ++ [w])[i.1 + 2]'hi) =
      #(univ.filter fun i : Fin (l ++ [v]).length ↦
          ∃ hi : i.1 + 2 < (l ++ [v]).length, (l ++ [v])[i.1] = (l ++ [v])[i.1 + 2]'hi) +
        if l.getLast hl = w then 1 else 0 := by
  obtain ⟨m, hm⟩ : ∃ m, l.length = m + 1 :=
    ⟨l.length - 1, by have := List.length_pos_of_ne_nil hl; omega⟩
  have hlen1 : (l ++ [v]).length = m + 2 := by simp [hm]
  have hlen2 : ((l ++ [v]) ++ [w]).length = m + 3 := by simp [hm]
  rw [card_filter, card_filter]
  let f1 : Fin (m + 2) → ℕ := fun j ↦
    if ∃ hj : j.1 + 2 < (l ++ [v]).length, (l ++ [v])[j.1]'(by omega) = (l ++ [v])[j.1 + 2]'hj
    then 1 else 0
  let f2 : Fin (m + 3) → ℕ := fun j ↦
    if ∃ hj : j.1 + 2 < ((l ++ [v]) ++ [w]).length,
      ((l ++ [v]) ++ [w])[j.1]'(by omega) = ((l ++ [v]) ++ [w])[j.1 + 2]'hj
    then 1 else 0
  have hs1 : (∑ i : Fin (l ++ [v]).length,
      if ∃ hi : i.1 + 2 < (l ++ [v]).length, (l ++ [v])[i.1] = (l ++ [v])[i.1 + 2]'hi
      then 1 else 0) = ∑ j : Fin (m + 2), f1 j := by rw [← (finCongr hlen1).sum_comp]; rfl
  have hs2 : (∑ i : Fin ((l ++ [v]) ++ [w]).length,
      if ∃ hi : i.1 + 2 < ((l ++ [v]) ++ [w]).length,
        ((l ++ [v]) ++ [w])[i.1] = ((l ++ [v]) ++ [w])[i.1 + 2]'hi
      then 1 else 0) = ∑ j : Fin (m + 3), f2 j := by rw [← (finCongr hlen2).sum_comp]; rfl
  rw [hs1, hs2, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc (n := m + 1), Fin.sum_univ_castSucc (n := m)]
  have hf2_last : f2 (Fin.last (m + 2)) = 0 := by
    simp only [f2, Fin.val_last, hlen2]; split_ifs with h; · obtain ⟨hi, -⟩ := h; omega
    · rfl
  have hf2_pen : f2 (Fin.castSucc (Fin.last (m + 1))) = 0 := by
    simp only [f2, Fin.val_castSucc, Fin.val_last, hlen2]
    split_ifs with h; · obtain ⟨hi, -⟩ := h; omega
    · rfl
  have hf1_last : f1 (Fin.last (m + 1)) = 0 := by
    simp only [f1, Fin.val_last, hlen1]; split_ifs with h; · obtain ⟨hi, -⟩ := h; omega
    · rfl
  have hf1_pen : f1 (Fin.castSucc (Fin.last m)) = 0 := by
    simp only [f1, Fin.val_castSucc, Fin.val_last, hlen1]
    split_ifs with h; · obtain ⟨hi, -⟩ := h; omega
    · rfl
  have hf2_mid : f2 (Fin.castSucc (Fin.castSucc (Fin.last m))) =
      if l.getLast hl = w then 1 else 0 := by
    simp only [f2, Fin.val_castSucc, Fin.val_last]
    have hlt : m + 2 < ((l ++ [v]) ++ [w]).length := by omega
    have hleft : ((l ++ [v]) ++ [w])[m]'(by omega) = l.getLast hl := by
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
        List.getLast_eq_getElem]; congr 1; omega
    have hright : ((l ++ [v]) ++ [w])[m + 2]'hlt = w := by
      rw [List.getElem_append_right (by omega)]; simp [hlen1]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; obtain ⟨_, heq⟩ := h1; exact h2 (hleft.symm.trans (heq.trans hright))
    · exfalso; exact h1 ⟨hlt, hleft.trans (h2.trans hright.symm)⟩
    · rfl
  have hprefix : (∑ k : Fin m, f2 k.castSucc.castSucc.castSucc) =
      ∑ k : Fin m, f1 k.castSucc.castSucc := by
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [f1, f2, Fin.val_castSucc]
    have hk1 : k.1 + 2 < (l ++ [v]).length := by omega
    have hk2 : k.1 + 2 < ((l ++ [v]) ++ [w]).length := by omega
    have ha : ((l ++ [v]) ++ [w])[k.1]'(by omega) = (l ++ [v])[k.1]'(by omega) :=
      List.getElem_append_left (by omega)
    have hb : ((l ++ [v]) ++ [w])[k.1 + 2]'hk2 = (l ++ [v])[k.1 + 2]'hk1 :=
      List.getElem_append_left hk1
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; obtain ⟨_, hx⟩ := h1; exact h2 ⟨hk1, ha.symm.trans (hx.trans hb)⟩
    · exfalso; obtain ⟨_, hx⟩ := h2; exact h1 ⟨hk2, ha.trans (hx.trans hb.symm)⟩
    · rfl
  rw [hf2_last, hf2_pen, hf1_last, hf1_pen, hf2_mid, hprefix]; omega

/-- **Vertex-index characterization of backtrack multiplicity**: `p.backtrackCount` equals the
number of indices `i` along `p.vertices` satisfying `i + 2 < p.vertices.length` and
`p.vertices[i] = p.vertices[i + 2]`. -/
theorem backtrackCount_eq_card_filter [DecidableEq V] {s t : V} (p : ArrowWalk Q s t) :
    p.backtrackCount =
      #(univ.filter fun i : Fin p.vertices.length ↦
        ∃ hi : i.1 + 2 < p.vertices.length, p.vertices[i.1] = p.vertices[i.1 + 2]'hi) := by
  induction p with
  | nil =>
    change (nil s : ArrowWalk Q s s).backtrackCount =
      #(univ.filter fun i : Fin (nil s : ArrowWalk Q s s).vertices.length ↦
        ∃ hi : i.1 + 2 < (nil s : ArrowWalk Q s s).vertices.length, _)
    rw [backtrackCount_nil, eq_comm, card_eq_zero, filter_eq_empty_iff]
    rintro i - ⟨hi, -⟩; have hlen : (nil s : ArrowWalk Q s s).vertices.length = 1 := rfl; omega
  | @cons v w p₁ e₂ ih =>
    cases p₁ with
    | nil =>
      change ((nil s).cons e₂).backtrackCount =
        #(univ.filter fun i : Fin ((nil s).cons e₂).vertices.length ↦
          ∃ hi : i.1 + 2 < ((nil s).cons e₂).vertices.length, _)
      rw [backtrackCount_singleton, eq_comm, card_eq_zero, filter_eq_empty_iff]
      rintro i - ⟨hi, -⟩; have hlen : ((nil s).cons e₂).vertices.length = 2 := rfl; omega
    | @cons u _ q e₁ =>
      let q' : ArrowWalk Q s u := q
      let p₁' : ArrowWalk Q s v := q'.cons e₁
      let p₂' : ArrowWalk Q s w := p₁'.cons e₂
      change p₂'.backtrackCount =
        #(univ.filter fun i : Fin p₂'.vertices.length ↦
          ∃ hi : i.1 + 2 < p₂'.vertices.length, p₂'.vertices[i.1] = p₂'.vertices[i.1 + 2]'hi)
      have ih' : p₁'.backtrackCount =
          #(univ.filter fun i : Fin p₁'.vertices.length ↦
            ∃ hi : i.1 + 2 < p₁'.vertices.length,
              p₁'.vertices[i.1] = p₁'.vertices[i.1 + 2]'hi) := ih
      have hne : q'.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨Q⟩ s u q'
      have hlast : q'.vertices.getLast hne = u := @Quiver.Path.vertices_getLast V ⟨Q⟩ s u q' hne
      have hv1 : p₁'.vertices = q'.vertices ++ [v] := by rw [vertices_cons, List.concat_eq_append]
      have hv2 : p₂'.vertices = (q'.vertices ++ [v]) ++ [w] := by
        rw [vertices_cons, hv1, List.concat_eq_append]
      have happ := card_filter_backtrack_append q'.vertices hne v w
      rw [hlast] at happ
      rw [show p₂'.backtrackCount = p₁'.backtrackCount + if u = w then 1 else 0 from
          backtrackCount_cons_cons q' e₁ e₂,
        ih', card_filter_backtrack_congr hv1, card_filter_backtrack_congr hv2, happ]

/-- Definitional vertex-index characterization of `TauCeti.ArrowWalk.backtrackCount` under
`[DecidableEq V]`. -/
lemma backtrackCount_def [DecidableEq V] {s t : V} (p : ArrowWalk Q s t) :
    p.backtrackCount =
      #(univ.filter fun i : Fin p.vertices.length ↦
        ∃ hi : i.1 + 2 < p.vertices.length, p.vertices[i.1] = p.vertices[i.1 + 2]'hi) :=
  backtrackCount_eq_card_filter p

/-- The backtrack multiplicity of any directed walk is at most its length. -/
theorem backtrackCount_le_length {s t : V} (p : ArrowWalk Q s t) :
    p.backtrackCount ≤ p.length := by
  classical
  induction p with
  | nil => exact le_rfl
  | @cons _ w p₁ e₂ ih =>
    cases p₁ with
    | nil => exact Nat.zero_le 1
    | @cons u v q e₁ =>
      let q' : ArrowWalk Q s u := q
      have ih' : (q'.cons e₁).backtrackCount ≤ (q'.cons e₁).length := ih
      change ((q'.cons e₁).cons e₂).backtrackCount ≤ (q'.cons e₁).length + 1
      rw [backtrackCount_cons_cons]; split_ifs <;> omega

/-- A directed walk `p` is nonbacktracking if no two vertices separated by two steps along
`p.vertices` coincide. -/
def IsNonbacktracking {s t : V} (p : ArrowWalk Q s t) : Prop :=
  ∀ (i : ℕ) (hi : i + 2 < p.vertices.length), p.vertices[i]'(by omega) ≠ p.vertices[i + 2]'hi

/-- Definitional unfolding of `TauCeti.ArrowWalk.IsNonbacktracking`. -/
lemma isNonbacktracking_def {s t : V} (p : ArrowWalk Q s t) :
    p.IsNonbacktracking =
      ∀ (i : ℕ) (hi : i + 2 < p.vertices.length),
        p.vertices[i]'(by omega) ≠ p.vertices[i + 2]'hi := rfl

/-- Vertex-index characterization of `TauCeti.ArrowWalk.IsNonbacktracking`. -/
@[grind =] theorem isNonbacktracking_iff {s t : V} {p : ArrowWalk Q s t} :
    p.IsNonbacktracking ↔
      ∀ (i : ℕ) (hi : i + 2 < p.vertices.length),
        p.vertices[i]'(by omega) ≠ p.vertices[i + 2]'hi := .rfl

/-- Decidability of `IsNonbacktracking` when `V` has decidable equality. -/
instance instDecidableIsNonbacktracking [DecidableEq V] {s t : V} (p : ArrowWalk Q s t) :
    Decidable p.IsNonbacktracking :=
  decidable_of_iff
    (∀ i : Fin p.vertices.length, ∀ hi : i.1 + 2 < p.vertices.length,
      p.vertices[i.1] ≠ p.vertices[i.1 + 2]'hi)
    ⟨fun h i hi ↦ h ⟨i, by omega⟩ hi, fun h i hi ↦ h i.1 hi⟩

/-- A directed walk is nonbacktracking if and only if its backtrack multiplicity is zero. -/
theorem isNonbacktracking_iff_backtrackCount_eq_zero {s t : V} (p : ArrowWalk Q s t) :
    p.IsNonbacktracking ↔ p.backtrackCount = 0 := by
  classical
  rw [isNonbacktracking_iff, backtrackCount_eq_card_filter, card_eq_zero, filter_eq_empty_iff]
  exact ⟨fun h i _ ⟨hi, heq⟩ ↦ h i.1 hi heq, fun h i hi heq ↦ h (mem_univ ⟨i, by omega⟩) ⟨hi, heq⟩⟩

/-- The empty walk `nil s` is nonbacktracking. -/
@[simp] theorem isNonbacktracking_nil (s : V) : (nil s : ArrowWalk Q s s).IsNonbacktracking := by
  simp [isNonbacktracking_iff_backtrackCount_eq_zero]

/-- Every single-arrow walk `(nil s).cons e` is nonbacktracking. -/
@[simp] theorem isNonbacktracking_singleton {s t : V} (e : Q s t) :
    ((nil s).cons e).IsNonbacktracking := by
  simp [isNonbacktracking_iff_backtrackCount_eq_zero]

/-- A two-step extension `(p.cons e₁).cons e₂` (`e₁ : Q u v`, `e₂ : Q v w`) is nonbacktracking if
and only if `p.cons e₁` is nonbacktracking and `u ≠ w`. -/
@[simp] theorem isNonbacktracking_cons_cons {s u v w : V} (p : ArrowWalk Q s u)
    (e₁ : Q u v) (e₂ : Q v w) :
    ((p.cons e₁).cons e₂).IsNonbacktracking ↔ (p.cons e₁).IsNonbacktracking ∧ u ≠ w := by
  classical
  rw [isNonbacktracking_iff_backtrackCount_eq_zero, isNonbacktracking_iff_backtrackCount_eq_zero,
    backtrackCount_cons_cons]
  split_ifs with h <;> simp [h]

end BacktrackCount
end TauCeti.ArrowWalk

namespace SimpleGraph
section ToDigraphAdjMatrix

/-- The `(0, 1)`-adjacency matrix of the bidirected digraph `G.toDigraph` agrees with Mathlib's
`G.adjMatrix R`. -/
@[simp] theorem adjMatrix_toDigraph {V : Type*} (G : SimpleGraph V) (R : Type*) [Zero R] [One R]
    [DecidableRel G.Adj] : PaperLib.Digraph.adjMatrix G.toDigraph R = G.adjMatrix R := by
  classical
  ext u v
  simp only [PaperLib.Digraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply, toDigraph_adj]

end ToDigraphAdjMatrix
end SimpleGraph

namespace Digraph
open PaperLib.Digraph (adjMatrix adjMatrix_apply)
section WalkReversalAndCounting
variable {V : Type*}

/-- Reverse a directed walk `p : u ⟶* v` in `D` into a directed walk `v ⟶* u` in `D.reverse`. -/
def arrowWalkReverse (D : Digraph V) {u : V} :
    ∀ {v : V}, TauCeti.ArrowWalk D.AdjHom u v → TauCeti.ArrowWalk D.reverse.AdjHom v u
  | _, @Quiver.Path.nil _ .(_) _ => .nil u
  | _, @Quiver.Path.cons _ .(_) _ _ v q e =>
    TauCeti.ArrowWalk.comp (Q := D.reverse.AdjHom)
      ((TauCeti.ArrowWalk.nil v).cons ⟨reverse_adj.mpr e.down⟩)
      (D.arrowWalkReverse q)

/-- Reversing the empty walk `nil u` gives `nil u` in `D.reverse`. -/
@[simp] theorem arrowWalkReverse_nil (D : Digraph V) (u : V) :
    D.arrowWalkReverse (.nil u) = .nil u := rfl

/-- Reversing `q.cons e` prepends the reversed final arc in front of `D.arrowWalkReverse q`. -/
theorem arrowWalkReverse_cons (D : Digraph V) {u x v : V}
    (q : TauCeti.ArrowWalk D.AdjHom u x) (e : D.AdjHom x v) :
    D.arrowWalkReverse (q.cons e) =
      TauCeti.ArrowWalk.comp (Q := D.reverse.AdjHom)
        ((TauCeti.ArrowWalk.nil v).cons ⟨reverse_adj.mpr e.down⟩)
        (D.arrowWalkReverse q) := rfl

/-- The vertex list of `D.arrowWalkReverse p` is the reversal of `p.vertices`. -/
@[simp] theorem vertices_arrowWalkReverse (D : Digraph V) {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) :
    (D.arrowWalkReverse p).vertices = p.vertices.reverse := by
  induction p with
  | nil => rfl
  | @cons x w q e ih =>
    let q' : TauCeti.ArrowWalk D.AdjHom u x := q
    change (TauCeti.ArrowWalk.comp (Q := D.reverse.AdjHom)
        ((TauCeti.ArrowWalk.nil w).cons ⟨reverse_adj.mpr e.down⟩)
        (D.arrowWalkReverse q')).vertices =
      (TauCeti.ArrowWalk.cons (Q := D.AdjHom) q' e).vertices.reverse
    rw [TauCeti.ArrowWalk.vertices_nil_cons_comp, ih, TauCeti.ArrowWalk.vertices_cons,
      List.concat_eq_append, List.reverse_append, List.reverse_singleton, List.singleton_append]

/-- Walk reversal is involutive across `D` and `D.reverse`. -/
@[simp] theorem arrowWalkReverse_arrowWalkReverse (D : Digraph V) {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) :
    D.reverse.arrowWalkReverse (D.arrowWalkReverse p) = p :=
  TauCeti.ArrowWalk.vertices_injective <| by
    rw [D.reverse.vertices_arrowWalkReverse, D.vertices_arrowWalkReverse, List.reverse_reverse]; rfl

/-- Canonical equivalence between walks `u ⟶* v` in `D` and walks `v ⟶* u` in `D.reverse`. -/
def arrowWalkReverseEquiv (D : Digraph V) (u v : V) :
    TauCeti.ArrowWalk D.AdjHom u v ≃ TauCeti.ArrowWalk D.reverse.AdjHom v u where
  toFun := D.arrowWalkReverse
  invFun := D.reverse.arrowWalkReverse
  left_inv := D.arrowWalkReverse_arrowWalkReverse
  right_inv := D.reverse.arrowWalkReverse_arrowWalkReverse

/-- Forward evaluation of `Digraph.arrowWalkReverseEquiv`. -/
@[simp] theorem arrowWalkReverseEquiv_apply (D : Digraph V) {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) :
    D.arrowWalkReverseEquiv u v p = D.arrowWalkReverse p := rfl

/-- Inverse evaluation of `Digraph.arrowWalkReverseEquiv`. -/
@[simp] theorem arrowWalkReverseEquiv_symm_apply (D : Digraph V) {u v : V}
    (p : TauCeti.ArrowWalk D.reverse.AdjHom v u) :
    (D.arrowWalkReverseEquiv u v).symm p = D.reverse.arrowWalkReverse p := rfl

/-- Walk reversal preserves walk length. -/
@[simp] theorem length_arrowWalkReverse (D : Digraph V) {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) :
    (D.arrowWalkReverse p).length = p.length := by
  have h1 := @Quiver.Path.vertices_length V ⟨D.reverse.AdjHom⟩ v u (D.arrowWalkReverse p)
  have h2 := @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ u v p
  have h3 : (D.arrowWalkReverse p).vertices.length = p.vertices.length := by
    rw [vertices_arrowWalkReverse, List.length_reverse]
  dsimp only [TauCeti.ArrowWalk.length, TauCeti.ArrowWalk.vertices] at h3 ⊢; omega

private lemma card_filter_backtrack_reverse [DecidableEq V] (l : List V) :
    #(univ.filter fun i : Fin l.reverse.length ↦
        ∃ hi : i.1 + 2 < l.reverse.length, l.reverse[i.1] = l.reverse[i.1 + 2]'hi) =
      #(univ.filter fun j : Fin l.length ↦
        ∃ hj : j.1 + 2 < l.length, l[j.1] = l[j.1 + 2]'hj) := by
  have hrev : l.reverse.length = l.length := List.length_reverse
  refine card_bij
    (fun i hi ↦ ⟨l.length - 1 - (i.1 + 2), by obtain ⟨hb, -⟩ := (mem_filter.mp hi).2; omega⟩)
    (fun i hi ↦ by
      obtain ⟨hbound, heq⟩ := (mem_filter.mp hi).2
      rw [mem_filter]; refine ⟨mem_univ _, ⟨by dsimp only; omega, ?_⟩⟩
      have h1 : l.reverse[i.1]'(by omega) = l[l.length - 1 - (i.1 + 2) + 2]'(by omega) := by
        rw [List.getElem_reverse]; congr 1; omega
      have h2 : l.reverse[i.1 + 2]'hbound = l[l.length - 1 - (i.1 + 2)]'(by omega) := by
        rw [List.getElem_reverse]
      exact h2.symm.trans (heq.symm.trans h1))
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      obtain ⟨hb₁, -⟩ := (mem_filter.mp hi₁).2; obtain ⟨hb₂, -⟩ := (mem_filter.mp hi₂).2
      have hv := congrArg Fin.val h; dsimp only at hv; ext; omega)
    (fun j hj ↦ by
      obtain ⟨hb, heq⟩ := (mem_filter.mp hj).2
      refine ⟨⟨l.length - 1 - (j.1 + 2), by omega⟩, ?_, by ext; dsimp only; omega⟩
      rw [mem_filter]; refine ⟨mem_univ _, ⟨by dsimp only; omega, ?_⟩⟩
      have h1 : l.reverse[l.length - 1 - (j.1 + 2)]'(by omega) = l[j.1 + 2]'hb := by
        rw [List.getElem_reverse]; congr 1; omega
      have h2 : l.reverse[l.length - 1 - (j.1 + 2) + 2]'(by omega) = l[j.1] := by
        rw [List.getElem_reverse]; congr 1; omega
      exact h1.trans (heq.symm.trans h2.symm))

private lemma card_filter_backtrack_eq_of_eq [DecidableEq V] {l₁ l₂ : List V} (h : l₁ = l₂) :
    #(univ.filter fun i : Fin l₁.length ↦
        ∃ hi : i.1 + 2 < l₁.length, l₁[i.1] = l₁[i.1 + 2]'hi) =
      #(univ.filter fun i : Fin l₂.length ↦
        ∃ hi : i.1 + 2 < l₂.length, l₂[i.1] = l₂[i.1 + 2]'hi) := by subst h; rfl

/-- Walk reversal preserves backtrack multiplicity. -/
@[simp] theorem backtrackCount_arrowWalkReverse (D : Digraph V) {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) :
    (D.arrowWalkReverse p).backtrackCount = p.backtrackCount := by
  classical
  rw [TauCeti.ArrowWalk.backtrackCount_eq_card_filter,
    TauCeti.ArrowWalk.backtrackCount_eq_card_filter,
    card_filter_backtrack_eq_of_eq (D.vertices_arrowWalkReverse p), card_filter_backtrack_reverse]

/-- Walk reversal preserves and reflects the nonbacktracking property. -/
@[simp] theorem isNonbacktracking_arrowWalkReverse (D : Digraph V) {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) :
    (D.arrowWalkReverse p).IsNonbacktracking ↔ p.IsNonbacktracking := by
  rw [TauCeti.ArrowWalk.isNonbacktracking_iff_backtrackCount_eq_zero,
    TauCeti.ArrowWalk.isNonbacktracking_iff_backtrackCount_eq_zero, backtrackCount_arrowWalkReverse]

/-- The type of directed walks of exact length `k` from `u` to `v` in `D`. -/
abbrev WalkOfLength (D : Digraph V) (k : ℕ) (u v : V) : Type _ :=
  {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = k}

/-- Length-$0$ walks from `u` to `v` in `D` are in canonical bijection with `PLift (u = v)`. -/
def walkOfLengthZeroEquiv (D : Digraph V) (u v : V) :
    D.WalkOfLength 0 u v ≃ PLift (u = v) where
  toFun p := ⟨@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ u v p.1 p.2⟩
  invFun h := by cases h with | up h => subst h; exact ⟨.nil u, rfl⟩
  left_inv := fun ⟨p, hp⟩ ↦ by cases p with | nil => rfl | cons _ _ => cases Nat.succ_ne_zero _ hp
  right_inv := fun ⟨h⟩ ↦ by cases h; rfl

/-- Inverse evaluation of `walkOfLengthZeroEquiv` at `⟨rfl⟩` yields `nil u`. -/
@[simp] theorem walkOfLengthZeroEquiv_symm_up (D : Digraph V) (u : V) :
    ((D.walkOfLengthZeroEquiv u u).symm ⟨rfl⟩).1 = .nil u := rfl

/-- Peeling the final arc gives a canonical bijection between walks of length `k + 1` from `u` to
`w` and triples `(v, p, e)` with `p : D.WalkOfLength k u v` and `e : D.AdjHom v w`. -/
def walkOfLengthSuccEquiv (D : Digraph V) (k : ℕ) (u w : V) :
    D.WalkOfLength (k + 1) u w ≃ Σ v : V, D.WalkOfLength k u v × D.AdjHom v w where
  toFun p :=
    match p.1, p.2 with
    | @Quiver.Path.nil _ .(_) _, hp => nomatch hp
    | @Quiver.Path.cons _ .(_) _ v _ q e, hp => ⟨v, ⟨q, Nat.succ.inj hp⟩, e⟩
  invFun x := ⟨x.2.1.1.cons x.2.2, congrArg Nat.succ x.2.1.2⟩
  left_inv := fun ⟨p, hp⟩ ↦ by
    cases p with | nil => cases Nat.zero_ne_add_one k hp | cons _ _ => rfl
  right_inv _ := rfl

/-- Forward evaluation of `walkOfLengthSuccEquiv` on `q.cons e`. -/
@[simp] theorem walkOfLengthSuccEquiv_cons (D : Digraph V) (k : ℕ) {u v w : V}
    (q : TauCeti.ArrowWalk D.AdjHom u v) (e : D.AdjHom v w) (hp : (q.cons e).length = k + 1) :
    D.walkOfLengthSuccEquiv k u w ⟨q.cons e, hp⟩ = ⟨v, ⟨q, Nat.succ.inj hp⟩, e⟩ := rfl

/-- Inverse evaluation of `walkOfLengthSuccEquiv` appends the arc `x.2.2` to `x.2.1`. -/
@[simp] theorem walkOfLengthSuccEquiv_symm_apply_coe (D : Digraph V) (k : ℕ) (u w : V)
    (x : Σ v : V, D.WalkOfLength k u v × D.AdjHom v w) :
    ((D.walkOfLengthSuccEquiv k u w).symm x).1 = x.2.1.1.cons x.2.2 := rfl

/-- Walk reversal induces an equivalence on fixed-length walks between `D` and `D.reverse`. -/
def walkOfLengthReverseEquiv (D : Digraph V) (k : ℕ) (u v : V) :
    D.WalkOfLength k u v ≃ D.reverse.WalkOfLength k v u where
  toFun p := ⟨D.arrowWalkReverse p.1, (D.length_arrowWalkReverse p.1).trans p.2⟩
  invFun p := ⟨D.reverse.arrowWalkReverse p.1, (D.reverse.length_arrowWalkReverse p.1).trans p.2⟩
  left_inv p := Subtype.ext (D.arrowWalkReverse_arrowWalkReverse p.1)
  right_inv p := Subtype.ext (D.reverse.arrowWalkReverse_arrowWalkReverse p.1)

/-- Underlying walk of `walkOfLengthReverseEquiv`. -/
@[simp] theorem walkOfLengthReverseEquiv_apply_coe (D : Digraph V) (k : ℕ) (u v : V)
    (p : D.WalkOfLength k u v) :
    (D.walkOfLengthReverseEquiv k u v p).1 = D.arrowWalkReverse p.1 := rfl

/-- On a finite vertex type `V`, the type `D.WalkOfLength k u v` of length-`k` walks is finite. -/
noncomputable instance instFintypeWalkOfLength [Fintype V] (D : Digraph V) :
    ∀ (k : ℕ) (u v : V), Fintype (D.WalkOfLength k u v)
  | 0, u, v => by classical exact Fintype.ofEquiv (PLift (u = v)) (D.walkOfLengthZeroEquiv u v).symm
  | k + 1, u, w => by
    classical
    let fProd : ∀ v : V, Fintype (D.WalkOfLength k u v × D.AdjHom v w) :=
      fun v ↦ @instFintypeProd _ _ (instFintypeWalkOfLength D k u v) inferInstance
    exact @Fintype.ofEquiv _ (Σ v : V, D.WalkOfLength k u v × D.AdjHom v w)
      (@Sigma.instFintype V _ fProd ‹Fintype V›) (D.walkOfLengthSuccEquiv k u w).symm

/-- Entry `(u, v)` of the `k`-th power `(D.adjMatrix R ^ k)` counts directed walks of length `k`
from `u` to `v` in `D`. -/
theorem adjMatrix_pow_apply [Fintype V] [DecidableEq V] (D : Digraph V) (R : Type*) [Semiring R]
    (k : ℕ) (u v : V) :
    (adjMatrix D R ^ k) u v = (Fintype.card (D.WalkOfLength k u v) : R) := by
  classical
  induction k generalizing v with
  | zero =>
    rw [pow_zero, Matrix.one_apply, Fintype.card_congr (D.walkOfLengthZeroEquiv u v)]
    by_cases huv : u = v <;> simp [huv]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Fintype.card_congr (D.walkOfLengthSuccEquiv k u v),
      Fintype.card_sigma, Nat.cast_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.card_prod, Nat.cast_mul, ← ih x, adjMatrix_apply]
    by_cases hxv : D.Adj x v
    · have huniq : Unique (D.AdjHom x v) := ⟨⟨⟨hxv⟩⟩, fun _ ↦ Subsingleton.elim _ _⟩
      simp [hxv, Fintype.card_unique]
    · have hemp : IsEmpty (D.AdjHom x v) := ⟨fun e ↦ hxv e.down⟩; simp [hxv]

end WalkReversalAndCounting

/-! ### Reciprocal Adjacency, Return-Degree Diagonal, and Backtrack Walk Matrices -/

section Matrices
variable {V : Type*}

/-- The reciprocal `(0, 1)`-adjacency matrix `(D ⊓ D.reverse).adjMatrix R` of a digraph `D`, with
`(u, v)`-entry `1` when both `D.Adj u v` and `D.Adj v u` hold and `0` otherwise. -/
noncomputable def recipAdjMatrix (D : Digraph V) (R : Type*) [Zero R] [One R] : Matrix V V R :=
  adjMatrix (D ⊓ D.reverse) R

/-- Definitional unfolding of `Digraph.recipAdjMatrix`. -/
lemma recipAdjMatrix_def (D : Digraph V) (R : Type*) [Zero R] [One R] :
    D.recipAdjMatrix R = adjMatrix (D ⊓ D.reverse) R := rfl

/-- Entrywise evaluation of `Digraph.recipAdjMatrix` under `[DecidableRel D.Adj]`. -/
@[simp] theorem recipAdjMatrix_apply (D : Digraph V) (R : Type*) [Zero R] [One R]
    [DecidableRel D.Adj] (u v : V) :
    D.recipAdjMatrix R u v = if D.Adj u v ∧ D.Adj v u then 1 else 0 := by
  classical rw [recipAdjMatrix_def, adjMatrix_apply]; simp only [inf_adj, reverse_adj]

/-- Each entry `(u, v)` of `D.recipAdjMatrix R` equals the product of the complementary entries
`adjMatrix D R u v` and `adjMatrix D R v u`. -/
theorem recipAdjMatrix_apply_eq_mul (D : Digraph V) (R : Type*) [MulZeroOneClass R] (u v : V) :
    D.recipAdjMatrix R u v = adjMatrix D R u v * adjMatrix D R v u := by
  classical
  simp only [recipAdjMatrix_apply, adjMatrix_apply]
  by_cases huv : D.Adj u v <;> by_cases hvu : D.Adj v u <;> simp [huv, hvu]

/-- The reciprocal adjacency matrix is invariant under matrix transposition. -/
@[simp] theorem recipAdjMatrix_transpose (D : Digraph V) (R : Type*) [Zero R] [One R] :
    (D.recipAdjMatrix R)ᵀ = D.recipAdjMatrix R := by
  rw [recipAdjMatrix_def, adjMatrix_transpose, reverse_inf, reverse_reverse, inf_comm,
    ← recipAdjMatrix_def]

/-- The reciprocal adjacency matrix is symmetric. -/
theorem isSymm_recipAdjMatrix (D : Digraph V) (R : Type*) [Zero R] [One R] :
    (D.recipAdjMatrix R).IsSymm := D.recipAdjMatrix_transpose R

/-- Passing to the converse digraph `D.reverse` leaves `recipAdjMatrix` unchanged. -/
@[simp] theorem recipAdjMatrix_reverse (D : Digraph V) (R : Type*) [Zero R] [One R] :
    D.reverse.recipAdjMatrix R = D.recipAdjMatrix R := by
  rw [recipAdjMatrix_def, reverse_reverse, inf_comm, ← recipAdjMatrix_def]

/-- An oriented (asymmetric) digraph has zero reciprocal adjacency matrix. -/
theorem IsOriented.recipAdjMatrix_eq_zero {D : Digraph V} (h : D.IsOriented) (R : Type*)
    [Zero R] [One R] : D.recipAdjMatrix R = 0 := by
  rw [recipAdjMatrix_def, isOriented_iff_inf_reverse_eq_bot.mp h, adjMatrix_bot]

/-- For a symmetric digraph, `recipAdjMatrix` coincides with `adjMatrix`. -/
theorem IsSymmetric.recipAdjMatrix_eq_adjMatrix {D : Digraph V} (h : D.IsSymmetric) (R : Type*)
    [Zero R] [One R] : D.recipAdjMatrix R = adjMatrix D R := by
  rw [recipAdjMatrix_def, isSymmetric_iff_reverse_eq.mp h, inf_idem]

/-- On the bidirected digraph `G.toDigraph` of a simple graph `G`, `recipAdjMatrix` equals
`G.adjMatrix R`. -/
@[simp] theorem recipAdjMatrix_toDigraph (G : SimpleGraph V) (R : Type*) [Zero R] [One R]
    [DecidableRel G.Adj] : G.toDigraph.recipAdjMatrix R = G.adjMatrix R := by
  rw [(G.isSymmetric_toDigraph).recipAdjMatrix_eq_adjMatrix, G.adjMatrix_toDigraph R]

/-- The return-degree diagonal matrix of a finite digraph `D`, whose `(u, u)`-entry is
`(adjMatrix D R ^ 2) u u` and whose off-diagonal entries vanish. -/
noncomputable def returnDegMatrix [Fintype V] (D : Digraph V) (R : Type*) [Semiring R] :
    Matrix V V R := by classical exact Matrix.diagonal fun u ↦ (adjMatrix D R ^ 2) u u

/-- Definitional characterization of `Digraph.returnDegMatrix` as `Matrix.diagonal` under
`[DecidableEq V]`. -/
lemma returnDegMatrix_def [Fintype V] [DecidableEq V] (D : Digraph V) (R : Type*) [Semiring R] :
    D.returnDegMatrix R = Matrix.diagonal fun u ↦ (adjMatrix D R ^ 2) u u := by
  unfold returnDegMatrix; convert rfl

/-- Entrywise evaluation of `Digraph.returnDegMatrix` under `[DecidableEq V]`. -/
@[simp] theorem returnDegMatrix_apply [Fintype V] [DecidableEq V] (D : Digraph V) (R : Type*)
    [Semiring R] (u v : V) :
    D.returnDegMatrix R u v = if u = v then (adjMatrix D R ^ 2) u u else 0 := by
  rw [returnDegMatrix_def, Matrix.diagonal_apply]

/-- Diagonal entry `(u, u)` of `D.returnDegMatrix R` equals `(D.adjMatrix R ^ 2) u u`. -/
theorem returnDegMatrix_apply_self [Fintype V] [DecidableEq V] (D : Digraph V) (R : Type*)
    [Semiring R] (u : V) : D.returnDegMatrix R u u = (adjMatrix D R ^ 2) u u := by simp

/-- Diagonal entry `(u, u)` of `D.returnDegMatrix R` equals `(D.adjMatrix R * D.adjMatrix R) u u`
without requiring `[DecidableEq V]`. -/
theorem returnDegMatrix_apply_self_eq_mul [Fintype V] (D : Digraph V) (R : Type*) [Semiring R]
    (u : V) : D.returnDegMatrix R u u = (adjMatrix D R * adjMatrix D R) u u := by
  classical rw [returnDegMatrix_apply_self, sq]

/-- Off-diagonal entries of `D.returnDegMatrix R` vanish without requiring `[DecidableEq V]`. -/
theorem returnDegMatrix_apply_of_ne [Fintype V] (D : Digraph V) (R : Type*) [Semiring R]
    {u v : V} (h : u ≠ v) : D.returnDegMatrix R u v = 0 := by classical simp [h]

/-- Each diagonal entry of `D.returnDegMatrix R` equals the reciprocal outdegree
`((D ⊓ D.reverse).outDegree u : R)`. -/
theorem returnDegMatrix_diag_eq_outDegree_inf_reverse [Fintype V] (D : Digraph V) (R : Type*)
    [Semiring R] (u : V) : D.returnDegMatrix R u u = ((D ⊓ D.reverse).outDegree u : R) := by
  rw [returnDegMatrix_apply_self_eq_mul, Matrix.mul_apply, ← sum_adjMatrix_row (D ⊓ D.reverse) R u]
  exact sum_congr rfl fun w _ ↦ (D.recipAdjMatrix_apply_eq_mul R u w).symm

/-- The return-degree diagonal matrix is invariant under matrix transposition. -/
@[simp] theorem returnDegMatrix_transpose [Fintype V] (D : Digraph V) (R : Type*) [Semiring R] :
    (D.returnDegMatrix R)ᵀ = D.returnDegMatrix R := by
  classical rw [returnDegMatrix_def, Matrix.diagonal_transpose]

/-- The return-degree diagonal matrix is symmetric. -/
theorem isSymm_returnDegMatrix [Fintype V] (D : Digraph V) (R : Type*) [Semiring R] :
    (D.returnDegMatrix R).IsSymm := D.returnDegMatrix_transpose R

/-- Passing to `D.reverse` preserves `returnDegMatrix`. -/
@[simp] theorem returnDegMatrix_reverse [Fintype V] (D : Digraph V) (R : Type*) [Semiring R] :
    D.reverse.returnDegMatrix R = D.returnDegMatrix R := by
  ext u v; by_cases huv : u = v
  · subst huv; rw [returnDegMatrix_diag_eq_outDegree_inf_reverse,
      returnDegMatrix_diag_eq_outDegree_inf_reverse, reverse_reverse, inf_comm]
  · rw [returnDegMatrix_apply_of_ne _ _ huv, returnDegMatrix_apply_of_ne _ _ huv]

/-- An oriented (asymmetric) digraph has zero return-degree matrix. -/
theorem IsOriented.returnDegMatrix_eq_zero [Fintype V] {D : Digraph V} (h : D.IsOriented)
    (R : Type*) [Semiring R] : D.returnDegMatrix R = 0 := by
  ext u v; by_cases huv : u = v
  · subst huv; rw [returnDegMatrix_diag_eq_outDegree_inf_reverse,
      isOriented_iff_inf_reverse_eq_bot.mp h, outDegree_bot, Nat.cast_zero, Matrix.zero_apply]
  · rw [returnDegMatrix_apply_of_ne _ _ huv, Matrix.zero_apply]

/-- On `G.toDigraph`, the `(u, u)`-entry of `returnDegMatrix` equals `(G.degree u : R)` without
requiring `[DecidableEq V]`. -/
@[simp] theorem returnDegMatrix_toDigraph_apply_self [Fintype V] (G : SimpleGraph V) (R : Type*)
    [Semiring R] [DecidableRel G.Adj] (u : V) :
    G.toDigraph.returnDegMatrix R u u = (G.degree u : R) := by
  rw [returnDegMatrix_apply_self_eq_mul, G.adjMatrix_toDigraph R,
    G.adjMatrix_mul_self_apply_self u]

/-- On `G.toDigraph` with `[DecidableEq V]`, `returnDegMatrix` is the simple-graph degree diagonal
matrix `Matrix.diagonal fun u ↦ (G.degree u : R)`. -/
@[simp] theorem returnDegMatrix_toDigraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (R : Type*) [Semiring R] [DecidableRel G.Adj] :
    G.toDigraph.returnDegMatrix R = Matrix.diagonal fun u ↦ (G.degree u : R) := by
  rw [returnDegMatrix_def]; congr 1; ext u
  rw [G.adjMatrix_toDigraph R, sq, G.adjMatrix_mul_self_apply_self u]

/-- The backtrack-weighted walk matrix `Q_k(D; θ)` of length `k`, whose `(u, v)`-entry sums
`θ ^ p.1.backtrackCount` over all length-`k` directed walks `p` from `u` to `v` in `D`. -/
noncomputable def backtrackWalkMatrix [Fintype V] (D : Digraph V) {R : Type*} [Semiring R]
    (θ : R) (k : ℕ) : Matrix V V R :=
  Matrix.of fun u v ↦ ∑ p : D.WalkOfLength k u v, θ ^ p.1.backtrackCount

/-- Definitional unfolding of `Digraph.backtrackWalkMatrix`. -/
lemma backtrackWalkMatrix_def [Fintype V] (D : Digraph V) {R : Type*} [Semiring R]
    (θ : R) (k : ℕ) :
    D.backtrackWalkMatrix θ k =
      Matrix.of fun u v ↦ ∑ p : D.WalkOfLength k u v, θ ^ p.1.backtrackCount := rfl

/-- Entrywise evaluation of `Digraph.backtrackWalkMatrix`. -/
@[simp, grind =] theorem backtrackWalkMatrix_apply [Fintype V] (D : Digraph V) {R : Type*}
    [Semiring R] (θ : R) (k : ℕ) (u v : V) :
    D.backtrackWalkMatrix θ k u v = ∑ p : D.WalkOfLength k u v, θ ^ p.1.backtrackCount := rfl

/-- The nonbacktracking walk matrix `P_k(D; R)` of length `k`, counting nonbacktracking walks of
length `k` between each pair of vertices in `R`. -/
noncomputable def nonbacktrackingWalkMatrix [Fintype V] (D : Digraph V) (R : Type*) [Semiring R]
    (k : ℕ) : Matrix V V R := by
  classical exact Matrix.of fun u v ↦
    (#(univ.filter fun p : D.WalkOfLength k u v ↦ p.1.IsNonbacktracking) : R)

/-- Definitional unfolding of `Digraph.nonbacktrackingWalkMatrix` under `[DecidableEq V]`. -/
lemma nonbacktrackingWalkMatrix_def [Fintype V] [DecidableEq V] (D : Digraph V) (R : Type*)
    [Semiring R] (k : ℕ) :
    D.nonbacktrackingWalkMatrix R k = Matrix.of fun u v ↦
      (#(univ.filter fun p : D.WalkOfLength k u v ↦ p.1.IsNonbacktracking) : R) := by
  unfold nonbacktrackingWalkMatrix; convert rfl

/-- Entrywise evaluation of `Digraph.nonbacktrackingWalkMatrix` under `[DecidableEq V]`. -/
@[simp] theorem nonbacktrackingWalkMatrix_apply [Fintype V] [DecidableEq V] (D : Digraph V)
    (R : Type*) [Semiring R] (k : ℕ) (u v : V) :
    D.nonbacktrackingWalkMatrix R k u v =
      (#(univ.filter fun p : D.WalkOfLength k u v ↦ p.1.IsNonbacktracking) : R) := by
  rw [nonbacktrackingWalkMatrix_def, Matrix.of_apply]

/-- Specializing `θ = 0` in `D.backtrackWalkMatrix` recovers `D.nonbacktrackingWalkMatrix R k`. -/
@[simp] theorem backtrackWalkMatrix_zero_weight [Fintype V] (D : Digraph V) (R : Type*)
    [Semiring R] (k : ℕ) :
    D.backtrackWalkMatrix (0 : R) k = D.nonbacktrackingWalkMatrix R k := by
  classical
  ext u v
  rw [backtrackWalkMatrix_apply, nonbacktrackingWalkMatrix_apply, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p.1.IsNonbacktracking
  · have hb := (TauCeti.ArrowWalk.isNonbacktracking_iff_backtrackCount_eq_zero p.1).mp hp
    simp [hp, hb]
  · have hb := mt (TauCeti.ArrowWalk.isNonbacktracking_iff_backtrackCount_eq_zero p.1).mpr hp
    simp [hp, zero_pow hb]

/-- Specializing `θ = 1` in `D.backtrackWalkMatrix` recovers `D.adjMatrix R ^ k`. -/
@[simp] theorem backtrackWalkMatrix_one_weight [Fintype V] [DecidableEq V] (D : Digraph V)
    (R : Type*) [Semiring R] (k : ℕ) :
    D.backtrackWalkMatrix (1 : R) k = adjMatrix D R ^ k := by
  ext u v; rw [backtrackWalkMatrix_apply, D.adjMatrix_pow_apply R k u v]; simp

/-- Semiring homomorphisms commute entrywise with `Digraph.backtrackWalkMatrix`. -/
theorem map_backtrackWalkMatrix [Fintype V] (D : Digraph V) {R S : Type*} [Semiring R]
    [Semiring S] (f : R →+* S) (θ : R) (k : ℕ) :
    (D.backtrackWalkMatrix θ k).map f = D.backtrackWalkMatrix (f θ) k := by
  ext u v; simp [map_sum, map_pow]

/-- Semiring homomorphisms commute entrywise with `Digraph.nonbacktrackingWalkMatrix`. -/
theorem map_nonbacktrackingWalkMatrix [Fintype V] (D : Digraph V) {R S : Type*} [Semiring R]
    [Semiring S] (f : R →+* S) (k : ℕ) :
    (D.nonbacktrackingWalkMatrix R k).map f = D.nonbacktrackingWalkMatrix S k := by
  rw [← backtrackWalkMatrix_zero_weight, map_backtrackWalkMatrix, map_zero,
    backtrackWalkMatrix_zero_weight]

/-- Converse-transpose duality: `D.reverse.backtrackWalkMatrix θ k` is the transpose of
`D.backtrackWalkMatrix θ k`. -/
@[simp] theorem backtrackWalkMatrix_reverse [Fintype V] (D : Digraph V) {R : Type*} [Semiring R]
    (θ : R) (k : ℕ) :
    D.reverse.backtrackWalkMatrix θ k = (D.backtrackWalkMatrix θ k)ᵀ := by
  ext u v; simp only [backtrackWalkMatrix_apply, Matrix.transpose_apply]
  rw [← (D.walkOfLengthReverseEquiv k v u).sum_comp]; exact sum_congr rfl fun p _ ↦ by simp

/-- Converse-transpose duality for nonbacktracking walk matrices. -/
@[simp] theorem nonbacktrackingWalkMatrix_reverse [Fintype V] (D : Digraph V) (R : Type*)
    [Semiring R] (k : ℕ) :
    D.reverse.nonbacktrackingWalkMatrix R k = (D.nonbacktrackingWalkMatrix R k)ᵀ := by
  rw [← backtrackWalkMatrix_zero_weight, ← backtrackWalkMatrix_zero_weight,
    backtrackWalkMatrix_reverse]

/-- Entrywise nonnegativity of `D.backtrackWalkMatrix θ k` for nonnegative weights `0 ≤ θ` in an
ordered semiring. -/
theorem backtrackWalkMatrix_apply_nonneg [Fintype V] (D : Digraph V) {R : Type*} [Semiring R]
    [PartialOrder R] [IsOrderedRing R] {θ : R} (hθ : 0 ≤ θ) (k : ℕ) (u v : V) :
    0 ≤ D.backtrackWalkMatrix θ k u v := sum_nonneg fun _ _ ↦ pow_nonneg hθ _

/-- Entrywise monotonicity of `D.backtrackWalkMatrix θ k` for `0 ≤ θ₁ ≤ θ₂` in an ordered
semiring. -/
theorem backtrackWalkMatrix_apply_mono [Fintype V] (D : Digraph V) {R : Type*} [Semiring R]
    [PartialOrder R] [IsOrderedRing R] {θ₁ θ₂ : R} (hθ₁ : 0 ≤ θ₁) (hθ : θ₁ ≤ θ₂) (k : ℕ)
    (u v : V) :
    D.backtrackWalkMatrix θ₁ k u v ≤ D.backtrackWalkMatrix θ₂ k u v :=
  sum_le_sum fun _ _ ↦ pow_le_pow_left₀ hθ₁ hθ _

end Matrices

/-! ### Unconditional Four-Term Recurrences and Symmetric/Oriented Reductions -/

section Recurrence
variable {V : Type*}

private lemma sum_walkOfLength_succ [Fintype V] (D : Digraph V) [DecidableRel D.Adj] {R : Type*}
    [AddCommMonoid R] (m : ℕ) (u w : V) (f : TauCeti.ArrowWalk D.AdjHom u w → R) :
    (∑ p : D.WalkOfLength (m + 1) u w, f p.1) =
      ∑ x : V, ∑ p : D.WalkOfLength m u x, ∑ e : D.AdjHom x w, f (p.1.cons e) := by
  rw [← (D.walkOfLengthSuccEquiv m u w).symm.sum_comp, Fintype.sum_sigma]
  exact sum_congr rfl fun x _ ↦ Fintype.sum_prod_type _

private lemma sum_adjHom_const (D : Digraph V) [DecidableRel D.Adj] {R : Type*} [Semiring R]
    (x w : V) (c : R) :
    (Finset.univ.sum fun _ : D.AdjHom x w ↦ c) = c * adjMatrix D R x w := by
  rw [adjMatrix_apply]; by_cases hxw : D.Adj x w
  · have huniq : Unique (D.AdjHom x w) := ⟨⟨⟨hxw⟩⟩, fun _ ↦ Subsingleton.elim _ _⟩; simp [hxw]
  · have hemp : IsEmpty (D.AdjHom x w) := ⟨fun e ↦ hxw e.down⟩; simp [hxw]

/-- At length `0`, `D.backtrackWalkMatrix θ 0` is the identity matrix over any semiring. -/
@[simp] theorem backtrackWalkMatrix_zero [Fintype V] [DecidableEq V] (D : Digraph V) {R : Type*}
    [Semiring R] (θ : R) : D.backtrackWalkMatrix θ 0 = 1 := by
  classical
  refine Matrix.ext fun u v ↦ ?_
  rw [backtrackWalkMatrix_apply, ← (D.walkOfLengthZeroEquiv u v).symm.sum_comp, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv
    have huniq : Unique (PLift (u = u)) := ⟨⟨⟨rfl⟩⟩, fun _ ↦ Subsingleton.elim _ _⟩
    have hdef : (default : PLift (u = u)) = ⟨rfl⟩ := rfl
    rw [univ_unique, sum_singleton, hdef, walkOfLengthZeroEquiv_symm_up,
      TauCeti.ArrowWalk.backtrackCount_nil, pow_zero]; simp
  · have hemp : IsEmpty (PLift (u = v)) := ⟨fun h ↦ huv h.down⟩; simp [huv]

/-- At length `1`, `D.backtrackWalkMatrix θ 1` is `D.adjMatrix R` over any semiring. -/
@[simp] theorem backtrackWalkMatrix_one [Fintype V] (D : Digraph V) {R : Type*} [Semiring R]
    (θ : R) : D.backtrackWalkMatrix θ 1 = adjMatrix D R := by
  classical
  refine Matrix.ext fun u v ↦ ?_
  rw [backtrackWalkMatrix_apply, sum_walkOfLength_succ D 0 u v (fun q ↦ θ ^ q.backtrackCount)]
  have hterm : ∀ x : V, (∑ p : D.WalkOfLength 0 u x, ∑ e : D.AdjHom x v,
      θ ^ (p.1.cons e).backtrackCount) = if u = x then adjMatrix D R u v else 0 := fun x ↦ by
    rw [← (D.walkOfLengthZeroEquiv u x).symm.sum_comp]
    by_cases hux : u = x
    · subst hux
      have huniq : Unique (PLift (u = u)) := ⟨⟨⟨rfl⟩⟩, fun _ ↦ Subsingleton.elim _ _⟩
      have hdef : (default : PLift (u = u)) = ⟨rfl⟩ := rfl
      rw [univ_unique, sum_singleton, hdef, walkOfLengthZeroEquiv_symm_up]
      simpa using sum_adjHom_const D u v (1 : R)
    · have hemp : IsEmpty (PLift (u = x)) := ⟨fun h ↦ hux h.down⟩; simp [hux]
  simp_rw [hterm]; simp

private lemma pow_backtrackCount_cons_cons [DecidableEq V] {D : Digraph V} {R : Type*}
    [CommRing R] (θ : R) {u y x v : V} (p₂ : TauCeti.ArrowWalk D.AdjHom u y)
    (e₂ : D.AdjHom y x) (e₁ : D.AdjHom x v) :
    θ ^ ((p₂.cons e₂).cons e₁).backtrackCount =
      θ ^ (p₂.cons e₂).backtrackCount * (1 - (1 - θ) * if y = v then 1 else 0) := by
  rw [TauCeti.ArrowWalk.backtrackCount_cons_cons]
  split_ifs with hyv; · rw [pow_add, pow_one]; ring
  · rw [add_zero]; ring

private lemma backtrackCount_cons_eq_of_not_adj {D : Digraph V} {u z v : V} (hvz : ¬ D.Adj v z)
    (p₃ : TauCeti.ArrowWalk D.AdjHom u z) (e₃ : D.AdjHom z v) :
    (p₃.cons e₃).backtrackCount = p₃.backtrackCount := by
  cases p₃ with
  | nil => simp
  | @cons w _ p₄ e₄ =>
    let p₄' : TauCeti.ArrowWalk D.AdjHom u w := p₄
    exact TauCeti.ArrowWalk.backtrackCount_cons_cons_of_ne p₄' e₄ e₃ fun h ↦ hvz (h ▸ e₄.down)

private lemma sub_recipAdjMatrix_mul_pow_backtrackCount {D : Digraph V} {R : Type*} [CommRing R]
    (θ : R) {u z v : V} (p₃ : TauCeti.ArrowWalk D.AdjHom u z) (e₃ : D.AdjHom z v) :
    (adjMatrix D R z v - D.recipAdjMatrix R z v) * θ ^ (p₃.cons e₃).backtrackCount =
      (adjMatrix D R z v - D.recipAdjMatrix R z v) * θ ^ p₃.backtrackCount := by
  classical
  by_cases hvz : D.Adj v z
  · have hzv : D.Adj z v := e₃.down; simp [adjMatrix_apply, recipAdjMatrix_apply, hzv, hvz]
  · rw [backtrackCount_cons_eq_of_not_adj hvz p₃ e₃]

private lemma sub_recipAdjMatrix_mul_adjMatrix (D : Digraph V) {R : Type*} [CommRing R]
    (z v : V) :
    (adjMatrix D R z v - D.recipAdjMatrix R z v) * adjMatrix D R z v =
      adjMatrix D R z v - D.recipAdjMatrix R z v := by
  classical
  simp only [adjMatrix_apply, recipAdjMatrix_apply]
  by_cases hzv : D.Adj z v <;> by_cases hvz : D.Adj v z <;> simp [hzv, hvz]

/-- At length `2` over a commutative ring, `D.backtrackWalkMatrix θ 2` equals
`adjMatrix D R ^ 2 - (1 - θ) • D.returnDegMatrix R`. -/
theorem backtrackWalkMatrix_two [Fintype V] [DecidableEq V] (D : Digraph V) {R : Type*}
    [CommRing R] (θ : R) :
    D.backtrackWalkMatrix θ 2 = adjMatrix D R ^ 2 - (1 - θ) • D.returnDegMatrix R := by
  classical
  refine Matrix.ext fun u v ↦ ?_
  rw [backtrackWalkMatrix_apply, sum_walkOfLength_succ D 1 u v (fun q ↦ θ ^ q.backtrackCount)]
  have hpeel0 : ∀ x : V,
      (∑ p₁ : D.WalkOfLength 1 u x, ∑ e₁ : D.AdjHom x v, θ ^ (p₁.1.cons e₁).backtrackCount) =
        ∑ y : V, ∑ p₂ : D.WalkOfLength 0 u y, ∑ e₂ : D.AdjHom y x, ∑ e₁ : D.AdjHom x v,
          θ ^ ((p₂.1.cons e₂).cons e₁).backtrackCount := fun x ↦
    sum_walkOfLength_succ D 0 u x (fun q ↦ ∑ e₁ : D.AdjHom x v, θ ^ (q.cons e₁).backtrackCount)
  simp_rw [hpeel0]
  have hinner : ∀ x : V, (∑ y : V, ∑ p₂ : D.WalkOfLength 0 u y, ∑ e₂ : D.AdjHom y x,
      ∑ e₁ : D.AdjHom x v, θ ^ ((p₂.1.cons e₂).cons e₁).backtrackCount) =
      adjMatrix D R u x * adjMatrix D R x v * (1 - (1 - θ) * if u = v then 1 else 0) := fun x ↦ by
    have hy : ∀ y : V, (∑ p₂ : D.WalkOfLength 0 u y, ∑ e₂ : D.AdjHom y x, ∑ e₁ : D.AdjHom x v,
        θ ^ ((p₂.1.cons e₂).cons e₁).backtrackCount) =
        if u = y then
          adjMatrix D R u x * adjMatrix D R x v * (1 - (1 - θ) * if u = v then 1 else 0)
        else 0 := fun y ↦ by
      rw [← (D.walkOfLengthZeroEquiv u y).symm.sum_comp]
      by_cases huy : u = y
      · subst huy
        have huniq : Unique (PLift (u = u)) := ⟨⟨⟨rfl⟩⟩, fun _ ↦ Subsingleton.elim _ _⟩
        have hdef : (default : PLift (u = u)) = ⟨rfl⟩ := rfl
        rw [univ_unique, sum_singleton, hdef, walkOfLengthZeroEquiv_symm_up]
        have he₂ : ∀ e₂ : D.AdjHom u x, (∑ e₁ : D.AdjHom x v,
            θ ^ (((TauCeti.ArrowWalk.nil u).cons e₂).cons e₁).backtrackCount) =
            (1 - (1 - θ) * if u = v then 1 else 0) * adjMatrix D R x v := fun e₂ ↦ by
          simp_rw [pow_backtrackCount_cons_cons θ (.nil u) e₂,
            TauCeti.ArrowWalk.backtrackCount_singleton, pow_zero, one_mul]
          exact sum_adjHom_const D x v _
        simp only [↓reduceIte]; simp_rw [he₂]; rw [sum_adjHom_const D u x]; ring
      · have hemp : IsEmpty (PLift (u = y)) := ⟨fun h ↦ huy h.down⟩; simp [huy]
    simp_rw [hy]; simp
  simp_rw [hinner, ← sum_mul]
  have hsq : (∑ x : V, adjMatrix D R u x * adjMatrix D R x v) = (adjMatrix D R ^ 2) u v := by
    rw [sq, Matrix.mul_apply]
  rw [hsq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, returnDegMatrix_apply]
  by_cases huv : u = v; · subst huv; simp; ring
  · simp [huv]

/-- **Unconditional four-term right recurrence** (Arrigo–Higham–Noferini): for any finite digraph
`D` (allowing self-loops) and any `θ` in a commutative ring `R`,
`Q_{k+3} = Q_{k+2} A + (1 - θ) • (Q_{k+1} ((1 - θ) I - Δ)) - (1 - θ)^2 • (Q_k (A - S))`. -/
theorem backtrackWalkMatrix_add_three [Fintype V] [DecidableEq V] (D : Digraph V) {R : Type*}
    [CommRing R] (θ : R) (k : ℕ) :
    D.backtrackWalkMatrix θ (k + 3) =
      D.backtrackWalkMatrix θ (k + 2) * adjMatrix D R +
        (1 - θ) • (D.backtrackWalkMatrix θ (k + 1) *
          ((1 - θ) • (1 : Matrix V V R) - D.returnDegMatrix R)) -
        (1 - θ) ^ 2 • (D.backtrackWalkMatrix θ k * (adjMatrix D R - D.recipAdjMatrix R)) := by
  classical
  refine Matrix.ext fun u v ↦ ?_
  have hpeel2 : D.backtrackWalkMatrix θ (k + 3) u v =
      (D.backtrackWalkMatrix θ (k + 2) * adjMatrix D R) u v -
        (1 - θ) * ∑ x : V, ∑ p₂ : D.WalkOfLength (k + 1) u v, ∑ e₂ : D.AdjHom v x,
          ∑ e₁ : D.AdjHom x v, θ ^ (p₂.1.cons e₂).backtrackCount := by
    rw [backtrackWalkMatrix_apply,
      sum_walkOfLength_succ D (k + 2) u v (fun q ↦ θ ^ q.backtrackCount)]
    have hpeel1 : ∀ x : V,
        (∑ p₁ : D.WalkOfLength (k + 2) u x, ∑ e₁ : D.AdjHom x v,
          θ ^ (p₁.1.cons e₁).backtrackCount) =
          ∑ y : V, ∑ p₂ : D.WalkOfLength (k + 1) u y, ∑ e₂ : D.AdjHom y x, ∑ e₁ : D.AdjHom x v,
            θ ^ ((p₂.1.cons e₂).cons e₁).backtrackCount := fun x ↦
      sum_walkOfLength_succ D (k + 1) u x
        (fun q ↦ ∑ e₁ : D.AdjHom x v, θ ^ (q.cons e₁).backtrackCount)
    simp_rw [hpeel1]
    have hsplit : ∀ (x y : V) (p₂ : D.WalkOfLength (k + 1) u y) (e₂ : D.AdjHom y x),
        (∑ e₁ : D.AdjHom x v, θ ^ ((p₂.1.cons e₂).cons e₁).backtrackCount) =
          θ ^ (p₂.1.cons e₂).backtrackCount * adjMatrix D R x v -
            (1 - θ) * (if y = v then
              ∑ e₁ : D.AdjHom x v, θ ^ (p₂.1.cons e₂).backtrackCount else 0) :=
      fun x y p₂ e₂ ↦ by
        simp_rw [pow_backtrackCount_cons_cons θ p₂.1 e₂]
        by_cases hyv : y = v
        · subst hyv; simp only [↓reduceIte, mul_one]; simp_rw [sum_adjHom_const D x y]; ring
        · simp only [hyv, ↓reduceIte, mul_zero, sub_zero, mul_one]
          exact sum_adjHom_const D x v (θ ^ (p₂.1.cons e₂).backtrackCount)
    simp_rw [hsplit, sum_sub_distrib, ← mul_sum, ← sum_mul]
    congr 1
    · rw [Matrix.mul_apply]; refine sum_congr rfl fun x _ ↦ ?_
      rw [backtrackWalkMatrix_apply,
        sum_walkOfLength_succ D (k + 1) u x (fun q ↦ θ ^ q.backtrackCount)]
    · congr 1; refine sum_congr rfl fun x _ ↦ ?_
      refine (Fintype.sum_eq_single v fun y hyv ↦ ?_).trans ?_
      · simp [hyv]
      · simp
  have hterm2 : (∑ x : V, ∑ p₂ : D.WalkOfLength (k + 1) u v, ∑ e₂ : D.AdjHom v x,
      ∑ e₁ : D.AdjHom x v, θ ^ (p₂.1.cons e₂).backtrackCount) =
      D.backtrackWalkMatrix θ (k + 1) u v * D.returnDegMatrix R v v -
        (1 - θ) * ∑ z : V, ∑ p₃ : D.WalkOfLength k u z, ∑ e₃ : D.AdjHom z v,
          D.recipAdjMatrix R z v * θ ^ (p₃.1.cons e₃).backtrackCount := by
    have hx : ∀ x : V, (∑ p₂ : D.WalkOfLength (k + 1) u v, ∑ e₂ : D.AdjHom v x,
        ∑ e₁ : D.AdjHom x v, θ ^ (p₂.1.cons e₂).backtrackCount) =
        D.backtrackWalkMatrix θ (k + 1) u v * (adjMatrix D R v x * adjMatrix D R x v) -
          (1 - θ) * ∑ z : V, if z = x then ∑ p₃ : D.WalkOfLength k u z, ∑ e₃ : D.AdjHom z v,
            D.recipAdjMatrix R z v * θ ^ (p₃.1.cons e₃).backtrackCount else 0 := fun x ↦ by
      rw [sum_walkOfLength_succ D k u v
        (fun q ↦ ∑ e₂ : D.AdjHom v x, ∑ e₁ : D.AdjHom x v, θ ^ (q.cons e₂).backtrackCount)]
      have hz : ∀ (z : V) (p₃ : D.WalkOfLength k u z) (e₃ : D.AdjHom z v),
          (∑ e₂ : D.AdjHom v x, ∑ e₁ : D.AdjHom x v,
            θ ^ ((p₃.1.cons e₃).cons e₂).backtrackCount) =
            θ ^ (p₃.1.cons e₃).backtrackCount * (adjMatrix D R v x * adjMatrix D R x v) -
              (1 - θ) * if z = x then
                D.recipAdjMatrix R z v * θ ^ (p₃.1.cons e₃).backtrackCount else 0 :=
        fun z p₃ e₃ ↦ by
          have he₂ : ∀ e₂ : D.AdjHom v x,
              (∑ e₁ : D.AdjHom x v, θ ^ ((p₃.1.cons e₃).cons e₂).backtrackCount) =
                θ ^ ((p₃.1.cons e₃).cons e₂).backtrackCount * adjMatrix D R x v :=
            fun _ ↦ sum_adjHom_const D x v _
          simp_rw [he₂, pow_backtrackCount_cons_cons θ p₃.1 e₃]
          by_cases hzx : z = x
          · subst hzx; simp only [↓reduceIte, mul_one]
            rw [sum_adjHom_const D v z, D.recipAdjMatrix_apply_eq_mul R z v]; ring
          · simp only [hzx, ↓reduceIte, mul_zero, sub_zero, mul_one]
            rw [sum_adjHom_const D v x]; ring
      simp_rw [hz, sum_sub_distrib, ← mul_sum, ← sum_mul]
      congr 1
      · rw [backtrackWalkMatrix_apply,
          sum_walkOfLength_succ D k u v (fun q ↦ θ ^ q.backtrackCount)]
      · congr 1; refine sum_congr rfl fun z _ ↦ ?_
        by_cases hzx : z = x; · subst hzx; simp
        · simp [hzx]
    simp_rw [hx, sum_sub_distrib, ← mul_sum]
    congr 1
    · rw [returnDegMatrix_apply_self_eq_mul, Matrix.mul_apply]
    · congr 1; rw [sum_comm]; refine sum_congr rfl fun z _ ↦ ?_; simp
  have hterm3 : (∑ z : V, ∑ p₃ : D.WalkOfLength k u z, ∑ e₃ : D.AdjHom z v,
      D.recipAdjMatrix R z v * θ ^ (p₃.1.cons e₃).backtrackCount) =
      D.backtrackWalkMatrix θ (k + 1) u v -
        (D.backtrackWalkMatrix θ k * (adjMatrix D R - D.recipAdjMatrix R)) u v := by
    have hpt : ∀ (z : V) (p₃ : D.WalkOfLength k u z) (e₃ : D.AdjHom z v),
        D.recipAdjMatrix R z v * θ ^ (p₃.1.cons e₃).backtrackCount =
          θ ^ (p₃.1.cons e₃).backtrackCount -
            (adjMatrix D R z v - D.recipAdjMatrix R z v) * θ ^ p₃.1.backtrackCount :=
      fun z p₃ e₃ ↦ by
        have hzv : adjMatrix D R z v = 1 := adjMatrix_apply_of_adj e₃.down
        calc D.recipAdjMatrix R z v * θ ^ (p₃.1.cons e₃).backtrackCount
            = adjMatrix D R z v * θ ^ (p₃.1.cons e₃).backtrackCount -
                (adjMatrix D R z v - D.recipAdjMatrix R z v) *
                  θ ^ (p₃.1.cons e₃).backtrackCount := by ring
          _ = θ ^ (p₃.1.cons e₃).backtrackCount -
                (adjMatrix D R z v - D.recipAdjMatrix R z v) * θ ^ p₃.1.backtrackCount := by
            rw [sub_recipAdjMatrix_mul_pow_backtrackCount θ p₃.1 e₃, hzv, one_mul]
    simp_rw [hpt, sum_sub_distrib]
    congr 1
    · rw [backtrackWalkMatrix_apply,
        sum_walkOfLength_succ D k u v (fun q ↦ θ ^ q.backtrackCount)]
    · rw [Matrix.mul_apply]; refine sum_congr rfl fun z _ ↦ ?_
      have he₃ : ∀ p₃ : D.WalkOfLength k u z,
          (∑ _ : D.AdjHom z v,
            (adjMatrix D R z v - D.recipAdjMatrix R z v) * θ ^ p₃.1.backtrackCount) =
            θ ^ p₃.1.backtrackCount * (adjMatrix D R z v - D.recipAdjMatrix R z v) := fun p₃ ↦ by
        rw [sum_adjHom_const D z v]
        calc (adjMatrix D R z v - D.recipAdjMatrix R z v) * θ ^ p₃.1.backtrackCount *
              adjMatrix D R z v
            = θ ^ p₃.1.backtrackCount *
                ((adjMatrix D R z v - D.recipAdjMatrix R z v) * adjMatrix D R z v) := by ring
          _ = θ ^ p₃.1.backtrackCount * (adjMatrix D R z v - D.recipAdjMatrix R z v) := by
            rw [sub_recipAdjMatrix_mul_adjMatrix]
      simp_rw [he₃, ← sum_mul, backtrackWalkMatrix_apply, Matrix.sub_apply]
  have hdiag : (D.backtrackWalkMatrix θ (k + 1) *
      ((1 - θ) • (1 : Matrix V V R) - D.returnDegMatrix R)) u v =
      D.backtrackWalkMatrix θ (k + 1) u v * ((1 - θ) - D.returnDegMatrix R v v) := by
    rw [Matrix.mul_apply]
    have hw : ∀ w : V, D.backtrackWalkMatrix θ (k + 1) u w *
        ((1 - θ) • (1 : Matrix V V R) - D.returnDegMatrix R) w v =
        if w = v then
          D.backtrackWalkMatrix θ (k + 1) u v * ((1 - θ) - D.returnDegMatrix R v v)
        else 0 := fun w ↦ by
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hwv : w = v; · subst hwv; simp
      · simp [hwv]
    simp_rw [hw]; simp
  rw [hpeel2, hterm2, hterm3, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, hdiag]; ring

/-- **Unconditional four-term left recurrence**: obtained from `backtrackWalkMatrix_add_three` on
`D.reverse` via matrix transposition. -/
theorem backtrackWalkMatrix_add_three_left [Fintype V] [DecidableEq V] (D : Digraph V)
    {R : Type*} [CommRing R] (θ : R) (k : ℕ) :
    D.backtrackWalkMatrix θ (k + 3) =
      adjMatrix D R * D.backtrackWalkMatrix θ (k + 2) +
        (1 - θ) • (((1 - θ) • (1 : Matrix V V R) - D.returnDegMatrix R) *
          D.backtrackWalkMatrix θ (k + 1)) -
        (1 - θ) ^ 2 • ((adjMatrix D R - D.recipAdjMatrix R) * D.backtrackWalkMatrix θ k) := by
  have h := congrArg Matrix.transpose (D.reverse.backtrackWalkMatrix_add_three θ k)
  simpa only [backtrackWalkMatrix_reverse, Matrix.transpose_transpose, Matrix.transpose_sub,
    Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_one,
    adjMatrix_transpose, reverse_reverse, returnDegMatrix_reverse, returnDegMatrix_transpose,
    recipAdjMatrix_reverse, recipAdjMatrix_transpose] using h

/-- Bowen–Lanford length-$0$ evaluation: `D.nonbacktrackingWalkMatrix R 0 = 1`. -/
@[simp] theorem nonbacktrackingWalkMatrix_zero [Fintype V] [DecidableEq V] (D : Digraph V)
    (R : Type*) [Semiring R] : D.nonbacktrackingWalkMatrix R 0 = 1 := by
  rw [← backtrackWalkMatrix_zero_weight, backtrackWalkMatrix_zero]

/-- Bowen–Lanford length-$1$ evaluation: `D.nonbacktrackingWalkMatrix R 1 = D.adjMatrix R`. -/
@[simp] theorem nonbacktrackingWalkMatrix_one [Fintype V] (D : Digraph V) (R : Type*)
    [Semiring R] : D.nonbacktrackingWalkMatrix R 1 = adjMatrix D R := by
  rw [← backtrackWalkMatrix_zero_weight, backtrackWalkMatrix_one]

/-- Bowen–Lanford length-$2$ evaluation:
`D.nonbacktrackingWalkMatrix R 2 = adjMatrix D R ^ 2 - D.returnDegMatrix R`. -/
theorem nonbacktrackingWalkMatrix_two [Fintype V] [DecidableEq V] (D : Digraph V) (R : Type*)
    [CommRing R] :
    D.nonbacktrackingWalkMatrix R 2 = adjMatrix D R ^ 2 - D.returnDegMatrix R := by
  simpa using D.backtrackWalkMatrix_two (0 : R)

/-- **Bowen–Lanford four-term right recurrence** (`θ = 0` specialization) for nonbacktracking walk
matrices on an arbitrary finite digraph (possibly with self-loops). -/
theorem nonbacktrackingWalkMatrix_add_three [Fintype V] [DecidableEq V] (D : Digraph V)
    (R : Type*) [CommRing R] (k : ℕ) :
    D.nonbacktrackingWalkMatrix R (k + 3) =
      D.nonbacktrackingWalkMatrix R (k + 2) * adjMatrix D R +
        D.nonbacktrackingWalkMatrix R (k + 1) * (1 - D.returnDegMatrix R) -
        D.nonbacktrackingWalkMatrix R k * (adjMatrix D R - D.recipAdjMatrix R) := by
  simpa using D.backtrackWalkMatrix_add_three (0 : R) k

/-- **Bowen–Lanford four-term left recurrence** (`θ = 0` specialization) for nonbacktracking walk
matrices on an arbitrary finite digraph. -/
theorem nonbacktrackingWalkMatrix_add_three_left [Fintype V] [DecidableEq V] (D : Digraph V)
    (R : Type*) [CommRing R] (k : ℕ) :
    D.nonbacktrackingWalkMatrix R (k + 3) =
      adjMatrix D R * D.nonbacktrackingWalkMatrix R (k + 2) +
        (1 - D.returnDegMatrix R) * D.nonbacktrackingWalkMatrix R (k + 1) -
        (adjMatrix D R - D.recipAdjMatrix R) * D.nonbacktrackingWalkMatrix R k := by
  simpa using D.backtrackWalkMatrix_add_three_left (0 : R) k

/-- **Three-term recurrence on symmetric digraphs**: when `D.IsSymmetric`, the asymmetry defect
`A - S` vanishes and `D.backtrackWalkMatrix θ` obeys a three-term linear recurrence. -/
theorem IsSymmetric.backtrackWalkMatrix_add_three [Fintype V] [DecidableEq V] {D : Digraph V}
    (h : D.IsSymmetric) {R : Type*} [CommRing R] (θ : R) (k : ℕ) :
    D.backtrackWalkMatrix θ (k + 3) =
      D.backtrackWalkMatrix θ (k + 2) * adjMatrix D R +
        (1 - θ) • (D.backtrackWalkMatrix θ (k + 1) *
          ((1 - θ) • (1 : Matrix V V R) - D.returnDegMatrix R)) := by
  rw [D.backtrackWalkMatrix_add_three θ k, h.recipAdjMatrix_eq_adjMatrix]; simp

/-- Every directed walk in an oriented (asymmetric) digraph has backtrack count `0`. -/
theorem IsOriented.backtrackCount_eq_zero {D : Digraph V} (h : D.IsOriented) {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) : p.backtrackCount = 0 := by
  induction p with
  | nil => rfl
  | @cons _ z p₁ e₂ ih =>
    cases p₁ with
    | nil => rfl
    | @cons x y q e₁ =>
      let q' : TauCeti.ArrowWalk D.AdjHom u x := q
      have hne : x ≠ z := fun hxz ↦ h e₁.down (hxz ▸ e₂.down)
      change ((q'.cons e₁).cons e₂).backtrackCount = 0
      rw [TauCeti.ArrowWalk.backtrackCount_cons_cons_of_ne q' e₁ e₂ hne, ih]

/-- Every directed walk in an oriented (asymmetric) digraph is nonbacktracking. -/
theorem IsOriented.isNonbacktracking {D : Digraph V} (h : D.IsOriented) {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) : p.IsNonbacktracking :=
  (TauCeti.ArrowWalk.isNonbacktracking_iff_backtrackCount_eq_zero p).mpr
    (h.backtrackCount_eq_zero p)

/-- On an oriented (asymmetric) digraph, `D.backtrackWalkMatrix θ k` collapses to
`adjMatrix D R ^ k` for every weight `θ` over any semiring `R`. -/
theorem IsOriented.backtrackWalkMatrix_eq_pow [Fintype V] [DecidableEq V] {D : Digraph V}
    (h : D.IsOriented) {R : Type*} [Semiring R] (θ : R) (k : ℕ) :
    D.backtrackWalkMatrix θ k = adjMatrix D R ^ k := by
  ext u v; rw [backtrackWalkMatrix_apply, D.adjMatrix_pow_apply R k u v]
  simp [h.backtrackCount_eq_zero]

/-- On an oriented (asymmetric) digraph, `D.nonbacktrackingWalkMatrix R k` collapses to
`adjMatrix D R ^ k` over any semiring `R`. -/
theorem IsOriented.nonbacktrackingWalkMatrix_eq_pow [Fintype V] [DecidableEq V] {D : Digraph V}
    (h : D.IsOriented) (R : Type*) [Semiring R] (k : ℕ) :
    D.nonbacktrackingWalkMatrix R k = adjMatrix D R ^ k := by
  rw [← backtrackWalkMatrix_zero_weight, h.backtrackWalkMatrix_eq_pow]

end Recurrence
end Digraph

namespace SimpleGraph
section BacktrackRecurrence

/-- **Three-term recurrence for backtrack-downweighted walks on a simple graph**: on `G.toDigraph`,
`Q_{k+3}` satisfies the symmetric three-term recurrence driven by `G.adjMatrix R` and the degree
diagonal matrix `Matrix.diagonal fun u ↦ (G.degree u : R)`. -/
theorem backtrackWalkMatrix_toDigraph_add_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : Type*} [CommRing R] (θ : R) (k : ℕ) :
    G.toDigraph.backtrackWalkMatrix θ (k + 3) =
      G.toDigraph.backtrackWalkMatrix θ (k + 2) * G.adjMatrix R +
        (1 - θ) • (G.toDigraph.backtrackWalkMatrix θ (k + 1) *
          ((1 - θ) • (1 : Matrix V V R) - Matrix.diagonal fun u ↦ (G.degree u : R))) := by
  rw [(G.isSymmetric_toDigraph).backtrackWalkMatrix_add_three θ k, G.adjMatrix_toDigraph R,
    Digraph.returnDegMatrix_toDigraph G R]

end BacktrackRecurrence
end SimpleGraph

namespace Digraph
open PaperLib.Digraph (adjMatrix adjMatrix_apply)
section Witnesses

/-- Concrete nontrivial positive and negative witnesses for `TauCeti.ArrowWalk.IsNonbacktracking`
on `directedCycleTwo` (`Fin 2`): the single-arc walk `0 → 1` is nonbacktracking, whereas the
length-$2$ return walk `0 → 1 → 0` has backtrack count `1` and is not nonbacktracking. -/
theorem exists_directedCycleTwo_isNonbacktracking_witnesses :
    (∃ p : TauCeti.ArrowWalk directedCycleTwo.AdjHom 0 1,
      p.length = 1 ∧ p.IsNonbacktracking) ∧
    (∃ q : TauCeti.ArrowWalk directedCycleTwo.AdjHom 0 0,
      q.length = 2 ∧ q.backtrackCount = 1 ∧ ¬ q.IsNonbacktracking) := by
  let e01 : directedCycleTwo.AdjHom 0 1 := ⟨by decide⟩
  let e10 : directedCycleTwo.AdjHom 1 0 := ⟨by decide⟩
  refine ⟨⟨(TauCeti.ArrowWalk.nil 0).cons e01, rfl,
    TauCeti.ArrowWalk.isNonbacktracking_singleton e01⟩,
    ⟨((TauCeti.ArrowWalk.nil 0).cons e01).cons e10, rfl, ?_, ?_⟩⟩
  · simp [TauCeti.ArrowWalk.backtrackCount_cons_cons]
  · simp [TauCeti.ArrowWalk.isNonbacktracking_cons_cons]

private lemma adjMatrix_sq_directedCycleTwo_zero_zero :
    (adjMatrix directedCycleTwo ℚ ^ 2) 0 0 = 1 := by
  rw [sq, Matrix.mul_apply, Fin.sum_univ_two]; simp [adjMatrix_apply, directedCycleTwo_adj]

/-- Concrete nontrivial witness on `directedCycleTwo` (`Fin 2`) over `ℚ` at length `k = 2` proving
strict separation between `nonbacktrackingWalkMatrix`, `backtrackWalkMatrix (1 / 2)`, and
`adjMatrix ^ 2`. -/
theorem directedCycleTwo_backtrackWalkMatrix_strict_separation :
    directedCycleTwo.nonbacktrackingWalkMatrix ℚ 2 ≠
      directedCycleTwo.backtrackWalkMatrix (1 / 2 : ℚ) 2 ∧
    directedCycleTwo.backtrackWalkMatrix (1 / 2 : ℚ) 2 ≠
      adjMatrix directedCycleTwo ℚ ^ 2 ∧
    directedCycleTwo.nonbacktrackingWalkMatrix ℚ 2 ≠
      adjMatrix directedCycleTwo ℚ ^ 2 := by
  have hsq : (adjMatrix directedCycleTwo ℚ ^ 2) 0 0 = 1 := adjMatrix_sq_directedCycleTwo_zero_zero
  have hret : directedCycleTwo.returnDegMatrix ℚ 0 0 = 1 := by rw [returnDegMatrix_apply_self, hsq]
  have hnbt : directedCycleTwo.nonbacktrackingWalkMatrix ℚ 2 0 0 = 0 := by
    rw [nonbacktrackingWalkMatrix_two, Matrix.sub_apply, hsq, hret, sub_self]
  have hhalf : directedCycleTwo.backtrackWalkMatrix (1 / 2 : ℚ) 2 0 0 = 1 / 2 := by
    rw [backtrackWalkMatrix_two, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hsq, hret]
    norm_num
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0) h; rw [hnbt, hhalf] at h0
    norm_num at h0
  · have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0) h; rw [hhalf, hsq] at h0
    norm_num at h0
  · have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0) h; rw [hnbt, hsq] at h0
    norm_num at h0

end Witnesses
end Digraph
