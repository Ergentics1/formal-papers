module

public import PaperLib.Combinatorics.PolygonalComplex.Realization.IsoRotate

/-!
# Edge-Merging Construction for Polygonal Complexes

This module defines the mergeability predicate `IsMergeableFacePair` for two distinct faces of a
`TauCeti.PolygonalComplex.{0, 0, 0}` sharing a strictly interior edge, constructs the merged
polygonal complex `mergeFacePair C h`, and provides `@[simp]` evaluation lemmas for its vertices,
faces, and side counts.

## Main declarations

- `TauCeti.PolygonalComplex.IsMergeableFacePair`: specification for two distinct faces sharing a
  strictly interior edge.
- `TauCeti.PolygonalComplex.mergeFacePair`, `TauCeti.PolygonalComplex.mergeFaces_graph_V`,
  `TauCeti.PolygonalComplex.mergeFaces_Face`, `TauCeti.PolygonalComplex.mergeFaces_sides_none`,
  `TauCeti.PolygonalComplex.mergeFaces_sides_some`: merged polygonal complex and `@[simp]` API.
-/

public section

noncomputable section

namespace TauCeti.PolygonalComplex

/-! ### 1. Merged Polygonal Complex Specification -/

section MergeFaces

/-- Specification for merging two distinct faces `f₁` and `f₂` of `C` across a strictly interior
edge `side f₁ 0` (whose reverse is `side f₂ 0`), deleting that interior 1-cell and replacing
`f₁, f₂` by a single `(C.sides f₁ - 1) + (C.sides f₂ - 1)`-gon. -/
structure IsMergeableFacePair (C : PolygonalComplex.{0, 0, 0}) (f₁ f₂ : C.Face) : Prop where
  /-- The two faces being merged are distinct. -/
  ne : f₁ ≠ f₂
  /-- First face has at least 2 sides. -/
  two_le_sides₁ : 2 ≤ C.sides f₁
  /-- Second face has at least 2 sides. -/
  two_le_sides₂ : 2 ≤ C.sides f₂
  /-- Side 0 of `f₂` is the reverse of side 0 of `f₁`. -/
  side_zero_rev :
    C.side f₂ ⟨0, lt_of_lt_of_le (by decide) two_le_sides₂⟩ =
      C.graph.rev (C.side f₁ ⟨0, lt_of_lt_of_le (by decide) two_le_sides₁⟩)
  /-- The shared edge occurs only at side 0 of `f₁` and side 0 of `f₂`. -/
  interior_edge : ∀ (f : C.Face) (i : Fin (C.sides f)),
    C.graph.toGeomEdge (C.side f i) =
      C.graph.toGeomEdge (C.side f₁ ⟨0, lt_of_lt_of_le (by decide) two_le_sides₁⟩) →
    (f = f₁ ∧ i.1 = 0) ∨ (f = f₂ ∧ i.1 = 0)

/-- No non-initial side of `f₁` shares the geometric edge of `side f₁ 0`. -/
theorem merge_side_ne₁ {C : PolygonalComplex.{0, 0, 0}} {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) (j : ℕ) (hj0 : 0 < j) (hj : j < C.sides f₁) :
    C.graph.toGeomEdge (C.side f₁ ⟨j, hj⟩) ≠
      C.graph.toGeomEdge (C.side f₁ ⟨0, lt_of_lt_of_le (by decide) h.two_le_sides₁⟩) := by
  intro heq
  rcases h.interior_edge f₁ ⟨j, hj⟩ heq with ⟨_, h0⟩ | ⟨h12, _⟩
  · dsimp at h0; omega
  · exact h.ne h12

/-- No non-initial side of `f₂` shares the geometric edge of `side f₁ 0`. -/
theorem merge_side_ne₂ {C : PolygonalComplex.{0, 0, 0}} {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) (j : ℕ) (hj0 : 0 < j) (hj : j < C.sides f₂) :
    C.graph.toGeomEdge (C.side f₂ ⟨j, hj⟩) ≠
      C.graph.toGeomEdge (C.side f₁ ⟨0, lt_of_lt_of_le (by decide) h.two_le_sides₁⟩) := by
  intro heq
  rcases h.interior_edge f₂ ⟨j, hj⟩ heq with ⟨h21, _⟩ | ⟨_, h0⟩
  · exact h.ne h21.symm
  · dsimp at h0; omega

/-- No side of any face `f` distinct from `f₁` and `f₂` shares the geometric edge of `side f₁ 0`. -/
theorem merge_side_ne_other {C : PolygonalComplex.{0, 0, 0}} {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) {f : C.Face} (hf₁ : f ≠ f₁) (hf₂ : f ≠ f₂)
    (i : Fin (C.sides f)) :
    C.graph.toGeomEdge (C.side f i) ≠
      C.graph.toGeomEdge (C.side f₁ ⟨0, lt_of_lt_of_le (by decide) h.two_le_sides₁⟩) := by
  intro heq
  rcases h.interior_edge f i heq with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact hf₁ h1
  · exact hf₂ h2

private theorem finRotate_val_eq_merge {n : ℕ} (k : Fin n) :
    (finRotate n k).1 = (k.1 + 1) % n := by
  have hk := k.2
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  by_cases h1 : k.1 + 1 < m + 1
  · rw [finRotate_of_lt (by omega), Nat.mod_eq_of_lt h1]
  · have hkm : k = Fin.last m := Fin.ext (by dsimp [Fin.last]; omega)
    subst hkm; simp

/-- Subgraph obtained from `C.graph` by deleting the interior edge `side f₁ 0`. -/
@[expose] def mergedSerreGraph (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) : SerreGraph.{0, 0} where
  V := C.graph.V
  E := {d : C.graph.E //
    C.graph.toGeomEdge d ≠
      C.graph.toGeomEdge (C.side f₁ ⟨0, lt_of_lt_of_le (by decide) h.two_le_sides₁⟩)}
  src d := C.graph.src d.1
  rev d := ⟨C.graph.rev d.1, by rw [C.graph.toGeomEdge_rev]; exact d.2⟩
  rev_rev d := Subtype.ext (C.graph.rev_rev d.1)
  rev_ne d hd := C.graph.rev_ne d.1 (congrArg Subtype.val hd)

/-- The merged polygonal complex obtained from `C` by deleting the interior edge `side f₁ 0`
and gluing faces `f₁` and `f₂` into a single `(C.sides f₁ - 1) + (C.sides f₂ - 1)`-sided face
(`none`), while keeping all other faces (`some f`). -/
@[expose] def mergeFacePair (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) : PolygonalComplex.{0, 0, 0} where
  graph := mergedSerreGraph C h
  Face := Option {f : C.Face // f ≠ f₁ ∧ f ≠ f₂}
  sides
    | none => (C.sides f₁ - 1) + (C.sides f₂ - 1)
    | some f => C.sides f.1
  sides_pos
    | none => by have h1 := h.two_le_sides₁; have h2 := h.two_le_sides₂; dsimp; omega
    | some f => C.sides_pos f.1
  side
    | none, i =>
      if hi : i.1 < C.sides f₁ - 1 then
        ⟨C.side f₁ ⟨i.1 + 1, by have := h.two_le_sides₁; omega⟩,
          merge_side_ne₁ h (i.1 + 1) (by omega) (by have := h.two_le_sides₁; omega)⟩
      else
        ⟨C.side f₂ ⟨i.1 - (C.sides f₁ - 1) + 1, by
            have := h.two_le_sides₁; have := h.two_le_sides₂
            have hi2 := i.2
            change i.1 < (C.sides f₁ - 1) + (C.sides f₂ - 1) at hi2
            omega⟩,
          merge_side_ne₂ h (i.1 - (C.sides f₁ - 1) + 1) (by omega) (by
            have := h.two_le_sides₁; have := h.two_le_sides₂
            have hi2 := i.2
            change i.1 < (C.sides f₁ - 1) + (C.sides f₂ - 1) at hi2
            omega)⟩
    | some f, i => ⟨C.side f.1 i, merge_side_ne_other h f.2.1 f.2.2 i⟩
  tgt_side
    | none, i => by
      have hm : 1 ≤ C.sides f₁ - 1 := by have := h.two_le_sides₁; omega
      have hk : 1 ≤ C.sides f₂ - 1 := by have := h.two_le_sides₂; omega
      let m := C.sides f₁ - 1
      let k := C.sides f₂ - 1
      have hiN : i.1 < m + k := i.2
      change _ = _
      dsimp only [mergedSerreGraph] at *
      have hrot : (finRotate (C.sides f₁ - 1 + (C.sides f₂ - 1)) i).1 =
          if i.1 + 1 < m + k then i.1 + 1 else 0 := by
        rw [finRotate_val_eq_merge]
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have heq : i.1 + 1 = m + k := by omega
          rw [heq, Nat.mod_self]
      by_cases hi1 : i.1 < m
      · rw [dite_eq_left hi1]
        by_cases hi2 : i.1 + 1 < m
        · have hrot' : (finRotate (C.sides f₁ - 1 + (C.sides f₂ - 1)) i).1 = i.1 + 1 := by
            rw [hrot, ite_eq_left (by omega)]
          rw [dite_eq_left (by rw [hrot']; omega)]
          have hadj := C.tgt_side f₁ ⟨i.1 + 1, by have := h.two_le_sides₁; omega⟩
          have hfin : finRotate (C.sides f₁) ⟨i.1 + 1, by have := h.two_le_sides₁; omega⟩ =
              ⟨i.1 + 1 + 1, by have := h.two_le_sides₁; omega⟩ := by
            apply Fin.ext; rw [finRotate_val_eq_merge]; dsimp only
            exact Nat.mod_eq_of_lt (by have := h.two_le_sides₁; omega)
          rw [hfin] at hadj
          refine hadj.trans ?_
          congr 2; apply Fin.ext; dsimp only; omega
        · have him : i.1 + 1 = m := by omega
          have hrot' : (finRotate (C.sides f₁ - 1 + (C.sides f₂ - 1)) i).1 = m := by
            rw [hrot, ite_eq_left (by omega), him]
          rw [dite_eq_right (by omega)]
          have h1 : C.graph.tgt (C.side f₁ ⟨i.1 + 1, by have := h.two_le_sides₁; omega⟩) =
              C.graph.src (C.side f₁ ⟨0, by have := h.two_le_sides₁; omega⟩) := by
            have hadj := C.tgt_side f₁ ⟨i.1 + 1, by have := h.two_le_sides₁; omega⟩
            have hfin : finRotate (C.sides f₁) ⟨i.1 + 1, by have := h.two_le_sides₁; omega⟩ =
                ⟨0, by have := h.two_le_sides₁; omega⟩ := by
              apply Fin.ext; rw [finRotate_val_eq_merge]
              have heq : i.1 + 1 + 1 = C.sides f₁ := by have := h.two_le_sides₁; omega
              rw [heq, Nat.mod_self]
            rwa [hfin] at hadj
          have h2 : C.graph.src (C.side f₁ ⟨0, by have := h.two_le_sides₁; omega⟩) =
              C.graph.tgt (C.side f₂ ⟨0, by have := h.two_le_sides₂; omega⟩) := by
            rw [h.side_zero_rev, C.graph.tgt_rev]
          have h3 : C.graph.tgt (C.side f₂ ⟨0, by have := h.two_le_sides₂; omega⟩) =
              C.graph.src (C.side f₂ ⟨1, by have := h.two_le_sides₂; omega⟩) := by
            have hadj := C.tgt_side f₂ ⟨0, by have := h.two_le_sides₂; omega⟩
            have hfin : finRotate (C.sides f₂) ⟨0, by have := h.two_le_sides₂; omega⟩ =
                ⟨1, by have := h.two_le_sides₂; omega⟩ := by
              apply Fin.ext; rw [finRotate_val_eq_merge]
              exact Nat.mod_eq_of_lt h.two_le_sides₂
            rwa [hfin] at hadj
          refine h1.trans (h2.trans (h3.trans ?_))
          congr 2; apply Fin.ext; dsimp only; omega
      · rw [dite_eq_right hi1]
        by_cases hlast : i.1 + 1 < m + k
        · have hrot' : (finRotate (C.sides f₁ - 1 + (C.sides f₂ - 1)) i).1 = i.1 + 1 := by
            rw [hrot, ite_eq_left hlast]
          rw [dite_eq_right (by rw [hrot']; omega)]
          have hadj := C.tgt_side f₂ ⟨i.1 - m + 1, by have := h.two_le_sides₂; omega⟩
          have hfin : finRotate (C.sides f₂) ⟨i.1 - m + 1, by have := h.two_le_sides₂; omega⟩ =
              ⟨i.1 - m + 1 + 1, by have := h.two_le_sides₂; omega⟩ := by
            apply Fin.ext; rw [finRotate_val_eq_merge]; dsimp only
            exact Nat.mod_eq_of_lt (by have := h.two_le_sides₂; omega)
          rw [hfin] at hadj
          refine hadj.trans ?_
          congr 2; apply Fin.ext; dsimp only; omega
        · have hrot' : (finRotate (C.sides f₁ - 1 + (C.sides f₂ - 1)) i).1 = 0 := by
            rw [hrot, ite_eq_right hlast]
          rw [dite_eq_left (by omega)]
          have hil : i.1 - m + 1 = k := by omega
          have h1 : C.graph.tgt (C.side f₂ ⟨i.1 - m + 1, by have := h.two_le_sides₂; omega⟩) =
              C.graph.src (C.side f₂ ⟨0, by have := h.two_le_sides₂; omega⟩) := by
            have hadj := C.tgt_side f₂ ⟨i.1 - m + 1, by have := h.two_le_sides₂; omega⟩
            have hfin : finRotate (C.sides f₂) ⟨i.1 - m + 1, by have := h.two_le_sides₂; omega⟩ =
                ⟨0, by have := h.two_le_sides₂; omega⟩ := by
              apply Fin.ext; rw [finRotate_val_eq_merge]
              have heq : i.1 - m + 1 + 1 = C.sides f₂ := by have := h.two_le_sides₂; omega
              rw [heq, Nat.mod_self]
            rwa [hfin] at hadj
          have h2 : C.graph.src (C.side f₂ ⟨0, by have := h.two_le_sides₂; omega⟩) =
              C.graph.tgt (C.side f₁ ⟨0, by have := h.two_le_sides₁; omega⟩) := by
            rw [h.side_zero_rev, C.graph.src_rev]
          have h3 : C.graph.tgt (C.side f₁ ⟨0, by have := h.two_le_sides₁; omega⟩) =
              C.graph.src (C.side f₁ ⟨1, by have := h.two_le_sides₁; omega⟩) := by
            have hadj := C.tgt_side f₁ ⟨0, by have := h.two_le_sides₁; omega⟩
            have hfin : finRotate (C.sides f₁) ⟨0, by have := h.two_le_sides₁; omega⟩ =
                ⟨1, by have := h.two_le_sides₁; omega⟩ := by
              apply Fin.ext; rw [finRotate_val_eq_merge]
              exact Nat.mod_eq_of_lt h.two_le_sides₁
            rwa [hfin] at hadj
          refine h1.trans (h2.trans (h3.trans ?_))
          congr 2; apply Fin.ext; dsimp only; omega
    | some f, i => C.tgt_side f.1 i

@[simp]
theorem mergeFaces_graph_V (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) :
    (C.mergeFacePair h).graph.V = C.graph.V := rfl

@[simp]
theorem mergeFaces_Face (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) :
    (C.mergeFacePair h).Face = Option {f : C.Face // f ≠ f₁ ∧ f ≠ f₂} := rfl

@[simp]
theorem mergeFaces_sides_none (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) :
    (C.mergeFacePair h).sides none = (C.sides f₁ - 1) + (C.sides f₂ - 1) := rfl

@[simp]
theorem mergeFaces_sides_some (C : PolygonalComplex.{0, 0, 0}) {f₁ f₂ : C.Face}
    (h : IsMergeableFacePair C f₁ f₂) (f : {f : C.Face // f ≠ f₁ ∧ f ≠ f₂}) :
    (C.mergeFacePair h).sides (some f) = C.sides f.1 := rfl

end MergeFaces
end TauCeti.PolygonalComplex
