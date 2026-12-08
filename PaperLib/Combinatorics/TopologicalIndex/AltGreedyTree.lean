/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.TreeSwitch
public import PaperLib.Combinatorics.TopologicalIndex.GreedyTree

import Mathlib.Tactic.FinCases

/-!
# Vertex-Identification Tree Grafting and Alternating Greedy Trees

Reusable theory (under standard Lean axioms) of vertex-identification tree grafting, two-level
alternating greedy stars, and the recursive class of alternating greedy trees for an internal degree
sequence `d : List ℕ` (following Wang's rules `(a1)–(a3)`):

1. **Vertex-identification grafting (`SimpleGraph.graftAtLeaf`)**: identification map
   `SimpleGraph.graftEmb`, edge-set decomposition `SimpleGraph.graftEdgeEquiv`, tree
   preservation `SimpleGraph.isTree_graftAtLeaf`, exact vertex degrees and
   `SimpleGraph.internalDegreeMultiset_graftAtLeaf`, and topological sum decompositions
   `SimpleGraph.edgeWeightSum_graftAtLeaf` and
   `SimpleGraph.edgeDegreeSum_graftAtLeaf_of_degree_eq_one`.
2. **Two-level stars (`SimpleGraph.altGreedyStar`)**: finite two-level stars with prescribed root
   degree `k` and child internal degrees `cs`, tree proof `SimpleGraph.isTree_altGreedyStar`, exact
   degree formulas, and `SimpleGraph.internalDegreeMultiset_altGreedyStar`.
3. **Alternating greedy trees (`SimpleGraph.IsAltGreedyTree`, `SimpleGraph.altGreedyTree`)**:
   inductive predicate `SimpleGraph.IsAltGreedyCore` and universe-polymorphic
   `SimpleGraph.IsAltGreedyTree`, canonical realization `SimpleGraph.altGreedyTree` on
   `Fin (greedyTreeOrder d)`, isomorphism invariance, internal degree multiset, and index invariance
   `SimpleGraph.IsAltGreedyTree.edgeDegreeSum_eq` across all non-isomorphic realizations.
4. **Concrete `[Nontrivial]` witnesses**: realizations on `⊤ : SimpleGraph (Fin 2)`, `clawGraph 3`,
   and `quartetTree`, together with two non-isomorphic alternating greedy trees
   `SimpleGraph.altWitnessA` and `SimpleGraph.altWitnessB` for `[4, 3, 3, 3, 2, 2]` sharing
   identical `edgeDegreeSum` and `edgeDegreeCount`.

## Main declarations

- `SimpleGraph.graftEmb`, `SimpleGraph.graftAtLeaf`, `SimpleGraph.Iso.graftAtLeaf`,
  `SimpleGraph.graftEdgeEquiv`, `SimpleGraph.isTree_graftAtLeaf`, `SimpleGraph.card_graftAtLeaf`,
  `SimpleGraph.degree_graftAtLeaf_inl`, `SimpleGraph.degree_graftAtLeaf_inr`,
  `SimpleGraph.edgeWeightSum_graftAtLeaf`, `SimpleGraph.edgeDegreeSum_graftAtLeaf_of_degree_eq_one`,
  `SimpleGraph.internalDegreeMultiset_graftAtLeaf`.
- `SimpleGraph.AltGreedyStarVert`, `SimpleGraph.altGreedyStarRoot`, `SimpleGraph.altGreedyStar`,
  `SimpleGraph.isTree_altGreedyStar`, `SimpleGraph.degree_altGreedyStar_root`,
  `SimpleGraph.degree_altGreedyStar_inl`, `SimpleGraph.degree_altGreedyStar_inr`,
  `SimpleGraph.internalDegreeMultiset_altGreedyStar`.
- `SimpleGraph.IsAltGreedyCore`, `SimpleGraph.IsAltGreedyTree`, `SimpleGraph.altGreedyTree`,
  `SimpleGraph.isAltGreedyTree_altGreedyTree`, `SimpleGraph.isTree_altGreedyTree`,
  `SimpleGraph.internalDegreeMultiset_altGreedyTree`,
  `SimpleGraph.IsAltGreedyTree.edgeDegreeSum_eq`, `SimpleGraph.IsAltGreedyTree.edgeDegreeCount_eq`.
- `SimpleGraph.isAltGreedyTree_top_fin_two`, `SimpleGraph.isAltGreedyTree_clawGraph_three`,
  `SimpleGraph.isAltGreedyTree_quartetTree`, `SimpleGraph.altWitnessA`, `SimpleGraph.altWitnessB`,
  `SimpleGraph.isEmpty_iso_altWitnessA_altWitnessB`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Vertex-Identification Tree Grafting (`graftAtLeaf`) -/

section GraftAtLeaf

variable {V₁ V₂ : Type*}

private lemma altCount_multiset_map_filter_eq {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] (f : α → ℕ) (k : ℕ) :
    ((Finset.univ.val.filter p).map f).count k =
      (Finset.univ.filter fun a ↦ p a ∧ f a = k).card := by
  classical
  rw [Multiset.count_map, Multiset.filter_filter]
  have hf : (Finset.univ.filter fun a ↦ p a ∧ f a = k).val =
      (Finset.univ.val.filter fun a ↦ p a ∧ k = f a) := by
    rw [Finset.filter_val]; exact Multiset.filter_congr fun a _ ↦ by simp [eq_comm]
  rw [Finset.card_def, hf]
  exact congrArg Multiset.card (Multiset.filter_congr fun a _ ↦ by tauto)

/-- Canonical embedding of `V₂` into `V₁ ⊕ {w : V₂ // w ≠ r}` sending `r` to `.inl v`. -/
def graftEmb (v : V₁) (r : V₂) [DecidableEq V₂] (w : V₂) : V₁ ⊕ {x : V₂ // x ≠ r} :=
  if hw : w = r then .inl v else .inr ⟨w, hw⟩

/-- Definitional unfolding of `SimpleGraph.graftEmb`. -/
theorem graftEmb_def (v : V₁) (r : V₂) [DecidableEq V₂] (w : V₂) :
    graftEmb v r w = if hw : w = r then .inl v else .inr ⟨w, hw⟩ := rfl

@[simp, grind =] theorem graftEmb_self (v : V₁) (r : V₂) [DecidableEq V₂] :
    graftEmb v r r = .inl v := by simp [graftEmb_def]

@[simp] theorem graftEmb_of_ne (v : V₁) {r w : V₂} [DecidableEq V₂] (hw : w ≠ r) :
    graftEmb v r w = .inr ⟨w, hw⟩ := by simp [graftEmb_def, hw]

/-- `SimpleGraph.graftEmb v r` is injective. -/
theorem graftEmb_injective (v : V₁) (r : V₂) [DecidableEq V₂] :
    Function.Injective (graftEmb v r) := by
  intro a b hab; rw [graftEmb_def, graftEmb_def] at hab
  split_ifs at hab with ha hb
  · exact ha.trans hb.symm
  · exact congrArg Subtype.val (Sum.inr.inj hab)

/-- Vertex-identification grafting of `T₀` at root `r` onto vertex `v` of `S` on
`V₁ ⊕ {w : V₂ // w ≠ r}`. -/
def graftAtLeaf (S : SimpleGraph V₁) (v : V₁) (T₀ : SimpleGraph V₂) (r : V₂) :
    SimpleGraph (V₁ ⊕ {w : V₂ // w ≠ r}) where
  Adj
    | .inl a, .inl b => S.Adj a b
    | .inr x, .inr y => T₀.Adj x.1 y.1
    | .inl a, .inr y => a = v ∧ T₀.Adj r y.1
    | .inr x, .inl b => b = v ∧ T₀.Adj x.1 r
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> first | exact h.symm | exact ⟨h.1, h.2.symm⟩⟩
  loopless := ⟨fun | .inl a => S.loopless.irrefl a | .inr x => T₀.loopless.irrefl x.1⟩

/-- Definitional unfolding of `(graftAtLeaf S v T₀ r).Adj`. -/
theorem graftAtLeaf_def (S : SimpleGraph V₁) (v : V₁) (T₀ : SimpleGraph V₂) (r : V₂)
    (x y : V₁ ⊕ {w : V₂ // w ≠ r}) :
    (graftAtLeaf S v T₀ r).Adj x y ↔ match x, y with
      | .inl a, .inl b => S.Adj a b
      | .inr x', .inr y' => T₀.Adj x'.1 y'.1
      | .inl a, .inr y' => a = v ∧ T₀.Adj r y'.1
      | .inr x', .inl b => b = v ∧ T₀.Adj x'.1 r := Iff.rfl

/-- Decidability of adjacency in `graftAtLeaf S v T₀ r`. -/
instance instDecidableRelGraftAtLeafAdj [DecidableEq V₁] (S : SimpleGraph V₁) (v : V₁)
    (T₀ : SimpleGraph V₂) (r : V₂) [DecidableRel S.Adj] [DecidableRel T₀.Adj] :
    DecidableRel (graftAtLeaf S v T₀ r).Adj := fun x y ↦ by
  cases x <;> cases y <;> dsimp [graftAtLeaf] <;> infer_instance

@[simp, grind =] theorem graftAtLeaf_adj_inl_inl (S : SimpleGraph V₁) (v : V₁)
    (T₀ : SimpleGraph V₂) (r : V₂) (a b : V₁) :
    (graftAtLeaf S v T₀ r).Adj (.inl a) (.inl b) ↔ S.Adj a b := Iff.rfl

@[simp, grind =] theorem graftAtLeaf_adj_inr_inr (S : SimpleGraph V₁) (v : V₁)
    (T₀ : SimpleGraph V₂) (r : V₂) (x y : {w : V₂ // w ≠ r}) :
    (graftAtLeaf S v T₀ r).Adj (.inr x) (.inr y) ↔ T₀.Adj x.1 y.1 := Iff.rfl

@[simp, grind =] theorem graftAtLeaf_adj_inl_inr (S : SimpleGraph V₁) (v : V₁)
    (T₀ : SimpleGraph V₂) (r : V₂) (a : V₁) (y : {w : V₂ // w ≠ r}) :
    (graftAtLeaf S v T₀ r).Adj (.inl a) (.inr y) ↔ a = v ∧ T₀.Adj r y.1 := Iff.rfl

@[simp, grind =] theorem graftAtLeaf_adj_inr_inl (S : SimpleGraph V₁) (v : V₁)
    (T₀ : SimpleGraph V₂) (r : V₂) (x : {w : V₂ // w ≠ r}) (b : V₁) :
    (graftAtLeaf S v T₀ r).Adj (.inr x) (.inl b) ↔ b = v ∧ T₀.Adj x.1 r := Iff.rfl

/-- Pullback of adjacency along `SimpleGraph.graftEmb` agrees with `T₀.Adj`. -/
theorem graftEmb_adj_iff (S : SimpleGraph V₁) (v : V₁) (T₀ : SimpleGraph V₂) (r : V₂)
    [DecidableEq V₂] (x y : V₂) :
    (graftAtLeaf S v T₀ r).Adj (graftEmb v r x) (graftEmb v r y) ↔ T₀.Adj x y := by
  by_cases hx : x = r <;> by_cases hy : y = r <;> simp [hx, hy]

/-- Graph isomorphism compatibility for `graftAtLeaf`. -/
def Iso.graftAtLeaf {W₁ W₂ : Type*} {S₁ : SimpleGraph V₁} {S₂ : SimpleGraph W₁}
    {T₁ : SimpleGraph V₂} {T₂ : SimpleGraph W₂} (e₁ : S₁ ≃g S₂) (e₂ : T₁ ≃g T₂)
    (v : V₁) (r : V₂) :
    graftAtLeaf S₁ v T₁ r ≃g graftAtLeaf S₂ (e₁ v) T₂ (e₂ r) where
  toEquiv := Equiv.sumCongr e₁.toEquiv
    ⟨fun x ↦ ⟨e₂ x.1, fun h ↦ x.2 (e₂.injective h)⟩,
     fun y ↦ ⟨e₂.symm y.1, fun h ↦ y.2 (e₂.symm_apply_eq.mp h)⟩,
     fun x ↦ Subtype.ext (e₂.symm_apply_apply x.1), fun y ↦ Subtype.ext (e₂.apply_symm_apply y.1)⟩
  map_rel_iff' := by
    intro a b
    cases a <;> cases b <;> simp [e₁.map_rel_iff, e₂.map_rel_iff, e₁.injective.eq_iff]

/-- Edge decomposition `S.edgeSet ⊕ T₀.edgeSet ≃ (graftAtLeaf S v T₀ r).edgeSet`. -/
noncomputable def graftEdgeEquiv (S : SimpleGraph V₁) (v : V₁) (T₀ : SimpleGraph V₂) (r : V₂)
    [DecidableEq V₂] : S.edgeSet ⊕ T₀.edgeSet ≃ (graftAtLeaf S v T₀ r).edgeSet := by
  let f : S.edgeSet ⊕ T₀.edgeSet → (graftAtLeaf S v T₀ r).edgeSet
    | .inl ⟨e, he⟩ => ⟨Sym2.map Sum.inl e, by induction e using Sym2.ind with | _ a b => exact he⟩
    | .inr ⟨e, he⟩ => ⟨Sym2.map (graftEmb v r) e, by
        induction e using Sym2.ind with | _ x y => exact (graftEmb_adj_iff S v T₀ r x y).mpr he⟩
  have hLR : ∀ (e₁ : S.edgeSet) (e₂ : T₀.edgeSet), f (.inl e₁) ≠ f (.inr e₂) := by
    rintro ⟨e₁, _⟩ ⟨e₂, he₂⟩ h; induction e₂ using Sym2.ind with | _ x y =>
    have hnot : ∃ z : V₂, z ≠ r ∧ (z = x ∨ z = y) := by
      by_cases hxr : x = r
      · exact ⟨y, fun hyr ↦ T₀.ne_of_adj he₂ (hxr.trans hyr.symm), Or.inr rfl⟩
      · exact ⟨x, hxr, Or.inl rfl⟩
    obtain ⟨z, hzr, hzm⟩ := hnot
    have hz_mem : graftEmb v r z ∈ Sym2.map (graftEmb v r) s(x, y) :=
      Sym2.mem_map.mpr ⟨z, by rcases hzm with rfl | rfl <;> simp, rfl⟩
    have hz_in : Sum.inr ⟨z, hzr⟩ ∈ (f (.inl ⟨e₁, ‹_›⟩)).1 := by
      rw [congrArg Subtype.val h, ← graftEmb_of_ne v hzr]
      exact hz_mem
    rcases Sym2.mem_map.mp hz_in with ⟨_, _, hsum⟩; cases hsum
  refine Equiv.ofBijective f ⟨fun o₁ o₂ h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · rcases o₁ with ⟨e₁, he₁⟩ | ⟨e₁, he₁⟩ <;> rcases o₂ with ⟨e₂, he₂⟩ | ⟨e₂, he₂⟩
    · exact congrArg Sum.inl (Subtype.ext (Sym2.map.injective Sum.inl_injective
        (congrArg Subtype.val h)))
    · exact (hLR ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h).elim
    · exact (hLR ⟨e₂, he₂⟩ ⟨e₁, he₁⟩ h.symm).elim
    · exact congrArg Sum.inr (Subtype.ext (Sym2.map.injective (graftEmb_injective v r)
        (congrArg Subtype.val h)))
  · induction e using Sym2.ind with | _ a b =>
    rw [mem_edgeSet] at he; rcases a with a₁ | x <;> rcases b with b₁ | y
    · exact ⟨.inl ⟨s(a₁, b₁), he⟩, Subtype.ext rfl⟩
    · obtain ⟨rfl, hadj⟩ := (graftAtLeaf_adj_inl_inr S v T₀ r a₁ y).mp he
      exact ⟨.inr ⟨s(r, y.1), hadj⟩, Subtype.ext (by simp [f, y.2])⟩
    · obtain ⟨rfl, hadj⟩ := (graftAtLeaf_adj_inr_inl S v T₀ r x b₁).mp he
      exact ⟨.inr ⟨s(x.1, r), hadj⟩, Subtype.ext (by simp [f, x.2])⟩
    · exact ⟨.inr ⟨s(x.1, y.1), he⟩, Subtype.ext (by simp [f, x.2, y.2])⟩

@[simp] theorem graftEdgeEquiv_inl (S : SimpleGraph V₁) (v : V₁) (T₀ : SimpleGraph V₂) (r : V₂)
    [DecidableEq V₂] (e : S.edgeSet) :
    (graftEdgeEquiv S v T₀ r (.inl e)).1 = Sym2.map Sum.inl e.1 := rfl

@[simp] theorem graftEdgeEquiv_inr (S : SimpleGraph V₁) (v : V₁) (T₀ : SimpleGraph V₂) (r : V₂)
    [DecidableEq V₂] (e : T₀.edgeSet) :
    (graftEdgeEquiv S v T₀ r (.inr e)).1 = Sym2.map (graftEmb v r) e.1 := rfl

/-- Identifying two trees `S` and `T₀` at any pair of vertices `v` and `r` produces a tree. -/
theorem isTree_graftAtLeaf {S : SimpleGraph V₁} {T₀ : SimpleGraph V₂}
    (hS : S.IsTree) (hT₀ : T₀.IsTree) (v : V₁) (r : V₂) : (graftAtLeaf S v T₀ r).IsTree := by
  classical
  let G := graftAtLeaf S v T₀ r
  have hreach : ∀ z : V₁ ⊕ {w : V₂ // w ≠ r}, G.Reachable (.inl v) z := fun
    | .inl a => (hS.connected v a).map ⟨Sum.inl, fun h ↦ h⟩
    | .inr x => by
      have h := (hT₀.connected r x.1).map
        ⟨graftEmb v r, fun {a b} hab ↦ (graftEmb_adj_iff S v T₀ r a b).mpr hab⟩
      simpa [graftEmb_self, graftEmb_of_ne v x.2] using h
  let pR : V₁ ⊕ {w : V₂ // w ≠ r} → V₂ := Sum.elim (fun _ ↦ r) Subtype.val
  have hpR_bridge : ∀ {a b : V₁ ⊕ {w : V₂ // w ≠ r}}, G.Adj a b → T₀.Adj (pR a) (pR b) →
      (∀ {c d}, G.Adj c d → s(c, d) ≠ s(a, b) → s(pR c, pR d) ≠ s(pR a, pR b)) →
      G.IsBridge s(a, b) := by
    intro a b _ hT₀ab hno; rw [isBridge_iff]; rintro ⟨p⟩
    have hproj : ∀ {c d} (q : (G.deleteEdges {s(a, b)}).Walk c d),
        (T₀.deleteEdges {s(pR a, pR b)}).Reachable (pR c) (pR d) := fun q ↦ by
      induction q with
      | nil => exact Reachable.rfl
      | @cons c d _ hcd _ ih =>
        refine Reachable.trans ?_ ih; rw [deleteEdges_adj] at hcd
        have hne : s(c, d) ≠ s(a, b) := fun h ↦ hcd.2 (Set.mem_singleton_iff.mpr h)
        cases c <;> cases d
        · exact Reachable.rfl
        · exact Adj.reachable (deleteEdges_adj.mpr ⟨hcd.1.2, fun h ↦ hno hcd.1 hne h⟩)
        · exact Adj.reachable (deleteEdges_adj.mpr ⟨hcd.1.2, fun h ↦ hno hcd.1 hne h⟩)
        · exact Adj.reachable (deleteEdges_adj.mpr ⟨hcd.1, fun h ↦ hno hcd.1 hne h⟩)
    exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT₀.isAcyclic hT₀ab) (hproj p)
  refine ⟨(connected_iff _).mpr ⟨fun x y ↦ (hreach x).symm.trans (hreach y), ⟨.inl v⟩⟩,
    isAcyclic_iff_forall_adj_isBridge.mpr fun a b hab ↦ ?_⟩
  rcases a with a₁ | a₂ <;> rcases b with b₁ | b₂
  · rw [isBridge_iff]; rintro ⟨p⟩
    let pL : V₁ ⊕ {w : V₂ // w ≠ r} → V₁ := Sum.elim id (fun _ ↦ v)
    have hproj : ∀ {c d} (q : (G.deleteEdges {s(.inl a₁, .inl b₁)}).Walk c d),
        (S.deleteEdges {s(a₁, b₁)}).Reachable (pL c) (pL d) := fun q ↦ by
      induction q with
      | nil => exact Reachable.rfl
      | @cons c d _ hcd _ ih =>
        refine Reachable.trans ?_ ih; rw [deleteEdges_adj] at hcd
        cases c <;> cases d
        · exact Adj.reachable (deleteEdges_adj.mpr ⟨hcd.1, fun h ↦
            hcd.2 (by simpa [pL, Sym2.eq_iff] using h)⟩)
        · simp [pL, hcd.1.1]
        · simp [pL, hcd.1.1]
        · exact Reachable.rfl
    exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hS.isAcyclic hab) (hproj p)
  · obtain ⟨rfl, hadj_r⟩ := (graftAtLeaf_adj_inl_inr S v T₀ r a₁ b₂).mp hab
    refine hpR_bridge hab hadj_r fun {c d} hcd hne h ↦ ?_
    rcases c with c₁ | c₂ <;> rcases d with d₁ | d₂ <;>
      simp only [pR, Sum.elim_inl, Sum.elim_inr, Sym2.eq_iff] at h
    · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact b₂.2 h2.symm; exact b₂.2 h1.symm]
    · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hne (by rw [hcd.1, Subtype.ext h2])
      · exact b₂.2 h1.symm
    · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact c₂.2 h1
      · exact hne (by rw [hcd.1, Subtype.ext h1, Sym2.eq_swap])
    · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact c₂.2 h1; exact d₂.2 h2]
  · obtain ⟨rfl, hadj_r⟩ := (graftAtLeaf_adj_inr_inl S v T₀ r a₂ b₁).mp hab
    refine hpR_bridge hab hadj_r fun {c d} hcd hne h ↦ ?_
    rcases c with c₁ | c₂ <;> rcases d with d₁ | d₂ <;>
      simp only [pR, Sum.elim_inl, Sum.elim_inr, Sym2.eq_iff] at h
    · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact a₂.2 h1.symm; exact a₂.2 h2.symm]
    · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact a₂.2 h1.symm
      · exact hne (by rw [hcd.1, Subtype.ext h2, Sym2.eq_swap])
    · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hne (by rw [hcd.1, Subtype.ext h1])
      · exact a₂.2 h2.symm
    · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact d₂.2 h2; exact c₂.2 h1]
  · refine hpR_bridge hab hab fun {c d} _ hne h ↦ ?_
    rcases c with c₁ | c₂ <;> rcases d with d₁ | d₂ <;>
      simp only [pR, Sum.elim_inl, Sum.elim_inr, Sym2.eq_iff] at h
    · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact a₂.2 h1.symm; exact b₂.2 h1.symm]
    · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact a₂.2 h1.symm; exact b₂.2 h1.symm]
    · rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact b₂.2 h2.symm; exact a₂.2 h2.symm]
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne (by rw [Subtype.ext h1, Subtype.ext h2])
      · exact hne (by rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap])

section GraftFinite

variable [Fintype V₁] [Fintype V₂]
variable (S : SimpleGraph V₁) (v : V₁) (T₀ : SimpleGraph V₂) (r : V₂)

/-- Vertex cardinality balance `|V(graftAtLeaf S v T₀ r)| + 1 = |V₁| + |V₂|`. -/
theorem card_graftAtLeaf [DecidableEq V₂] :
    Fintype.card (V₁ ⊕ {w : V₂ // w ≠ r}) + 1 = Fintype.card V₁ + Fintype.card V₂ := by
  rw [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have h1 : 1 ≤ Fintype.card V₂ := Fintype.card_pos_iff.mpr ⟨r⟩
  omega

variable [DecidableEq V₁] [DecidableEq V₂] [DecidableRel S.Adj] [DecidableRel T₀.Adj]

/-- Exact vertex degree formula on the left summand of `graftAtLeaf`. -/
theorem degree_graftAtLeaf_inl (a : V₁) :
    (graftAtLeaf S v T₀ r).degree (.inl a) =
      if a = v then S.degree v + T₀.degree r else S.degree a := by
  split_ifs with hav
  · subst hav
    rw [← (graftAtLeaf S a T₀ r).card_neighborSet_eq_degree, ← S.card_neighborSet_eq_degree,
      ← T₀.card_neighborSet_eq_degree, ← Fintype.card_sum]
    exact (Fintype.card_congr
      { toFun := fun | .inl b => ⟨.inl b.1, b.2⟩ | .inr w => ⟨.inr ⟨w.1, w.2.ne'⟩, ⟨rfl, w.2⟩⟩
        invFun := fun | ⟨.inl b, hb⟩ => .inl ⟨b, hb⟩ | ⟨.inr w, hw⟩ => .inr ⟨w.1, hw.2⟩
        left_inv := fun | .inl _ => rfl | .inr _ => rfl
        right_inv := fun | ⟨.inl _, _⟩ => rfl | ⟨.inr _, _⟩ => rfl }).symm
  · rw [← (graftAtLeaf S v T₀ r).card_neighborSet_eq_degree, ← S.card_neighborSet_eq_degree]
    exact (Fintype.card_congr
      { toFun := fun b ↦ ⟨.inl b.1, b.2⟩
        invFun := fun | ⟨.inl b, hb⟩ => ⟨b, hb⟩ | ⟨.inr _, hw⟩ => (hav hw.1).elim
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun | ⟨.inl _, _⟩ => rfl | ⟨.inr _, hw⟩ => (hav hw.1).elim }).symm

@[simp]
theorem degree_graftAtLeaf_inl_self :
    (graftAtLeaf S v T₀ r).degree (.inl v) = S.degree v + T₀.degree r := by
  simp [degree_graftAtLeaf_inl]

/-- Degrees of non-identified left-summand vertices are unchanged under `graftAtLeaf`. -/
theorem degree_graftAtLeaf_inl_ne {a : V₁} (ha : a ≠ v) :
    (graftAtLeaf S v T₀ r).degree (.inl a) = S.degree a := by
  simp [degree_graftAtLeaf_inl, ha]

/-- Degrees of non-root right-summand vertices are unchanged under `graftAtLeaf`. -/
theorem degree_graftAtLeaf_inr (x : {w : V₂ // w ≠ r}) :
    (graftAtLeaf S v T₀ r).degree (.inr x) = T₀.degree x.1 := by
  rw [← (graftAtLeaf S v T₀ r).card_neighborSet_eq_degree, ← T₀.card_neighborSet_eq_degree]
  let e : ↥(T₀.neighborSet x.1) ≃ ↥((graftAtLeaf S v T₀ r).neighborSet (.inr x)) :=
    { toFun := fun w ↦ ⟨graftEmb v r w.1, by
        have hw : T₀.Adj x.1 w.1 := (T₀.mem_neighborSet x.1 w.1).mp w.2
        by_cases hwr : w.1 = r
        · rw [graftEmb_def, dite_eq_left_of_eq_true (eq_true hwr)]
          exact ⟨rfl, (congrArg (T₀.Adj x.1) hwr).mp hw⟩
        · rw [graftEmb_of_ne v hwr]; exact hw⟩
      invFun := fun
        | ⟨.inl _, ha⟩ => ⟨r, ((graftAtLeaf_adj_inr_inl S v T₀ r x _).mp ha).2⟩
        | ⟨.inr y, hy⟩ => ⟨y.1, hy⟩
      left_inv := fun w ↦ by
        dsimp [graftEmb]; split_ifs with hwr
        · exact Subtype.ext hwr.symm
        · rfl
      right_inv := fun
        | ⟨.inl a, ha⟩ => by simp [((graftAtLeaf_adj_inr_inl S v T₀ r x a).mp ha).1]
        | ⟨.inr y, _⟩ => by simp [y.2] }
  exact (Fintype.card_congr e).symm

/-- Exact vertex degree formula on the `graftEmb` image of `V₂`. -/
theorem degree_graftAtLeaf_graftEmb (w : V₂) :
    (graftAtLeaf S v T₀ r).degree (graftEmb v r w) =
      if w = r then S.degree v + T₀.degree r else T₀.degree w := by
  split_ifs with hw
  · subst hw; rw [graftEmb_self, degree_graftAtLeaf_inl_self]
  · rw [graftEmb_of_ne v hw, degree_graftAtLeaf_inr]

/-- Exact edge-weight sum decomposition under `graftAtLeaf`. -/
theorem edgeWeightSum_graftAtLeaf
    (φ : (V₁ ⊕ {w : V₂ // w ≠ r}) → (V₁ ⊕ {w : V₂ // w ≠ r}) → ℝ)
    (hφ : ∀ x y, φ x y = φ y x) :
    (graftAtLeaf S v T₀ r).symEdgeWeightSum φ hφ =
      S.symEdgeWeightSum (fun a b ↦ φ (.inl a) (.inl b)) (fun _ _ ↦ hφ _ _) +
        T₀.symEdgeWeightSum (fun x y ↦ φ (graftEmb v r x) (graftEmb v r y))
          (fun _ _ ↦ hφ _ _) := by
  classical
  let G := graftAtLeaf S v T₀ r
  let eFin : ↥S.edgeFinset ⊕ ↥T₀.edgeFinset ≃ ↥G.edgeFinset :=
    (Equiv.sumCongr
      ⟨fun a ↦ ⟨a.1, S.mem_edgeFinset.mp a.2⟩, fun a ↦ ⟨a.1, S.mem_edgeFinset.mpr a.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
      ⟨fun b ↦ ⟨b.1, T₀.mem_edgeFinset.mp b.2⟩, fun b ↦ ⟨b.1, T₀.mem_edgeFinset.mpr b.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩).trans
    ((graftEdgeEquiv S v T₀ r).trans
      ⟨fun c ↦ ⟨c.1, G.mem_edgeFinset.mpr c.2⟩, fun c ↦ ⟨c.1, G.mem_edgeFinset.mp c.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩)
  let g : ↥S.edgeFinset ⊕ ↥T₀.edgeFinset → ℝ := Sum.elim
    (fun a ↦ Sym2.lift ⟨fun u w ↦ φ (.inl u) (.inl w), fun _ _ ↦ hφ _ _⟩ a.1)
    (fun b ↦ Sym2.lift ⟨fun x y ↦ φ (graftEmb v r x) (graftEmb v r y), fun _ _ ↦ hφ _ _⟩ b.1)
  have heq : ∀ x : ↥S.edgeFinset ⊕ ↥T₀.edgeFinset, g x = Sym2.lift ⟨φ, hφ⟩ (eFin x).1 := by
    rintro (⟨a, _⟩ | ⟨b, _⟩)
    · induction a using Sym2.ind with | _ x y => rfl
    · induction b using Sym2.ind with | _ x y => rfl
  rw [edgeWeightSum_def, edgeWeightSum_def, edgeWeightSum_def, ← Finset.sum_coe_sort G.edgeFinset,
    ← Finset.sum_coe_sort S.edgeFinset, ← Finset.sum_coe_sort T₀.edgeFinset,
    ← Fintype.sum_equiv eFin g (fun c ↦ Sym2.lift ⟨φ, hφ⟩ c.1) heq]
  exact Fintype.sum_sum_type g

/-- Exact `edgeDegreeSum` change under grafting `T₀` at root `r` onto a leaf `v` of `S` whose
unique neighbor is `u`. -/
theorem edgeDegreeSum_graftAtLeaf_of_degree_eq_one
    (hv : S.degree v = 1) {u : V₁} (hu : S.Adj v u)
    (f : ℕ → ℕ → ℝ) (hf : ∀ x y, f x y = f y x) :
    (graftAtLeaf S v T₀ r).edgeDegreeSum f hf =
      S.edgeDegreeSum f hf - f 1 (S.degree u) + f (1 + T₀.degree r) (S.degree u) +
        T₀.symEdgeWeightSum
          (fun x y ↦ f (if x = r then 1 + T₀.degree r else T₀.degree x)
                       (if y = r then 1 + T₀.degree r else T₀.degree y))
          (fun _ _ ↦ hf _ _) := by
  classical
  let G := graftAtLeaf S v T₀ r
  rw [edgeDegreeSum_def, edgeWeightSum_graftAtLeaf]
  have hT₀ :
      T₀.symEdgeWeightSum (fun x y ↦ f (G.degree (graftEmb v r x)) (G.degree (graftEmb v r y)))
          (fun _ _ ↦ hf _ _) =
        T₀.symEdgeWeightSum
          (fun x y ↦ f (if x = r then 1 + T₀.degree r else T₀.degree x)
                       (if y = r then 1 + T₀.degree r else T₀.degree y))
          (fun _ _ ↦ hf _ _) :=
    T₀.edgeWeightSum_congr _ _ fun x y _ ↦ by simp [G, degree_graftAtLeaf_graftEmb, hv]
  have hS_diff :
      S.symEdgeWeightSum (fun a b ↦ f (G.degree (.inl a)) (G.degree (.inl b))) (fun _ _ ↦ hf _ _) =
        S.edgeDegreeSum f hf - f 1 (S.degree u) + f (1 + T₀.degree r) (S.degree u) := by
    have he_mem : s(v, u) ∈ S.edgeFinset := S.mem_edgeFinset.mpr hu
    have huniq : ∀ {a b : V₁}, S.Adj a b → s(a, b) ≠ s(v, u) → a ≠ v ∧ b ≠ v := by
      intro a b hab hne; obtain ⟨_, _, hq⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
      exact ⟨fun hav ↦ hne (by subst hav; rw [(hq b hab).trans (hq u hu).symm]),
             fun hbv ↦ hne (by subst hbv; rw [Sym2.eq_swap, (hq a hab.symm).trans (hq u hu).symm])⟩
    have hlhs := Finset.add_sum_erase S.edgeFinset
      (fun e ↦ Sym2.lift ⟨fun a b ↦ f (G.degree (.inl a)) (G.degree (.inl b)),
        fun _ _ ↦ hf _ _⟩ e) he_mem
    have hrhs := Finset.add_sum_erase S.edgeFinset
      (fun e ↦ Sym2.lift ⟨fun a b ↦ f (S.degree a) (S.degree b), fun _ _ ↦ hf _ _⟩ e) he_mem
    have hrest :
        ∑ e ∈ S.edgeFinset.erase s(v, u),
          Sym2.lift ⟨fun a b ↦ f (G.degree (.inl a)) (G.degree (.inl b)),
            fun _ _ ↦ hf _ _⟩ e =
        ∑ e ∈ S.edgeFinset.erase s(v, u),
          Sym2.lift ⟨fun a b ↦ f (S.degree a) (S.degree b), fun _ _ ↦ hf _ _⟩ e := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rcases Finset.mem_erase.mp he with ⟨hne, heS⟩
      induction e using Sym2.ind with | _ a b =>
      obtain ⟨ha, hb⟩ := huniq (S.mem_edgeFinset.mp heS) hne
      simp [G, degree_graftAtLeaf_inl_ne, ha, hb]
    have hvu_lhs : Sym2.lift ⟨fun a b ↦ f (G.degree (.inl a)) (G.degree (.inl b)),
        fun _ _ ↦ hf _ _⟩ s(v, u) = f (1 + T₀.degree r) (S.degree u) := by
      simp [G, degree_graftAtLeaf_inl_self, degree_graftAtLeaf_inl_ne S v T₀ r hu.ne', hv]
    have hvu_rhs : Sym2.lift ⟨fun a b ↦ f (S.degree a) (S.degree b),
        fun _ _ ↦ hf _ _⟩ s(v, u) = f 1 (S.degree u) := by simp [hv]
    rw [edgeWeightSum_def, edgeDegreeSum_def, edgeWeightSum_def]; linarith
  rw [hT₀, hS_diff]

/-- Exact internal degree multiset decomposition under grafting `T₀` onto a leaf `v` of `S`. -/
theorem internalDegreeMultiset_graftAtLeaf (hv : S.degree v = 1) (hr : 1 ≤ T₀.degree r) :
    (graftAtLeaf S v T₀ r).internalDegreeMultiset =
      S.internalDegreeMultiset +
        ((1 + T₀.degree r) ::ₘ
          ((Finset.univ.val.filter fun w ↦ w ≠ r ∧ 2 ≤ T₀.degree w).map
            (fun w ↦ T₀.degree w))) := by
  classical
  let G := graftAtLeaf S v T₀ r
  refine Multiset.ext.mpr fun k ↦ ?_
  rw [internalDegreeMultiset_def, internalDegreeMultiset_def, altCount_multiset_map_filter_eq,
    Multiset.count_add, altCount_multiset_map_filter_eq, Multiset.count_cons,
    altCount_multiset_map_filter_eq]
  by_cases hk : 2 ≤ k
  · have hpart :
        (Finset.univ.filter fun z : V₁ ⊕ {w : V₂ // w ≠ r} ↦
            2 ≤ G.degree z ∧ G.degree z = k).card =
          (Finset.univ.filter fun a : V₁ ↦ 2 ≤ G.degree (.inl a) ∧ G.degree (.inl a) = k).card +
          (Finset.univ.filter fun x : {w : V₂ // w ≠ r} ↦
            2 ≤ G.degree (.inr x) ∧ G.degree (.inr x) = k).card := by
      let e : {a : V₁ // 2 ≤ G.degree (.inl a) ∧ G.degree (.inl a) = k} ⊕
            {x : {w : V₂ // w ≠ r} // 2 ≤ G.degree (.inr x) ∧ G.degree (.inr x) = k} ≃
            {z : V₁ ⊕ {w : V₂ // w ≠ r} // 2 ≤ G.degree z ∧ G.degree z = k} :=
        { toFun := fun | .inl ⟨a, ha⟩ => ⟨.inl a, ha⟩ | .inr ⟨x, hx⟩ => ⟨.inr x, hx⟩
          invFun := fun | ⟨.inl a, ha⟩ => .inl ⟨a, ha⟩ | ⟨.inr x, hx⟩ => .inr ⟨x, hx⟩
          left_inv := fun | .inl _ => rfl | .inr _ => rfl
          right_inv := fun | ⟨.inl _, _⟩ => rfl | ⟨.inr _, _⟩ => rfl }
      have hs := Fintype.card_sum
        (α := {a : V₁ // 2 ≤ G.degree (.inl a) ∧ G.degree (.inl a) = k})
        (β := {x : {w : V₂ // w ≠ r} // 2 ≤ G.degree (.inr x) ∧ G.degree (.inr x) = k})
      simpa only [Fintype.card_coe, Finset.card_filter, Fintype.card_subtype] using
        (Fintype.card_congr e).symm.trans hs
    have hL :
        (Finset.univ.filter fun a : V₁ ↦ 2 ≤ G.degree (.inl a) ∧ G.degree (.inl a) = k).card =
          (Finset.univ.filter fun a : V₁ ↦ 2 ≤ S.degree a ∧ S.degree a = k).card +
            (if 1 + T₀.degree r = k then 1 else 0) := by
      have hv_not : v ∉ Finset.univ.filter (fun a : V₁ ↦ 2 ≤ S.degree a ∧ S.degree a = k) := by
        simp [hv]
      have h1 : Finset.univ.filter (fun a : V₁ ↦ 2 ≤ G.degree (.inl a) ∧ G.degree (.inl a) = k) =
          if 1 + T₀.degree r = k then
            insert v (Finset.univ.filter fun a : V₁ ↦ 2 ≤ S.degree a ∧ S.degree a = k)
          else Finset.univ.filter fun a : V₁ ↦ 2 ≤ S.degree a ∧ S.degree a = k := by
        split_ifs with hkv
        · ext a; by_cases hav : a = v
          · simp [hav, G, degree_graftAtLeaf_inl, hv, hkv, hk]
          · simp [hav, G, degree_graftAtLeaf_inl]
        · ext a; by_cases hav : a = v <;> simp [hav, G, degree_graftAtLeaf_inl, hv, hkv]
      rw [h1]; split_ifs with hkv
      · rw [Finset.card_insert_of_notMem hv_not]
      · omega
    have hR :
        (Finset.univ.filter fun x : {w : V₂ // w ≠ r} ↦
            2 ≤ G.degree (.inr x) ∧ G.degree (.inr x) = k).card =
          (Finset.univ.filter fun w : V₂ ↦ (w ≠ r ∧ 2 ≤ T₀.degree w) ∧ T₀.degree w = k).card := by
      refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦ ?_)
      · rcases Finset.mem_filter.mp hx with ⟨_, h1, h2⟩
        rw [degree_graftAtLeaf_inr] at h1 h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x.2, h1⟩, h2⟩
      · rcases Finset.mem_filter.mp hw with ⟨_, ⟨hwr, h1⟩, h2⟩
        exact ⟨⟨w, hwr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [degree_graftAtLeaf_inr]; exact ⟨h1, h2⟩⟩, rfl⟩
    dsimp only [G] at hpart; rw [hpart, hL, hR]; simp only [eq_comm]; omega
  · have hz1 : (Finset.univ.filter fun a ↦ 2 ≤ (graftAtLeaf S v T₀ r).degree a ∧
        (graftAtLeaf S v T₀ r).degree a = k).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ h ↦ hk (h.2 ▸ h.1))
    have hz2 : (Finset.univ.filter fun a ↦ 2 ≤ S.degree a ∧ S.degree a = k).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ h ↦ hk (h.2 ▸ h.1))
    have hz3 : (Finset.univ.filter fun a ↦ (a ≠ r ∧ 2 ≤ T₀.degree a) ∧ T₀.degree a = k).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ h ↦ hk (h.2 ▸ h.1.2))
    rw [hz1, hz2, hz3]; split_ifs <;> omega

end GraftFinite

end GraftAtLeaf

/-! ### 2. Two-Level Alternating Greedy Stars (`altGreedyStar`) -/

section AltGreedyStar

/-- Vertex type of the two-level star `SimpleGraph.altGreedyStar k cs`. -/
abbrev AltGreedyStarVert (k : ℕ) (cs : List ℕ) : Type :=
  Option (Fin k ⊕ Σ i : Fin (min k cs.length), Fin (cs.getD i.1 0 - 1))

/-- Canonical root of `SimpleGraph.altGreedyStar k cs`. -/
def altGreedyStarRoot (k : ℕ) (cs : List ℕ) : AltGreedyStarVert k cs := none

/-- Canonical root of `altGreedyStar k cs` equals `none`. -/
@[simp] theorem altGreedyStarRoot_eq_none (k : ℕ) (cs : List ℕ) :
    altGreedyStarRoot k cs = none := rfl

/-- Two-level star with root `none` of degree `k`, `k` first-level children `some (.inl i)`,
and `cs[i] - 1` leaf grandchildren attached to child `i` for `i < min k cs.length`. -/
def altGreedyStar (k : ℕ) (cs : List ℕ) : SimpleGraph (AltGreedyStarVert k cs) where
  Adj
    | none, some (.inl _) => True
    | some (.inl _), none => True
    | some (.inl i), some (.inr p) => i.1 = p.1.1
    | some (.inr p), some (.inl i) => i.1 = p.1.1
    | _, _ => False
  symm := ⟨fun a b h ↦ by
    rcases a with _ | (i | p) <;> rcases b with _ | (j | q) <;> simp_all⟩
  loopless := ⟨fun a h ↦ by rcases a with _ | (i | p) <;> simp_all⟩

/-- Decidability of adjacency in `altGreedyStar k cs`. -/
instance instDecidableRelAltGreedyStarAdj (k : ℕ) (cs : List ℕ) :
    DecidableRel (altGreedyStar k cs).Adj := fun a b ↦ by
  rcases a with _ | (i | p) <;> rcases b with _ | (j | q) <;>
    dsimp [altGreedyStar] <;> infer_instance

@[simp] theorem altGreedyStar_adj_none_inl (k : ℕ) (cs : List ℕ) (i : Fin k) :
    (altGreedyStar k cs).Adj none (some (.inl i)) := trivial

@[simp] theorem altGreedyStar_adj_inl_none (k : ℕ) (cs : List ℕ) (i : Fin k) :
    (altGreedyStar k cs).Adj (some (.inl i)) none := trivial

@[simp] theorem altGreedyStar_adj_inl_inr (k : ℕ) (cs : List ℕ) (i : Fin k)
    (p : Σ j : Fin (min k cs.length), Fin (cs.getD j.1 0 - 1)) :
    (altGreedyStar k cs).Adj (some (.inl i)) (some (.inr p)) ↔ i.1 = p.1.1 := Iff.rfl

@[simp] theorem altGreedyStar_adj_inr_inl (k : ℕ) (cs : List ℕ)
    (p : Σ j : Fin (min k cs.length), Fin (cs.getD j.1 0 - 1)) (i : Fin k) :
    (altGreedyStar k cs).Adj (some (.inr p)) (some (.inl i)) ↔ i.1 = p.1.1 := Iff.rfl

/-- Every two-level star `altGreedyStar k cs` is a finite tree. -/
theorem isTree_altGreedyStar (k : ℕ) (cs : List ℕ) : (altGreedyStar k cs).IsTree := by
  rw [isTree_iff_connected_and_card]
  have hreach : ∀ z : AltGreedyStarVert k cs, (altGreedyStar k cs).Reachable none z := fun
    | none => Reachable.rfl
    | some (.inl i) => Adj.reachable trivial
    | some (.inr p) =>
      (Adj.reachable (v := some (.inl ⟨p.1.1, lt_of_lt_of_le p.1.2 (min_le_left _ _)⟩))
        trivial).trans (Adj.reachable (by simp))
  refine ⟨(connected_iff _).mpr ⟨fun a b ↦ (hreach a).symm.trans (hreach b), ⟨none⟩⟩, ?_⟩
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, Fintype.card_option]
  let par : Fin k ⊕ (Σ i : Fin (min k cs.length), Fin (cs.getD i.1 0 - 1)) →
      AltGreedyStarVert k cs
    | .inl _ => none
    | .inr p => some (.inl ⟨p.1.1, lt_of_lt_of_le p.1.2 (min_le_left _ _)⟩)
  have hedge : (Finset.univ : Finset (Fin k ⊕
      Σ i : Fin (min k cs.length), Fin (cs.getD i.1 0 - 1))).card =
      (altGreedyStar k cs).edgeFinset.card := by
    refine Finset.card_bij (fun x _ ↦ s(par x, some x)) (fun x _ ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_)
      (fun e he ↦ ?_)
    · cases x <;> exact (altGreedyStar k cs).mem_edgeFinset.mpr (by simp [par])
    · rcases x₁ with i₁ | p₁ <;> rcases x₂ with i₂ | p₂
      · rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
        · exact congrArg Sum.inl (Sum.inl.inj (Option.some.inj h'))
        · cases h'
      · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h2, _⟩
        · dsimp [par] at h1; cases h1
        · dsimp [par] at h2; cases h2
      · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · dsimp [par] at h1; cases h1
        · dsimp [par] at h2; cases h2
      · rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h1, _⟩
        · exact congrArg Sum.inr (Sum.inr.inj (Option.some.inj h'))
        · cases h1
    · induction e using Sym2.ind with | _ a b =>
      have hab := (altGreedyStar k cs).mem_edgeFinset.mp he
      rcases a with _ | (i | p) <;> rcases b with _ | (j | q) <;> try exact hab.elim
      · exact ⟨.inl j, Finset.mem_univ _, rfl⟩
      · exact ⟨.inl i, Finset.mem_univ _, Sym2.eq_swap⟩
      · exact ⟨.inr q, Finset.mem_univ _, by
          change i.1 = q.1.1 at hab; simp [par, Fin.ext_iff, hab]⟩
      · exact ⟨.inr p, Finset.mem_univ _, by
          change j.1 = p.1.1 at hab; rw [Sym2.eq_swap]; simp [par, Fin.ext_iff, hab]⟩
  rw [← hedge, Finset.card_univ]

/-- The root `altGreedyStarRoot k cs` of `altGreedyStar k cs` has exact degree `k`. -/
theorem degree_altGreedyStar_root (k : ℕ) (cs : List ℕ) :
    (altGreedyStar k cs).degree (altGreedyStarRoot k cs) = k := by
  rw [altGreedyStarRoot, ← (altGreedyStar k cs).card_neighborSet_eq_degree]
  exact (Fintype.card_congr
    { toFun := fun i ↦ ⟨some (.inl i), trivial⟩
      invFun := fun
        | ⟨some (.inl i), _⟩ => i
        | ⟨none, h⟩ => False.elim h
        | ⟨some (.inr _), h⟩ => False.elim h
      left_inv := fun _ ↦ rfl
      right_inv := fun
        | ⟨some (.inl _), _⟩ => rfl
        | ⟨none, h⟩ => False.elim h
        | ⟨some (.inr _), h⟩ => False.elim h }).symm.trans (Fintype.card_fin k)

/-- First-level child `some (.inl i)` of `altGreedyStar k cs` has degree `cs[i]` for
`i < min k cs.length` and degree `1` otherwise. -/
theorem degree_altGreedyStar_inl (k : ℕ) (cs : List ℕ) (hcs : ∀ x ∈ cs, 2 ≤ x) (i : Fin k) :
    (altGreedyStar k cs).degree (some (.inl i)) =
      if i.1 < min k cs.length then cs.getD i.1 0 else 1 := by
  rw [← (altGreedyStar k cs).card_neighborFinset_eq_degree]
  split_ifs with h
  · have hnf : (altGreedyStar k cs).neighborFinset (some (.inl i)) =
        insert none (Finset.univ.image fun j : Fin (cs.getD i.1 0 - 1) ↦
          some (.inr ⟨⟨i.1, h⟩, j⟩)) := by
      ext x; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
      rcases x with _ | (j | ⟨i', j'⟩)
      · simp
      · simp [altGreedyStar]
      · simp only [altGreedyStar_adj_inl_inr, reduceCtorEq, Finset.mem_univ, Option.some.injEq,
          Sum.inr.injEq, Sigma.mk.injEq, true_and, false_or]
        refine ⟨fun hi' ↦ ?_, fun ⟨_, h1, _⟩ ↦ congrArg Fin.val h1⟩
        have hieq : i' = ⟨i.1, h⟩ := Fin.ext hi'.symm
        subst hieq; exact ⟨j', rfl, HEq.rfl⟩
    have hnone : (none : AltGreedyStarVert k cs) ∉ Finset.univ.image
        (fun j : Fin (cs.getD i.1 0 - 1) ↦ some (.inr ⟨⟨i.1, h⟩, j⟩)) := by simp
    have hinj : Function.Injective (fun j : Fin (cs.getD i.1 0 - 1) ↦
        (some (.inr ⟨⟨i.1, h⟩, j⟩) : AltGreedyStarVert k cs)) := fun _ _ heq ↦ by
      cases heq; rfl
    have hi_lt : i.1 < cs.length := lt_of_lt_of_le h (min_le_right _ _)
    have hge2 := hcs _ (List.getElem_mem hi_lt)
    have hget : cs.getD i.1 0 = cs[i.1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]; rfl
    rw [hnf, Finset.card_insert_of_notMem hnone, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_fin]; omega
  · have hnf : (altGreedyStar k cs).neighborFinset (some (.inl i)) = {none} := by
      ext x; rw [mem_neighborFinset, Finset.mem_singleton]
      rcases x with _ | (j | ⟨i', _⟩)
      · simp [altGreedyStar]
      · simp [altGreedyStar]
      · simp only [altGreedyStar_adj_inl_inr, reduceCtorEq, iff_false]
        intro heq; exact h (heq ▸ i'.2)
    rw [hnf, Finset.card_singleton]

/-- Every second-level grandchild `some (.inr p)` in `altGreedyStar k cs` is a leaf. -/
theorem degree_altGreedyStar_inr (k : ℕ) (cs : List ℕ)
    (p : Σ i : Fin (min k cs.length), Fin (cs.getD i.1 0 - 1)) :
    (altGreedyStar k cs).degree (some (.inr p)) = 1 := by
  rw [← (altGreedyStar k cs).card_neighborFinset_eq_degree]
  have hnf : (altGreedyStar k cs).neighborFinset (some (.inr p)) =
      {some (.inl ⟨p.1.1, lt_of_lt_of_le p.1.2 (min_le_left _ _)⟩)} := by
    ext x; rw [mem_neighborFinset, Finset.mem_singleton]
    rcases x with _ | (j | q) <;> simp [altGreedyStar, Fin.ext_iff, eq_comm]
  rw [hnf, Finset.card_singleton]

/-- The non-root internal vertices of `altGreedyStar k cs` have degree multiset
`Multiset.ofList cs` whenever `cs.length ≤ k` and every entry of `cs` is at least `2`. -/
theorem altGreedyStar_nonRoot_internalDegreeMultiset {k : ℕ} {cs : List ℕ}
    (hk : cs.length ≤ k) (hcs : ∀ x ∈ cs, 2 ≤ x) :
    (Finset.univ.val.filter fun w : AltGreedyStarVert k cs ↦
        w ≠ altGreedyStarRoot k cs ∧ 2 ≤ (altGreedyStar k cs).degree w).map
      (fun w ↦ (altGreedyStar k cs).degree w) = Multiset.ofList cs := by
  have hmin : min k cs.length = cs.length := min_eq_right hk
  let f : Fin cs.length ↪ AltGreedyStarVert k cs :=
    ⟨fun i ↦ some (.inl ⟨i.1, i.2.trans_le hk⟩),
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val (Sum.inl.inj (Option.some.inj h)))⟩
  have hfilt : Finset.univ.filter (fun w : AltGreedyStarVert k cs ↦
        w ≠ altGreedyStarRoot k cs ∧ 2 ≤ (altGreedyStar k cs).degree w) =
      (Finset.univ : Finset (Fin cs.length)).map f := by
    ext w; rw [Finset.mem_filter, Finset.mem_map]
    rcases w with _ | (i | p)
    · simp [altGreedyStarRoot, f]
    · have hd := degree_altGreedyStar_inl k cs hcs i
      have hne_root : (some (.inl i) : AltGreedyStarVert k cs) ≠ altGreedyStarRoot k cs := by
        simp [altGreedyStarRoot]
      simp only [Finset.mem_univ, true_and]
      by_cases hi : i.1 < cs.length
      · have hget : cs.getD i.1 0 = cs[i.1] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
        have h2 : 2 ≤ (altGreedyStar k cs).degree (some (.inl i)) := by
          simp only [hd, hmin, hi, ↓reduceIte, hget]; exact hcs _ (List.getElem_mem hi)
        exact ⟨fun _ ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun _ ↦ ⟨hne_root, h2⟩⟩
      · have h1 : (altGreedyStar k cs).degree (some (.inl i)) = 1 := by
          simp only [hd, hmin, hi, ↓reduceIte]
        refine ⟨fun h ↦ by have := h.2; omega, fun ⟨j, hj⟩ ↦ (hi ?_).elim⟩
        have hv := congrArg Fin.val (Sum.inl.inj (Option.some.inj hj))
        exact hv ▸ j.2
    · simp only [Finset.mem_univ, true_and, degree_altGreedyStar_inr]
      refine ⟨fun ⟨_, h⟩ ↦ by omega, fun ⟨j, hj⟩ ↦ ?_⟩
      dsimp [f] at hj; cases hj
  change ((Finset.univ.filter fun w : AltGreedyStarVert k cs ↦
      w ≠ altGreedyStarRoot k cs ∧ 2 ≤ (altGreedyStar k cs).degree w).val.map
    (fun w ↦ (altGreedyStar k cs).degree w)) = Multiset.ofList cs
  rw [hfilt, Finset.map_val, Multiset.map_map]
  have hdeg : Multiset.map ((fun w ↦ (altGreedyStar k cs).degree w) ∘ f) Finset.univ.val =
      (Finset.univ : Finset (Fin cs.length)).val.map fun i ↦ cs[i.1] :=
    Multiset.map_congr rfl fun i _ ↦ by
      change (altGreedyStar k cs).degree (some (.inl ⟨i.1, i.2.trans_le hk⟩)) = cs[i.1]
      rw [degree_altGreedyStar_inl k cs hcs, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem i.2]
      simp [hmin, i.2]
  rw [hdeg, Fin.univ_val_map, List.ofFn_getElem]

/-- Full internal degree multiset of `altGreedyStar k cs` when `cs.length ≤ k`. -/
theorem internalDegreeMultiset_altGreedyStar {k : ℕ} {cs : List ℕ}
    (hk : cs.length ≤ k) (hcs : ∀ x ∈ cs, 2 ≤ x) :
    (altGreedyStar k cs).internalDegreeMultiset =
      (if 2 ≤ k then {k} else 0) + Multiset.ofList cs := by
  have hnr := altGreedyStar_nonRoot_internalDegreeMultiset hk hcs
  have hroot : (altGreedyStar k cs).degree none = k := degree_altGreedyStar_root k cs
  have hsplit : (Finset.univ.val.filter fun w : AltGreedyStarVert k cs ↦
        2 ≤ (altGreedyStar k cs).degree w) =
      (if 2 ≤ k then {altGreedyStarRoot k cs} else 0) +
        (Finset.univ.val.filter fun w : AltGreedyStarVert k cs ↦
          w ≠ altGreedyStarRoot k cs ∧ 2 ≤ (altGreedyStar k cs).degree w) := by
    have herase : Finset.univ.filter (fun w : AltGreedyStarVert k cs ↦
          w ≠ altGreedyStarRoot k cs ∧ 2 ≤ (altGreedyStar k cs).degree w) =
        (Finset.univ.erase none).filter (fun w ↦ 2 ≤ (altGreedyStar k cs).degree w) := by
      ext w
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_erase]
      simp
    have hins : (Finset.univ : Finset (AltGreedyStarVert k cs)) =
        insert none (Finset.univ.erase none) := (Finset.insert_erase (Finset.mem_univ none)).symm
    change (Finset.univ.filter fun w : AltGreedyStarVert k cs ↦
        2 ≤ (altGreedyStar k cs).degree w).val =
      (if 2 ≤ k then {altGreedyStarRoot k cs} else 0) +
        (Finset.univ.filter fun w : AltGreedyStarVert k cs ↦
          w ≠ altGreedyStarRoot k cs ∧ 2 ≤ (altGreedyStar k cs).degree w).val
    rw [herase]
    conv_lhs => rw [hins, Finset.filter_insert]
    split_ifs with h1 h2 h2
    · rw [Finset.insert_val_of_notMem (by rw [Finset.mem_filter, Finset.mem_erase]; simp)]
      simp [← Multiset.singleton_add]
    · omega
    · omega
    · simp
  rw [internalDegreeMultiset_def, hsplit, Multiset.map_add, hnr]
  split_ifs <;> simp [hroot]

end AltGreedyStar

/-! ### 3. Alternating Greedy Trees (`IsAltGreedyTree` and `altGreedyTree`) -/

section AltGreedyTree

private lemma multiset_ofList_split_graft {d : List ℕ} (hdne : d ≠ []) :
    Multiset.ofList d =
      Multiset.ofList (d.dropLast.drop (d.getLast hdne - 1)) +
        (d.getLast hdne ::ₘ Multiset.ofList (d.dropLast.take (d.getLast hdne - 1))) := by
  conv_lhs => rw [← List.dropLast_append_getLast hdne,
    ← List.take_append_drop (d.getLast hdne - 1) d.dropLast]
  simp only [← Multiset.coe_add, List.append_assoc]
  rw [← Multiset.singleton_add]
  have hsing : Multiset.ofList [d.getLast hdne] = {d.getLast hdne} := rfl
  rw [hsing]; ac_rfl

/-- Inductive characterization of alternating greedy trees on `Type` for an internal degree list
`d : List ℕ` (following `(a1)–(a3)`): `[]` gives `K_2`; `m - 1 ≤ d_m` gives a two-level star;
and `d_m < m - 1` grafts `altGreedyStar (d_m - 1) (d.dropLast.take (d_m - 1))` onto a leaf of
an alternating greedy tree for `d.dropLast.drop (d_m - 1)` minimizing neighbor degree. -/
inductive IsAltGreedyCore : List ℕ → ∀ {V : Type}, SimpleGraph V → Prop
  | nil {V : Type} {T : SimpleGraph V} :
      Nonempty (T ≃g (⊤ : SimpleGraph (Fin 2))) → IsAltGreedyCore [] T
  | star {V : Type} {d : List ℕ} (hdne : d ≠ []) (hd : ∀ x ∈ d, 2 ≤ x)
      (hle : d.dropLast.length ≤ d.getLast hdne) {T : SimpleGraph V}
      (he : Nonempty (T ≃g altGreedyStar (d.getLast hdne) d.dropLast)) :
      IsAltGreedyCore d T
  | graft {V W : Type} [Fintype W] {d : List ℕ} (hdne : d ≠ [])
      (hd : ∀ x ∈ d, 2 ≤ x) (hlt : d.getLast hdne < d.dropLast.length)
      {S : SimpleGraph W} (hS : IsAltGreedyCore (d.dropLast.drop (d.getLast hdne - 1)) S)
      [DecidableRel S.Adj] {v : W} (hv : S.degree v = 1)
      (hmin : ∀ (l w : W), S.degree l = 1 → S.Adj l w → ∀ u, S.Adj v u → S.degree u ≤ S.degree w)
      {T : SimpleGraph V}
      (he : Nonempty (T ≃g graftAtLeaf S v
        (altGreedyStar (d.getLast hdne - 1) (d.dropLast.take (d.getLast hdne - 1)))
        (altGreedyStarRoot (d.getLast hdne - 1) (d.dropLast.take (d.getLast hdne - 1))))) :
      IsAltGreedyCore d T

/-- A finite simple graph `T` on any universe `V` is an **alternating greedy tree** for
`d : List ℕ` if it is isomorphic to a graph satisfying `IsAltGreedyCore d`. -/
def IsAltGreedyTree {V : Type*} (d : List ℕ) (T : SimpleGraph V) : Prop :=
  ∃ (W : Type) (G : SimpleGraph W), IsAltGreedyCore d G ∧ Nonempty (T ≃g G)

/-- Definitional unfolding of `SimpleGraph.IsAltGreedyTree`. -/
theorem isAltGreedyTree_def {V : Type*} (d : List ℕ) (T : SimpleGraph V) :
    IsAltGreedyTree d T ↔
      ∃ (W : Type) (G : SimpleGraph W), IsAltGreedyCore d G ∧ Nonempty (T ≃g G) :=
  Iff.rfl

private lemma isAltGreedyCore_nonempty_fintype {V : Type} {d : List ℕ} {G : SimpleGraph V}
    (h : IsAltGreedyCore d G) : Nonempty (Fintype V) := by
  cases h with
  | nil he => obtain ⟨e⟩ := he; exact ⟨Fintype.ofEquiv _ e.symm.toEquiv⟩
  | star _ _ _ he => obtain ⟨e⟩ := he; exact ⟨Fintype.ofEquiv _ e.symm.toEquiv⟩
  | graft _ _ _ _ _ _ he => obtain ⟨e⟩ := he; exact ⟨Fintype.ofEquiv _ e.symm.toEquiv⟩

/-- Every entry of `d` is at least `2` whenever `IsAltGreedyCore d G`. -/
theorem IsAltGreedyCore.ge_two {V : Type} {d : List ℕ} {G : SimpleGraph V}
    (h : IsAltGreedyCore d G) : ∀ x ∈ d, 2 ≤ x := by
  cases h with
  | nil _ => intro _ hx; cases hx
  | star _ hd _ _ => exact hd
  | graft _ hd _ _ _ _ _ => exact hd

/-- Every graph satisfying `IsAltGreedyCore d G` is a tree. -/
theorem IsAltGreedyCore.isTree {V : Type} {d : List ℕ} {G : SimpleGraph V}
    (h : IsAltGreedyCore d G) : G.IsTree := by
  induction h with
  | nil he =>
    obtain ⟨e⟩ := he
    have htop : (⊤ : SimpleGraph (Fin 2)).IsTree := by
      rw [isTree_iff_connected_and_card]; refine ⟨connected_top, ?_⟩
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
        card_edgeFinset_top_eq_card_choose_two]; decide
    exact e.isTree_iff.mpr htop
  | star _ _ _ he => obtain ⟨e⟩ := he; exact e.isTree_iff.mpr (isTree_altGreedyStar _ _)
  | graft _ _ _ _ _ _ he ih =>
    obtain ⟨e⟩ := he; exact e.isTree_iff.mpr (isTree_graftAtLeaf ih (isTree_altGreedyStar _ _) _ _)

private lemma isAltGreedyCore_two_le_card :
    ∀ {d : List ℕ} {V : Type} {G : SimpleGraph V}, IsAltGreedyCore d G →
      ∀ [Fintype V], 2 ≤ Fintype.card V := by
  intro d V G h
  induction h with
  | nil he =>
    intro _; obtain ⟨e⟩ := he
    have hc := Fintype.card_congr e.toEquiv
    rw [Fintype.card_fin] at hc; omega
  | star hdne hd _ he =>
    intro _; obtain ⟨e⟩ := he
    have hc := Fintype.card_congr e.toEquiv
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin] at hc
    have hq : 2 ≤ _ := hd _ (List.getLast_mem hdne)
    omega
  | graft _ _ _ _ _ _ he ih =>
    intro _; obtain ⟨e⟩ := he
    have hc := Fintype.card_congr e.toEquiv
    have hS2 : 2 ≤ Fintype.card _ := ih
    rw [Fintype.card_sum] at hc; omega

/-- Every graph satisfying `IsAltGreedyCore d G` has at least `2` vertices. -/
theorem IsAltGreedyCore.two_le_card {V : Type} [Fintype V] {d : List ℕ} {G : SimpleGraph V}
    (h : IsAltGreedyCore d G) : 2 ≤ Fintype.card V :=
  isAltGreedyCore_two_le_card h

private lemma isAltGreedyCore_internalDegreeMultiset :
    ∀ {d : List ℕ} {V : Type} {G : SimpleGraph V}, IsAltGreedyCore d G →
      ∀ [Fintype V] [DecidableRel G.Adj], G.internalDegreeMultiset = Multiset.ofList d := by
  intro d V G h
  induction h with
  | nil he =>
    intro _ _; obtain ⟨e⟩ := he
    exact e.internalDegreeMultiset_eq.trans internalDegreeMultiset_top_fin_two
  | @star _ d' hdne hd hle _ he =>
    intro _ _; obtain ⟨e⟩ := he
    have hq : 2 ≤ d'.getLast hdne := hd _ (List.getLast_mem hdne)
    have hdl : ∀ x ∈ d'.dropLast, 2 ≤ x := fun x hx ↦ hd x (d'.dropLast_sublist.subset hx)
    rw [e.internalDegreeMultiset_eq, internalDegreeMultiset_altGreedyStar hle hdl]
    simp only [hq, ↓reduceIte]
    conv_rhs => rw [← List.dropLast_append_getLast hdne]
    rw [← Multiset.coe_add]
    have hsing : Multiset.ofList [d'.getLast hdne] = {d'.getLast hdne} := rfl
    rw [hsing, add_comm]
  | @graft V' W' _ d' hdne hd hlt S' hS _ v hv _ T' he ih =>
    intro _ _; classical
    obtain ⟨e⟩ := he
    let q := d'.getLast hdne
    let T₀ := altGreedyStar (q - 1) (d'.dropLast.take (q - 1))
    let r₀ := altGreedyStarRoot (q - 1) (d'.dropLast.take (q - 1))
    have hq : 2 ≤ q := hd _ (List.getLast_mem hdne)
    have hr : 1 ≤ T₀.degree r₀ := by rw [degree_altGreedyStar_root]; omega
    have htake_len : (d'.dropLast.take (q - 1)).length ≤ q - 1 := List.length_take_le _ _
    have htake_ge : ∀ x ∈ d'.dropLast.take (q - 1), 2 ≤ x := fun x hx ↦
      hd x (d'.dropLast_sublist.subset (List.mem_of_mem_take hx))
    have hfilt : (Finset.univ.val.filter fun w : AltGreedyStarVert (q - 1) _ ↦
        w ≠ r₀ ∧ 2 ≤ T₀.degree w).map (fun w ↦ T₀.degree w) =
        Multiset.ofList (d'.dropLast.take (q - 1)) :=
      altGreedyStar_nonRoot_internalDegreeMultiset htake_len htake_ge
    have ih_cl := ih
    rw [e.internalDegreeMultiset_eq, internalDegreeMultiset_graftAtLeaf S' v T₀ r₀ hv hr,
      ih_cl, degree_altGreedyStar_root, hfilt, show 1 + (q - 1) = q from by omega]
    exact (multiset_ofList_split_graft hdne).symm

/-- Every graph satisfying `IsAltGreedyCore d G` has internal degree multiset
`Multiset.ofList d`. -/
theorem IsAltGreedyCore.internalDegreeMultiset_eq {V : Type} [Fintype V] {d : List ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : IsAltGreedyCore d G) :
    G.internalDegreeMultiset = Multiset.ofList d :=
  isAltGreedyCore_internalDegreeMultiset h

private lemma isAltGreedyCore_edgeDegreeSum_eq :
    ∀ (n : ℕ) (d : List ℕ), d.length = n →
      ∀ {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]
        {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
        [DecidableRel G₁.Adj] [DecidableRel G₂.Adj],
        IsAltGreedyCore d G₁ → IsAltGreedyCore d G₂ →
        ∀ (f : ℕ → ℕ → ℝ) (hf : ∀ x y, f x y = f y x),
          G₁.edgeDegreeSum f hf = G₂.edgeDegreeSum f hf := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  rintro d rfl V₁ V₂ _ _ G₁ G₂ _ _ h₁ h₂ f hf
  cases h₁ with
  | nil he₁ =>
    cases h₂ with
    | nil he₂ =>
      obtain ⟨e₁⟩ := he₁; obtain ⟨e₂⟩ := he₂
      exact Iso.edgeDegreeSum_eq (e₁.trans e₂.symm) f hf
    | star hdne₂ _ _ _ => exact (hdne₂ rfl).elim
    | graft hdne₂ _ _ _ _ _ _ => exact (hdne₂ rfl).elim
  | star hdne₁ _ hle₁ he₁ =>
    cases h₂ with
    | nil => exact (hdne₁ rfl).elim
    | star hdne₂ _ hle₂ he₂ =>
      obtain ⟨e₁⟩ := he₁; obtain ⟨e₂⟩ := he₂
      exact Iso.edgeDegreeSum_eq (e₁.trans e₂.symm) f hf
    | graft hdne₂ _ hlt₂ _ _ _ _ => omega
  | @graft _ W₁ _ _ hdne₁ hd₁ hlt₁ S₁ hS₁ _ v₁ hv₁ hmin₁ _ he₁ =>
    cases h₂ with
    | nil => exact (hdne₁ rfl).elim
    | star hdne₂ _ hle₂ _ => omega
    | @graft _ W₂ _ _ hdne₂ _ _ S₂ hS₂ _ v₂ hv₂ hmin₂ _ he₂ =>
      obtain ⟨e₁⟩ := he₁; obtain ⟨e₂⟩ := he₂
      let q := d.getLast hdne₁
      let d' := d.dropLast.drop (q - 1)
      have hq : 2 ≤ q := hd₁ _ (List.getLast_mem hdne₁)
      have hd'_lt : d'.length < d.length := by
        simp only [d', List.length_drop, List.length_dropLast]
        have : 1 ≤ d.length := List.length_pos_iff.mpr hdne₁; omega
      have hS_eq : ∀ (g : ℕ → ℕ → ℝ) (hg : ∀ x y, g x y = g y x),
          S₁.edgeDegreeSum g hg = S₂.edgeDegreeSum g hg := fun g hg ↦
        ih d'.length hd'_lt d' rfl hS₁ hS₂ g hg
      have hcnt : ∀ k, PaperLib.SimpleGraph.edgeDegreeCount S₁ 1 k =
          PaperLib.SimpleGraph.edgeDegreeCount S₂ 1 k := fun k ↦
        edgeDegreeCount_eq_of_forall_edgeDegreeSum_eq hS_eq 1 k
      obtain ⟨u₁, hu₁, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hv₁
      obtain ⟨u₂, hu₂, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hv₂
      have hu_eq : S₁.degree u₁ = S₂.degree u₂ :=
        min_leafNeighborDegree_eq_of_edgeDegreeCount_eq hcnt hv₁ hu₁
          (fun l w hl hlw ↦ hmin₁ l w hl hlw u₁ hu₁) hv₂ hu₂
          (fun l w hl hlw ↦ hmin₂ l w hl hlw u₂ hu₂)
      classical
      let T₀ := altGreedyStar (q - 1) (d.dropLast.take (q - 1))
      let r₀ := altGreedyStarRoot (q - 1) (d.dropLast.take (q - 1))
      have hG₁ := (e₁.edgeDegreeSum_eq f hf).trans
        (edgeDegreeSum_graftAtLeaf_of_degree_eq_one S₁ v₁ T₀ r₀ hv₁ hu₁ f hf)
      have hG₂ := (e₂.edgeDegreeSum_eq f hf).trans
        (edgeDegreeSum_graftAtLeaf_of_degree_eq_one S₂ v₂ T₀ r₀ hv₂ hu₂ f hf)
      rw [hG₁, hG₂, hS_eq f hf, hu_eq]

/-- Graph isomorphisms preserve `SimpleGraph.IsAltGreedyTree`. -/
theorem Iso.isAltGreedyTree_iff {V W : Type*} {d : List ℕ} {T₁ : SimpleGraph V}
    {T₂ : SimpleGraph W} (e : T₁ ≃g T₂) : IsAltGreedyTree d T₁ ↔ IsAltGreedyTree d T₂ :=
  ⟨fun ⟨U, G, hG, ⟨f⟩⟩ ↦ ⟨U, G, hG, ⟨e.symm.trans f⟩⟩,
   fun ⟨U, G, hG, ⟨f⟩⟩ ↦ ⟨U, G, hG, ⟨e.trans f⟩⟩⟩

/-- Any graph isomorphic to `⊤ : SimpleGraph (Fin 2)` satisfies `IsAltGreedyTree []`. -/
theorem IsAltGreedyTree.of_nil {V : Type*} {T : SimpleGraph V}
    (he : Nonempty (T ≃g (⊤ : SimpleGraph (Fin 2)))) : IsAltGreedyTree [] T :=
  ⟨Fin 2, ⊤, .nil ⟨Iso.refl⟩, he⟩

/-- Base star constructor `(a1)` for `SimpleGraph.IsAltGreedyTree` in any universe. -/
theorem IsAltGreedyTree.of_star {V : Type*} {d : List ℕ} (hdne : d ≠ []) (hd : ∀ x ∈ d, 2 ≤ x)
    (hle : d.dropLast.length ≤ d.getLast hdne) {T : SimpleGraph V}
    (he : Nonempty (T ≃g altGreedyStar (d.getLast hdne) d.dropLast)) :
    IsAltGreedyTree d T :=
  ⟨AltGreedyStarVert (d.getLast hdne) d.dropLast, altGreedyStar (d.getLast hdne) d.dropLast,
    .star hdne hd hle ⟨Iso.refl⟩, he⟩

/-- Recursive grafting constructor `(a2)–(a3)` for `SimpleGraph.IsAltGreedyTree` in any
universes. -/
theorem IsAltGreedyTree.of_graft {V W : Type*} [Fintype W] {d : List ℕ} (hdne : d ≠ [])
    (hd : ∀ x ∈ d, 2 ≤ x) (hlt : d.getLast hdne < d.dropLast.length)
    {S : SimpleGraph W} (hS : IsAltGreedyTree (d.dropLast.drop (d.getLast hdne - 1)) S)
    [DecidableRel S.Adj] {v : W} (hv : S.degree v = 1)
    (hmin : ∀ (l w : W), S.degree l = 1 → S.Adj l w → ∀ u, S.Adj v u → S.degree u ≤ S.degree w)
    {T : SimpleGraph V}
    (he : Nonempty (T ≃g graftAtLeaf S v
      (altGreedyStar (d.getLast hdne - 1) (d.dropLast.take (d.getLast hdne - 1)))
      (altGreedyStarRoot (d.getLast hdne - 1) (d.dropLast.take (d.getLast hdne - 1))))) :
    IsAltGreedyTree d T := by
  classical
  rcases hS with ⟨W₀, G₀, hG₀, ⟨e₀⟩⟩
  obtain ⟨_⟩ := isAltGreedyCore_nonempty_fintype hG₀
  obtain ⟨e⟩ := he
  let T₀ := altGreedyStar (d.getLast hdne - 1) (d.dropLast.take (d.getLast hdne - 1))
  let r₀ := altGreedyStarRoot (d.getLast hdne - 1) (d.dropLast.take (d.getLast hdne - 1))
  have hv₀ : G₀.degree (e₀ v) = 1 := by rwa [e₀.degree_eq]
  have hmin₀ : ∀ l w : W₀, G₀.degree l = 1 → G₀.Adj l w → ∀ u, G₀.Adj (e₀ v) u →
      G₀.degree u ≤ G₀.degree w := fun l w hl hlw u hu ↦ by
    have hl' : S.degree (e₀.symm l) = 1 := by rwa [← e₀.degree_eq, e₀.apply_symm_apply]
    have hlw' : S.Adj (e₀.symm l) (e₀.symm w) := e₀.symm.map_rel_iff.mpr hlw
    have hu' : S.Adj v (e₀.symm u) := by
      simpa [e₀.symm_apply_apply] using e₀.symm.map_rel_iff.mpr hu
    have := hmin _ _ hl' hlw' _ hu'
    rwa [← e₀.degree_eq (e₀.symm u), ← e₀.degree_eq (e₀.symm w), e₀.apply_symm_apply,
      e₀.apply_symm_apply] at this
  exact ⟨W₀ ⊕ {w : AltGreedyStarVert (d.getLast hdne - 1) (d.dropLast.take (d.getLast hdne - 1)) //
      w ≠ r₀}, graftAtLeaf G₀ (e₀ v) T₀ r₀,
    .graft hdne hd hlt hG₀ hv₀ hmin₀ ⟨Iso.refl⟩,
    ⟨e.trans (e₀.graftAtLeaf Iso.refl v r₀)⟩⟩

/-- Every entry of `d` is at least `2` whenever `IsAltGreedyTree d T`. -/
theorem IsAltGreedyTree.ge_two {V : Type*} {d : List ℕ} {T : SimpleGraph V}
    (h : IsAltGreedyTree d T) : ∀ x ∈ d, 2 ≤ x :=
  let ⟨_, _, hG, _⟩ := h; hG.ge_two

/-- Every alternating greedy tree is a tree. -/
theorem IsAltGreedyTree.isTree {V : Type*} {d : List ℕ} {T : SimpleGraph V}
    (h : IsAltGreedyTree d T) : T.IsTree :=
  let ⟨_, _, hG, ⟨e⟩⟩ := h; e.isTree_iff.mpr hG.isTree

/-- Every alternating greedy tree for `d` has internal degree multiset `Multiset.ofList d`. -/
theorem IsAltGreedyTree.internalDegreeMultiset_eq {V : Type*} [Fintype V] {d : List ℕ}
    {T : SimpleGraph V} [DecidableRel T.Adj] (h : IsAltGreedyTree d T) :
    T.internalDegreeMultiset = Multiset.ofList d := by
  classical
  rcases h with ⟨W, G, hG, ⟨e⟩⟩
  obtain ⟨_⟩ := isAltGreedyCore_nonempty_fintype hG
  exact e.internalDegreeMultiset_eq.trans hG.internalDegreeMultiset_eq

/-- Every alternating greedy tree for `d` has `HasInternalDegSeq d`. -/
theorem IsAltGreedyTree.hasInternalDegSeq {V : Type*} [Fintype V] {d : List ℕ}
    {T : SimpleGraph V} [DecidableRel T.Adj] (h : IsAltGreedyTree d T) :
    T.HasInternalDegSeq d := by
  rw [hasInternalDegSeq_def, ← internalDegreeMultiset_def]
  exact h.internalDegreeMultiset_eq

/-- Every alternating greedy tree for `d` has order `greedyTreeOrder d`. -/
theorem IsAltGreedyTree.card_eq {V : Type*} [Fintype V] {d : List ℕ} {T : SimpleGraph V}
    (h : IsAltGreedyTree d T) : Fintype.card V = greedyTreeOrder d := by
  classical
  rcases h with ⟨W, G, hG, ⟨e⟩⟩
  obtain ⟨_⟩ := isAltGreedyCore_nonempty_fintype hG
  exact (Fintype.card_congr e.toEquiv).trans
    (hG.isTree.card_eq_greedyTreeOrder_of_internalDegreeMultiset hG.two_le_card
      hG.internalDegreeMultiset_eq)

/-- All alternating greedy trees for `d` have the same `edgeDegreeSum` for any symmetric kernel. -/
theorem IsAltGreedyTree.edgeDegreeSum_eq {V W : Type*} [Fintype V] [Fintype W] {d : List ℕ}
    {T₁ : SimpleGraph V} {T₂ : SimpleGraph W} [DecidableRel T₁.Adj] [DecidableRel T₂.Adj]
    (h₁ : IsAltGreedyTree d T₁) (h₂ : IsAltGreedyTree d T₂)
    (f : ℕ → ℕ → ℝ) (hf : ∀ x y, f x y = f y x) :
    T₁.edgeDegreeSum f hf = T₂.edgeDegreeSum f hf := by
  classical
  rcases h₁ with ⟨V₀, G₁, hG₁, ⟨e₁⟩⟩
  rcases h₂ with ⟨W₀, G₂, hG₂, ⟨e₂⟩⟩
  obtain ⟨_⟩ := isAltGreedyCore_nonempty_fintype hG₁
  obtain ⟨_⟩ := isAltGreedyCore_nonempty_fintype hG₂
  exact (e₁.edgeDegreeSum_eq f hf).trans
    ((isAltGreedyCore_edgeDegreeSum_eq d.length d rfl hG₁ hG₂ f hf).trans
      (e₂.symm.edgeDegreeSum_eq f hf))

/-- All alternating greedy trees for `d` share identical edge-degree multiplicities. -/
theorem IsAltGreedyTree.edgeDegreeCount_eq {V W : Type*} [Fintype V] [Fintype W] {d : List ℕ}
    {T₁ : SimpleGraph V} {T₂ : SimpleGraph W} [DecidableRel T₁.Adj] [DecidableRel T₂.Adj]
    (h₁ : IsAltGreedyTree d T₁) (h₂ : IsAltGreedyTree d T₂) (a b : ℕ) :
    PaperLib.SimpleGraph.edgeDegreeCount T₁ a b = PaperLib.SimpleGraph.edgeDegreeCount T₂ a b :=
  edgeDegreeCount_eq_of_forall_edgeDegreeSum_eq (fun f hf ↦ h₁.edgeDegreeSum_eq h₂ f hf) a b

/-- Recursive builder helper for `SimpleGraph.altGreedyTree`. -/
noncomputable def altGreedyAux (d : List ℕ) (hd : ∀ x ∈ d, 2 ≤ x) :
    Σ (V : Type) (_ : Fintype V) (G : SimpleGraph V), PLift (IsAltGreedyCore d G) :=
  match d with
  | [] => ⟨Fin 2, inferInstance, ⊤, ⟨.nil ⟨Iso.refl⟩⟩⟩
  | a :: t =>
    let d' := a :: t
    let hdne : d' ≠ [] := List.cons_ne_nil a t
    let q := d'.getLast hdne
    if hle : d'.dropLast.length ≤ q then
      ⟨AltGreedyStarVert q d'.dropLast, inferInstance, altGreedyStar q d'.dropLast,
        ⟨.star hdne hd hle ⟨Iso.refl⟩⟩⟩
    else
      let d_sub := d'.dropLast.drop (q - 1)
      let hd_sub : ∀ x ∈ d_sub, 2 ≤ x := fun x hx ↦
        hd x (d'.dropLast_sublist.subset (List.mem_of_mem_drop hx))
      let res := altGreedyAux d_sub hd_sub
      let W := res.1
      let _ : Fintype W := res.2.1
      let S := res.2.2.1
      let hS : IsAltGreedyCore d_sub S := res.2.2.2.down
      let _ : DecidableRel S.Adj := Classical.decRel S.Adj
      let hv_ex := hS.isTree.exists_min_leaf_of_two_le_card hS.two_le_card
      let v := Classical.choose hv_ex
      let hv := (Classical.choose_spec hv_ex).1
      let hmin := (Classical.choose_spec hv_ex).2
      let T₀ := altGreedyStar (q - 1) (d'.dropLast.take (q - 1))
      let r₀ := altGreedyStarRoot (q - 1) (d'.dropLast.take (q - 1))
      ⟨W ⊕ {w : AltGreedyStarVert (q - 1) (d'.dropLast.take (q - 1)) // w ≠ r₀},
        inferInstance, graftAtLeaf S v T₀ r₀,
        ⟨.graft hdne hd (Nat.lt_of_not_le hle) hS hv hmin ⟨Iso.refl⟩⟩⟩
termination_by d.length
decreasing_by
  simp only [List.length_drop, List.length_dropLast]
  have : 1 ≤ (a :: t).length := Nat.succ_le_succ (Nat.zero_le _)
  omega

/-- Canonical alternating greedy tree realization `altGreedyTree d` on `Fin (greedyTreeOrder d)`.
When `∀ x ∈ d, 2 ≤ x` holds, it satisfies `IsAltGreedyTree d (altGreedyTree d)` (defaulting to
`internalGreedyTree d` otherwise). -/
noncomputable def altGreedyTree (d : List ℕ) : SimpleGraph (Fin (greedyTreeOrder d)) :=
  if hd : ∀ x ∈ d, 2 ≤ x then
    let res := altGreedyAux d hd
    let _ : Fintype res.1 := res.2.1
    let _ : DecidableRel res.2.2.1.Adj := Classical.decRel _
    let hcard : Fintype.card res.1 = greedyTreeOrder d :=
      res.2.2.2.down.isTree.card_eq_greedyTreeOrder_of_internalDegreeMultiset
        res.2.2.2.down.two_le_card res.2.2.2.down.internalDegreeMultiset_eq
    res.2.2.1.comap (Fintype.equivFinOfCardEq hcard).symm
  else internalGreedyTree d

/-- Definitional unfolding of `SimpleGraph.altGreedyTree`. -/
theorem altGreedyTree_def (d : List ℕ) : altGreedyTree d =
    if hd : ∀ x ∈ d, 2 ≤ x then
      let res := altGreedyAux d hd
      let _ : Fintype res.1 := res.2.1
      let _ : DecidableRel res.2.2.1.Adj := Classical.decRel _
      let hcard : Fintype.card res.1 = greedyTreeOrder d :=
        res.2.2.2.down.isTree.card_eq_greedyTreeOrder_of_internalDegreeMultiset
          res.2.2.2.down.two_le_card res.2.2.2.down.internalDegreeMultiset_eq
      res.2.2.1.comap (Fintype.equivFinOfCardEq hcard).symm
    else internalGreedyTree d := rfl

/-- `altGreedyTree d` satisfies `IsAltGreedyTree d` whenever all entries of `d` are at least `2`. -/
theorem isAltGreedyTree_altGreedyTree {d : List ℕ} (hd : ∀ x ∈ d, 2 ≤ x) :
    IsAltGreedyTree d (altGreedyTree d) := by
  rw [altGreedyTree_def]
  split_ifs
  let res := altGreedyAux d hd
  let _ : Fintype res.1 := res.2.1
  let _ : DecidableRel res.2.2.1.Adj := Classical.decRel _
  let hcard : Fintype.card res.1 = greedyTreeOrder d :=
    res.2.2.2.down.isTree.card_eq_greedyTreeOrder_of_internalDegreeMultiset
      res.2.2.2.down.two_le_card res.2.2.2.down.internalDegreeMultiset_eq
  exact ⟨res.1, res.2.2.1, res.2.2.2.down, ⟨⟨(Fintype.equivFinOfCardEq hcard).symm, Iff.rfl⟩⟩⟩

/-- `altGreedyTree d` is a tree whenever all entries of `d` are at least `2`. -/
theorem isTree_altGreedyTree {d : List ℕ} (hd : ∀ x ∈ d, 2 ≤ x) :
    (altGreedyTree d).IsTree :=
  (isAltGreedyTree_altGreedyTree hd).isTree

/-- `altGreedyTree d` has internal degree multiset `Multiset.ofList d` whenever `∀ x ∈ d, 2 ≤ x`. -/
theorem internalDegreeMultiset_altGreedyTree {d : List ℕ} (hd : ∀ x ∈ d, 2 ≤ x)
    [DecidableRel (altGreedyTree d).Adj] :
    (altGreedyTree d).internalDegreeMultiset = Multiset.ofList d :=
  (isAltGreedyTree_altGreedyTree hd).internalDegreeMultiset_eq

end AltGreedyTree

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- The complete graph `K_2` is an alternating greedy tree for `[]`. -/
theorem isAltGreedyTree_top_fin_two : IsAltGreedyTree [] (⊤ : SimpleGraph (Fin 2)) :=
  IsAltGreedyTree.of_nil ⟨Iso.refl⟩

/-- The 3-leaf star `clawGraph 3` is an alternating greedy tree for `[3]`. -/
theorem isAltGreedyTree_clawGraph_three : IsAltGreedyTree [3] (clawGraph 3) := by
  refine IsAltGreedyTree.of_star (List.cons_ne_nil 3 []) (by decide) (by decide) ⟨?_⟩
  let f : Option (Fin 3) → AltGreedyStarVert 3 [] := fun | none => none | some i => some (.inl i)
  let g : AltGreedyStarVert 3 [] → Option (Fin 3) := fun
    | none => none
    | some (.inl i) => some i
    | some (.inr p) => Fin.elim0 (cast (by simp) p.1)
  have hfg : Function.LeftInverse g f := fun | none => rfl | some _ => rfl
  have hgf : Function.RightInverse g f := fun
    | none => rfl
    | some (.inl _) => rfl
    | some (.inr p) => Fin.elim0 (cast (by simp) p.1)
  refine ⟨⟨f, g, hfg, hgf⟩, fun {a b} ↦ ?_⟩
  change (altGreedyStar 3 []).Adj (f a) (f b) ↔ (clawGraph 3).Adj a b
  rcases a with _ | i <;> rcases b with _ | j <;> simp [f, altGreedyStar]

/-- The 6-vertex quartet tree `quartetTree` is an alternating greedy tree for `[3, 3]`. -/
theorem isAltGreedyTree_quartetTree : IsAltGreedyTree [3, 3] quartetTree := by
  refine IsAltGreedyTree.of_star (List.cons_ne_nil 3 [3]) (by decide) (by decide) ⟨?_⟩
  let f : Fin 6 → AltGreedyStarVert 3 [3] := fun
    | 0 => none | 1 => some (.inl 0) | 2 => some (.inl 1) | 3 => some (.inl 2)
    | 4 => some (.inr ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩)
    | 5 => some (.inr ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩)
  let g : AltGreedyStarVert 3 [3] → Fin 6 := fun
    | none => 0 | some (.inl ⟨0, _⟩) => 1 | some (.inl ⟨1, _⟩) => 2 | some (.inl ⟨2, _⟩) => 3
    | some (.inr ⟨⟨0, _⟩, ⟨0, _⟩⟩) => 4 | some (.inr ⟨⟨0, _⟩, ⟨1, _⟩⟩) => 5
  have hfg : Function.LeftInverse g f := fun x ↦ by fin_cases x <;> rfl
  have hgf : Function.RightInverse g f := fun
    | none => rfl | some (.inl ⟨0, _⟩) => rfl | some (.inl ⟨1, _⟩) => rfl
    | some (.inl ⟨2, _⟩) => rfl
    | some (.inr ⟨⟨0, _⟩, ⟨0, _⟩⟩) => rfl | some (.inr ⟨⟨0, _⟩, ⟨1, _⟩⟩) => rfl
  refine ⟨⟨f, g, hfg, hgf⟩, fun {a b} ↦ ?_⟩
  change (altGreedyStar 3 [3]).Adj (f a) (f b) ↔ quartetTree.Adj a b
  fin_cases a <;> fin_cases b <;> dsimp [f] <;> decide

/-- Vertex type of the intermediate 9-vertex alternating greedy tree for `[3, 3, 3, 2]`. -/
abbrev AltStepTwoVert : Type :=
  Fin 6 ⊕ {w : AltGreedyStarVert 1 [3] // w ≠ altGreedyStarRoot 1 [3]}

/-- Intermediate 9-vertex alternating greedy tree for `[3, 3, 3, 2]` obtained by grafting
`altGreedyStar 1 [3]` at leaf `2` of `quartetTree`. -/
def altStepTwo : SimpleGraph AltStepTwoVert :=
  graftAtLeaf quartetTree 2 (altGreedyStar 1 [3]) (altGreedyStarRoot 1 [3])

/-- Decidability of adjacency in `altStepTwo`. -/
instance instDecidableRelAltStepTwoAdj : DecidableRel altStepTwo.Adj :=
  instDecidableRelGraftAtLeafAdj quartetTree 2 (altGreedyStar 1 [3]) (altGreedyStarRoot 1 [3])

private lemma isAltGreedyTree_altStepTwo : IsAltGreedyTree [3, 3, 3, 2] altStepTwo := by
  have hq : ([3, 3, 3, 2] : List ℕ).getLast (List.cons_ne_nil 3 [3, 3, 2]) = 2 := by simp
  have hdrop : ([3, 3, 3, 2] : List ℕ).dropLast.drop
      (([3, 3, 3, 2] : List ℕ).getLast (List.cons_ne_nil 3 [3, 3, 2]) - 1) = [3, 3] := by simp
  have htake : ([3, 3, 3, 2] : List ℕ).dropLast.take (2 - 1) = [3] := by simp
  refine IsAltGreedyTree.of_graft (List.cons_ne_nil 3 [3, 3, 2]) (by decide) (by decide)
    (v := (2 : Fin 6)) (hdrop.symm ▸ isAltGreedyTree_quartetTree) (by decide) (by decide) ?_
  rw [hq, htake]; exact ⟨Iso.refl⟩

private lemma degree_altStepTwo_inl (x : Fin 6) :
    altStepTwo.degree (.inl x) = if x = 2 then 2 else quartetTree.degree x := by
  have h : altStepTwo.degree (.inl x) =
      (graftAtLeaf quartetTree 2 (altGreedyStar 1 [3]) (altGreedyStarRoot 1 [3])).degree (.inl x) :=
    ((Iso.refl : altStepTwo ≃g
      graftAtLeaf quartetTree 2 (altGreedyStar 1 [3]) (altGreedyStarRoot 1 [3])).degree_eq
        (.inl x)).symm
  rw [h, degree_graftAtLeaf_inl, degree_altGreedyStar_root]
  split_ifs with hx
  · have : quartetTree.degree 2 = 1 := by decide
    omega
  · rfl

private lemma degree_altStepTwo_inr
    (x : {w : AltGreedyStarVert 1 [3] // w ≠ altGreedyStarRoot 1 [3]}) :
    altStepTwo.degree (.inr x) = match x.1 with
      | none => 1 | some (.inl _) => 3 | some (.inr _) => 1 := by
  have h : altStepTwo.degree (.inr x) =
      (graftAtLeaf quartetTree 2 (altGreedyStar 1 [3]) (altGreedyStarRoot 1 [3])).degree (.inr x) :=
    ((Iso.refl : altStepTwo ≃g
      graftAtLeaf quartetTree 2 (altGreedyStar 1 [3]) (altGreedyStarRoot 1 [3])).degree_eq
        (.inr x)).symm
  rw [h, degree_graftAtLeaf_inr]
  rcases x with ⟨w, hw⟩
  rcases w with _ | (i | p)
  · exact (hw rfl).elim
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [degree_altGreedyStar_inl 1 [3] (by decide) 0]; dsimp only; decide
  · exact degree_altGreedyStar_inr 1 [3] p

private lemma altStepTwo_leaf_neighbor_three :
    ∀ (l w : AltStepTwoVert), altStepTwo.degree l = 1 → altStepTwo.Adj l w →
      altStepTwo.degree w = 3 := by
  intro l w hl hlw
  rcases l with a | ⟨l₀, hl₀⟩ <;> rcases w with b | ⟨w₀, hw₀⟩
  · rw [degree_altStepTwo_inl] at hl; rw [degree_altStepTwo_inl]
    have hadj : quartetTree.Adj a b := (graftAtLeaf_adj_inl_inl ..).mp hlw
    fin_cases a <;> fin_cases b <;>
      first | (exfalso; revert hadj; decide)
            | (exfalso; revert hl; decide)
            | decide
  · rw [degree_altStepTwo_inl] at hl
    obtain ⟨rfl, _⟩ := (graftAtLeaf_adj_inl_inr ..).mp hlw
    simp at hl
  · rw [degree_altStepTwo_inr] at hl
    obtain ⟨rfl, hadj_r⟩ := (graftAtLeaf_adj_inr_inl ..).mp hlw
    rcases l₀ with _ | (i | p)
    · exact (hl₀ rfl).elim
    · simp at hl
    · exact False.elim hadj_r
  · rw [degree_altStepTwo_inr] at hl
    have hadj : (altGreedyStar 1 [3]).Adj l₀ w₀ := (graftAtLeaf_adj_inr_inr ..).mp hlw
    rcases l₀ with _ | (i | p) <;> rcases w₀ with _ | (j | q)
    · exact (hl₀ rfl).elim
    · exact (hl₀ rfl).elim
    · exact (hl₀ rfl).elim
    · dsimp only at hl; omega
    · simp [altGreedyStar] at hadj
    · dsimp only at hl; omega
    · exact (hw₀ rfl).elim
    · rw [degree_altStepTwo_inr]
    · simp [altGreedyStar] at hadj

/-- First alternating greedy tree `altWitnessA` for `[4, 3, 3, 3, 2, 2]`, obtained by grafting
`altGreedyStar 1 [4]` at leaf `.inl 3` of `altStepTwo`. -/
def altWitnessA :
    SimpleGraph (AltStepTwoVert ⊕ {w : AltGreedyStarVert 1 [4] // w ≠ altGreedyStarRoot 1 [4]}) :=
  graftAtLeaf altStepTwo (.inl 3) (altGreedyStar 1 [4]) (altGreedyStarRoot 1 [4])

/-- Second alternating greedy tree `altWitnessB` for `[4, 3, 3, 3, 2, 2]`, obtained by grafting
`altGreedyStar 1 [4]` at leaf `.inl 4` of `altStepTwo`. -/
def altWitnessB :
    SimpleGraph (AltStepTwoVert ⊕ {w : AltGreedyStarVert 1 [4] // w ≠ altGreedyStarRoot 1 [4]}) :=
  graftAtLeaf altStepTwo (.inl 4) (altGreedyStar 1 [4]) (altGreedyStarRoot 1 [4])

/-- Decidability of adjacency in `altWitnessA`. -/
instance instDecidableRelAltWitnessAAdj : DecidableRel altWitnessA.Adj :=
  instDecidableRelGraftAtLeafAdj altStepTwo (.inl 3) (altGreedyStar 1 [4]) (altGreedyStarRoot 1 [4])

/-- Decidability of adjacency in `altWitnessB`. -/
instance instDecidableRelAltWitnessBAdj : DecidableRel altWitnessB.Adj :=
  instDecidableRelGraftAtLeafAdj altStepTwo (.inl 4) (altGreedyStar 1 [4]) (altGreedyStarRoot 1 [4])

private lemma degree_altWitnessA_inl (x : AltStepTwoVert) :
    altWitnessA.degree (.inl x) =
      if x = .inl 3 then altStepTwo.degree (.inl 3) + 1 else altStepTwo.degree x := by
  classical
  have h := degree_graftAtLeaf_inl altStepTwo (.inl 3) (altGreedyStar 1 [4])
    (altGreedyStarRoot 1 [4]) x
  rw [degree_altGreedyStar_root] at h
  exact (Iso.refl : altWitnessA ≃g graftAtLeaf altStepTwo (.inl 3) (altGreedyStar 1 [4])
    (altGreedyStarRoot 1 [4])).degree_eq (.inl x) |>.trans h

private lemma degree_altWitnessB_inl (x : AltStepTwoVert) :
    altWitnessB.degree (.inl x) =
      if x = .inl 4 then altStepTwo.degree (.inl 4) + 1 else altStepTwo.degree x := by
  classical
  have h := degree_graftAtLeaf_inl altStepTwo (.inl 4) (altGreedyStar 1 [4])
    (altGreedyStarRoot 1 [4]) x
  rw [degree_altGreedyStar_root] at h
  exact (Iso.refl : altWitnessB ≃g graftAtLeaf altStepTwo (.inl 4) (altGreedyStar 1 [4])
    (altGreedyStarRoot 1 [4])).degree_eq (.inl x) |>.trans h

private lemma degree_altWitnessB_inr
    (x : {w : AltGreedyStarVert 1 [4] // w ≠ altGreedyStarRoot 1 [4]}) :
    altWitnessB.degree (.inr x) = (altGreedyStar 1 [4]).degree x.1 := by
  classical
  have h := degree_graftAtLeaf_inr altStepTwo (.inl 4) (altGreedyStar 1 [4])
    (altGreedyStarRoot 1 [4]) x
  exact (Iso.refl : altWitnessB ≃g graftAtLeaf altStepTwo (.inl 4) (altGreedyStar 1 [4])
    (altGreedyStarRoot 1 [4])).degree_eq (.inr x) |>.trans h

/-- `altWitnessA` is an alternating greedy tree for `[4, 3, 3, 3, 2, 2]`. -/
theorem isAltGreedyTree_altWitnessA : IsAltGreedyTree [4, 3, 3, 3, 2, 2] altWitnessA := by
  have hq : ([4, 3, 3, 3, 2, 2] : List ℕ).getLast (List.cons_ne_nil 4 [3, 3, 3, 2, 2]) = 2 := by
    simp
  have hdrop : ([4, 3, 3, 3, 2, 2] : List ℕ).dropLast.drop
      (([4, 3, 3, 3, 2, 2] : List ℕ).getLast (List.cons_ne_nil 4 [3, 3, 3, 2, 2]) - 1) =
      [3, 3, 3, 2] := by simp
  have htake : ([4, 3, 3, 3, 2, 2] : List ℕ).dropLast.take (2 - 1) = [4] := by simp
  refine IsAltGreedyTree.of_graft (List.cons_ne_nil 4 [3, 3, 3, 2, 2]) (by decide) (by decide)
    (v := (.inl 3 : AltStepTwoVert)) (hdrop.symm ▸ isAltGreedyTree_altStepTwo)
    (by rw [degree_altStepTwo_inl]; decide) (fun l w hl hlw u hu ↦ ?_) ?_
  · have h1 : altStepTwo.degree u = 3 := by
      rcases u with b | ⟨w₀, hw₀⟩
      · have hadj : quartetTree.Adj 3 b := (graftAtLeaf_adj_inl_inl ..).mp hu
        fin_cases b <;>
          first | (exfalso; revert hadj; decide) | (rw [degree_altStepTwo_inl]; decide)
      · exfalso; obtain ⟨hne, _⟩ := (graftAtLeaf_adj_inl_inr ..).mp hu
        exact absurd hne (by decide)
    rw [h1, altStepTwo_leaf_neighbor_three l w hl hlw]
  · rw [hq, htake]; exact ⟨Iso.refl⟩

/-- `altWitnessB` is an alternating greedy tree for `[4, 3, 3, 3, 2, 2]`. -/
theorem isAltGreedyTree_altWitnessB : IsAltGreedyTree [4, 3, 3, 3, 2, 2] altWitnessB := by
  have hq : ([4, 3, 3, 3, 2, 2] : List ℕ).getLast (List.cons_ne_nil 4 [3, 3, 3, 2, 2]) = 2 := by
    simp
  have hdrop : ([4, 3, 3, 3, 2, 2] : List ℕ).dropLast.drop
      (([4, 3, 3, 3, 2, 2] : List ℕ).getLast (List.cons_ne_nil 4 [3, 3, 3, 2, 2]) - 1) =
      [3, 3, 3, 2] := by simp
  have htake : ([4, 3, 3, 3, 2, 2] : List ℕ).dropLast.take (2 - 1) = [4] := by simp
  refine IsAltGreedyTree.of_graft (List.cons_ne_nil 4 [3, 3, 3, 2, 2]) (by decide) (by decide)
    (v := (.inl 4 : AltStepTwoVert)) (hdrop.symm ▸ isAltGreedyTree_altStepTwo)
    (by rw [degree_altStepTwo_inl]; decide) (fun l w hl hlw u hu ↦ ?_) ?_
  · have h1 : altStepTwo.degree u = 3 := by
      rcases u with b | ⟨w₀, hw₀⟩
      · have hadj : quartetTree.Adj 4 b := (graftAtLeaf_adj_inl_inl ..).mp hu
        fin_cases b <;>
          first | (exfalso; revert hadj; decide) | (rw [degree_altStepTwo_inl]; decide)
      · exfalso; obtain ⟨hne, _⟩ := (graftAtLeaf_adj_inl_inr ..).mp hu
        exact absurd hne (by decide)
    rw [h1, altStepTwo_leaf_neighbor_three l w hl hlw]
  · rw [hq, htake]; exact ⟨Iso.refl⟩

/-- `altWitnessA` and `altWitnessB` are non-isomorphic alternating greedy trees for
`[4, 3, 3, 3, 2, 2]` (yet share identical `edgeDegreeSum` and `edgeDegreeCount`). -/
theorem isEmpty_iso_altWitnessA_altWitnessB : IsEmpty (altWitnessA ≃g altWitnessB) := by
  refine ⟨fun e ↦ ?_⟩
  let v₀ : AltStepTwoVert ⊕ {w : AltGreedyStarVert 1 [4] // w ≠ altGreedyStarRoot 1 [4]} :=
    .inl (.inl 0)
  have hv₀_deg : altWitnessA.degree v₀ = 3 := by
    rw [degree_altWitnessA_inl, degree_altStepTwo_inl, degree_altStepTwo_inl]
    simp only [Sum.inl.injEq]; decide
  have hv₀_noLeaf : ∀ y, altWitnessA.Adj v₀ y → altWitnessA.degree y ≠ 1 := by
    intro y hy
    rcases y with (b | ⟨w₀, hw₀⟩) | ⟨z₀, hz₀⟩
    · have hadj : quartetTree.Adj 0 b :=
        (graftAtLeaf_adj_inl_inl ..).mp ((graftAtLeaf_adj_inl_inl ..).mp hy)
      rw [degree_altWitnessA_inl, degree_altStepTwo_inl, degree_altStepTwo_inl]
      simp only [Sum.inl.injEq]
      fin_cases b <;>
        first | (exfalso; revert hadj; decide) | decide
    · exfalso
      obtain ⟨hne, _⟩ := (graftAtLeaf_adj_inl_inr ..).mp ((graftAtLeaf_adj_inl_inl ..).mp hy)
      exact absurd hne (by decide)
    · exfalso; obtain ⟨hne, _⟩ := (graftAtLeaf_adj_inl_inr ..).mp hy
      exact absurd hne (by decide)
  have hu_deg : altWitnessB.degree (e v₀) = 3 := by rw [e.degree_eq, hv₀_deg]
  have hu_noLeaf : ∀ y, altWitnessB.Adj (e v₀) y → altWitnessB.degree y ≠ 1 := by
    intro y hy
    have hxy := e.symm.map_adj_iff.mpr hy
    rw [e.symm_apply_apply] at hxy
    exact fun h1 ↦ hv₀_noLeaf (e.symm y) hxy (by rwa [e.symm.degree_eq])
  rcases h : e v₀ with (x | ⟨w₀, hw₀⟩) | ⟨z₀, hz₀⟩
  · rw [h] at hu_noLeaf
    rw [h, degree_altWitnessB_inl, degree_altStepTwo_inl, degree_altStepTwo_inl] at hu_deg
    simp only [Sum.inl.injEq] at hu_deg
    fin_cases x
    · refine hu_noLeaf (.inl (.inl 3)) ?_ ?_
      · change (graftAtLeaf altStepTwo (.inl 4) (altGreedyStar 1 [4])
            (altGreedyStarRoot 1 [4])).Adj (.inl (.inl _)) (.inl (.inl 3))
        rw [graftAtLeaf_adj_inl_inl]
        change (graftAtLeaf quartetTree 2 (altGreedyStar 1 [3])
            (altGreedyStarRoot 1 [3])).Adj (.inl _) (.inl 3)
        rw [graftAtLeaf_adj_inl_inl]; decide
      · rw [degree_altWitnessB_inl, degree_altStepTwo_inl, degree_altStepTwo_inl]
        simp only [Sum.inl.injEq]; decide
    · refine hu_noLeaf (.inl (.inl 5)) ?_ ?_
      · change (graftAtLeaf altStepTwo (.inl 4) (altGreedyStar 1 [4])
            (altGreedyStarRoot 1 [4])).Adj (.inl (.inl _)) (.inl (.inl 5))
        rw [graftAtLeaf_adj_inl_inl]
        change (graftAtLeaf quartetTree 2 (altGreedyStar 1 [3])
            (altGreedyStarRoot 1 [3])).Adj (.inl _) (.inl 5)
        rw [graftAtLeaf_adj_inl_inl]; decide
      · rw [degree_altWitnessB_inl, degree_altStepTwo_inl, degree_altStepTwo_inl]
        simp only [Sum.inl.injEq]; decide
    · exfalso; revert hu_deg; decide
    · exfalso; revert hu_deg; decide
    · exfalso; revert hu_deg; decide
    · exfalso; revert hu_deg; decide
  · rw [h] at hu_noLeaf hu_deg
    rcases w₀ with _ | (i | p)
    · exact (hw₀ rfl).elim
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      let leaf :
          AltStepTwoVert ⊕ {w : AltGreedyStarVert 1 [4] // w ≠ altGreedyStarRoot 1 [4]} :=
        .inl (.inr ⟨some (.inr ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩), by simp [altGreedyStarRoot]⟩)
      refine hu_noLeaf leaf ?_ ?_
      · change (graftAtLeaf altStepTwo (.inl 4) (altGreedyStar 1 [4])
            (altGreedyStarRoot 1 [4])).Adj (.inl _) (.inl _)
        rw [graftAtLeaf_adj_inl_inl]
        change (graftAtLeaf quartetTree 2 (altGreedyStar 1 [3])
            (altGreedyStarRoot 1 [3])).Adj (.inr _) (.inr _)
        rw [graftAtLeaf_adj_inr_inr]; simp [altGreedyStar]
      · rw [degree_altWitnessB_inl]
        simp only [reduceCtorEq, ↓reduceIte]
        rw [degree_altStepTwo_inr]
    · rw [degree_altWitnessB_inl] at hu_deg
      simp only [reduceCtorEq, ↓reduceIte] at hu_deg
      rw [degree_altStepTwo_inr] at hu_deg
      cases hu_deg
  · rw [h, degree_altWitnessB_inr] at hu_deg
    rcases z₀ with _ | (i | p)
    · exact (hz₀ rfl).elim
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [degree_altGreedyStar_inl 1 [4] (by decide) 0] at hu_deg
      exfalso; revert hu_deg; decide
    · rw [degree_altGreedyStar_inr] at hu_deg; omega

end Witnesses

end SimpleGraph
