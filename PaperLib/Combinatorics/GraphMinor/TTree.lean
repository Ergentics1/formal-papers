module

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# $t$-Trees, Partial $t$-Trees, Disjoint Sums, and Complete Bipartite Treewidth

This module develops $t$-trees (`SimpleGraph.IsTTree`) and partial $t$-trees
(`SimpleGraph.IsPartialTTree`) on canonical `SimpleGraph` carriers:

1. **Clique vertex attachment (`SimpleGraph.attachCliqueGraph`) and $t$-trees
   (`SimpleGraph.IsTTree`)**: attaching a new vertex whose neighborhood equals an existing
   $t$-clique, closure under arbitrary-universe graph isomorphism, finiteness, and minimum vertex
   count `t ≤ Nat.card V`.
2. **Clique extensions, chordality, treewidth, and construction orderings**: extending any clique
   of cardinality at most `t` in a $t$-tree to a $t$-clique
   (`SimpleGraph.IsTTree.exists_isNClique_subset`), chordality, `cliqueNum ≤ t + 1`,
   `HasTreewidthLe t`, exact treewidth `t` above `t` vertices, and construction orderings
   (`SimpleGraph.IsTTree.exists_construction_ordering`).
3. **Partial $t$-trees and treewidth equivalence**: every finite graph `G` with `G.HasTreewidthLe t`
   and `t ≤ Nat.card V` embeds into a spanning $t$-tree supergraph, yielding exact equivalence
   between `G.IsPartialTTree t`, `G.HasTreewidthLe t`, and `G.treewidth ≤ t`, together with
   `G.treewidth = sInf {t | G.IsPartialTTree t}`.
4. **Disjoint sums and complete bipartite graphs**: treewidth and clique-number formulas for
   disjoint sums (`SimpleGraph.hasTreewidthLe_sum_iff`, `SimpleGraph.treewidth_sum`,
   `SimpleGraph.cliqueNum_sum_eq_max_of_finite`) and complete bipartite graphs
   (`SimpleGraph.cliqueNum_completeBipartiteGraph`, `SimpleGraph.treewidth_completeBipartiteGraph`),
   with concrete nontrivial witnesses.

## Main declarations

* `SimpleGraph.attachCliqueGraph`, `SimpleGraph.IsTTree`, `SimpleGraph.IsTTree.comp_iso`,
  `SimpleGraph.Iso.isTTree_iff`, `SimpleGraph.isTTree_top_fin`, `SimpleGraph.isTTree_zero_iff`,
  `SimpleGraph.IsTTree.finite`, `SimpleGraph.IsTTree.le_natCard`,
  `SimpleGraph.IsTTree.nonempty_of_pos`.
* `SimpleGraph.IsTTree.exists_isNClique_subset`, `SimpleGraph.IsTTree.isChordal`,
  `SimpleGraph.IsTTree.cliqueNum_le`, `SimpleGraph.IsTTree.hasTreewidthLe`,
  `SimpleGraph.IsTTree.treewidth_le`, `SimpleGraph.IsTTree.treewidth_eq_of_lt_natCard`,
  `SimpleGraph.IsTTree.exists_construction_ordering`.
* `SimpleGraph.exists_isTTree_supergraph_of_hasTreewidthLe`, `SimpleGraph.IsPartialTTree`,
  `SimpleGraph.isPartialTTree_def`, `SimpleGraph.IsPartialTTree.finite`,
  `SimpleGraph.IsPartialTTree.hasTreewidthLe`, `SimpleGraph.isPartialTTree_iff_hasTreewidthLe`,
  `SimpleGraph.isPartialTTree_iff_treewidth_le`, `SimpleGraph.treewidth_eq_sInf_isPartialTTree`.
* `SimpleGraph.hasTreewidthLe_sum_iff`, `SimpleGraph.treewidth_sum`,
  `SimpleGraph.cliqueNum_sum_eq_max_of_finite`, `SimpleGraph.cliqueNum_completeBipartiteGraph`,
  `SimpleGraph.hasTreewidthLe_completeBipartiteGraph_left`,
  `SimpleGraph.treewidth_completeBipartiteGraph`,
  `SimpleGraph.treewidth_completeBipartiteGraph_fin`.
* Nontrivial witnesses: `SimpleGraph.isTTree_completeGraph_fin_three`,
  `SimpleGraph.isPartialTTree_cycleGraph_four`, `SimpleGraph.not_isTTree_cycleGraph_four`, and
  `SimpleGraph.exists_nontrivial_isPartialTTree_and_not`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Clique Attachment and Recursive $t$-Trees -/

section AttachCliqueAndTTree

universe u v

/-- Attach a fresh vertex `none` to `G : SimpleGraph V` made adjacent precisely to the vertices in
`S : Set V`. -/
def attachCliqueGraph {V : Type u} (G : SimpleGraph V) (S : Set V) : SimpleGraph (Option V) where
  Adj
    | some x, some y => G.Adj x y
    | some x, none => x ∈ S
    | none, some y => y ∈ S
    | none, none => False
  symm := ⟨fun a b ↦ by cases a <;> cases b <;> simp [adj_comm]⟩
  loopless := ⟨fun a ↦ by cases a <;> simp⟩

theorem attachCliqueGraph_def {V : Type u} (G : SimpleGraph V) (S : Set V) :
    attachCliqueGraph G S =
      { Adj := fun
          | some x, some y => G.Adj x y
          | some x, none => x ∈ S
          | none, some y => y ∈ S
          | none, none => False
        symm := ⟨fun a b ↦ by cases a <;> cases b <;> simp [adj_comm]⟩
        loopless := ⟨fun a ↦ by cases a <;> simp⟩ } :=
  rfl

@[simp, grind =]
theorem attachCliqueGraph_adj_some_some {V : Type u} {G : SimpleGraph V} {S : Set V} {x y : V} :
    (attachCliqueGraph G S).Adj (some x) (some y) ↔ G.Adj x y :=
  Iff.rfl

@[simp, grind =]
theorem attachCliqueGraph_adj_none_some {V : Type u} {G : SimpleGraph V} {S : Set V} {y : V} :
    (attachCliqueGraph G S).Adj none (some y) ↔ y ∈ S :=
  Iff.rfl

@[simp, grind =]
theorem attachCliqueGraph_adj_some_none {V : Type u} {G : SimpleGraph V} {S : Set V} {x : V} :
    (attachCliqueGraph G S).Adj (some x) none ↔ x ∈ S :=
  Iff.rfl

theorem attachCliqueGraph_adj_none_none {V : Type u} {G : SimpleGraph V} {S : Set V} :
    ¬ (attachCliqueGraph G S).Adj none none :=
  not_false

/-- Embedding `G` into `attachCliqueGraph G S` as `some`. -/
def attachCliqueGraphSomeEmbedding {V : Type u} (G : SimpleGraph V) (S : Set V) :
    G ↪g attachCliqueGraph G S where
  toFun := some
  inj' := Option.some_injective _
  map_rel_iff' := Iff.rfl

/-- Mapping a finset clique of `G` under `Option.some` gives a clique of the same size in
`attachCliqueGraph G S`. -/
theorem isNClique_map_some_attachCliqueGraph {V : Type u} {G : SimpleGraph V} {S : Set V}
    {n : ℕ} {K : Finset V} (hK : G.IsNClique n K) :
    (attachCliqueGraph G S).IsNClique n (K.map ⟨Option.some, Option.some_injective _⟩) := by
  refine ⟨?_, by simp [hK.card_eq]⟩
  rw [Finset.coe_map]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
  exact hK.isClique ha hb fun h ↦ hne (congrArg some h)

/-- If `S : Finset V` is a `t`-clique in `G`, then `insert none (S.map some)` is a `(t + 1)`-clique
in `attachCliqueGraph G (S : Set V)`. -/
theorem isNClique_insert_none_attachCliqueGraph {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {t : ℕ} (hS : G.IsNClique t S) :
    (attachCliqueGraph G (S : Set V)).IsNClique (t + 1)
      (insert (none : Option V) (S.map ⟨Option.some, Option.some_injective _⟩)) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.coe_insert, isClique_insert]
    refine ⟨(isNClique_map_some_attachCliqueGraph hS).isClique, ?_⟩
    rintro _ hx _
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe] at hx
    rcases hx with ⟨v, hv, rfl⟩
    exact hv
  · have hnot : (none : Option V) ∉ S.map ⟨Option.some, Option.some_injective _⟩ := by simp
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hS.card_eq]

/-- A simple graph `G` is a *$t$-tree* (`IsTTree t G`) if it is obtained from a `t`-clique by
iteratively attaching vertices adjacent to an existing `t`-clique, up to graph isomorphism. -/
inductive IsTTree (t : ℕ) : ∀ {V : Type u}, SimpleGraph V → Prop
  | top_ulift : IsTTree t (⊤ : SimpleGraph (ULift.{u} (Fin t)))
  | attach {V : Type u} {G : SimpleGraph V} {S : Finset V} :
      IsTTree t G → G.IsNClique t S → IsTTree t (attachCliqueGraph G (S : Set V))
  | iso {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} :
      IsTTree t G → Nonempty (G ≃g H) → IsTTree t H

/-- Every $t$-tree has a finite vertex type. -/
theorem IsTTree.finite {t : ℕ} {V : Type u} {G : SimpleGraph V} (h : IsTTree t G) : Finite V := by
  induction h with
  | top_ulift => exact Finite.of_equiv (Fin t) Equiv.ulift.symm
  | @attach V₀ _ _ _ _ ih =>
    have _ : Finite V₀ := ih
    have _ : Fintype V₀ := Fintype.ofFinite V₀
    exact Finite.of_fintype (Option V₀)
  | iso _ he ih =>
    obtain ⟨e⟩ := he
    exact @Finite.of_equiv _ _ ih e.toEquiv

/-- Cross-universe transport of `IsTTree t` along a graph isomorphism `G ≃g H`. -/
theorem IsTTree.comp_iso {t : ℕ} {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : IsTTree t G) (e : G ≃g H) :
    IsTTree.{v} t H := by
  classical
  have key : ∀ {V' : Type u} {G' : SimpleGraph V'}, IsTTree.{u} t G' →
      ∀ {W' : Type v} {H' : SimpleGraph W'}, Nonempty (G' ≃g H') → IsTTree.{v} t H' := by
    intro V' G' hG'
    induction hG' with
    | top_ulift =>
      intro W' H' ⟨e'⟩
      let iso0 : (⊤ : SimpleGraph (ULift.{v} (Fin t))) ≃g
          (⊤ : SimpleGraph (ULift.{u} (Fin t))) :=
        { toEquiv := Equiv.ulift.trans Equiv.ulift.symm
          map_rel_iff' := by simp [Equiv.ulift] }
      exact IsTTree.iso IsTTree.top_ulift ⟨iso0.trans e'⟩
    | @attach V₀ G₀ S _ hS ih =>
      intro W' H' ⟨e'⟩
      let v₀ : W' := e' none
      let U : Type v := {w : W' // w ≠ v₀}
      let g : V₀ → U := fun x ↦
        ⟨e' (some x), fun h ↦ absurd (e'.injective h) (Option.some_ne_none _)⟩
      have hg_bij : Function.Bijective g := by
        refine ⟨fun a b hab ↦ Option.some_injective _ (e'.injective (Subtype.ext_iff.mp hab)),
          fun ⟨w, hw⟩ ↦ ?_⟩
        cases hs : e'.symm w with
        | none => exact (hw (e'.symm_apply_eq.mp hs)).elim
        | some a =>
          refine ⟨a, Subtype.ext ?_⟩
          exact (e'.symm_apply_eq.mp hs).symm
      let φ : V₀ ≃ U := Equiv.ofBijective g hg_bij
      have hφ_apply (a : V₀) : (φ a).1 = e' (some a) := rfl
      let G' : SimpleGraph U := G₀.comap φ.symm
      let ψ : G₀ ≃g G' := { toEquiv := φ, map_rel_iff' := by simp [G'] }
      have hG' : IsTTree.{v} t G' := ih ⟨ψ⟩
      let S' : Finset U := S.map φ.toEmbedding
      have hS' : G'.IsNClique t S' := by
        refine ⟨?_, by simp [S', hS.card_eq]⟩
        rw [Finset.coe_map]
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
        exact ψ.map_adj_iff.mpr (hS.isClique ha hb fun h ↦ hne (congrArg ψ h))
      let eOpt : Option U ≃ W' :=
        { toFun := fun
            | none => v₀
            | some u => u.1
          invFun := fun w ↦ if hw : w = v₀ then none else some ⟨w, hw⟩
          left_inv := fun
            | none => by simp
            | some u => by
              dsimp
              split_ifs with h
              · exact (u.2 h).elim
              · rfl
          right_inv := fun w ↦ by by_cases hw : w = v₀ <;> simp [hw] }
      let χ : attachCliqueGraph G' (S' : Set U) ≃g H' :=
        { toEquiv := eOpt
          map_rel_iff' := by
            intro a b
            rcases a with _ | u₁ <;> rcases b with _ | u₂
            · simp [eOpt]
            · obtain ⟨x, rfl⟩ := φ.surjective u₂
              change H'.Adj (e' none) (e' (some x)) ↔ φ x ∈ (S' : Set U)
              rw [e'.map_adj_iff]
              simp [S']
            · obtain ⟨x, rfl⟩ := φ.surjective u₁
              change H'.Adj (e' (some x)) (e' none) ↔ φ x ∈ (S' : Set U)
              rw [e'.map_adj_iff]
              simp [S']
            · obtain ⟨x₁, rfl⟩ := φ.surjective u₁
              obtain ⟨x₂, rfl⟩ := φ.surjective u₂
              change H'.Adj (e' (some x₁)) (e' (some x₂)) ↔ G'.Adj (φ x₁) (φ x₂)
              exact e'.map_adj_iff.trans ψ.map_adj_iff.symm }
      exact IsTTree.iso (IsTTree.attach hG' hS') ⟨χ⟩
    | iso _ he' ih =>
      intro W' H' ⟨e'⟩
      obtain ⟨e''⟩ := he'
      exact ih ⟨e''.trans e'⟩
  exact key hG ⟨e⟩

/-- Graph isomorphisms preserve and reflect `IsTTree t`. -/
theorem Iso.isTTree_iff {t : ℕ} {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsTTree.{u} t G ↔ IsTTree.{v} t H :=
  ⟨fun h ↦ h.comp_iso e, fun h ↦ h.comp_iso e.symm⟩

/-- The complete graph on `Fin t` is a $t$-tree. -/
theorem isTTree_top_fin (t : ℕ) : IsTTree t (⊤ : SimpleGraph (Fin t)) := by
  let iso : (⊤ : SimpleGraph (ULift.{0} (Fin t))) ≃g (⊤ : SimpleGraph (Fin t)) :=
    { toEquiv := Equiv.ulift, map_rel_iff' := by simp }
  exact IsTTree.top_ulift.comp_iso iso

/-- Every $t$-tree has at least `t` vertices. -/
theorem IsTTree.le_natCard {t : ℕ} {V : Type u} {G : SimpleGraph V} (h : IsTTree t G) :
    t ≤ Nat.card V := by
  induction h with
  | top_ulift => simp [Nat.card_eq_fintype_card]
  | @attach V₀ G₀ _ hG _ ih =>
    have _ : Finite V₀ := hG.finite
    have _ : Fintype V₀ := Fintype.ofFinite V₀
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
    omega
  | iso _ he ih =>
    obtain ⟨e⟩ := he
    rwa [← Nat.card_congr e.toEquiv]

/-- Every $t$-tree with `0 < t` has a nonempty vertex type. -/
theorem IsTTree.nonempty_of_pos {t : ℕ} {V : Type u} {G : SimpleGraph V}
    (h : IsTTree t G) (ht : 0 < t) : Nonempty V :=
  (Nat.card_pos_iff.mp (ht.trans_le h.le_natCard)).1

/-- A finite simple graph is a $0$-tree if and only if it is edgeless (`G = ⊥`). -/
theorem isTTree_zero_iff {V : Type u} [Finite V] {G : SimpleGraph V} :
    IsTTree 0 G ↔ G = ⊥ := by
  refine ⟨fun h ↦ ?_, fun hbot ↦ ?_⟩
  · suffices ∀ {W : Type u} {H : SimpleGraph W}, IsTTree 0 H → H = ⊥ from this h
    intro W H hH
    induction hH with
    | top_ulift => ext ⟨a⟩; exact Fin.elim0 a
    | @attach V₀ G₀ S _ hS ih =>
      have hS0 : S = ∅ := isNClique_zero.mp hS
      subst hS0
      have hG₀ : G₀ = ⊥ := ih
      subst hG₀
      ext x y
      rcases x with _ | x <;> rcases y with _ | y <;> simp
    | @iso _ _ G₀ H₀ _ he ih =>
      obtain ⟨e⟩ := he
      ext u v
      have hbot : H₀.Adj u v ↔ False := e.symm.map_adj_iff.symm.trans (by simp [ih])
      simpa using hbot
  · subst hbot
    suffices ∀ n : ℕ, IsTTree 0 (⊥ : SimpleGraph (Fin n)) by
      have _ := Fintype.ofFinite V
      let e := Fintype.equivFin V
      let iso : (⊥ : SimpleGraph (Fin (Fintype.card V))) ≃g (⊥ : SimpleGraph V) :=
        { toEquiv := e.symm, map_rel_iff' := by simp }
      exact (this (Fintype.card V)).comp_iso iso
    intro n
    induction n with
    | zero => exact (Subsingleton.elim (α := SimpleGraph (Fin 0)) ⊤ ⊥) ▸ isTTree_top_fin 0
    | succ n ih =>
      have hcl : (⊥ : SimpleGraph (Fin n)).IsNClique 0 ∅ := by simp
      let eFin : Option (Fin n) ≃ Fin (n + 1) :=
        { toFun := fun
            | none => Fin.last n
            | some i => i.castSucc
          invFun := fun i ↦ if hi : i.1 < n then some ⟨i.1, hi⟩ else none
          left_inv := fun
            | none => by simp
            | some i => by simp [i.isLt]
          right_inv := fun i ↦ by
            by_cases hi : i.1 < n
            · simp [hi]
            · have hi' : i = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
              simpa [hi] using hi'.symm }
      let iso : attachCliqueGraph (⊥ : SimpleGraph (Fin n))
          ((∅ : Finset (Fin n)) : Set (Fin n)) ≃g (⊥ : SimpleGraph (Fin (n + 1))) :=
        { toEquiv := eFin
          map_rel_iff' := by
            intro a b
            rcases a with _ | a <;> rcases b with _ | b <;> simp }
      exact (IsTTree.attach ih hcl).comp_iso iso

end AttachCliqueAndTTree

/-! ### 2. Clique Extension, Chordality, Treewidth, and Construction Orderings -/

section TTreeProperties

universe u

/-- Any clique of size at most `t` in a $t$-tree `G` is contained in a $t$-clique of `G`. -/
theorem IsTTree.exists_isNClique_subset {t : ℕ} {V : Type u} {G : SimpleGraph V}
    (hG : IsTTree t G) :
    ∀ {K : Finset V}, G.IsClique (K : Set V) → K.card ≤ t →
      ∃ K' : Finset V, K ⊆ K' ∧ G.IsNClique t K' := by
  classical
  induction hG with
  | top_ulift =>
    intro K _ _
    refine ⟨Finset.univ, Finset.subset_univ K, IsClique.top _, ?_⟩
    simp [Fintype.card_ulift]
  | @attach V₀ G₀ S _ hS ih =>
    intro K hK hKcard
    by_cases hnone : none ∈ K
    · let M : Finset (Option V₀) := insert none (S.map ⟨Option.some, Option.some_injective _⟩)
      have hM : (attachCliqueGraph G₀ (S : Set V₀)).IsNClique (t + 1) M :=
        isNClique_insert_none_attachCliqueGraph hS
      have hKM : K ⊆ M := fun x hx ↦ by
        rcases x with _ | v
        · exact Finset.mem_insert_self _ _
        · have hadj : (attachCliqueGraph G₀ (S : Set V₀)).Adj none (some v) :=
            hK hnone hx (by simp)
          exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨v, hadj, rfl⟩)
      have hne_sdiff : (M \ K).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hMK : M ⊆ K := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hcard := Finset.card_le_card hMK
        rw [hM.card_eq] at hcard
        omega
      obtain ⟨x, hx⟩ := hne_sdiff
      rw [Finset.mem_sdiff] at hx
      refine ⟨M.erase x, ?_, hM.erase_of_mem hx.1⟩
      intro y hy
      exact Finset.mem_erase.mpr ⟨fun heq ↦ hx.2 (heq ▸ hy), hKM hy⟩
    · let K₀ : Finset V₀ := K.preimage Option.some (Option.some_injective _).injOn
      have hK₀_map : K₀.map ⟨Option.some, Option.some_injective _⟩ = K := by
        ext x
        simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk, K₀]
        rcases x with _ | v
        · exact ⟨fun ⟨_, _, h⟩ ↦ absurd h (Option.some_ne_none _), fun h ↦ (hnone h).elim⟩
        · simp
      have hK₀_cl : G₀.IsClique (K₀ : Set V₀) := fun a ha b hb hne ↦ by
        rw [Finset.mem_coe, Finset.mem_preimage] at ha hb
        exact hK ha hb (by simpa using hne)
      have hK₀_card : K₀.card ≤ t := by
        rwa [← Finset.card_map ⟨Option.some, Option.some_injective _⟩, hK₀_map]
      obtain ⟨K₀', hsub, hK₀'⟩ := ih hK₀_cl hK₀_card
      refine ⟨K₀'.map ⟨Option.some, Option.some_injective _⟩, ?_,
        isNClique_map_some_attachCliqueGraph hK₀'⟩
      rw [← hK₀_map]
      exact Finset.map_subset_map.mpr hsub
  | @iso V₀ _ G₀ _ _ he ih =>
    obtain ⟨e⟩ := he
    intro K hK hKcard
    let K₀ := K.map e.symm.toEquiv.toEmbedding
    have hK₀_cl : G₀.IsClique (K₀ : Set V₀) := by
      rw [Finset.coe_map]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      exact e.symm.map_adj_iff.mpr (hK ha hb fun h ↦ hne (congrArg e.symm h))
    obtain ⟨K₀', hsub, hK₀'⟩ := ih hK₀_cl (by simpa [K₀] using hKcard)
    refine ⟨K₀'.map e.toEquiv.toEmbedding, ?_, ⟨?_, by simp [hK₀'.card_eq]⟩⟩
    · intro x hx
      rw [Finset.mem_map]
      exact ⟨e.symm x, hsub (Finset.mem_map.mpr ⟨x, hx, rfl⟩), e.apply_symm_apply x⟩
    · rw [Finset.coe_map]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      exact e.map_adj_iff.mpr (hK₀'.isClique ha hb fun h ↦ hne (congrArg e h))

private lemma attachCliqueGraph_isChordal {V : Type u} {G : SimpleGraph V} {S : Set V}
    (hG : G.IsChordal) (hS : G.IsClique S) : (attachCliqueGraph G S).IsChordal := by
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro m hm
  have : NeZero m := ⟨by omega⟩
  refine ⟨fun f ↦ ?_⟩
  by_cases hnone : ∃ i : Fin m, f i = none
  · obtain ⟨i, hi⟩ := hnone
    have hm1 : 1 < m := by omega
    have add_one_val (x : Fin m) : (x + 1).val = (x.val + 1) % m := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hm1]
    have hpred : (cycleGraph m).Adj i (i - 1) := by
      simpa [sub_add_cancel] using
        (TauCeti.cycleGraph_adj_add_one (m := m) (by omega) (i - 1)).symm
    have hsucc : (cycleGraph m).Adj i (i + 1) :=
      TauCeti.cycleGraph_adj_add_one (m := m) (by omega) i
    have hadj1 : (attachCliqueGraph G S).Adj none (f (i - 1)) := hi ▸ f.map_adj_iff.mpr hpred
    have hadj2 : (attachCliqueGraph G S).Adj none (f (i + 1)) := hi ▸ f.map_adj_iff.mpr hsucc
    have hne_ps : i - 1 ≠ i + 1 := fun heq ↦ by
      have h2 := congrArg (· + 1) heq
      rw [sub_add_cancel] at h2
      have hval := congrArg Fin.val h2
      rw [add_one_val, add_one_val, Nat.mod_add_mod] at hval
      have h1 : (i.val + 2) % m = i.val := hval.symm
      rcases Nat.lt_or_ge (i.val + 2) m with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at h1; omega
      · rw [show i.val + 2 = m + (i.val + 2 - m) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)] at h1
        omega
    rcases hp : f (i - 1) with _ | a
    · rw [hp] at hadj1; exact hadj1
    · rcases hs : f (i + 1) with _ | b
      · rw [hs] at hadj2; exact hadj2
      · rw [hp] at hadj1; rw [hs] at hadj2
        have hab_ne : a ≠ b := fun heq ↦ hne_ps (f.injective (hp.trans (heq ▸ hs.symm)))
        have hadj_ab : (attachCliqueGraph G S).Adj (f (i - 1)) (f (i + 1)) := by
          rw [hp, hs]
          exact hS hadj1 hadj2 hab_ne
        have hadj_c : (cycleGraph m).Adj (i - 1) (i + 1) := f.map_adj_iff.mp hadj_ab
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj_c with hstep | hstep
        · rw [sub_add_cancel] at hstep
          have hval := congrArg Fin.val hstep
          rw [add_one_val] at hval
          rcases Nat.lt_or_ge (i.val + 1) m with hlt | hge
          · rw [Nat.mod_eq_of_lt hlt] at hval; omega
          · rw [show i.val + 1 = m + (i.val + 1 - m) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)] at hval
            omega
        · have h3 := congrArg (· + 1) hstep
          rw [sub_add_cancel] at h3
          have hval := congrArg Fin.val h3
          rw [add_one_val, add_one_val, add_one_val, Nat.mod_add_mod,
            Nat.add_assoc ((i.val + 1) % m), Nat.mod_add_mod] at hval
          have h3eq : (i.val + 3) % m = i.val := by
            simpa [Nat.add_assoc] using hval.symm
          rcases Nat.lt_or_ge (i.val + 3) m with hlt | hge
          · rw [Nat.mod_eq_of_lt hlt] at h3eq; omega
          · rw [show i.val + 3 = m + (i.val + 3 - m) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)] at h3eq
            omega
  · push Not at hnone
    let g : Fin m → V := fun i ↦ Option.get (f i) (Option.isSome_iff_ne_none.mpr (hnone i))
    have hg_some (i : Fin m) : some (g i) = f i := Option.some_get _
    let emb : cycleGraph m ↪g G :=
      { toFun := g
        inj' := fun i j hij ↦ f.injective ((hg_some i).symm.trans (congrArg some hij |>.trans
          (hg_some j)))
        map_rel_iff' := fun {i j} ↦ by
          change G.Adj (g i) (g j) ↔ _
          rw [← attachCliqueGraph_adj_some_some (G := G) (S := S), hg_some i, hg_some j]
          exact f.map_adj_iff }
    exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hG m hm).false emb

/-- Every $t$-tree is chordal. -/
theorem IsTTree.isChordal {t : ℕ} {V : Type u} {G : SimpleGraph V} (h : IsTTree t G) :
    G.IsChordal := by
  induction h with
  | top_ulift => exact isChordal_top
  | attach _ hS ih => exact attachCliqueGraph_isChordal ih hS.isClique
  | iso _ he ih =>
    obtain ⟨e⟩ := he
    exact e.isChordal_iff.mp ih

/-- The clique number of any $t$-tree is at most `t + 1`. -/
theorem IsTTree.cliqueNum_le {t : ℕ} {V : Type u} {G : SimpleGraph V} (h : IsTTree t G) :
    G.cliqueNum ≤ t + 1 := by
  classical
  induction h with
  | top_ulift =>
    rw [cliqueNum_top, Nat.card_eq_fintype_card, Fintype.card_ulift, Fintype.card_fin]
    omega
  | @attach V₀ G₀ S _ hS ih =>
    have := ‹IsTTree t G₀›.finite
    obtain ⟨C, hC⟩ := (attachCliqueGraph G₀ (S : Set V₀)).exists_isNClique_cliqueNum
    rw [← hC.card_eq]
    by_cases hnone : none ∈ C
    · have hsub : C ⊆ insert none (S.map ⟨Option.some, Option.some_injective _⟩) := by
        intro x hx
        rcases x with _ | v
        · exact Finset.mem_insert_self _ _
        · have hadj : (attachCliqueGraph G₀ (S : Set V₀)).Adj none (some v) :=
            hC.isClique hnone hx (by simp)
          exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨v, hadj, rfl⟩)
      exact (Finset.card_le_card hsub).trans (isNClique_insert_none_attachCliqueGraph hS).card_eq.le
    · let C₀ : Finset V₀ := C.preimage Option.some (Option.some_injective _).injOn
      have hC₀_map : C₀.map ⟨Option.some, Option.some_injective _⟩ = C := by
        ext x
        simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk, C₀]
        rcases x with _ | v
        · exact ⟨fun ⟨_, _, h⟩ ↦ absurd h (Option.some_ne_none _), fun h ↦ (hnone h).elim⟩
        · simp
      have hC₀_cl : G₀.IsClique (C₀ : Set V₀) := fun a ha b hb hne ↦ by
        rw [Finset.mem_coe, Finset.mem_preimage] at ha hb
        exact hC.isClique ha hb (by simpa using hne)
      rw [← hC₀_map, Finset.card_map]
      exact hC₀_cl.card_le_cliqueNum.trans ih
  | iso _ he ih =>
    obtain ⟨e⟩ := he
    rwa [← cliqueNum_congr e]

/-- Every $t$-tree has treewidth at most `t`. -/
theorem IsTTree.hasTreewidthLe {t : ℕ} {V : Type u} {G : SimpleGraph V} (h : IsTTree t G) :
    G.HasTreewidthLe t := by
  have := h.finite
  exact hasTreewidthLe_iff_exists_isChordal_supergraph.mpr
    ⟨G, le_rfl, h.isChordal, h.cliqueNum_le⟩

/-- On a finite vertex type, every $t$-tree satisfies `G.treewidth ≤ t`. -/
theorem IsTTree.treewidth_le {t : ℕ} {V : Type u} [Finite V] {G : SimpleGraph V}
    (h : IsTTree t G) : G.treewidth ≤ t :=
  treewidth_le_iff_hasTreewidthLe.mpr h.hasTreewidthLe

/-- Every $t$-tree with strictly more than `t` vertices has treewidth equal to `t`. -/
theorem IsTTree.treewidth_eq_of_lt_natCard {t : ℕ} {V : Type u} [Finite V] {G : SimpleGraph V}
    (h : IsTTree t G) (hlt : t < Nat.card V) : G.treewidth = t := by
  classical
  apply le_antisymm h.treewidth_le
  have hcl : t + 1 ≤ G.cliqueNum := by
    suffices ∀ {W : Type u} {H : SimpleGraph W}, IsTTree t H →
        t < Nat.card W → ∃ C : Finset W, H.IsNClique (t + 1) C by
      obtain ⟨C, hC⟩ := this h hlt
      exact hC.card_eq ▸ hC.isClique.card_le_cliqueNum
    intro W H hH hW
    induction hH with
    | top_ulift =>
      exact absurd hW (by simp [Nat.card_eq_fintype_card, Fintype.card_ulift, Fintype.card_fin])
    | @attach V₀ G₀ S _ hS _ =>
      exact ⟨_, isNClique_insert_none_attachCliqueGraph hS⟩
    | @iso V₀ W₀ G₀ H₀ _ he ih =>
      obtain ⟨e⟩ := he
      obtain ⟨C, hC⟩ := ih (by rwa [Nat.card_congr e.toEquiv])
      refine ⟨C.map e.toEquiv.toEmbedding, ?_, by simp [hC.card_eq]⟩
      rw [Finset.coe_map]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      exact e.map_adj_iff.mpr (hC.isClique ha hb fun heq ↦ hne (congrArg e heq))
  have := G.cliqueNum_sub_one_le_treewidth
  omega

/-- Every $t$-tree admits a vertex ordering `Fin (t + m) ≃ V` whose initial `t` vertices form a
`t`-clique and where every subsequent vertex `t + k` has a `t`-clique of back-neighbors among
strictly earlier vertices. -/
theorem IsTTree.exists_construction_ordering {t : ℕ} {V : Type u} {G : SimpleGraph V}
    (hG : IsTTree t G) :
    ∃ (m : ℕ) (σ : Fin (t + m) ≃ V),
      (∀ ⦃i j : Fin (t + m)⦄, i.1 < t → j.1 < t → i ≠ j → G.Adj (σ i) (σ j)) ∧
      (∀ (k : Fin m), ∃ S : Finset (Fin (t + m)),
        (∀ j ∈ S, j.1 < t + k.1) ∧
        S.card = t ∧
        (∀ j : Fin (t + m), j.1 < t + k.1 → (G.Adj (σ j) (σ ⟨t + k.1, by omega⟩) ↔ j ∈ S)) ∧
        G.IsNClique t (S.map σ.toEmbedding)) := by
  classical
  induction hG with
  | top_ulift =>
    refine ⟨0, (finCongr (add_zero t)).trans Equiv.ulift.symm, ?_, fun k ↦ Fin.elim0 k⟩
    intro i j _ _ hij
    simpa using hij
  | @attach V₀ G₀ S _ hS ih =>
    obtain ⟨m, σ, hinit, hback⟩ := ih
    let eCast : Option (Fin (t + m)) ≃ Fin (t + (m + 1)) :=
      { toFun := fun
          | none => Fin.last (t + m)
          | some i => i.castSucc
        invFun := fun i ↦ if hi : i.1 < t + m then some ⟨i.1, hi⟩ else none
        left_inv := fun
          | none => by simp
          | some i => by simp [i.isLt]
        right_inv := fun i ↦ by
          by_cases hi : i.1 < t + m
          · simp [hi]
          · have hi' : i = Fin.last (t + m) := Fin.ext (by simp [Fin.val_last]; omega)
            simpa [hi] using hi'.symm }
    let σ' : Fin (t + (m + 1)) ≃ Option V₀ := eCast.symm.trans (Equiv.optionCongr σ)
    have hσ'_last : σ' (Fin.last (t + m)) = none := by
      simp [σ', eCast]
    have hσ'_cast (i : Fin (t + m)) : σ' i.castSucc = some (σ i) := by
      simp [σ', eCast]
    refine ⟨m + 1, σ', ?_, fun k ↦ ?_⟩
    · intro i j hi hj hij
      let i₀ : Fin (t + m) := ⟨i.1, by omega⟩
      let j₀ : Fin (t + m) := ⟨j.1, by omega⟩
      have hi_eq : i = i₀.castSucc := Fin.ext rfl
      have hj_eq : j = j₀.castSucc := Fin.ext rfl
      rw [hi_eq, hj_eq, hσ'_cast, hσ'_cast, attachCliqueGraph_adj_some_some]
      exact hinit hi hj (fun h ↦ hij (hi_eq.trans ((congrArg Fin.castSucc h).trans hj_eq.symm)))
    · cases k using Fin.lastCases with
      | last =>
        let S₀ : Finset (Fin (t + m)) := S.map σ.symm.toEmbedding
        let S' : Finset (Fin (t + (m + 1))) := S₀.map Fin.castSuccEmb
        refine ⟨S', ?_, ?_, ?_, ?_⟩
        · intro j hj
          obtain ⟨j₀, _, rfl⟩ := Finset.mem_map.mp hj
          exact Nat.lt_of_lt_of_le j₀.isLt (by simp)
        · simp [S', S₀, hS.card_eq]
        · intro j hj
          have hj_lt : j.1 < t + m := by simpa using hj
          let j₀ : Fin (t + m) := ⟨j.1, hj_lt⟩
          have hj_eq : j = j₀.castSucc := Fin.ext rfl
          have hlast_eq : (⟨t + (Fin.last m).1, by omega⟩ : Fin (t + (m + 1))) = Fin.last (t + m) :=
            Fin.ext rfl
          rw [hj_eq, hσ'_cast, hlast_eq, hσ'_last, attachCliqueGraph_adj_some_none]
          simp only [S', S₀, Finset.mem_coe, Finset.mem_map, Fin.coe_castSuccEmb,
            Fin.castSucc_inj, exists_eq_right, Equiv.toEmbedding_apply, Equiv.symm_apply_eq]
        · have hmap : S'.map σ'.toEmbedding = S.map ⟨Option.some, Option.some_injective _⟩ := by
            ext x
            simp only [Finset.mem_map, S', S₀, Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨j, ⟨j₀, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
              refine ⟨v, hv, ?_⟩
              change some v = σ' (σ.symm v).castSucc
              rw [hσ'_cast, Equiv.apply_symm_apply]
            · rintro ⟨v, hv, rfl⟩
              refine ⟨(σ.symm v).castSucc, ⟨σ.symm v, ⟨v, hv, rfl⟩, rfl⟩, ?_⟩
              simp [hσ'_cast]
          rw [hmap]
          exact isNClique_map_some_attachCliqueGraph hS
      | cast k₀ =>
        obtain ⟨S₀, hS₀_lt, hS₀_card, hS₀_adj, hS₀_cl⟩ := hback k₀
        let S' : Finset (Fin (t + (m + 1))) := S₀.map Fin.castSuccEmb
        refine ⟨S', ?_, ?_, ?_, ?_⟩
        · intro j hj
          obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_map.mp hj
          exact hS₀_lt j₀ hj₀
        · simp [S', hS₀_card]
        · intro j hj
          have hj_lt : j.1 < t + m := by
            change j.1 < t + k₀.1 at hj
            omega
          let j₀ : Fin (t + m) := ⟨j.1, hj_lt⟩
          let tk₀ : Fin (t + m) := ⟨t + k₀.1, by omega⟩
          have hj_eq : j = j₀.castSucc := Fin.ext rfl
          have htk_eq : (⟨t + k₀.castSucc.1, by omega⟩ : Fin (t + (m + 1))) = tk₀.castSucc :=
            Fin.ext rfl
          rw [hj_eq, htk_eq, hσ'_cast, hσ'_cast, attachCliqueGraph_adj_some_some]
          rw [hS₀_adj j₀ hj]
          simp [S']
        · have hmap : S'.map σ'.toEmbedding =
              (S₀.map σ.toEmbedding).map ⟨Option.some, Option.some_injective _⟩ := by
            ext x
            simp only [Finset.mem_map, S', Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨j, ⟨j₀, hj₀, rfl⟩, rfl⟩
              exact ⟨σ j₀, ⟨j₀, hj₀, rfl⟩, (hσ'_cast j₀).symm⟩
            · rintro ⟨v, ⟨j₀, hj₀, rfl⟩, rfl⟩
              exact ⟨j₀.castSucc, ⟨j₀, hj₀, rfl⟩, hσ'_cast j₀⟩
          rw [hmap]
          exact isNClique_map_some_attachCliqueGraph hS₀_cl
  | iso _ he ih =>
    obtain ⟨e⟩ := he
    obtain ⟨m, σ, hinit, hback⟩ := ih
    refine ⟨m, σ.trans e.toEquiv, fun i j hi hj hij ↦ ?_, fun k ↦ ?_⟩
    · simpa using e.map_adj_iff.mpr (hinit hi hj hij)
    · obtain ⟨S, hS_lt, hS_card, hS_adj, hS_cl⟩ := hback k
      refine ⟨S, hS_lt, hS_card, fun j hj ↦ ?_, ?_⟩
      · simpa using (e.map_adj_iff.trans (hS_adj j hj))
      · have hmap : S.map (σ.trans e.toEquiv).toEmbedding =
            (S.map σ.toEmbedding).map e.toEquiv.toEmbedding := by
          ext x
          simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.trans_apply]
          constructor
          · rintro ⟨a, ha, rfl⟩
            exact ⟨σ a, ⟨a, ha, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
            exact ⟨a, ha, rfl⟩
        rw [hmap]
        refine ⟨?_, by simp [hS_cl.card_eq]⟩
        rw [Finset.coe_map]
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
        exact e.map_adj_iff.mpr (hS_cl.isClique ha hb fun h ↦ hne (congrArg e h))

end TTreeProperties

/-! ### 3. Disjoint Sums, Complete Bipartite Graphs, and Partial $t$-Tree Equivalence -/

section PartialTTreesAndOperations

universe u v

private lemma exists_isTTree_supergraph_of_isChordal_aux {t : ℕ} :
    ∀ n : ℕ, ∀ {W : Type u} [Finite W] (C : SimpleGraph W),
      Nat.card W = n → t ≤ n → C.IsChordal → C.cliqueNum ≤ t + 1 →
      ∃ H : SimpleGraph W, C ≤ H ∧ IsTTree t H := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ C hn htn hC hcl
    classical
    by_cases heq : n = t
    · rw [heq] at hn
      have _ : Fintype W := Fintype.ofFinite W
      have hcard : Fintype.card W = t := by rwa [← Nat.card_eq_fintype_card]
      let e : W ≃ ULift.{u} (Fin t) :=
        ((Fintype.equivFin W).trans (finCongr hcard)).trans Equiv.ulift.symm
      let iso : (⊤ : SimpleGraph (ULift.{u} (Fin t))) ≃g (⊤ : SimpleGraph W) :=
        { toEquiv := e.symm, map_rel_iff' := by simp }
      exact ⟨⊤, le_top, IsTTree.top_ulift.comp_iso iso⟩
    · have hlt : t < n := lt_of_le_of_ne htn (Ne.symm heq)
      have _ : Nonempty W := (Nat.card_pos_iff.mp (by omega)).1
      obtain ⟨v, hv⟩ := hC.exists_isSimplicial
      let S_U : Set W := {w : W | w ≠ v}
      let U : Type u := ↥S_U
      let _ : Fintype W := Fintype.ofFinite W
      have hcardU : Nat.card U = n - 1 := by
        rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        change Fintype.card {w : W // ¬ w = v} = Fintype.card W - 1
        rw [Fintype.card_subtype_compl (fun w : W ↦ w = v), Fintype.card_subtype_eq]
      have hlt_n : Nat.card U < n := by omega
      have htnU : t ≤ Nat.card U := by omega
      obtain ⟨H', hle', hH'⟩ := ih (Nat.card U) hlt_n (C.induce S_U) rfl htnU (hC.induce S_U)
        ((C.cliqueNum_induce_le S_U).trans hcl)
      let N : Finset U := (Set.toFinite {u : U | C.Adj v u.1}).toFinset
      have hN_cl : H'.IsClique (N : Set U) := by
        intro a ha b hb hne
        simp only [N, Finset.mem_coe, Set.Finite.mem_toFinset] at ha hb
        exact hle' (hv ha hb (Subtype.coe_ne_coe.mpr hne))
      have hN_card : N.card ≤ t := by
        let M : Finset W := insert v (N.map ⟨Subtype.val, Subtype.val_injective⟩)
        have hM_cl : C.IsClique (M : Set W) := by
          rw [Finset.coe_insert, Finset.coe_map, isClique_insert]
          refine ⟨?_, ?_⟩
          · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
            simp only [N, Finset.mem_coe, Set.Finite.mem_toFinset] at ha hb
            exact hv ha hb hne
          · rintro _ ⟨a, ha, rfl⟩ _
            simp only [N, Finset.mem_coe, Set.Finite.mem_toFinset] at ha
            exact ha
        have hv_not : v ∉ N.map ⟨Subtype.val, Subtype.val_injective⟩ := by
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
          intro a _ ha
          exact a.2 ha
        have hM_card : M.card = N.card + 1 := by
          rw [Finset.card_insert_of_notMem hv_not, Finset.card_map]
        have := hM_cl.card_le_cliqueNum
        omega
      obtain ⟨K, hNK, hK⟩ := hH'.exists_isNClique_subset hN_cl hN_card
      let eOpt : Option U ≃ W :=
        { toFun := fun
            | none => v
            | some u => u.1
          invFun := fun w ↦ if hw : w = v then none else some ⟨w, hw⟩
          left_inv := fun
            | none => by simp
            | some u => by
              have hu : u.1 ≠ v := u.2
              dsimp
              split_ifs with h
              · exact (hu h).elim
              · rfl
          right_inv := fun w ↦ by by_cases hw : w = v <;> simp [hw] }
      have heOpt_v : eOpt.symm v = none := by simp [eOpt]
      have heOpt_ne {w : W} (hw : w ≠ v) : eOpt.symm w = some ⟨w, hw⟩ := by simp [eOpt, hw]
      let H : SimpleGraph W := (attachCliqueGraph H' (K : Set U)).comap eOpt.symm
      let isoH : attachCliqueGraph H' (K : Set U) ≃g H :=
        { toEquiv := eOpt
          map_rel_iff' := by
            intro a b
            change (attachCliqueGraph H' (K : Set U)).Adj (eOpt.symm (eOpt a))
              (eOpt.symm (eOpt b)) ↔ _
            rw [eOpt.symm_apply_apply, eOpt.symm_apply_apply] }
      refine ⟨H, fun x y hadj ↦ ?_, (IsTTree.attach hH' hK).comp_iso isoH⟩
      change (attachCliqueGraph H' (K : Set U)).Adj (eOpt.symm x) (eOpt.symm y)
      by_cases hxv : x = v
      · have hyv : y ≠ v := fun h ↦ hadj.ne (hxv.trans h.symm)
        have hyN : ⟨y, hyv⟩ ∈ N := by
          dsimp [N]
          rw [Set.Finite.mem_toFinset]
          exact hxv ▸ hadj
        rw [hxv, heOpt_v, heOpt_ne hyv, attachCliqueGraph_adj_none_some]
        exact hNK hyN
      · by_cases hyv : y = v
        · have hxN : ⟨x, hxv⟩ ∈ N := by
            dsimp [N]
            rw [Set.Finite.mem_toFinset]
            exact hyv ▸ hadj.symm
          rw [hyv, heOpt_ne hxv, heOpt_v, attachCliqueGraph_adj_some_none]
          exact hNK hxN
        · rw [heOpt_ne hxv, heOpt_ne hyv, attachCliqueGraph_adj_some_some]
          exact hle' hadj

/-- Every finite graph `G` with `G.HasTreewidthLe t` and `t ≤ Nat.card V` admits a spanning
$t$-tree supergraph `H ≥ G` on the same vertex type `V`. -/
theorem exists_isTTree_supergraph_of_hasTreewidthLe {V : Type u} [Finite V] {G : SimpleGraph V}
    {t : ℕ} (hcard : t ≤ Nat.card V) (htw : G.HasTreewidthLe t) :
    ∃ H : SimpleGraph V, G ≤ H ∧ IsTTree t H := by
  obtain ⟨C, hGC, hch, hcl⟩ := hasTreewidthLe_iff_exists_isChordal_supergraph.mp htw
  obtain ⟨H, hCH, hH⟩ :=
    exists_isTTree_supergraph_of_isChordal_aux (Nat.card V) C rfl hcard hch hcl
  exact ⟨H, hGC.trans hCH, hH⟩

/-- The clique number of a disjoint sum of two finite simple graphs equals the maximum of their
clique numbers. -/
theorem cliqueNum_sum_eq_max_of_finite {V : Type u} {W : Type v} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).cliqueNum = max G.cliqueNum H.cliqueNum := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Fintype W := Fintype.ofFinite W
  refine le_antisymm ?_ (max_le ?_ ?_)
  · obtain ⟨s, hs⟩ := (G ⊕g H).exists_isNClique_cliqueNum
    rw [← hs.card_eq, ← Finset.card_toLeft_add_card_toRight (u := s)]
    have hL : G.IsClique (s.toLeft : Set V) := fun u hu v hv hne ↦
      sum_adj_inl.mp (hs.isClique (Finset.mem_toLeft.mp hu) (Finset.mem_toLeft.mp hv)
        (Sum.inl_injective.ne hne))
    have hR : H.IsClique (s.toRight : Set W) := fun u hu v hv hne ↦
      sum_adj_inr.mp (hs.isClique (Finset.mem_toRight.mp hu) (Finset.mem_toRight.mp hv)
        (Sum.inr_injective.ne hne))
    by_cases hL0 : s.toLeft = ∅
    · rw [hL0, Finset.card_empty, zero_add]
      exact hR.card_le_cliqueNum.trans (le_max_right _ _)
    · have hR0 : s.toRight = ∅ := by
        obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hL0
        refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
        exact not_adj_sum_inl_inr (G := G) (H := H) u w
          (hs.isClique (Finset.mem_toLeft.mp hu) (Finset.mem_toRight.mp hw) Sum.inl_ne_inr)
      rw [hR0, Finset.card_empty, add_zero]
      exact hL.card_le_cliqueNum.trans (le_max_left _ _)
  · obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    have hcl : (G ⊕g H).IsClique ((s.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (V ⊕ W)) :
        Set (V ⊕ W)) := by
      rw [Finset.coe_map]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      exact sum_adj_inl.mpr (hs.isClique ha hb (fun h ↦ hne (congrArg Sum.inl h)))
    simpa [hs.card_eq] using hcl.card_le_cliqueNum
  · obtain ⟨s, hs⟩ := H.exists_isNClique_cliqueNum
    have hcl : (G ⊕g H).IsClique ((s.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (V ⊕ W)) :
        Set (V ⊕ W)) := by
      rw [Finset.coe_map]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      exact sum_adj_inr.mpr (hs.isClique ha hb (fun h ↦ hne (congrArg Sum.inr h)))
    simpa [hs.card_eq] using hcl.card_le_cliqueNum

private def glueSumTree {I₁ I₂ : Type*} (T₁ : SimpleGraph I₁) (T₂ : SimpleGraph I₂)
    (i₁ : I₁) (i₂ : I₂) : SimpleGraph (I₁ ⊕ I₂) where
  Adj
    | .inl a, .inl b => T₁.Adj a b
    | .inr a, .inr b => T₂.Adj a b
    | .inl a, .inr b => a = i₁ ∧ b = i₂
    | .inr b, .inl a => b = i₂ ∧ a = i₁
  symm := ⟨fun a b h ↦ by
    rcases a with a | a <;> rcases b with b | b <;> simp only at h ⊢
    · exact h.symm
    · exact ⟨h.2, h.1⟩
    · exact ⟨h.2, h.1⟩
    · exact h.symm⟩
  loopless := ⟨fun a h ↦ by
    rcases a with a | a <;> simp only at h
    · exact T₁.ne_of_adj h rfl
    · exact T₂.ne_of_adj h rfl⟩

private lemma isTree_glueSumTree {I₁ I₂ : Type*} {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (i₁ : I₁) (i₂ : I₂) :
    (glueSumTree T₁ T₂ i₁ i₂).IsTree := by
  classical
  let T := glueSumTree T₁ T₂ i₁ i₂
  let f₁ : T₁ →g T := { toFun := Sum.inl, map_rel' := fun h ↦ h }
  let f₂ : T₂ →g T := { toFun := Sum.inr, map_rel' := fun h ↦ h }
  have hbridge : T.Adj (.inl i₁) (.inr i₂) := ⟨rfl, rfl⟩
  have hreach_inl (a : I₁) : T.Reachable (.inl i₁) (.inl a) :=
    let ⟨p⟩ := hT₁.connected i₁ a; ⟨p.map f₁⟩
  have hreach_inr (b : I₂) : T.Reachable (.inl i₁) (.inr b) :=
    let ⟨p⟩ := hT₂.connected i₂ b; hbridge.reachable.trans ⟨p.map f₂⟩
  refine ⟨(connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨.inl i₁⟩⟩, fun x c hc ↦ ?_⟩
  · have rx : T.Reachable (.inl i₁) x := by
      cases x with | inl a => exact hreach_inl a | inr b => exact hreach_inr b
    have ry : T.Reachable (.inl i₁) y := by
      cases y with | inl a => exact hreach_inl a | inr b => exact hreach_inr b
    exact rx.symm.trans ry
  · have edge_of_inl_inr {v : I₂} :
        ∀ {x y : I₁ ⊕ I₂} (q : T.Walk x y), (∃ u, x = .inl u) → y = .inr v →
          s(Sum.inl i₁, Sum.inr i₂) ∈ q.edges := by
      intro x y q hx hy
      induction q with
      | nil =>
        rcases hx with ⟨u, rfl⟩
        exact absurd hy (by simp)
      | @cons a b c hadj q ih =>
        rw [Walk.edges_cons, List.mem_cons]
        rcases hx with ⟨u, rfl⟩
        rcases b with a' | b'
        · exact .inr (ih ⟨a', rfl⟩ hy)
        · have h12 : u = i₁ ∧ b' = i₂ := hadj
          exact .inl (by rw [h12.1, h12.2])
    have edge_of_inr_inl {v : I₁} :
        ∀ {x y : I₁ ⊕ I₂} (q : T.Walk x y), (∃ u, x = .inr u) → y = .inl v →
          s(Sum.inl i₁, Sum.inr i₂) ∈ q.edges := by
      intro x y q hx hy
      induction q with
      | nil =>
        rcases hx with ⟨u, rfl⟩
        exact absurd hy (by simp)
      | @cons a b c hadj q ih =>
        rw [Walk.edges_cons, List.mem_cons]
        rcases hx with ⟨u, rfl⟩
        rcases b with a' | b'
        · have h12 : u = i₂ ∧ a' = i₁ := hadj
          exact .inl (by rw [h12.1, h12.2, Sym2.eq_swap])
        · exact .inr (ih ⟨b', rfl⟩ hy)
    by_cases hcross : (∃ a : I₁, Sum.inl a ∈ c.support) ∧ (∃ b : I₂, Sum.inr b ∈ c.support)
    · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hcross
      let cr := c.rotate (.inl a) ha
      have hcr : cr.IsCycle := hc.rotate ha
      have hbc : Sum.inr b ∈ cr.support := (c.mem_support_rotate_iff (.inl a) ha).mpr hb
      let p₁ := cr.takeUntil (.inr b) hbc
      let p₂ := cr.dropUntil (.inr b) hbc
      have hspec : p₁.append p₂ = cr := cr.take_spec hbc
      have hmem1 : s(Sum.inl i₁, Sum.inr i₂) ∈ p₁.edges := edge_of_inl_inr p₁ ⟨a, rfl⟩ rfl
      have hmem2 : s(Sum.inl i₁, Sum.inr i₂) ∈ p₂.edges := edge_of_inr_inl p₂ ⟨b, rfl⟩ rfl
      have hdup : ¬ cr.edges.Nodup := by
        rw [← hspec, Walk.edges_append, List.nodup_append]
        rintro ⟨_, _, hdisj⟩
        exact hdisj _ hmem1 _ hmem2 rfl
      exact hdup hcr.edges_nodup
    · rw [not_and_or] at hcross
      rcases hcross with hno_inl | hno_inr
      · let S := Set.range (Sum.inr : I₂ → I₁ ⊕ I₂)
        have hsub : ∀ z ∈ c.support, z ∈ S := fun z hz ↦ by
          cases z with
          | inl a => exact absurd ⟨a, hz⟩ hno_inl
          | inr b => exact ⟨b, rfl⟩
        let cS := c.induce S hsub
        have hcS : cS.IsCycle := Walk.IsCycle.of_map ((Walk.map_induce c hsub).symm ▸ hc)
        let g : T.induce S →g T₂ :=
          { toFun := fun ⟨z, hz⟩ ↦ match z, hz with
              | .inr b, _ => b
              | .inl a, h => absurd h (by simp [S])
            map_rel' := fun {z₁ z₂} hadj ↦ by
              rcases z₁ with ⟨_ | b₁, h₁⟩ <;> rcases z₂ with ⟨_ | b₂, h₂⟩ <;>
                simp [S] at h₁ h₂
              exact hadj }
        have hginj : Function.Injective g := fun ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ heq ↦ by
          rcases a₁ with _ | b₁ <;> rcases a₂ with _ | b₂ <;> simp [S] at h₁ h₂
          exact Subtype.ext (congrArg Sum.inr heq)
        exact hT₂.isAcyclic (cS.map g) (hcS.map hginj)
      · let S := Set.range (Sum.inl : I₁ → I₁ ⊕ I₂)
        have hsub : ∀ z ∈ c.support, z ∈ S := fun z hz ↦ by
          cases z with
          | inl a => exact ⟨a, rfl⟩
          | inr b => exact absurd ⟨b, hz⟩ hno_inr
        let cS := c.induce S hsub
        have hcS : cS.IsCycle := Walk.IsCycle.of_map ((Walk.map_induce c hsub).symm ▸ hc)
        let g : T.induce S →g T₁ :=
          { toFun := fun ⟨z, hz⟩ ↦ match z, hz with
              | .inl a, _ => a
              | .inr b, h => absurd h (by simp [S])
            map_rel' := fun {z₁ z₂} hadj ↦ by
              rcases z₁ with ⟨a₁ | _, h₁⟩ <;> rcases z₂ with ⟨a₂ | _, h₂⟩ <;>
                simp [S] at h₁ h₂
              exact hadj }
        have hginj : Function.Injective g := fun ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ heq ↦ by
          rcases a₁ with a₁ | _ <;> rcases a₂ with a₂ | _ <;> simp [S] at h₁ h₂
          exact Subtype.ext (congrArg Sum.inl heq)
        exact hT₁.isAcyclic (cS.map g) (hcS.map hginj)

/-- A disjoint sum `G ⊕g H` has treewidth at most `k` if and only if both `G` and `H` do. -/
theorem hasTreewidthLe_sum_iff {V : Type u} {W : Type v} (G : SimpleGraph V) (H : SimpleGraph W)
    (k : ℕ) : (G ⊕g H).HasTreewidthLe k ↔ G.HasTreewidthLe k ∧ H.HasTreewidthLe k := by
  refine ⟨fun hsum ↦ ?_, fun ⟨hG, hH⟩ ↦ ?_⟩
  · have hminG : IsMinor G (G ⊕g H) :=
      IsMinor.of_injective_of_adj (Embedding.sumInl (G := G) (H := H)).injective
        fun _ _ hadj ↦ sum_adj_inl.mpr hadj
    have hminH : IsMinor H (G ⊕g H) :=
      IsMinor.of_injective_of_adj (Embedding.sumInr (G := G) (H := H)).injective
        fun _ _ hadj ↦ sum_adj_inr.mpr hadj
    exact ⟨hsum.of_isMinor hminG, hsum.of_isMinor hminH⟩
  · rcases hG with ⟨n₁, T₁, X₁, hTD₁, hbags₁⟩
    rcases hH with ⟨n₂, T₂, X₂, hTD₂, hbags₂⟩
    obtain ⟨i₁⟩ := hTD₁.isTree.connected.nonempty
    obtain ⟨i₂⟩ := hTD₂.isTree.connected.nonempty
    let T := glueSumTree T₁ T₂ i₁ i₂
    let X : Fin n₁ ⊕ Fin n₂ → Set (V ⊕ W) :=
      Sum.elim (fun t₁ ↦ Sum.inl '' X₁ t₁) (fun t₂ ↦ Sum.inr '' X₂ t₂)
    refine HasTreewidthLe.of_finite (T := T) (X := X)
      ⟨⟨isTree_glueSumTree hTD₁.isTree hTD₂.isTree i₁ i₂, ?_, ?_, ?_⟩, ?_⟩
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      rcases x with v | w
      · obtain ⟨t₁, ht₁⟩ := hTD₁.exists_mem_of_vertex v
        exact ⟨.inl t₁, v, ht₁, rfl⟩
      · obtain ⟨t₂, ht₂⟩ := hTD₂.exists_mem_of_vertex w
        exact ⟨.inr t₂, w, ht₂, rfl⟩
    · rintro (v₁ | w₁) (v₂ | w₂) hadj
      · obtain ⟨t₁, ht₁, ht₂⟩ := hTD₁.exists_bag_of_adj (sum_adj_inl.mp hadj)
        exact ⟨.inl t₁, ⟨v₁, ht₁, rfl⟩, ⟨v₂, ht₂, rfl⟩⟩
      · exact absurd hadj (by simp)
      · exact absurd hadj (by simp)
      · obtain ⟨t₂, ht₁, ht₂⟩ := hTD₂.exists_bag_of_adj (sum_adj_inr.mp hadj)
        exact ⟨.inr t₂, ⟨w₁, ht₁, rfl⟩, ⟨w₂, ht₂, rfl⟩⟩
    · rintro (v | w)
      · rintro ⟨a₁ | _, hx₁⟩ ⟨a₂ | _, hx₂⟩
        · obtain ⟨p⟩ := hTD₁.preconnected_fiber v ⟨a₁, by simpa [X] using hx₁⟩
            ⟨a₂, by simpa [X] using hx₂⟩
          let φ : T₁.induce {t | v ∈ X₁ t} →g T.induce {t | Sum.inl v ∈ X t} :=
            { toFun := fun z ↦ ⟨.inl z.1, ⟨v, z.2, rfl⟩⟩, map_rel' := fun h ↦ h }
          exact ⟨p.map φ⟩
        · simp [X] at hx₂
        · simp [X] at hx₁
        · simp [X] at hx₁
      · rintro ⟨_ | b₁, hx₁⟩ ⟨_ | b₂, hx₂⟩
        · simp [X] at hx₁
        · simp [X] at hx₁
        · simp [X] at hx₂
        · obtain ⟨p⟩ := hTD₂.preconnected_fiber w ⟨b₁, by simpa [X] using hx₁⟩
            ⟨b₂, by simpa [X] using hx₂⟩
          let φ : T₂.induce {t | w ∈ X₂ t} →g T.induce {t | Sum.inr w ∈ X t} :=
            { toFun := fun z ↦ ⟨.inr z.1, ⟨w, z.2, rfl⟩⟩, map_rel' := fun h ↦ h }
          exact ⟨p.map φ⟩
    · rintro (t₁ | t₂)
      · exact ⟨(hbags₁ t₁).1.image Sum.inl,
          (Set.ncard_image_of_injective _ Sum.inl_injective).symm ▸ (hbags₁ t₁).2⟩
      · exact ⟨(hbags₂ t₂).1.image Sum.inr,
          (Set.ncard_image_of_injective _ Sum.inr_injective).symm ▸ (hbags₂ t₂).2⟩

/-- On finite vertex types, the treewidth of a disjoint sum `G ⊕g H` equals `max G.treewidth
H.treewidth`. -/
theorem treewidth_sum {V : Type u} {W : Type v} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).treewidth = max G.treewidth H.treewidth := by
  apply le_antisymm
  · rw [treewidth_le_iff_hasTreewidthLe, hasTreewidthLe_sum_iff]
    exact ⟨G.hasTreewidthLe_treewidth.mono (le_max_left _ _),
      H.hasTreewidthLe_treewidth.mono (le_max_right _ _)⟩
  · have hsum := (G ⊕g H).hasTreewidthLe_treewidth
    rw [hasTreewidthLe_sum_iff, ← treewidth_le_iff_hasTreewidthLe,
      ← treewidth_le_iff_hasTreewidthLe] at hsum
    exact max_le hsum.1 hsum.2

/-- A simple graph `G` is a *partial $t$-tree* (`IsPartialTTree G t`) if it is contained in a
finite $t$-tree. -/
def IsPartialTTree {V : Type u} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ (n : ℕ) (H : SimpleGraph (Fin n)), IsTTree t H ∧ G ⊑ H

theorem isPartialTTree_def {V : Type u} (G : SimpleGraph V) (t : ℕ) :
    G.IsPartialTTree t = ∃ (n : ℕ) (H : SimpleGraph (Fin n)), IsTTree t H ∧ G ⊑ H :=
  rfl

/-- Every partial $t$-tree has a finite vertex type. -/
theorem IsPartialTTree.finite {V : Type u} {G : SimpleGraph V} {t : ℕ}
    (h : G.IsPartialTTree t) : Finite V := by
  rcases h with ⟨n, _, _, ⟨f⟩⟩
  exact Finite.of_injective f f.injective

/-- Every partial $t$-tree has treewidth at most `t`. -/
theorem IsPartialTTree.hasTreewidthLe {V : Type u} {G : SimpleGraph V} {t : ℕ}
    (h : G.IsPartialTTree t) : G.HasTreewidthLe t := by
  rcases h with ⟨n, H, hH, ⟨f⟩⟩
  have hmin : IsMinor G H :=
    IsMinor.of_injective_of_adj f.injective fun _ _ hadj ↦ f.toHom.map_adj hadj
  exact hH.hasTreewidthLe.of_isMinor hmin

/-- On a finite vertex type `V`, `G` is a partial $t$-tree if and only if `G.HasTreewidthLe t`. -/
theorem isPartialTTree_iff_hasTreewidthLe {V : Type u} [Finite V] {G : SimpleGraph V} {t : ℕ} :
    G.IsPartialTTree t ↔ G.HasTreewidthLe t := by
  refine ⟨IsPartialTTree.hasTreewidthLe, fun htw ↦ ?_⟩
  let _ : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G₀ : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let iso₀ : G ≃g G₀ := { toEquiv := e, map_rel_iff' := by simp [G₀] }
  have htw₀ : G₀.HasTreewidthLe t := iso₀.hasTreewidthLe_iff.mp htw
  by_cases hle : t ≤ Fintype.card V
  · obtain ⟨H, hG₀H, hH⟩ := exists_isTTree_supergraph_of_hasTreewidthLe
      (by simpa [Nat.card_eq_fintype_card] using hle) htw₀
    exact ⟨Fintype.card V, H, hH, ⟨(Copy.ofLE G₀ H hG₀H).comp iso₀.toCopy⟩⟩
  · let G₁ : SimpleGraph (Fin (Fintype.card V) ⊕ Fin t) := G₀ ⊕g (⊥ : SimpleGraph (Fin t))
    have htw₁ : G₁.HasTreewidthLe t :=
      (hasTreewidthLe_sum_iff G₀ (⊥ : SimpleGraph (Fin t)) t).mpr
        ⟨htw₀, (⊥ : SimpleGraph (Fin t)).hasTreewidthLe_natCard_sub_one.mono (by simp)⟩
    have hcard₁ : t ≤ Nat.card (Fin (Fintype.card V) ⊕ Fin t) := by
      simp [Nat.card_eq_fintype_card]
    obtain ⟨H₁, hG₁H₁, hH₁⟩ := exists_isTTree_supergraph_of_hasTreewidthLe hcard₁ htw₁
    let e₁ : Fin (Fintype.card V) ⊕ Fin t ≃ Fin (Fintype.card V + t) :=
      (Fintype.equivFin _).trans (finCongr (by simp))
    let H := H₁.comap e₁.symm
    let iso₁ : H₁ ≃g H := { toEquiv := e₁, map_rel_iff' := by simp [H] }
    have hH : IsTTree t H := hH₁.comp_iso iso₁
    have hcopy : G ⊑ H :=
      ((iso₀.toCopy.isContained.trans Embedding.sumInl.isContained).trans
        (IsContained.of_le hG₁H₁)).trans iso₁.isContained
    exact ⟨Fintype.card V + t, H, hH, hcopy⟩

/-- On a finite vertex type `V`, `G` is a partial $t$-tree if and only if `G.treewidth ≤ t`. -/
@[simp, grind =]
theorem isPartialTTree_iff_treewidth_le {V : Type u} [Finite V] {G : SimpleGraph V} {t : ℕ} :
    G.IsPartialTTree t ↔ G.treewidth ≤ t :=
  isPartialTTree_iff_hasTreewidthLe.trans treewidth_le_iff_hasTreewidthLe.symm

/-- Width monotonicity for `IsPartialTTree`. -/
theorem IsPartialTTree.mono {V : Type u} {G : SimpleGraph V} {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂)
    (h : G.IsPartialTTree t₁) : G.IsPartialTTree t₂ := by
  have := h.finite
  rw [isPartialTTree_iff_treewidth_le] at h ⊢
  exact h.trans h12

/-- Subgraph containment antitonicity for `IsPartialTTree`. -/
theorem IsPartialTTree.anti_isContained {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} {t : ℕ} (hle : G ⊑ H) (h : H.IsPartialTTree t) :
    G.IsPartialTTree t := by
  rcases h with ⟨n, K, hK, hHK⟩
  exact ⟨n, K, hK, hle.trans hHK⟩

/-- Isomorphism invariance for `IsPartialTTree`. -/
theorem Iso.isPartialTTree_iff {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {t : ℕ} :
    G.IsPartialTTree t ↔ H.IsPartialTTree t :=
  ⟨fun h ↦ h.anti_isContained e.symm.isContained, fun h ↦ h.anti_isContained e.isContained⟩

/-- The treewidth of a finite graph equals the minimum `t` for which `G` is a partial $t$-tree. -/
theorem treewidth_eq_sInf_isPartialTTree {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.treewidth = sInf {t : ℕ | G.IsPartialTTree t} := by
  simp only [isPartialTTree_iff_hasTreewidthLe]
  exact G.treewidth_def

/-- Every complete bipartite graph with nonempty parts has clique number `2`. -/
theorem cliqueNum_completeBipartiteGraph {V : Type u} {W : Type v}
    [Finite V] [Finite W] [Nonempty V] [Nonempty W] :
    (completeBipartiteGraph V W).cliqueNum = 2 := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Fintype W := Fintype.ofFinite W
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (completeBipartiteGraph V W).exists_isNClique_cliqueNum
    rw [← hs.card_eq, ← Finset.card_toLeft_add_card_toRight (u := s)]
    have hL : s.toLeft.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
      by_contra hne
      exact absurd (hs.isClique (Finset.mem_toLeft.mp ha) (Finset.mem_toLeft.mp hb)
        (Sum.inl_injective.ne hne)) (by simp [completeBipartiteGraph_adj])
    have hR : s.toRight.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
      by_contra hne
      exact absurd (hs.isClique (Finset.mem_toRight.mp ha) (Finset.mem_toRight.mp hb)
        (Sum.inr_injective.ne hne)) (by simp [completeBipartiteGraph_adj])
    omega
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨w₀⟩ := ‹Nonempty W›
    have hcl : (completeBipartiteGraph V W).IsClique
        (({Sum.inl v₀, Sum.inr w₀} : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
      rw [Finset.coe_insert, Finset.coe_singleton, isClique_pair]
      simp [completeBipartiteGraph_adj]
    simpa [Finset.card_pair] using hcl.card_le_cliqueNum

/-- On finite types, `completeBipartiteGraph V W` has treewidth at most `Nat.card V`. -/
theorem hasTreewidthLe_completeBipartiteGraph_left {V : Type u} {W : Type v}
    [Finite V] [Finite W] :
    (completeBipartiteGraph V W).HasTreewidthLe (Nat.card V) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  let T : SimpleGraph (Option W) :=
    { Adj
        | none, some _ => True
        | some _, none => True
        | _, _ => False
      symm := ⟨fun
        | none, none, h => h
        | none, some _, _ => trivial
        | some _, none, _ => trivial
        | some _, some _, h => h⟩
      loopless := ⟨fun
        | none, h => h
        | some _, h => h⟩ }
  have hT : T.IsTree := by
    have hreach : ∀ a : Option W, T.Reachable none a := fun
      | none => .refl none
      | some w => Adj.reachable trivial
    refine ⟨(connected_iff _).mpr ⟨fun a b ↦ (hreach a).symm.trans (hreach b), ⟨none⟩⟩, ?_⟩
    intro a c hc
    by_cases hnone : none ∈ c.support
    · have hlen := hc.three_le_length
      let cr := c.rotate none hnone
      have hcr : cr.IsCycle := hc.rotate hnone
      have hcr_len : cr.length = c.length := c.length_rotate none hnone
      have hadj0 : T.Adj (cr.getVert 0) (cr.getVert 1) := cr.adj_getVert_succ (by omega)
      have hget0 : cr.getVert 0 = none := Walk.getVert_zero cr
      rw [hget0] at hadj0
      cases h1 : cr.getVert 1 with
      | none =>
        rw [h1] at hadj0
        exact hadj0
      | some j =>
        have hadj1 : T.Adj (cr.getVert 1) (cr.getVert 2) := cr.adj_getVert_succ (by omega)
        rw [h1] at hadj1
        have hget2 : cr.getVert 2 = none := by
          cases h2 : cr.getVert 2 with
          | none => rfl
          | some j' =>
            rw [h2] at hadj1
            exact hadj1.elim
        have hinj := hcr.getVert_injOn' (by simp) (by simp; omega) (hget0.trans hget2.symm)
        omega
    · have hlen := hc.three_le_length
      have hadj0 : T.Adj (c.getVert 0) (c.getVert 1) := c.adj_getVert_succ (by omega)
      rw [c.getVert_zero] at hadj0
      rcases a with _ | w
      · exact hnone c.start_mem_support
      · cases h1 : c.getVert 1 with
        | none => exact hnone (h1 ▸ c.getVert_mem_support 1)
        | some w' =>
          rw [h1] at hadj0
          exact hadj0
  let X : Option W → Set (V ⊕ W) := fun
    | none => Set.range Sum.inl
    | some w => insert (Sum.inr w) (Set.range Sum.inl)
  refine HasTreewidthLe.of_finite (T := T) (X := X) ⟨⟨hT, ?_, ?_, ?_⟩, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases x with v | w
    · exact ⟨none, v, rfl⟩
    · exact ⟨some w, Set.mem_insert _ _⟩
  · rintro (v₁ | w₁) (v₂ | w₂) hadj
    · simp [completeBipartiteGraph_adj] at hadj
    · exact ⟨some w₂, Set.mem_insert_of_mem _ ⟨v₁, rfl⟩, Set.mem_insert _ _⟩
    · exact ⟨some w₁, Set.mem_insert _ _, Set.mem_insert_of_mem _ ⟨v₂, rfl⟩⟩
    · simp [completeBipartiteGraph_adj] at hadj
  · rintro (v | w)
    · have huniv : {t : Option W | Sum.inl v ∈ X t} = Set.univ := by
        ext t
        cases t <;> simp [X]
      rw [huniv]
      rintro ⟨a, _⟩ ⟨b, _⟩
      obtain ⟨p⟩ := hT.connected a b
      let φ : T →g T.induce Set.univ := { toFun := fun t ↦ ⟨t, trivial⟩, map_rel' := fun h ↦ h }
      exact ⟨p.map φ⟩
    · have hsing : {t : Option W | Sum.inr w ∈ X t} = {some w} := by
        ext t
        cases t <;> simp [X, eq_comm]
      rw [hsing]
      exact Preconnected.of_subsingleton
  · rintro (_ | w)
    · refine ⟨Set.toFinite _, ?_⟩
      change (Set.range (Sum.inl : V → V ⊕ W)).ncard ≤ Nat.card V + 1
      rw [Set.ncard_range_of_injective Sum.inl_injective]
      omega
    · refine ⟨Set.toFinite _, ?_⟩
      change (insert (Sum.inr w) (Set.range (Sum.inl : V → V ⊕ W))).ncard ≤ Nat.card V + 1
      exact (Set.ncard_insert_le _ _).trans
        (by rw [Set.ncard_range_of_injective Sum.inl_injective])

/-- For all finite vertex types `V, W`, `(completeBipartiteGraph V W).treewidth = min (Nat.card V)
(Nat.card W)`. -/
theorem treewidth_completeBipartiteGraph {V : Type u} {W : Type v} [Finite V] [Finite W] :
    (completeBipartiteGraph V W).treewidth = min (Nat.card V) (Nat.card W) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  apply le_antisymm
  · refine le_min
      (treewidth_le_iff_hasTreewidthLe.mpr hasTreewidthLe_completeBipartiteGraph_left) ?_
    let iso : completeBipartiteGraph W V ≃g completeBipartiteGraph V W :=
      { toEquiv := Equiv.sumComm W V
        map_rel_iff' := by rintro (w₁ | v₁) (w₂ | v₂) <;> simp [completeBipartiteGraph_adj] }
    rw [← iso.treewidth_eq]
    exact treewidth_le_iff_hasTreewidthLe.mpr hasTreewidthLe_completeBipartiteGraph_left
  · let k := min (Nat.card V) (Nat.card W)
    by_cases hk : k = 0
    · change k ≤ _
      rw [hk]
      exact Nat.zero_le _
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
      have hkV : k ≤ Fintype.card V := by
        rw [← Nat.card_eq_fintype_card]; exact min_le_left _ _
      have hkW : k ≤ Fintype.card W := by
        rw [← Nat.card_eq_fintype_card]; exact min_le_right _ _
      let f : Fin k ↪ V := (Function.Embedding.nonempty_of_card_le (by simpa using hkV)).some
      let g : Fin k ↪ W := (Function.Embedding.nonempty_of_card_le (by simpa using hkW)).some
      let last : Fin k := ⟨k - 1, by omega⟩
      let B : Fin (k + 1) → Set (V ⊕ W) := fun i ↦
        if hi : i.1 < k - 1 then {Sum.inl (f ⟨i.1, by omega⟩), Sum.inr (g ⟨i.1, by omega⟩)}
        else if i.1 = k - 1 then {Sum.inl (f last)}
        else {Sum.inr (g last)}
      have hB_lt {i : Fin (k + 1)} (hi : i.1 < k - 1) :
          B i = {Sum.inl (f ⟨i.1, by omega⟩), Sum.inr (g ⟨i.1, by omega⟩)} := by
        dsimp [B]
        simp [hi]
      have hB_eq {i : Fin (k + 1)} (hi : i.1 = k - 1) : B i = {Sum.inl (f last)} := by
        dsimp [B]
        simp [hi]
      have hB_last {i : Fin (k + 1)} (hi : ¬ i.1 < k - 1) (hi' : i.1 ≠ k - 1) :
          B i = {Sum.inr (g last)} := by
        dsimp [B]
        simp [hi, hi']
      have hinl {i : Fin (k + 1)} {v : V} (hv : Sum.inl v ∈ B i) :
          ∃ hi : i.1 < k, v = f ⟨i.1, hi⟩ := by
        by_cases hi : i.1 < k - 1
        · rw [hB_lt hi, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
          rcases hv with h | h
          · exact ⟨by omega, Sum.inl.inj h⟩
          · exact absurd h (by simp)
        · by_cases hi' : i.1 = k - 1
          · rw [hB_eq hi', Set.mem_singleton_iff] at hv
            refine ⟨by omega, ?_⟩
            have heq : (⟨i.1, by omega⟩ : Fin k) = last := Fin.ext hi'
            rw [heq]
            exact Sum.inl.inj hv
          · rw [hB_last hi hi', Set.mem_singleton_iff] at hv
            exact absurd hv (by simp)
      have hinr {i : Fin (k + 1)} {w : W} (hw : Sum.inr w ∈ B i) :
          (∃ hi : i.1 < k - 1, w = g ⟨i.1, by omega⟩) ∨ (i.1 = k ∧ w = g last) := by
        by_cases hi : i.1 < k - 1
        · rw [hB_lt hi, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with h | h
          · exact absurd h (by simp)
          · exact Or.inl ⟨hi, Sum.inr.inj h⟩
        · by_cases hi' : i.1 = k - 1
          · rw [hB_eq hi', Set.mem_singleton_iff] at hw
            exact absurd hw (by simp)
          · rw [hB_last hi hi', Set.mem_singleton_iff] at hw
            exact Or.inr ⟨by omega, Sum.inr.inj hw⟩
      have hK_minor : IsMinor (completeGraph (Fin (k + 1))) (completeBipartiteGraph V W) := by
        refine (isMinor_iff _ _).mpr ⟨B, ⟨?_, ?_, ?_, ?_⟩⟩
        · intro i
          by_cases hi : i.1 < k - 1
          · rw [hB_lt hi]; exact Set.insert_nonempty _ _
          · by_cases hi' : i.1 = k - 1
            · rw [hB_eq hi']; exact Set.singleton_nonempty _
            · rw [hB_last hi hi']; exact Set.singleton_nonempty _
        · intro i
          by_cases hi : i.1 < k - 1
          · rw [hB_lt hi, connected_iff]
            refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨Sum.inl (f ⟨i.1, by omega⟩), by simp⟩⟩⟩
            have hadj : ((completeBipartiteGraph V W).induce
                ({Sum.inl (f ⟨i.1, by omega⟩), Sum.inr (g ⟨i.1, by omega⟩)} :
                  Set (V ⊕ W))).Adj
                ⟨Sum.inl (f ⟨i.1, by omega⟩), by simp⟩
                ⟨Sum.inr (g ⟨i.1, by omega⟩), by simp⟩ := by
              simp [completeBipartiteGraph_adj]
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact .refl _
            · exact hadj.reachable
            · exact hadj.symm.reachable
            · exact .refl _
          · by_cases hi' : i.1 = k - 1
            · rw [hB_eq hi', connected_iff]
              exact ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ by
                simp only [Set.mem_singleton_iff] at hx hy; subst hx hy; exact .refl _,
                ⟨⟨Sum.inl (f last), rfl⟩⟩⟩
            · rw [hB_last hi hi', connected_iff]
              exact ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ by
                simp only [Set.mem_singleton_iff] at hx hy; subst hx hy; exact .refl _,
                ⟨⟨Sum.inr (g last), rfl⟩⟩⟩
        · intro i j hij
          rw [Set.disjoint_left]
          rintro (v | w) hzi hzj
          · obtain ⟨hi, rfl⟩ := hinl hzi
            obtain ⟨hj, hv⟩ := hinl hzj
            have hidx : (⟨i.1, hi⟩ : Fin k) = ⟨j.1, hj⟩ := f.injective hv
            exact hij (Fin.ext (congrArg (Fin.val : Fin k → ℕ) hidx))
          · rcases hinr hzi with ⟨hi, rfl⟩ | ⟨hi, rfl⟩ <;>
              rcases hinr hzj with ⟨hj, hw⟩ | ⟨hj, hw⟩
            · have hidx : (⟨i.1, by omega⟩ : Fin k) = ⟨j.1, by omega⟩ := g.injective hw
              exact hij (Fin.ext (congrArg (Fin.val : Fin k → ℕ) hidx))
            · have hidx : (⟨i.1, by omega⟩ : Fin k) = last := g.injective hw
              have hval := congrArg Fin.val hidx
              dsimp only [last] at hval
              omega
            · have hidx : last = ⟨j.1, by omega⟩ := g.injective hw
              have hval := congrArg Fin.val hidx
              dsimp only [last] at hval
              omega
            · exact hij (Fin.ext (hi.trans hj.symm))
        · intro i j hij
          by_cases hi : i.1 < k - 1 <;> by_cases hj : j.1 < k - 1
          · refine ⟨Sum.inl (f ⟨i.1, by omega⟩), by rw [hB_lt hi]; exact Set.mem_insert _ _,
              Sum.inr (g ⟨j.1, by omega⟩), by rw [hB_lt hj]; simp,
              by simp [completeBipartiteGraph_adj]⟩
          · by_cases hj' : j.1 = k - 1
            · refine ⟨Sum.inr (g ⟨i.1, by omega⟩), by rw [hB_lt hi]; simp, Sum.inl (f last),
                by rw [hB_eq hj']; exact Set.mem_singleton _,
                by simp [completeBipartiteGraph_adj]⟩
            · refine ⟨Sum.inl (f ⟨i.1, by omega⟩), by rw [hB_lt hi]; exact Set.mem_insert _ _,
                Sum.inr (g last), by rw [hB_last hj hj']; exact Set.mem_singleton _,
                by simp [completeBipartiteGraph_adj]⟩
          · by_cases hi' : i.1 = k - 1
            · refine ⟨Sum.inl (f last), by rw [hB_eq hi']; exact Set.mem_singleton _,
                Sum.inr (g ⟨j.1, by omega⟩), by rw [hB_lt hj]; simp,
                by simp [completeBipartiteGraph_adj]⟩
            · refine ⟨Sum.inr (g last), by rw [hB_last hi hi']; exact Set.mem_singleton _,
                Sum.inl (f ⟨j.1, by omega⟩), by rw [hB_lt hj]; exact Set.mem_insert _ _,
                by simp [completeBipartiteGraph_adj]⟩
          · by_cases hi' : i.1 = k - 1 <;> by_cases hj' : j.1 = k - 1
            · exact absurd (Fin.ext (hi'.trans hj'.symm)) hij
            · refine ⟨Sum.inl (f last), by rw [hB_eq hi']; exact Set.mem_singleton _,
                Sum.inr (g last), by rw [hB_last hj hj']; exact Set.mem_singleton _,
                by simp [completeBipartiteGraph_adj]⟩
            · refine ⟨Sum.inr (g last), by rw [hB_last hi hi']; exact Set.mem_singleton _,
                Sum.inl (f last), by rw [hB_eq hj']; exact Set.mem_singleton _,
                by simp [completeBipartiteGraph_adj]⟩
            · exact absurd (Fin.ext (by omega)) hij
      have htw := hK_minor.treewidth_le
      rwa [treewidth_completeGraph_fin, Nat.add_sub_cancel] at htw

/-- Exact treewidth of the finite complete bipartite graph `K_{m, n}`. -/
@[simp]
theorem treewidth_completeBipartiteGraph_fin (m n : ℕ) :
    (completeBipartiteGraph (Fin m) (Fin n)).treewidth = min m n := by
  simpa [Nat.card_eq_fintype_card] using
    treewidth_completeBipartiteGraph (V := Fin m) (W := Fin n)

end PartialTTreesAndOperations

/-! ### 4. Nontrivial Witnesses -/

section Witnesses

/-- Nontrivial witness: `K_3` (`completeGraph (Fin 3)`) is a $2$-tree. -/
theorem isTTree_completeGraph_fin_three :
    IsTTree 2 (completeGraph (Fin 3)) := by
  have hcl : (⊤ : SimpleGraph (Fin 2)).IsNClique 2 Finset.univ :=
    ⟨fun _ _ _ _ h ↦ h, by simp⟩
  let e : Option (Fin 2) ≃ Fin 3 :=
    { toFun := fun
        | none => 2
        | some i => i.castSucc
      invFun := fun i ↦ if hi : i.1 < 2 then some ⟨i.1, hi⟩ else none
      left_inv := fun
        | none => by simp
        | some i => by simp [i.isLt]
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let iso : attachCliqueGraph (⊤ : SimpleGraph (Fin 2))
      ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) ≃g completeGraph (Fin 3) :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        rcases a with _ | a <;> rcases b with _ | b
        · simp [e]
        · refine ⟨fun _ ↦ Finset.mem_univ b, fun _ h ↦ ?_⟩
          fin_cases b <;> simp [e] at h
        · refine ⟨fun _ ↦ Finset.mem_univ a, fun _ h ↦ ?_⟩
          fin_cases a <;> simp [e] at h
        · simp [e, Fin.castSucc_inj] }
  exact (IsTTree.attach (isTTree_top_fin 2) hcl).comp_iso iso

/-- Nontrivial witness: the $4$-cycle `cycleGraph 4` is a partial $2$-tree, hence a spanning
subgraph of a chordal $2$-tree, but not itself a $2$-tree. -/
theorem isPartialTTree_cycleGraph_four :
    (cycleGraph 4).IsPartialTTree 2 := by
  simp [treewidth_cycleGraph_four]

/-- Nontrivial negative witness: `cycleGraph 4` is not chordal and therefore not a $2$-tree. -/
theorem not_isTTree_cycleGraph_four :
    ¬ IsTTree 2 (cycleGraph 4) :=
  fun h ↦ (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp h.isChordal 4 le_rfl).false
    SimpleGraph.Embedding.refl

/-- Nontrivial separation witness: `cycleGraph 4` is a partial $2$-tree (with treewidth `2`),
whereas `completeGraph (Fin 4)` is not a partial $2$-tree and `cycleGraph 4` is not a $2$-tree. -/
theorem exists_nontrivial_isPartialTTree_and_not :
    (cycleGraph 4).IsPartialTTree 2 ∧ ¬ IsTTree 2 (cycleGraph 4) ∧
      ¬ (completeGraph (Fin 4)).IsPartialTTree 2 := by
  refine ⟨isPartialTTree_cycleGraph_four, not_isTTree_cycleGraph_four, ?_⟩
  simp [treewidth_completeGraph_fin]

end Witnesses

end SimpleGraph
