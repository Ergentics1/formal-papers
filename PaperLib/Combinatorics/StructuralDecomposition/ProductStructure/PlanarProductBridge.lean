module

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.GrundyDomination.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarMap
public import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.StructuralDecomposition.KuratowskiSeparators
import PaperLib.Combinatorics.StructuralDecomposition.NearTriangulation
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import PaperLib.Combinatorics.StructuralDecomposition.PlanarTwoSum
import PaperLib.Combinatorics.StructuralDecomposition.ProductStructure.HPartition
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Max

/-!
# Bridge Infrastructure for Planar Graph Product Structure Proofs

This module provides the triangulation reduction and coherent bag-tree engine for the planar
graph product structure theorems:

1. **Triangulation reduction (`exists_triangulated_planarMap_of_isWagnerPlanar`)** and the
   small-graph base case (`exists_strongProd_of_card_le_three` for `Nat.card V ≤ 3`).
2. **Coherent bag-tree engine (`BagTree`, `BagTree.exists_treeDecomp`,
   `exists_strongProd_of_bagTree`)**: converts any coherent, width-`≤ tw`, layered-width-`≤ c`
   bag tree covering a triangulation `T ≥ G` directly into a finite graph `H` of treewidth at
   most `tw` and a strong-product containment into `H ⊠ pathGraph n` (for `c = 1`) or
   `(H ⊠ pathGraph n) ⊠ completeGraph (Fin c)`.
-/

public section

namespace PaperLib.ProductStructure

open SimpleGraph Equiv Equiv.Perm
open PaperLib.GrundyDomination (strongProd_adj)

universe u

/-! ### 1. Triangulation Reduction and Small-Graph Base Case -/

section TriangulationReduction

private lemma ncard_range_le {α β : Type*} [Finite α] (f : α → β) :
    (Set.range f).ncard ≤ Nat.card α := by
  rw [← Set.image_univ]
  exact (Set.ncard_image_le (Set.toFinite Set.univ)).trans (by rw [Set.ncard_univ])

private lemma pow_mod_of_pow_eq {α : Type*} (σ : Perm α) {m : ℕ} {x : α}
    (hper : (σ ^ m) x = x) (k : ℕ) : (σ ^ (k % m)) x = (σ ^ k) x := by
  have hmul : ∀ q : ℕ, (σ ^ (m * q)) x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, pow_add, Perm.mul_apply, hper, ih]
  have hdiv : k % m + m * (k / m) = k := by rw [Nat.add_comm]; exact Nat.div_add_mod k m
  conv_rhs => rw [← hdiv, pow_add, Perm.mul_apply, hmul (k / m)]

private lemma sameFace_not_symm_of_twoConnected {V : Type*} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d : G.Dart) :
    ¬ M.SameFace d d.symm := by
  intro hsf
  obtain ⟨m, hm3, _, _, hc_inj, _, hsame⟩ := M.exists_faceCycle_enum h2 d
  obtain ⟨⟨j, hj⟩, hj_eq⟩ := (hsame d.symm).mp hsf
  have hj1 : (⟨j, hj⟩ : Fin m) = ⟨1, by omega⟩ := hc_inj (by
    change ((M.facePerm ^ j) d).fst = (M.facePerm d).fst
    rw [hj_eq, M.facePerm_fst]; rfl)
  have hj_val : j = 1 := congrArg Fin.val hj1
  subst hj_val
  have hfp : M.facePerm d = d.symm := by simpa using hj_eq
  have h2_eq : (⟨2, by omega⟩ : Fin m) = ⟨0, by omega⟩ := hc_inj (by
    change ((M.facePerm ^ 2) d).fst = ((M.facePerm ^ 0) d).fst
    rw [pow_two, Perm.mul_apply, hfp, M.facePerm_fst]; simp)
  have : (2 : ℕ) = 0 := congrArg Fin.val h2_eq
  omega

/-- Every finite Wagner-planar simple graph on at least `4` vertices embeds as a spanning subgraph
of a 2-connected plane triangulation `(T, MT)` where every face has length `3`. -/
theorem exists_triangulated_planarMap_of_isWagnerPlanar {V : Type u} [Finite V]
    {G : SimpleGraph V} (hW : G.IsWagnerPlanar) (h4 : 4 ≤ Nat.card V) :
    ∃ (T : SimpleGraph V) (MT : PlanarMap T),
      G ≤ T ∧ T.IsVertexConnected 2 ∧ ∀ d : T.Dart, (MT.facePerm ^ 3) d = d := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨M₀, hGM₀, hM₀K, hM₀max⟩ :=
    exists_maximal_isKuratowskiPlanar hW.isKuratowskiPlanar
  have h2M₀ : M₀.IsVertexConnected 2 :=
    isVertexConnected_two_of_maximal_isKuratowskiPlanar hM₀K h4 hM₀max
  obtain ⟨H, hM₀H, _, h2H, ⟨MH⟩⟩ :=
    exists_planarMap_supergraph_of_isWagnerPlanar_twoConnected h2M₀ hM₀K.isWagnerPlanar
  obtain ⟨v₀⟩ := (h2H.connected (by decide)).nonempty
  have hdeg₀ : 2 ≤ H.degree v₀ := h2H.two_le_degree_of_two v₀
  obtain ⟨w₀, hw₀⟩ := (H.degree_pos_iff_exists_adj v₀).mp (by omega)
  let d₀ : H.Dart := ⟨(v₀, w₀), hw₀⟩
  obtain ⟨H₁, M₁, d₁, hHH₁, h2₁, _, _, _, htri₁⟩ :=
    exists_nearTriangulation h2H MH d₀
  have hnot_sf₁ : ¬ M₁.SameFace d₁.symm d₁ := fun h ↦
    sameFace_not_symm_of_twoConnected h2₁ M₁ d₁ h.symm
  have hper_symm₁ : (M₁.facePerm ^ 3) d₁.symm = d₁.symm := htri₁ d₁.symm hnot_sf₁
  have houter_card₁ : ({v : V | onOuter M₁ d₁.symm v}).ncard ≤ 3 := by
    have hsub : {v : V | onOuter M₁ d₁.symm v} ⊆
        Set.range (fun i : Fin 3 ↦ ((M₁.facePerm ^ i.1) d₁.symm).fst) := by
      intro v ⟨d, hsf, hfst⟩
      obtain ⟨k, hk⟩ := hsf.exists_nat_pow_eq
      refine ⟨⟨k % 3, Nat.mod_lt k (by omega)⟩, ?_⟩
      change ((M₁.facePerm ^ (k % 3)) d₁.symm).fst = v
      rw [pow_mod_of_pow_eq M₁.facePerm hper_symm₁ k, hk, hfst]
    calc ({v : V | onOuter M₁ d₁.symm v}).ncard
        ≤ (Set.range (fun i : Fin 3 ↦ ((M₁.facePerm ^ i.1) d₁.symm).fst)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ Nat.card (Fin 3) := ncard_range_le _
      _ = 3 := by simp
  obtain ⟨T, MT, d₂, hH₁T, h2T, _, _, houter₂, htri₂⟩ :=
    exists_nearTriangulation h2₁ M₁ d₁.symm
  refine ⟨T, MT, ((hGM₀.trans hM₀H).trans hHH₁).trans hH₁T, h2T, fun d ↦ ?_⟩
  by_cases hsf : MT.SameFace d d₂
  · obtain ⟨m, hm3, hper, _, hc_inj, _, _⟩ := MT.exists_faceCycle_enum h2T d₂
    have hm_le : m ≤ 3 := by
      let f : Fin m → V := fun i ↦ ((MT.facePerm ^ i.1) d₂).fst
      have hsub : Set.range f ⊆ {v : V | onOuter M₁ d₁.symm v} := by
        rintro _ ⟨i, rfl⟩
        exact (houter₂ _).mp ⟨(MT.facePerm ^ i.1) d₂, ⟨(i.1 : ℤ), by simp⟩, rfl⟩
      have hcard_range : (Set.range f).ncard = m := by
        rw [Set.ncard_range_of_injective hc_inj]; simp
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      omega
    have hm_eq : m = 3 := by omega
    subst hm_eq
    obtain ⟨k, hk⟩ := hsf.symm.exists_nat_pow_eq
    rw [← hk, ← Perm.mul_apply, ← pow_add, Nat.add_comm, pow_add, Perm.mul_apply, hper]
  · exact htri₂ d hsf

/-- Small-graph base case: any finite graph on at most `3` vertices has treewidth at most `2` and
embeds into `G ⊠ pathGraph 1` and `(G ⊠ pathGraph 1) ⊠ completeGraph (Fin c)` for `1 ≤ c`. -/
theorem exists_strongProd_of_card_le_three {V : Type u} [Finite V] {G : SimpleGraph V}
    (h3 : Nat.card V ≤ 3) {tw c : ℕ} (htw : 2 ≤ tw) (hc : 1 ≤ c) :
    ∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W) (n : ℕ),
      1 ≤ n ∧ H.treewidth ≤ tw ∧ (G ⊑ H ⊠ pathGraph n) ∧
        (G ⊑ (H ⊠ pathGraph n) ⊠ completeGraph (Fin c)) := by
  refine ⟨V, inferInstance, G, 1, le_rfl,
    (G.treewidth_le_natCard_sub_one).trans (by omega), ?_, ?_⟩
  · refine ⟨Copy.mk ⟨fun v ↦ (v, (0 : Fin 1)), fun {u v} hadj ↦ ?_⟩ fun _ _ h ↦
      congrArg Prod.fst h⟩
    exact strongProd_adj.mpr ⟨fun h ↦ G.ne_of_adj hadj (congrArg Prod.fst h),
      Or.inr hadj, Or.inl rfl⟩
  · refine ⟨Copy.mk ⟨fun v ↦ ((v, (0 : Fin 1)), (⟨0, hc⟩ : Fin c)),
      fun {u v} hadj ↦ ?_⟩ fun _ _ h ↦ congrArg (fun p ↦ p.1.1) h⟩
    refine strongProd_adj.mpr ⟨fun h ↦ G.ne_of_adj hadj (congrArg (fun p ↦ p.1.1) h),
      Or.inr (strongProd_adj.mpr ⟨fun h ↦ G.ne_of_adj hadj (congrArg Prod.fst h),
        Or.inr hadj, Or.inl rfl⟩), Or.inl rfl⟩

end TriangulationReduction

/-! ### 2. Coherent Bag-Tree Engine and Product-Structure Extraction -/

section BagTreeEngine

/-- A finite rooted tree whose nodes carry finite bags of elements of `α`. -/
inductive BagTree (α : Type u) : Type u
  | node (bag : Finset α) (children : List (BagTree α))

namespace BagTree

variable {α : Type u}

/-- The bag stored at the root of `τ`. -/
def rootBag : BagTree α → Finset α
  | .node S _ => S

@[simp]
theorem rootBag_node (S : Finset α) (cs : List (BagTree α)) :
    (BagTree.node S cs).rootBag = S := by rfl

/-- `τ.mem x` holds iff `x` appears in the bag of some node of `τ`. -/
def mem (x : α) : BagTree α → Prop
  | .node S cs => x ∈ S ∨ ∃ (c : BagTree α), ∃ (_ : c ∈ cs), c.mem x
termination_by τ => sizeOf τ
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_›
  simp only [BagTree.node.sizeOf_spec]
  omega

theorem mem_node (x : α) (S : Finset α) (cs : List (BagTree α)) :
    (BagTree.node S cs).mem x ↔ x ∈ S ∨ ∃ c ∈ cs, c.mem x := by
  rw [mem]; simp only [exists_prop]

/-- Every node bag in `τ` has cardinality at most `tw + 1`. -/
def HasWidthLe (tw : ℕ) : BagTree α → Prop
  | .node S cs => S.card ≤ tw + 1 ∧ ∀ c ∈ cs, c.HasWidthLe tw
termination_by τ => sizeOf τ
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_›
  simp only [BagTree.node.sizeOf_spec]
  omega

theorem hasWidthLe_node (tw : ℕ) (S : Finset α) (cs : List (BagTree α)) :
    (BagTree.node S cs).HasWidthLe tw ↔
      S.card ≤ tw + 1 ∧ ∀ c ∈ cs, c.HasWidthLe tw := by
  rw [HasWidthLe]

/-- Some node bag of `τ` contains both `x` and `y`. -/
def CoversPair (x y : α) : BagTree α → Prop
  | .node S cs => (x ∈ S ∧ y ∈ S) ∨ ∃ (c : BagTree α), ∃ (_ : c ∈ cs), c.CoversPair x y
termination_by τ => sizeOf τ
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_›
  simp only [BagTree.node.sizeOf_spec]
  omega

theorem coversPair_node (x y : α) (S : Finset α) (cs : List (BagTree α)) :
    (BagTree.node S cs).CoversPair x y ↔
      (x ∈ S ∧ y ∈ S) ∨ ∃ c ∈ cs, c.CoversPair x y := by
  rw [CoversPair]; simp only [exists_prop]

theorem CoversPair.symm {x y : α} : ∀ {τ : BagTree α}, τ.CoversPair x y → τ.CoversPair y x
  | .node S cs, h => by
    rw [coversPair_node] at h ⊢
    rcases h with ⟨hx, hy⟩ | ⟨c, hc, hcov⟩
    · exact Or.inl ⟨hy, hx⟩
    · exact Or.inr ⟨c, hc, hcov.symm⟩
termination_by τ => sizeOf τ
decreasing_by
  have := List.sizeOf_lt_of_mem hc
  simp only [BagTree.node.sizeOf_spec]
  omega

/-- Running-intersection coherence for a `BagTree`: every element shared between a child subtree
and the root bag lies in the child's root bag, and every element shared between two distinct
sibling subtrees lies in the parent's root bag. -/
def IsCoherent : BagTree α → Prop
  | .node S cs =>
      (∀ c ∈ cs, c.IsCoherent) ∧
      (∀ c ∈ cs, ∀ x, c.mem x → x ∈ S → x ∈ c.rootBag) ∧
      (∀ (i j : ℕ) (hi : i < cs.length) (hj : j < cs.length),
        i ≠ j → ∀ x, cs[i].mem x → cs[j].mem x → x ∈ S)
termination_by τ => sizeOf τ
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_›
  simp only [BagTree.node.sizeOf_spec]
  omega

theorem isCoherent_node (S : Finset α) (cs : List (BagTree α)) :
    (BagTree.node S cs).IsCoherent ↔
      (∀ c ∈ cs, c.IsCoherent) ∧
      (∀ c ∈ cs, ∀ x, c.mem x → x ∈ S → x ∈ c.rootBag) ∧
      (∀ (i j : ℕ) (hi : i < cs.length) (hj : j < cs.length),
        i ≠ j → ∀ x, cs[i].mem x → cs[j].mem x → x ∈ S) := by
  rw [IsCoherent]

theorem mem_of_mem_rootBag : ∀ {τ : BagTree α} {x : α}, x ∈ τ.rootBag → τ.mem x
  | .node _ _, _, hx => (mem_node _ _ _).mpr (Or.inl hx)

/-- Adjacency of the disjoint union of two trees joined by a single bridge `inl r₁ ~ inr r₂`. -/
private def glueAdj {I₁ I₂ : Type u} (T₁ : SimpleGraph I₁) (T₂ : SimpleGraph I₂)
    (r₁ : I₁) (r₂ : I₂) : I₁ ⊕ I₂ → I₁ ⊕ I₂ → Prop
  | .inl a, .inl b => T₁.Adj a b
  | .inr a, .inr b => T₂.Adj a b
  | .inl a, .inr b => a = r₁ ∧ b = r₂
  | .inr a, .inl b => a = r₂ ∧ b = r₁

private def glueTree {I₁ I₂ : Type u} (T₁ : SimpleGraph I₁) (T₂ : SimpleGraph I₂)
    (r₁ : I₁) (r₂ : I₂) : SimpleGraph (I₁ ⊕ I₂) where
  Adj := glueAdj T₁ T₂ r₁ r₂
  symm := ⟨by
    rintro (a | a) (b | b) h
    · exact T₁.symm.symm _ _ h
    · exact ⟨h.2, h.1⟩
    · exact ⟨h.2, h.1⟩
    · exact T₂.symm.symm _ _ h⟩
  loopless := ⟨by
    rintro (a | a) h
    · exact T₁.loopless.irrefl a h
    · exact T₂.loopless.irrefl a h⟩

private lemma glueTree_walk_inl_to_inr_uses_bridge {I₁ I₂ : Type u}
    {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂} {r₁ : I₁} {r₂ : I₂} :
    ∀ {a : I₁} {b : I₂} (p : (glueTree T₁ T₂ r₁ r₂).Walk (Sum.inl a) (Sum.inr b)),
      s(Sum.inl r₁, Sum.inr r₂) ∈ p.edges := by
  intro a b p
  generalize hu : (Sum.inl a : I₁ ⊕ I₂) = u at p
  generalize hv : (Sum.inr b : I₁ ⊕ I₂) = v at p
  induction p generalizing a b with
  | nil => exact absurd (hu.trans hv.symm) (by simp)
  | @cons x y z hxy rest ih =>
    subst hu
    cases y with
    | inl y₁ =>
      exact List.mem_cons_of_mem _ (ih rfl hv)
    | inr y₂ =>
      obtain ⟨rfl, rfl⟩ := hxy
      exact List.mem_cons_self

private lemma glueTree_walk_inr_to_inl_uses_bridge {I₁ I₂ : Type u}
    {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂} {r₁ : I₁} {r₂ : I₂}
    {a : I₂} {b : I₁} (p : (glueTree T₁ T₂ r₁ r₂).Walk (Sum.inr a) (Sum.inl b)) :
    s(Sum.inl r₁, Sum.inr r₂) ∈ p.edges := by
  have h := glueTree_walk_inl_to_inr_uses_bridge p.reverse
  rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at h
  exact h

private lemma glueTree_walk_no_bridge_inl {I₁ I₂ : Type u}
    {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂} {r₁ : I₁} {r₂ : I₂}
    {a : I₁} (p : (glueTree T₁ T₂ r₁ r₂).Walk (Sum.inl a) (Sum.inl a))
    (hnb : s(Sum.inl r₁, Sum.inr r₂) ∉ p.edges) :
    ∃ q : T₁.Walk a a, q.IsCycle ↔ p.IsCycle := by
  have hlift : ∀ {x y : I₁ ⊕ I₂} (w : (glueTree T₁ T₂ r₁ r₂).Walk x y)
      {u v : I₁} (hx : x = Sum.inl u) (hy : y = Sum.inl v),
      s(Sum.inl r₁, Sum.inr r₂) ∉ w.edges →
      ∃ q : T₁.Walk u v, q.map ⟨Sum.inl, fun h ↦ h⟩ = w.copy hx hy := by
    intro x y w
    induction w with
    | nil =>
      intro u v hx hy _
      subst hx
      have huv : u = v := Sum.inl.inj hy
      subst huv; exact ⟨.nil, rfl⟩
    | @cons x₁ y₁ z₁ hxy rest ih =>
      intro u v hx hy hnw
      subst hx
      have hnw' : s(Sum.inl r₁, Sum.inr r₂) ∉ rest.edges :=
        fun hm ↦ hnw (List.mem_cons_of_mem _ hm)
      cases y₁ with
      | inl y' =>
        obtain ⟨q, hq⟩ := ih rfl hy hnw'
        subst hy
        rw [Walk.copy_rfl_rfl] at hq
        have hxy' : T₁.Adj u y' := hxy
        refine ⟨Walk.cons hxy' q, ?_⟩
        rw [Walk.copy_rfl_rfl, Walk.map_cons, hq]
      | inr y' =>
        obtain ⟨rfl, rfl⟩ := hxy
        exact (hnw List.mem_cons_self).elim
  obtain ⟨q, hq⟩ := hlift p rfl rfl hnb
  refine ⟨q, ?_⟩
  rw [Walk.copy_rfl_rfl] at hq
  rw [← hq]
  exact (Walk.isCycle_map_iff_of_injective
    (f := ⟨Sum.inl, fun h ↦ h⟩) Sum.inl_injective).symm

private lemma glueTree_walk_no_bridge_inr {I₁ I₂ : Type u}
    {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂} {r₁ : I₁} {r₂ : I₂}
    {a : I₂} (p : (glueTree T₁ T₂ r₁ r₂).Walk (Sum.inr a) (Sum.inr a))
    (hnb : s(Sum.inl r₁, Sum.inr r₂) ∉ p.edges) :
    ∃ q : T₂.Walk a a, q.IsCycle ↔ p.IsCycle := by
  have hlift : ∀ {x y : I₁ ⊕ I₂} (w : (glueTree T₁ T₂ r₁ r₂).Walk x y)
      {u v : I₂} (hx : x = Sum.inr u) (hy : y = Sum.inr v),
      s(Sum.inl r₁, Sum.inr r₂) ∉ w.edges →
      ∃ q : T₂.Walk u v, q.map ⟨Sum.inr, fun h ↦ h⟩ = w.copy hx hy := by
    intro x y w
    induction w with
    | nil =>
      intro u v hx hy _
      subst hx
      have huv : u = v := Sum.inr.inj hy
      subst huv; exact ⟨.nil, rfl⟩
    | @cons x₁ y₁ z₁ hxy rest ih =>
      intro u v hx hy hnw
      subst hx
      have hnw' : s(Sum.inl r₁, Sum.inr r₂) ∉ rest.edges :=
        fun hm ↦ hnw (List.mem_cons_of_mem _ hm)
      cases y₁ with
      | inr y' =>
        obtain ⟨q, hq⟩ := ih rfl hy hnw'
        subst hy
        rw [Walk.copy_rfl_rfl] at hq
        have hxy' : T₂.Adj u y' := hxy
        refine ⟨Walk.cons hxy' q, ?_⟩
        rw [Walk.copy_rfl_rfl, Walk.map_cons, hq]
      | inl y' =>
        obtain ⟨rfl, rfl⟩ := hxy
        exact (hnw (by rw [Sym2.eq_swap]; exact List.mem_cons_self)).elim
  obtain ⟨q, hq⟩ := hlift p rfl rfl hnb
  refine ⟨q, ?_⟩
  rw [Walk.copy_rfl_rfl] at hq
  rw [← hq]
  exact (Walk.isCycle_map_iff_of_injective
    (f := ⟨Sum.inr, fun h ↦ h⟩) Sum.inr_injective).symm

private lemma glueTree_isTree {I₁ I₂ : Type u}
    {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (r₁ : I₁) (r₂ : I₂) : (glueTree T₁ T₂ r₁ r₂).IsTree := by
  have hconn : (glueTree T₁ T₂ r₁ r₂).Connected := by
    have _ : Nonempty (I₁ ⊕ I₂) := ⟨Sum.inl r₁⟩
    refine ⟨fun u v ↦ ?_⟩
    have hto₁ : ∀ a : I₁,
        (glueTree T₁ T₂ r₁ r₂).Reachable (Sum.inl a) (Sum.inl r₁) := by
      intro a
      obtain ⟨p⟩ := hT₁.1 a r₁
      exact ⟨p.map ⟨Sum.inl, fun h ↦ h⟩⟩
    have hto₂ : ∀ b : I₂,
        (glueTree T₁ T₂ r₁ r₂).Reachable (Sum.inr b) (Sum.inr r₂) := by
      intro b
      obtain ⟨p⟩ := hT₂.1 b r₂
      exact ⟨p.map ⟨Sum.inr, fun h ↦ h⟩⟩
    have hbr : (glueTree T₁ T₂ r₁ r₂).Reachable (Sum.inl r₁) (Sum.inr r₂) :=
      Adj.reachable ⟨rfl, rfl⟩
    cases u with
    | inl a =>
      cases v with
      | inl b => exact (hto₁ a).trans (hto₁ b).symm
      | inr b => exact (hto₁ a).trans (hbr.trans (hto₂ b).symm)
    | inr a =>
      cases v with
      | inl b => exact (hto₂ a).trans (hbr.symm.trans (hto₁ b).symm)
      | inr b => exact (hto₂ a).trans (hto₂ b).symm
  refine ⟨hconn, fun u p hp ↦ ?_⟩
  by_cases hbr : s(Sum.inl r₁, Sum.inr r₂) ∈ p.edges
  · -- A cycle uses each edge once, yet returning across the bridge requires crossing twice.
    have hrot_aux : ∀ {v : I₁ ⊕ I₂} (c : (glueTree T₁ T₂ r₁ r₂).Walk v v),
        c.IsCycle → s(Sum.inl r₁, Sum.inr r₂) ∈ c.edges → False := by
      intro v c hc hmem
      have hsplit : ∀ {w₁ w₂ : I₁ ⊕ I₂}
          (w : (glueTree T₁ T₂ r₁ r₂).Walk w₁ w₂),
          s(Sum.inl r₁, Sum.inr r₂) ∈ w.edges → w.edges.Nodup →
          (∃ (p₁ : (glueTree T₁ T₂ r₁ r₂).Walk w₁ (Sum.inl r₁))
             (p₂ : (glueTree T₁ T₂ r₁ r₂).Walk (Sum.inr r₂) w₂),
             s(Sum.inl r₁, Sum.inr r₂) ∉ p₁.edges ∧
             s(Sum.inl r₁, Sum.inr r₂) ∉ p₂.edges) ∨
          (∃ (p₁ : (glueTree T₁ T₂ r₁ r₂).Walk w₁ (Sum.inr r₂))
             (p₂ : (glueTree T₁ T₂ r₁ r₂).Walk (Sum.inl r₁) w₂),
             s(Sum.inl r₁, Sum.inr r₂) ∉ p₁.edges ∧
             s(Sum.inl r₁, Sum.inr r₂) ∉ p₂.edges) := by
        intro w₁ w₂ w hwm hwnod
        induction w with
        | nil => simp at hwm
        | @cons a b d hab rest ih =>
          rw [Walk.edges_cons, List.nodup_cons] at hwnod
          rw [Walk.edges_cons, List.mem_cons] at hwm
          rcases hwm with he | hmr
          · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨.nil, rest, by simp, hwnod.1⟩
            · exact Or.inr ⟨.nil, rest, by simp, by
                rw [Sym2.eq_swap]; exact hwnod.1⟩
          · have hne : s(Sum.inl r₁, Sum.inr r₂) ≠ s(a, b) := fun h ↦ hwnod.1 (h ▸ hmr)
            rcases ih hmr hwnod.2 with ⟨p₁, p₂, h1, h2⟩ | ⟨p₁, p₂, h1, h2⟩
            · exact Or.inl ⟨Walk.cons hab p₁, p₂, by simp [hne, h1], h2⟩
            · exact Or.inr ⟨Walk.cons hab p₁, p₂, by simp [hne, h1], h2⟩
      rcases hsplit c hmem hc.edges_nodup with ⟨p₁, p₂, h1, h2⟩ | ⟨p₁, p₂, h1, h2⟩
      · let hcat := p₂.append p₁
        have hmem' : s(Sum.inl r₁, Sum.inr r₂) ∈ hcat.edges :=
          glueTree_walk_inr_to_inl_uses_bridge hcat
        rw [Walk.edges_append, List.mem_append] at hmem'
        exact hmem'.elim h2 h1
      · let hcat := p₂.append p₁
        have hmem' : s(Sum.inl r₁, Sum.inr r₂) ∈ hcat.edges :=
          glueTree_walk_inl_to_inr_uses_bridge hcat
        rw [Walk.edges_append, List.mem_append] at hmem'
        exact hmem'.elim h2 h1
    exact hrot_aux p hp hbr
  · cases u with
    | inl a =>
      obtain ⟨q, hq⟩ := glueTree_walk_no_bridge_inl p hbr
      exact hT₁.isAcyclic q (hq.mpr hp)
    | inr a =>
      obtain ⟨q, hq⟩ := glueTree_walk_no_bridge_inr p hbr
      exact hT₂.isAcyclic q (hq.mpr hp)

/-- Gluing a child tree decomposition `(I₂, T₂, X₂, r₂)` onto `(I₁, T₁, X₁, r₁)` via a
bridge edge `inl r₁ ~ inr r₂` preserves `IsTree` and preconnectedness of every vertex fiber
whenever every shared element lies in both root bags `X₁ r₁` and `X₂ r₂`. -/
private lemma glue_preconnected_fiber {I₁ I₂ : Type u}
    {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂}
    {X₁ : I₁ → Set α} {X₂ : I₂ → Set α}
    {r₁ : I₁} {r₂ : I₂}
    (hfib₁ : ∀ x, (T₁.induce {t | x ∈ X₁ t}).Preconnected)
    (hfib₂ : ∀ x, (T₂.induce {t | x ∈ X₂ t}).Preconnected)
    (hshared : ∀ x, (∃ t₁, x ∈ X₁ t₁) → (∃ t₂, x ∈ X₂ t₂) →
      x ∈ X₁ r₁ ∧ x ∈ X₂ r₂) :
    ∀ x, ((glueTree T₁ T₂ r₁ r₂).induce
      {t | x ∈ Sum.elim X₁ X₂ t}).Preconnected := by
  intro x ⟨u, hu⟩ ⟨v, hv⟩
  have hlift₁ : ∀ a b : {t : I₁ | x ∈ X₁ t},
      ((glueTree T₁ T₂ r₁ r₂).induce {t | x ∈ Sum.elim X₁ X₂ t}).Reachable
        ⟨Sum.inl a.1, a.2⟩ ⟨Sum.inl b.1, b.2⟩ := by
    intro a b
    obtain ⟨p⟩ := hfib₁ x a b
    let φ : T₁.induce {t | x ∈ X₁ t} →g
        (glueTree T₁ T₂ r₁ r₂).induce {t | x ∈ Sum.elim X₁ X₂ t} :=
      ⟨fun z ↦ ⟨Sum.inl z.1, z.2⟩, fun h ↦ h⟩
    exact ⟨p.map φ⟩
  have hlift₂ : ∀ a b : {t : I₂ | x ∈ X₂ t},
      ((glueTree T₁ T₂ r₁ r₂).induce {t | x ∈ Sum.elim X₁ X₂ t}).Reachable
        ⟨Sum.inr a.1, a.2⟩ ⟨Sum.inr b.1, b.2⟩ := by
    intro a b
    obtain ⟨p⟩ := hfib₂ x a b
    let φ : T₂.induce {t | x ∈ X₂ t} →g
        (glueTree T₁ T₂ r₁ r₂).induce {t | x ∈ Sum.elim X₁ X₂ t} :=
      ⟨fun z ↦ ⟨Sum.inr z.1, z.2⟩, fun h ↦ h⟩
    exact ⟨p.map φ⟩
  cases u with
  | inl a =>
    cases v with
    | inl b => exact hlift₁ ⟨a, hu⟩ ⟨b, hv⟩
    | inr b =>
      obtain ⟨hr₁, hr₂⟩ := hshared x ⟨a, hu⟩ ⟨b, hv⟩
      have hbr : ((glueTree T₁ T₂ r₁ r₂).induce {t | x ∈ Sum.elim X₁ X₂ t}).Reachable
          ⟨Sum.inl r₁, hr₁⟩ ⟨Sum.inr r₂, hr₂⟩ := Adj.reachable ⟨rfl, rfl⟩
      exact (hlift₁ ⟨a, hu⟩ ⟨r₁, hr₁⟩).trans
        (hbr.trans (hlift₂ ⟨r₂, hr₂⟩ ⟨b, hv⟩))
  | inr a =>
    cases v with
    | inl b =>
      obtain ⟨hr₁, hr₂⟩ := hshared x ⟨b, hv⟩ ⟨a, hu⟩
      have hbr : ((glueTree T₁ T₂ r₁ r₂).induce {t | x ∈ Sum.elim X₁ X₂ t}).Reachable
          ⟨Sum.inr r₂, hr₂⟩ ⟨Sum.inl r₁, hr₁⟩ := Adj.reachable ⟨rfl, rfl⟩
      exact (hlift₂ ⟨a, hu⟩ ⟨r₂, hr₂⟩).trans
        (hbr.trans (hlift₁ ⟨r₁, hr₁⟩ ⟨b, hv⟩))
    | inr b => exact hlift₂ ⟨a, hu⟩ ⟨b, hv⟩

/-- Every coherent width-`≤ tw` `BagTree α` realizes a finite tree `(I, Tr)` with bag map
`X : I → Set α` having root bag `τ.rootBag`, finite bags of size `≤ tw + 1`, exact support
`τ.mem`, pair coverage for `τ.CoversPair`, and preconnected vertex fibers. -/
theorem exists_treeDecomp : ∀ (τ : BagTree α) {tw : ℕ}, τ.IsCoherent → τ.HasWidthLe tw →
    ∃ (I : Type u) (_ : Finite I) (Tr : SimpleGraph I) (X : I → Set α) (r : I),
      Tr.IsTree ∧
      (∀ t : I, (X t).Finite ∧ (X t).ncard ≤ tw + 1) ∧
      X r = (τ.rootBag : Set α) ∧
      (∀ x : α, τ.mem x ↔ ∃ t : I, x ∈ X t) ∧
      (∀ x y : α, τ.CoversPair x y → ∃ t : I, x ∈ X t ∧ y ∈ X t) ∧
      (∀ x : α, (Tr.induce {t : I | x ∈ X t}).Preconnected)
  | .node S cs, tw, hcoh, hw => by
    rw [isCoherent_node] at hcoh
    rw [hasWidthLe_node] at hw
    -- Induct on the prefix of `cs` to attach children one by one to the root `S`.
    have hattach : ∀ (k : ℕ) (hk : k ≤ cs.length),
        ∃ (I : Type u) (_ : Finite I) (Tr : SimpleGraph I) (X : I → Set α) (r : I),
          Tr.IsTree ∧
          (∀ t : I, (X t).Finite ∧ (X t).ncard ≤ tw + 1) ∧
          X r = (S : Set α) ∧
          (∀ x : α,
            (x ∈ S ∨ ∃ i : ℕ, ∃ hi : i < k, cs[i].mem x) ↔ ∃ t : I, x ∈ X t) ∧
          (∀ x y : α,
            ((x ∈ S ∧ y ∈ S) ∨ ∃ i : ℕ, ∃ hi : i < k, cs[i].CoversPair x y) →
            ∃ t : I, x ∈ X t ∧ y ∈ X t) ∧
          (∀ x : α, (Tr.induce {t : I | x ∈ X t}).Preconnected) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨ULift.{u} PUnit, inferInstance, ⊥, fun _ ↦ (S : Set α),
          ULift.up PUnit.unit, IsTree.of_subsingleton,
          fun _ ↦ ⟨S.finite_toSet, by rw [Set.ncard_coe_finset]; exact hw.1⟩,
          rfl, ?_, ?_, fun _ ↦ Preconnected.of_subsingleton⟩
        · intro x
          constructor
          · rintro (hx | ⟨i, hi, _⟩)
            · exact ⟨ULift.up PUnit.unit, hx⟩
            · exact (Nat.not_lt_zero i hi).elim
          · rintro ⟨_, hx⟩; exact Or.inl hx
        · rintro x y (⟨hx, hy⟩ | ⟨i, hi, _⟩)
          · exact ⟨ULift.up PUnit.unit, hx, hy⟩
          · exact (Nat.not_lt_zero i hi).elim
      | succ k ih =>
        intro hk
        obtain ⟨I₁, hfin₁, T₁, X₁, r₁, hT₁, hsz₁, hr₁, hmem₁, hcov₁, hfib₁⟩ :=
          ih (by omega)
        have hc_mem : cs[k] ∈ cs := List.getElem_mem (by omega)
        obtain ⟨I₂, hfin₂, T₂, X₂, r₂, hT₂, hsz₂, hr₂, hmem₂, hcov₂, hfib₂⟩ :=
          exists_treeDecomp cs[k] (hcoh.1 _ hc_mem) (hw.2 _ hc_mem)
        have hshared : ∀ x, (∃ t₁, x ∈ X₁ t₁) → (∃ t₂, x ∈ X₂ t₂) →
            x ∈ X₁ r₁ ∧ x ∈ X₂ r₂ := by
          intro x hx₁ hx₂
          have hck : cs[k].mem x := (hmem₂ x).mpr hx₂
          have hxS : x ∈ S := by
            rcases (hmem₁ x).mpr hx₁ with hxS | ⟨i, hi, hci⟩
            · exact hxS
            · exact hcoh.2.2 i k (by omega) (by omega) (by omega) x hci hck
          exact ⟨hr₁.symm ▸ hxS, hr₂.symm ▸ hcoh.2.1 _ hc_mem x hck hxS⟩
        refine ⟨I₁ ⊕ I₂, inferInstance, glueTree T₁ T₂ r₁ r₂,
          Sum.elim X₁ X₂, Sum.inl r₁,
          glueTree_isTree hT₁ hT₂ r₁ r₂, ?_, hr₁, ?_, ?_,
          glue_preconnected_fiber hfib₁ hfib₂ hshared⟩
        · rintro (t₁ | t₂)
          · exact hsz₁ t₁
          · exact hsz₂ t₂
        · intro x
          constructor
          · rintro (hxS | ⟨i, hi, hci⟩)
            · obtain ⟨t₁, ht₁⟩ := (hmem₁ x).mp (Or.inl hxS)
              exact ⟨Sum.inl t₁, ht₁⟩
            · by_cases hik : i = k
              · subst hik
                obtain ⟨t₂, ht₂⟩ := (hmem₂ x).mp hci
                exact ⟨Sum.inr t₂, ht₂⟩
              · obtain ⟨t₁, ht₁⟩ := (hmem₁ x).mp (Or.inr ⟨i, by omega, hci⟩)
                exact ⟨Sum.inl t₁, ht₁⟩
          · rintro ⟨t₁ | t₂, ht⟩
            · rcases (hmem₁ x).mpr ⟨t₁, ht⟩ with hxS | ⟨i, hi, hci⟩
              · exact Or.inl hxS
              · exact Or.inr ⟨i, by omega, hci⟩
            · exact Or.inr ⟨k, Nat.lt_succ_self k, (hmem₂ x).mpr ⟨t₂, ht⟩⟩
        · rintro x y (⟨hx, hy⟩ | ⟨i, hi, hci⟩)
          · obtain ⟨t₁, ht₁x, ht₁y⟩ := hcov₁ x y (Or.inl ⟨hx, hy⟩)
            exact ⟨Sum.inl t₁, ht₁x, ht₁y⟩
          · by_cases hik : i = k
            · subst hik
              obtain ⟨t₂, ht₂x, ht₂y⟩ := hcov₂ x y hci
              exact ⟨Sum.inr t₂, ht₂x, ht₂y⟩
            · obtain ⟨t₁, ht₁x, ht₁y⟩ := hcov₁ x y (Or.inr ⟨i, by omega, hci⟩)
              exact ⟨Sum.inl t₁, ht₁x, ht₁y⟩
    obtain ⟨I, hfin, Tr, X, r, hTr, hsz, hr, hmem, hcov, hfib⟩ := hattach cs.length le_rfl
    refine ⟨I, hfin, Tr, X, r, hTr, hsz, hr, ?_, ?_, hfib⟩
    · intro x
      rw [mem_node, ← hmem x]
      constructor
      · rintro (hx | ⟨c, hc, hcx⟩)
        · exact Or.inl hx
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
          exact Or.inr ⟨i, hi, hcx⟩
      · rintro (hx | ⟨i, hi, hci⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨cs[i], List.getElem_mem hi, hci⟩
    · intro x y hxy
      rw [coversPair_node] at hxy
      apply hcov x y
      rcases hxy with ⟨hx, hy⟩ | ⟨c, hc, hcx⟩
      · exact Or.inl ⟨hx, hy⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        exact Or.inr ⟨i, hi, hcx⟩
termination_by τ => sizeOf τ
decreasing_by
  have h1 : sizeOf cs[k] < sizeOf cs := List.sizeOf_lt_of_mem hc_mem
  simp only [BagTree.node.sizeOf_spec]
  omega

end BagTree

/-- **Bag-Tree to Product-Structure Theorem**: any coherent, width-`≤ tw`, layered-width-`≤ c`
(`1 ≤ c`) `BagTree (Finset V)` partitioning `V` and covering every edge of `T ≥ G` produces a
finite graph `H` in `Type u` with `H.treewidth ≤ tw`, `1 ≤ n`, containment in
`(H ⊠ pathGraph n) ⊠ completeGraph (Fin c)`, and when `c = 1` in `H ⊠ pathGraph n`. -/
theorem exists_strongProd_of_bagTree {V : Type u} [Finite V] {G T : SimpleGraph V}
    (hle : G ≤ T) (root : V) (τ : BagTree (Finset V)) {tw c : ℕ} (hc : 1 ≤ c)
    (hcoh : τ.IsCoherent) (hw : τ.HasWidthLe tw)
    (_hdisj : ∀ B₁ B₂, τ.mem B₁ → τ.mem B₂ → B₁ ≠ B₂ → Disjoint B₁ B₂)
    (hcoverV : ∀ v : V, ∃ B, τ.mem B ∧ v ∈ B)
    (hcoverE : ∀ u v : V, T.Adj u v →
      ∀ B₁ B₂, τ.mem B₁ → τ.mem B₂ → u ∈ B₁ → v ∈ B₂ →
        τ.CoversPair B₁ B₂)
    (hlay : ∀ B, τ.mem B → ∀ d : ℕ, (B.filter (fun v ↦ T.dist root v = d)).card ≤ c) :
    ∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W) (n : ℕ),
      1 ≤ n ∧ H.treewidth ≤ tw ∧
      (c = 1 → (G ⊑ H ⊠ pathGraph n)) ∧
      (G ⊑ (H ⊠ pathGraph n) ⊠ completeGraph (Fin c)) := by
  classical
  have _ := hc
  let _ : Fintype V := Fintype.ofFinite V
  let W : Type u := {B : Finset V // τ.mem B}
  have _ : Finite W := Subtype.finite
  let H : SimpleGraph W :=
    { Adj := fun x y ↦ x ≠ y ∧ τ.CoversPair x.1 y.1
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have htw : H.treewidth ≤ tw := by
    obtain ⟨I, hfin, Tr, X, _, hTr, hsz, _, hmem, hcov, hfib⟩ := τ.exists_treeDecomp hcoh hw
    let X' : I → Set W := fun t ↦ Subtype.val ⁻¹' X t
    have hTD : H.IsTreeDecompositionOfWidthLe Tr X' tw := by
      refine ⟨⟨hTr, ?_, ?_, ?_⟩, fun t ↦ ?_⟩
      · ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true, X', Set.mem_preimage]
        exact (hmem x.1).mp x.2
      · intro x y hxy
        obtain ⟨t, htx, hty⟩ := hcov x.1 y.1 hxy.2
        exact ⟨t, htx, hty⟩
      · intro x
        exact hfib x.1
      · have hfin' : (X' t).Finite := (hsz t).1.preimage Subtype.val_injective.injOn
        have hnc : (X' t).ncard ≤ (X t).ncard := by
          have himg : Subtype.val '' X' t ⊆ X t := Set.image_preimage_subset _ _
          rw [← Set.ncard_image_of_injective (X' t) Subtype.val_injective]
          exact Set.ncard_le_ncard himg (hsz t).1
        exact ⟨hfin', hnc.trans (hsz t).2⟩
    exact treewidth_le_iff_hasTreewidthLe.mpr (HasTreewidthLe.of_finite hTD)
  -- Choose the unique bag for each vertex `v : V`.
  let bagOf : V → W := fun v ↦
    ⟨Classical.choose (hcoverV v), (Classical.choose_spec (hcoverV v)).1⟩
  have hmem_bagOf : ∀ v : V, v ∈ (bagOf v).1 := fun v ↦ (Classical.choose_spec (hcoverV v)).2
  -- Path length `n := max_v dist(root, v) + 1`.
  let n : ℕ := (Finset.univ.image (fun v : V ↦ T.dist root v)).sup id + 1
  have hn : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
  have hdist_lt : ∀ v : V, T.dist root v < n := by
    intro v
    have hle' : T.dist root v ≤ (Finset.univ.image (fun u : V ↦ T.dist root u)).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (Finset.mem_univ v))
    omega
  -- For each `(x, d)`, assign distinct indices in `Fin c` to `x.1.filter (dist = d)`.
  let layerSet : W → ℕ → Finset V := fun x d ↦ x.1.filter (fun v ↦ T.dist root v = d)
  have hlayer_le : ∀ x d, (layerSet x d).card ≤ c := fun x d ↦ hlay x.1 x.2 d
  let idxOf : ∀ (x : W) (d : ℕ), {v : V // v ∈ layerSet x d} → Fin c := fun x d v ↦
    Fin.castLE (hlayer_le x d) ((Fintype.equivFinOfCardEq (Fintype.card_coe (layerSet x d))) v)
  have hidx_inj : ∀ x d, Function.Injective (idxOf x d) := fun x d ↦
    (Fin.castLE_injective _).comp (Fintype.equivFinOfCardEq _).injective
  -- Core adjacency helper for `(bagOf v, dist root v)` in `H ⊠ pathGraph n`.
  have hadj_prod : ∀ {u v : V}, G.Adj u v →
      (bagOf u = bagOf v ∨ H.Adj (bagOf u) (bagOf v)) ∧
      (⟨T.dist root u, hdist_lt u⟩ = (⟨T.dist root v, hdist_lt v⟩ : Fin n) ∨
        (pathGraph n).Adj ⟨T.dist root u, hdist_lt u⟩ ⟨T.dist root v, hdist_lt v⟩) := by
    intro u v huv
    have hTuv : T.Adj u v := hle huv
    constructor
    · by_cases hbe : bagOf u = bagOf v
      · exact Or.inl hbe
      · exact Or.inr ⟨hbe, hcoverE u v hTuv _ _ (bagOf u).2 (bagOf v).2
          (hmem_bagOf u) (hmem_bagOf v)⟩
    · rcases T.isIntraLayer_or_isInterLayer_of_adj root hTuv with hintra | hinter
      · exact Or.inl (Fin.ext hintra)
      · exact Or.inr (by
          rw [SimpleGraph.pathGraph_adj]
          rcases hinter with h1 | h2
          · exact Or.inl h1
          · exact Or.inr h2)
  refine ⟨W, inferInstance, H, n, hn, htw, ?_, ?_⟩
  · -- Case `c = 1`: direct embedding into `H ⊠ pathGraph n`.
    intro hc1
    let f : V → W × Fin n := fun v ↦ (bagOf v, ⟨T.dist root v, hdist_lt v⟩)
    have hf_inj : Function.Injective f := by
      intro u v huv
      have hb : bagOf u = bagOf v := congrArg Prod.fst huv
      have hd : T.dist root u = T.dist root v := congrArg (fun p ↦ p.2.1) huv
      have hcard1 : (layerSet (bagOf u) (T.dist root u)).card ≤ 1 := hc1 ▸ hlayer_le _ _
      have hu_mem : u ∈ layerSet (bagOf u) (T.dist root u) :=
        Finset.mem_filter.mpr ⟨hmem_bagOf u, rfl⟩
      have hv_mem : v ∈ layerSet (bagOf u) (T.dist root u) :=
        Finset.mem_filter.mpr ⟨hb ▸ hmem_bagOf v, hd.symm⟩
      exact Finset.card_le_one.mp hcard1 u hu_mem v hv_mem
    refine ⟨Copy.mk ⟨f, fun {u v} huv ↦ ?_⟩ hf_inj⟩
    obtain ⟨h1, h2⟩ := hadj_prod huv
    exact strongProd_adj.mpr ⟨fun h ↦ G.ne_of_adj huv (hf_inj h), h1, h2⟩
  · -- General case `1 ≤ c`: embedding into `(H ⊠ pathGraph n) ⊠ completeGraph (Fin c)`.
    let g : V → (W × Fin n) × Fin c := fun v ↦
      ((bagOf v, ⟨T.dist root v, hdist_lt v⟩),
        idxOf (bagOf v) (T.dist root v) ⟨v, Finset.mem_filter.mpr ⟨hmem_bagOf v, rfl⟩⟩)
    have hg_inj : Function.Injective g := by
      intro u v huv
      have hb : bagOf u = bagOf v := congrArg (fun p ↦ p.1.1) huv
      have hd : T.dist root u = T.dist root v := congrArg (fun p ↦ p.1.2.1) huv
      have hi : idxOf (bagOf u) (T.dist root u)
            ⟨u, Finset.mem_filter.mpr ⟨hmem_bagOf u, rfl⟩⟩ =
          idxOf (bagOf v) (T.dist root v)
            ⟨v, Finset.mem_filter.mpr ⟨hmem_bagOf v, rfl⟩⟩ :=
        congrArg Prod.snd huv
      have hheq : ∀ (x₁ x₂ : W) (d₁ d₂ : ℕ), x₁ = x₂ → d₁ = d₂ →
          ∀ (a : {z // z ∈ layerSet x₁ d₁}) (b : {z // z ∈ layerSet x₂ d₂}),
            idxOf x₁ d₁ a = idxOf x₂ d₂ b → a.1 = b.1 := by
        rintro x _ d _ rfl rfl a b h
        exact congrArg Subtype.val (hidx_inj x d h)
      exact hheq _ _ _ _ hb hd _ _ hi
    refine ⟨Copy.mk ⟨g, fun {u v} huv ↦ ?_⟩ hg_inj⟩
    obtain ⟨h1, h2⟩ := hadj_prod huv
    refine strongProd_adj.mpr ⟨fun h ↦ G.ne_of_adj huv (hg_inj h), ?_, ?_⟩
    · by_cases hfst : (g u).1 = (g v).1
      · exact Or.inl hfst
      · exact Or.inr (strongProd_adj.mpr ⟨hfst, h1, h2⟩)
    · by_cases hsnd : (g u).2 = (g v).2
      · exact Or.inl hsnd
      · exact Or.inr hsnd

end BagTreeEngine

end PaperLib.ProductStructure
