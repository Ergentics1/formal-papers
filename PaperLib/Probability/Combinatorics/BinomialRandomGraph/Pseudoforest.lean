module

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Topology.Order.Basic

import PaperLib.Combinatorics.SimpleGraph.Eulerian
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Order.Filter.AtTopBot.Ring

/-!
# Graph Pseudoforests and the Subcritical Erdős–Rényi Pseudoforest Theorem

Theory of graph pseudoforests (`SimpleGraph.HasPseudoforestDensity`) on arbitrary vertex types,
minimal bicyclic obstructions, and the subcritical Erdős–Rényi pseudoforest theorem
(Frieze–Karoński, *Introduction to Random Graphs*, Lemma 2.10) with a second-moment diamond
(`K_4 \ e`) lower bound:
1. **Graph pseudoforests**: subset edge-density definition `(G.induce S).edgeSet.ncard ≤ S.card`,
   monotonicity, pullback/isomorphism invariance, inclusion of forests and max-degree-`≤ 2` graphs,
   and finite connected-component characterizations (tree, unicyclic, or single-edge deletion).
2. **Minimal bicyclic obstruction**: `¬ G.HasPseudoforestDensity` iff `G` has a finite connected
   subgraph on `k ≥ 4` vertices with `k + 1` edges and min-degree `≥ 2`, via Eulerian trails.
3. **Subcritical `G(V, q)` bounds & witnesses**: Eulerian union bound `≤ 2 / ((1 - n q)^3 n)` for
   `n q < 1`, Paley–Zygmund diamond lower bound `≥ n.descFactorial 4 * q^5 / 54` for `4 ≤ n` and
   `n q ≤ 1` (showing failure probability `Ω(1 / n)` at `q = 1 / (2 n)`), and `Fin 4` witnesses.

## Main declarations

- `SimpleGraph.HasPseudoforestDensity`, `SimpleGraph.hasPseudoforestDensity_def`,
  `SimpleGraph.hasPseudoforestDensity_iff`, `SimpleGraph.HasPseudoforestDensity.mono`,
  `SimpleGraph.isLowerSet_hasPseudoforestDensity`, `SimpleGraph.hasPseudoforestDensity_bot`,
  `SimpleGraph.HasPseudoforestDensity.of_subsingleton`,
  `SimpleGraph.HasPseudoforestDensity.of_comap`, `SimpleGraph.HasPseudoforestDensity.induce`,
  `SimpleGraph.Iso.hasPseudoforestDensity_iff`,
  `SimpleGraph.HasPseudoforestDensity.ncard_edgeSet_le`,
  `SimpleGraph.IsAcyclic.hasPseudoforestDensity`,
  `SimpleGraph.hasPseudoforestDensity_of_degree_le_two`,
  `SimpleGraph.hasPseudoforestDensity_iff_connectedComponent`,
  `SimpleGraph.hasPseudoforestDensity_iff_connectedComponent_isTree_or_eq`,
  `SimpleGraph.hasPseudoforestDensity_iff_component_exists_deleteEdges_isAcyclic`.
- `SimpleGraph.not_hasPseudoforestDensity_iff_exists_bicyclic_subgraph`.
- `SimpleGraph.binomialRandom_real_not_hasPseudoforestDensity_le_mul_sq`,
  `SimpleGraph.binomialRandom_real_not_hasPseudoforestDensity_le`,
  `SimpleGraph.one_sub_le_binomialRandom_real_hasPseudoforestDensity`,
  `SimpleGraph.tendsto_binomialRandom_real_not_hasPseudoforestDensity_zero`,
  `SimpleGraph.tendsto_binomialRandom_real_hasPseudoforestDensity_one`,
  `SimpleGraph.binomialRandom_real_not_hasPseudoforestDensity_ge_diamond`,
  `SimpleGraph.not_tendsto_cube_mul_binomialRandom_not_hasPseudoforestDensity_zero`.
- `SimpleGraph.hasPseudoforestDensity_cycleGraph`,
  `SimpleGraph.hasPseudoforestDensity_and_not_isAcyclic_cycleGraph_four`,
  `SimpleGraph.not_hasPseudoforestDensity_diamond_fin_four`,
  `SimpleGraph.not_hasPseudoforestDensity_top_fin_four`.
-/

@[expose] public section

namespace SimpleGraph

open Filter MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Graph Pseudoforests -/

section Pseudoforest

variable {V W : Type*}

private lemma iso_ncard_edgeSet_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.edgeSet.ncard = H.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr e.mapEdgeSet

private lemma natCard_connectedComponent_eq {G : SimpleGraph V} (c : G.ConnectedComponent) :
    Nat.card c = c.supp.ncard := by
  rw [← Nat.card_coe_set_eq]; rfl

private lemma natCard_coe_finset (S : Finset V) : Nat.card (S : Set V) = S.card := by
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- A simple graph `G` on an arbitrary vertex type `V` is a *pseudoforest* if every finite vertex
subset `S : Finset V` induces at most `S.card` edges, i.e.,
`(G.induce (S : Set V)).edgeSet.ncard ≤ S.card`. -/
def HasPseudoforestDensity (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, (G.induce (S : Set V)).edgeSet.ncard ≤ S.card

/-- Definitional expansion of `SimpleGraph.HasPseudoforestDensity`. -/
theorem hasPseudoforestDensity_def (G : SimpleGraph V) :
    G.HasPseudoforestDensity =
      ∀ S : Finset V, (G.induce (S : Set V)).edgeSet.ncard ≤ S.card := rfl

/-- Logical characterization of `SimpleGraph.HasPseudoforestDensity`. -/
@[simp, grind =]
theorem hasPseudoforestDensity_iff {G : SimpleGraph V} :
    G.HasPseudoforestDensity ↔
      ∀ S : Finset V, (G.induce (S : Set V)).edgeSet.ncard ≤ S.card := Iff.rfl

/-- Being a pseudoforest is hereditary under passing to spanning subgraphs. -/
theorem HasPseudoforestDensity.mono {H G : SimpleGraph V} (hG : G.HasPseudoforestDensity)
    (hHG : H ≤ G) : H.HasPseudoforestDensity := fun S ↦
  (Set.ncard_le_ncard
    (edgeSet_mono (G₁ := H.induce (S : Set V)) (G₂ := G.induce (S : Set V)) fun _ _ hadj ↦ hHG hadj)
    (Set.toFinite _)).trans (hG S)

/-- `{G : SimpleGraph V | G.HasPseudoforestDensity}` is a lower set (decreasing graph property). -/
theorem isLowerSet_hasPseudoforestDensity :
    IsLowerSet {G : SimpleGraph V | G.HasPseudoforestDensity} := fun _ _ hle hG ↦ hG.mono hle

/-- The edgeless graph `⊥` is a pseudoforest. -/
theorem hasPseudoforestDensity_bot : (⊥ : SimpleGraph V).HasPseudoforestDensity := fun S ↦ by simp

/-- Every simple graph on a subsingleton vertex type is a pseudoforest. -/
@[nontriviality]
theorem HasPseudoforestDensity.of_subsingleton [Subsingleton V] {G : SimpleGraph V} :
    G.HasPseudoforestDensity := by
  have hbot : G = ⊥ := by ext u v; cases Subsingleton.elim u v; simp
  exact hbot ▸ hasPseudoforestDensity_bot

/-- Pulling a pseudoforest back along an injective vertex map yields a pseudoforest. -/
theorem HasPseudoforestDensity.of_comap {G : SimpleGraph W} (f : V ↪ W)
    (hG : G.HasPseudoforestDensity) : (G.comap f).HasPseudoforestDensity := fun S ↦ by
  classical
  let eV : (S : Set V) ≃ ((S.map f : Finset W) : Set W) :=
    { toFun := fun x ↦ ⟨f x.1, by simp⟩
      invFun := fun y ↦
        ⟨Classical.choose (Finset.mem_map.mp y.2),
          (Classical.choose_spec (Finset.mem_map.mp y.2)).1⟩
      left_inv := fun x ↦ Subtype.ext (f.injective
        (Classical.choose_spec (Finset.mem_map.mp (by simp : f x.1 ∈ S.map f))).2)
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec (Finset.mem_map.mp y.2)).2 }
  let iso : (G.comap f).induce (S : Set V) ≃g G.induce ((S.map f : Finset W) : Set W) :=
    { toEquiv := eV
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  rw [iso_ncard_edgeSet_eq iso]
  simpa using hG (S.map f)

/-- Every induced subgraph of a pseudoforest is a pseudoforest. -/
theorem HasPseudoforestDensity.induce {G : SimpleGraph V} (hG : G.HasPseudoforestDensity)
    (s : Set V) : (G.induce s).HasPseudoforestDensity :=
  hG.of_comap (Function.Embedding.subtype (· ∈ s))

/-- Graph isomorphisms preserve and reflect the pseudoforest property. -/
theorem Iso.hasPseudoforestDensity_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.HasPseudoforestDensity ↔ H.HasPseudoforestDensity := by
  have h1 : G = H.comap e.toEquiv.toEmbedding := by ext u v; exact e.map_adj_iff.symm
  have h2 : H = G.comap e.symm.toEquiv.toEmbedding := by ext u v; exact e.symm.map_adj_iff.symm
  exact ⟨fun hG ↦ h2 ▸ hG.of_comap _, fun hH ↦ h1 ▸ hH.of_comap _⟩

/-- A finite pseudoforest has at most `Fintype.card V` edges. -/
theorem HasPseudoforestDensity.ncard_edgeSet_le [Fintype V] {G : SimpleGraph V}
    (hG : G.HasPseudoforestDensity) : G.edgeSet.ncard ≤ Fintype.card V := by
  let iso : G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
    { toEquiv := { toFun := Subtype.val, invFun := fun v ↦ ⟨v, Finset.mem_univ v⟩,
                   left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  rw [← iso_ncard_edgeSet_eq iso]
  simpa using hG Finset.univ

/-- Every acyclic graph (forest) is a pseudoforest. -/
theorem IsAcyclic.hasPseudoforestDensity {G : SimpleGraph V} (hG : G.IsAcyclic) :
    G.HasPseudoforestDensity := by
  intro S
  have hsum := (hG.induce (S : Set V)).ncard_edgeSet_add_card_connectedComponent
  rw [natCard_coe_finset] at hsum; omega

/-- Every finite graph of maximum degree at most `2` is a pseudoforest. -/
theorem hasPseudoforestDensity_of_degree_le_two [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 2) : G.HasPseudoforestDensity := by
  classical
  intro S
  let H := G.induce (S : Set V)
  change H.edgeSet.ncard ≤ S.card
  have hdegH : ∀ v : (S : Set V), H.degree v ≤ 2 := fun v ↦ by
    have hsub : (H.neighborFinset v).image Subtype.val ⊆ G.neighborFinset v.1 := by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      exact (G.mem_neighborFinset v.1 u.1).mpr ((H.mem_neighborFinset v u).mp hu)
    rw [← card_neighborFinset_eq_degree,
      ← Finset.card_image_of_injective (H.neighborFinset v) Subtype.val_injective]
    exact (Finset.card_le_card hsub).trans (by rw [card_neighborFinset_eq_degree]; exact hdeg v.1)
  have hhand := H.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : (S : Set V), H.degree v ≤ 2 * S.card := by
    calc ∑ v : (S : Set V), H.degree v ≤ ∑ _ : (S : Set V), 2 :=
          Finset.sum_le_sum fun v _ ↦ hdegH v
      _ = 2 * S.card := by simp [mul_comm]
  have heq : H.edgeSet.ncard = #H.edgeFinset := by rw [← Set.ncard_coe_finset, coe_edgeFinset]
  omega

private lemma isAcyclic_map_embedding {H : SimpleGraph V} (f : V ↪ W) (hH : H.IsAcyclic) :
    (H.map f).IsAcyclic := by
  have hpull : ∀ {x y : W} (w : (H.map f).Walk x y), ¬ w.Nil →
      ∃ (a b : V) (w₀ : H.Walk a b),
        f a = x ∧ f b = y ∧ w.support = w₀.support.map f ∧ w.edges = w₀.edges.map (Sym2.map f) := by
    intro x y w hnn
    induction w with
    | nil => exact (hnn Walk.Nil.nil).elim
    | @cons x₁ y₁ z₁ hxy q ih =>
      obtain ⟨hne_xy, a, b, hab, ha, hb⟩ := hxy
      subst ha; subst hb
      cases q with
      | nil => exact ⟨a, b, Walk.cons hab Walk.nil, rfl, rfl, rfl, rfl⟩
      | cons hyz q' =>
        obtain ⟨b', c', q₀, hb', hc', hsupp, hedges⟩ := ih (by simp)
        cases f.injective hb'
        refine ⟨a, c', Walk.cons hab q₀, rfl, hc', ?_, ?_⟩
        · change f a :: (Walk.cons hyz q').support = f a :: List.map f q₀.support
          rw [hsupp]
        · change s(f a, f b) :: (Walk.cons hyz q').edges =
            s(f a, f b) :: List.map (Sym2.map f) q₀.edges
          rw [hedges]
  intro v c hc
  obtain ⟨a, b, c₀, ha, hb, hsupp, hedges⟩ := hpull c (fun h ↦ hc.ne_nil (by cases h; rfl))
  cases f.injective (ha.trans hb.symm)
  have hc₀_ne : c₀ ≠ Walk.nil := fun hnil ↦ by
    cases c with
    | nil => exact hc.ne_nil rfl
    | cons _ _ => simp [hnil] at hsupp
  have htail_nodup : c₀.support.tail.Nodup := by
    have hnd := hc.support_nodup; rw [hsupp, ← List.map_tail] at hnd; exact hnd.of_map
  have hedges_nodup : c₀.edges.Nodup := by
    have hnd := hc.edges_nodup; rw [hedges] at hnd; exact hnd.of_map
  exact hH c₀ { edges_nodup := hedges_nodup, ne_nil := hc₀_ne, support_nodup := htail_nodup }

private lemma Connected.ncard_edgeSet_induce_add_card_le [Finite W] {C : SimpleGraph W}
    (hC : C.Connected) {A : Set W} (hA_conn : (C.induce A).Connected) :
    (C.induce A).edgeSet.ncard + Nat.card W ≤ C.edgeSet.ncard + A.ncard := by
  obtain ⟨T₀, hT₀_le, hT₀_tree⟩ := hA_conn.exists_isTree_le
  let f : A ↪ W := Function.Embedding.subtype (· ∈ A)
  let T₀' : SimpleGraph W := T₀.map f
  have hT₀'_le : T₀' ≤ C := by rintro u v ⟨_, x, y, hxy, rfl, rfl⟩; exact hT₀_le hxy
  have hT₀'_acyc : T₀'.IsAcyclic := isAcyclic_map_embedding f hT₀_tree.isAcyclic
  obtain ⟨T, hT₀'_T, hT_C, hT_tree⟩ := hC.exists_isTree_le_of_le_of_isAcyclic hT₀'_le hT₀'_acyc
  let EA : Set (Sym2 W) := Sym2.map Subtype.val '' (C.induce A).edgeSet
  have hEA_sub : EA ⊆ C.edgeSet := by
    rintro _ ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ x y => exact he'
  have hdisj : Disjoint EA (T.edgeSet \ T₀'.edgeSet) := by
    rw [Set.disjoint_left]
    rintro _ ⟨e', he', rfl⟩ ⟨heT, he_not⟩
    induction e' using Sym2.ind with | _ x y =>
    let hhom : T₀ →g T₀' :=
      ⟨f, fun hadj ↦ ⟨f.injective.ne hadj.ne, _, _, hadj, rfl, rfl⟩⟩
    have hreach : T₀'.Reachable x.1 y.1 := (hT₀_tree.connected x y).map hhom
    have hle_del : T₀' ≤ T.deleteEdges {s(x.1, y.1)} := fun u v huv ↦
      ⟨hT₀'_T huv, fun heq ↦ he_not (by
        have hmem : s(u, v) ∈ T₀'.edgeSet := huv
        have heq' : s(u, v) = s(x.1, y.1) := heq.1
        rwa [heq'] at hmem)⟩
    exact isBridge_iff.mp (isAcyclic_iff_forall_isBridge.mp hT_tree.isAcyclic heT)
      (hreach.mono hle_del)
  have hunion : EA.ncard + (T.edgeSet \ T₀'.edgeSet).ncard ≤ C.edgeSet.ncard := by
    rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
    exact Set.ncard_le_ncard (Set.union_subset hEA_sub (Set.sdiff_subset.trans (edgeSet_mono hT_C)))
      (Set.toFinite _)
  have hT₀'_card : T₀'.edgeSet.ncard = T₀.edgeSet.ncard := by
    have himg : T₀'.edgeSet = Sym2.map f '' T₀.edgeSet := by
      ext e; constructor
      · induction e using Sym2.ind with | _ u v =>
        rintro ⟨_, x, y, hxy, rfl, rfl⟩; exact ⟨s(x, y), hxy, rfl⟩
      · rintro ⟨e', he', rfl⟩
        induction e' using Sym2.ind with | _ x y =>
        exact ⟨f.injective.ne he'.ne, x, y, he', rfl, rfl⟩
    rw [himg, Set.ncard_image_of_injective _ (Sym2.map.injective f.injective)]
  have hEA_card : EA.ncard = (C.induce A).edgeSet.ncard :=
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hdiff_add := Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono hT₀'_T) (Set.toFinite _)
  have hT_card : T.edgeSet.ncard + 1 = Nat.card W := hT_tree.ncard_edgeSet_add_one
  have hT₀_card : T₀.edgeSet.ncard + 1 = A.ncard := by
    simpa [Nat.card_coe_set_eq] using hT₀_tree.ncard_edgeSet_add_one
  omega

/-- On a finite vertex type, `G` is a pseudoforest if and only if every connected component of `G`
has at most as many edges as vertices. -/
theorem hasPseudoforestDensity_iff_connectedComponent [Finite V] {G : SimpleGraph V} :
    G.HasPseudoforestDensity ↔
      ∀ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet.ncard ≤ c.supp.ncard := by
  classical
  have := Fintype.ofFinite V
  constructor
  · intro hG c
    let S : Finset V := c.supp.toFinite.toFinset
    have hS : (S : Set V) = c.supp := Set.Finite.coe_toFinset _
    change (G.induce c.supp).edgeSet.ncard ≤ c.supp.ncard
    rw [← hS, Set.ncard_coe_finset]
    exact hG S
  · intro hcomp S
    let H := G.induce (S : Set V)
    have := Fintype.ofFinite H.ConnectedComponent
    change H.edgeSet.ncard ≤ S.card
    rw [← H.sum_connectedComponent_ncard_edgeSet, ← natCard_coe_finset S,
      ← H.sum_connectedComponent_ncard_supp]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    obtain ⟨x₀, hx₀⟩ := k.nonempty_supp
    let c : G.ConnectedComponent := G.connectedComponentMk x₀.1
    have hk_sub : ∀ y : (S : Set V), y ∈ k.supp → y.1 ∈ c.supp := fun y hy ↦
      (ConnectedComponent.sound
        ((ConnectedComponent.exact (hx₀.trans hy.symm)).map
          (Embedding.induce (S : Set V)).toHom)).symm
    let A : Set c.supp := {z : c.supp | ∃ y : (S : Set V), y ∈ k.supp ∧ y.1 = z.1}
    let eKA : k.supp ≃ A :=
      { toFun := fun y ↦ ⟨⟨y.1.1, hk_sub y.1 y.2⟩, ⟨y.1, y.2, rfl⟩⟩
        invFun := fun z ↦ ⟨Classical.choose z.2, (Classical.choose_spec z.2).1⟩
        left_inv := fun y ↦ Subtype.ext (Subtype.ext
          (Classical.choose_spec (⟨y.1, y.2, rfl⟩ : ∃ w : (S : Set V), w ∈ k.supp ∧ w.1 = y.1.1)).2)
        right_inv := fun z ↦ Subtype.ext (Subtype.ext (Classical.choose_spec z.2).2) }
    let iso : k.toSimpleGraph ≃g c.toSimpleGraph.induce A :=
      { toEquiv := eKA, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    have hbound := c.connected_toSimpleGraph.ncard_edgeSet_induce_add_card_le
      (iso.connected_iff.mp k.connected_toSimpleGraph)
    have hA_ncard : A.ncard = k.supp.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact (Nat.card_congr eKA).symm
    have hE_ncard := iso_ncard_edgeSet_eq iso
    have hcsupp := natCard_connectedComponent_eq c
    have hc_le := hcomp c
    omega

/-- On a finite vertex type, `G` is a pseudoforest if and only if every connected component of `G`
is either a tree or unicyclic (`|E(C)| = |V(C)|`). -/
theorem hasPseudoforestDensity_iff_connectedComponent_isTree_or_eq [Finite V] {G : SimpleGraph V} :
    G.HasPseudoforestDensity ↔
      ∀ c : G.ConnectedComponent,
        c.toSimpleGraph.IsTree ∨ c.toSimpleGraph.edgeSet.ncard = c.supp.ncard := by
  rw [hasPseudoforestDensity_iff_connectedComponent]
  refine forall_congr' fun c ↦ ?_
  have hconn := c.connected_toSimpleGraph
  have hge := hconn.card_vert_le_card_edgeSet_add_one
  rw [natCard_connectedComponent_eq, Nat.card_coe_set_eq] at hge
  constructor
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · left
      rw [isTree_iff_connected_and_card, natCard_connectedComponent_eq, Nat.card_coe_set_eq]
      exact ⟨hconn, by omega⟩
    · exact Or.inr heq
  · rintro (htree | heq)
    · have := htree.ncard_edgeSet_add_one; rw [natCard_connectedComponent_eq] at this; omega
    · exact heq.le

/-- On a finite vertex type, `G` is a pseudoforest if and only if every connected component becomes
acyclic upon deleting at most one edge. -/
theorem hasPseudoforestDensity_iff_component_exists_deleteEdges_isAcyclic [Finite V]
    {G : SimpleGraph V} :
    G.HasPseudoforestDensity ↔
      ∀ c : G.ConnectedComponent,
        ∃ e : Sym2 c.supp, (c.toSimpleGraph.deleteEdges {e}).IsAcyclic := by
  rw [hasPseudoforestDensity_iff_connectedComponent]
  refine forall_congr' fun c ↦ ?_
  have hconn := c.connected_toSimpleGraph
  constructor
  · intro hle
    obtain ⟨T, hT_le, hT_tree⟩ := hconn.exists_isTree_le
    have hT_card := hT_tree.ncard_edgeSet_add_one
    rw [natCard_connectedComponent_eq] at hT_card
    have hdiff_add := Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono hT_le)
      (Set.toFinite c.toSimpleGraph.edgeSet)
    have hdiff_le : (c.toSimpleGraph.edgeSet \ T.edgeSet).ncard ≤ 1 := by omega
    by_cases hempty : c.toSimpleGraph.edgeSet \ T.edgeSet = ∅
    · obtain ⟨v₀, hv₀⟩ := c.nonempty_supp
      refine ⟨s(⟨v₀, hv₀⟩, ⟨v₀, hv₀⟩), hT_tree.isAcyclic.anti fun u v huv ↦ ?_⟩
      by_contra hnot
      have : s(u, v) ∈ c.toSimpleGraph.edgeSet \ T.edgeSet := ⟨huv.1, hnot⟩
      simp [hempty] at this
    · obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr hempty
      have heq_s : c.toSimpleGraph.edgeSet \ T.edgeSet = {e} :=
        (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr he)
          (by simpa using hdiff_le) (Set.toFinite _)).symm
      refine ⟨e, hT_tree.isAcyclic.anti fun u v huv ↦ ?_⟩
      by_contra hnot
      have hmem : s(u, v) ∈ c.toSimpleGraph.edgeSet \ T.edgeSet := ⟨huv.1, hnot⟩
      rw [heq_s, Set.mem_singleton_iff] at hmem
      exact huv.2 (by simp [hmem, huv.1.ne])
  · rintro ⟨e, hacyc⟩
    have : Nonempty c.supp := c.nonempty_supp.to_subtype
    have hbound := hacyc.ncard_edgeSet_add_one_le_card
    rw [natCard_connectedComponent_eq] at hbound
    have hsub : c.toSimpleGraph.edgeSet ⊆ (c.toSimpleGraph.deleteEdges {e}).edgeSet ∪ {e} := by
      intro x hx
      induction x using Sym2.ind with | _ u v =>
      by_cases hxe : s(u, v) = e
      · exact Or.inr hxe
      · exact Or.inl ⟨hx, fun hadj ↦ hxe hadj.1⟩
    have hcard_le : c.toSimpleGraph.edgeSet.ncard ≤
        (c.toSimpleGraph.deleteEdges {e}).edgeSet.ncard + 1 :=
      (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        ((Set.ncard_union_le _ _).trans (by simp))
    omega

end Pseudoforest

/-! ### 2. Minimal Bicyclic Obstruction and Eulerian Parametrization -/

section MinimalBicyclic

variable {V : Type*}

private lemma edgeSet_ncard_erase_vertex_add_degree {S : Finset V} [DecidableEq V]
    (B : SimpleGraph (S : Set V)) [DecidableRel B.Adj] (v : (S : Set V)) :
    (B.comap (fun x : ((S.erase v.1 : Finset V) : Set V) ↦
      ⟨x.1, Finset.mem_of_mem_erase x.2⟩)).edgeSet.ncard + B.degree v = B.edgeSet.ncard := by
  let S' := S.erase v.1
  let emb : (S' : Set V) ↪ (S : Set V) :=
    ⟨fun x ↦ ⟨x.1, Finset.mem_of_mem_erase x.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun z : (S : Set V) ↦ z.1) h)⟩
  let B' := B.comap emb
  have hpart : B.edgeSet = (Sym2.map emb '' B'.edgeSet) ∪ B.incidenceSet v := by
    ext e; constructor
    · induction e using Sym2.ind with | _ a b =>
      intro hab
      by_cases hva : v = a
      · subst hva; exact Or.inr ⟨hab, Sym2.mem_mk_left _ _⟩
      · by_cases hvb : v = b
        · subst hvb; exact Or.inr ⟨hab, Sym2.mem_mk_right _ _⟩
        · left
          have ha' : a.1 ∈ S' := Finset.mem_erase.mpr ⟨fun h ↦ hva (Subtype.ext h.symm), a.2⟩
          have hb' : b.1 ∈ S' := Finset.mem_erase.mpr ⟨fun h ↦ hvb (Subtype.ext h.symm), b.2⟩
          exact ⟨s(⟨a.1, ha'⟩, ⟨b.1, hb'⟩), hab, rfl⟩
    · rintro (⟨e', he', rfl⟩ | ⟨hab, _⟩)
      · induction e' using Sym2.ind with | _ x y => exact he'
      · exact hab
  have hdisj : Disjoint (Sym2.map emb '' B'.edgeSet) (B.incidenceSet v) := by
    rw [Set.disjoint_left]
    rintro _ ⟨e', _, rfl⟩ ⟨_, hvmem⟩
    induction e' using Sym2.ind with | _ x y =>
    rcases Sym2.mem_iff.mp hvmem with h | h
    · exact (Finset.mem_erase.mp x.2).1 (congrArg (fun z : (S : Set V) ↦ z.1) h).symm
    · exact (Finset.mem_erase.mp y.2).1 (congrArg (fun z : (S : Set V) ↦ z.1) h).symm
  have hinc : (B.incidenceSet v).ncard = B.degree v := by
    rw [← B.card_incidenceFinset_eq_degree, ← Set.ncard_coe_finset, coe_incidenceFinset]
  change B'.edgeSet.ncard + B.degree v = B.edgeSet.ncard
  rw [hpart, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (Sym2.map.injective emb.injective), hinc]

/-- A simple graph `G` fails to be a pseudoforest if and only if it contains a finite connected
subgraph `B` on some finite vertex set `S : Finset V` with `4 ≤ S.card`,
`B.edgeSet.ncard = S.card + 1`, and minimum degree at least `2`. -/
theorem not_hasPseudoforestDensity_iff_exists_bicyclic_subgraph {G : SimpleGraph V} :
    ¬ G.HasPseudoforestDensity ↔
      ∃ (S : Finset V) (B : SimpleGraph (S : Set V)),
        4 ≤ S.card ∧ B ≤ G.induce (S : Set V) ∧ B.Connected ∧
          B.edgeSet.ncard = S.card + 1 ∧ ∀ v : (S : Set V), 2 ≤ (B.neighborSet v).ncard := by
  classical
  constructor
  · intro hnot
    rw [hasPseudoforestDensity_iff] at hnot; push Not at hnot
    obtain ⟨S₀, hS₀⟩ := hnot
    let P : ℕ → Prop := fun k ↦
      ∃ (S : Finset V) (B : SimpleGraph (S : Set V)),
        S.card = k ∧ B ≤ G.induce (S : Set V) ∧ S.card + 1 ≤ B.edgeSet.ncard
    have hP : ∃ k, P k := ⟨S₀.card, S₀, G.induce (S₀ : Set V), rfl, le_rfl, hS₀⟩
    let k := Nat.find hP
    have hk_min : ∀ m < k, ¬ P m := fun m hm ↦ Nat.find_min hP hm
    obtain ⟨S, B_raw, hScard, hB_raw_le, hB_raw_edges⟩ := Nat.find_spec hP
    have hcard_fin : k + 1 ≤ B_raw.edgeFinset.card := by
      rw [← Set.ncard_coe_finset, coe_edgeFinset]; omega
    obtain ⟨E₀, hE₀_sub_fin, hE₀_card⟩ := Finset.exists_subset_card_eq hcard_fin
    have hE₀_sub : (E₀ : Set (Sym2 (S : Set V))) ⊆ B_raw.edgeSet := by
      simpa [← coe_edgeFinset] using Finset.coe_subset.mpr hE₀_sub_fin
    let B : SimpleGraph (S : Set V) := SimpleGraph.fromEdgeSet (E₀ : Set (Sym2 (S : Set V)))
    have hB_edges_eq : B.edgeSet = (E₀ : Set (Sym2 (S : Set V))) := by
      rw [edgeSet_fromEdgeSet]
      exact (Set.disjoint_left.mpr fun e he ↦
        B_raw.not_isDiag_of_mem_edgeSet (hE₀_sub he)).sdiff_eq_left
    have hB_le : B ≤ G.induce (S : Set V) :=
      (edgeSet_subset_edgeSet.mp (hB_edges_eq ▸ hE₀_sub)).trans hB_raw_le
    have hB_ncard : B.edgeSet.ncard = S.card + 1 := by
      rw [hB_edges_eq, Set.ncard_coe_finset, hE₀_card, hScard]
    have h4 : 4 ≤ S.card := by
      have hchoose : B.edgeSet.ncard ≤ S.card.choose 2 := by
        have htop : (Sym2.diagSetᶜ : Set (Sym2 (S : Set V))).ncard = S.card.choose 2 := by
          rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Sym2.card_diagSet_compl,
            ← Nat.card_eq_fintype_card, natCard_coe_finset]
        rw [← htop]; exact Set.ncard_le_ncard B.edgeSet_subset_compl_diagSet (Set.toFinite _)
      rw [hB_ncard] at hchoose
      by_contra hlt; have : S.card ≤ 3 := by omega
      interval_cases S.card <;> simp at hchoose
    have hmindeg : ∀ v : (S : Set V), 2 ≤ B.degree v := fun v ↦ by
      by_contra hlt
      let S' := S.erase v.1
      let B' := B.comap (fun x : (S' : Set V) ↦ ⟨x.1, Finset.mem_of_mem_erase x.2⟩)
      have hS'_card : S'.card = k - 1 := by rw [Finset.card_erase_of_mem v.2, hScard]
      have hadd : B'.edgeSet.ncard + B.degree v = B.edgeSet.ncard :=
        edgeSet_ncard_erase_vertex_add_degree B v
      exact hk_min (k - 1) (by omega) ⟨S', B', hS'_card, fun _ _ h ↦ hB_le h, by omega⟩
    have hconn : B.Connected := by
      have hne : Nonempty (S : Set V) := (Finset.card_pos.mp (by omega)).coe_sort
      refine ⟨fun u v ↦ ?_⟩
      by_contra hnot_reach
      have hcomp_lt : ∀ c : B.ConnectedComponent, c.supp.ncard < k := fun c ↦ by
        have hsub : c.supp ⊂ Set.univ :=
          Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun huniv ↦
            hnot_reach (ConnectedComponent.exact
              ((huniv.symm ▸ Set.mem_univ u : u ∈ c.supp).trans
                (huniv.symm ▸ Set.mem_univ v : v ∈ c.supp).symm))⟩
        have hlt := Set.ncard_lt_ncard hsub (Set.toFinite _)
        rw [Set.ncard_univ, natCard_coe_finset, hScard] at hlt
        exact hlt
      have hcomp_le : ∀ c : B.ConnectedComponent, c.toSimpleGraph.edgeSet.ncard ≤ c.supp.ncard := by
        intro c; by_contra hgt; push Not at hgt
        let Sc : Finset V := (Subtype.val '' c.supp).toFinite.toFinset
        have hSc_set : (Sc : Set V) = Subtype.val '' c.supp := Set.Finite.coe_toFinset _
        have hSc_card : Sc.card = c.supp.ncard := by
          rw [← Set.ncard_coe_finset, hSc_set,
            Set.ncard_image_of_injective _ Subtype.val_injective]
        let eC : (Sc : Set V) ≃ c.supp :=
          { toFun := fun x ↦
              ⟨⟨x.1, by
                  have hx : x.1 ∈ Subtype.val '' c.supp := by rw [← hSc_set]; exact x.2
                  obtain ⟨y, _, hy⟩ := hx; exact hy ▸ y.2⟩, by
                have hx : x.1 ∈ Subtype.val '' c.supp := by rw [← hSc_set]; exact x.2
                obtain ⟨y, hyc, hy⟩ := hx
                exact (Subtype.ext hy.symm : (⟨x.1, hy ▸ y.2⟩ : (S : Set V)) = y) ▸ hyc⟩
            invFun := fun y ↦ ⟨y.1.1, by rw [hSc_set]; exact ⟨y.1, y.2, rfl⟩⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
        let Bc : SimpleGraph (Sc : Set V) := c.toSimpleGraph.comap eC
        let iso : Bc ≃g c.toSimpleGraph := { toEquiv := eC, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
        exact hk_min Sc.card (hSc_card ▸ hcomp_lt c)
          ⟨Sc, Bc, rfl, fun _ _ h ↦ hB_le h, by rw [iso_ncard_edgeSet_eq iso]; omega⟩
      have htot : B.edgeSet.ncard ≤ S.card := by
        have := Fintype.ofFinite B.ConnectedComponent
        rw [← B.sum_connectedComponent_ncard_edgeSet, ← natCard_coe_finset S,
          ← B.sum_connectedComponent_ncard_supp]
        exact Finset.sum_le_sum fun c _ ↦ hcomp_le c
      omega
    refine ⟨S, B, h4, hB_le, hconn, hB_ncard, fun v ↦ ?_⟩
    rw [← coe_neighborFinset, Set.ncard_coe_finset, B.card_neighborFinset_eq_degree]
    exact hmindeg v
  · rintro ⟨S, B, _, hB_le, _, hB_card, _⟩ hG
    have hle := Set.ncard_le_ncard (edgeSet_mono hB_le)
      (Set.toFinite (G.induce (S : Set V)).edgeSet)
    have hGS := hG S
    omega

/-- Vertex sequence of length `k + 2` for an Eulerian bicyclic template specified by an injection
`f : Fin k ↪ V`, an interior revisit index `a : Fin k` (revisiting `f 0` at slot `a + 1`), and an
endpoint index `b : Fin k` (visiting `f b` at slot `k + 1`). -/
private def bicyclicTrailVertex {k : ℕ} (hk : 0 < k) (f : Fin k ↪ V) (a b : Fin k)
    (r : Fin (k + 2)) : V :=
  if h1 : r.val < a.val + 1 then f ⟨r.val, by omega⟩
  else if h2 : r.val = a.val + 1 then f ⟨0, hk⟩
  else if h3 : r.val < k + 1 then f ⟨r.val - 1, by omega⟩
  else f b

/-- Simple graph on `V` formed by the `≤ k + 1` consecutive pairs along `bicyclicTrailVertex`. -/
private def bicyclicTrailGraph {k : ℕ} (hk : 0 < k) (f : Fin k ↪ V) (a b : Fin k) :
    SimpleGraph V :=
  SimpleGraph.fromEdgeSet
    (Set.range fun r : Fin (k + 1) ↦
      s(bicyclicTrailVertex hk f a b ⟨r.val, by omega⟩,
        bicyclicTrailVertex hk f a b ⟨r.val + 1, by omega⟩))

private lemma two_mul_count_support_eq {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    {u v : W} (p : H.Walk u v) (x : W) :
    2 * p.support.count x =
      p.edges.countP (fun e ↦ decide (x ∈ e)) + (if x = u then 1 else 0) +
        (if x = v then 1 else 0) := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, Walk.edges_nil, List.countP_nil, List.count_cons,
      List.count_nil, zero_add]
    split_ifs <;> simp_all
  | @cons a b c hab q ih =>
    simp only [Walk.support_cons, Walk.edges_cons, List.count_cons, List.countP_cons,
      Sym2.mem_iff]
    have hne : a ≠ b := hab.ne
    by_cases hxa : x = a
    · subst hxa
      simp only [beq_self_eq_true, ↓reduceIte, true_or, decide_true, hne] at ih ⊢
      omega
    · by_cases hxb : x = b
      · subst hxb
        have hba : (a == x) = false := beq_false_of_ne (Ne.symm hxa)
        simp only [hxa, or_true, decide_true, hba, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        omega
      · have hax : (a == x) = false := beq_false_of_ne (Ne.symm hxa)
        simp only [hxa, hxb, or_self, decide_false, hax, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        omega

private lemma isEulerian_countP_edges_eq_degree {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {u v : W} {p : H.Walk u v} (hp : p.IsEulerian)
    (x : W) : p.edges.countP (fun e ↦ decide (x ∈ e)) = H.degree x := by
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hp.isTrail.edges_nodup.filter _),
    ← H.card_incidenceFinset_eq_degree]
  congr 1; ext e
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_incidenceFinset,
    hp.mem_edges_iff, incidenceSet, Set.mem_ofPred_eq]

private lemma walk_edgeSet_eq_range_getVert {W : Type*} {H : SimpleGraph W} {u v : W}
    (p : H.Walk u v) :
    p.edgeSet = Set.range (fun r : Fin p.length ↦ s(p.getVert r.val, p.getVert (r.val + 1))) := by
  induction p with
  | nil =>
    ext e; simp only [Walk.edgeSet_nil, Set.mem_empty_iff_false, Walk.length_nil, Set.mem_range,
      false_iff, not_exists]
    exact fun r ↦ r.elim0
  | @cons a b c hab q ih =>
    ext e
    simp only [Walk.edgeSet_cons, Set.mem_insert_iff, ih, Set.mem_range, Walk.length_cons]
    constructor
    · rintro (rfl | ⟨r, rfl⟩)
      · exact ⟨⟨0, Nat.succ_pos _⟩, by simp⟩
      · exact ⟨⟨r.val + 1, Nat.succ_lt_succ r.2⟩, by simp⟩
    · rintro ⟨r, rfl⟩
      cases r using Fin.cases with
      | zero => left; simp
      | succ j => right; exact ⟨j, by simp⟩

private lemma count_support_eq_card_filter_getVert {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    {u v : W} (p : H.Walk u v) (x : W) :
    p.support.count x = #{r : Fin (p.length + 1) | p.getVert r.val = x} := by
  have hlist : p.support = List.ofFn (fun r : Fin (p.length + 1) ↦ p.getVert r.val) := by
    apply List.ext_getElem (by simp [p.length_support])
    intro i hi₁ hi₂
    have hle : i ≤ p.length := by have := p.length_support; omega
    rw [List.getElem_ofFn, p.getVert_eq_support_getElem hle]
  rw [hlist]
  have hofFn : ∀ (n : ℕ) (g : Fin n → W), (List.ofFn g).count x = #{r : Fin n | g r = x} := by
    intro n g; induction n with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ, List.count_cons, ih, Fin.card_filter_univ_succ]
      split_ifs <;> simp_all [add_comm]
  exact hofFn _ _

private lemma exists_eulerian_of_minimal_bicyclic {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj] (hconn : B.Connected)
    (hcard : #B.edgeFinset = Fintype.card W + 1) (hmindeg : ∀ v : W, 2 ≤ B.degree v) :
    ∃ (u₀ w₀ : W) (p : B.Walk u₀ w₀), p.IsEulerian ∧
      ((u₀ = w₀ ∧ B.degree u₀ = 4 ∧ ∀ x, x ≠ u₀ → B.degree x = 2) ∨
       (u₀ ≠ w₀ ∧ B.degree u₀ = 3 ∧ B.degree w₀ = 3 ∧
          ∀ x, x ≠ u₀ → x ≠ w₀ → B.degree x = 2)) := by
  have hsum_excess : ∑ v : W, (B.degree v - 2) = 2 := by
    have h1 : ∑ v : W, (B.degree v - 2) + ∑ _ : W, 2 = ∑ v : W, B.degree v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (hmindeg v)
    have h2 : ∑ _ : W, (2 : ℕ) = 2 * Fintype.card W := by simp [mul_comm]
    have hhand := B.sum_degrees_eq_twice_card_edges
    omega
  by_cases hex4 : ∃ u₀ : W, B.degree u₀ = 4
  · obtain ⟨u₀, hu₀⟩ := hex4
    have hrest : ∀ x : W, x ≠ u₀ → B.degree x = 2 := fun x hx ↦ by
      have hsplit := Finset.add_sum_erase Finset.univ (fun v : W ↦ B.degree v - 2)
        (Finset.mem_univ u₀)
      have hzero : ∑ v ∈ Finset.univ.erase u₀, (B.degree v - 2) = 0 := by omega
      have hx0 := (Finset.sum_eq_zero_iff.mp hzero) x (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)
      have := hmindeg x; omega
    have heven : ∀ x : W, Even (B.degree x) := fun x ↦ by
      by_cases hx : x = u₀
      · subst hx; rw [hu₀]; exact ⟨2, rfl⟩
      · rw [hrest x hx]; exact ⟨1, rfl⟩
    have hu₀_act : ¬ B.IsIsolated u₀ := fun hiso ↦ by
      have h0 : B.degree u₀ = 0 := by
        rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        exact fun w hw ↦ hiso w ((B.mem_neighborFinset u₀ w).mp hw)
      omega
    obtain ⟨p, hp⟩ := (exists_closed_isEulerian_iff (G := B) (u := u₀)).mpr
      ⟨hconn.isActiveConnected, heven, Or.inr hu₀_act⟩
    exact ⟨u₀, u₀, p, hp, Or.inl ⟨rfl, hu₀, hrest⟩⟩
  · push Not at hex4
    have hex_le1 : ∀ v : W, B.degree v - 2 ≤ 1 := fun v ↦ by
      have hle2 : B.degree v - 2 ≤ 2 := by
        have := Finset.single_le_sum (f := fun x : W ↦ B.degree x - 2)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
        omega
      have := hex4 v; have := hmindeg v; omega
    let oddS : Finset W := Finset.univ.filter (fun v ↦ B.degree v - 2 = 1)
    have hcard_odd : #oddS = 2 := by
      have hsum_eq : ∑ v : W, (B.degree v - 2) = #oddS := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have := hex_le1 v; split_ifs <;> omega
      omega
    obtain ⟨u₀, w₀, hne, hodd_eq⟩ := Finset.card_eq_two.mp hcard_odd
    have hu₀_deg : B.degree u₀ = 3 := by
      have := (Finset.mem_filter.mp (hodd_eq ▸ Finset.mem_insert_self u₀ {w₀})).2
      have := hmindeg u₀; omega
    have hw₀_deg : B.degree w₀ = 3 := by
      have hw₀_mem : w₀ ∈ oddS := hodd_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₀)
      have := (Finset.mem_filter.mp hw₀_mem).2
      have := hmindeg w₀; omega
    have hrest : ∀ x : W, x ≠ u₀ → x ≠ w₀ → B.degree x = 2 := fun x hxu hxw ↦ by
      have hnot : x ∉ oddS := by rw [hodd_eq]; simp [hxu, hxw]
      have hne1 : B.degree x - 2 ≠ 1 := fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have := hex_le1 x; have := hmindeg x; omega
    have hodd_set : {x : W | Odd (B.degree x)} = {u₀, w₀} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      by_cases hxu : x = u₀
      · subst hxu; rw [hu₀_deg]; simp only [true_or, iff_true]; exact ⟨1, rfl⟩
      · by_cases hxw : x = w₀
        · subst hxw; rw [hw₀_deg]; simp only [or_true, iff_true]; exact ⟨1, rfl⟩
        · simp [hxu, hxw, hrest x hxu hxw]
    obtain ⟨p, hp⟩ := (exists_open_isEulerian_iff (G := B) hne).mpr
      ⟨hconn.isActiveConnected, hodd_set⟩
    exact ⟨u₀, w₀, p, hp, Or.inr ⟨hne, hu₀_deg, hw₀_deg, hrest⟩⟩

private lemma exists_bicyclicTrailGraph_le_of_not_hasPseudoforestDensity {G : SimpleGraph V}
    (hnot : ¬ G.HasPseudoforestDensity) :
    ∃ (k : ℕ) (hk : 4 ≤ k) (f : Fin k ↪ V) (a b : Fin k),
      bicyclicTrailGraph (by omega) f a b ≤ G ∧
        (bicyclicTrailGraph (by omega) f a b).edgeSet.ncard = k + 1 := by
  classical
  obtain ⟨S, B, h4, hB_le, hB_conn, hB_ncard, hmindeg_nc⟩ :=
    not_hasPseudoforestDensity_iff_exists_bicyclic_subgraph.mp hnot
  set k : ℕ := S.card
  have hk0 : 0 < k := by omega
  have hmindeg : ∀ v : (S : Set V), 2 ≤ B.degree v := fun v ↦ by
    rw [← B.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
    exact hmindeg_nc v
  have hB_card_fin : #B.edgeFinset = Fintype.card (S : Set V) + 1 := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset, ← Nat.card_eq_fintype_card, natCard_coe_finset]
    exact hB_ncard
  obtain ⟨u₀, w₀, p, hp, hdeg_cases⟩ :=
    exists_eulerian_of_minimal_bicyclic hB_conn hB_card_fin hmindeg
  have hplen : p.length = k + 1 := by
    rw [← Walk.length_edges, ← List.toFinset_card_of_nodup hp.isTrail.edges_nodup]
    have hfin : p.edges.toFinset = B.edgeFinset := by ext e; simp [hp.mem_edges_iff]
    rw [hfin, hB_card_fin, ← Nat.card_eq_fintype_card, natCard_coe_finset]
  have hcount : ∀ x : (S : Set V),
      #{r : Fin (p.length + 1) | p.getVert r.val = x} * 2 =
        B.degree x + (if x = u₀ then 1 else 0) + (if x = w₀ then 1 else 0) := fun x ↦ by
    rw [← count_support_eq_card_filter_getVert, mul_comm, two_mul_count_support_eq,
      isEulerian_countP_edges_eq_degree hp]
  let lastIdx : Fin (p.length + 1) := ⟨p.length, Nat.lt_succ_self _⟩
  let zeroIdx : Fin (p.length + 1) := ⟨0, Nat.succ_pos _⟩
  have hget0 : p.getVert zeroIdx.val = u₀ := Walk.getVert_zero p
  have hgetLast : p.getVert lastIdx.val = w₀ := Walk.getVert_length p
  have hzero_ne_last : zeroIdx ≠ lastIdx := fun h ↦ by
    have := congrArg Fin.val h; dsimp [zeroIdx, lastIdx] at this; omega
  let s₀ : Finset (Fin (p.length + 1)) := Finset.univ.filter (fun r ↦ p.getVert r.val = u₀)
  have hzero_mem : zeroIdx ∈ s₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hget0⟩
  have hs₀_interior : ∃ r₀ : Fin (p.length + 1),
      r₀ ∈ s₀ ∧ r₀ ≠ zeroIdx ∧ r₀ ≠ lastIdx ∧
      ∀ r ∈ s₀, r = zeroIdx ∨ r = r₀ ∨ r = lastIdx := by
    rcases hdeg_cases with ⟨rfl, hu4, _⟩ | ⟨hne, hu3, _, _⟩
    · have hcard3 : #s₀ = 3 := by
        have hc := hcount u₀; change #s₀ * 2 = _ at hc; simp only [hu4, ↓reduceIte] at hc; omega
      have hlast_mem : lastIdx ∈ s₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgetLast⟩
      have hcard1 : #((s₀.erase zeroIdx).erase lastIdx) = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hzero_ne_last.symm, hlast_mem⟩),
          Finset.card_erase_of_mem hzero_mem, hcard3]
      obtain ⟨r₀, hr₀_eq⟩ := Finset.card_eq_one.mp hcard1
      have hr₀_mem : r₀ ∈ (s₀.erase zeroIdx).erase lastIdx := by rw [hr₀_eq]; simp
      refine ⟨r₀, (Finset.mem_erase.mp (Finset.mem_erase.mp hr₀_mem).2).2,
        (Finset.mem_erase.mp (Finset.mem_erase.mp hr₀_mem).2).1,
        (Finset.mem_erase.mp hr₀_mem).1, fun r hr ↦ ?_⟩
      by_cases h1 : r = zeroIdx
      · exact Or.inl h1
      · by_cases h2 : r = lastIdx
        · exact Or.inr (Or.inr h2)
        · have : r ∈ (s₀.erase zeroIdx).erase lastIdx :=
            Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hr⟩⟩
          rw [hr₀_eq, Finset.mem_singleton] at this; exact Or.inr (Or.inl this)
    · have hcard2 : #s₀ = 2 := by
        have hc := hcount u₀; change #s₀ * 2 = _ at hc
        simp only [hu3, ↓reduceIte, hne] at hc; omega
      have hcard1 : #(s₀.erase zeroIdx) = 1 := by rw [Finset.card_erase_of_mem hzero_mem, hcard2]
      obtain ⟨r₀, hr₀_eq⟩ := Finset.card_eq_one.mp hcard1
      have hr₀_mem : r₀ ∈ s₀.erase zeroIdx := by rw [hr₀_eq]; simp
      have hr₀_s₀ : r₀ ∈ s₀ := (Finset.mem_erase.mp hr₀_mem).2
      have hr₀_ne_last : r₀ ≠ lastIdx := fun h ↦ by
        have hval := (Finset.mem_filter.mp hr₀_s₀).2; rw [h, hgetLast] at hval; exact hne hval.symm
      refine ⟨r₀, hr₀_s₀, (Finset.mem_erase.mp hr₀_mem).1, hr₀_ne_last, fun r hr ↦ ?_⟩
      by_cases h1 : r = zeroIdx
      · exact Or.inl h1
      · have : r ∈ s₀.erase zeroIdx := Finset.mem_erase.mpr ⟨h1, hr⟩
        rw [hr₀_eq, Finset.mem_singleton] at this; exact Or.inr (Or.inl this)
  obtain ⟨r₀, hr₀_s₀, hr₀_ne0, hr₀_neLast, hr₀_all⟩ := hs₀_interior
  have hr₀_pos : 0 < r₀.val := Nat.pos_of_ne_zero fun h ↦ hr₀_ne0 (Fin.ext h)
  have hr₀_lt : r₀.val < k + 1 := by
    have := r₀.2; have hne_val : r₀.val ≠ p.length := fun h ↦ hr₀_neLast (Fin.ext h); omega
  let a : Fin k := ⟨r₀.val - 1, by omega⟩
  let idx : Fin k → Fin (p.length + 1) := fun i ↦
    if i.val < a.val + 1 then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
  have hidx_inj : Function.Injective idx := fun i j hij ↦ by
    dsimp [idx] at hij
    split_ifs at hij <;> exact Fin.ext (by have := congrArg Fin.val hij; dsimp at this; omega)
  have hidx_ne_r₀ : ∀ i : Fin k, idx i ≠ r₀ := fun i h ↦ by
    have hv := congrArg Fin.val h; dsimp only [idx, a] at hv
    split_ifs at hv <;> simp only at hv <;> omega
  have hidx_ne_last : ∀ i : Fin k, idx i ≠ lastIdx := fun i h ↦ by
    have hv := congrArg Fin.val h; dsimp only [idx, lastIdx, a] at hv
    split_ifs at hv <;> simp only at hv <;> omega
  let g : Fin k → (S : Set V) := fun i ↦ p.getVert (idx i).val
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    by_contra hne_ij
    have hidx_ne : idx i ≠ idx j := fun h ↦ hne_ij (hidx_inj h)
    let sx : Finset (Fin (p.length + 1)) := Finset.univ.filter (fun r ↦ p.getVert r.val = g i)
    have hmem_i : idx i ∈ sx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hmem_j : idx j ∈ sx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.symm⟩
    by_cases hxu : g i = u₀
    · have hmi : idx i ∈ s₀ := by simpa [sx, s₀, hxu] using hmem_i
      have hmj : idx j ∈ s₀ := by simpa [sx, s₀, hxu] using hmem_j
      rcases hr₀_all (idx i) hmi with hi0 | hir | hil
      · rcases hr₀_all (idx j) hmj with hj0 | hjr | hjl
        · exact hidx_ne (hi0.trans hj0.symm)
        · exact hidx_ne_r₀ j hjr
        · exact hidx_ne_last j hjl
      · exact hidx_ne_r₀ i hir
      · exact hidx_ne_last i hil
    · rcases hdeg_cases with ⟨rfl, _, hrest⟩ | ⟨hne_uw, _, hw3, hrest⟩
      · have hcard1 : #sx = 1 := by
          have hc := hcount (g i); change #sx * 2 = _ at hc
          simp only [hrest (g i) hxu, hxu, ↓reduceIte] at hc; omega
        exact hidx_ne (Finset.card_le_one.mp hcard1.le _ hmem_i _ hmem_j)
      · by_cases hxw : g i = w₀
        · have hcard2 : #sx = 2 := by
            have hc := hcount (g i); change #sx * 2 = _ at hc
            rw [hxw, hw3] at hc; simp only [hne_uw.symm, ↓reduceIte] at hc; omega
          have hmem_last : lastIdx ∈ sx :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgetLast.trans hxw.symm⟩
          have hsub3 : ({idx i, idx j, lastIdx} : Finset (Fin (p.length + 1))) ⊆ sx := by
            intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl | rfl <;> assumption
          have hcard3 : #({idx i, idx j, lastIdx} : Finset (Fin (p.length + 1))) = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hidx_ne_last j]
            · simp [hidx_ne, hidx_ne_last i]
          have := Finset.card_le_card hsub3; omega
        · have hcard1 : #sx = 1 := by
            have hc := hcount (g i); change #sx * 2 = _ at hc
            simp only [hrest (g i) hxu hxw, hxu, hxw, ↓reduceIte] at hc; omega
          exact hidx_ne (Finset.card_le_one.mp hcard1.le _ hmem_i _ hmem_j)
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hg_inj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, natCard_coe_finset]⟩
  obtain ⟨b, hb⟩ := hg_bij.2 w₀
  let f : Fin k ↪ V := ⟨fun i ↦ (g i).1, fun _ _ h ↦ hg_inj (Subtype.ext h)⟩
  have hv_eq : ∀ r : Fin (k + 2), bicyclicTrailVertex hk0 f a b r = (p.getVert r.val).1 := by
    intro r; unfold bicyclicTrailVertex
    split_ifs with h1 h2 h3
    · have hidx_r : (idx ⟨r.val, by omega⟩).val = r.val := by dsimp [idx]; rw [ite_eq_left h1]
      change (p.getVert (idx ⟨r.val, by omega⟩).val).1 = _; rw [hidx_r]
    · have hidx0 : (idx ⟨0, hk0⟩).val = 0 := by dsimp only [idx]; rw [ite_eq_left (Nat.succ_pos _)]
      have hr_eq : r.val = r₀.val := by dsimp [a] at h2; omega
      have hget_r₀ : p.getVert r₀.val = u₀ := (Finset.mem_filter.mp hr₀_s₀).2
      change (p.getVert (idx ⟨0, hk0⟩).val).1 = _; rw [hidx0, Walk.getVert_zero, hr_eq, hget_r₀]
    · have hidx_r : (idx ⟨r.val - 1, by omega⟩).val = r.val := by
        dsimp only [idx]; rw [ite_eq_right (by omega : ¬ r.val - 1 < a.val + 1)]; dsimp only; omega
      change (p.getVert (idx ⟨r.val - 1, by omega⟩).val).1 = _; rw [hidx_r]
    · have hr_last : r.val = p.length := by omega
      change (g b).1 = _; rw [hb, hr_last, Walk.getVert_length]
  have hedge_range :
      (Set.range fun r : Fin (k + 1) ↦
        s(bicyclicTrailVertex hk0 f a b ⟨r.val, by omega⟩,
          bicyclicTrailVertex hk0 f a b ⟨r.val + 1, by omega⟩)) =
        Sym2.map Subtype.val '' B.edgeSet := by
    rw [← hp.edgeSet_eq, walk_edgeSet_eq_range_getVert]
    ext e; simp only [Set.mem_range, Set.mem_image, hv_eq]; constructor
    · rintro ⟨r, rfl⟩
      exact ⟨s(p.getVert r.val, p.getVert (r.val + 1)), ⟨⟨r.val, by omega⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨r, rfl⟩, rfl⟩; exact ⟨⟨r.val, by omega⟩, rfl⟩
  have hdisj_diag : Disjoint (Sym2.map Subtype.val '' B.edgeSet) Sym2.diagSet := by
    rw [Set.disjoint_left]
    rintro _ ⟨e', he', rfl⟩ hdiag
    induction e' using Sym2.ind with | _ x y =>
    exact B.not_isDiag_of_mem_edgeSet he'
      (Sym2.mk_isDiag_iff.mpr (Subtype.ext (Sym2.mk_isDiag_iff.mp hdiag)))
  have htrail_edges : (bicyclicTrailGraph hk0 f a b).edgeSet =
      Sym2.map Subtype.val '' B.edgeSet := by
    rw [bicyclicTrailGraph, edgeSet_fromEdgeSet, hedge_range, hdisj_diag.sdiff_eq_left]
  refine ⟨k, h4, f, a, b, ?_, ?_⟩
  · rw [← edgeSet_subset_edgeSet, htrail_edges]
    rintro _ ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ x y => exact hB_le he'
  · rw [htrail_edges, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      hB_ncard]

end MinimalBicyclic

/-! ### 3. Subcritical Erdős–Rényi Pseudoforest Theorem and Diamond Lower Bound -/

section SubcriticalER

private lemma sum_sq_mul_pow_identity (r : ℝ) (N : ℕ) :
    (1 - r) ^ 3 * ∑ k ∈ Finset.range (N + 1), (k : ℝ) ^ 2 * r ^ k =
      r + r ^ 2 - r ^ (N + 1) * ((N : ℝ) ^ 2 * (1 - r) ^ 2 + 2 * (N : ℝ) * (1 - r) + 1 + r) := by
  induction N with
  | zero => simp; ring
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma sum_sq_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (k : ℝ) ^ 2 * r ^ k ≤ 2 * r / (1 - r) ^ 3 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [le_div_iff₀ (pow_pos h1r 3), mul_comm _ ((1 - r) ^ 3), sum_sq_mul_pow_identity]
  have hrem : 0 ≤ r ^ (N + 1) * ((N : ℝ) ^ 2 * (1 - r) ^ 2 + 2 * (N : ℝ) * (1 - r) + 1 + r) :=
    mul_nonneg (pow_nonneg hr0 _) (by positivity)
  have hr2 : r ^ 2 ≤ r := by nlinarith
  linarith

/-- **Subcritical Erdős–Rényi pseudoforest upper bound** (sharp `n * q ^ 2` form): for any finite
vertex type `V` and edge probability `q : unitInterval` with `Fintype.card V * (q : ℝ) < 1`,
the probability that `G(V, q)` is not a pseudoforest is at most
`2 * Fintype.card V * q ^ 2 / (1 - Fintype.card V * q) ^ 3`. -/
theorem binomialRandom_real_not_hasPseudoforestDensity_le_mul_sq {V : Type*} [Fintype V]
    (q : unitInterval) (hq : (Fintype.card V : ℝ) * (q : ℝ) < 1) :
    (G(V, q)).real {G : SimpleGraph V | ¬ G.HasPseudoforestDensity} ≤
      2 * (Fintype.card V : ℝ) * (q : ℝ) ^ 2 / (1 - (Fintype.card V : ℝ) * (q : ℝ)) ^ 3 := by
  classical
  set n : ℕ := Fintype.card V
  have hcov : {G | ¬ G.HasPseudoforestDensity} ⊆
      ⋃ k ∈ Finset.Icc 4 n, ⋃ (_ : 4 ≤ k),
        ⋃ t ∈ (Finset.univ : Finset ((Fin k ↪ V) × Fin k × Fin k)).filter
          (fun t ↦ (bicyclicTrailGraph (by omega) t.1 t.2.1 t.2.2).edgeSet.ncard = k + 1),
          {G : SimpleGraph V | bicyclicTrailGraph (by omega) t.1 t.2.1 t.2.2 ≤ G} := by
    intro G hG
    obtain ⟨k, hk4, f, a, b, hle, hcard⟩ :=
      exists_bicyclicTrailGraph_le_of_not_hasPseudoforestDensity hG
    have hk_le : k ≤ n := by simpa [n] using Fintype.card_le_of_injective f f.injective
    simp only [Set.mem_iUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq]
    exact ⟨k, ⟨hk4, hk_le⟩, hk4, (f, a, b), hcard, hle⟩
  have h1 := (measureReal_mono (μ := G(V, q)) hcov (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ _)
  have hterm : ∀ k ∈ Finset.Icc 4 n,
      (G(V, q)).real
          (⋃ (_ : 4 ≤ k),
            ⋃ t ∈ (Finset.univ : Finset ((Fin k ↪ V) × Fin k × Fin k)).filter
              (fun t ↦ (bicyclicTrailGraph (by omega) t.1 t.2.1 t.2.2).edgeSet.ncard = k + 1),
              {G | bicyclicTrailGraph (by omega) t.1 t.2.1 t.2.2 ≤ G}) ≤
        (k : ℝ) ^ 2 * ((n : ℝ) * (q : ℝ)) ^ k * (q : ℝ) := by
    intro k hk
    have hk4 : 4 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk0 : 0 < k := by omega
    set Sk := (Finset.univ : Finset ((Fin k ↪ V) × Fin k × Fin k)).filter
      (fun t ↦ (bicyclicTrailGraph hk0 t.1 t.2.1 t.2.2).edgeSet.ncard = k + 1)
    have hinner :
        (⋃ (_ : 4 ≤ k),
          ⋃ t ∈ (Finset.univ : Finset ((Fin k ↪ V) × Fin k × Fin k)).filter
            (fun t ↦ (bicyclicTrailGraph (by omega) t.1 t.2.1 t.2.2).edgeSet.ncard = k + 1),
            {G | bicyclicTrailGraph (by omega) t.1 t.2.1 t.2.2 ≤ G}) =
        ⋃ t ∈ Sk, {G | bicyclicTrailGraph hk0 t.1 t.2.1 t.2.2 ≤ G} := by simp [hk4, Sk]
    rw [hinner]
    have hbound1 : (G(V, q)).real (⋃ t ∈ Sk, {G | bicyclicTrailGraph hk0 t.1 t.2.1 t.2.2 ≤ G}) ≤
        (#Sk : ℝ) * (q : ℝ) ^ (k + 1) := by
      refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
      rw [Finset.sum_congr rfl fun t ht ↦ by
        rw [binomialRandom_real_le q (Set.toFinite _), (Finset.mem_filter.mp ht).2]]
      simp
    have hcard_Sk : (#Sk : ℝ) ≤ (k : ℝ) ^ 2 * (n : ℝ) ^ k := by
      exact_mod_cast calc #Sk ≤ Fintype.card ((Fin k ↪ V) × Fin k × Fin k) :=
            Finset.card_filter_le _ _
        _ = n.descFactorial k * (k * k) := by
            simp [Fintype.card_prod, Fintype.card_embedding_eq, n]
        _ ≤ n ^ k * (k * k) := Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow n k)
        _ = k ^ 2 * n ^ k := by ring
    calc _ ≤ (#Sk : ℝ) * (q : ℝ) ^ (k + 1) := hbound1
      _ ≤ ((k : ℝ) ^ 2 * (n : ℝ) ^ k) * (q : ℝ) ^ (k + 1) :=
          mul_le_mul_of_nonneg_right hcard_Sk (pow_nonneg (unitInterval.nonneg q) _)
      _ = (k : ℝ) ^ 2 * ((n : ℝ) * (q : ℝ)) ^ k * (q : ℝ) := by rw [mul_pow, pow_succ]; ring
  have hsum_le : ∑ k ∈ Finset.Icc 4 n, (k : ℝ) ^ 2 * ((n : ℝ) * (q : ℝ)) ^ k * (q : ℝ) ≤
      (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2 * ((n : ℝ) * (q : ℝ)) ^ k) * (q : ℝ) := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))
        fun _ _ _ ↦ mul_nonneg (sq_nonneg _)
          (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (unitInterval.nonneg q)) _))
      (unitInterval.nonneg q)
  have hgeo := sum_sq_mul_pow_le (r := (n : ℝ) * (q : ℝ))
    (mul_nonneg (Nat.cast_nonneg n) (unitInterval.nonneg q)) hq n
  calc (G(V, q)).real {G | ¬ G.HasPseudoforestDensity}
      ≤ ∑ k ∈ Finset.Icc 4 n, (k : ℝ) ^ 2 * ((n : ℝ) * (q : ℝ)) ^ k * (q : ℝ) :=
        h1.trans (Finset.sum_le_sum hterm)
    _ ≤ (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2 * ((n : ℝ) * (q : ℝ)) ^ k) * (q : ℝ) := hsum_le
    _ ≤ (2 * ((n : ℝ) * (q : ℝ)) / (1 - (n : ℝ) * (q : ℝ)) ^ 3) * (q : ℝ) :=
        mul_le_mul_of_nonneg_right hgeo (unitInterval.nonneg q)
    _ = 2 * (n : ℝ) * (q : ℝ) ^ 2 / (1 - (n : ℝ) * (q : ℝ)) ^ 3 := by ring

/-- **Frieze–Karoński Lemma 2.10 (finite-volume upper bound)**: for any nonempty finite vertex type
`V` and `q : unitInterval` with `Fintype.card V * (q : ℝ) < 1`,
`(G(V, q)).real {G | ¬ G.HasPseudoforestDensity} ≤ 2 / ((1 - Fintype.card V * q) ^ 3 * card V)`. -/
theorem binomialRandom_real_not_hasPseudoforestDensity_le {V : Type*} [Fintype V] [Nonempty V]
    (q : unitInterval) (hq : (Fintype.card V : ℝ) * (q : ℝ) < 1) :
    (G(V, q)).real {G : SimpleGraph V | ¬ G.HasPseudoforestDensity} ≤
      2 / ((1 - (Fintype.card V : ℝ) * (q : ℝ)) ^ 3 * (Fintype.card V : ℝ)) := by
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1q : (0 : ℝ) < 1 - (Fintype.card V : ℝ) * (q : ℝ) := sub_pos.mpr hq
  have hnq_nn : 0 ≤ (Fintype.card V : ℝ) * (q : ℝ) := mul_nonneg hn.le (unitInterval.nonneg q)
  have hnq_sq : ((Fintype.card V : ℝ) * (q : ℝ)) ^ 2 ≤ 1 := by nlinarith
  refine (binomialRandom_real_not_hasPseudoforestDensity_le_mul_sq q hq).trans ?_
  rw [div_le_div_iff₀ (pow_pos h1q 3) (mul_pos (pow_pos h1q 3) hn)]
  have hmul := mul_le_mul_of_nonneg_right hnq_sq (pow_nonneg h1q.le 3)
  linarith [show 2 * (Fintype.card V : ℝ) * (q : ℝ) ^ 2 *
      ((1 - (Fintype.card V : ℝ) * (q : ℝ)) ^ 3 * (Fintype.card V : ℝ)) =
      2 * (((Fintype.card V : ℝ) * (q : ℝ)) ^ 2 *
        (1 - (Fintype.card V : ℝ) * (q : ℝ)) ^ 3) by ring]

/-- **Frieze–Karoński Lemma 2.10 (finite-volume pseudoforest lower bound)**: for any nonempty finite
vertex type `V` and `q : unitInterval` with `Fintype.card V * (q : ℝ) < 1`,
`1 - 2 / ((1 - Fintype.card V * q) ^ 3 * card V)` bounds `(G(V, q)).real HasPseudoforestDensity`
from below. -/
theorem one_sub_le_binomialRandom_real_hasPseudoforestDensity {V : Type*} [Fintype V] [Nonempty V]
    (q : unitInterval) (hq : (Fintype.card V : ℝ) * (q : ℝ) < 1) :
    1 - 2 / ((1 - (Fintype.card V : ℝ) * (q : ℝ)) ^ 3 * (Fintype.card V : ℝ)) ≤
      (G(V, q)).real {G : SimpleGraph V | G.HasPseudoforestDensity} := by
  have hm : MeasurableSet {G : SimpleGraph V | G.HasPseudoforestDensity} :=
    (Set.toFinite _).measurableSet
  have hprob : (G(V, q)).real {G | ¬ G.HasPseudoforestDensity} =
      1 - (G(V, q)).real {G | G.HasPseudoforestDensity} := by
    rw [show {G : SimpleGraph V | ¬ G.HasPseudoforestDensity} =
        {G | G.HasPseudoforestDensity}ᶜ from rfl, probReal_compl_eq_one_sub hm]
  linarith [binomialRandom_real_not_hasPseudoforestDensity_le q hq]

/-- **Frieze–Karoński Lemma 2.10 (asymptotic failure probability)**: if `q : ℕ → unitInterval`
satisfies `(1 - n * q n) ^ 3 * n → ∞` (equivalently `n * q n ≤ 1 - ω(n ^ (-1/3))`), then the
probability that `G(Fin n, q n)` fails to be a pseudoforest tends to `0`. -/
theorem tendsto_binomialRandom_real_not_hasPseudoforestDensity_zero {q : ℕ → unitInterval}
    (hq : Tendsto (fun n : ℕ ↦ (1 - (n : ℝ) * (q n : ℝ)) ^ 3 * (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, q n)).real {G | ¬ G.HasPseudoforestDensity}) atTop (𝓝 0) := by
  have hbound_zero :
      Tendsto (fun n : ℕ ↦ 2 / ((1 - (n : ℝ) * (q n : ℝ)) ^ 3 * (n : ℝ))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hq).const_mul (2 : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hbound_zero
  filter_upwards [hq.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with n hn
  have hn_pos : 0 < n := by
    by_contra h0; have : n = 0 := by omega
    subst this; simp at hn
  have h1q_pos : 0 < (1 - (n : ℝ) * (q n : ℝ)) ^ 3 := pos_of_mul_pos_left hn (Nat.cast_nonneg n)
  have hlt1 : (n : ℝ) * (q n : ℝ) < 1 := by
    by_contra hge
    have : (1 - (n : ℝ) * (q n : ℝ)) ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) (by linarith)
    linarith
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  simpa [Fintype.card_fin] using
    binomialRandom_real_not_hasPseudoforestDensity_le (V := Fin n) (q n)
      (by simpa [Fintype.card_fin] using hlt1)

/-- **Frieze–Karoński Lemma 2.10 (asymptotic pseudoforest probability)**: if `q : ℕ → unitInterval`
satisfies `(1 - n * q n) ^ 3 * n → ∞` (equivalently `n * q n ≤ 1 - ω(n ^ (-1/3))`), then
`G(Fin n, q n)` is a pseudoforest with probability tending to `1`. -/
theorem tendsto_binomialRandom_real_hasPseudoforestDensity_one {q : ℕ → unitInterval}
    (hq : Tendsto (fun n : ℕ ↦ (1 - (n : ℝ) * (q n : ℝ)) ^ 3 * (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, q n)).real {G | G.HasPseudoforestDensity}) atTop (𝓝 1) := by
  have heq : (fun n : ℕ ↦ (G(Fin n, q n)).real {G | G.HasPseudoforestDensity}) =
      fun n : ℕ ↦ 1 - (G(Fin n, q n)).real {G | ¬ G.HasPseudoforestDensity} := by
    funext n
    have hm : MeasurableSet {G : SimpleGraph (Fin n) | G.HasPseudoforestDensity} :=
      (Set.toFinite _).measurableSet
    rw [show {G : SimpleGraph (Fin n) | ¬ G.HasPseudoforestDensity} =
        {G | G.HasPseudoforestDensity}ᶜ from rfl, probReal_compl_eq_one_sub hm]; ring
  rw [heq]
  simpa using
    tendsto_const_nhds.sub (tendsto_binomialRandom_real_not_hasPseudoforestDensity_zero hq)

/-! #### Second-Moment Diamond Lower Bound and Sharpness Counterexample -/

private def diamondTemplate : Finset (Sym2 (Fin 4)) :=
  {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3)}

private def diamondEdgeSet {V : Type*} (f : Fin 4 ↪ V) : Set (Sym2 V) :=
  Sym2.map f '' (diamondTemplate : Set (Sym2 (Fin 4)))

private def diamondGraph {V : Type*} (f : Fin 4 ↪ V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (diamondEdgeSet f)

private lemma diamondGraph_edgeSet {V : Type*} (f : Fin 4 ↪ V) :
    (diamondGraph f).edgeSet = diamondEdgeSet f := by
  rw [diamondGraph, edgeSet_fromEdgeSet]
  refine Disjoint.sdiff_eq_left (Set.disjoint_left.mpr fun _ he hdiag ↦ ?_)
  rcases he with ⟨e', he', rfl⟩
  induction e' using Sym2.ind with | _ a b =>
  have hab : a = b := f.injective (Sym2.mk_isDiag_iff.mp hdiag)
  subst hab; fin_cases a <;> simp [diamondTemplate] at he'

private lemma diamondGraph_edgeSet_finite {V : Type*} (f : Fin 4 ↪ V) :
    (diamondGraph f).edgeSet.Finite := by
  rw [diamondGraph_edgeSet]; exact (diamondTemplate.finite_toSet).image _

private lemma diamondGraph_ncard_edgeSet {V : Type*} (f : Fin 4 ↪ V) :
    (diamondGraph f).edgeSet.ncard = 5 := by
  rw [diamondGraph_edgeSet, diamondEdgeSet,
    Set.ncard_image_of_injective _ (Sym2.map.injective f.injective), Set.ncard_coe_finset]
  decide

private lemma not_hasPseudoforestDensity_of_diamondGraph_le {V : Type*} {f : Fin 4 ↪ V}
    {G : SimpleGraph V} (hle : diamondGraph f ≤ G) : ¬ G.HasPseudoforestDensity := by
  classical
  intro hG
  let S : Finset V := Finset.univ.image f
  have hScard : S.card = 4 := by rw [Finset.card_image_of_injective _ f.injective]; simp
  have hsub : diamondEdgeSet f ⊆ Sym2.map Subtype.val '' (G.induce (S : Set V)).edgeSet := by
    rintro _ ⟨e', he', rfl⟩
    have heG : Sym2.map f e' ∈ G.edgeSet :=
      edgeSet_mono hle (by rw [diamondGraph_edgeSet]; exact ⟨e', he', rfl⟩)
    induction e' using Sym2.ind with | _ a b =>
    exact ⟨s(⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩,
      ⟨f b, Finset.mem_image_of_mem f (Finset.mem_univ b)⟩), heG, rfl⟩
  have h5 : 5 ≤ (G.induce (S : Set V)).edgeSet.ncard := by
    rw [← Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      ← diamondGraph_ncard_edgeSet f, diamondGraph_edgeSet]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have h4 := hG S; omega

private lemma diamondGraph_sup_ncard_ge {V : Type*} [DecidableEq V] (f g : Fin 4 ↪ V) :
    10 - min 5 ((#(Finset.univ.image f ∩ Finset.univ.image g)).choose 2) ≤
      (diamondGraph f ⊔ diamondGraph g).edgeSet.ncard := by
  classical
  have hfin_f := diamondGraph_edgeSet_finite f
  have hfin_g := diamondGraph_edgeSet_finite g
  have hadd := Set.ncard_union_add_ncard_inter (diamondGraph f).edgeSet (diamondGraph g).edgeSet
    hfin_f hfin_g
  rw [← edgeSet_sup, diamondGraph_ncard_edgeSet, diamondGraph_ncard_edgeSet] at hadd
  have hinter_le5 : ((diamondGraph f).edgeSet ∩ (diamondGraph g).edgeSet).ncard ≤ 5 := by
    rw [← diamondGraph_ncard_edgeSet f]
    exact Set.ncard_le_ncard Set.inter_subset_left hfin_f
  set U : Finset V := Finset.univ.image f ∩ Finset.univ.image g
  have hinter_sub : (diamondGraph f).edgeSet ∩ (diamondGraph g).edgeSet ⊆
      Sym2.map Subtype.val '' (Sym2.diagSetᶜ : Set (Sym2 (U : Set V))) := by
    rintro e ⟨hef, heg⟩
    have hnd : ¬ e.IsDiag := (diamondGraph f).not_isDiag_of_mem_edgeSet hef
    have hmem_emb : ∀ (h : Fin 4 ↪ V), e ∈ (diamondGraph h).edgeSet →
        ∀ x ∈ e, x ∈ Finset.univ.image h := fun h heh x hx ↦ by
      rw [diamondGraph_edgeSet] at heh
      rcases heh with ⟨e', _, rfl⟩
      induction e' using Sym2.ind with | _ a b =>
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
        exact Finset.mem_image_of_mem h (Finset.mem_univ _)
    induction e using Sym2.ind with | _ u v =>
    exact ⟨s(⟨u, Finset.mem_inter.mpr ⟨hmem_emb f hef u (Sym2.mem_mk_left _ _),
        hmem_emb g heg u (Sym2.mem_mk_left _ _)⟩⟩,
      ⟨v, Finset.mem_inter.mpr ⟨hmem_emb f hef v (Sym2.mem_mk_right _ _),
        hmem_emb g heg v (Sym2.mem_mk_right _ _)⟩⟩), by simpa [Subtype.ext_iff] using hnd, rfl⟩
  have hinter_le_choose :
      ((diamondGraph f).edgeSet ∩ (diamondGraph g).edgeSet).ncard ≤ (#U).choose 2 := by
    have htop : (Sym2.map Subtype.val '' (Sym2.diagSetᶜ : Set (Sym2 (U : Set V)))).ncard =
        (#U).choose 2 := by
      rw [Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
        ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Sym2.card_diagSet_compl,
        ← Nat.card_eq_fintype_card, natCard_coe_finset]
    rw [← htop]; exact Set.ncard_le_ncard hinter_sub (Set.toFinite _)
  omega

private lemma card_filter_inter_image_eq {V : Type*} [Fintype V] [DecidableEq V]
    (f : Fin 4 ↪ V) (m : ℕ) :
    #((Finset.univ : Finset (Fin 4 ↪ V)).filter
        (fun g : Fin 4 ↪ V ↦ #(Finset.univ.image f ∩ Finset.univ.image (⇑g)) = m)) ≤
      (4).choose m * (4).descFactorial m * (Fintype.card V) ^ (4 - m) := by
  classical
  set A : Finset V := Finset.univ.image f
  have hAcard : #A = 4 := by rw [Finset.card_image_of_injective _ f.injective]; simp
  set S := (Finset.univ : Finset (Fin 4 ↪ V)).filter
    (fun g : Fin 4 ↪ V ↦ #(A ∩ Finset.univ.image (⇑g)) = m)
  let Jof : (Fin 4 ↪ V) → Finset (Fin 4) := fun g ↦ Finset.univ.filter (fun i ↦ g i ∈ A)
  have hJcard : ∀ g ∈ S, #(Jof g) = m := fun g hg ↦ by
    have himg : (Jof g).image (⇑g) = A ∩ Finset.univ.image (⇑g) := by
      ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter, Jof]
      exact ⟨fun ⟨i, hiA, h⟩ ↦ ⟨h ▸ hiA, i, h⟩, fun ⟨hvA, i, h⟩ ↦ ⟨i, h.symm ▸ hvA, h⟩⟩
    rw [← Finset.card_image_of_injective (Jof g) g.injective, himg, (Finset.mem_filter.mp hg).2]
  have hpart : S ⊆ ((Finset.univ : Finset (Fin 4)).powersetCard m).biUnion
      (fun J ↦ S.filter (fun g ↦ Jof g = J)) := fun g hg ↦
    Finset.mem_biUnion.mpr ⟨Jof g, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      hJcard g hg⟩, Finset.mem_filter.mpr ⟨hg, rfl⟩⟩
  have hfib : ∀ J ∈ (Finset.univ : Finset (Fin 4)).powersetCard m,
      #(S.filter (fun g ↦ Jof g = J)) ≤ (4).descFactorial m * (Fintype.card V) ^ (4 - m) := by
    intro J hJ
    have hJm : #J = m := (Finset.mem_powersetCard.mp hJ).2
    let mapG : {g : Fin 4 ↪ V // g ∈ S.filter (fun g ↦ Jof g = J)} →
        ((J : Set (Fin 4)) ↪ (A : Set V)) × (((Jᶜ : Finset (Fin 4)) : Set (Fin 4)) → V) :=
      fun ⟨g, hg⟩ ↦
        (⟨fun i ↦ ⟨g i.1, (Finset.mem_filter.mp
            (show i.1 ∈ Jof g from (Finset.mem_filter.mp hg).2 ▸ i.2)).2⟩,
          fun _ _ hij ↦ Subtype.ext (g.injective (congrArg Subtype.val hij))⟩, fun i ↦ g i.1)
    have hmapG_inj : Function.Injective mapG := by
      rintro ⟨g₁, _⟩ ⟨g₂, _⟩ h; apply Subtype.ext; ext i
      by_cases hi : i ∈ J
      · exact congrArg (fun p ↦ (p.1 ⟨i, hi⟩).1) h
      · exact congrArg (fun p ↦ p.2 ⟨i, Finset.mem_compl.mpr hi⟩) h
    have hcard_le := Fintype.card_le_of_injective mapG hmapG_inj
    have hcJ : Fintype.card (J : Set (Fin 4)) = m := by
      rw [← Nat.card_eq_fintype_card, natCard_coe_finset, hJm]
    have hcA : Fintype.card (A : Set V) = 4 := by
      rw [← Nat.card_eq_fintype_card, natCard_coe_finset, hAcard]
    have hcJc : Fintype.card ((Jᶜ : Finset (Fin 4)) : Set (Fin 4)) = 4 - m := by
      rw [← Nat.card_eq_fintype_card, natCard_coe_finset, Finset.card_compl, Fintype.card_fin, hJm]
    rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fun,
      hcA, hcJ, hcJc] at hcard_le
    exact hcard_le
  have h1 : #S ≤ ∑ J ∈ (Finset.univ : Finset (Fin 4)).powersetCard m,
      #(S.filter (fun g ↦ Jof g = J)) :=
    (Finset.card_le_card hpart).trans Finset.card_biUnion_le
  have h2 : ∑ J ∈ (Finset.univ : Finset (Fin 4)).powersetCard m,
      #(S.filter (fun g ↦ Jof g = J)) ≤
      (4).choose m * (4).descFactorial m * (Fintype.card V) ^ (4 - m) := by
    refine (Finset.sum_le_sum hfib).trans_eq ?_
    simp [Finset.card_powersetCard, mul_assoc]
  exact h1.trans h2

private lemma diamond_fiber_sum_le {V : Type*} [Fintype V] [DecidableEq V] (q : unitInterval)
    (f : Fin 4 ↪ V) (m : ℕ) :
    ∑ g ∈ (Finset.univ : Finset (Fin 4 ↪ V)).filter
        (fun g : Fin 4 ↪ V ↦ #(Finset.univ.image f ∩ Finset.univ.image (⇑g)) = m),
        (G(V, q)).real ({G | diamondGraph f ≤ G} ∩ {G | diamondGraph g ≤ G}) ≤
      (#((Finset.univ : Finset (Fin 4 ↪ V)).filter
        (fun g : Fin 4 ↪ V ↦ #(Finset.univ.image f ∩ Finset.univ.image (⇑g)) = m)) : ℝ) *
        (q : ℝ) ^ (10 - min 5 (m.choose 2)) := by
  calc _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin 4 ↪ V)).filter
          (fun g : Fin 4 ↪ V ↦ #(Finset.univ.image f ∩ Finset.univ.image (⇑g)) = m),
          (q : ℝ) ^ (10 - min 5 (m.choose 2)) :=
        Finset.sum_le_sum fun g hg ↦ by
          have hset : {G : SimpleGraph V | diamondGraph f ≤ G} ∩
              {G : SimpleGraph V | diamondGraph g ≤ G} =
              {G : SimpleGraph V | diamondGraph f ⊔ diamondGraph g ≤ G} := by
            ext G; simp [sup_le_iff]
          rw [hset, binomialRandom_real_le q (Set.toFinite _), ← (Finset.mem_filter.mp hg).2]
          exact pow_le_pow_of_le_one (unitInterval.nonneg q) (unitInterval.le_one q)
            (diamondGraph_sup_ncard_ge f g)
    _ = _ := by simp

/-- **Second-moment diamond lower bound**: for any finite vertex type `V` with `4 ≤ Fintype.card V`
and `q : unitInterval` satisfying `Fintype.card V * (q : ℝ) ≤ 1`, the probability that `G(V, q)`
fails to be a pseudoforest is at least `((Fintype.card V).descFactorial 4 : ℝ) * q ^ 5 / 54`. -/
theorem binomialRandom_real_not_hasPseudoforestDensity_ge_diamond {V : Type*} [Fintype V]
    (h4 : 4 ≤ Fintype.card V) (q : unitInterval) (hq : (Fintype.card V : ℝ) * (q : ℝ) ≤ 1) :
    ((Fintype.card V).descFactorial 4 : ℝ) * (q : ℝ) ^ 5 / 54 ≤
      (G(V, q)).real {G : SimpleGraph V | ¬ G.HasPseudoforestDensity} := by
  classical
  set n : ℕ := Fintype.card V
  by_cases hq0 : (q : ℝ) = 0
  · simp [hq0, measureReal_nonneg]
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_le_of_ne (unitInterval.nonneg q) (Ne.symm hq0)
  have hq_le_quarter : (q : ℝ) ≤ 1 / 4 := by
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4
    nlinarith
  let A : (Fin 4 ↪ V) → Set (SimpleGraph V) := fun f ↦ {G | diamondGraph f ≤ G}
  have hA_meas : ∀ f ∈ (Finset.univ : Finset (Fin 4 ↪ V)), MeasurableSet (A f) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  let X : SimpleGraph V → ℝ := fun G ↦ ∑ f : Fin 4 ↪ V, (A f).indicator (1 : SimpleGraph V → ℝ) G
  have hX_Lp : MemLp X 2 G(V, q) := memLp_finsetSum Finset.univ fun f hf ↦
    (memLp_const (μ := G(V, q)) (p := 2) (1 : ℝ)).indicator (hA_meas f hf).nullMeasurableSet
  have hX_nn : 0 ≤ᵐ[G(V, q)] X := Filter.Eventually.of_forall fun G ↦
    Finset.sum_nonneg fun f _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) G
  set N : ℕ := n.descFactorial 4
  have hN_card : Fintype.card (Fin 4 ↪ V) = N := by simp [Fintype.card_embedding_eq, N, n]
  have hN_pos : 0 < N := Nat.descFactorial_pos.mpr (by omega)
  have hEX : ∫ G, X G ∂G(V, q) = (N : ℝ) * (q : ℝ) ^ 5 := by
    rw [PaperLib.ProbabilityTheory.integral_sum_indicator_one G(V, q) Finset.univ A hA_meas]
    have hterm : ∀ f : Fin 4 ↪ V, (G(V, q)).real (A f) = (q : ℝ) ^ 5 := fun f ↦ by
      rw [binomialRandom_real_le q (Set.toFinite _), diamondGraph_ncard_edgeSet f]
    simp [hterm, hN_card]
  have hEX_pos : 0 < ∫ G, X G ∂G(V, q) := by
    rw [hEX]; exact mul_pos (Nat.cast_pos.mpr hN_pos) (pow_pos hq_pos 5)
  have hEX_le_one : (N : ℝ) * (q : ℝ) ^ 5 ≤ 1 := by
    have hN_le : (N : ℝ) ≤ (n : ℝ) ^ 4 := by exact_mod_cast Nat.descFactorial_le_pow n 4
    have hnq4 : ((n : ℝ) * (q : ℝ)) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) hq
    calc (N : ℝ) * (q : ℝ) ^ 5 ≤ (n : ℝ) ^ 4 * (q : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right hN_le (by positivity)
      _ = ((n : ℝ) * (q : ℝ)) ^ 4 * (q : ℝ) := by ring
      _ ≤ 1 * (1 / 4) := mul_le_mul hnq4 hq_le_quarter (unitInterval.nonneg q) zero_le_one
      _ ≤ 1 := by norm_num
  have hpair_le : ∀ f : Fin 4 ↪ V,
      ∑ g : Fin 4 ↪ V, (G(V, q)).real (A f ∩ A g) ≤ 54 * (q : ℝ) ^ 5 := by
    intro f
    let fib : ℕ → Finset (Fin 4 ↪ V) := fun m ↦
      Finset.univ.filter (fun g : Fin 4 ↪ V ↦ #(Finset.univ.image f ∩ Finset.univ.image (⇑g)) = m)
    have hpart_sum : ∑ g : Fin 4 ↪ V, (G(V, q)).real (A f ∩ A g) =
        ∑ m ∈ Finset.range 5, ∑ g ∈ fib m, (G(V, q)).real (A f ∩ A g) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun g : Fin 4 ↪ V ↦
        #(Finset.univ.image f ∩ Finset.univ.image (⇑g))) (t := Finset.range 5)]
      intro g _; rw [Finset.mem_range]
      have hle := Finset.card_le_card (Finset.inter_subset_left (s₁ := Finset.univ.image f)
        (s₂ := Finset.univ.image (⇑g)))
      have h4f : #(Finset.univ.image f) = 4 := by
        rw [Finset.card_image_of_injective _ f.injective]; simp
      omega
    rw [hpart_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    have h0 := diamond_fiber_sum_le q f 0; have h1 := diamond_fiber_sum_le q f 1
    have h2 := diamond_fiber_sum_le q f 2; have h3 := diamond_fiber_sum_le q f 3
    have h4m := diamond_fiber_sum_le q f 4
    have hdisj01 : Disjoint (fib 0) (fib 1) := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
    have hcard01 : (#(fib 0) : ℝ) + (#(fib 1) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (by
        rw [← Finset.card_union_of_disjoint hdisj01, ← hN_card]; exact Finset.card_le_univ _)
    have hsum01 : (∑ g ∈ fib 0, (G(V, q)).real (A f ∩ A g)) +
        (∑ g ∈ fib 1, (G(V, q)).real (A f ∩ A g)) ≤ (q : ℝ) ^ 5 := by
      have h0' : ∑ g ∈ fib 0, (G(V, q)).real (A f ∩ A g) ≤ (#(fib 0) : ℝ) * (q : ℝ) ^ 10 := by
        simpa [fib] using h0
      have h1' : ∑ g ∈ fib 1, (G(V, q)).real (A f ∩ A g) ≤ (#(fib 1) : ℝ) * (q : ℝ) ^ 10 := by
        simpa [fib] using h1
      calc _ ≤ ((#(fib 0) : ℝ) + (#(fib 1) : ℝ)) * (q : ℝ) ^ 10 := by linarith
        _ ≤ (N : ℝ) * (q : ℝ) ^ 10 := mul_le_mul_of_nonneg_right hcard01 (by positivity)
        _ = ((N : ℝ) * (q : ℝ) ^ 5) * (q : ℝ) ^ 5 := by ring
        _ ≤ 1 * (q : ℝ) ^ 5 := mul_le_mul_of_nonneg_right hEX_le_one (by positivity)
        _ = (q : ℝ) ^ 5 := one_mul _
    have hc2 : (#(fib 2) : ℝ) ≤ 72 * (n : ℝ) ^ 2 := by
      have h := card_filter_inter_image_eq f 2
      norm_num [Nat.choose, Nat.descFactorial] at h; exact_mod_cast h
    have hc3 : (#(fib 3) : ℝ) ≤ 96 * (n : ℝ) := by
      have h := card_filter_inter_image_eq f 3
      norm_num [Nat.choose, Nat.descFactorial] at h; exact_mod_cast h
    have hc4 : (#(fib 4) : ℝ) ≤ 24 := by
      have h := card_filter_inter_image_eq f 4
      norm_num [Nat.choose, Nat.descFactorial] at h; exact_mod_cast h
    have h2' : ∑ g ∈ fib 2, (G(V, q)).real (A f ∩ A g) ≤ 5 * (q : ℝ) ^ 5 := by
      have hstep : ((n : ℝ) * (q : ℝ)) ^ 2 * (q : ℝ) ^ 2 ≤ 1 * (1 / 4 : ℝ) ^ 2 :=
        mul_le_mul (pow_le_one₀ (by positivity) hq)
          (pow_le_pow_left₀ (unitInterval.nonneg q) hq_le_quarter 2) (by positivity) zero_le_one
      calc _ ≤ (#(fib 2) : ℝ) * (q : ℝ) ^ 9 := by simpa [fib] using h2
        _ ≤ (72 * (n : ℝ) ^ 2) * (q : ℝ) ^ 9 := mul_le_mul_of_nonneg_right hc2 (by positivity)
        _ = 72 * (((n : ℝ) * (q : ℝ)) ^ 2 * (q : ℝ) ^ 2) * (q : ℝ) ^ 5 := by ring
        _ ≤ 5 * (q : ℝ) ^ 5 := by nlinarith [pow_nonneg (unitInterval.nonneg q) 5]
    have h3' : ∑ g ∈ fib 3, (G(V, q)).real (A f ∩ A g) ≤ 24 * (q : ℝ) ^ 5 := by
      have hstep : ((n : ℝ) * (q : ℝ)) * (q : ℝ) ≤ 1 * (1 / 4) :=
        mul_le_mul hq hq_le_quarter (unitInterval.nonneg q) zero_le_one
      calc _ ≤ (#(fib 3) : ℝ) * (q : ℝ) ^ 7 := by simpa [fib] using h3
        _ ≤ (96 * (n : ℝ)) * (q : ℝ) ^ 7 := mul_le_mul_of_nonneg_right hc3 (by positivity)
        _ = 96 * (((n : ℝ) * (q : ℝ)) * (q : ℝ)) * (q : ℝ) ^ 5 := by ring
        _ ≤ 24 * (q : ℝ) ^ 5 := by nlinarith [pow_nonneg (unitInterval.nonneg q) 5]
    have h4' : ∑ g ∈ fib 4, (G(V, q)).real (A f ∩ A g) ≤ 24 * (q : ℝ) ^ 5 := by
      have h4m' : ∑ g ∈ fib 4, (G(V, q)).real (A f ∩ A g) ≤ (#(fib 4) : ℝ) * (q : ℝ) ^ 5 := by
        simpa [fib, show 10 - min 5 (Nat.choose 4 2) = 5 from by decide] using h4m
      exact h4m'.trans (mul_le_mul_of_nonneg_right hc4 (by positivity))
    linarith
  have hEX2_le : ∫ G, X G ^ 2 ∂G(V, q) ≤ 54 * ((N : ℝ) * (q : ℝ) ^ 5) := by
    rw [ProbabilityTheory.integral_sq_sum_indicator_one G(V, q) Finset.univ A hA_meas]
    calc ∑ f : Fin 4 ↪ V, ∑ g : Fin 4 ↪ V, (G(V, q)).real (A f ∩ A g)
        ≤ ∑ _ : Fin 4 ↪ V, 54 * (q : ℝ) ^ 5 := Finset.sum_le_sum fun f _ ↦ hpair_le f
      _ = 54 * ((N : ℝ) * (q : ℝ) ^ 5) := by simp [hN_card]; ring
  have hEX2_pos := ProbabilityTheory.integral_sq_pos_of_integral_pos hX_Lp hEX_pos
  have hpz := ProbabilityTheory.paley_zygmund_pos hX_Lp hX_nn hEX_pos
  have hsub_ev : {G | 0 < X G} ⊆ {G | ¬ G.HasPseudoforestDensity} := by
    intro G (hpos : 0 < X G); by_contra hpf
    have hpf' : G.HasPseudoforestDensity := by simpa using hpf
    have hzero : X G = 0 := Finset.sum_eq_zero fun f _ ↦ by
      have hnot : G ∉ A f := fun hf ↦ not_hasPseudoforestDensity_of_diamondGraph_le hf hpf'
      simp [hnot]
    linarith
  have hlow : (N : ℝ) * (q : ℝ) ^ 5 / 54 ≤ (∫ G, X G ∂G(V, q)) ^ 2 / ∫ G, X G ^ 2 ∂G(V, q) := by
    rw [hEX, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 54) hEX2_pos]
    have hpos_val : (0 : ℝ) < (N : ℝ) * (q : ℝ) ^ 5 :=
      mul_pos (Nat.cast_pos.mpr hN_pos) (pow_pos hq_pos 5)
    nlinarith
  exact hlow.trans (hpz.trans (measureReal_mono hsub_ev (measure_ne_top _ _)))

/-- **Refutation of the `1 - o(1 / n ^ 3)` error rate**: there exists a subcritical edge-probability
sequence `q : ℕ → unitInterval` (namely `q n = 1 / (2 * n)` for `n ≥ 1`) satisfying
`(1 - n * q n) ^ 3 * n → ∞` for which
`n ^ 3 * (G(Fin n, q n)).real {G | ¬ G.HasPseudoforestDensity}` does **not** tend to `0`. -/
theorem not_tendsto_cube_mul_binomialRandom_not_hasPseudoforestDensity_zero :
    ∃ q : ℕ → unitInterval,
      Tendsto (fun n : ℕ ↦ (1 - (n : ℝ) * (q n : ℝ)) ^ 3 * (n : ℝ)) atTop atTop ∧
        ¬ Tendsto
          (fun n : ℕ ↦
            (n : ℝ) ^ 3 *
              (G(Fin n, q n)).real {G : SimpleGraph (Fin n) | ¬ G.HasPseudoforestDensity})
          atTop (𝓝 0) := by
  let q : ℕ → unitInterval := fun n ↦
    if h : 1 ≤ n then
      ⟨1 / (2 * (n : ℝ)), by positivity, by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
        rw [div_le_one (by positivity)]; linarith⟩
    else 0
  refine ⟨q, ?_, ?_⟩
  · have hev : ∀ᶠ n : ℕ in atTop,
        (1 - (n : ℝ) * (q n : ℝ)) ^ 3 * (n : ℝ) = (n : ℝ) / 8 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [q, hn, ↓reduceDIte]; field_simp [hn0]; ring
    exact (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 8)).congr'
      (hev.mono fun _ h ↦ h.symm)
  · intro htend
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
      (htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))
    let n : ℕ := max N₀ 200
    have hn4 : 4 ≤ Fintype.card (Fin n) := by simp [n]
    have hn1 : 1 ≤ n := by omega
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnq : (Fintype.card (Fin n) : ℝ) * (q n : ℝ) ≤ 1 := by
      simp only [Fintype.card_fin, q, hn1, ↓reduceDIte]; field_simp [hn_ne]; norm_num
    have hdiam :=
      binomialRandom_real_not_hasPseudoforestDensity_ge_diamond (V := Fin n) hn4 (q n) hnq
    simp only [Fintype.card_fin, q, hn1, ↓reduceDIte] at hdiam
    have hdesc : (3 : ℝ) / 32 * (n : ℝ) ^ 4 ≤ ((n.descFactorial 4 : ℕ) : ℝ) := by
      have hnat : n.descFactorial 4 = n * (n - 1) * (n - 2) * (n - 3) := by
        simp [Nat.descFactorial_succ]; ring
      rw [hnat, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n),
        Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 3 ≤ n)]
      push_cast
      have hn_ge : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
      have hprod : ((3 / 4 : ℝ) * n) * ((2 / 4 : ℝ) * n) * ((1 / 4 : ℝ) * n) ≤
          ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) :=
        mul_le_mul (mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith))
          (by linarith) (by positivity) (by nlinarith)
      nlinarith
    have hge_inv : (n : ℝ) ^ 2 / 18432 ≤
        (n : ℝ) ^ 3 * (G(Fin n, q n)).real {G | ¬ G.HasPseudoforestDensity} := by
      have hq5 : (1 / (2 * (n : ℝ))) ^ 5 = 1 / (32 * (n : ℝ) ^ 5) := by field_simp [hn_ne]; ring
      have hmul := mul_le_mul_of_nonneg_left hdiam (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3)
      have hstep : (n : ℝ) ^ 2 / 18432 ≤
          (n : ℝ) ^ 3 * (((n.descFactorial 4 : ℕ) : ℝ) * (1 / (2 * (n : ℝ))) ^ 5 / 54) := by
        rw [hq5]; field_simp [hn_ne]; nlinarith
      exact hstep.trans (by simpa [q, hn1] using hmul)
    have h200 : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N₀ 200)
    have hlt := hN₀ n (le_max_left N₀ 200)
    nlinarith

end SubcriticalER

/-! ### 4. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Every cycle graph `cycleGraph n` is a pseudoforest. -/
theorem hasPseudoforestDensity_cycleGraph (n : ℕ) : (cycleGraph n).HasPseudoforestDensity := by
  refine hasPseudoforestDensity_of_degree_le_two fun v ↦ ?_
  match n with
  | 0 => exact v.elim0
  | 1 => simp [cycleGraph_one_eq_bot]
  | 2 => rw [cycleGraph_degree_two_le]; exact Finset.card_le_two
  | m + 3 => rw [cycleGraph_degree_three_le]

/-- Separation witness on `Fin 4`: `cycleGraph 4` is a pseudoforest yet is not acyclic. -/
theorem hasPseudoforestDensity_and_not_isAcyclic_cycleGraph_four :
    (cycleGraph 4).HasPseudoforestDensity ∧ ¬ (cycleGraph 4).IsAcyclic :=
  ⟨hasPseudoforestDensity_cycleGraph 4, fun h ↦ h (cycleGraph.cycle 1) cycleGraph.isCycle_cycle⟩

/-- Concrete negative witness on `Fin 4`: the diamond `K_4 \ {s(2, 3)}` (4 vertices, 5 edges) is
not a pseudoforest. -/
theorem not_hasPseudoforestDensity_diamond_fin_four :
    ¬ ((⊤ : SimpleGraph (Fin 4)).deleteEdges
        {s((2 : Fin 4), (3 : Fin 4))}).HasPseudoforestDensity := by
  refine not_hasPseudoforestDensity_of_diamondGraph_le (f := Function.Embedding.refl (Fin 4)) ?_
  intro u v huv
  have hmem : s(u, v) ∈ diamondEdgeSet (Function.Embedding.refl (Fin 4)) := by
    rw [← diamondGraph_edgeSet]; exact huv
  rcases hmem with ⟨e', he', heq⟩
  have heq' : e' = s(u, v) := by simpa [Sym2.map_id] using heq
  subst heq'
  simp only [diamondTemplate, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he'
  simp only [deleteEdges_adj, top_adj, Set.mem_singleton_iff]
  rcases he' with h | h | h | h | h <;>
    (simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq] at h;
     rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)

/-- Concrete negative witness on `Fin 4`: the complete graph `K_4` is not a pseudoforest. -/
theorem not_hasPseudoforestDensity_top_fin_four :
    ¬ (⊤ : SimpleGraph (Fin 4)).HasPseudoforestDensity :=
  fun h ↦ not_hasPseudoforestDensity_diamond_fin_four (h.mono (deleteEdges_le _))

end Witnesses

end SimpleGraph
