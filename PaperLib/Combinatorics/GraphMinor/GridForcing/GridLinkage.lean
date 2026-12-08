module

public import PaperLib.Combinatorics.GraphMinor.Treewidth

import PaperLib.Combinatorics.GraphMinor.Bramble
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Grid-Minor Linkage Foundations: External Connectivity and Normal Spanning Trees

This module develops (under standard Lean axioms) graph-theoretic foundations used to force large
rectangular grid
minors from high treewidth:

1. **Externally $k$-connected vertex sets (`SimpleGraph.IsExternallyConnected`)**:
   - Menger path-packing interface (`SimpleGraph.IsExternallyConnected.exists_paths`).
   - Treewidth forcing (`SimpleGraph.exists_isExternallyConnected_of_lt_treewidth`): every finite
     graph with `s + k - 2 < G.treewidth` (`1 ≤ s`, `1 ≤ k`) contains a vertex set `U` of size `s`
     that is externally `k`-connected.
2. **Normal spanning trees (`SimpleGraph.IsNormalTree`)**:
   - Existence on every connected finite graph (`SimpleGraph.exists_isNormalTree`).
   - Ancestor-path separation (`SimpleGraph.IsNormalTree.adj_mem_treeAnc_of_mem_treeDesc`,
     `SimpleGraph.IsNormalTree.exists_mem_treeAnc_of_walk`).

## Main declarations

* `SimpleGraph.IsExternallyConnected`, `SimpleGraph.IsExternallyConnected.exists_paths`,
  `SimpleGraph.exists_isExternallyConnected_of_lt_treewidth`
* `SimpleGraph.IsNormalTree`, `SimpleGraph.treeAnc`, `SimpleGraph.treeDesc`,
  `SimpleGraph.exists_isNormalTree`, `SimpleGraph.IsNormalTree.exists_mem_treeAnc_of_walk`
-/

@[expose] public section

namespace SimpleGraph

open scoped Finset

/-! ### Externally $k$-connected sets and treewidth forcing -/

section ExternallyConnected

variable {V : Type*}

/-- A finite vertex set `U` in `G` is *externally `k`-connected* if for all subsets `A, B ⊆ U` of
equal cardinality `t ≤ k`, no vertex set of size `< t` separates `A` from `B` in `G`. -/
def IsExternallyConnected (G : SimpleGraph V) (U : Finset V) (k : ℕ) : Prop :=
  ∀ A B : Finset V, A ⊆ U → B ⊆ U → #A = #B → #A ≤ k →
    ∀ X : Finset V, #X < #A → ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b, ∀ v ∈ p.support, v ∉ X

lemma isExternallyConnected_def (G : SimpleGraph V) (U : Finset V) (k : ℕ) :
    IsExternallyConnected G U k =
      (∀ A B : Finset V, A ⊆ U → B ⊆ U → #A = #B → #A ≤ k →
        ∀ X : Finset V, #X < #A →
          ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b, ∀ v ∈ p.support, v ∉ X) := rfl

lemma IsExternallyConnected.mono_k {G : SimpleGraph V} {U : Finset V} {k₁ k₂ : ℕ}
    (h : IsExternallyConnected G U k₂) (hk : k₁ ≤ k₂) :
    IsExternallyConnected G U k₁ :=
  fun A B hA hB heq hle ↦ h A B hA hB heq (hle.trans hk)

lemma IsExternallyConnected.subset {G : SimpleGraph V} {U₁ U₂ : Finset V} {k : ℕ}
    (h : IsExternallyConnected G U₂ k) (hsub : U₁ ⊆ U₂) :
    IsExternallyConnected G U₁ k :=
  fun A B hA hB ↦ h A B (hA.trans hsub) (hB.trans hsub)

lemma IsExternallyConnected.of_le {G₁ G₂ : SimpleGraph V} {U : Finset V} {k : ℕ}
    (h : IsExternallyConnected G₁ U k) (hle : G₁ ≤ G₂) :
    IsExternallyConnected G₂ U k := by
  intro A B hA hB heq hleA X hX
  obtain ⟨a, ha, b, hb, p, hp⟩ := h A B hA hB heq hleA X hX
  refine ⟨a, ha, b, hb, p.map (Hom.ofLE hle), fun v hv ↦ hp v ?_⟩
  simpa [Walk.support_map] using hv

/-- By Menger's theorem, an externally `k`-connected set `U` yields `t` pairwise vertex-disjoint
paths internally disjoint from `A ∪ B` between any `A, B ⊆ U` with `t ≤ min k (min #A #B)`. -/
theorem IsExternallyConnected.exists_paths [Finite V] {G : SimpleGraph V} {U : Finset V} {k t : ℕ}
    (hU : IsExternallyConnected G U k) {A B : Finset V} (hA : A ⊆ U) (hB : B ⊆ U)
    (htk : t ≤ k) (htA : t ≤ #A) (htB : t ≤ #B) :
    ∃ (a b : Fin t → V) (P : ∀ i, G.Walk (a i) (b i)),
      (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v ∈ (P i).support, v ≠ a i → v ≠ b i → v ∉ A ∧ v ∉ B) ∧
      Pairwise fun i j ↦ (P i).support.Disjoint (P j).support := by
  refine (SimpleGraph.forall_exists_walk_iff_exists_paths (G := G) A B t).mp fun X hX ↦ ?_
  obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq htA
  obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq htB
  obtain ⟨a, ha, b, hb, p, hp⟩ := hU A' B' (hA'sub.trans hA) (hB'sub.trans hB)
    (hA'card.trans hB'card.symm) (hA'card.symm ▸ htk) X (hA'card.symm ▸ hX)
  exact ⟨a, hA'sub ha, b, hB'sub hb, p, hp⟩

/-- Gluing two trees `T₁` (with vertex `r₁`) and `T₂` (with vertex `r₂`) beneath a fresh root
`none` connected to `some (Sum.inl r₁)` and `some (Sum.inr r₂)`. -/
private def glueTree {I₁ I₂ : Type*} (T₁ : SimpleGraph I₁) (T₂ : SimpleGraph I₂)
    (r₁ : I₁) (r₂ : I₂) : SimpleGraph (Option (I₁ ⊕ I₂)) where
  Adj x y := match x, y with
    | none, some (Sum.inl u) => u = r₁
    | some (Sum.inl u), none => u = r₁
    | none, some (Sum.inr v) => v = r₂
    | some (Sum.inr v), none => v = r₂
    | some (Sum.inl u), some (Sum.inl v) => T₁.Adj u v
    | some (Sum.inr u), some (Sum.inr v) => T₂.Adj u v
    | _, _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with _ | (x | x) <;> rcases y with _ | (y | y) <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun x h ↦ by
    rcases x with _ | (x | x)
    · exact h
    · exact T₁.loopless.irrefl x h
    · exact T₂.loopless.irrefl x h⟩

private def glueTreeInlHom {I₁ I₂ : Type*} (T₁ : SimpleGraph I₁) (T₂ : SimpleGraph I₂)
    (r₁ : I₁) (r₂ : I₂) : T₁ →g glueTree T₁ T₂ r₁ r₂ where
  toFun u := some (Sum.inl u)
  map_rel' h := h

private def glueTreeInrHom {I₁ I₂ : Type*} (T₁ : SimpleGraph I₁) (T₂ : SimpleGraph I₂)
    (r₁ : I₁) (r₂ : I₂) : T₂ →g glueTree T₁ T₂ r₁ r₂ where
  toFun v := some (Sum.inr v)
  map_rel' h := h

private lemma glueTree_walk_stay_inl {I₁ I₂ : Type*} {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂}
    {r₁ : I₁} {r₂ : I₂} {x y : Option (I₁ ⊕ I₂)} (p : (glueTree T₁ T₂ r₁ r₂).Walk x y)
    (hnone : none ∉ p.support) {u : I₁} (hx : x = some (Sum.inl u)) :
    ∃ (v : I₁) (hy : y = some (Sum.inl v)) (q : T₁.Walk u v),
      p.copy hx hy = q.map (glueTreeInlHom T₁ T₂ r₁ r₂) := by
  induction p generalizing u with
  | nil =>
    subst hx
    exact ⟨u, rfl, Walk.nil, rfl⟩
  | @cons a b c hadj p' ih =>
    subst hx
    have hnone_b : none ∉ p'.support := fun h ↦ hnone (List.mem_cons_of_mem _ h)
    have hne_b : b ≠ none := fun hb ↦ hnone_b (hb ▸ p'.start_mem_support)
    rcases b with _ | (u' | v')
    · exact (hne_b rfl).elim
    · have hadj₁ : T₁.Adj u u' := hadj
      obtain ⟨v, hy, q, hq⟩ := ih hnone_b rfl
      refine ⟨v, hy, Walk.cons hadj₁ q, ?_⟩
      cases hy
      rw [Walk.copy_rfl_rfl] at hq ⊢
      change Walk.cons hadj p' = Walk.cons hadj (q.map (glueTreeInlHom T₁ T₂ r₁ r₂))
      exact congrArg (Walk.cons hadj) hq
    · exact hadj.elim

private lemma glueTree_walk_stay_inr {I₁ I₂ : Type*} {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂}
    {r₁ : I₁} {r₂ : I₂} {x y : Option (I₁ ⊕ I₂)} (p : (glueTree T₁ T₂ r₁ r₂).Walk x y)
    (hnone : none ∉ p.support) {u : I₂} (hx : x = some (Sum.inr u)) :
    ∃ (v : I₂) (hy : y = some (Sum.inr v)) (q : T₂.Walk u v),
      p.copy hx hy = q.map (glueTreeInrHom T₁ T₂ r₁ r₂) := by
  induction p generalizing u with
  | nil =>
    subst hx
    exact ⟨u, rfl, Walk.nil, rfl⟩
  | @cons a b c hadj p' ih =>
    subst hx
    have hnone_b : none ∉ p'.support := fun h ↦ hnone (List.mem_cons_of_mem _ h)
    have hne_b : b ≠ none := fun hb ↦ hnone_b (hb ▸ p'.start_mem_support)
    rcases b with _ | (u' | v')
    · exact (hne_b rfl).elim
    · exact hadj.elim
    · have hadj₂ : T₂.Adj u v' := hadj
      obtain ⟨v, hy, q, hq⟩ := ih hnone_b rfl
      refine ⟨v, hy, Walk.cons hadj₂ q, ?_⟩
      cases hy
      rw [Walk.copy_rfl_rfl] at hq ⊢
      change Walk.cons hadj p' = Walk.cons hadj (q.map (glueTreeInrHom T₁ T₂ r₁ r₂))
      exact congrArg (Walk.cons hadj) hq

private lemma glueTree_isTree {I₁ I₂ : Type*} {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (r₁ : I₁) (r₂ : I₂) :
    (glueTree T₁ T₂ r₁ r₂).IsTree := by
  classical
  let T := glueTree T₁ T₂ r₁ r₂
  have hreach_root (x : Option (I₁ ⊕ I₂)) : T.Reachable none x := by
    rcases x with _ | (u | v)
    · exact Reachable.refl none
    · obtain ⟨p⟩ := hT₁.1.preconnected r₁ u
      exact ⟨Walk.cons (by rfl : T.Adj none (some (Sum.inl r₁)))
        (p.map (glueTreeInlHom T₁ T₂ r₁ r₂))⟩
    · obtain ⟨p⟩ := hT₂.1.preconnected r₂ v
      exact ⟨Walk.cons (by rfl : T.Adj none (some (Sum.inr r₂)))
        (p.map (glueTreeInrHom T₁ T₂ r₁ r₂))⟩
  have hconn : T.Connected :=
    (connected_iff T).mpr ⟨fun x y ↦ (hreach_root x).symm.trans (hreach_root y), ⟨none⟩⟩
  refine ⟨hconn, fun z c hc ↦ ?_⟩
  by_cases hmem : none ∈ c.support
  · let c' := c.rotate none hmem
    have hc' : c'.IsCycle := hc.rotate hmem
    cases hcw : c' with
    | nil => exact hc'.ne_nil hcw
    | @cons _ b _ hadj p' =>
      have hnone_p' : none ∉ p'.support.dropLast := by
        have hnodup : (Walk.cons hadj p').support.tail.Nodup := by
          rw [← hcw]; exact hc'.support_nodup
        have htail : (Walk.cons hadj p').support.tail = p'.support := rfl
        rw [htail] at hnodup
        intro hmem_dl
        have hne_nil : p'.support ≠ [] := Walk.support_ne_nil p'
        have hlast : p'.support.getLast hne_nil = none := Walk.getLast_support p'
        have hsplit : p'.support = p'.support.dropLast ++ [none] := by
          have h := (List.dropLast_append_getLast hne_nil).symm
          rwa [hlast] at h
        rw [hsplit, List.nodup_append] at hnodup
        exact hnodup.2.2 none hmem_dl none (List.mem_singleton_self none) rfl
      cases hrevw : p'.reverse with
      | nil => exact T.loopless.irrefl none hadj
      | @cons _ w _ hadj_last q_rev =>
        have hq_eq : p' = q_rev.reverse.concat hadj_last.symm := by
          have := congrArg Walk.reverse hrevw
          simpa [Walk.reverse_cons, Walk.concat_eq_append] using this
        have hnone_q : none ∉ q_rev.reverse.support := by
          have hsup : q_rev.reverse.support = p'.support.dropLast := by
            rw [hq_eq, Walk.support_concat, List.dropLast_concat]
          rw [hsup]; exact hnone_p'
        have hnodup_edges : (Walk.cons hadj p').edges.Nodup := by
          rw [← hcw]; exact hc'.edges_nodup
        have hmem_last : s(w, none) ∈ p'.edges := by
          rw [hq_eq, Walk.edges_concat, List.concat_eq_append]
          exact List.mem_concat_self
        rcases b with _ | (u | v)
        · exact T.loopless.irrefl none hadj
        · have hu : u = r₁ := hadj
          obtain ⟨u', hw, -, -⟩ := glueTree_walk_stay_inl q_rev.reverse hnone_q rfl
          have hw_eq : w = some (Sum.inl r₁) := by
            rw [hw] at hadj_last ⊢
            have : u' = r₁ := hadj_last
            rw [this]
          have hsame : s(none, some (Sum.inl u)) = s(w, none) := by
            rw [hu, hw_eq, Sym2.eq_swap]
          rw [Walk.edges_cons, List.nodup_cons] at hnodup_edges
          exact hnodup_edges.1 (hsame ▸ hmem_last)
        · have hv : v = r₂ := hadj
          obtain ⟨v', hw, -, -⟩ := glueTree_walk_stay_inr q_rev.reverse hnone_q rfl
          have hw_eq : w = some (Sum.inr r₂) := by
            rw [hw] at hadj_last ⊢
            have : v' = r₂ := hadj_last
            rw [this]
          have hsame : s(none, some (Sum.inr v)) = s(w, none) := by
            rw [hv, hw_eq, Sym2.eq_swap]
          rw [Walk.edges_cons, List.nodup_cons] at hnodup_edges
          exact hnodup_edges.1 (hsame ▸ hmem_last)
  · rcases z with _ | (u | v)
    · exact hmem c.start_mem_support
    · obtain ⟨u', hu', q, hq⟩ := glueTree_walk_stay_inl c hmem rfl
      have huu' : u = u' := Sum.inl.inj (Option.some.inj hu')
      subst huu'
      have hq' : c = q.map (glueTreeInlHom T₁ T₂ r₁ r₂) := by
        simpa [Walk.copy_rfl_rfl] using hq
      have hqc : q.IsCycle := by
        rw [hq'] at hc
        exact hc.of_map
      exact hT₁.isAcyclic q hqc
    · obtain ⟨v', hv', q, hq⟩ := glueTree_walk_stay_inr c hmem rfl
      have hvv' : v = v' := Sum.inr.inj (Option.some.inj hv')
      subst hvv'
      have hq' : c = q.map (glueTreeInrHom T₁ T₂ r₁ r₂) := by
        simpa [Walk.copy_rfl_rfl] using hq
      have hqc : q.IsCycle := by
        rw [hq'] at hc
        exact hc.of_map
      exact hT₂.isAcyclic q hqc

/-- A tree decomposition of `G[H]` represented directly with bags `X : I → Set V` contained in `H`,
avoiding subtype coercions during recursive construction. -/
private def IsSubTreeDecomp (G : SimpleGraph V) (H : Finset V) (w : ℕ) (W : Finset V) : Prop :=
  ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V) (r : Fin n),
    T.IsTree ∧
    (∀ t, X t ⊆ (H : Set V)) ∧
    (∀ v ∈ H, ∃ t, v ∈ X t) ∧
    (∀ u ∈ H, ∀ v ∈ H, G.Adj u v → ∃ t, u ∈ X t ∧ v ∈ X t) ∧
    (∀ v ∈ H, (T.induce {t : Fin n | v ∈ X t}).Preconnected) ∧
    (∀ t, (X t).Finite ∧ (X t).ncard ≤ w + 1) ∧
    (W : Set V) ⊆ X r

private lemma isSubTreeDecomp_relabel {G : SimpleGraph V} {H : Finset V} {w : ℕ} {W : Finset V}
    {I : Type*} [Finite I] {T : SimpleGraph I} {X : I → Set V} {r : I}
    (hT : T.IsTree) (hsub : ∀ t, X t ⊆ (H : Set V))
    (hcov : ∀ v ∈ H, ∃ t, v ∈ X t)
    (hedge : ∀ u ∈ H, ∀ v ∈ H, G.Adj u v → ∃ t, u ∈ X t ∧ v ∈ X t)
    (hfib : ∀ v ∈ H, (T.induce {t : I | v ∈ X t}).Preconnected)
    (hbag : ∀ t, (X t).Finite ∧ (X t).ncard ≤ w + 1)
    (hW : (W : Set V) ⊆ X r) :
    IsSubTreeDecomp G H w W := by
  let _ : Fintype I := Fintype.ofFinite I
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let eIso : T.comap e ≃g T := { toEquiv := e, map_rel_iff' := Iff.rfl }
  refine ⟨Fintype.card I, T.comap e, X ∘ e, e.symm r, eIso.isTree_iff.mpr hT,
    fun t ↦ hsub (e t), fun v hv ↦ let ⟨t, ht⟩ := hcov v hv; ⟨e.symm t, by simpa using ht⟩,
    fun u hu v hv hadj ↦ let ⟨t, htu, htv⟩ := hedge u hu v hv hadj
      ⟨e.symm t, by simpa using htu, by simpa using htv⟩,
    fun v hv ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ ↦ ?_, fun t ↦ hbag (e t), by simpa using hW⟩
  obtain ⟨p⟩ := hfib v hv ⟨e t₁, ht₁⟩ ⟨e t₂, ht₂⟩
  have hmem (z : {t : I | v ∈ X t}) : v ∈ (X ∘ e) (e.symm z.1) := by
    change v ∈ X (e (e.symm z.1)); rw [e.apply_symm_apply]; exact z.2
  let φ : T.induce {t : I | v ∈ X t} →g
      (T.comap e).induce {t' : Fin (Fintype.card I) | v ∈ X (e t')} :=
    { toFun := fun z ↦ ⟨e.symm z.1, hmem z⟩, map_rel' := fun hadj ↦ by simpa [eIso] using hadj }
  exact ⟨(p.map φ).copy (Subtype.ext (e.symm_apply_apply t₁))
    (Subtype.ext (e.symm_apply_apply t₂))⟩

private lemma isSubTreeDecomp_glue [DecidableEq V] {G : SimpleGraph V} {H H₁ H₂ S W : Finset V}
    {w : ℕ} (hH₁ : H₁ ⊆ H) (hH₂ : H₂ ⊆ H) (hcovH : H ⊆ H₁ ∪ H₂)
    (hinter : H₁ ∩ H₂ ⊆ S) (hSsub : S ⊆ H₁ ∩ H₂)
    (hWsub : W ⊆ H) (hno : ∀ u ∈ H₁ \ S, ∀ v ∈ H₂ \ S, ¬ G.Adj u v)
    (hWS : #(W ∪ S) ≤ w + 1)
    (hd₁ : IsSubTreeDecomp G H₁ w ((W ∩ H₁) ∪ S))
    (hd₂ : IsSubTreeDecomp G H₂ w ((W ∩ H₂) ∪ S)) :
    IsSubTreeDecomp G H w W := by
  obtain ⟨n₁, T₁, X₁, r₁, hT₁, hsub₁, hcov₁, hedge₁, hfib₁, hbag₁, hW₁⟩ := hd₁
  obtain ⟨n₂, T₂, X₂, r₂, hT₂, hsub₂, hcov₂, hedge₂, hfib₂, hbag₂, hW₂⟩ := hd₂
  let T := glueTree T₁ T₂ r₁ r₂
  let X : Option (Fin n₁ ⊕ Fin n₂) → Set V := fun
    | none => ((W ∪ S : Finset V) : Set V)
    | some (Sum.inl t) => X₁ t
    | some (Sum.inr t) => X₂ t
  refine isSubTreeDecomp_relabel (T := T) (X := X) (r := none)
    (glueTree_isTree hT₁ hT₂ r₁ r₂) ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (_ | (t | t)) v hv
    · rcases Finset.mem_union.mp hv with hvW | hvS
      · exact hWsub hvW
      · exact hH₁ (Finset.mem_inter.mp (hSsub hvS)).1
    · exact hH₁ (hsub₁ t hv)
    · exact hH₂ (hsub₂ t hv)
  · intro v hv
    rcases Finset.mem_union.mp (hcovH hv) with hv₁ | hv₂
    · obtain ⟨t, ht⟩ := hcov₁ v hv₁; exact ⟨some (Sum.inl t), ht⟩
    · obtain ⟨t, ht⟩ := hcov₂ v hv₂; exact ⟨some (Sum.inr t), ht⟩
  · intro u hu v hv hadj
    by_cases huS : u ∈ S
    · have hu₁ : u ∈ H₁ := (Finset.mem_inter.mp (hSsub huS)).1
      have hu₂ : u ∈ H₂ := (Finset.mem_inter.mp (hSsub huS)).2
      rcases Finset.mem_union.mp (hcovH hv) with hv₁ | hv₂
      · obtain ⟨t, htu, htv⟩ := hedge₁ u hu₁ v hv₁ hadj; exact ⟨some (Sum.inl t), htu, htv⟩
      · obtain ⟨t, htu, htv⟩ := hedge₂ u hu₂ v hv₂ hadj; exact ⟨some (Sum.inr t), htu, htv⟩
    · by_cases hvS : v ∈ S
      · have hv₁ : v ∈ H₁ := (Finset.mem_inter.mp (hSsub hvS)).1
        have hv₂ : v ∈ H₂ := (Finset.mem_inter.mp (hSsub hvS)).2
        rcases Finset.mem_union.mp (hcovH hu) with hu₁ | hu₂
        · obtain ⟨t, htu, htv⟩ := hedge₁ u hu₁ v hv₁ hadj; exact ⟨some (Sum.inl t), htu, htv⟩
        · obtain ⟨t, htu, htv⟩ := hedge₂ u hu₂ v hv₂ hadj; exact ⟨some (Sum.inr t), htu, htv⟩
      · rcases Finset.mem_union.mp (hcovH hu) with hu₁ | hu₂ <;>
          rcases Finset.mem_union.mp (hcovH hv) with hv₁ | hv₂
        · obtain ⟨t, htu, htv⟩ := hedge₁ u hu₁ v hv₁ hadj; exact ⟨some (Sum.inl t), htu, htv⟩
        · exact (hno u (Finset.mem_sdiff.mpr ⟨hu₁, huS⟩) v (Finset.mem_sdiff.mpr ⟨hv₂, hvS⟩)
            hadj).elim
        · exact (hno v (Finset.mem_sdiff.mpr ⟨hv₁, hvS⟩) u (Finset.mem_sdiff.mpr ⟨hu₂, huS⟩)
            hadj.symm).elim
        · obtain ⟨t, htu, htv⟩ := hedge₂ u hu₂ v hv₂ hadj; exact ⟨some (Sum.inr t), htu, htv⟩
  · intro v hv
    have hinl_reach {t₁ t₂ : Fin n₁} (hv₁ : v ∈ H₁) (ht₁ : v ∈ X₁ t₁) (ht₂ : v ∈ X₁ t₂) :
        (T.induce {t | v ∈ X t}).Reachable ⟨some (Sum.inl t₁), ht₁⟩ ⟨some (Sum.inl t₂), ht₂⟩ := by
      obtain ⟨p⟩ := hfib₁ v hv₁ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
      let φ : T₁.induce {t | v ∈ X₁ t} →g T.induce {t | v ∈ X t} :=
        { toFun := fun z ↦ ⟨some (Sum.inl z.1), z.2⟩, map_rel' := fun h ↦ h }
      exact ⟨p.map φ⟩
    have hinr_reach {t₁ t₂ : Fin n₂} (hv₂ : v ∈ H₂) (ht₁ : v ∈ X₂ t₁) (ht₂ : v ∈ X₂ t₂) :
        (T.induce {t | v ∈ X t}).Reachable ⟨some (Sum.inr t₁), ht₁⟩ ⟨some (Sum.inr t₂), ht₂⟩ := by
      obtain ⟨p⟩ := hfib₂ v hv₂ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
      let φ : T₂.induce {t | v ∈ X₂ t} →g T.induce {t | v ∈ X t} :=
        { toFun := fun z ↦ ⟨some (Sum.inr z.1), z.2⟩, map_rel' := fun h ↦ h }
      exact ⟨p.map φ⟩
    by_cases hvS : v ∈ S
    · have hv₁ : v ∈ H₁ := (Finset.mem_inter.mp (hSsub hvS)).1
      have hv₂ : v ∈ H₂ := (Finset.mem_inter.mp (hSsub hvS)).2
      have hv_root : v ∈ X none := Finset.mem_coe.mpr (Finset.mem_union_right _ hvS)
      have hv_r1 : v ∈ X₁ r₁ := hW₁ (Finset.mem_coe.mpr (Finset.mem_union_right _ hvS))
      have hv_r2 : v ∈ X₂ r₂ := hW₂ (Finset.mem_coe.mpr (Finset.mem_union_right _ hvS))
      have hto_root (z : {t | v ∈ X t}) :
          (T.induce {t | v ∈ X t}).Reachable ⟨none, hv_root⟩ z := by
        rcases z with ⟨_ | (t | t), hz⟩
        · exact Reachable.refl _
        · have hadj : (T.induce {t | v ∈ X t}).Adj
              ⟨none, hv_root⟩ ⟨some (Sum.inl r₁), hv_r1⟩ := rfl
          exact hadj.reachable.trans (hinl_reach hv₁ hv_r1 hz)
        · have hadj : (T.induce {t | v ∈ X t}).Adj
              ⟨none, hv_root⟩ ⟨some (Sum.inr r₂), hv_r2⟩ := rfl
          exact hadj.reachable.trans (hinr_reach hv₂ hv_r2 hz)
      intro a b
      exact (hto_root a).symm.trans (hto_root b)
    · rcases Finset.mem_union.mp (hcovH hv) with hv₁ | hv₂
      · have hv_not2 : v ∉ H₂ := fun h2 ↦ hvS (hinter (Finset.mem_inter.mpr ⟨hv₁, h2⟩))
        have hnot_X2 (t : Fin n₂) : v ∉ X₂ t := fun ht ↦ hv_not2 (hsub₂ t ht)
        rintro ⟨_ | (t₁ | t₁), ht₁⟩ ⟨_ | (t₂ | t₂), ht₂⟩
        · exact Reachable.refl _
        · have hvW : v ∈ W := (Finset.mem_union.mp (Finset.mem_coe.mp ht₁)).resolve_right hvS
          have hv_r1 : v ∈ X₁ r₁ :=
            hW₁ (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvW, hv₁⟩)))
          have hadj : (T.induce {t | v ∈ X t}).Adj ⟨none, ht₁⟩ ⟨some (Sum.inl r₁), hv_r1⟩ := rfl
          exact hadj.reachable.trans (hinl_reach hv₁ hv_r1 ht₂)
        · exact (hnot_X2 t₂ ht₂).elim
        · have hvW : v ∈ W := (Finset.mem_union.mp (Finset.mem_coe.mp ht₂)).resolve_right hvS
          have hv_r1 : v ∈ X₁ r₁ :=
            hW₁ (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvW, hv₁⟩)))
          have hadj : (T.induce {t | v ∈ X t}).Adj ⟨some (Sum.inl r₁), hv_r1⟩ ⟨none, ht₂⟩ := rfl
          exact (hinl_reach hv₁ ht₁ hv_r1).trans hadj.reachable
        · exact hinl_reach hv₁ ht₁ ht₂
        · exact (hnot_X2 t₂ ht₂).elim
        · exact (hnot_X2 t₁ ht₁).elim
        · exact (hnot_X2 t₁ ht₁).elim
        · exact (hnot_X2 t₁ ht₁).elim
      · have hv_not1 : v ∉ H₁ := fun h1 ↦ hvS (hinter (Finset.mem_inter.mpr ⟨h1, hv₂⟩))
        have hnot_X1 (t : Fin n₁) : v ∉ X₁ t := fun ht ↦ hv_not1 (hsub₁ t ht)
        rintro ⟨_ | (t₁ | t₁), ht₁⟩ ⟨_ | (t₂ | t₂), ht₂⟩
        · exact Reachable.refl _
        · exact (hnot_X1 t₂ ht₂).elim
        · have hvW : v ∈ W := (Finset.mem_union.mp (Finset.mem_coe.mp ht₁)).resolve_right hvS
          have hv_r2 : v ∈ X₂ r₂ :=
            hW₂ (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvW, hv₂⟩)))
          have hadj : (T.induce {t | v ∈ X t}).Adj ⟨none, ht₁⟩ ⟨some (Sum.inr r₂), hv_r2⟩ := rfl
          exact hadj.reachable.trans (hinr_reach hv₂ hv_r2 ht₂)
        · exact (hnot_X1 t₁ ht₁).elim
        · exact (hnot_X1 t₁ ht₁).elim
        · exact (hnot_X1 t₁ ht₁).elim
        · have hvW : v ∈ W := (Finset.mem_union.mp (Finset.mem_coe.mp ht₂)).resolve_right hvS
          have hv_r2 : v ∈ X₂ r₂ :=
            hW₂ (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvW, hv₂⟩)))
          have hadj : (T.induce {t | v ∈ X t}).Adj ⟨some (Sum.inr r₂), hv_r2⟩ ⟨none, ht₂⟩ := rfl
          exact (hinr_reach hv₂ ht₁ hv_r2).trans hadj.reachable
        · exact (hnot_X1 t₂ ht₂).elim
        · exact hinr_reach hv₂ ht₁ ht₂
  · rintro (_ | (t | t))
    · exact ⟨Finset.finite_toSet _, by rw [Set.ncard_coe_finset]; exact hWS⟩
    · exact hbag₁ t
    · exact hbag₂ t
  · intro v hv
    exact Finset.mem_coe.mpr (Finset.mem_union_left _ hv)

private lemma isSubTreeDecomp_of_not_exists_isExternallyConnected
    {G : SimpleGraph V} {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hno : ∀ U : Finset V, #U = s → ¬ IsExternallyConnected G U k) :
    ∀ (m : ℕ) (H W : Finset V), #H ≤ m → W ⊆ H → #W ≤ s →
      IsSubTreeDecomp G H (s + k - 2) W := by
  classical
  intro m
  induction m with
  | zero =>
    intro H W hHm hWH hWs
    have hH0 : H = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hHm)
    subst hH0
    have hW0 : W = ∅ := Finset.subset_empty.mp hWH
    subst hW0
    refine ⟨1, ⊥, fun _ ↦ ∅, 0, IsTree.of_subsingleton, fun _ ↦ Set.empty_subset _,
      fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ ↦ ⟨Set.finite_empty, by simp⟩, by simp⟩
  | succ m ih_m =>
    intro H
    suffices hinner : ∀ (d : ℕ) (W : Finset V), #(H \ W) ≤ d → #H ≤ m + 1 → W ⊆ H → #W ≤ s →
        IsSubTreeDecomp G H (s + k - 2) W by
      intro W hHm hWH hWs
      exact hinner #(H \ W) W le_rfl hHm hWH hWs
    intro d
    induction d with
    | zero =>
      intro W hd hHm hWH hWs
      have hEq : H = W := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hd))) hWH
      subst hEq
      refine ⟨1, ⊥, fun _ ↦ (H : Set V), 0, IsTree.of_subsingleton,
        fun _ ↦ Set.Subset.refl _, fun v hv ↦ ⟨0, hv⟩,
        fun u hu v hv _ ↦ ⟨0, hu, hv⟩, fun _ _ ↦ Preconnected.of_subsingleton,
        fun _ ↦ ⟨Finset.finite_toSet _, by rw [Set.ncard_coe_finset]; omega⟩, Set.Subset.refl _⟩
    | succ d ih_d =>
      intro W hd hHm hWH hWs
      by_cases hlt : #W < s
      · by_cases hEq : H \ W = ∅
        · have hsub : H ⊆ W := Finset.sdiff_eq_empty_iff_subset.mp hEq
          have hHW : H = W := Finset.Subset.antisymm hsub hWH
          subst hHW
          refine ⟨1, ⊥, fun _ ↦ (H : Set V), 0, IsTree.of_subsingleton,
            fun _ ↦ Set.Subset.refl _, fun v hv ↦ ⟨0, hv⟩,
            fun u hu v hv _ ↦ ⟨0, hu, hv⟩, fun _ _ ↦ Preconnected.of_subsingleton,
            fun _ ↦ ⟨Finset.finite_toSet _, by rw [Set.ncard_coe_finset]; omega⟩,
            Set.Subset.refl _⟩
        · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hEq
          obtain ⟨hvH, hvW⟩ := Finset.mem_sdiff.mp hv
          let W' := insert v W
          have hW'sub : W' ⊆ H := Finset.insert_subset hvH hWH
          have hW'card : #W' ≤ s := by
            rw [Finset.card_insert_of_notMem hvW]; omega
          have hdiff : H \ W' = (H \ W).erase v := by
            ext x; simp [W', and_left_comm]
          have hdiff_card : #(H \ W') ≤ d := by
            rw [hdiff, Finset.card_erase_of_mem hv]; omega
          obtain ⟨n, T, X, r, hT, hsub, hcov, hedge, hfib, hbag, hW'r⟩ :=
            ih_d W' hdiff_card hHm hW'sub hW'card
          exact ⟨n, T, X, r, hT, hsub, hcov, hedge, hfib, hbag,
            (Finset.coe_subset.mpr (Finset.subset_insert v W)).trans hW'r⟩
      · have hWeq : #W = s := le_antisymm hWs (not_lt.mp hlt)
        have hnotEC : ¬ IsExternallyConnected G W k := hno W hWeq
        unfold IsExternallyConnected at hnotEC
        push Not at hnotEC
        obtain ⟨A, B, hAW, hBW, hAB, hAk, X, hXA, hsep⟩ := hnotEC
        let S : Finset V := X ∩ H
        have hSH : S ⊆ H := Finset.inter_subset_right
        have hSA : #S < #A := (Finset.card_le_card Finset.inter_subset_left).trans_lt hXA
        have hSk : #S < k := hSA.trans_le hAk
        let G' := G.induce ((H \ S : Finset V) : Set V)
        let C₁ : Finset V := (H \ S).filter fun v ↦
          ∃ hv : v ∈ H \ S, ∃ a ∈ A \ S, ∃ ha : a ∈ H \ S,
            G'.Reachable ⟨a, ha⟩ ⟨v, hv⟩
        let C₂ : Finset V := (H \ S) \ C₁
        have hC₁_sub : C₁ ⊆ H \ S := Finset.filter_subset _ _
        have hC₂_sub : C₂ ⊆ H \ S := Finset.sdiff_subset
        have hC₁C₂_disj : Disjoint C₁ C₂ := Finset.disjoint_sdiff
        have hC₁_S_disj : Disjoint C₁ S :=
          Disjoint.mono_left hC₁_sub Finset.sdiff_disjoint
        have hC₂_S_disj : Disjoint C₂ S :=
          Disjoint.mono_left hC₂_sub Finset.sdiff_disjoint
        have hAS_sub_C₁ : A \ S ⊆ C₁ := by
          intro a ha
          have haH : a ∈ H := hWH (hAW (Finset.mem_sdiff.mp ha).1)
          have haHS : a ∈ H \ S := Finset.mem_sdiff.mpr ⟨haH, (Finset.mem_sdiff.mp ha).2⟩
          exact Finset.mem_filter.mpr ⟨haHS, haHS, a, ha, haHS, Reachable.refl _⟩
        have hBS_disj_C₁ : Disjoint (B \ S) C₁ := by
          refine Finset.disjoint_left.mpr fun b hb hbC₁ ↦ ?_
          obtain ⟨-, hbHS, a, haAS, haHS, ⟨p⟩⟩ := Finset.mem_filter.mp hbC₁
          let q : G.Walk a b := p.map (Embedding.induce ((H \ S : Finset V) : Set V)).toHom
          obtain ⟨z, hz_sup, hzX⟩ := hsep a (Finset.mem_sdiff.mp haAS).1
            b (Finset.mem_sdiff.mp hb).1 q
          have hsup : q.support = p.support.map Subtype.val :=
            Walk.support_map (Embedding.induce ((H \ S : Finset V) : Set V)).toHom p
          rw [hsup, List.mem_map] at hz_sup
          obtain ⟨⟨z', hz'HS⟩, -, rfl⟩ := hz_sup
          exact (Finset.mem_sdiff.mp hz'HS).2
            (Finset.mem_inter.mpr ⟨hzX, (Finset.mem_sdiff.mp hz'HS).1⟩)
        have hno_adj : ∀ u ∈ C₁, ∀ v ∈ C₂, ¬ G.Adj u v := by
          intro u hu v hv hadj
          obtain ⟨-, huHS, a, haAS, haHS, hreach⟩ := Finset.mem_filter.mp hu
          have hvHS : v ∈ H \ S := hC₂_sub hv
          have hadj' : G'.Adj ⟨u, huHS⟩ ⟨v, hvHS⟩ := hadj
          have hvC₁ : v ∈ C₁ :=
            Finset.mem_filter.mpr ⟨hvHS, hvHS, a, haAS, haHS, hreach.trans hadj'.reachable⟩
          exact (Finset.mem_sdiff.mp hv).2 hvC₁
        have hAS_ne : (A \ S).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hE
          have hle : #A ≤ #S := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hE)
          omega
        have hBS_ne : (B \ S).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hE
          have hle : #B ≤ #S := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hE)
          omega
        let H₁ : Finset V := C₁ ∪ S
        let H₂ : Finset V := C₂ ∪ S
        have hH₁_sub : H₁ ⊆ H :=
          Finset.union_subset (hC₁_sub.trans Finset.sdiff_subset) hSH
        have hH₂_sub : H₂ ⊆ H :=
          Finset.union_subset (hC₂_sub.trans Finset.sdiff_subset) hSH
        have hH₁_lt : #H₁ < #H := by
          obtain ⟨b, hb⟩ := hBS_ne
          have hbH : b ∈ H := hWH (hBW (Finset.mem_sdiff.mp hb).1)
          have hbNot : b ∉ H₁ := by
            intro hb1
            rcases Finset.mem_union.mp hb1 with hbC₁ | hbS
            · exact Finset.disjoint_left.mp hBS_disj_C₁ hb hbC₁
            · exact (Finset.mem_sdiff.mp hb).2 hbS
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hH₁_sub, fun hEq ↦ hbNot (hEq ▸ hbH)⟩)
        have hH₂_lt : #H₂ < #H := by
          obtain ⟨a, ha⟩ := hAS_ne
          have haH : a ∈ H := hWH (hAW (Finset.mem_sdiff.mp ha).1)
          have haNot : a ∉ H₂ := by
            intro ha2
            rcases Finset.mem_union.mp ha2 with haC₂ | haS
            · exact Finset.disjoint_left.mp hC₁C₂_disj (hAS_sub_C₁ ha) haC₂
            · exact (Finset.mem_sdiff.mp ha).2 haS
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hH₂_sub, fun hEq ↦ haNot (hEq ▸ haH)⟩)
        have hW₁_eq : (W ∩ H₁) ∪ S = (W ∩ C₁) ∪ S := by
          ext x; simp only [H₁, Finset.mem_union, Finset.mem_inter]; tauto
        have hW₂_eq : (W ∩ H₂) ∪ S = (W ∩ C₂) ∪ S := by
          ext x; simp only [H₂, Finset.mem_union, Finset.mem_inter]; tauto
        have hWC₁_disj_B : Disjoint (W ∩ C₁) B := by
          refine Finset.disjoint_left.mpr fun x hx hxB ↦ ?_
          have hxC₁ : x ∈ C₁ := (Finset.mem_inter.mp hx).2
          have hxNotS : x ∉ S := Finset.disjoint_left.mp hC₁_S_disj hxC₁
          exact Finset.disjoint_left.mp hBS_disj_C₁ (Finset.mem_sdiff.mpr ⟨hxB, hxNotS⟩) hxC₁
        have hWC₂_disj_A : Disjoint (W ∩ C₂) A := by
          refine Finset.disjoint_left.mpr fun x hx hxA ↦ ?_
          have hxC₂ : x ∈ C₂ := (Finset.mem_inter.mp hx).2
          have hxNotS : x ∉ S := Finset.disjoint_left.mp hC₂_S_disj hxC₂
          exact Finset.disjoint_left.mp hC₁C₂_disj
            (hAS_sub_C₁ (Finset.mem_sdiff.mpr ⟨hxA, hxNotS⟩)) hxC₂
        have hWC₁_card : #(W ∩ C₁) + #B ≤ s := by
          rw [← Finset.card_union_of_disjoint hWC₁_disj_B, ← hWeq]
          exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left hBW)
        have hWC₂_card : #(W ∩ C₂) + #A ≤ s := by
          rw [← Finset.card_union_of_disjoint hWC₂_disj_A, ← hWeq]
          exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left hAW)
        have hW₁_card : #((W ∩ H₁) ∪ S) ≤ s := by
          rw [hW₁_eq]
          have := Finset.card_union_le (W ∩ C₁) S
          omega
        have hW₂_card : #((W ∩ H₂) ∪ S) ≤ s := by
          rw [hW₂_eq]
          have := Finset.card_union_le (W ∩ C₂) S
          omega
        have hW₁_sub : (W ∩ H₁) ∪ S ⊆ H₁ :=
          Finset.union_subset Finset.inter_subset_right Finset.subset_union_right
        have hW₂_sub : (W ∩ H₂) ∪ S ⊆ H₂ :=
          Finset.union_subset Finset.inter_subset_right Finset.subset_union_right
        have hd₁ := ih_m H₁ ((W ∩ H₁) ∪ S) (by omega) hW₁_sub hW₁_card
        have hd₂ := ih_m H₂ ((W ∩ H₂) ∪ S) (by omega) hW₂_sub hW₂_card
        have hcovH : H ⊆ H₁ ∪ H₂ := by
          intro x hx
          by_cases hxS : x ∈ S
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxS)
          · by_cases hxC₁ : x ∈ C₁
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxC₁)
            · exact Finset.mem_union_right _ (Finset.mem_union_left _
                (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hx, hxS⟩, hxC₁⟩))
        have hinter : H₁ ∩ H₂ ⊆ S := by
          intro x hx
          obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
          rcases Finset.mem_union.mp hx1 with hxC₁ | hxS
          · rcases Finset.mem_union.mp hx2 with hxC₂ | hxS
            · exact (Finset.disjoint_left.mp hC₁C₂_disj hxC₁ hxC₂).elim
            · exact hxS
          · exact hxS
        have hSsub : S ⊆ H₁ ∩ H₂ :=
          Finset.subset_inter Finset.subset_union_right Finset.subset_union_right
        have hH₁S : H₁ \ S = C₁ := by
          ext x; simp only [H₁, Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨hx, hns⟩ ↦ hx.resolve_right hns,
            fun hx ↦ ⟨Or.inl hx, Finset.disjoint_left.mp hC₁_S_disj hx⟩⟩
        have hH₂S : H₂ \ S = C₂ := by
          ext x; simp only [H₂, Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨hx, hns⟩ ↦ hx.resolve_right hns,
            fun hx ↦ ⟨Or.inl hx, Finset.disjoint_left.mp hC₂_S_disj hx⟩⟩
        have hWS_card : #(W ∪ S) ≤ (s + k - 2) + 1 := by
          have := Finset.card_union_le W S
          omega
        exact isSubTreeDecomp_glue hH₁_sub hH₂_sub hcovH hinter hSsub hWH
          (by rw [hH₁S, hH₂S]; exact hno_adj) hWS_card hd₁ hd₂

/-- Every finite graph `G` with `s + k - 2 < G.treewidth` (`1 ≤ s`, `1 ≤ k`) contains a vertex
subset `U` of cardinality `s` that is externally `k`-connected in `G`. -/
theorem exists_isExternallyConnected_of_lt_treewidth [Finite V] {G : SimpleGraph V}
    {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (htw : s + k - 2 < G.treewidth) :
    ∃ U : Finset V, #U = s ∧ IsExternallyConnected G U k := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_contra hnone
  push Not at hnone
  obtain ⟨n, T, X, _, hT, _, hcov, hedge, hfib, hbag, -⟩ :=
    isSubTreeDecomp_of_not_exists_isExternallyConnected (G := G) hs hk hnone
      (Fintype.card V) Finset.univ ∅ le_rfl (Finset.empty_subset _) (by simp)
  have hTD : G.HasTreewidthLe (s + k - 2) := by
    refine ⟨n, T, X, ⟨hT, ?_, ?_, ?_⟩, hbag⟩
    · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact hcov v (Finset.mem_univ v)
    · intro u v hadj
      exact hedge u (Finset.mem_univ u) v (Finset.mem_univ v) hadj
    · intro v
      exact hfib v (Finset.mem_univ v)
  exact htw.not_ge (treewidth_le_iff_hasTreewidthLe.mpr hTD)

end ExternallyConnected

/-! ### Normal spanning trees -/

section NormalTree

variable {V : Type*}

/-- The ancestor set of `x` in a tree `T` rooted at `r`: all vertices lying on a `T`-path from `r`
to `x`. -/
def treeAnc (T : SimpleGraph V) (r x : V) : Set V :=
  {y : V | ∃ p : T.Walk r x, p.IsPath ∧ y ∈ p.support}

/-- The descendant set of `x` in a tree `T` rooted at `r`: all vertices `y` whose `T`-path from
`r` passes through `x`. -/
def treeDesc (T : SimpleGraph V) (r x : V) : Set V :=
  {y : V | ∃ p : T.Walk r y, p.IsPath ∧ x ∈ p.support}

/-- `T` is a *normal spanning tree* of `G` rooted at `r` if `T ≤ G`, `T` is a tree, and every
`G`-edge connects a `T`-ancestor and a `T`-descendant. -/
def IsNormalTree (G T : SimpleGraph V) (r : V) : Prop :=
  T ≤ G ∧ T.IsTree ∧ ∀ ⦃u v : V⦄, G.Adj u v → u ∈ treeAnc T r v ∨ v ∈ treeAnc T r u

@[simp]
lemma mem_treeAnc_iff_mem_treeDesc {T : SimpleGraph V} {r x y : V} :
    x ∈ treeAnc T r y ↔ y ∈ treeDesc T r x := Iff.rfl

lemma self_mem_treeAnc {T : SimpleGraph V} (hT : T.IsTree) (r x : V) :
    x ∈ treeAnc T r x := by
  obtain ⟨p, hp, -⟩ := hT.existsUnique_path r x
  exact ⟨p, hp, p.end_mem_support⟩

lemma root_mem_treeAnc {T : SimpleGraph V} (hT : T.IsTree) (r x : V) :
    r ∈ treeAnc T r x := by
  obtain ⟨p, hp, -⟩ := hT.existsUnique_path r x
  exact ⟨p, hp, p.start_mem_support⟩

lemma self_mem_treeDesc {T : SimpleGraph V} (hT : T.IsTree) (r x : V) :
    x ∈ treeDesc T r x := self_mem_treeAnc hT r x

lemma treeAnc_trans {T : SimpleGraph V} (hT : T.IsTree) {r x y z : V}
    (hxy : x ∈ treeAnc T r y) (hyz : y ∈ treeAnc T r z) :
    x ∈ treeAnc T r z := by
  classical
  obtain ⟨p, hp, hxp⟩ := hxy
  obtain ⟨q, hq, hyq⟩ := hyz
  have htake_path : (q.takeUntil y hyq).IsPath := hq.takeUntil hyq
  have hp_eq : p = q.takeUntil y hyq := (hT.existsUnique_path r y).unique hp htake_path
  refine ⟨q, hq, ?_⟩
  rw [hp_eq] at hxp
  exact (q.isSubwalk_takeUntil hyq).support_subset hxp

/-- In a normal spanning tree `T` of `G` rooted at `r`, every `G`-edge leaving `treeDesc T r x`
must land in `treeAnc T r x \ {x}`. -/
theorem IsNormalTree.adj_mem_treeAnc_of_mem_treeDesc {G T : SimpleGraph V} {r x u v : V}
    (hN : IsNormalTree G T r) (hadj : G.Adj u v)
    (hu : u ∈ treeDesc T r x) (hv : v ∉ treeDesc T r x) :
    v ∈ treeAnc T r x ∧ v ≠ x := by
  classical
  have hvne : v ≠ x := fun h ↦ hv (h ▸ self_mem_treeDesc hN.2.1 r x)
  rcases hN.2.2 hadj with huv | hvu
  · exact (hv (treeAnc_trans hN.2.1 hu huv)).elim
  · obtain ⟨p, hp, hxp⟩ := hu
    obtain ⟨q, hq, hvq⟩ := hvu
    have hpq : q = p := (hN.2.1.existsUnique_path r u).unique hq hp
    rw [hpq] at hvq
    by_cases hv_take : v ∈ (p.takeUntil x hxp).support
    · exact ⟨⟨p.takeUntil x hxp, hp.takeUntil hxp, hv_take⟩, hvne⟩
    · have hv_drop : v ∈ (p.dropUntil x hxp).support := by
        have hspec := Walk.take_spec p hxp
        have hmem : v ∈ ((p.takeUntil x hxp).append (p.dropUntil x hxp)).support := by
          rwa [hspec]
        rcases (Walk.mem_support_append_iff _ _).mp hmem with h1 | h2
        · exact (hv_take h1).elim
        · exact h2
      have hx_in_v : x ∈ (p.takeUntil v hvq).support := by
        let q₁ := p.takeUntil x hxp
        let q₂ := (p.dropUntil x hxp).takeUntil v hv_drop
        let q₃ := (p.dropUntil x hxp).dropUntil v hv_drop
        have heq : (q₁.append q₂).append q₃ = p := by
          rw [← Walk.append_assoc, Walk.take_spec (p.dropUntil x hxp) hv_drop, Walk.take_spec p hxp]
        have hpath : (q₁.append q₂).IsPath := by
          refine Walk.IsPath.mk' (List.Nodup.of_append_left (l₂ := q₃.support.tail) ?_)
          rw [← Walk.support_append, heq]
          exact hp.support_nodup
        have hx_mem : x ∈ (q₁.append q₂).support :=
          (Walk.mem_support_append_iff q₁ q₂).mpr (Or.inl q₁.end_mem_support)
        exact ((hN.2.1.existsUnique_path r v).unique (hp.takeUntil hvq) hpath) ▸ hx_mem
      exact (hv ⟨p.takeUntil v hvq, hp.takeUntil hvq, hx_in_v⟩).elim

/-- Any `G`-walk starting inside `treeDesc T r x` and ending outside `treeDesc T r x` meets
`treeAnc T r x`. -/
theorem IsNormalTree.exists_mem_treeAnc_of_walk {G T : SimpleGraph V} {r x u v : V}
    (hN : IsNormalTree G T r) (p : G.Walk u v)
    (hu : u ∈ treeDesc T r x) (hv : v ∉ treeDesc T r x) :
    ∃ z ∈ p.support, z ∈ treeAnc T r x := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b c hadj p' ih =>
    by_cases hb : b ∈ treeDesc T r x
    · obtain ⟨z, hz, hzA⟩ := ih hb hv
      exact ⟨z, List.mem_cons_of_mem _ hz, hzA⟩
    · exact ⟨b, List.mem_cons_of_mem _ p'.start_mem_support,
        (hN.adj_mem_treeAnc_of_mem_treeDesc hadj hu hb).1⟩

private lemma exists_isNormalTree_aux :
    ∀ (n : ℕ) (V : Type*) [Fintype V] (_ : Fintype.card V = n)
      (G : SimpleGraph V) (_ : G.Connected) (r : V),
      ∃ T : SimpleGraph V, IsNormalTree G T r := by
  intro n
  refine Nat.strongRecOn n fun n ih V _ hcard G hconn r ↦ ?_
  classical
  let G' := G.induce ({r}ᶜ : Set V)
  let compOf (x : {v : V // v ≠ r}) : G'.ConnectedComponent := G'.connectedComponentMk x
  have hcomp_adj (C : G'.ConnectedComponent) :
      ∃ y : {v : V // v ≠ r}, compOf y = C ∧ G.Adj r y.1 := by
    obtain ⟨x, hx⟩ := C.nonempty_supp
    obtain ⟨p⟩ := hconn.preconnected r x.1
    let q := p.toPath.val
    have hex : ∃ y : {v : V // v ≠ r}, G.Adj r y.1 ∧ G'.Reachable y x := by
      have hpath_step : ∀ {a b : V} (w : G.Walk a b), w.IsPath → a = r → b = x.1 →
          ∃ y : {v : V // v ≠ r}, G.Adj r y.1 ∧ G'.Reachable y x := by
        intro a b w hw ha hb
        cases w with
        | nil => exact (x.2 (Set.mem_singleton_iff.mpr (hb.symm.trans ha))).elim
        | @cons _ c _ hadj w' =>
          subst a
          subst hb
          have hnot_r : r ∉ w'.support := hw.start_notMem_tail_support
          have hc_ne : c ≠ r := fun hc ↦ hnot_r (hc ▸ w'.start_mem_support)
          refine ⟨⟨c, hc_ne⟩, hadj, ?_⟩
          exact ⟨(w'.induce ({r}ᶜ : Set V) (fun z hz hzr ↦ hnot_r (hzr ▸ hz))).copy rfl
            (Subtype.eta x x.2)⟩
      exact hpath_step q p.toPath.property rfl rfl
    obtain ⟨y, hadj, hreach⟩ := hex
    refine ⟨y, ?_, hadj⟩
    have hcyx : compOf y = compOf x := ConnectedComponent.eq.mpr hreach
    rw [hcyx]
    exact hx
  choose rootC hrootC_mem hrootC_adj using hcomp_adj
  let V_C (C : G'.ConnectedComponent) : Set V := Subtype.val '' C.supp
  have hC_card (C : G'.ConnectedComponent) : Fintype.card (V_C C) < n := by
    rw [← hcard]
    refine Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
      fun hsurj ↦ ?_
    rcases hsurj r with ⟨a, ha⟩
    rcases a.2 with ⟨x, -, hxa⟩
    exact x.2 (Set.mem_singleton_iff.mpr (hxa.trans ha))
  have hC_conn (C : G'.ConnectedComponent) : (G.induce (V_C C)).Connected := by
    refine (connected_iff _).mpr ⟨?_, ⟨⟨(rootC C).1, ⟨rootC C, hrootC_mem C, rfl⟩⟩⟩⟩
    rintro ⟨u, ⟨xu, hxu, rfl⟩⟩ ⟨v, ⟨xv, hxv, rfl⟩⟩
    have hreach : G'.Reachable xu xv := ConnectedComponent.eq.mp (hxu.trans hxv.symm)
    obtain ⟨p⟩ := hreach
    have hmem_p : ∀ z ∈ p.support, z.1 ∈ V_C C := by
      intro z hz
      have hrz : G'.Reachable xu z := ⟨p.takeUntil z hz⟩
      exact ⟨z, (ConnectedComponent.eq.mpr hrz).symm.trans hxu, rfl⟩
    let φ : G'.induce {z | z.1 ∈ V_C C} →g G.induce (V_C C) :=
      { toFun := fun z ↦ ⟨z.1.1, z.2⟩, map_rel' := fun h ↦ h }
    exact ⟨(p.induce {z | z.1 ∈ V_C C} hmem_p).map φ⟩
  have hC_tree (C : G'.ConnectedComponent) :
      ∃ T_C : SimpleGraph (V_C C),
        IsNormalTree (G.induce (V_C C)) T_C ⟨(rootC C).1, ⟨rootC C, hrootC_mem C, rfl⟩⟩ :=
    ih (Fintype.card (V_C C)) (hC_card C) (V_C C) rfl (G.induce (V_C C)) (hC_conn C)
      ⟨(rootC C).1, ⟨rootC C, hrootC_mem C, rfl⟩⟩
  choose TC hTC using hC_tree
  let T : SimpleGraph V := {
    Adj u v :=
      (u = r ∧ ∃ C, v = (rootC C).1) ∨
      (v = r ∧ ∃ C, u = (rootC C).1) ∨
      ∃ C, ∃ hu : u ∈ V_C C, ∃ hv : v ∈ V_C C, (TC C).Adj ⟨u, hu⟩ ⟨v, hv⟩
    symm := ⟨fun u v h ↦ by
      rcases h with h1 | h2 | ⟨C, hu, hv, hadj⟩
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr ⟨C, hv, hu, hadj.symm⟩)⟩
    loopless := ⟨fun u h ↦ by
      rcases h with ⟨rfl, C, hC⟩ | ⟨rfl, C, hC⟩ | ⟨C, hu, _, hadj⟩
      · exact (rootC C).2 hC.symm
      · exact (rootC C).2 hC.symm
      · exact (TC C).loopless.irrefl ⟨u, hu⟩ hadj⟩
  }
  have hT_le : T ≤ G := by
    intro u v h
    rcases h with ⟨rfl, C, rfl⟩ | ⟨rfl, C, rfl⟩ | ⟨C, hu, hv, hadj⟩
    · exact hrootC_adj C
    · exact (hrootC_adj C).symm
    · exact (hTC C).1 hadj
  have hVC_disj {C₁ C₂ : G'.ConnectedComponent} {x : V}
      (hx₁ : x ∈ V_C C₁) (hx₂ : x ∈ V_C C₂) : C₁ = C₂ := by
    obtain ⟨y₁, hy₁, rfl⟩ := hx₁
    obtain ⟨y₂, hy₂, heq⟩ := hx₂
    have : y₁ = y₂ := Subtype.ext heq.symm
    subst this
    exact hy₁.symm.trans hy₂
  have hVC_not_r {C : G'.ConnectedComponent} : r ∉ V_C C := by
    rintro ⟨y, -, hy⟩; exact y.2 hy
  let embC (C : G'.ConnectedComponent) : TC C →g T :=
    { toFun := Subtype.val, map_rel' := fun {a b} h ↦ Or.inr (Or.inr ⟨C, a.2, b.2, h⟩) }
  have hwalk_stay (C : G'.ConnectedComponent) :
      ∀ {x y : V} (p : T.Walk x y), r ∉ p.support → (hx : x ∈ V_C C) →
        ∃ (hy : y ∈ V_C C) (q : (TC C).Walk ⟨x, hx⟩ ⟨y, hy⟩), p = q.map (embC C) := by
    intro x y p
    induction p with
    | nil => intro _ hx; exact ⟨hx, Walk.nil, rfl⟩
    | @cons a b c hadj p' ih =>
      intro hnr ha
      have ha_ne : a ≠ r := fun h ↦ hnr (h ▸ Walk.start_mem_support _)
      have hnr' : r ∉ p'.support := fun h ↦ hnr (List.mem_cons_of_mem _ h)
      have hb_ne : b ≠ r := fun h ↦ hnr' (h ▸ p'.start_mem_support)
      rcases hadj with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨C', ha', hb', hadjC⟩
      · exact (ha_ne h1).elim
      · exact (hb_ne h2).elim
      · have hCC : C' = C := hVC_disj ha' ha
        subst hCC
        obtain ⟨hc, q, hq⟩ := ih hnr' hb'
        exact ⟨hc, Walk.cons hadjC q, by simp [hq, embC]⟩
  have hT_conn : T.Connected := by
    have hreach_r (x : V) : T.Reachable r x := by
      by_cases hxr : x = r
      · rw [hxr]
      · let C := compOf ⟨x, hxr⟩
        have hxC : x ∈ V_C C := ⟨⟨x, hxr⟩, rfl, rfl⟩
        have hrC : (rootC C).1 ∈ V_C C := ⟨rootC C, hrootC_mem C, rfl⟩
        obtain ⟨p⟩ := (hTC C).2.1.1.preconnected ⟨(rootC C).1, hrC⟩ ⟨x, hxC⟩
        have hadj : T.Adj r (rootC C).1 := Or.inl ⟨rfl, C, rfl⟩
        exact ⟨Walk.cons hadj (p.map (embC C))⟩
    exact (connected_iff T).mpr ⟨fun x y ↦ (hreach_r x).symm.trans (hreach_r y), ⟨r⟩⟩
  have hT_acyc : T.IsAcyclic := by
    intro z c hc
    by_cases hrmem : r ∈ c.support
    · let c' := c.rotate r hrmem
      have hc' : c'.IsCycle := hc.rotate hrmem
      cases hcw : c' with
      | nil => exact hc'.ne_nil hcw
      | @cons _ b _ hadj p' =>
        have hnr_dl : r ∉ p'.support.dropLast := by
          have hnodup : (Walk.cons hadj p').support.tail.Nodup := by
            rw [← hcw]; exact hc'.support_nodup
          have htail : (Walk.cons hadj p').support.tail = p'.support := rfl
          rw [htail] at hnodup
          intro hmem_dl
          have hne_nil : p'.support ≠ [] := Walk.support_ne_nil p'
          have hlast : p'.support.getLast hne_nil = r := Walk.getLast_support p'
          have hsplit : p'.support = p'.support.dropLast ++ [r] := by
            have h := (List.dropLast_append_getLast hne_nil).symm
            rwa [hlast] at h
          rw [hsplit, List.nodup_append] at hnodup
          exact hnodup.2.2 r hmem_dl r (List.mem_singleton_self r) rfl
        cases hrevw : p'.reverse with
        | nil => exact T.loopless.irrefl r hadj
        | @cons _ w _ hadj_last q_rev =>
          have hq_eq : p' = q_rev.reverse.concat hadj_last.symm := by
            have := congrArg Walk.reverse hrevw
            simpa [Walk.reverse_cons, Walk.concat_eq_append] using this
          have hnr_q : r ∉ q_rev.reverse.support := by
            have hsup : q_rev.reverse.support = p'.support.dropLast := by
              rw [hq_eq, Walk.support_concat, List.dropLast_concat]
            rw [hsup]; exact hnr_dl
          have hb_root : ∃ C, b = (rootC C).1 := by
            rcases hadj with ⟨-, C, hC⟩ | ⟨-, C, hC⟩ | ⟨C, hrC, _⟩
            · exact ⟨C, hC⟩
            · exact ((rootC C).2 hC.symm).elim
            · exact (hVC_not_r hrC).elim
          obtain ⟨C, rfl⟩ := hb_root
          have hbC : (rootC C).1 ∈ V_C C := ⟨rootC C, hrootC_mem C, rfl⟩
          obtain ⟨hwC, -, -⟩ := hwalk_stay C q_rev.reverse hnr_q hbC
          have hw_root : ∃ C', w = (rootC C').1 := by
            rcases hadj_last with ⟨-, C', hC'⟩ | ⟨-, C', hC'⟩ | ⟨C', hrC', _⟩
            · exact ⟨C', hC'⟩
            · exact ((rootC C').2 hC'.symm).elim
            · exact (hVC_not_r hrC').elim
          obtain ⟨C', rfl⟩ := hw_root
          have hCC' : C = C' := hVC_disj hwC ⟨rootC C', hrootC_mem C', rfl⟩
          subst hCC'
          have hnodup_edges : (Walk.cons hadj p').edges.Nodup := by
            rw [← hcw]; exact hc'.edges_nodup
          have hmem_last : s((rootC C).1, r) ∈ p'.edges := by
            rw [hq_eq, Walk.edges_concat, List.concat_eq_append]
            exact List.mem_concat_self
          rw [Walk.edges_cons, List.nodup_cons, Sym2.eq_swap] at hnodup_edges
          exact hnodup_edges.1 hmem_last
    · have hz_ne : z ≠ r := fun h ↦ hrmem (h ▸ c.start_mem_support)
      let C := compOf ⟨z, hz_ne⟩
      have hzC : z ∈ V_C C := ⟨⟨z, hz_ne⟩, rfl, rfl⟩
      obtain ⟨_, q, hq⟩ := hwalk_stay C c hrmem hzC
      rw [hq] at hc
      exact (hTC C).2.1.isAcyclic q hc.of_map
  have hT_tree : T.IsTree := ⟨hT_conn, hT_acyc⟩
  refine ⟨T, hT_le, hT_tree, fun u v hadj ↦ ?_⟩
  by_cases hur : u = r
  · exact Or.inl (hur ▸ root_mem_treeAnc hT_tree r v)
  · by_cases hvr : v = r
    · exact Or.inr (hvr ▸ root_mem_treeAnc hT_tree r u)
    · have hadj' : G'.Adj ⟨u, hur⟩ ⟨v, hvr⟩ := hadj
      let C := compOf ⟨u, hur⟩
      have huC : u ∈ V_C C := ⟨⟨u, hur⟩, rfl, rfl⟩
      have hvC : v ∈ V_C C := ⟨⟨v, hvr⟩, (ConnectedComponent.eq.mpr hadj'.reachable).symm, rfl⟩
      have hadjC : (G.induce (V_C C)).Adj ⟨u, huC⟩ ⟨v, hvC⟩ := hadj
      have lift_anc {a b : V_C C}
          (hab : a ∈ treeAnc (TC C) ⟨(rootC C).1, ⟨rootC C, hrootC_mem C, rfl⟩⟩ b) :
          a.1 ∈ treeAnc T r b.1 := by
        obtain ⟨q, hq, haq⟩ := hab
        have hstep : T.Adj r (rootC C).1 := Or.inl ⟨rfl, C, rfl⟩
        have hr_not : r ∉ (q.map (embC C)).support := by
          rw [Walk.support_map, List.mem_map]
          rintro ⟨z, -, hzr⟩
          change z.1 = r at hzr
          exact hVC_not_r (hzr ▸ z.2)
        refine ⟨Walk.cons hstep (q.map (embC C)),
          Walk.IsPath.cons (hq.map Subtype.val_injective) hr_not,
          List.mem_cons_of_mem _ ?_⟩
        rw [Walk.support_map]
        exact List.mem_map_of_mem haq
      rcases (hTC C).2.2 hadjC with huv | hvu
      · exact Or.inl (lift_anc huv)
      · exact Or.inr (lift_anc hvu)

/-- Every connected finite graph `G` has a normal spanning tree rooted at any chosen vertex `r`. -/
theorem exists_isNormalTree [Finite V] {G : SimpleGraph V} (hconn : G.Connected) (r : V) :
    ∃ T : SimpleGraph V, IsNormalTree G T r := by
  let _ : Fintype V := Fintype.ofFinite V
  exact exists_isNormalTree_aux (Fintype.card V) V rfl G hconn r

end NormalTree

end SimpleGraph
