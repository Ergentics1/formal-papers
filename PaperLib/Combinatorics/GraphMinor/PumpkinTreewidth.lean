module

public import PaperLib.Combinatorics.GraphMinor.PumpkinMinor
public import PaperLib.Combinatorics.GraphMinor.Treewidth

/-!
# Single-Pumpkin Treewidth Threshold (Reed–Wood Lemma 3.2)

This module proves the unconditional sharp single-pumpkin treewidth bound and Reed–Wood's
Lemma 3.2 on finite simple graphs:

1. **Tree gluing across a bridge edge (`joinTreesAt`)**: attaching two finite trees along a single
   prescribed edge preserves `IsTree`, verified via `SimpleGraph.IsBridge`.
2. **Connected-frontier peeling**: for a finite simple graph `G` with `¬ G.HasPumpkinMinor r`
   (`1 ≤ r`), any connected core `C` and disjoint connected subgraph `W` have at most `r - 1`
   crossing edges, hence the frontier `N_C(W)` has cardinality at most `r - 1`. Peeling a pivot
   `w₀ ∈ W` adjacent to `C` (or arbitrary when the frontier is empty) yields a root bag
   `insert w₀ N_C(W)` of size at most `r` and strictly smaller connected components of `W \ {w₀}`,
   producing a tree decomposition of `G` of width at most `r - 1`.
3. **Treewidth threshold theorems**: `hasTreewidthLe_of_not_hasPumpkinMinor`,
   `treewidth_le_sub_one_of_not_hasPumpkinMinor`, `hasPumpkinMinor_of_le_treewidth`,
   `hasPumpkinMinor_of_two_mul_sub_one_le_treewidth`, and
   `treewidth_le_two_mul_sub_two_of_not_hasPumpkinMinor`, together with sharpness witnesses on
   `completeGraph (Fin 2)` and `completeGraph (Fin 3)`.

## Main declarations

* `SimpleGraph.hasTreewidthLe_of_not_hasPumpkinMinor`: `¬ G.HasPumpkinMinor r →
  G.HasTreewidthLe (r - 1)` for `1 ≤ r`.
* `SimpleGraph.treewidth_le_sub_one_of_not_hasPumpkinMinor`: `¬ G.HasPumpkinMinor r →
  G.treewidth ≤ r - 1` for `1 ≤ r`.
* `SimpleGraph.hasPumpkinMinor_of_le_treewidth`: sharp threshold `r ≤ G.treewidth →
  G.HasPumpkinMinor r` for `1 ≤ r`.
* `SimpleGraph.hasPumpkinMinor_of_two_mul_sub_one_le_treewidth`: Reed–Wood Lemma 3.2
  (`2 * r - 1 ≤ G.treewidth → G.HasPumpkinMinor r` for `1 ≤ r`).
* `SimpleGraph.treewidth_le_two_mul_sub_two_of_not_hasPumpkinMinor`: contrapositive bound
  `¬ G.HasPumpkinMinor r → G.treewidth ≤ 2 * r - 2` for `1 ≤ r`.
-/

@[expose] public section

namespace SimpleGraph

section TreewidthThreshold

variable {V : Type*}

private def joinTreesAt {I J : Type*} (T₁ : SimpleGraph I) (r₁ : I)
    (T₂ : SimpleGraph J) (r₂ : J) : SimpleGraph (I ⊕ J) where
  Adj
    | .inl x, .inl y => T₁.Adj x y
    | .inr x, .inr y => T₂.Adj x y
    | .inl x, .inr y => x = r₁ ∧ y = r₂
    | .inr x, .inl y => x = r₂ ∧ y = r₁
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b <;> [exact h.symm; exact ⟨h.2, h.1⟩; exact ⟨h.2, h.1⟩; exact h.symm]⟩
  loopless := ⟨fun a h ↦ by cases a <;> exact SimpleGraph.irrefl _ h⟩

private lemma walk_same_side_of_not_bridge {I J : Type*} {T₁ : SimpleGraph I} {r₁ : I}
    {T₂ : SimpleGraph J} {r₂ : J} {a b : I ⊕ J}
    (p : (joinTreesAt T₁ r₁ T₂ r₂).Walk a b)
    (he : s(Sum.inl r₁, Sum.inr r₂) ∉ p.edges) :
    ∀ z ∈ p.support, z.isLeft = a.isLeft := by
  induction p with
  | nil => intro z hz; rcases List.mem_singleton.mp hz with rfl; rfl
  | @cons u v _ hadj _ ih =>
    intro z hz
    have hne : s(u, v) ≠ s(Sum.inl r₁, Sum.inr r₂) := fun h ↦ he (by simp [h])
    have huv : v.isLeft = u.isLeft := by
      cases u <;> cases v
      · rfl
      · obtain ⟨rfl, rfl⟩ := hadj; exact (hne rfl).elim
      · obtain ⟨rfl, rfl⟩ := hadj; exact (hne Sym2.eq_swap).elim
      · rfl
    rcases List.mem_cons.mp hz with rfl | hz'
    · rfl
    · exact (ih (fun h ↦ he (List.mem_cons_of_mem _ h)) z hz').trans huv

private lemma isTree_joinTreesAt {I J : Type*} {T₁ : SimpleGraph I} {r₁ : I}
    {T₂ : SimpleGraph J} {r₂ : J} (h₁ : T₁.IsTree) (h₂ : T₂.IsTree) :
    (joinTreesAt T₁ r₁ T₂ r₂).IsTree := by
  let G := joinTreesAt T₁ r₁ T₂ r₂
  refine ⟨?_, ?_⟩
  · have hbr : G.Reachable (.inl r₁) (.inr r₂) :=
      Adj.reachable (show G.Adj (.inl r₁) (.inr r₂) from ⟨rfl, rfl⟩)
    let ιL : T₁ →g G := { toFun := Sum.inl, map_rel' := id }
    let ιR : T₂ →g G := { toFun := Sum.inr, map_rel' := id }
    have to_r₁ : ∀ z : I ⊕ J, G.Reachable (.inl r₁) z
      | .inl x => (h₁.connected r₁ x).map ιL
      | .inr y => hbr.trans ((h₂.connected r₂ y).map ιR)
    exact (connected_iff _).mpr ⟨fun a b ↦ (to_r₁ a).symm.trans (to_r₁ b), ⟨.inl r₁⟩⟩
  · have hbridge : G.IsBridge s(.inl r₁, .inr r₂) :=
      isBridge_iff_forall_walk_mem_edges.mpr fun p ↦ by
        by_contra hnot
        have := walk_same_side_of_not_bridge p hnot (.inr r₂) p.end_mem_support
        simp at this
    intro a c hc
    have he : s(Sum.inl r₁, Sum.inr r₂) ∉ c.edges := hbridge.notMem_edges_of_isCycle hc
    have hall : ∀ z ∈ c.support, z.isLeft = a.isLeft := walk_same_side_of_not_bridge c he
    cases a with
    | inl x =>
      let S : Set (I ⊕ J) := {z | z.isLeft = true}
      have hsub : ∀ z ∈ c.support, z ∈ S := hall
      let cS := c.induce S hsub
      have hcS : cS.IsCycle := Walk.IsCycle.of_map ((Walk.map_induce c hsub).symm ▸ hc)
      let f : G.induce S →g T₁ :=
        { toFun := fun z ↦ match z with | ⟨.inl u, _⟩ => u
          map_rel' := @fun z₁ z₂ hadj ↦ by
            rcases z₁ with ⟨u | _, h₁⟩ <;> rcases z₂ with ⟨v | _, h₂⟩ <;> simp [S] at h₁ h₂
            exact hadj }
      have hfinj : Function.Injective f := fun z₁ z₂ h ↦ by
        rcases z₁ with ⟨u | _, h₁⟩ <;> rcases z₂ with ⟨v | _, h₂⟩ <;> simp [S] at h₁ h₂
        exact Subtype.ext (congrArg Sum.inl h)
      exact h₁.isAcyclic (cS.map f) (hcS.map hfinj)
    | inr x =>
      let S : Set (I ⊕ J) := {z | z.isLeft = false}
      have hsub : ∀ z ∈ c.support, z ∈ S := hall
      let cS := c.induce S hsub
      have hcS : cS.IsCycle := Walk.IsCycle.of_map ((Walk.map_induce c hsub).symm ▸ hc)
      let f : G.induce S →g T₂ :=
        { toFun := fun z ↦ match z with | ⟨.inr u, _⟩ => u
          map_rel' := @fun z₁ z₂ hadj ↦ by
            rcases z₁ with ⟨_ | u, h₁⟩ <;> rcases z₂ with ⟨_ | v, h₂⟩ <;> simp [S] at h₁ h₂
            exact hadj }
      have hfinj : Function.Injective f := fun z₁ z₂ h ↦ by
        rcases z₁ with ⟨_ | u, h₁⟩ <;> rcases z₂ with ⟨_ | v, h₂⟩ <;> simp [S] at h₁ h₂
        exact Subtype.ext (congrArg Sum.inr h)
      exact h₂.isAcyclic (cS.map f) (hcS.map hfinj)

private def HasRootedDecomp (G : SimpleGraph V) (r : ℕ) (S B : Set V) : Prop :=
  ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V) (root : Fin n),
    T.IsTree ∧ (⋃ t, X t) = S ∧
      (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → ∃ t, u ∈ X t ∧ v ∈ X t) ∧
      (∀ v : V, (T.induce {t | v ∈ X t}).Preconnected) ∧
      (∀ t, (X t).Finite ∧ (X t).ncard ≤ r) ∧ B ⊆ X root

private lemma hasRootedDecomp_reindex {G : SimpleGraph V} {I : Type*} [Finite I] {r : ℕ}
    {S B : Set V} {T : SimpleGraph I} {X : I → Set V} {root : I}
    (hT : T.IsTree) (hcov : (⋃ t, X t) = S)
    (hedge : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → ∃ t, u ∈ X t ∧ v ∈ X t)
    (hfib : ∀ v : V, (T.induce {t | v ∈ X t}).Preconnected)
    (hsize : ∀ t, (X t).Finite ∧ (X t).ncard ≤ r) (hroot : B ⊆ X root) :
    HasRootedDecomp G r S B := by
  let _ : Fintype I := Fintype.ofFinite I
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let φ : T.comap e ≃g T := { toEquiv := e, map_rel_iff' := Iff.rfl }
  refine ⟨Fintype.card I, T.comap e, X ∘ e, e.symm root, φ.isTree_iff.mpr hT, ?_, ?_, ?_,
    fun t ↦ hsize (e t), by simpa using hroot⟩
  · ext v; simp only [Set.mem_iUnion, Function.comp_apply]
    exact ⟨fun ⟨t, ht⟩ ↦ hcov ▸ Set.mem_iUnion.mpr ⟨e t, ht⟩, fun hv ↦ by
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hcov.symm ▸ hv); exact ⟨e.symm t, by simpa using ht⟩⟩
  · intro u hu v hv hadj
    obtain ⟨t, htu, htv⟩ := hedge u hu v hv hadj
    exact ⟨e.symm t, by simpa using htu, by simpa using htv⟩
  · intro v ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    obtain ⟨p⟩ := hfib v ⟨e t₁, ht₁⟩ ⟨e t₂, ht₂⟩
    let ψ : T.induce {t | v ∈ X t} →g (T.comap e).induce {t | v ∈ (X ∘ e) t} :=
      { toFun := fun z ↦ ⟨e.symm z.1, by
          change v ∈ X (e (e.symm z.1)); rw [e.apply_symm_apply]; exact z.2⟩
        map_rel' := by intro a b h; simpa using h }
    exact ⟨(p.map ψ).copy (Subtype.ext (e.symm_apply_apply t₁))
      (Subtype.ext (e.symm_apply_apply t₂))⟩

private lemma hasRootedDecomp_join {G : SimpleGraph V} {r : ℕ} {S₁ S₂ B₁ B₂ : Set V}
    (h₁ : HasRootedDecomp G r S₁ B₁) (h₂ : HasRootedDecomp G r S₂ B₂)
    (hinter : S₁ ∩ S₂ ⊆ B₁ ∩ B₂) (hno : ∀ u ∈ S₁ \ S₂, ∀ v ∈ S₂ \ S₁, ¬ G.Adj u v) :
    HasRootedDecomp G r (S₁ ∪ S₂) B₁ := by
  classical
  obtain ⟨n₁, T₁, X₁, r₁, hT₁, hcov₁, hedge₁, hfib₁, hsize₁, hroot₁⟩ := h₁
  obtain ⟨n₂, T₂, X₂, r₂, hT₂, hcov₂, hedge₂, hfib₂, hsize₂, hroot₂⟩ := h₂
  let T := joinTreesAt T₁ r₁ T₂ r₂
  let X : Fin n₁ ⊕ Fin n₂ → Set V := Sum.elim X₁ X₂
  refine hasRootedDecomp_reindex (T := T) (X := X) (root := .inl r₁)
    (isTree_joinTreesAt hT₁ hT₂) ?_ ?_ ?_ (by rintro (t | t) <;> [exact hsize₁ t; exact hsize₂ t])
    hroot₁
  · ext v; simp only [Set.mem_iUnion, Set.mem_union, X]
    constructor
    · rintro ⟨t | t, ht⟩
      · exact Or.inl (hcov₁ ▸ Set.mem_iUnion.mpr ⟨t, ht⟩)
      · exact Or.inr (hcov₂ ▸ Set.mem_iUnion.mpr ⟨t, ht⟩)
    · rintro (hv | hv)
      · obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hcov₁.symm ▸ hv); exact ⟨.inl t, ht⟩
      · obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hcov₂.symm ▸ hv); exact ⟨.inr t, ht⟩
  · intro u hu v hv hadj
    by_cases hu₁ : u ∈ S₁ <;> by_cases hv₁ : v ∈ S₁
    · obtain ⟨t, htu, htv⟩ := hedge₁ u hu₁ v hv₁ hadj; exact ⟨.inl t, htu, htv⟩
    · have hv₂ : v ∈ S₂ := hv.resolve_left hv₁
      have hu₂ : u ∈ S₂ := by by_contra h; exact hno u ⟨hu₁, h⟩ v ⟨hv₂, hv₁⟩ hadj
      obtain ⟨t, htu, htv⟩ := hedge₂ u hu₂ v hv₂ hadj; exact ⟨.inr t, htu, htv⟩
    · have hu₂ : u ∈ S₂ := hu.resolve_left hu₁
      have hv₂ : v ∈ S₂ := by by_contra h; exact hno v ⟨hv₁, h⟩ u ⟨hu₂, hu₁⟩ hadj.symm
      obtain ⟨t, htu, htv⟩ := hedge₂ u hu₂ v hv₂ hadj; exact ⟨.inr t, htu, htv⟩
    · obtain ⟨t, htu, htv⟩ := hedge₂ u (hu.resolve_left hu₁) v (hv.resolve_left hv₁) hadj
      exact ⟨.inr t, htu, htv⟩
  · intro v ⟨a, ha⟩ ⟨b, hb⟩
    let ιL : T₁.induce {t | v ∈ X₁ t} →g T.induce {t | v ∈ X t} :=
      { toFun := fun z ↦ ⟨.inl z.1, z.2⟩, map_rel' := fun h ↦ h }
    let ιR : T₂.induce {t | v ∈ X₂ t} →g T.induce {t | v ∈ X t} :=
      { toFun := fun z ↦ ⟨.inr z.1, z.2⟩, map_rel' := fun h ↦ h }
    have liftL : ∀ {t₁ t₂ : Fin n₁} (h₁' : v ∈ X₁ t₁) (h₂' : v ∈ X₁ t₂),
        (T.induce {t | v ∈ X t}).Reachable ⟨.inl t₁, h₁'⟩ ⟨.inl t₂, h₂'⟩ :=
      fun {t₁ t₂} h₁' h₂' ↦ (hfib₁ v ⟨t₁, h₁'⟩ ⟨t₂, h₂'⟩).map ιL
    have liftR : ∀ {t₁ t₂ : Fin n₂} (h₁' : v ∈ X₂ t₁) (h₂' : v ∈ X₂ t₂),
        (T.induce {t | v ∈ X t}).Reachable ⟨.inr t₁, h₁'⟩ ⟨.inr t₂, h₂'⟩ :=
      fun {t₁ t₂} h₁' h₂' ↦ (hfib₂ v ⟨t₁, h₁'⟩ ⟨t₂, h₂'⟩).map ιR
    have cross : ∀ {t₁ : Fin n₁} {t₂ : Fin n₂} (h₁' : v ∈ X₁ t₁) (h₂' : v ∈ X₂ t₂),
        (T.induce {t | v ∈ X t}).Reachable ⟨.inl t₁, h₁'⟩ ⟨.inr t₂, h₂'⟩ :=
      fun {t₁ t₂} h₁' h₂' ↦ by
        have hvB := hinter ⟨hcov₁ ▸ Set.mem_iUnion.mpr ⟨t₁, h₁'⟩,
          hcov₂ ▸ Set.mem_iUnion.mpr ⟨t₂, h₂'⟩⟩
        have hbr : (T.induce {t | v ∈ X t}).Reachable ⟨.inl r₁, hroot₁ hvB.1⟩
            ⟨.inr r₂, hroot₂ hvB.2⟩ :=
          Adj.reachable (show T.Adj (.inl r₁) (.inr r₂) from ⟨rfl, rfl⟩)
        exact (liftL h₁' (hroot₁ hvB.1)).trans (hbr.trans (liftR (hroot₂ hvB.2) h₂'))
    cases a with
    | inl t₁ => cases b with | inl t₂ => exact liftL ha hb | inr t₂ => exact cross ha hb
    | inr t₁ => cases b with | inl t₂ => exact (cross hb ha).symm | inr t₂ => exact liftR ha hb

private lemma hasRootedDecomp_single {G : SimpleGraph V} {r : ℕ} {B : Set V}
    (hfin : B.Finite) (hcard : B.ncard ≤ r) : HasRootedDecomp G r B B :=
  ⟨1, ⊥, fun _ ↦ B, 0, IsTree.of_subsingleton, Set.iUnion_const B,
    fun _ hu _ hv _ ↦ ⟨0, hu, hv⟩, fun _ ↦ Preconnected.of_subsingleton,
    fun _ ↦ ⟨hfin, hcard⟩, Set.Subset.rfl⟩

private lemma hasRootedDecomp_frontier [Finite V] {G : SimpleGraph V} {r : ℕ} (hr : 1 ≤ r)
    (hno : ¬ G.HasPumpkinMinor r) :
    ∀ (m : ℕ) (C W : Set V), W.ncard = m → (C = ∅ ∨ (G.induce C).Connected) →
      (G.induce W).Connected → Disjoint C W →
      HasRootedDecomp G r ({c ∈ C | ∃ w ∈ W, G.Adj c w} ∪ W) {c ∈ C | ∃ w ∈ W, G.Adj c w} := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro C W hm hC hW hdisj
    classical
    let B : Set V := {c ∈ C | ∃ w ∈ W, G.Adj c w}
    have hB_card : B.ncard ≤ r - 1 := by
      rcases hC with rfl | hCconn
      · have hBe : B = ∅ := by ext c; simp [B]
        rw [hBe, Set.ncard_empty]; exact Nat.zero_le _
      · have hCne : C.Nonempty := let ⟨⟨c, hc⟩⟩ := hCconn.nonempty; ⟨c, hc⟩
        have hWne : W.Nonempty := let ⟨⟨w, hw⟩⟩ := hW.nonempty; ⟨w, hw⟩
        have hlt : (G.crossEdges C W).ncard < r := by
          by_contra hge
          exact hno ⟨C, W, isVertexPumpkinModel_iff_ncard.mpr
            ⟨hCne, hWne, hCconn, hW, hdisj, by omega⟩⟩
        have hchoose : ∀ c : B, ∃ w ∈ W, G.Adj c.1 w := fun c ↦ c.2.2
        let f : V → Sym2 V := fun c ↦
          if hc : c ∈ B then s(c, (hchoose ⟨c, hc⟩).choose) else s(c, c)
        have hmaps : Set.MapsTo f B (G.crossEdges C W) := fun c hc ↦ by
          simp only [f, hc, ↓reduceDIte]
          have hspec := (hchoose ⟨c, hc⟩).choose_spec
          exact ⟨G.mem_edgeSet.mpr hspec.2, c, hc.1, _, hspec.1, rfl⟩
        have hinj : Set.InjOn f B := fun c₁ hc₁ c₂ hc₂ heq ↦ by
          simp only [f, hc₁, hc₂, ↓reduceDIte, Sym2.eq_iff] at heq
          rcases heq with ⟨h, _⟩ | ⟨h₁, _⟩
          · exact h
          · exact (Set.disjoint_left.mp hdisj hc₁.1 (h₁ ▸ (hchoose ⟨c₂, hc₂⟩).choose_spec.1)).elim
        have hle := Set.ncard_le_ncard_of_injOn f hmaps hinj (Set.toFinite _)
        omega
    have hstep : ∃ (w₀ : V) (_ : w₀ ∈ W) (C' : Set V),
        (C' = ∅ ∨ (G.induce C').Connected) ∧ Disjoint C' (W \ {w₀}) ∧
        (∀ c ∈ B ∪ {w₀}, ∀ w ∈ W \ {w₀}, G.Adj c w → c ∈ C') ∧
        (∀ c ∈ C', (∃ w ∈ W \ {w₀}, G.Adj c w) → c ∈ insert w₀ B) := by
      by_cases hBne : B.Nonempty
      · obtain ⟨c₀, hc₀C, w₀, hw₀W, hadj₀⟩ := hBne
        have hCconn : (G.induce C).Connected := hC.resolve_left (fun h ↦ by subst h; exact hc₀C)
        have hC'conn : (G.induce (insert w₀ C)).Connected := by
          have to_c₀ : ∀ x : (insert w₀ C : Set V),
              (G.induce (insert w₀ C)).Reachable ⟨c₀, Or.inr hc₀C⟩ x := by
            rintro ⟨x, rfl | hxC⟩
            · exact Adj.reachable hadj₀
            · exact (hCconn.preconnected ⟨c₀, hc₀C⟩ ⟨x, hxC⟩).map
                (G.induceHomOfLE (Set.subset_insert w₀ C)).toHom
          exact (connected_iff _).mpr ⟨fun a b ↦ (to_c₀ a).symm.trans (to_c₀ b),
            ⟨⟨c₀, Or.inr hc₀C⟩⟩⟩
        refine ⟨w₀, hw₀W, insert w₀ C, Or.inr hC'conn, ?_, ?_, ?_⟩
        · rw [Set.disjoint_left]; rintro x (rfl | hxC) ⟨hxW, hxw⟩
          exacts [hxw rfl, Set.disjoint_left.mp hdisj hxC hxW]
        · rintro c (hcB | rfl) _ _ _; exacts [Or.inr hcB.1, Or.inl rfl]
        · rintro c (rfl | hcC) ⟨w, ⟨hwW, _⟩, hadj⟩; exacts [Or.inl rfl, Or.inr ⟨hcC, w, hwW, hadj⟩]
      · have hBe : B = ∅ := Set.not_nonempty_iff_eq_empty.mp hBne
        obtain ⟨⟨w₀, hw₀W⟩⟩ := hW.nonempty
        refine ⟨w₀, hw₀W, {w₀}, Or.inr <|
          (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨w₀, rfl⟩⟩⟩, ?_, ?_, ?_⟩
        · rw [Set.disjoint_singleton_left]; exact fun h ↦ h.2 rfl
        · rintro c (hcB | rfl) _ _ _; exacts [(hBe ▸ hcB).elim, rfl]
        · rintro c rfl _; exact Or.inl rfl
    obtain ⟨w₀, hw₀W, C', hC', hdisj', hBC', hC'B⟩ := hstep
    let rootBag : Set V := insert w₀ B
    have hrootCard : rootBag.ncard ≤ r := by
      dsimp only [rootBag]; have := Set.ncard_insert_le w₀ B; omega
    let W' : Set V := W \ {w₀}
    let G' := G.induce W'
    let comps : Finset G'.ConnectedComponent := (Set.toFinite Set.univ).toFinset
    have hfold : ∀ (s : Finset G'.ConnectedComponent),
        HasRootedDecomp G r (rootBag ∪ ⋃ c ∈ s, Subtype.val '' c.supp) rootBag := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simpa [Set.union_empty] using hasRootedDecomp_single (G := G) (Set.toFinite rootBag)
          hrootCard
      | @insert c₀ s' hc₀ ihs =>
        let K : Set V := Subtype.val '' c₀.supp
        have hK_sub : K ⊆ W' := by rintro _ ⟨x, _, rfl⟩; exact x.2
        have hK_conn : (G.induce K).Connected := by
          let φ : G'.induce c₀.supp ≃g G.induce K :=
            { toEquiv := Equiv.Set.image Subtype.val c₀.supp Subtype.val_injective
              map_rel_iff' := Iff.rfl }
          exact (Iso.connected_iff φ).mp c₀.maximal_connected_induce_supp.prop
        have hK_lt : K.ncard < m := by
          rw [← hm]
          refine Set.ncard_lt_ncard ⟨hK_sub.trans Set.sdiff_subset, fun hsub ↦ ?_⟩ (Set.toFinite W)
          exact (hK_sub (hsub hw₀W)).2 rfl
        let B_K : Set V := {c ∈ C' | ∃ w ∈ K, G.Adj c w}
        have hBK_sub : B_K ⊆ rootBag := fun c ⟨hcC', w, hwK, hadj⟩ ↦
          hC'B c hcC' ⟨w, hK_sub hwK, hadj⟩
        have hdecompK : HasRootedDecomp G r (B_K ∪ K) B_K :=
          ih K.ncard hK_lt C' K rfl hC' hK_conn (hdisj'.mono_right hK_sub)
        have hinter : (rootBag ∪ ⋃ c ∈ s', Subtype.val '' c.supp) ∩ (B_K ∪ K) ⊆ rootBag ∩ B_K := by
          rintro x ⟨hx₁, hxBK | hxK⟩
          · exact ⟨hBK_sub hxBK, hxBK⟩
          · exfalso
            rcases hx₁ with (rfl | hxB) | hxU
            · exact (hK_sub hxK).2 rfl
            · exact Set.disjoint_left.mp hdisj hxB.1 (hK_sub hxK).1
            · rw [Set.mem_iUnion₂] at hxU
              obtain ⟨c, hc, y, hyc, hyx⟩ := hxU
              obtain ⟨z, hzc₀, hzx⟩ := hxK
              have hyz : y = z := Subtype.ext (hyx.trans hzx.symm)
              have hceq : c = c₀ := by rw [← hyc, ← hzc₀, hyz]
              exact hc₀ (hceq ▸ hc)
        have hno_edge : ∀ u ∈ (rootBag ∪ ⋃ c ∈ s', Subtype.val '' c.supp) \ (B_K ∪ K),
            ∀ v ∈ (B_K ∪ K) \ (rootBag ∪ ⋃ c ∈ s', Subtype.val '' c.supp), ¬ G.Adj u v := by
          intro u ⟨hu₁, hu₂⟩ v ⟨hv₁, hv₂⟩ hadj
          have hvK : v ∈ K := hv₁.resolve_left fun hvBK ↦ hv₂ (Or.inl (hBK_sub hvBK))
          rcases hu₁ with huR | huU
          · have huC' : u ∈ C' := hBC' u (huR.elim (fun h ↦ Or.inr h) Or.inl) v (hK_sub hvK) hadj
            exact hu₂ (Or.inl ⟨huC', v, hvK, hadj⟩)
          · rw [Set.mem_iUnion₂] at huU
            obtain ⟨c, hc, y, hyc, rfl⟩ := huU
            obtain ⟨z, hzc₀, rfl⟩ := hvK
            have hceq : c = c₀ := by
              rw [← hyc, ← hzc₀]
              exact ConnectedComponent.eq.mpr (Adj.reachable (show G'.Adj y z from hadj))
            exact hc₀ (hceq ▸ hc)
        have hjoined := hasRootedDecomp_join ihs hdecompK hinter hno_edge
        have heq_set : (rootBag ∪ ⋃ c ∈ s', Subtype.val '' c.supp) ∪ (B_K ∪ K) =
            rootBag ∪ ⋃ c ∈ insert c₀ s', Subtype.val '' c.supp := by
          ext x
          simp only [Set.mem_union, Finset.mem_insert, Set.mem_iUnion]
          constructor
          · rintro ((h | ⟨c, hc, hx⟩) | (h | h))
            exacts [Or.inl h, Or.inr ⟨c, Or.inr hc, hx⟩, Or.inl (hBK_sub h),
              Or.inr ⟨c₀, Or.inl rfl, h⟩]
          · rintro (h | ⟨c, rfl | hc, hx⟩)
            exacts [Or.inl (Or.inl h), Or.inr (Or.inr hx), Or.inl (Or.inr ⟨c, hc, hx⟩)]
        rwa [heq_set] at hjoined
    have hcov_all : rootBag ∪ ⋃ c ∈ comps, Subtype.val '' c.supp = B ∪ W := by
      ext x
      simp only [rootBag, Set.mem_union, Set.mem_insert_iff, Set.mem_iUnion, comps,
        Set.Finite.mem_toFinset, Set.mem_univ, Set.mem_image, exists_prop, true_and]
      constructor
      · rintro ((rfl | hxB) | ⟨_, y, _, rfl⟩)
        exacts [Or.inr hw₀W, Or.inl hxB, Or.inr y.2.1]
      · rintro (hxB | hxW)
        · exact Or.inl (Or.inr hxB)
        · by_cases hxw : x = w₀
          · exact Or.inl (Or.inl hxw)
          · exact Or.inr ⟨G'.connectedComponentMk ⟨x, hxW, hxw⟩, ⟨x, hxW, hxw⟩, rfl, rfl⟩
    obtain ⟨n, T, X, root, hT, hcov, hedge, hfib, hsize, hroot⟩ := hcov_all ▸ hfold comps
    exact ⟨n, T, X, root, hT, hcov, hedge, hfib, hsize, (Set.subset_insert w₀ B).trans hroot⟩

/-- **Unconditional Reed–Wood single-pumpkin treewidth bound**: for every integer `r ≥ 1`, if a
finite simple graph `G` has no $\theta_r$-minor (`¬ G.HasPumpkinMinor r`), then `G` has treewidth
at most `r - 1` (`G.HasTreewidthLe (r - 1)`). -/
theorem hasTreewidthLe_of_not_hasPumpkinMinor [Finite V] (G : SimpleGraph V) {r : ℕ}
    (hr : 1 ≤ r) (hno : ¬ G.HasPumpkinMinor r) : G.HasTreewidthLe (r - 1) := by
  classical
  have hr_eq : r - 1 + 1 = r := by omega
  let comps : Finset G.ConnectedComponent := (Set.toFinite Set.univ).toFinset
  have hfold : ∀ (s : Finset G.ConnectedComponent), HasRootedDecomp G r (⋃ c ∈ s, c.supp) ∅ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using hasRootedDecomp_single (G := G) (r := r) Set.finite_empty
        (by rw [Set.ncard_empty]; exact Nat.zero_le r)
    | @insert c₀ s' hc₀ ihs =>
      have hdecomp := hasRootedDecomp_frontier hr hno c₀.supp.ncard ∅ c₀.supp rfl
        (Or.inl rfl) c₀.maximal_connected_induce_supp.prop disjoint_bot_left
      have hB : {c ∈ (∅ : Set V) | ∃ w ∈ c₀.supp, G.Adj c w} = ∅ := by ext; simp
      rw [hB, Set.empty_union] at hdecomp
      have hinter : (⋃ c ∈ s', c.supp) ∩ c₀.supp ⊆ (∅ : Set V) ∩ ∅ := by
        rintro x ⟨hxU, hxc₀⟩
        rw [Set.mem_iUnion₂] at hxU
        obtain ⟨c, hc, hxc⟩ := hxU
        have hceq : c = c₀ := by rw [← hxc, ← hxc₀]
        exact (hc₀ (hceq ▸ hc)).elim
      have hno_edge : ∀ u ∈ (⋃ c ∈ s', c.supp) \ c₀.supp,
          ∀ v ∈ c₀.supp \ (⋃ c ∈ s', c.supp), ¬ G.Adj u v := by
        intro u ⟨huU, _⟩ v ⟨hvc₀, _⟩ hadj
        rw [Set.mem_iUnion₂] at huU
        obtain ⟨c, hc, huc⟩ := huU
        have hceq : c = c₀ := by rw [← huc, ← hvc₀]; exact ConnectedComponent.eq.mpr hadj.reachable
        exact hc₀ (hceq ▸ hc)
      have hjoined := hasRootedDecomp_join ihs hdecomp hinter hno_edge
      have heq : (⋃ c ∈ s', c.supp) ∪ c₀.supp = ⋃ c ∈ insert c₀ s', c.supp := by
        ext x; simp [Finset.mem_insert, or_comm]
      rwa [heq] at hjoined
  have huniv : (⋃ c ∈ comps, c.supp) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, comps, Set.Finite.mem_toFinset, Set.mem_univ, exists_prop, true_and,
      iff_true]
    exact ⟨G.connectedComponentMk x, rfl⟩
  obtain ⟨n, T, X, _, hT, hcov, hedge, hfib, hsize, _⟩ := huniv ▸ hfold comps
  exact ⟨n, T, X, ⟨hT, hcov, fun u v hadj ↦ hedge u trivial v trivial hadj, hfib⟩,
    fun t ↦ ⟨(hsize t).1, hr_eq.symm ▸ (hsize t).2⟩⟩

/-- Every finite simple graph `G` with `¬ G.HasPumpkinMinor r` (`1 ≤ r`) satisfies
`G.treewidth ≤ r - 1`. -/
theorem treewidth_le_sub_one_of_not_hasPumpkinMinor [Finite V] (G : SimpleGraph V) {r : ℕ}
    (hr : 1 ≤ r) (hno : ¬ G.HasPumpkinMinor r) : G.treewidth ≤ r - 1 :=
  treewidth_le_iff_hasTreewidthLe.mpr (hasTreewidthLe_of_not_hasPumpkinMinor G hr hno)

/-- **Unconditional sharp single-pumpkin treewidth threshold**: for every `r ≥ 1` and every finite
simple graph `G`, `r ≤ G.treewidth` implies `G.HasPumpkinMinor r`. -/
theorem hasPumpkinMinor_of_le_treewidth [Finite V] (G : SimpleGraph V) {r : ℕ}
    (hr : 1 ≤ r) (htw : r ≤ G.treewidth) : G.HasPumpkinMinor r := by
  by_contra hno
  have hle := treewidth_le_sub_one_of_not_hasPumpkinMinor G hr hno
  omega

/-- **Reed–Wood Lemma 3.2 (linear treewidth threshold)**: for every `r ≥ 1` and every finite simple
graph `G`, `2 * r - 1 ≤ G.treewidth` implies `G.HasPumpkinMinor r`. -/
theorem hasPumpkinMinor_of_two_mul_sub_one_le_treewidth [Finite V] (G : SimpleGraph V) {r : ℕ}
    (hr : 1 ≤ r) (htw : 2 * r - 1 ≤ G.treewidth) : G.HasPumpkinMinor r :=
  hasPumpkinMinor_of_le_treewidth G hr (by omega)

/-- Contrapositive of Reed–Wood Lemma 3.2: if `¬ G.HasPumpkinMinor r` (`1 ≤ r`), then
`G.treewidth ≤ 2 * r - 2`. -/
theorem treewidth_le_two_mul_sub_two_of_not_hasPumpkinMinor [Finite V] (G : SimpleGraph V)
    {r : ℕ} (hr : 1 ≤ r) (hno : ¬ G.HasPumpkinMinor r) : G.treewidth ≤ 2 * r - 2 := by
  have hle := treewidth_le_sub_one_of_not_hasPumpkinMinor G hr hno
  omega

/-- Sharpness witness for `hasPumpkinMinor_of_le_treewidth`: `completeGraph (Fin 2)` has treewidth
`1` and contains a $\theta_1$-minor, whereas it lacks a $\theta_2$-minor (`treewidth = 2 - 1`). -/
theorem treewidth_sharpness_completeGraph_fin2 :
    (completeGraph (Fin 2)).treewidth = 1 ∧ (completeGraph (Fin 2)).HasPumpkinMinor 1 ∧
      ¬ (completeGraph (Fin 2)).HasPumpkinMinor 2 :=
  ⟨by simp, ⟨{0}, {1}, isVertexPumpkinModel_completeGraph_fin2⟩,
    not_hasPumpkinMinor_completeGraph_fin2_two⟩

/-- Active witness on `Fin 4`: `completeGraph (Fin 4)` has treewidth `3`, hence contains a
$\theta_3$-minor via `hasPumpkinMinor_of_le_treewidth`. -/
theorem hasPumpkinMinor_completeGraph_fin4_three :
    (completeGraph (Fin 4)).HasPumpkinMinor 3 :=
  hasPumpkinMinor_of_le_treewidth (completeGraph (Fin 4)) (by omega) (by simp)

end TreewidthThreshold

end SimpleGraph
