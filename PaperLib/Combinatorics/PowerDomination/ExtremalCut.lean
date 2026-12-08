module

public import PaperLib.Combinatorics.PowerDomination.ExtremalBase

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Card

/-!
# Extremal Power Domination: Single-Vertex Cut Reduction and Component Gluing

This module proves the single-vertex cut reduction and Zhao–Kang–Chang component-gluing step for
extremal power domination: if removing a vertex `v` from a finite connected graph `G` of order
`n ≥ 7` leaves small components (of size at most `2`) whose union with `{v}` has cardinality at
least `3`, and every large component satisfies the Zhao–Kang–Chang bound and equality
classification, then `3 * γ_P(G) ≤ n`, with equality forcing `G` to be a Zhao–Kang–Chang graph.

## Main declarations

- `SimpleGraph.exists_isDominatingSet_of_isZKCGraph_or_k33`: every finite Zhao–Kang–Chang graph or
  graph isomorphic to `K_{3,3}` admits a dominating set of cardinality `|V| / 3`.
- `SimpleGraph.exists_isPowerDominatingSet_mem_of_isZKCGraph_or_k33`: for every prescribed vertex
  `u₀`, every finite Zhao–Kang–Chang graph or graph isomorphic to `K_{3,3}` admits a power
  dominating set containing `u₀` of cardinality `|V| / 3`.
- `SimpleGraph.three_mul_powerDomNumber_of_single_vertex_cut`: inductive single-vertex cut bound
  and extremal gluing step for `3 * γ_P(G) ≤ |V(G)|`.
-/

public section

namespace SimpleGraph

universe u

variable {V : Type u}

/-! ### Finite set, connectivity, and isomorphism helpers -/

private lemma exists_two_of_ncard_eq_two {S : Set V} (hS : S.ncard = 2) :
    ∃ a b : V, a ≠ b ∧ S = {a, b} := by
  have hne0 : S.ncard ≠ 0 := by omega
  obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero hne0
  have h1 : (S \ {a}).ncard = 1 := by
    rw [Set.ncard_sdiff_singleton_of_mem ha]
    omega
  obtain ⟨b, hb⟩ := Set.ncard_eq_one.mp h1
  have hbmem : b ∈ S \ {a} := hb ▸ Set.mem_singleton b
  have hab : a ≠ b := fun h ↦ hbmem.2 (h ▸ rfl)
  refine ⟨a, b, hab, ?_⟩
  ext v
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hv
    by_cases hva : v = a
    · exact Or.inl hva
    · have hmem : v ∈ S \ {a} := ⟨hv, hva⟩
      rw [hb] at hmem
      exact Or.inr hmem
  · rintro (rfl | rfl)
    · exact ha
    · exact hbmem.1

private lemma exists_edge_leaving {G : SimpleGraph V} (hconn : G.Connected)
    {A B : Set V} (hAne : A.Nonempty) (hBne : B.Nonempty) (hdisj : Disjoint A B)
    (hBclosed : ∀ u ∈ B, ∀ w ∉ A, G.Adj u w → w ∈ B) :
    ∃ a ∈ A, ∃ b ∈ B, G.Adj a b := by
  obtain ⟨a₀, ha₀⟩ := hAne
  obtain ⟨b₀, hb₀⟩ := hBne
  obtain ⟨p⟩ := hconn b₀ a₀
  have hwalk : ∀ {x y : V} (q : G.Walk x y), x ∈ B → y ∈ A →
      ∃ a ∈ A, ∃ b ∈ B, G.Adj a b := by
    intro x y q
    induction q with
    | nil => intro hx hy; exact absurd hx (Set.disjoint_left.mp hdisj hy)
    | @cons x z y hxz _ ih =>
      intro hx hy
      by_cases hzA : z ∈ A
      · exact ⟨z, hzA, x, hx, hxz.symm⟩
      · exact ih (hBclosed x hx z hzA hxz) hy
  exact hwalk p hb₀ ha₀

private lemma small_comp_subset_closure [Finite V] {G : SimpleGraph V} {A C S : Set V}
    (hC : G.zeroForcingStep C = C) (hAC : A ⊆ C) (hScard : S.ncard ≤ 2)
    (hSconn : (G.induce S).Connected) (hSclosed : ∀ u ∈ S, ∀ w ∉ A, G.Adj u w → w ∈ S)
    (hmeet : (S ∩ C).Nonempty) : S ⊆ C := by
  obtain ⟨s₁, hs₁S, hs₁C⟩ := hmeet
  intro s₂ hs₂S
  by_cases heq : s₂ = s₁
  · exact heq ▸ hs₁C
  · have hpair_sub : ({s₁, s₂} : Set V) ⊆ S := by
      rintro z (hz1 | hz2)
      · exact hz1 ▸ hs₁S
      · exact hz2 ▸ hs₂S
    have hpair_card : ({s₁, s₂} : Set V).ncard = 2 := Set.ncard_pair (Ne.symm heq)
    have hSeq : S = {s₁, s₂} :=
      (Set.eq_of_subset_of_ncard_le hpair_sub (by omega) (Set.toFinite S)).symm
    obtain ⟨p⟩ := hSconn ⟨s₁, hs₁S⟩ ⟨s₂, hs₂S⟩
    have hadj : G.Adj s₁ s₂ := by
      cases p with
      | nil => exact absurd rfl (Ne.symm heq)
      | @cons _ w _ hs₁w _ =>
        have hw_pair : w.1 ∈ ({s₁, s₂} : Set V) := hSeq ▸ w.2
        rcases hw_pair with hw1 | hw2
        · exact absurd (hw1 ▸ hs₁w : G.Adj s₁ s₁) (G.loopless.irrefl s₁)
        · exact hw2 ▸ hs₁w
    refine mem_of_zeroForcingStep_eq hC hs₁C hadj (fun w hs₁w hws₂ ↦ ?_)
    by_contra hwC
    have hwA : w ∉ A := fun h ↦ hwC (hAC h)
    have hwS : w ∈ ({s₁, s₂} : Set V) := hSeq ▸ hSclosed s₁ hs₁S w hwA hs₁w
    rcases hwS with hw1 | hw2
    · exact G.loopless.irrefl s₁ (hw1 ▸ hs₁w)
    · exact hws₂ hw2

private lemma iso_isZeroForcingSet_image {W₁ W₂ : Type*} [Finite W₂] {G₁ : SimpleGraph W₁}
    {G₂ : SimpleGraph W₂} (e : G₁ ≃g G₂) {B : Set W₁} (hB : G₁.IsZeroForcingSet B) :
    G₂.IsZeroForcingSet (e '' B) := by
  rw [isZeroForcingSet_iff] at hB ⊢
  set C := G₂.zeroForcingClosure (e '' B)
  have hCstep : G₂.zeroForcingStep C = C := G₂.zeroForcingStep_zeroForcingClosure _
  have hiter : ∀ n : ℕ, ∀ x ∈ (G₁.zeroForcingStep)^[n] B, e x ∈ C := by
    intro n
    induction n with
    | zero => intro x hx; exact subset_zeroForcingClosure G₂ _ ⟨x, hx, rfl⟩
    | succ n ih =>
      intro y hy
      rw [Function.iterate_succ_apply', mem_zeroForcingStep] at hy
      rcases hy with hy | ⟨u, hu⟩
      · exact ih y hy
      · obtain ⟨huA, _, huy, huniq⟩ := (zeroForces_iff G₁ _ u y).mp hu
        refine mem_of_zeroForcingStep_eq hCstep (ih u huA) (e.map_rel_iff.mpr huy)
          (fun w heuw hwy ↦ ?_)
        by_contra hwC
        have huw' : G₁.Adj u (e.symm w) := by
          have h := e.symm.map_rel_iff.mpr heuw
          rwa [e.symm_apply_apply] at h
        have hwA : e.symm w ∉ (G₁.zeroForcingStep)^[n] B := fun hmem ↦ by
          have := ih (e.symm w) hmem
          rw [e.apply_symm_apply] at this
          exact hwC this
        have heq := huniq (e.symm w) huw' hwA
        exact hwy ((e.apply_symm_apply w).symm.trans (congrArg e heq))
  apply Set.eq_univ_of_forall
  intro z
  have hz : e.symm z ∈ G₁.zeroForcingClosure B := by rw [hB]; trivial
  rw [mem_zeroForcingClosure] at hz
  obtain ⟨n, hn⟩ := hz
  have hmem := hiter n (e.symm z) hn
  rwa [e.apply_symm_apply] at hmem

private lemma iso_isPowerDominatingSet_image {W₁ W₂ : Type*} [Finite W₂] {G₁ : SimpleGraph W₁}
    {G₂ : SimpleGraph W₂} (e : G₁ ≃g G₂) {S : Set W₁} (hS : G₁.IsPowerDominatingSet S) :
    G₂.IsPowerDominatingSet (e '' S) := by
  rw [isPowerDominatingSet_iff_isZeroForcingSet] at hS ⊢
  refine (iso_isZeroForcingSet_image e hS).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_setClosedNeighborSet] at hx ⊢
  rcases hx with hxS | ⟨y, hyS, hyx⟩
  · exact Or.inl ⟨x, hxS, rfl⟩
  · exact Or.inr ⟨e y, ⟨y, hyS, rfl⟩, e.map_rel_iff.mpr hyx⟩

/-! ### Dominating and vertex-containing power dominating witnesses on extremal graphs -/

/-- Every finite Zhao–Kang–Chang graph or graph isomorphic to `K_{3,3}` admits a dominating set
`T` with `3 * T.ncard = Nat.card V`. -/
theorem exists_isDominatingSet_of_isZKCGraph_or_k33 [Finite V] {G : SimpleGraph V}
    (hG : G.IsZKCGraph ∨ Nonempty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3))) :
    ∃ T : Set V, G.IsDominatingSet T ∧ 3 * T.ncard = Nat.card V := by
  cases hG with
  | inl hZKC =>
    rw [isZKCGraph_def] at hZKC
    rcases hZKC with ⟨U, tri, _, ⟨e⟩⟩
    have _ : Finite U := Set.finite_coe_iff.mpr (Set.toFinite U)
    let T₀ : Set (U × Fin 3) := Set.range fun u : U ↦ (u, (0 : Fin 3))
    have hdom₀ : (zkcGraph (G.induce U) tri).IsDominatingSet T₀ := by
      rw [isDominatingSet_iff]
      intro p
      by_cases hp0 : p.2 = 0
      · exact Or.inl ⟨p.1, Prod.ext rfl hp0.symm⟩
      · exact Or.inr ⟨(p.1, 0), ⟨p.1, rfl⟩,
          (zkcGraph_adj _ _ _ _).mpr (Or.inr ⟨rfl, Or.inr (Or.inl ⟨hp0, rfl⟩)⟩)⟩
    refine ⟨e.symm '' T₀, (e.symm.isDominatingSet_image_iff T₀).mpr hdom₀, ?_⟩
    · have hcard₀ : T₀.ncard = Nat.card U := by
        change (Set.range fun u : U ↦ (u, (0 : Fin 3))).ncard = Nat.card U
        rw [← Set.image_univ, Set.ncard_image_of_injective _ (fun a b h ↦ congrArg Prod.fst h),
          Set.ncard_univ]
      rw [Set.ncard_image_of_injective _ e.symm.injective, hcard₀,
        Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_fin]
      ring
  | inr hK33 =>
    cases hK33 with | intro e =>
    let T₀ : Set (Fin 3 ⊕ Fin 3) := {Sum.inl 0, Sum.inr 0}
    have hdom₀ : (completeBipartiteGraph (Fin 3) (Fin 3)).IsDominatingSet T₀ := by
      rw [isDominatingSet_iff]
      rintro (i | j)
      · exact Or.inr ⟨Sum.inr 0, Or.inr rfl, by simp [completeBipartiteGraph_adj]⟩
      · exact Or.inr ⟨Sum.inl 0, Or.inl rfl, by simp [completeBipartiteGraph_adj]⟩
    refine ⟨e.symm '' T₀, (e.symm.isDominatingSet_image_iff T₀).mpr hdom₀, ?_⟩
    · have hc2 : T₀.ncard = 2 := Set.ncard_pair (by decide)
      rw [Set.ncard_image_of_injective _ e.symm.injective, hc2,
        Nat.card_congr e.toEquiv, Nat.card_sum, Nat.card_fin]

/-- For every prescribed vertex `u₀`, every finite Zhao–Kang–Chang graph or graph isomorphic to
`K_{3,3}` admits a power dominating set `T` containing `u₀` with `3 * T.ncard = Nat.card V`. -/
theorem exists_isPowerDominatingSet_mem_of_isZKCGraph_or_k33 [Finite V] {G : SimpleGraph V}
    (hG : G.IsZKCGraph ∨ Nonempty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3))) (u₀ : V) :
    ∃ T : Set V, u₀ ∈ T ∧ G.IsPowerDominatingSet T ∧ 3 * T.ncard = Nat.card V := by
  classical
  cases hG with
  | inl hZKC =>
    rw [isZKCGraph_def] at hZKC
    rcases hZKC with ⟨U, tri, hUconn, ⟨e⟩⟩
    have _ : Finite U := Set.finite_coe_iff.mpr (Set.toFinite U)
    set p₀ := e u₀
    let f : U → U × Fin 3 := fun u ↦ (u, if u = p₀.1 then p₀.2 else 0)
    let T₀ : Set (U × Fin 3) := Set.range f
    have hp₀T : p₀ ∈ T₀ := ⟨p₀.1, by simp [f]⟩
    let G₀ := zkcGraph (G.induce U) tri
    have hG₀conn : G₀.Connected := zkcGraph_connected hUconn tri
    have hpds₀ : G₀.IsPowerDominatingSet T₀ := by
      rw [isPowerDominatingSet_iff_isZeroForcingSet]
      refine isZeroForcingSet_of_compl_subsingleton hG₀conn
        ⟨p₀, (mem_setClosedNeighborSet G₀ T₀ p₀).mpr (Or.inl hp₀T)⟩ ?_
      have hmiss : ∀ q : U × Fin 3, q ∉ G₀.setClosedNeighborSet T₀ →
          q.1 = p₀.1 ∧ p₀.2 ≠ 0 ∧ q.2 ≠ 0 ∧ q.2 ≠ p₀.2 := by
        intro q hq
        by_cases hq1 : q.1 = p₀.1
        · by_cases hp2 : p₀.2 = 0
          · exfalso; apply hq
            have hmem0 : (p₀.1, (0 : Fin 3)) ∈ T₀ := hp2 ▸ hp₀T
            by_cases hq2 : q.2 = 0
            · have hq_eq : q = (p₀.1, 0) := Prod.ext hq1 hq2
              exact (mem_setClosedNeighborSet G₀ T₀ q).mpr (Or.inl (hq_eq ▸ hmem0))
            · exact (mem_setClosedNeighborSet G₀ T₀ q).mpr (Or.inr ⟨(p₀.1, 0), hmem0,
                (zkcGraph_adj _ _ _ _).mpr (Or.inr ⟨hq1.symm, Or.inl ⟨rfl, hq2⟩⟩)⟩)
          · by_cases hq2 : q.2 = 0
            · exfalso; apply hq
              exact (mem_setClosedNeighborSet G₀ T₀ q).mpr (Or.inr ⟨p₀, hp₀T,
                (zkcGraph_adj _ _ _ _).mpr (Or.inr ⟨hq1.symm, Or.inr (Or.inl ⟨hp2, hq2⟩)⟩)⟩)
            · by_cases hqp : q.2 = p₀.2
              · exfalso
                have hq_eq : q = p₀ := Prod.ext hq1 hqp
                exact hq ((mem_setClosedNeighborSet G₀ T₀ q).mpr (Or.inl (hq_eq ▸ hp₀T)))
              · exact ⟨hq1, hp2, hq2, hqp⟩
        · exfalso; apply hq
          have hmem0' : (q.1, (0 : Fin 3)) ∈ T₀ := ⟨q.1, by simp [f, hq1]⟩
          by_cases hq2 : q.2 = 0
          · have hq_eq : q = (q.1, 0) := Prod.ext rfl hq2
            exact (mem_setClosedNeighborSet G₀ T₀ q).mpr (Or.inl (hq_eq ▸ hmem0'))
          · exact (mem_setClosedNeighborSet G₀ T₀ q).mpr (Or.inr ⟨(q.1, 0), hmem0',
              (zkcGraph_adj _ _ _ _).mpr (Or.inr ⟨rfl, Or.inl ⟨rfl, hq2⟩⟩)⟩)
      intro a ha b hb
      obtain ⟨ha1, hp2, ha2, hap⟩ := hmiss a ha.2
      obtain ⟨hb1, _, hb2, hbp⟩ := hmiss b hb.2
      have hfin3 : ∀ x y z : Fin 3, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ≠ z → y ≠ z → x = y := by omega
      exact Prod.ext (ha1.trans hb1.symm) (hfin3 a.2 b.2 p₀.2 ha2 hb2 hp2 hap hbp)
    refine ⟨e.symm '' T₀, ⟨p₀, hp₀T, e.symm_apply_apply u₀⟩, ?_, ?_⟩
    · exact iso_isPowerDominatingSet_image e.symm hpds₀
    · have hcard₀ : T₀.ncard = Nat.card U := by
        change (Set.range f).ncard = Nat.card U
        rw [← Set.image_univ, Set.ncard_image_of_injective _ (fun a b h ↦ congrArg Prod.fst h),
          Set.ncard_univ]
      rw [Set.ncard_image_of_injective _ e.symm.injective, hcard₀,
        Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_fin]
      ring
  | inr hK33 =>
    cases hK33 with | intro e =>
    rcases hs₀ : e u₀ with i₀ | j₀
    · let T₀ : Set (Fin 3 ⊕ Fin 3) := {Sum.inl i₀, Sum.inr 0}
      have hdom₀ : (completeBipartiteGraph (Fin 3) (Fin 3)).IsDominatingSet T₀ := by
        rw [isDominatingSet_iff]
        rintro (i' | j')
        · exact Or.inr ⟨Sum.inr 0, Or.inr rfl, by simp [completeBipartiteGraph_adj]⟩
        · exact Or.inr ⟨Sum.inl i₀, Or.inl rfl, by simp [completeBipartiteGraph_adj]⟩
      refine ⟨e.symm '' T₀, ⟨Sum.inl i₀, Or.inl rfl, hs₀ ▸ e.symm_apply_apply u₀⟩,
        iso_isPowerDominatingSet_image e.symm hdom₀.isPowerDominatingSet, ?_⟩
      have hc2 : T₀.ncard = 2 := Set.ncard_pair (by simp)
      rw [Set.ncard_image_of_injective _ e.symm.injective, hc2,
        Nat.card_congr e.toEquiv, Nat.card_sum, Nat.card_fin]
    · let T₀ : Set (Fin 3 ⊕ Fin 3) := {Sum.inl 0, Sum.inr j₀}
      have hdom₀ : (completeBipartiteGraph (Fin 3) (Fin 3)).IsDominatingSet T₀ := by
        rw [isDominatingSet_iff]
        rintro (i' | j')
        · exact Or.inr ⟨Sum.inr j₀, Or.inr rfl, by simp [completeBipartiteGraph_adj]⟩
        · exact Or.inr ⟨Sum.inl 0, Or.inl rfl, by simp [completeBipartiteGraph_adj]⟩
      refine ⟨e.symm '' T₀, ⟨Sum.inr j₀, Or.inr rfl, hs₀ ▸ e.symm_apply_apply u₀⟩,
        iso_isPowerDominatingSet_image e.symm hdom₀.isPowerDominatingSet, ?_⟩
      have hc2 : T₀.ncard = 2 := Set.ncard_pair (by simp)
      rw [Set.ncard_image_of_injective _ e.symm.injective, hc2,
        Nat.card_congr e.toEquiv, Nat.card_sum, Nat.card_fin]

private lemma k33_assisted_zf {W : Type*} [Finite W] {H : SimpleGraph W}
    (e : H ≃g completeBipartiteGraph (Fin 3) (Fin 3)) (u₀ : W) :
    ∃ u₁ : W, H.zeroForcingClosure (H.closedNeighborSet u₁ ∪ {u₀}) = Set.univ := by
  let G₀ := completeBipartiteGraph (Fin 3) (Fin 3)
  have hG₀conn : G₀.Connected := by
    refine @Connected.mk _ _ (fun a b ↦ ?_) ⟨Sum.inl 0⟩
    rcases a with i | j <;> rcases b with i' | j'
    · have h1 : G₀.Adj (Sum.inl i) (Sum.inr 0) := by simp [G₀, completeBipartiteGraph_adj]
      have h2 : G₀.Adj (Sum.inr 0) (Sum.inl i') := by simp [G₀, completeBipartiteGraph_adj]
      exact h1.reachable.trans h2.reachable
    · exact (show G₀.Adj (Sum.inl i) (Sum.inr j') by
        simp [G₀, completeBipartiteGraph_adj]).reachable
    · exact (show G₀.Adj (Sum.inr j) (Sum.inl i') by
        simp [G₀, completeBipartiteGraph_adj]).reachable
    · have h1 : G₀.Adj (Sum.inr j) (Sum.inl 0) := by simp [G₀, completeBipartiteGraph_adj]
      have h2 : G₀.Adj (Sum.inl 0) (Sum.inr j') := by simp [G₀, completeBipartiteGraph_adj]
      exact h1.reachable.trans h2.reachable
  let s₁ : Fin 3 ⊕ Fin 3 :=
    match e u₀ with
    | Sum.inl i => Sum.inl (i + 1)
    | Sum.inr j => Sum.inr (j + 1)
  have hzf₀ : G₀.IsZeroForcingSet (G₀.closedNeighborSet s₁ ∪ {e u₀}) := by
    refine isZeroForcingSet_of_compl_subsingleton hG₀conn
      ⟨s₁, Or.inl (self_mem_closedNeighborSet G₀ s₁)⟩ ?_
    intro a ha b hb
    rcases h₀ : e u₀ with i₀ | j₀
    · have hs₁ : s₁ = Sum.inl (i₀ + 1) := by simp [s₁, h₀]
      have hmiss : ∀ x : Fin 3 ⊕ Fin 3, x ∉ G₀.closedNeighborSet s₁ ∪ {e u₀} →
          ∃ i : Fin 3, x = Sum.inl i ∧ i ≠ i₀ + 1 ∧ i ≠ i₀ := by
        rintro (i | j) hx
        · refine ⟨i, rfl, ?_, ?_⟩
          · intro h; exact hx (Or.inl (by rw [hs₁, h]; exact self_mem_closedNeighborSet G₀ _))
          · intro h; exact hx (Or.inr (by rw [h₀, h]; rfl))
        · exfalso; apply hx; apply Or.inl
          rw [hs₁, mem_closedNeighborSet]
          exact Or.inr (by simp [G₀, completeBipartiteGraph_adj])
      obtain ⟨ia, rfl, ha1, ha2⟩ := hmiss a ha.2
      obtain ⟨ib, rfl, hb1, hb2⟩ := hmiss b hb.2
      have hfin : ∀ x y z : Fin 3, x ≠ z + 1 → x ≠ z → y ≠ z + 1 → y ≠ z → x = y := by decide
      exact congrArg Sum.inl (hfin ia ib i₀ ha1 ha2 hb1 hb2)
    · have hs₁ : s₁ = Sum.inr (j₀ + 1) := by simp [s₁, h₀]
      have hmiss : ∀ x : Fin 3 ⊕ Fin 3, x ∉ G₀.closedNeighborSet s₁ ∪ {e u₀} →
          ∃ j : Fin 3, x = Sum.inr j ∧ j ≠ j₀ + 1 ∧ j ≠ j₀ := by
        rintro (i | j) hx
        · exfalso; apply hx; apply Or.inl
          rw [hs₁, mem_closedNeighborSet]
          exact Or.inr (by simp [G₀, completeBipartiteGraph_adj])
        · refine ⟨j, rfl, ?_, ?_⟩
          · intro h; exact hx (Or.inl (by rw [hs₁, h]; exact self_mem_closedNeighborSet G₀ _))
          · intro h; exact hx (Or.inr (by rw [h₀, h]; rfl))
      obtain ⟨ja, rfl, ha1, ha2⟩ := hmiss a ha.2
      obtain ⟨jb, rfl, hb1, hb2⟩ := hmiss b hb.2
      have hfin : ∀ x y z : Fin 3, x ≠ z + 1 → x ≠ z → y ≠ z + 1 → y ≠ z → x = y := by decide
      exact congrArg Sum.inr (hfin ja jb j₀ ha1 ha2 hb1 hb2)
  refine ⟨e.symm s₁, ?_⟩
  have himg : e.symm '' (G₀.closedNeighborSet s₁ ∪ {e u₀}) =
      H.closedNeighborSet (e.symm s₁) ∪ {u₀} := by
    ext x
    simp only [Set.mem_image, Set.mem_union, mem_closedNeighborSet, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, (rfl | hadj) | rfl, rfl⟩
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ((e.symm.map_rel_iff).mpr hadj))
      · exact Or.inr (e.symm_apply_apply u₀)
    · rintro ((hx1 | hadj) | hxu₀)
      · exact ⟨s₁, Or.inl (Or.inl rfl), hx1.symm⟩
      · refine ⟨e x, Or.inl (Or.inr ?_), e.symm_apply_apply x⟩
        have h := (e.map_rel_iff).mpr hadj
        rwa [e.apply_symm_apply] at h
      · exact ⟨e u₀, Or.inr rfl, (e.symm_apply_apply u₀).trans hxu₀.symm⟩
  have hzfH : H.IsZeroForcingSet (H.closedNeighborSet (e.symm s₁) ∪ {u₀}) := by
    rw [← himg]
    exact iso_isZeroForcingSet_image e.symm hzf₀
  exact (isZeroForcingSet_iff _ _).mp hzfH

private lemma canonical_zkc_base {W : Type u} [Finite W] {H : SimpleGraph W}
    (hZKC : H.IsZKCGraph) {N₀ : Set W} (hN₀ : N₀.Nonempty)
    (hno_assist : ∀ T₁ : Set W, 3 * T₁.ncard + 3 ≤ Nat.card W →
      H.zeroForcingClosure (H.setClosedNeighborSet T₁ ∪ N₀) ≠ Set.univ) :
    ∃ (B : Set W) (tri : B → Prop) (φ : H ≃g zkcGraph (H.induce B) tri),
      (H.induce B).Connected ∧ (∀ b : B, φ b.1 = (b, 0)) ∧ N₀ ⊆ B := by
  classical
  rw [isZKCGraph_def] at hZKC
  rcases hZKC with ⟨U₀, tri₀, hU₀conn, ⟨e₀⟩⟩
  have _ : Finite U₀ := Set.finite_coe_iff.mpr (Set.toFinite U₀)
  have hcardW : Nat.card W = 3 * Nat.card U₀ := by
    rw [Nat.card_congr e₀.toEquiv, Nat.card_prod, Nat.card_fin]; ring
  have hU₀pos : 1 ≤ Nat.card U₀ := by
    obtain ⟨u⟩ := hU₀conn.nonempty
    have _ : Nonempty U₀ := ⟨u⟩
    exact Nat.card_pos
  by_cases hU1 : Nat.card U₀ = 1
  · have hW3 : Nat.card W = 3 := by omega
    have hHconn : H.Connected := by
      have hG₀conn := zkcGraph_connected hU₀conn tri₀
      obtain ⟨p₀⟩ := hG₀conn.nonempty
      refine @Connected.mk _ _ (fun a b ↦ ?_) ⟨e₀.symm p₀⟩
      obtain ⟨p⟩ := hG₀conn (e₀ a) (e₀ b)
      exact ⟨(p.map e₀.symm.toHom).copy (e₀.symm_apply_apply a) (e₀.symm_apply_apply b)⟩
    have hno_empty : H.zeroForcingClosure N₀ ≠ Set.univ := by
      simpa using hno_assist ∅ (by simp [hW3])
    obtain ⟨u₀, hu₀N⟩ := hN₀
    have hN₀_eq : N₀ = {u₀} := by
      apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr hu₀N)
      intro u₁ hu₁N
      by_contra hne
      have hsub : (Set.univ \ N₀).Subsingleton := by
        intro a ha b hb
        by_contra hab
        have h4 : ({u₀, u₁, a, b} : Set W).ncard = 4 := by
          have ha0 : a ≠ u₀ := fun h ↦ ha.2 (h ▸ hu₀N)
          have ha1 : a ≠ u₁ := fun h ↦ ha.2 (h ▸ hu₁N)
          have hb0 : b ≠ u₀ := fun h ↦ hb.2 (h ▸ hu₀N)
          have hb1 : b ≠ u₁ := fun h ↦ hb.2 (h ▸ hu₁N)
          rw [Set.ncard_insert_of_notMem (by simp [Ne.symm hne, ha0.symm, hb0.symm]),
            Set.ncard_insert_of_notMem (by simp [ha1.symm, hb1.symm]),
            Set.ncard_pair hab]
        have hle := Set.ncard_le_ncard (Set.subset_univ ({u₀, u₁, a, b} : Set W)) (Set.toFinite _)
        rw [Set.ncard_univ] at hle
        omega
      exact hno_empty ((isZeroForcingSet_iff _ _).mp
        (isZeroForcingSet_of_compl_subsingleton hHconn ⟨u₀, hu₀N⟩ hsub))
    have hrem2 : (Set.univ \ ({u₀} : Set W)).ncard = 2 := by
      rw [Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, Set.ncard_singleton, hW3]
    obtain ⟨a, b, hab, hrem_eq⟩ := exists_two_of_ncard_eq_two hrem2
    have ha_ne : a ≠ u₀ := (hrem_eq ▸ Or.inl rfl : a ∈ Set.univ \ {u₀}).2
    have hb_ne : b ≠ u₀ := (hrem_eq ▸ Or.inr rfl : b ∈ Set.univ \ {u₀}).2
    have hall : ∀ x : W, x = u₀ ∨ x = a ∨ x = b := by
      intro x
      by_cases hx : x = u₀
      · exact Or.inl hx
      · have hmem : x ∈ Set.univ \ ({u₀} : Set W) := ⟨trivial, hx⟩
        rw [hrem_eq] at hmem
        exact Or.inr hmem
    have hadj_a : H.Adj u₀ a := by
      by_contra hnot
      obtain ⟨p⟩ := hHconn u₀ a
      have hadj_b : H.Adj u₀ b := by
        cases p with
        | nil => exact absurd rfl ha_ne.symm
        | @cons _ w _ huw _ =>
          rcases hall w with hw0 | hwa | hwb
          · exact absurd (hw0 ▸ huw) (H.loopless.irrefl u₀)
          · exact absurd (hwa ▸ huw) hnot
          · exact hwb ▸ huw
      have hzf1 : H.ZeroForces {u₀} u₀ b :=
        (zeroForces_iff H {u₀} u₀ b).mpr ⟨rfl, hb_ne, hadj_b, fun z huz hz ↦ by
          rcases hall z with hz0 | hza | hzb
          · exact absurd hz0 hz
          · exact absurd (hza ▸ huz) hnot
          · exact hzb⟩
      have hb_cl : b ∈ H.zeroForcingClosure {u₀} :=
        zeroForcingStep_subset_zeroForcingClosure H {u₀}
          ((mem_zeroForcingStep H {u₀} b).mpr (Or.inr ⟨u₀, hzf1⟩))
      have hsub : (Set.univ \ H.zeroForcingClosure {u₀}).Subsingleton := by
        intro x hx y hy
        have hx' : x = a := by
          rcases hall x with hx0 | hxa | hxb
          · exact absurd (hx0 ▸ subset_zeroForcingClosure H {u₀} rfl) hx.2
          · exact hxa
          · exact absurd (hxb ▸ hb_cl) hx.2
        have hy' : y = a := by
          rcases hall y with hy0 | hya | hyb
          · exact absurd (hy0 ▸ subset_zeroForcingClosure H {u₀} rfl) hy.2
          · exact hya
          · exact absurd (hyb ▸ hb_cl) hy.2
        exact hx'.trans hy'.symm
      have hzf_all := (isZeroForcingSet_iff _ _).mp (isZeroForcingSet_of_compl_subsingleton hHconn
        ⟨u₀, subset_zeroForcingClosure H {u₀} rfl⟩ hsub)
      rw [H.zeroForcingClosure_idem] at hzf_all
      exact hno_empty (hN₀_eq ▸ hzf_all)
    have hadj_b : H.Adj u₀ b := by
      by_contra hnot
      have hzf1 : H.ZeroForces {u₀} u₀ a :=
        (zeroForces_iff H {u₀} u₀ a).mpr ⟨rfl, ha_ne, hadj_a, fun z huz hz ↦ by
          rcases hall z with hz0 | hza | hzb
          · exact absurd hz0 hz
          · exact hza
          · exact absurd (hzb ▸ huz) hnot⟩
      have ha_cl : a ∈ H.zeroForcingClosure {u₀} :=
        zeroForcingStep_subset_zeroForcingClosure H {u₀}
          ((mem_zeroForcingStep H {u₀} a).mpr (Or.inr ⟨u₀, hzf1⟩))
      have hsub : (Set.univ \ H.zeroForcingClosure {u₀}).Subsingleton := by
        intro x hx y hy
        have hx' : x = b := by
          rcases hall x with hx0 | hxa | hxb
          · exact absurd (hx0 ▸ subset_zeroForcingClosure H {u₀} rfl) hx.2
          · exact absurd (hxa ▸ ha_cl) hx.2
          · exact hxb
        have hy' : y = b := by
          rcases hall y with hy0 | hya | hyb
          · exact absurd (hy0 ▸ subset_zeroForcingClosure H {u₀} rfl) hy.2
          · exact absurd (hya ▸ ha_cl) hy.2
          · exact hyb
        exact hx'.trans hy'.symm
      have hzf_all := (isZeroForcingSet_iff _ _).mp (isZeroForcingSet_of_compl_subsingleton hHconn
        ⟨u₀, subset_zeroForcingClosure H {u₀} rfl⟩ hsub)
      rw [H.zeroForcingClosure_idem] at hzf_all
      exact hno_empty (hN₀_eq ▸ hzf_all)
    let B : Set W := {u₀}
    let b₀ : B := ⟨u₀, rfl⟩
    let tri : B → Prop := fun _ ↦ H.Adj a b
    have hBconn : (H.induce B).Connected :=
      @Connected.mk _ _ (fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
        have hxy : (⟨x, hx⟩ : B) = ⟨y, hy⟩ := Subtype.ext (hx.trans hy.symm)
        rw [hxy]) ⟨b₀⟩
    let φ : H ≃g zkcGraph (H.induce B) tri :=
      { toFun := fun x ↦ if x = u₀ then (b₀, 0) else if x = a then (b₀, 1) else (b₀, 2)
        invFun := fun p ↦ if p.2 = 0 then u₀ else if p.2 = 1 then a else b
        left_inv := fun x ↦ by
          rcases hall x with rfl | rfl | rfl <;> simp [ha_ne, hb_ne, hab.symm]
        right_inv := fun ⟨⟨x, hx⟩, i⟩ ↦ by
          have hxb : (⟨x, hx⟩ : B) = b₀ := Subtype.ext hx
          rw [hxb]
          fin_cases i <;> simp [ha_ne, hb_ne, hab.symm]
        map_rel_iff' := fun {x y} ↦ by
          rcases hall x with rfl | rfl | rfl <;> rcases hall y with rfl | rfl | rfl <;>
            simp [zkcGraph_adj, tri, ha_ne, hb_ne, hab.symm,
              hadj_a, hadj_a.symm, hadj_b, hadj_b.symm, adj_comm] }
    refine ⟨B, tri, φ, hBconn, ?_, by rw [hN₀_eq]⟩
    rintro ⟨x, hx⟩
    have hxb : (⟨x, hx⟩ : B) = b₀ := Subtype.ext hx
    rw [hxb]; simp [φ, b₀]
  · have hU2 : 2 ≤ Nat.card U₀ := by omega
    let B : Set W := Set.range fun u : U₀ ↦ e₀.symm (u, 0)
    let eB : H.induce B ≃g H.induce U₀ :=
      { toFun := fun b ↦ (e₀ b.1).1
        invFun := fun u ↦ ⟨e₀.symm (u, 0), u, rfl⟩
        left_inv := by rintro ⟨_, u, rfl⟩; apply Subtype.ext; simp only [e₀.apply_symm_apply]
        right_inv := fun u ↦ by simp only [e₀.apply_symm_apply]
        map_rel_iff' := by
          rintro ⟨_, u₁, rfl⟩ ⟨_, u₂, rfl⟩
          change (H.induce U₀).Adj (e₀ (e₀.symm (u₁, 0))).1 (e₀ (e₀.symm (u₂, 0))).1 ↔
            H.Adj (e₀.symm (u₁, 0)) (e₀.symm (u₂, 0))
          rw [e₀.apply_symm_apply, e₀.apply_symm_apply, ← e₀.map_rel_iff,
            e₀.apply_symm_apply, e₀.apply_symm_apply, zkcGraph_adj]
          simp }
    let tri : B → Prop := fun b ↦ tri₀ (eB b)
    have hBconn : (H.induce B).Connected := by
      obtain ⟨u₀⟩ := hU₀conn.nonempty
      refine @Connected.mk _ _ (fun a b ↦ ?_) ⟨eB.symm u₀⟩
      obtain ⟨p⟩ := hU₀conn (eB a) (eB b)
      exact ⟨(p.map eB.symm.toHom).copy (eB.symm_apply_apply a) (eB.symm_apply_apply b)⟩
    let eZ : zkcGraph (H.induce U₀) tri₀ ≃g zkcGraph (H.induce B) tri :=
      { toFun := fun p ↦ (eB.symm p.1, p.2)
        invFun := fun q ↦ (eB q.1, q.2)
        left_inv := fun ⟨u, i⟩ ↦ Prod.ext (eB.apply_symm_apply u) rfl
        right_inv := fun ⟨b, i⟩ ↦ Prod.ext (eB.symm_apply_apply b) rfl
        map_rel_iff' := fun {p q} ↦ by
          change (zkcGraph (H.induce B) tri).Adj (eB.symm p.1, p.2) (eB.symm q.1, q.2) ↔
            (zkcGraph (H.induce U₀) tri₀).Adj p q
          simp only [zkcGraph_adj, tri, eB.apply_symm_apply, eB.symm.map_rel_iff,
            EmbeddingLike.apply_eq_iff_eq] }
    let φ : H ≃g zkcGraph (H.induce B) tri := e₀.trans eZ
    have hφ_base : ∀ b : B, φ b.1 = (b, 0) := by
      rintro ⟨_, u, rfl⟩
      change eZ (e₀ (e₀.symm (u, 0))) = _
      rw [e₀.apply_symm_apply]
      rfl
    refine ⟨B, tri, φ, hBconn, hφ_base, ?_⟩
    intro x hxN₀
    by_contra hxB
    have hx_ne0 : (e₀ x).2 ≠ 0 := by
      intro h0
      apply hxB
      refine ⟨(e₀ x).1, ?_⟩
      have hpair : ((e₀ x).1, (0 : Fin 3)) = e₀ x := Prod.ext rfl h0.symm
      dsimp only
      rw [hpair, e₀.symm_apply_apply]
    set w₀ := (e₀ x).1
    set i₀ := (e₀ x).2
    let T_base : Set (U₀ × Fin 3) := (fun u : U₀ ↦ (u, (0 : Fin 3))) '' {u : U₀ | u ≠ w₀}
    let T₁ : Set W := e₀.symm '' T_base
    have hT₁_card : 3 * T₁.ncard + 3 ≤ Nat.card W := by
      have hTb : T_base.ncard = Nat.card U₀ - 1 := by
        rw [Set.ncard_image_of_injective _ (fun a b h ↦ congrArg Prod.fst h)]
        have hcomp : ({u : U₀ | u ≠ w₀} : Set U₀) = Set.univ \ {w₀} := by ext u; simp
        rw [hcomp, Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, Set.ncard_singleton]
      rw [Set.ncard_image_of_injective _ e₀.symm.injective, hTb, hcardW]
      omega
    obtain ⟨w₁, hw₁_ne⟩ : ∃ w₁ : U₀, w₁ ≠ w₀ := by
      have hc : (Set.univ \ ({w₀} : Set U₀)).ncard = Nat.card U₀ - 1 := by
        rw [Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, Set.ncard_singleton]
      obtain ⟨w₁, hw₁⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (Set.univ \ {w₀}).ncard ≠ 0)
      exact ⟨w₁, hw₁.2⟩
    obtain ⟨u_adj, hu_adj_ne, hu_adj⟩ : ∃ u_adj : U₀, u_adj ≠ w₀ ∧ (H.induce U₀).Adj w₀ u_adj := by
      obtain ⟨p⟩ := hU₀conn w₀ w₁
      cases p with
      | nil => exact absurd rfl hw₁_ne
      | @cons _ u' _ hwu' _ => exact ⟨u', ((H.induce U₀).ne_of_adj hwu').symm, hwu'⟩
    let G₀ := zkcGraph (H.induce U₀) tri₀
    have hG₀conn : G₀.Connected := zkcGraph_connected hU₀conn tri₀
    have hzf₀ : G₀.IsZeroForcingSet (G₀.setClosedNeighborSet T_base ∪ {(w₀, i₀)}) := by
      refine isZeroForcingSet_of_compl_subsingleton hG₀conn
        ⟨(w₀, i₀), Or.inr rfl⟩ ?_
      have hmiss : ∀ q : U₀ × Fin 3, q ∉ G₀.setClosedNeighborSet T_base ∪ {(w₀, i₀)} →
          q.1 = w₀ ∧ q.2 ≠ 0 ∧ q.2 ≠ i₀ := by
        intro q hq
        by_cases hqw : q.1 = w₀
        · refine ⟨hqw, ?_, ?_⟩
          · intro hq0
            apply hq; apply Or.inl
            refine (mem_setClosedNeighborSet G₀ T_base q).mpr
              (Or.inr ⟨(u_adj, 0), ⟨u_adj, hu_adj_ne, rfl⟩, ?_⟩)
            exact (zkcGraph_adj _ _ _ _).mpr (Or.inl ⟨rfl, hq0, hqw ▸ hu_adj.symm⟩)
          · intro hqi
            exact hq (Or.inr (Prod.ext hqw hqi))
        · exfalso; apply hq; apply Or.inl
          have hmem0 : (q.1, (0 : Fin 3)) ∈ T_base := ⟨q.1, hqw, rfl⟩
          by_cases hq2 : q.2 = 0
          · have hq_eq : q = (q.1, 0) := Prod.ext rfl hq2
            exact (mem_setClosedNeighborSet G₀ T_base q).mpr (Or.inl (hq_eq ▸ hmem0))
          · exact (mem_setClosedNeighborSet G₀ T_base q).mpr (Or.inr ⟨(q.1, 0), hmem0,
              (zkcGraph_adj _ _ _ _).mpr (Or.inr ⟨rfl, Or.inl ⟨rfl, hq2⟩⟩)⟩)
      intro a ha b hb
      obtain ⟨ha1, ha0, hai⟩ := hmiss a ha.2
      obtain ⟨hb1, hb0, hbi⟩ := hmiss b hb.2
      have hfin3 : ∀ x y z : Fin 3, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ≠ z → y ≠ z → x = y := by omega
      exact Prod.ext (ha1.trans hb1.symm) (hfin3 a.2 b.2 i₀ ha0 hb0 hx_ne0 hai hbi)
    have hsub_img : e₀.symm '' (G₀.setClosedNeighborSet T_base ∪ {(w₀, i₀)}) ⊆
        H.setClosedNeighborSet T₁ ∪ N₀ := by
      rintro _ ⟨q, hq | rfl, rfl⟩
      · apply Or.inl
        rw [mem_setClosedNeighborSet] at hq ⊢
        rcases hq with hqT | ⟨r, hrT, hrq⟩
        · exact Or.inl ⟨q, hqT, rfl⟩
        · exact Or.inr ⟨e₀.symm r, ⟨r, hrT, rfl⟩, (e₀.symm.map_rel_iff).mpr hrq⟩
      · exact Or.inr (by simpa [w₀, i₀] using hxN₀)
    have hzfH := (iso_isZeroForcingSet_image e₀.symm hzf₀).mono hsub_img
    exact hno_assist T₁ hT₁_card ((isZeroForcingSet_iff _ _).mp hzfH)

/-! ### Single-vertex cut reduction and Zhao–Kang–Chang gluing -/

private lemma contradiction_of_special_comp [Finite V] {G : SimpleGraph V}
    {D K₀ S₀ : Set V} {largeComps : Set (Set V)}
    (hDcard : D.ncard = 3) (hn_eq : 3 * G.powerDomNumber = Nat.card V)
    (hdisj : largeComps.PairwiseDisjoint id) (hcover : ⋃ K ∈ largeComps, K = Dᶜ)
    (hK₀ : K₀ ∈ largeComps)
    (hK_ext : ∀ K ∈ largeComps,
      (G.induce K).IsZKCGraph ∨ Nonempty (G.induce K ≃g completeBipartiteGraph (Fin 3) (Fin 3)))
    (hS₀_card : 3 * S₀.ncard ≤ K₀.ncard)
    (hDK₀ : D ∪ K₀ ⊆ G.zeroForcingClosure (G.setClosedNeighborSet S₀ ∪ (Dᶜ \ K₀))) : False := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have hdom_all : ∀ K : Set V, K ∈ largeComps →
      ∃ T : Set K, (G.induce K).IsDominatingSet T ∧ 3 * T.ncard = K.ncard := by
    intro K hK
    have _ : Finite K := Set.finite_coe_iff.mpr (Set.toFinite K)
    obtain ⟨T, hTdom, hTcard⟩ := exists_isDominatingSet_of_isZKCGraph_or_k33 (hK_ext K hK)
    rw [Nat.card_coe_set_eq] at hTcard
    exact ⟨T, hTdom, hTcard⟩
  let T_of : ∀ K : Set V, K ∈ largeComps → Set K := fun K hK ↦ (hdom_all K hK).choose
  have hT_dom : ∀ (K : Set V) (hK : K ∈ largeComps),
      (G.induce K).IsDominatingSet (T_of K hK) :=
    fun K hK ↦ (hdom_all K hK).choose_spec.1
  have hT_card : ∀ (K : Set V) (hK : K ∈ largeComps), 3 * (T_of K hK).ncard = K.ncard :=
    fun K hK ↦ (hdom_all K hK).choose_spec.2
  let ℱ' : Set (Set V) := {K | K ∈ largeComps ∧ K ≠ K₀}
  let ℱ'fin : Finset (Set V) := ℱ'.toFinset
  let S_rest : Set V := ⋃ (K : Set V) (hK : K ∈ ℱ'), Subtype.val '' T_of K hK.1
  have hDc_diff : Dᶜ \ K₀ ⊆ G.setClosedNeighborSet S_rest := by
    intro z hz
    have hz_union : z ∈ ⋃ K ∈ largeComps, K := hcover.symm ▸ hz.1
    rw [Set.mem_iUnion₂] at hz_union
    obtain ⟨K, hK, hzK⟩ := hz_union
    have hK_ne : K ≠ K₀ := fun h ↦ hz.2 (h ▸ hzK)
    have hK' : K ∈ ℱ' := ⟨hK, hK_ne⟩
    by_cases hzT : (⟨z, hzK⟩ : K) ∈ T_of K hK
    · exact (mem_setClosedNeighborSet G S_rest z).mpr
        (Or.inl (Set.mem_iUnion₂.mpr ⟨K, hK', ⟨⟨z, hzK⟩, hzT, rfl⟩⟩))
    · obtain ⟨w, hwT, hwz⟩ := (isDominatingSet_iff.mp (hT_dom K hK) ⟨z, hzK⟩).resolve_left hzT
      exact (mem_setClosedNeighborSet G S_rest z).mpr
        (Or.inr ⟨w.1, Set.mem_iUnion₂.mpr ⟨K, hK', ⟨w, hwT, rfl⟩⟩, hwz.symm⟩)
  have hpds : G.IsPowerDominatingSet (S₀ ∪ S_rest) := by
    rw [isPowerDominatingSet_iff_isZeroForcingSet, isZeroForcingSet_iff]
    have hsub1 : G.setClosedNeighborSet S₀ ∪ (Dᶜ \ K₀) ⊆
        G.setClosedNeighborSet (S₀ ∪ S_rest) := by
      refine Set.union_subset ?_ (hDc_diff.trans ?_)
      · intro x hx
        rw [mem_setClosedNeighborSet] at hx ⊢
        rcases hx with hx | ⟨u, hu, hux⟩
        · exact Or.inl (Or.inl hx)
        · exact Or.inr ⟨u, Or.inl hu, hux⟩
      · intro x hx
        rw [mem_setClosedNeighborSet] at hx ⊢
        rcases hx with hx | ⟨u, hu, hux⟩
        · exact Or.inl (Or.inr hx)
        · exact Or.inr ⟨u, Or.inr hu, hux⟩
    have hDK₀_cl : D ∪ K₀ ⊆ G.zeroForcingClosure (G.setClosedNeighborSet (S₀ ∪ S_rest)) :=
      hDK₀.trans (G.zeroForcingClosure_mono hsub1)
    apply Set.eq_univ_of_forall
    intro x
    by_cases hxD : x ∈ D
    · exact hDK₀_cl (Or.inl hxD)
    · by_cases hxK₀ : x ∈ K₀
      · exact hDK₀_cl (Or.inr hxK₀)
      · exact subset_zeroForcingClosure G _ (hsub1 (Or.inr ⟨hxD, hxK₀⟩))
  have hS_rest_le : 3 * S_rest.ncard ≤ ∑ K ∈ ℱ'fin, K.ncard := by
    have hbi : S_rest = ⋃ K ∈ ℱ'fin,
        if h : K ∈ largeComps then Subtype.val '' T_of K h else ∅ := by
      ext x
      simp only [S_rest, ℱ'fin, ℱ', Set.mem_iUnion, Set.mem_toFinset, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨K, ⟨hK, hKne⟩, hx⟩
        exact ⟨K, ⟨hK, hKne⟩, by simp [hK, hx]⟩
      · rintro ⟨K, ⟨hK, hKne⟩, hx⟩
        simp only [hK, ↓reduceDIte] at hx
        exact ⟨K, ⟨hK, hKne⟩, hx⟩
    rw [hbi]
    have hsum : ∀ s : Finset (Set V), (∀ K ∈ s, K ∈ largeComps) →
        3 * (⋃ K ∈ s, if h : K ∈ largeComps then Subtype.val '' T_of K h else ∅).ncard ≤
          ∑ K ∈ s, K.ncard := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert K s hKs ih =>
        intro hs
        have hK : K ∈ largeComps := hs K (Finset.mem_insert_self K s)
        have hs' : ∀ L ∈ s, L ∈ largeComps :=
          fun L hL ↦ hs L (Finset.mem_insert_of_mem hL)
        rw [Finset.set_biUnion_insert, Finset.sum_insert hKs]
        simp only [hK, ↓reduceDIte]
        have h1 := Set.ncard_union_le (Subtype.val '' T_of K hK)
          (⋃ L ∈ s, if h : L ∈ largeComps then Subtype.val '' T_of L h else ∅)
        have h2 : 3 * (Subtype.val '' T_of K hK).ncard = K.ncard := by
          rw [Set.ncard_image_of_injective _ Subtype.val_injective, hT_card K hK]
        have h3 := ih hs'
        omega
    exact hsum ℱ'fin (fun K hK ↦ (Set.mem_toFinset.mp hK).1)
  have hK₀_sub : K₀ ⊆ Dᶜ := hcover ▸ Set.subset_biUnion_of_mem (u := id) hK₀
  have hrest_union : ⋃ K ∈ ℱ'fin, K = Dᶜ \ K₀ := by
    ext x
    simp only [ℱ'fin, ℱ', Set.mem_iUnion, Set.mem_toFinset, Set.mem_ofPred_eq, Set.mem_sdiff]
    constructor
    · rintro ⟨K, ⟨hK, hKne⟩, hxK⟩
      refine ⟨hcover ▸ Set.mem_biUnion hK hxK, fun hxK₀ ↦ ?_⟩
      exact Set.disjoint_left.mp (hdisj hK hK₀ hKne) hxK hxK₀
    · rintro ⟨hxDc, hxK₀⟩
      rw [← hcover, Set.mem_iUnion₂] at hxDc
      obtain ⟨K, hK, hxK⟩ := hxDc
      exact ⟨K, ⟨hK, fun h ↦ hxK₀ (h ▸ hxK)⟩, hxK⟩
  have hsum_eq_diff : ∑ K ∈ ℱ'fin, K.ncard = (Dᶜ \ K₀).ncard := by
    rw [← hrest_union]
    have hdisj_sum : ∀ s : Finset (Set V), (s : Set (Set V)).PairwiseDisjoint id →
        ∑ K ∈ s, K.ncard = (⋃ K ∈ s, K).ncard := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert K s hKs ih =>
        intro hs
        rw [Finset.set_biUnion_insert, Finset.sum_insert hKs]
        have hdisjK : Disjoint K (⋃ L ∈ s, L) := by
          rw [Set.disjoint_iUnion₂_right]
          intro L hLs
          exact hs (Finset.mem_insert_self K s) (Finset.mem_insert_of_mem hLs)
            (fun h ↦ hKs (h ▸ hLs))
        rw [Set.ncard_union_eq hdisjK (Set.toFinite K) (Set.toFinite _),
          ih (hs.subset (fun L hL ↦ Finset.mem_insert_of_mem hL))]
    exact hdisj_sum ℱ'fin (hdisj.subset (fun K hK ↦ (Set.mem_toFinset.mp hK).1))
  have hDc_split : K₀.ncard + (Dᶜ \ K₀).ncard = Dᶜ.ncard := by
    have := Set.ncard_sdiff hK₀_sub
    have := Set.ncard_le_ncard hK₀_sub (Set.toFinite Dᶜ)
    omega
  have hV_split : D.ncard + Dᶜ.ncard = Nat.card V := by
    have h := Set.ncard_union_eq disjoint_compl_right (Set.toFinite D) (Set.toFinite Dᶜ)
    rw [Set.union_compl_self, Set.ncard_univ] at h
    exact h.symm
  have hpds_le := G.powerDomNumber_le_of_isPowerDominatingSet hpds
  have hunion_le := Set.ncard_union_le S₀ S_rest
  omega

private lemma glue_zkc_of_cut {G : SimpleGraph V} {v v' v'' : V} {D : Set V}
    {largeComps : Set (Set V)}
    (hvv' : v ≠ v') (hvv'' : v ≠ v'') (hv'v'' : v' ≠ v'')
    (hDeq : D = {v, v', v''})
    (hadj_v' : G.Adj v v') (hadj_v'' : G.Adj v v'')
    (hdisj : largeComps.PairwiseDisjoint id)
    (hcover : ⋃ K ∈ largeComps, K = Dᶜ)
    (hK_closed : ∀ K ∈ largeComps, ∀ u ∈ K, ∀ w ∉ D, G.Adj u w → w ∈ K)
    (hcut : ∀ u ∈ D, ∀ w ∉ D, G.Adj u w → u = v)
    (hK_meet : ∀ K ∈ largeComps, ∃ x ∈ K, G.Adj v x)
    (B_of : ∀ K ∈ largeComps, Set K)
    (tri_of : ∀ (K : Set V) (hK : K ∈ largeComps), B_of K hK → Prop)
    (φ_of : ∀ (K : Set V) (hK : K ∈ largeComps),
      G.induce K ≃g zkcGraph ((G.induce K).induce (B_of K hK)) (tri_of K hK))
    (hB_conn : ∀ (K : Set V) (hK : K ∈ largeComps), ((G.induce K).induce (B_of K hK)).Connected)
    (hφ_base : ∀ (K : Set V) (hK : K ∈ largeComps) (b : B_of K hK),
      φ_of K hK b.1 = (b, 0))
    (hB_adj : ∀ (K : Set V) (hK : K ∈ largeComps) (x : K),
      G.Adj v x.1 → x ∈ B_of K hK) :
    G.IsZKCGraph := by
  classical
  have hvD : v ∈ D := hDeq ▸ Or.inl rfl
  have hv'D : v' ∈ D := hDeq ▸ Or.inr (Or.inl rfl)
  have hv''D : v'' ∈ D := hDeq ▸ Or.inr (Or.inr rfl)
  have hK_sub_Dc : ∀ K ∈ largeComps, K ⊆ Dᶜ :=
    fun K hK ↦ hcover ▸ Set.subset_biUnion_of_mem (u := id) hK
  have hex_comp : ∀ z : V, z ∉ D → ∃ K ∈ largeComps, z ∈ K := by
    intro z hz
    have hz' : z ∈ ⋃ K ∈ largeComps, K := hcover.symm ▸ hz
    simpa only [Set.mem_iUnion, exists_prop] using hz'
  let compSet (z : V) (hz : z ∉ D) : Set V := (hex_comp z hz).choose
  have compSet_mem (z : V) (hz : z ∉ D) : compSet z hz ∈ largeComps :=
    (hex_comp z hz).choose_spec.1
  have mem_compSet (z : V) (hz : z ∉ D) : z ∈ compSet z hz :=
    (hex_comp z hz).choose_spec.2
  have compSet_eq : ∀ {z : V} (hz : z ∉ D) {K : Set V} (hK : K ∈ largeComps),
      z ∈ K → compSet z hz = K := by
    intro z hz K hK hzK
    by_contra hne
    exact Set.disjoint_left.mp (hdisj (compSet_mem z hz) hK hne) (mem_compSet z hz) hzK
  let U : Set V := insert v (⋃ (K : Set V) (hK : K ∈ largeComps), Subtype.val '' B_of K hK)
  have hvU : v ∈ U := Set.mem_insert v _
  have hU_notD : ∀ u : U, u.1 ≠ v → u.1 ∉ D := by
    rintro ⟨x, hx⟩ hxv hxD
    rcases hx with rfl | hx_union
    · exact hxv rfl
    · rw [Set.mem_iUnion₂] at hx_union
      obtain ⟨K, hK, ⟨y, _, rfl⟩⟩ := hx_union
      exact hK_sub_Dc K hK y.2 hxD
  have hU_inB : ∀ (u : U) (huv : u.1 ≠ v) (K : Set V) (hK : K ∈ largeComps) (huK : u.1 ∈ K),
      (⟨u.1, huK⟩ : K) ∈ B_of K hK := by
    rintro ⟨x, hx⟩ hxv K hK hxK
    rcases hx with rfl | hx_union
    · exact absurd rfl hxv
    · rw [Set.mem_iUnion₂] at hx_union
      obtain ⟨K', hK', ⟨b, hb, hbx⟩⟩ := hx_union
      have hKK' : K' = K := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hK' hK hne) (hbx ▸ b.2) hxK
      subst hKK'
      have hb_eq : b = ⟨x, hxK⟩ := Subtype.ext hbx
      exact hb_eq ▸ hb
  have hUconn : (G.induce U).Connected := by
    let u₀ : U := ⟨v, hvU⟩
    refine @Connected.mk _ _ (fun u₁ u₂ ↦ ?_) ⟨u₀⟩
    have hreach : ∀ u : U, (G.induce U).Reachable u u₀ := by
      intro u
      by_cases huv : u.1 = v
      · have heq : u = u₀ := Subtype.ext huv
        rw [heq]
      · have huD := hU_notD u huv
        let K := compSet u.1 huD
        have hK := compSet_mem u.1 huD
        have huK := mem_compSet u.1 huD
        have huB := hU_inB u huv K hK huK
        obtain ⟨x, hxK, hvx⟩ := hK_meet K hK
        have hxB : (⟨x, hxK⟩ : K) ∈ B_of K hK := hB_adj K hK ⟨x, hxK⟩ hvx
        have hinc : ∀ b : B_of K hK, b.1.1 ∈ U :=
          fun b ↦ Set.mem_insert_of_mem _ (Set.mem_iUnion₂.mpr ⟨K, hK, ⟨b.1, b.2, rfl⟩⟩)
        let hom : (G.induce K).induce (B_of K hK) →g G.induce U :=
          { toFun := fun b ↦ ⟨b.1.1, hinc b⟩
            map_rel' := fun h ↦ h }
        obtain ⟨p⟩ := hB_conn K hK ⟨⟨u.1, huK⟩, huB⟩ ⟨⟨x, hxK⟩, hxB⟩
        have hr1 : (G.induce U).Reachable u ⟨x, hinc ⟨⟨x, hxK⟩, hxB⟩⟩ :=
          ⟨(p.map hom).copy rfl rfl⟩
        have hadj_xu₀ : (G.induce U).Adj ⟨x, hinc ⟨⟨x, hxK⟩, hxB⟩⟩ u₀ := hvx.symm
        exact hr1.trans hadj_xu₀.reachable
    exact (hreach u₁).trans (hreach u₂).symm
  let basePt (u : U) (huv : u.1 ≠ v) : B_of (compSet u.1 (hU_notD u huv))
      (compSet_mem u.1 (hU_notD u huv)) :=
    ⟨⟨u.1, mem_compSet u.1 (hU_notD u huv)⟩,
      hU_inB u huv _ (compSet_mem u.1 (hU_notD u huv)) (mem_compSet u.1 (hU_notD u huv))⟩
  let tri : U → Prop := fun u ↦
    if huv : u.1 = v then G.Adj v' v''
    else tri_of _ (compSet_mem u.1 (hU_notD u huv)) (basePt u huv)
  let ψ : U × Fin 3 → V := fun ⟨u, i⟩ ↦
    if huv : u.1 = v then
      match i with
      | ⟨0, _⟩ => v
      | ⟨1, _⟩ => v'
      | ⟨2, _⟩ => v''
    else
      ((φ_of _ (compSet_mem u.1 (hU_notD u huv))).symm (basePt u huv, i)).1
  have hψ_zero : ∀ u : U, ψ (u, 0) = u.1 := by
    intro u
    by_cases huv : u.1 = v
    · simp [ψ, huv]
    · simp only [ψ, huv, ↓reduceDIte]
      set hK := compSet_mem u.1 (hU_notD u huv)
      set b := basePt u huv
      have hbase := hφ_base _ hK b
      have hsymm : (φ_of _ hK).symm (b, 0) = b.1 := by
        rw [← hbase, (φ_of _ hK).symm_apply_apply]
      exact congrArg Subtype.val hsymm
  let θ : V → U × Fin 3 := fun z ↦
    if hzD : z ∈ D then
      if z = v then (⟨v, hvU⟩, 0)
      else if z = v' then (⟨v, hvU⟩, 1)
      else (⟨v, hvU⟩, 2)
    else
      let K := compSet z hzD
      let hK := compSet_mem z hzD
      let hzK := mem_compSet z hzD
      let p := φ_of K hK ⟨z, hzK⟩
      (⟨p.1.1.1, Set.mem_insert_of_mem _
        (Set.mem_iUnion₂.mpr ⟨K, hK, ⟨p.1.1, p.1.2, rfl⟩⟩)⟩, p.2)
  have hleft : Function.LeftInverse ψ θ := by
    intro z
    by_cases hzD : z ∈ D
    · have hz3 : z = v ∨ z = v' ∨ z = v'' := by rwa [hDeq] at hzD
      rcases hz3 with rfl | rfl | rfl <;>
        simp [θ, ψ, hvD, hv'D, hv''D, hvv'.symm, hvv''.symm, hv'v''.symm]
    · simp only [θ, hzD, ↓reduceDIte]
      set K := compSet z hzD
      set hK := compSet_mem z hzD
      set hzK := mem_compSet z hzD
      set p := φ_of K hK ⟨z, hzK⟩
      have hp_notD : p.1.1.1 ∉ D := hK_sub_Dc K hK p.1.1.2
      have hp_nev : p.1.1.1 ≠ v := fun h ↦ hp_notD (h ▸ hvD)
      let u_z : U := ⟨p.1.1.1, Set.mem_insert_of_mem _
        (Set.mem_iUnion₂.mpr ⟨K, hK, ⟨p.1.1, p.1.2, rfl⟩⟩)⟩
      change ψ (u_z, p.2) = z
      simp only [ψ, show u_z.1 ≠ v from hp_nev, ↓reduceDIte, basePt]
      have hK_eq : compSet u_z.1 (hU_notD u_z hp_nev) = K :=
        compSet_eq (hU_notD u_z hp_nev) hK p.1.1.2
      have hsub : ∀ (K' : Set V) (hK' : K' ∈ largeComps) (h_eq : K' = K)
          (huK' : u_z.1 ∈ K') (hb' : (⟨u_z.1, huK'⟩ : K') ∈ B_of K' hK'),
          ((φ_of K' hK').symm (⟨⟨u_z.1, huK'⟩, hb'⟩, p.2)).1 = z := by
        rintro K' hK' rfl huK' hb'
        have hb_eq : (⟨⟨u_z.1, huK'⟩, hb'⟩ : B_of K hK') = p.1 := by
          apply Subtype.ext; apply Subtype.ext; rfl
        rw [hb_eq]
        change ((φ_of K hK').symm (φ_of K hK ⟨z, hzK⟩)).1 = z
        have hproof : hK' = hK := rfl
        rw [hproof, (φ_of K hK).symm_apply_apply]
      exact hsub _ _ hK_eq _ _
  have hright : Function.RightInverse ψ θ := by
    rintro ⟨u, i⟩
    by_cases huv : u.1 = v
    · have hu_eq : u = ⟨v, hvU⟩ := Subtype.ext huv
      subst hu_eq
      fin_cases i <;>
        simp [ψ, θ, hvD, hv'D, hv''D, hvv'.symm, hvv''.symm, hv'v''.symm]
    · set huD := hU_notD u huv
      set K := compSet u.1 huD
      set hK := compSet_mem u.1 huD
      set b := basePt u huv
      set xK := (φ_of K hK).symm (b, i)
      have hψ_val : ψ (u, i) = xK.1 := by simp only [ψ, huv, ↓reduceDIte]; rfl
      have hx_notD : xK.1 ∉ D := hK_sub_Dc K hK xK.2
      rw [hψ_val]
      simp only [θ, hx_notD, ↓reduceDIte]
      have hK_eq : compSet xK.1 hx_notD = K := compSet_eq hx_notD hK xK.2
      have hsub : ∀ (K' : Set V) (hK' : K' ∈ largeComps) (h_eq : K' = K) (hxK' : xK.1 ∈ K'),
          (⟨((φ_of K' hK' ⟨xK.1, hxK'⟩).1).1.1,
            Set.mem_insert_of_mem _ (Set.mem_iUnion₂.mpr ⟨K', hK',
              ⟨((φ_of K' hK' ⟨xK.1, hxK'⟩).1).1, ((φ_of K' hK' ⟨xK.1, hxK'⟩).1).2, rfl⟩⟩)⟩,
            (φ_of K' hK' ⟨xK.1, hxK'⟩).2) = (u, i) := by
        rintro K' hK' rfl hxK'
        have hx_eq : (⟨xK.1, hxK'⟩ : K) = xK := Subtype.ext rfl
        have hproof : hK' = hK := rfl
        rw [hx_eq, hproof]
        have happ : φ_of K hK xK = (b, i) := (φ_of K hK).apply_symm_apply (b, i)
        refine Prod.ext (Subtype.ext ?_) ?_
        · change ((φ_of K hK xK).1).1.1 = u.1
          rw [happ]
        · rw [happ]
      exact hsub _ _ hK_eq _
  let eIso : G ≃g zkcGraph (G.induce U) tri :=
    { toFun := θ
      invFun := ψ
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := fun {x y} ↦ by
        change (zkcGraph (G.induce U) tri).Adj (θ x) (θ y) ↔ G.Adj x y
        conv_rhs => rw [← hleft x, ← hleft y]
        set p := θ x
        set q := θ y
        rcases p with ⟨u₁, i₁⟩
        rcases q with ⟨u₂, i₂⟩
        by_cases hu12 : u₁ = u₂
        · subst hu12
          by_cases huv : u₁.1 = v
          · have hba : G.Adj v'' v' ↔ G.Adj v' v'' := G.adj_comm v'' v'
            fin_cases i₁ <;> fin_cases i₂ <;>
              simp [zkcGraph_adj, tri, ψ, huv, hadj_v', hadj_v'.symm,
                hadj_v'', hadj_v''.symm, hba]
          · set huD := hU_notD u₁ huv
            set K := compSet u₁.1 huD
            set hK := compSet_mem u₁.1 huD
            set b := basePt u₁ huv
            have hψ1 : ψ (u₁, i₁) = ((φ_of K hK).symm (b, i₁)).1 := by
              simp only [ψ, huv, ↓reduceDIte]; rfl
            have hψ2 : ψ (u₁, i₂) = ((φ_of K hK).symm (b, i₂)).1 := by
              simp only [ψ, huv, ↓reduceDIte]; rfl
            have htri_eq : tri u₁ ↔ tri_of K hK b := by
              simp only [tri, huv, ↓reduceDIte]; rfl
            rw [hψ1, hψ2]
            change (zkcGraph (G.induce U) tri).Adj (u₁, i₁) (u₁, i₂) ↔
              (G.induce K).Adj ((φ_of K hK).symm (b, i₁)) ((φ_of K hK).symm (b, i₂))
            rw [(φ_of K hK).symm.map_rel_iff, zkcGraph_adj, zkcGraph_adj]
            simp [htri_eq]
        · have hu12_val : u₁.1 ≠ u₂.1 := fun h ↦ hu12 (Subtype.ext h)
          rw [zkcGraph_adj]
          simp only [hu12, false_and, or_false]
          constructor
          · rintro ⟨rfl, rfl, hadj⟩
            rwa [hψ_zero, hψ_zero]
          · intro hadj
            have hi0 : i₁ = 0 ∧ i₂ = 0 := by
              by_cases hu1v : u₁.1 = v
              · have hu2v : u₂.1 ≠ v := fun h ↦ hu12_val (hu1v.trans h.symm)
                set hu2D := hU_notD u₂ hu2v
                set K₂ := compSet u₂.1 hu2D
                set hK₂ := compSet_mem u₂.1 hu2D
                set b₂ := basePt u₂ hu2v
                set x₂ := (φ_of K₂ hK₂).symm (b₂, i₂)
                have hψ2 : ψ (u₂, i₂) = x₂.1 := by simp only [ψ, hu2v, ↓reduceDIte]; rfl
                have hx₂_notD : x₂.1 ∉ D := hK_sub_Dc K₂ hK₂ x₂.2
                have hψ1_D : ψ (u₁, i₁) ∈ D := by
                  fin_cases i₁ <;> simp [ψ, hu1v, hvD, hv'D, hv''D]
                have hψ1_eq_v : ψ (u₁, i₁) = v := hcut _ hψ1_D _ hx₂_notD (hψ2 ▸ hadj)
                have hi1 : i₁ = 0 := by
                  fin_cases i₁
                  · rfl
                  · simp [ψ, hu1v] at hψ1_eq_v; exact absurd hψ1_eq_v.symm hvv'
                  · simp [ψ, hu1v] at hψ1_eq_v; exact absurd hψ1_eq_v.symm hvv''
                have hvx₂ : G.Adj v x₂.1 := hψ1_eq_v ▸ hψ2 ▸ hadj
                have hx₂B : x₂ ∈ B_of K₂ hK₂ := hB_adj K₂ hK₂ x₂ hvx₂
                have hbase := hφ_base K₂ hK₂ ⟨x₂, hx₂B⟩
                have happ : φ_of K₂ hK₂ x₂ = (b₂, i₂) := (φ_of K₂ hK₂).apply_symm_apply (b₂, i₂)
                have hi2 : i₂ = 0 := congrArg Prod.snd (happ.symm.trans hbase)
                exact ⟨hi1, hi2⟩
              · by_cases hu2v : u₂.1 = v
                · set hu1D := hU_notD u₁ hu1v
                  set K₁ := compSet u₁.1 hu1D
                  set hK₁ := compSet_mem u₁.1 hu1D
                  set b₁ := basePt u₁ hu1v
                  set x₁ := (φ_of K₁ hK₁).symm (b₁, i₁)
                  have hψ1 : ψ (u₁, i₁) = x₁.1 := by simp only [ψ, hu1v, ↓reduceDIte]; rfl
                  have hx₁_notD : x₁.1 ∉ D := hK_sub_Dc K₁ hK₁ x₁.2
                  have hψ2_D : ψ (u₂, i₂) ∈ D := by
                    fin_cases i₂ <;> simp [ψ, hu2v, hvD, hv'D, hv''D]
                  have hψ2_eq_v : ψ (u₂, i₂) = v :=
                    hcut _ hψ2_D _ hx₁_notD ((hψ1 ▸ hadj).symm)
                  have hi2 : i₂ = 0 := by
                    fin_cases i₂
                    · rfl
                    · simp [ψ, hu2v] at hψ2_eq_v; exact absurd hψ2_eq_v.symm hvv'
                    · simp [ψ, hu2v] at hψ2_eq_v; exact absurd hψ2_eq_v.symm hvv''
                  have hvx₁ : G.Adj v x₁.1 := (hψ2_eq_v ▸ hψ1 ▸ hadj).symm
                  have hx₁B : x₁ ∈ B_of K₁ hK₁ := hB_adj K₁ hK₁ x₁ hvx₁
                  have hbase := hφ_base K₁ hK₁ ⟨x₁, hx₁B⟩
                  have happ : φ_of K₁ hK₁ x₁ = (b₁, i₁) :=
                    (φ_of K₁ hK₁).apply_symm_apply (b₁, i₁)
                  have hi1 : i₁ = 0 := congrArg Prod.snd (happ.symm.trans hbase)
                  exact ⟨hi1, hi2⟩
                · set hu1D := hU_notD u₁ hu1v
                  set K₁ := compSet u₁.1 hu1D
                  set hK₁ := compSet_mem u₁.1 hu1D
                  set b₁ := basePt u₁ hu1v
                  set x₁ := (φ_of K₁ hK₁).symm (b₁, i₁)
                  set hu2D := hU_notD u₂ hu2v
                  set K₂ := compSet u₂.1 hu2D
                  set hK₂ := compSet_mem u₂.1 hu2D
                  set hu2K := mem_compSet u₂.1 hu2D
                  set b₂ := basePt u₂ hu2v
                  set x₂ := (φ_of K₂ hK₂).symm (b₂, i₂)
                  have hψ1 : ψ (u₁, i₁) = x₁.1 := by simp only [ψ, hu1v, ↓reduceDIte]; rfl
                  have hψ2 : ψ (u₂, i₂) = x₂.1 := by simp only [ψ, hu2v, ↓reduceDIte]; rfl
                  have hadj12 : G.Adj x₁.1 x₂.1 := hψ1 ▸ hψ2 ▸ hadj
                  have hx₂_in_K₁ : x₂.1 ∈ K₁ :=
                    hK_closed K₁ hK₁ x₁.1 x₁.2 x₂.1 (hK_sub_Dc K₂ hK₂ x₂.2) hadj12
                  have hK_eq : K₁ = K₂ := by
                    by_contra hne
                    exact Set.disjoint_left.mp (hdisj hK₁ hK₂ hne) hx₂_in_K₁ x₂.2
                  have hgen : ∀ (K' : Set V) (hK' : K' ∈ largeComps) (h_eq : K' = K₁)
                      (hu2K' : u₂.1 ∈ K') (hb₂' : (⟨u₂.1, hu2K'⟩ : K') ∈ B_of K' hK'),
                      G.Adj x₁.1 ((φ_of K' hK').symm (⟨⟨u₂.1, hu2K'⟩, hb₂'⟩, i₂)).1 →
                      i₁ = 0 ∧ i₂ = 0 := by
                    rintro K' hK' rfl hu2K' hb₂' hadj'
                    have hproof : hK' = hK₁ := rfl
                    subst hproof
                    let b₂₀ : B_of K₁ hK₁ := ⟨⟨u₂.1, hu2K'⟩, hb₂'⟩
                    have hb_ne : b₁ ≠ b₂₀ := fun h ↦
                      hu12_val (congrArg (fun b : B_of K₁ hK₁ ↦ b.1.1) h)
                    have hadj_ind : (G.induce K₁).Adj x₁ ((φ_of K₁ hK₁).symm (b₂₀, i₂)) := hadj'
                    rw [(φ_of K₁ hK₁).symm.map_rel_iff, zkcGraph_adj] at hadj_ind
                    rcases hadj_ind with ⟨hi1, hi2, _⟩ | ⟨heq, _⟩
                    · exact ⟨hi1, hi2⟩
                    · exact absurd heq hb_ne
                  exact hgen K₂ hK₂ hK_eq.symm hu2K _ hadj12
            rcases hi0 with ⟨rfl, rfl⟩
            rw [hψ_zero, hψ_zero] at hadj
            exact ⟨rfl, rfl, hadj⟩ }
  rw [isZKCGraph_def]
  exact ⟨U, tri, hUconn, ⟨eIso⟩⟩

/-- **Single-vertex cut reduction and gluing**: if `G` is a finite connected graph with
`7 ≤ Nat.card V`, `(D, smallComps, largeComps)` is the component decomposition of `G - {v}` with
`3 ≤ D.ncard`, and every `K ∈ largeComps` satisfies the Zhao–Kang–Chang upper bound and equality
characterization, then `3 * G.powerDomNumber ≤ Nat.card V` and equality implies `G.IsZKCGraph`. -/
theorem three_mul_powerDomNumber_of_single_vertex_cut [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn7 : 7 ≤ Nat.card V)
    (hIH : ∀ K : Set V, 3 ≤ K.ncard → K.ncard < Nat.card V → (G.induce K).Connected →
      3 * (G.induce K).powerDomNumber ≤ K.ncard ∧
        (3 * (G.induce K).powerDomNumber = K.ncard →
          (G.induce K).IsZKCGraph ∨
            Nonempty (G.induce K ≃g completeBipartiteGraph (Fin 3) (Fin 3))))
    {v : V} {D : Set V} {smallComps largeComps : Set (Set V)}
    (hvD : ({v} : Set V) ⊆ D)
    (hsmall_union : ⋃ S ∈ smallComps, S = D \ {v})
    (hsmall_props : ∀ S ∈ smallComps, S.Nonempty ∧ S.ncard ≤ 2 ∧ (G.induce S).Connected ∧
      ∀ u ∈ S, ∀ w ∉ ({v} : Set V), G.Adj u w → w ∈ S)
    (hlarge_disj : largeComps.PairwiseDisjoint id)
    (hlarge_union : ⋃ K ∈ largeComps, K = Dᶜ)
    (hlarge_props : ∀ K ∈ largeComps, 3 ≤ K.ncard ∧ (G.induce K).Connected ∧
      ∀ u ∈ K, ∀ w ∉ D, G.Adj u w → w ∈ K)
    (hcut : ∀ u ∈ D, ∀ w ∉ D, G.Adj u w → u ∈ ({v} : Set V))
    (hD3 : 3 ≤ D.ncard) :
    3 * G.powerDomNumber ≤ Nat.card V ∧
      (3 * G.powerDomNumber = Nat.card V → G.IsZKCGraph) := by
  have hv_mem_D : v ∈ D := hvD rfl
  have hsplit : D.ncard + Dᶜ.ncard = Nat.card V := by
    have h := Set.ncard_union_eq disjoint_compl_right (Set.toFinite D) (Set.toFinite Dᶜ)
    rw [Set.union_compl_self, Set.ncard_univ] at h
    exact h.symm
  have hK_lt : ∀ K ∈ largeComps, K.ncard < Nat.card V := by
    intro K hK
    have hKsub : K ⊆ Dᶜ := hlarge_union ▸ Set.subset_biUnion_of_mem (u := id) hK
    have hle := Set.ncard_le_ncard hKsub (Set.toFinite Dᶜ)
    omega
  have hD_in_cl : D ⊆ G.zeroForcingClosure (G.setClosedNeighborSet {v}) := by
    set C₀ := G.zeroForcingClosure (G.setClosedNeighborSet {v})
    have hC₀step : G.zeroForcingStep C₀ = C₀ := G.zeroForcingStep_zeroForcingClosure _
    have hvC₀ : ({v} : Set V) ⊆ C₀ := fun x hx ↦
      subset_zeroForcingClosure G _ ((mem_setClosedNeighborSet G {v} x).mpr (Or.inl hx))
    intro z hzD
    by_cases hzv : z = v
    · exact hvC₀ hzv
    · have hz_sm : z ∈ ⋃ S ∈ smallComps, S := hsmall_union.symm ▸ ⟨hzD, hzv⟩
      rw [Set.mem_iUnion₂] at hz_sm
      obtain ⟨S, hS, hzS⟩ := hz_sm
      obtain ⟨hSne, hScard, hSconn, hSclosed⟩ := hsmall_props S hS
      have hSdisj : Disjoint ({v} : Set V) S := by
        rw [Set.disjoint_singleton_left]
        intro hvS
        have : v ∈ D \ {v} := hsmall_union ▸ Set.mem_biUnion hS hvS
        exact this.2 rfl
      obtain ⟨a, ha_eq, s₁, hs₁S, has₁⟩ :=
        exists_edge_leaving hconn (Set.singleton_nonempty v) hSne hSdisj hSclosed
      rw [Set.mem_singleton_iff] at ha_eq
      have hs₁C₀ : s₁ ∈ C₀ := subset_zeroForcingClosure G _
        ((mem_setClosedNeighborSet G {v} s₁).mpr (Or.inr ⟨v, rfl, ha_eq ▸ has₁⟩))
      exact small_comp_subset_closure hC₀step hvC₀ hScard hSconn hSclosed ⟨s₁, hs₁S, hs₁C₀⟩ hzS
  have hcut_res := three_mul_powerDomNumber_le_of_cut (S_D := {v}) hcut hlarge_disj hlarge_union
    (fun K hK ↦ (hlarge_props K hK).2.2)
    (Set.singleton_subset_iff.mpr (hD_in_cl hv_mem_D))
    (hD_in_cl.trans (G.zeroForcingClosure_mono Set.subset_union_left))
    (fun K hK ↦ (hIH K (hlarge_props K hK).1 (hK_lt K hK) (hlarge_props K hK).2.1).1)
  have hSD1 : ({v} : Set V).ncard = 1 := Set.ncard_singleton v
  refine ⟨by omega, fun hn_eq ↦ ?_⟩
  obtain ⟨hDeq3_rev, hK_eq_all⟩ := hcut_res.2 (by omega) hn_eq
  have hDcard3 : D.ncard = 3 := by omega
  have hK_ext : ∀ K ∈ largeComps,
      (G.induce K).IsZKCGraph ∨
        Nonempty (G.induce K ≃g completeBipartiteGraph (Fin 3) (Fin 3)) :=
    fun K hK ↦ (hIH K (hlarge_props K hK).1 (hK_lt K hK) (hlarge_props K hK).2.1).2 (hK_eq_all K hK)
  have hK_meet : ∀ K ∈ largeComps, ∃ x ∈ K, G.Adj v x := by
    intro K hK
    have hKne : K.Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by have := (hlarge_props K hK).1; omega)
    have hKsub : K ⊆ Dᶜ := hlarge_union ▸ Set.subset_biUnion_of_mem (u := id) hK
    have hKdisj : Disjoint D K := Set.disjoint_of_subset_right hKsub disjoint_compl_right
    obtain ⟨u, huD, x, hxK, hux⟩ :=
      exists_edge_leaving hconn ⟨v, hv_mem_D⟩ hKne hKdisj (hlarge_props K hK).2.2
    have huv : u = v := hcut u huD x (hKsub hxK) hux
    exact ⟨x, hxK, huv ▸ hux⟩
  have hrem2 : (D \ {v}).ncard = 2 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hv_mem_D), hDcard3, Set.ncard_singleton]
  obtain ⟨v', v'', hv'v'', hrem_eq⟩ := exists_two_of_ncard_eq_two hrem2
  have hv'_mem : v' ∈ D \ {v} := hrem_eq ▸ Or.inl rfl
  have hv''_mem : v'' ∈ D \ {v} := hrem_eq ▸ Or.inr rfl
  have hvv' : v ≠ v' := fun h ↦ hv'_mem.2 (h ▸ rfl)
  have hvv'' : v ≠ v'' := fun h ↦ hv''_mem.2 (h ▸ rfl)
  have hDeq : D = {v, v', v''} := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hz
      by_cases hzv : z = v
      · exact Or.inl hzv
      · have hmem : z ∈ D \ {v} := ⟨hz, hzv⟩
        rw [hrem_eq] at hmem
        exact Or.inr hmem
    · rintro (rfl | rfl | rfl)
      · exact hv_mem_D
      · exact hv'_mem.1
      · exact hv''_mem.1
  have hDc_ne : Dᶜ.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega : Dᶜ.ncard ≠ 0)
  obtain ⟨z₀, hz₀Dc⟩ := hDc_ne
  have hz₀_union : z₀ ∈ ⋃ K ∈ largeComps, K := hlarge_union.symm ▸ hz₀Dc
  rw [Set.mem_iUnion₂] at hz₀_union
  obtain ⟨K₀, hK₀, _⟩ := hz₀_union
  have hadj_both : G.Adj v v' ∧ G.Adj v v'' := by
    by_contra hnot_both
    obtain ⟨u₀, hu₀K₀, hvu₀⟩ := hK_meet K₀ hK₀
    have _ : Finite K₀ := Set.finite_coe_iff.mpr (Set.toFinite K₀)
    obtain ⟨T₀, hu₀T₀, hT₀pds, hT₀card⟩ :=
      exists_isPowerDominatingSet_mem_of_isZKCGraph_or_k33 (hK_ext K₀ hK₀) ⟨u₀, hu₀K₀⟩
    rw [Nat.card_coe_set_eq] at hT₀card
    let S₀ : Set V := Subtype.val '' T₀
    have hS₀_card : 3 * S₀.ncard ≤ K₀.ncard := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, hT₀card]
    set C' := G.zeroForcingClosure (G.setClosedNeighborSet S₀ ∪ (Dᶜ \ K₀))
    have hC'step : G.zeroForcingStep C' = C' := G.zeroForcingStep_zeroForcingClosure _
    have hvC' : v ∈ C' := subset_zeroForcingClosure G _ (Or.inl
      ((mem_setClosedNeighborSet G S₀ v).mpr (Or.inr ⟨u₀, ⟨⟨u₀, hu₀K₀⟩, hu₀T₀, rfl⟩, hvu₀.symm⟩)))
    have hK₀C' : K₀ ⊆ C' := by
      have hK₀sub : K₀ ⊆ Dᶜ := hlarge_union ▸ Set.subset_biUnion_of_mem (u := id) hK₀
      have hbdry : ∀ u ∈ K₀, ∀ w : V, w ∉ K₀ → G.Adj u w → w ∈ C' := by
        intro u huK w hwK huw
        by_cases hwD : w ∈ D
        · have hwv : w = v := hcut w hwD u (hK₀sub huK) huw.symm
          exact hwv ▸ hvC'
        · exact absurd ((hlarge_props K₀ hK₀).2.2 u huK w hwD huw) hwK
      have hBK : Subtype.val '' (G.induce K₀).setClosedNeighborSet T₀ ⊆ C' := by
        rintro _ ⟨x, hx, rfl⟩
        apply subset_zeroForcingClosure
        apply Or.inl
        rw [mem_setClosedNeighborSet] at hx ⊢
        rcases hx with hx | ⟨y, hy, hyx⟩
        · exact Or.inl ⟨x, hx, rfl⟩
        · exact Or.inr ⟨y.1, ⟨y, hy, rfl⟩, hyx⟩
      have hlift := zeroForcingClosure_induce_subset hC'step hbdry hBK
      have hpds_eq := (isZeroForcingSet_iff _ _).mp
        ((isPowerDominatingSet_iff_isZeroForcingSet _ _).mp hT₀pds)
      rw [hpds_eq] at hlift
      exact fun x hx ↦ hlift ⟨⟨x, hx⟩, trivial, rfl⟩
    have hDcC' : Dᶜ ⊆ C' := by
      intro x hxDc
      by_cases hxK₀ : x ∈ K₀
      · exact hK₀C' hxK₀
      · exact subset_zeroForcingClosure G _ (Or.inr ⟨hxDc, hxK₀⟩)
    have hDC' : D ⊆ C' := by
      have hv'_sm : v' ∈ ⋃ S ∈ smallComps, S := hsmall_union.symm ▸ hv'_mem
      rw [Set.mem_iUnion₂] at hv'_sm
      obtain ⟨S₁, hS₁, hv'S₁⟩ := hv'_sm
      obtain ⟨hS₁ne, hS₁card, hS₁conn, hS₁closed⟩ := hsmall_props S₁ hS₁
      have hS₁_sub : S₁ ⊆ D \ {v} := hsmall_union ▸ Set.subset_biUnion_of_mem (u := id) hS₁
      by_cases hv''S₁ : v'' ∈ S₁
      · have hS₁eq : S₁ = {v', v''} := by
          rw [hrem_eq] at hS₁_sub
          apply Set.Subset.antisymm hS₁_sub
          rintro z (hz1 | hz2)
          · exact hz1 ▸ hv'S₁
          · exact hz2 ▸ hv''S₁
        have hS₁disj : Disjoint ({v} : Set V) S₁ := by
          rw [Set.disjoint_singleton_left, hS₁eq]; simp [hvv', hvv'']
        obtain ⟨a, ha_eq, s, hsS₁, has⟩ :=
          exists_edge_leaving hconn (Set.singleton_nonempty v) hS₁ne hS₁disj hS₁closed
        rw [Set.mem_singleton_iff] at ha_eq
        have hvs : G.Adj v s := ha_eq ▸ has
        rw [hS₁eq] at hsS₁
        rcases hsS₁ with hs1 | hs2
        · have hvv'_adj : G.Adj v v' := hs1 ▸ hvs
          have hnot'' : ¬ G.Adj v v'' := fun h ↦ hnot_both ⟨hvv'_adj, h⟩
          have hv'C' : v' ∈ C' :=
            mem_of_zeroForcingStep_eq hC'step hvC' hvv'_adj (fun w hvw hwv' ↦ by
              by_cases hwD : w ∈ D
              · rw [hDeq] at hwD
                rcases hwD with hw0 | hw1 | hw2
                · exact absurd (hw0 ▸ hvw) (G.loopless.irrefl v)
                · exact absurd hw1 hwv'
                · exact absurd (hw2 ▸ hvw) hnot''
              · exact hDcC' hwD)
          have hS₁C' := small_comp_subset_closure hC'step (Set.singleton_subset_iff.mpr hvC')
            hS₁card hS₁conn hS₁closed ⟨v', hv'S₁, hv'C'⟩
          rw [hDeq]
          rintro z (hz0 | hz1 | hz2)
          · exact hz0 ▸ hvC'
          · exact hz1 ▸ hv'C'
          · exact hz2 ▸ hS₁C' hv''S₁
        · have hvv''_adj : G.Adj v v'' := hs2 ▸ hvs
          have hnot' : ¬ G.Adj v v' := fun h ↦ hnot_both ⟨h, hvv''_adj⟩
          have hv''C' : v'' ∈ C' :=
            mem_of_zeroForcingStep_eq hC'step hvC' hvv''_adj (fun w hvw hwv'' ↦ by
              by_cases hwD : w ∈ D
              · rw [hDeq] at hwD
                rcases hwD with hw0 | hw1 | hw2
                · exact absurd (hw0 ▸ hvw) (G.loopless.irrefl v)
                · exact absurd (hw1 ▸ hvw) hnot'
                · exact absurd hw2 hwv''
              · exact hDcC' hwD)
          have hS₁C' := small_comp_subset_closure hC'step (Set.singleton_subset_iff.mpr hvC')
            hS₁card hS₁conn hS₁closed ⟨v'', hv''S₁, hv''C'⟩
          rw [hDeq]
          rintro z (hz0 | hz1 | hz2)
          · exact hz0 ▸ hvC'
          · exact hz1 ▸ hS₁C' hv'S₁
          · exact hz2 ▸ hv''C'
      · exfalso; apply hnot_both
        have hS₁eq : S₁ = {v'} := by
          apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr hv'S₁)
          intro z hz
          have hz_rem := hS₁_sub hz
          rw [hrem_eq] at hz_rem
          rcases hz_rem with hz1 | hz2
          · exact hz1
          · exact absurd (hz2 ▸ hz) hv''S₁
        have hv''_sm : v'' ∈ ⋃ S ∈ smallComps, S := hsmall_union.symm ▸ hv''_mem
        rw [Set.mem_iUnion₂] at hv''_sm
        obtain ⟨S₂, hS₂, hv''S₂⟩ := hv''_sm
        obtain ⟨hS₂ne, _, hS₂conn, hS₂closed⟩ := hsmall_props S₂ hS₂
        have hS₂_sub : S₂ ⊆ D \ {v} := hsmall_union ▸ Set.subset_biUnion_of_mem (u := id) hS₂
        have hv'_not_S₂ : v' ∉ S₂ := by
          intro hv'S₂
          obtain ⟨p⟩ := hS₂conn ⟨v', hv'S₂⟩ ⟨v'', hv''S₂⟩
          cases p with
          | nil => exact hv'v'' rfl
          | @cons _ t _ hvt _ =>
            have ht_not_v : t.1 ≠ v := (hS₂_sub t.2).2
            have htS₁ : t.1 ∈ S₁ := hS₁closed v' hv'S₁ t.1 ht_not_v hvt
            rw [hS₁eq, Set.mem_singleton_iff] at htS₁
            exact G.loopless.irrefl v' (htS₁ ▸ hvt)
        have hS₂eq : S₂ = {v''} := by
          apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr hv''S₂)
          intro z hz
          have hz_rem := hS₂_sub hz
          rw [hrem_eq] at hz_rem
          rcases hz_rem with hz1 | hz2
          · exact absurd (hz1 ▸ hz) hv'_not_S₂
          · exact hz2
        obtain ⟨a₁, ha₁, b₁, hb₁, hab₁⟩ := exists_edge_leaving hconn (Set.singleton_nonempty v)
          hS₁ne (by rw [hS₁eq]; simp [hvv']) hS₁closed
        obtain ⟨a₂, ha₂, b₂, hb₂, hab₂⟩ := exists_edge_leaving hconn (Set.singleton_nonempty v)
          hS₂ne (by rw [hS₂eq]; simp [hvv'']) hS₂closed
        rw [Set.mem_singleton_iff] at ha₁ ha₂
        rw [hS₁eq, Set.mem_singleton_iff] at hb₁
        rw [hS₂eq, Set.mem_singleton_iff] at hb₂
        exact ⟨ha₁ ▸ hb₁ ▸ hab₁, ha₂ ▸ hb₂ ▸ hab₂⟩
    exact contradiction_of_special_comp hDcard3 hn_eq hlarge_disj hlarge_union hK₀ hK_ext
      hS₀_card (Set.union_subset hDC' hK₀C')
  have hK_all_zkc : ∀ K ∈ largeComps, (G.induce K).IsZKCGraph := by
    intro K hK
    rcases hK_ext K hK with hzkc | hK33
    · exact hzkc
    · exfalso
      cases hK33 with | intro eK33 =>
      have _ : Finite K := Set.finite_coe_iff.mpr (Set.toFinite K)
      obtain ⟨u₀, hu₀K, hvu₀⟩ := hK_meet K hK
      obtain ⟨u₁, hu₁_zf⟩ := k33_assisted_zf eK33 ⟨u₀, hu₀K⟩
      let S₀ : Set V := {v, u₁.1}
      have hKsub : K ⊆ Dᶜ := hlarge_union ▸ Set.subset_biUnion_of_mem (u := id) hK
      have hvu₁ : v ≠ u₁.1 := fun h ↦ hKsub u₁.2 (h ▸ hv_mem_D)
      have hKcard6 : K.ncard = 6 := by
        rw [← Nat.card_coe_set_eq, Nat.card_congr eK33.toEquiv, Nat.card_sum, Nat.card_fin]
      have hS₀_card : 3 * S₀.ncard ≤ K.ncard := by
        rw [Set.ncard_pair hvu₁, hKcard6]
      set C' := G.zeroForcingClosure (G.setClosedNeighborSet S₀ ∪ (Dᶜ \ K))
      have hC'step : G.zeroForcingStep C' = C' := G.zeroForcingStep_zeroForcingClosure _
      have hDC' : D ⊆ C' := by
        rw [hDeq]
        rintro z (hz0 | hz1 | hz2)
        · exact hz0 ▸ subset_zeroForcingClosure G _
            (Or.inl ((mem_setClosedNeighborSet G S₀ v).mpr (Or.inl (Or.inl rfl))))
        · exact hz1 ▸ subset_zeroForcingClosure G _ (Or.inl
            ((mem_setClosedNeighborSet G S₀ v').mpr (Or.inr ⟨v, Or.inl rfl, hadj_both.1⟩)))
        · exact hz2 ▸ subset_zeroForcingClosure G _ (Or.inl
            ((mem_setClosedNeighborSet G S₀ v'').mpr (Or.inr ⟨v, Or.inl rfl, hadj_both.2⟩)))
      have hKC' : K ⊆ C' := by
        have hbdry : ∀ u ∈ K, ∀ w : V, w ∉ K → G.Adj u w → w ∈ C' := by
          intro u huK w hwK huw
          by_cases hwD : w ∈ D
          · exact hDC' hwD
          · exact absurd ((hlarge_props K hK).2.2 u huK w hwD huw) hwK
        have hBK : Subtype.val '' ((G.induce K).closedNeighborSet u₁ ∪ {⟨u₀, hu₀K⟩}) ⊆ C' := by
          rintro _ ⟨x, hx | hx0, rfl⟩
          · apply subset_zeroForcingClosure; apply Or.inl
            rw [mem_closedNeighborSet] at hx
            rcases hx with hxu₁ | hux
            · exact hxu₁ ▸ (mem_setClosedNeighborSet G S₀ u₁.1).mpr
                (Or.inl (Or.inr (rfl : u₁.1 ∈ {u₁.1})))
            · exact (mem_setClosedNeighborSet G S₀ x.1).mpr
                (Or.inr ⟨u₁.1, Or.inr (rfl : u₁.1 ∈ {u₁.1}), hux⟩)
          · apply subset_zeroForcingClosure; apply Or.inl
            rw [Set.mem_singleton_iff] at hx0
            exact hx0 ▸ (mem_setClosedNeighborSet G S₀ u₀).mpr (Or.inr ⟨v, Or.inl rfl, hvu₀⟩)
        have hlift := zeroForcingClosure_induce_subset hC'step hbdry hBK
        rw [hu₁_zf] at hlift
        exact fun x hx ↦ hlift ⟨⟨x, hx⟩, trivial, rfl⟩
      exact contradiction_of_special_comp hDcard3 hn_eq hlarge_disj hlarge_union hK hK_ext
        hS₀_card (Set.union_subset hDC' hKC')
  have hcanon_all : ∀ (K : Set V) (hK : K ∈ largeComps),
      ∃ (B : Set K) (tri : B → Prop)
        (φ : G.induce K ≃g zkcGraph ((G.induce K).induce B) tri),
        ((G.induce K).induce B).Connected ∧
        (∀ b : B, φ b.1 = (b, 0)) ∧
        {x : K | G.Adj v x.1} ⊆ B := by
    intro K hK
    have _ : Finite K := Set.finite_coe_iff.mpr (Set.toFinite K)
    obtain ⟨u₀, hu₀K, hvu₀⟩ := hK_meet K hK
    refine canonical_zkc_base (hK_all_zkc K hK) ⟨⟨u₀, hu₀K⟩, hvu₀⟩ (fun T₁ hT₁ hzf ↦ ?_)
    rw [Nat.card_coe_set_eq] at hT₁
    let S₀ : Set V := insert v (Subtype.val '' T₁)
    have hKsub : K ⊆ Dᶜ := hlarge_union ▸ Set.subset_biUnion_of_mem (u := id) hK
    have hv_not_img : v ∉ Subtype.val '' T₁ := by
      rintro ⟨x, _, hxv⟩
      exact hKsub x.2 (hxv ▸ hv_mem_D)
    have hS₀_card : 3 * S₀.ncard ≤ K.ncard := by
      rw [Set.ncard_insert_of_notMem hv_not_img (Set.toFinite _),
        Set.ncard_image_of_injective _ Subtype.val_injective]
      omega
    set C' := G.zeroForcingClosure (G.setClosedNeighborSet S₀ ∪ (Dᶜ \ K))
    have hC'step : G.zeroForcingStep C' = C' := G.zeroForcingStep_zeroForcingClosure _
    have hDC' : D ⊆ C' := by
      rw [hDeq]
      rintro z (hz0 | hz1 | hz2)
      · exact hz0 ▸ subset_zeroForcingClosure G _
          (Or.inl ((mem_setClosedNeighborSet G S₀ v).mpr (Or.inl (Or.inl rfl))))
      · exact hz1 ▸ subset_zeroForcingClosure G _ (Or.inl
          ((mem_setClosedNeighborSet G S₀ v').mpr (Or.inr ⟨v, Or.inl rfl, hadj_both.1⟩)))
      · exact hz2 ▸ subset_zeroForcingClosure G _ (Or.inl
          ((mem_setClosedNeighborSet G S₀ v'').mpr (Or.inr ⟨v, Or.inl rfl, hadj_both.2⟩)))
    have hKC' : K ⊆ C' := by
      have hbdry : ∀ u ∈ K, ∀ w : V, w ∉ K → G.Adj u w → w ∈ C' := by
        intro u huK w hwK huw
        by_cases hwD : w ∈ D
        · exact hDC' hwD
        · exact absurd ((hlarge_props K hK).2.2 u huK w hwD huw) hwK
      have hBK : Subtype.val '' ((G.induce K).setClosedNeighborSet T₁ ∪
          {x : K | G.Adj v x.1}) ⊆ C' := by
        rintro _ ⟨x, hx | hvx, rfl⟩
        · apply subset_zeroForcingClosure; apply Or.inl
          rw [mem_setClosedNeighborSet] at hx ⊢
          rcases hx with hx | ⟨y, hy, hyx⟩
          · exact Or.inl (Or.inr ⟨x, hx, rfl⟩)
          · exact Or.inr ⟨y.1, Or.inr ⟨y, hy, rfl⟩, hyx⟩
        · apply subset_zeroForcingClosure; apply Or.inl
          exact (mem_setClosedNeighborSet G S₀ x.1).mpr (Or.inr ⟨v, Or.inl rfl, hvx⟩)
      have hlift := zeroForcingClosure_induce_subset hC'step hbdry hBK
      rw [hzf] at hlift
      exact fun x hx ↦ hlift ⟨⟨x, hx⟩, trivial, rfl⟩
    exact contradiction_of_special_comp hDcard3 hn_eq hlarge_disj hlarge_union hK hK_ext
      hS₀_card (Set.union_subset hDC' hKC')
  let B_of : ∀ K ∈ largeComps, Set K := fun K hK ↦ (hcanon_all K hK).choose
  let tri_of : ∀ (K : Set V) (hK : K ∈ largeComps), B_of K hK → Prop :=
    fun K hK ↦ (hcanon_all K hK).choose_spec.choose
  let φ_of : ∀ (K : Set V) (hK : K ∈ largeComps),
      G.induce K ≃g zkcGraph ((G.induce K).induce (B_of K hK)) (tri_of K hK) :=
    fun K hK ↦ (hcanon_all K hK).choose_spec.choose_spec.choose
  have hspec := fun K hK ↦ (hcanon_all K hK).choose_spec.choose_spec.choose_spec
  exact glue_zkc_of_cut hvv' hvv'' hv'v'' hDeq hadj_both.1 hadj_both.2
    hlarge_disj hlarge_union (fun K hK ↦ (hlarge_props K hK).2.2)
    (fun u huD w hwD huw ↦ hcut u huD w hwD huw) hK_meet B_of tri_of φ_of
    (fun K hK ↦ (hspec K hK).1) (fun K hK ↦ (hspec K hK).2.1)
    (fun K hK x hvx ↦ (hspec K hK).2.2 hvx)

end SimpleGraph
