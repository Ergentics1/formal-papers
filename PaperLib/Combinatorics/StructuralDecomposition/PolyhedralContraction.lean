module

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Edge Contraction, Cyclic Interval Partitions, and Cycle Minors

Pure graph-theoretic scaffolding for the combinatorial planar embedding of $3$-vertex-connected
Wagner-planar graphs:

1. **Degree and $K_4$ base lemmas**: every vertex in a finite $3$-connected graph has degree
   at least $3$, and a $3$-connected graph on $4$ vertices is complete.
2. **Thomassen's contractibility lemma**: every finite $3$-connected graph on $|V| \ge 5$ vertices
   contains an edge whose contraction remains $3$-vertex-connected.
3. **Cyclic interval partition**: any cover $A \cup B = \mathrm{Fin}\,k$ ($k \ge 3$,
   $|A|, |B| \ge 2$) without $3$-point overlap or $4$-point alternation decomposes into two
   contiguous cyclic arcs sharing at most their two boundary endpoints.
4. **Forbidden minor witnesses**: $3$-point overlap on a vertex-star cycle yields a $K_5$ minor;
   $4$-point alternation yields a $K_{3,3}$ minor.
-/

@[expose] public section

namespace SimpleGraph

section BaseCase

open Equiv Equiv.Perm

/-- In a finite $3$-vertex-connected simple graph, every vertex has degree at least $3$. -/
theorem poly_three_le_degree_of_vconn3 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.IsVertexConnected 3) (v : V) :
    3 ≤ (Finset.univ.filter fun w : V ↦ G.Adj v w).card := by
  classical
  by_contra hlt
  push Not at hlt
  let N : Finset V := Finset.univ.filter fun w : V ↦ G.Adj v w
  have hN_card : N.card < 3 := hlt
  have hV4 : 4 ≤ Fintype.card V := by
    have hgt := (isVertexConnected_iff.mp hconn).1
    rw [ENat.card_eq_coe_fintype_card] at hgt
    exact_mod_cast hgt
  have hunion_lt : (insert v N).card < Fintype.card V := by
    have h1 : (insert v N).card ≤ N.card + 1 := Finset.card_insert_le v N
    omega
  obtain ⟨u, _, hu_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion_lt
  have huv : u ≠ v := fun h ↦ hu_not (h ▸ Finset.mem_insert_self v N)
  have hu_notN : u ∉ N := fun h ↦ hu_not (Finset.mem_insert_of_mem h)
  have hv_notN : v ∉ N := fun h ↦ G.loopless.irrefl v (Finset.mem_filter.mp h).2
  have hS_lt : (N : Set V).encard < 3 := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast hN_card
  have hpre := (isVertexConnected_iff.mp hconn).2 hS_lt
  have hreach := hpre ⟨v, hv_notN⟩ ⟨u, hu_notN⟩
  obtain ⟨p⟩ := hreach
  cases p with
  | nil => exact huv rfl
  | @cons _ w _ hadj _ =>
    have hw_mem : w.1 ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
    exact w.2 hw_mem

/-- Every $3$-vertex-connected simple graph on $4$ vertices is complete. -/
theorem completeGraph_of_isVertexConnected_three_of_card_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.IsVertexConnected 3)
    (hcard : Fintype.card V = 4) {u v : V} (huv : u ≠ v) : G.Adj u v := by
  classical
  let pair : Finset V := {u, v}
  have hpair_card : pair.card = 2 := Finset.card_pair huv
  let S : Finset V := Finset.univ \ pair
  have hS_card : S.card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard, hpair_card]
  have hS_lt : (S : Set V).encard < 3 := by
    rw [Set.encard_coe_eq_coe_finsetCard, hS_card]
    decide
  have hpre := (isVertexConnected_iff.mp hconn).2 hS_lt
  have huS : u ∈ (S : Set V)ᶜ := by simp [S, pair]
  have hvS : v ∈ (S : Set V)ᶜ := by simp [S, pair]
  obtain ⟨p⟩ := hpre ⟨u, huS⟩ ⟨v, hvS⟩
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hadj _ =>
    have hw_pair : w.1 ∈ pair := by
      have hw := w.2
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ,
        true_and, not_not, S] at hw
      exact hw
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hw_pair
    rcases hw_pair with hwu | hwv
    · exact absurd (Subtype.ext hwu.symm) hadj.ne
    · have h1 : G.Adj u w.1 := hadj
      rwa [hwv] at h1

end BaseCase

section ThomassenContractibility

private theorem preconnected_induce_contract_of_preconnected {V : Type*}
    {G : SimpleGraph V} {a b : V} (T : Set (Quotient (edgeSetoid s(a, b))))
    (hpre : (G.induce (contractProj s(a, b) ⁻¹' T)ᶜ).Preconnected) :
    ((G.contractEdge s(a, b)).induce Tᶜ).Preconnected := by
  let π := contractProj s(a, b)
  have hwalk : ∀ {u₁ u₂ : ((π ⁻¹' T)ᶜ : Set V)},
      (G.induce (π ⁻¹' T)ᶜ).Walk u₁ u₂ →
      ((G.contractEdge s(a, b)).induce Tᶜ).Reachable ⟨π u₁.1, u₁.2⟩ ⟨π u₂.1, u₂.2⟩ := by
    intro u₁ u₂ p
    induction p with
    | nil => exact Reachable.refl _
    | @cons x y z hadj _ ih =>
      have hstep :
          ((G.contractEdge s(a, b)).induce Tᶜ).Reachable ⟨π x.1, x.2⟩ ⟨π y.1, y.2⟩ := by
        by_cases hEq : π x.1 = π y.1
        · have hsub : (⟨π x.1, x.2⟩ : (Tᶜ : Set _)) = ⟨π y.1, y.2⟩ := Subtype.ext hEq
          rw [hsub]
        · exact Adj.reachable (contractEdge_adj_iff.mpr ⟨hEq, x.1, y.1, hadj, rfl, rfl⟩)
      exact hstep.trans ih
  intro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
  obtain ⟨v₁, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨v₂, rfl⟩ := Quotient.exists_rep q₂
  obtain ⟨p⟩ := hpre ⟨v₁, hq₁⟩ ⟨v₂, hq₂⟩
  exact hwalk p

/-- If contracting an edge `a ~ b` of a $3$-connected graph `G` with $|V| \ge 5$ destroys
$3$-connectivity, then `{a, b}` extends to a $3$-vertex separator `{a, b, c}`. -/
theorem exists_separator_three_of_not_contractible {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.IsVertexConnected 3) (hcard : 5 ≤ Fintype.card V)
    {a b : V} (hab : G.Adj a b) (hnot : ¬ (G.contractEdge s(a, b)).IsVertexConnected 3) :
    ∃ c : V, c ≠ a ∧ c ≠ b ∧ ¬ (G.induce ({a, b, c} : Set V)ᶜ).Preconnected := by
  classical
  let π := contractProj s(a, b)
  have hq_card : Nat.card (Quotient (edgeSetoid s(a, b))) + 1 = Nat.card V :=
    hab.natCard_quotient_edgeSetoid_add_one
  have hV_nat : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hq_ge4 : (3 : ENat) + 1 ≤ ENat.card (Quotient (edgeSetoid s(a, b))) := by
    have hfin : Finite (Quotient (edgeSetoid s(a, b))) :=
      Finite.of_surjective π Quotient.mk_surjective
    have := Fintype.ofFinite (Quotient (edgeSetoid s(a, b)))
    rw [ENat.card_eq_coe_fintype_card, ← Nat.card_eq_fintype_card]
    have : 4 ≤ Nat.card (Quotient (edgeSetoid s(a, b))) := by omega
    exact_mod_cast this
  rw [isVertexConnected_iff] at hnot
  push Not at hnot
  obtain ⟨T, hT_lt, hT_disc⟩ := hnot hq_ge4
  have hpre_not : ¬ (G.induce (π ⁻¹' T)ᶜ).Preconnected := fun h ↦
    hT_disc (preconnected_induce_contract_of_preconnected T h)
  have hfiber_single : ∀ x : V, π x ≠ π a → ∀ y : V, π y = π x → y = x := by
    intro x hx y hy
    rcases contractProj_eq_iff.mp hy with rfl | hpair
    · rfl
    · exfalso
      rcases Sym2.eq_iff.mp hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hx (contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap))
      · exact hx rfl
  have hπa_mem : π a ∈ T := by
    by_contra hnot_mem
    have hS_enc : (π ⁻¹' T).encard ≤ T.encard := by
      refine Set.InjOn.encard_image (f := π) ?_ ▸
        Set.encard_le_encard (Set.image_preimage_subset _ _)
      intro x hx y hy hEq
      have hne : π x ≠ π a := fun h ↦ hnot_mem (h ▸ hx)
      exact (hfiber_single x hne y hEq.symm).symm
    have hS_lt : (π ⁻¹' T).encard < 3 := lt_of_le_of_lt hS_enc hT_lt
    exact hpre_not ((isVertexConnected_iff.mp hconn).2 hS_lt)
  have hT_fin : T.Finite := Set.toFinite T
  have hT_ncard : T.ncard ≤ 2 := by
    have h := hT_lt
    rw [← hT_fin.cast_ncard_eq] at h
    have : T.ncard < 3 := by exact_mod_cast h
    omega
  have hT_sub : (T \ {π a}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hT_eq : T = {π a} := by
      ext q
      constructor
      · intro hq
        by_contra hne
        have : q ∈ T \ {π a} := ⟨hq, hne⟩
        rw [hemp] at this; exact this
      · rintro rfl; exact hπa_mem
    have hpre_eq : π ⁻¹' T = {a, b} := by
      ext x
      simp only [hT_eq, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff]
      constructor
      · intro hx
        rcases contractProj_eq_iff.mp hx with rfl | hpair
        · exact Or.inl rfl
        · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
      · rintro (rfl | rfl)
        · rfl
        · exact contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)
    have h2 : ({a, b} : Set V).encard < 3 := by
      calc ({a, b} : Set V).encard ≤ ({b} : Set V).encard + 1 := Set.encard_insert_le {b} a
        _ = 2 := by rw [Set.encard_singleton]; rfl
        _ < 3 := by decide
    rw [hpre_eq] at hpre_not
    exact hpre_not ((isVertexConnected_iff.mp hconn).2 h2)
  obtain ⟨q, hqT, hq_ne⟩ := hT_sub
  obtain ⟨c, rfl⟩ := Quotient.exists_rep q
  have hca : c ≠ a := fun h ↦ hq_ne (congrArg π h)
  have hcb : c ≠ b := fun h ↦
    hq_ne (by
      have h1 : π c = π b := congrArg π h
      exact h1.trans (contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)))
  have hT_eq : T = {π a, π c} := by
    have hpair_sub : ({π a, π c} : Set _) ⊆ T := by
      rintro z (rfl | rfl)
      · exact hπa_mem
      · exact hqT
    have hpair_ncard : ({π a, π c} : Set _).ncard = 2 := Set.ncard_pair (Ne.symm hq_ne)
    exact (Set.eq_of_subset_of_ncard_le hpair_sub (by omega) hT_fin).symm
  have hpre_eq : π ⁻¹' T = {a, b, c} := by
    ext x
    simp only [hT_eq, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (hx | hx)
      · rcases contractProj_eq_iff.mp hx with rfl | hpair
        · exact Or.inl rfl
        · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (hfiber_single c hq_ne x hx))
    · rintro (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inl (contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap))
      · exact Or.inr rfl
  rw [hpre_eq] at hpre_not
  exact ⟨c, hca, hcb, hpre_not⟩

/-- In a $3$-connected graph, every vertex `z` of a $3$-separator `S` has at least one neighbor
in every proper connected component `C` of `G - S`. -/
theorem exists_adj_mem_component_of_isVertexConnected_three {V : Type*}
    {G : SimpleGraph V} (hconn : G.IsVertexConnected 3)
    {S C : Set V} (hS : S.encard = 3) (hC_sub : C ⊆ Sᶜ)
    (hC_ne : C.Nonempty) (hcomp_ne : (Sᶜ \ C).Nonempty)
    (hclosed : ∀ x ∈ C, ∀ y ∈ Sᶜ, G.Adj x y → y ∈ C)
    {z : V} (hz : z ∈ S) : ∃ u ∈ C, G.Adj z u := by
  classical
  by_contra hno
  push Not at hno
  let S' : Set V := S \ {z}
  have hS'_lt : S'.encard < 3 := by
    have hfin : S.Finite := Set.encard_ne_top_iff.mp (by rw [hS]; exact ENat.natCast_ne_top 3)
    have hnc : S.ncard = 3 := by
      rw [← hfin.cast_ncard_eq] at hS
      exact_mod_cast hS
    have hnc' : S'.ncard = 2 := by
      rw [Set.ncard_sdiff_singleton_of_mem hz, hnc]
    rw [← (hfin.subset Set.sdiff_subset).cast_ncard_eq, hnc']
    decide
  have hpre := (isVertexConnected_iff.mp hconn).2 hS'_lt
  obtain ⟨x, hxC⟩ := hC_ne
  obtain ⟨y, hySc, hyNotC⟩ := hcomp_ne
  have hxS' : x ∈ S'ᶜ := fun h ↦ hC_sub hxC h.1
  have hyS' : y ∈ S'ᶜ := fun h ↦ hySc h.1
  obtain ⟨p⟩ := hpre ⟨x, hxS'⟩ ⟨y, hyS'⟩
  -- Induct along walk `p` in `G - S'` from `x ∈ C` to `y ∉ C` to find an edge leaving `C`
  suffices hbad : ∀ {a b : (S'ᶜ : Set V)},
      ((G.induce S'ᶜ).Walk a b) → a.1 ∈ C → b.1 ∉ C → False from
    hbad p hxC hyNotC
  intro a b p ha hb
  induction p with
  | nil => exact hb ha
  | @cons u w t hadj _ ih =>
    by_cases hwC : w.1 ∈ C
    · exact ih hwC hb
    · have hwSc_or_z : w.1 ∈ Sᶜ ∨ w.1 = z := by
        by_cases hwS : w.1 ∈ S
        · right
          by_contra hne
          exact w.2 ⟨hwS, hne⟩
        · exact Or.inl hwS
      rcases hwSc_or_z with hwSc | hweq
      · exact hwC (hclosed u.1 ha w.1 hwSc hadj)
      · exact hno u.1 ha (hweq ▸ hadj.symm)

/-- **Thomassen's Contractibility Lemma (1980)**: every finite $3$-vertex-connected simple graph
with at least $5$ vertices contains an edge whose contraction remains $3$-vertex-connected. -/
theorem poly_exists_contractible_edge_of_vconn3 {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.IsVertexConnected 3) (hcard : 5 ≤ Fintype.card V) :
    ∃ u v : V, G.Adj u v ∧ (G.contractEdge s(u, v)).IsVertexConnected 3 := by
  classical
  by_contra hno_contract
  push Not at hno_contract
  -- Separating triple `(x, y, z)` with a proper component `C` of `G - {x, y, z}`
  let GoodTuple (k : ℕ) : Prop :=
    ∃ (x y z : V) (C : Set V),
      G.Adj x y ∧ z ≠ x ∧ z ≠ y ∧
      C ⊆ ({x, y, z} : Set V)ᶜ ∧ C.Nonempty ∧ (({x, y, z} : Set V)ᶜ \ C).Nonempty ∧
      (G.induce C).Preconnected ∧
      (∀ a ∈ C, ∀ b ∈ ({x, y, z} : Set V)ᶜ, G.Adj a b → b ∈ C) ∧
      C.ncard = k
  -- Helper: from any disconnected `G - S`, extract a proper connected component
  have extractComp : ∀ {S : Set V}, ¬ (G.induce Sᶜ).Preconnected →
      ∀ (B : Set V), B ⊆ Sᶜ → B.Nonempty → (G.induce B).Preconnected →
        ∃ C : Set V, C ⊆ Sᶜ ∧ C.Nonempty ∧ (Sᶜ \ C).Nonempty ∧
          (G.induce C).Preconnected ∧
          (∀ a ∈ C, ∀ b ∈ Sᶜ, G.Adj a b → b ∈ C) ∧ Disjoint C B := by
    intro S hdisc B hB_sub hB_ne hB_pre
    obtain ⟨b₀, hb₀⟩ := hB_ne
    have hnot_all : ∃ w : (Sᶜ : Set V), ¬ (G.induce Sᶜ).Reachable ⟨b₀, hB_sub hb₀⟩ w := by
      by_contra hall
      push Not at hall
      exact hdisc fun u v ↦ (hall u).symm.trans (hall v)
    obtain ⟨w₀, hw₀⟩ := hnot_all
    let C : Set V := {u : V | ∃ hu : u ∈ Sᶜ, (G.induce Sᶜ).Reachable w₀ ⟨u, hu⟩}
    refine ⟨C, fun u ⟨hu, _⟩ ↦ hu, ⟨w₀.1, w₀.2, Reachable.refl _⟩,
      ⟨b₀, hB_sub hb₀, fun ⟨_, hr⟩ ↦ hw₀ hr.symm⟩, ?_, ?_, ?_⟩
    · intro ⟨u, huS, huR⟩ ⟨v, hvS, hvR⟩
      obtain ⟨p⟩ := huR.symm.trans hvR
      -- Every vertex along `p` lies in `C`
      have hwalk : ∀ {p₁ p₂ : (Sᶜ : Set V)} (q : (G.induce Sᶜ).Walk p₁ p₂)
          (h1 : (G.induce Sᶜ).Reachable w₀ p₁),
          (G.induce C).Reachable ⟨p₁.1, p₁.2, h1⟩ ⟨p₂.1, p₂.2, h1.trans ⟨q⟩⟩ := by
        intro p₁ p₂ q h1
        induction q with
        | nil => exact Reachable.refl _
        | @cons s t r hst q' ih =>
          have h2 : (G.induce Sᶜ).Reachable w₀ t := h1.trans (Adj.reachable hst)
          have hstep : (G.induce C).Adj ⟨s.1, s.2, h1⟩ ⟨t.1, t.2, h2⟩ := hst
          exact (Adj.reachable hstep).trans (ih h2)
      exact hwalk p huR
    · intro a ⟨haS, haR⟩ b hbS hab
      exact ⟨hbS, haR.trans (Adj.reachable (show (G.induce Sᶜ).Adj ⟨a, haS⟩ ⟨b, hbS⟩ from hab))⟩
    · rw [Set.disjoint_left]
      intro u ⟨huS, huR⟩ huB
      obtain ⟨p⟩ := hB_pre ⟨b₀, hb₀⟩ ⟨u, huB⟩
      have hreach_bu : (G.induce Sᶜ).Reachable ⟨b₀, hB_sub hb₀⟩ ⟨u, huS⟩ := by
        have hinc : ∀ {s t : B}, (G.induce B).Walk s t →
            (G.induce Sᶜ).Reachable ⟨s.1, hB_sub s.2⟩ ⟨t.1, hB_sub t.2⟩ := by
          intro s t q
          induction q with
          | nil => exact Reachable.refl _
          | @cons s' t' _ hst _ ih =>
            exact (Adj.reachable (show (G.induce Sᶜ).Adj ⟨s'.1, hB_sub s'.2⟩
              ⟨t'.1, hB_sub t'.2⟩ from hst)).trans ih
        exact hinc p
      exact hw₀ (hreach_bu.trans huR.symm)
  -- Show `∃ k, GoodTuple k`
  have hex : ∃ k : ℕ, GoodTuple k := by
    have hVne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x₀⟩ := hVne
    have hdeg := poly_three_le_degree_of_vconn3 hconn x₀
    have hpos : 0 < (Finset.univ.filter fun w : V ↦ G.Adj x₀ w).card := by omega
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hpos
    have hxy₀ : G.Adj x₀ y₀ := (Finset.mem_filter.mp hy₀).2
    obtain ⟨z₀, hz₀x, hz₀y, hdisc₀⟩ :=
      exists_separator_three_of_not_contractible hconn hcard hxy₀ (hno_contract x₀ y₀ hxy₀)
    have hSc_ne : ({x₀, y₀, z₀} : Set V)ᶜ.Nonempty := by
      have hcard_lt : ({x₀, y₀, z₀} : Finset V).card < Fintype.card V := by
        have hle : ({x₀, y₀, z₀} : Finset V).card ≤ 3 := Finset.card_le_three
        omega
      obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      exact ⟨w, by simpa using hw⟩
    obtain ⟨w₁, hw₁⟩ := hSc_ne
    obtain ⟨C₀, hC₀_sub, hC₀_ne, hC₀_comp, hC₀_pre, hC₀_cl, _⟩ :=
      extractComp hdisc₀ {w₁} (Set.singleton_subset_iff.mpr hw₁) (Set.singleton_nonempty w₁)
        (fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ by
          simp only [Set.mem_singleton_iff] at ha hb; subst ha; subst hb; rfl)
    exact ⟨C₀.ncard, x₀, y₀, z₀, C₀, hxy₀, hz₀x, hz₀y, hC₀_sub, hC₀_ne, hC₀_comp, hC₀_pre,
      hC₀_cl, rfl⟩
  -- Pick minimal `C.ncard`
  let kmin := Nat.find hex
  obtain ⟨x, y, z, C, hxy, hzx, hzy, hC_sub, hC_ne, hC_comp, _, hC_cl, hC_card⟩ := Nat.find_spec hex
  have hS_enc : ({x, y, z} : Set V).encard = 3 := by
    have hpair : ({x, y, z} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy.ne, hzx.symm]),
        Finset.card_insert_of_notMem (by simp [hzy.symm]), Finset.card_singleton]
    have hcoe : (({x, y, z} : Finset V) : Set V) = {x, y, z} := by ext; simp
    rw [← hcoe, Set.encard_coe_eq_coe_finsetCard, hpair]
    rfl
  -- By 3-connectivity, `z` has a neighbor `u ∈ C`
  obtain ⟨u, huC, hzu⟩ :=
    exists_adj_mem_component_of_isVertexConnected_three hconn hS_enc hC_sub hC_ne hC_comp hC_cl
      (by simp : z ∈ ({x, y, z} : Set V))
  have hux : u ≠ x := fun h ↦ hC_sub huC (by simp [h])
  have huy : u ≠ y := fun h ↦ hC_sub huC (by simp [h])
  -- By assumption, `z ~ u` is not contractible, yielding separator `{z, u, v}`
  obtain ⟨v, hvz, hvu, hdisc'⟩ :=
    exists_separator_three_of_not_contractible hconn hcard hzu (hno_contract z u hzu)
  -- `{x, y} \ {v}` is nonempty, contained in `{z, u, v}ᶜ`, and induces a connected subgraph
  let B : Set V := {x, y} \ {v}
  have hB_sub : B ⊆ ({z, u, v} : Set V)ᶜ := by
    intro w ⟨hw_xy, hw_v⟩
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl)
    · rcases hw_xy with rfl | rfl
      · exact hzx rfl
      · exact hzy rfl
    · rcases hw_xy with rfl | rfl
      · exact hux rfl
      · exact huy rfl
    · exact hw_v rfl
  have hB_ne : B.Nonempty := by
    by_cases hxv : x = v
    · exact ⟨y, Or.inr rfl, fun hyv ↦ hxy.ne (hxv.trans hyv.symm)⟩
    · exact ⟨x, Or.inl rfl, hxv⟩
  have hB_pre : (G.induce B).Preconnected := by
    rintro ⟨a, ⟨ha, hav⟩⟩ ⟨b, ⟨hb, hbv⟩⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Reachable.refl _
    · exact Adj.reachable hxy
    · exact Adj.reachable hxy.symm
    · exact Reachable.refl _
  -- Extract a component `A` of `G - {z, u, v}` disjoint from `B = {x, y} \ {v}`
  obtain ⟨A, hA_sub, hA_ne, hA_comp, hA_pre, hA_cl, hA_disj⟩ :=
    extractComp hdisc' B hB_sub hB_ne hB_pre
  have hS'_enc : ({z, u, v} : Set V).encard = 3 := by
    have hpair : ({z, u, v} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hzu.ne, hvz.symm]),
        Finset.card_insert_of_notMem (by simp [hvu.symm]), Finset.card_singleton]
    have hcoe : (({z, u, v} : Finset V) : Set V) = {z, u, v} := by ext; simp
    rw [← hcoe, Set.encard_coe_eq_coe_finsetCard, hpair]
    rfl
  -- Hence `A ⊆ {x, y, z}ᶜ`
  have hA_in_Sc : A ⊆ ({x, y, z} : Set V)ᶜ := by
    intro w hwA hwxyz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwxyz
    rcases hwxyz with rfl | rfl | rfl
    · have hw_nv : w ≠ v := fun h ↦ hA_sub hwA (by simp [h])
      exact Set.disjoint_left.mp hA_disj hwA ⟨Or.inl rfl, hw_nv⟩
    · have hw_nv : w ≠ v := fun h ↦ hA_sub hwA (by simp [h])
      exact Set.disjoint_left.mp hA_disj hwA ⟨Or.inr rfl, hw_nv⟩
    · exact hA_sub hwA (by simp)
  -- By 3-connectivity, `u ∈ {z, u, v}` has a neighbor `w ∈ A`
  obtain ⟨w, hwA, huw⟩ :=
    exists_adj_mem_component_of_isVertexConnected_three hconn hS'_enc hA_sub hA_ne hA_comp hA_cl
      (by simp : u ∈ ({z, u, v} : Set V))
  have hwC : w ∈ C := hC_cl u huC w (hA_in_Sc hwA) huw
  -- Since `A` is connected inside `{x, y, z}ᶜ` and hits `C` at `w`, `A ⊆ C`
  have hA_sub_C : A ⊆ C := by
    intro t htA
    obtain ⟨p⟩ := hA_pre ⟨w, hwA⟩ ⟨t, htA⟩
    have hprop : ∀ {s₁ s₂ : A}, (G.induce A).Walk s₁ s₂ → s₁.1 ∈ C → s₂.1 ∈ C := by
      intro s₁ s₂ q hs₁
      induction q with
      | nil => exact hs₁
      | @cons r₁ r₂ _ hr _ ih => exact ih (hC_cl r₁.1 hs₁ r₂.1 (hA_in_Sc r₂.2) hr)
    exact hprop p hwC
  have hu_notA : u ∉ A := fun h ↦ hA_sub h (by simp)
  have hA_ssub : A ⊂ C := ⟨hA_sub_C, fun hsub ↦ hu_notA (hsub huC)⟩
  have hA_lt : A.ncard < kmin := by
    change A.ncard < Nat.find hex
    rw [← hC_card]
    exact Set.ncard_lt_ncard hA_ssub (Set.toFinite C)
  exact Nat.find_min hex hA_lt
    ⟨z, u, v, A, hzu, hvz, hvu, hA_sub, hA_ne, hA_comp, hA_pre, hA_cl, rfl⟩

end ThomassenContractibility

section CyclicIntervalPartition

/-- Cyclic shift on `Fin k` by `r` steps: `j ↦ (j + r) mod k`. -/
def rotFin {k : ℕ} (hk : 0 < k) (r : ℕ) (j : Fin k) : Fin k :=
  ⟨(j.1 + r) % k, Nat.mod_lt _ hk⟩

/-- Three indices in strictly increasing order lying in `A ∩ B`. -/
def HasThreeOverlap {k : ℕ} (A B : Finset (Fin k)) : Prop :=
  ∃ c₀ c₁ c₂ : Fin k, c₀ < c₁ ∧ c₁ < c₂ ∧
    c₀ ∈ A ∧ c₀ ∈ B ∧ c₁ ∈ A ∧ c₁ ∈ B ∧ c₂ ∈ A ∧ c₂ ∈ B

/-- Four indices in strictly increasing order alternating between `A` and `B`. -/
def HasAlternatingPair {k : ℕ} (A B : Finset (Fin k)) : Prop :=
  ∃ x₀ x₁ x₂ x₃ : Fin k, x₀ < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧
    ((x₀ ∈ A ∧ x₁ ∈ B ∧ x₂ ∈ A ∧ x₃ ∈ B) ∨ (x₀ ∈ B ∧ x₁ ∈ A ∧ x₂ ∈ B ∧ x₃ ∈ A))

/-- Pullback of a `Finset (Fin k)` under `rotFin hk r`. -/
def shiftFinset {k : ℕ} (hk : 0 < k) (r : ℕ) (S : Finset (Fin k)) : Finset (Fin k) :=
  Finset.univ.filter fun j : Fin k ↦ rotFin hk r j ∈ S

@[simp]
theorem mem_shiftFinset {k : ℕ} {hk : 0 < k} {r : ℕ} {S : Finset (Fin k)} {j : Fin k} :
    j ∈ shiftFinset hk r S ↔ rotFin hk r j ∈ S := by
  simp [shiftFinset]

@[simp]
theorem shiftFinset_card {k : ℕ} (hk : 0 < k) (r : ℕ) (S : Finset (Fin k)) :
    (shiftFinset hk r S).card = S.card := by
  have hinj : Function.Injective (rotFin hk r) := by
    intro a b h
    have hval : (a.1 + r) % k = (b.1 + r) % k := congrArg Fin.val h
    apply Fin.ext
    have hr : (a.1 + r % k) % k = (b.1 + r % k) % k := by
      simpa [Nat.add_mod, Nat.mod_mod] using hval
    by_cases ha : a.1 + r % k < k <;> by_cases hb : b.1 + r % k < k
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hr; omega
    · have h1 : (a.1 + r % k) % k = a.1 + r % k := Nat.mod_eq_of_lt ha
      have h2 : (b.1 + r % k) % k = b.1 + r % k - k := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := Nat.mod_lt r hk; omega)]
      omega
    · have h1 : (a.1 + r % k) % k = a.1 + r % k - k := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := Nat.mod_lt r hk; omega)]
      have h2 : (b.1 + r % k) % k = b.1 + r % k := Nat.mod_eq_of_lt hb
      omega
    · have h1 : (a.1 + r % k) % k = a.1 + r % k - k := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := Nat.mod_lt r hk; omega)]
      have h2 : (b.1 + r % k) % k = b.1 + r % k - k := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := Nat.mod_lt r hk; omega)]
      omega
  have hbij : Function.Bijective (rotFin hk r) :=
    Finite.injective_iff_bijective.mp hinj
  let e : Fin k ≃ Fin k := Equiv.ofBijective (rotFin hk r) hbij
  have hmap : (shiftFinset hk r S).image e = S := by
    ext y
    simp only [Finset.mem_image, mem_shiftFinset, e, Equiv.ofBijective_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy
      obtain ⟨x, rfl⟩ := hbij.2 y
      exact ⟨x, hy, rfl⟩
  conv_rhs => rw [← hmap]
  rw [Finset.card_image_of_injective _ e.injective]

theorem hasThreeOverlap_of_shift {k : ℕ} (hk : 0 < k) (r : ℕ) {A B : Finset (Fin k)}
    (h : HasThreeOverlap (shiftFinset hk r A) (shiftFinset hk r B)) :
    HasThreeOverlap A B := by
  obtain ⟨c₀, c₁, c₂, h01, h12, h0A, h0B, h1A, h1B, h2A, h2B⟩ := h
  simp only [mem_shiftFinset] at h0A h0B h1A h1B h2A h2B
  let r' := r % k
  have hr' : r' < k := Nat.mod_lt r hk
  let y₀ := rotFin hk r c₀
  let y₁ := rotFin hk r c₁
  let y₂ := rotFin hk r c₂
  have hmod : ∀ x : Fin k, (rotFin hk r x).1 = if x.1 + r' < k then x.1 + r' else x.1 + r' - k := by
    intro x
    change (x.1 + r) % k = _
    have hEq : (x.1 + r) % k = (x.1 + r') % k := by simp [r', Nat.add_mod]
    rw [hEq]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hy0 : y₀.1 = if c₀.1 + r' < k then c₀.1 + r' else c₀.1 + r' - k := hmod c₀
  have hy1 : y₁.1 = if c₁.1 + r' < k then c₁.1 + r' else c₁.1 + r' - k := hmod c₁
  have hy2 : y₂.1 = if c₂.1 + r' < k then c₂.1 + r' else c₂.1 + r' - k := hmod c₂
  by_cases h2 : c₂.1 + r' < k
  · refine ⟨y₀, y₁, y₂, ?_, ?_, h0A, h0B, h1A, h1B, h2A, h2B⟩
    · rw [Fin.lt_def, hy0, hy1]; split_ifs <;> omega
    · rw [Fin.lt_def, hy1, hy2]; split_ifs <;> omega
  · by_cases h1 : c₁.1 + r' < k
    · refine ⟨y₂, y₀, y₁, ?_, ?_, h2A, h2B, h0A, h0B, h1A, h1B⟩
      · rw [Fin.lt_def, hy2, hy0]; split_ifs <;> omega
      · rw [Fin.lt_def, hy0, hy1]; split_ifs <;> omega
    · by_cases h0 : c₀.1 + r' < k
      · refine ⟨y₁, y₂, y₀, ?_, ?_, h1A, h1B, h2A, h2B, h0A, h0B⟩
        · rw [Fin.lt_def, hy1, hy2]; split_ifs; omega
        · rw [Fin.lt_def, hy2, hy0]; split_ifs; omega
      · refine ⟨y₀, y₁, y₂, ?_, ?_, h0A, h0B, h1A, h1B, h2A, h2B⟩
        · rw [Fin.lt_def, hy0, hy1]; split_ifs; omega
        · rw [Fin.lt_def, hy1, hy2]; split_ifs; omega

theorem hasAlternatingPair_of_shift {k : ℕ} (hk : 0 < k) (r : ℕ) {A B : Finset (Fin k)}
    (h : HasAlternatingPair (shiftFinset hk r A) (shiftFinset hk r B)) :
    HasAlternatingPair A B := by
  obtain ⟨x₀, x₁, x₂, x₃, h01, h12, h23, hmem⟩ := h
  simp only [mem_shiftFinset] at hmem
  let r' := r % k
  have hr' : r' < k := Nat.mod_lt r hk
  let y₀ := rotFin hk r x₀
  let y₁ := rotFin hk r x₁
  let y₂ := rotFin hk r x₂
  let y₃ := rotFin hk r x₃
  have hmod : ∀ x : Fin k, (rotFin hk r x).1 = if x.1 + r' < k then x.1 + r' else x.1 + r' - k := by
    intro x
    change (x.1 + r) % k = _
    have hEq : (x.1 + r) % k = (x.1 + r') % k := by simp [r', Nat.add_mod]
    rw [hEq]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hy0 : y₀.1 = if x₀.1 + r' < k then x₀.1 + r' else x₀.1 + r' - k := hmod x₀
  have hy1 : y₁.1 = if x₁.1 + r' < k then x₁.1 + r' else x₁.1 + r' - k := hmod x₁
  have hy2 : y₂.1 = if x₂.1 + r' < k then x₂.1 + r' else x₂.1 + r' - k := hmod x₂
  have hy3 : y₃.1 = if x₃.1 + r' < k then x₃.1 + r' else x₃.1 + r' - k := hmod x₃
  by_cases h3 : x₃.1 + r' < k
  · refine ⟨y₀, y₁, y₂, y₃, ?_, ?_, ?_, hmem⟩
    · rw [Fin.lt_def, hy0, hy1]; split_ifs <;> omega
    · rw [Fin.lt_def, hy1, hy2]; split_ifs <;> omega
    · rw [Fin.lt_def, hy2, hy3]; split_ifs <;> omega
  · by_cases h2 : x₂.1 + r' < k
    · refine ⟨y₃, y₀, y₁, y₂, ?_, ?_, ?_,
        hmem.elim (fun ⟨a0, b1, a2, b3⟩ ↦ Or.inr ⟨b3, a0, b1, a2⟩)
          (fun ⟨b0, a1, b2, a3⟩ ↦ Or.inl ⟨a3, b0, a1, b2⟩)⟩
      · rw [Fin.lt_def, hy3, hy0]; split_ifs <;> omega
      · rw [Fin.lt_def, hy0, hy1]; split_ifs <;> omega
      · rw [Fin.lt_def, hy1, hy2]; split_ifs <;> omega
    · by_cases h1 : x₁.1 + r' < k
      · refine ⟨y₂, y₃, y₀, y₁, ?_, ?_, ?_,
          hmem.elim (fun ⟨a0, b1, a2, b3⟩ ↦ Or.inl ⟨a2, b3, a0, b1⟩)
            (fun ⟨b0, a1, b2, a3⟩ ↦ Or.inr ⟨b2, a3, b0, a1⟩)⟩
        · rw [Fin.lt_def, hy2, hy3]; split_ifs; omega
        · rw [Fin.lt_def, hy3, hy0]; split_ifs <;> omega
        · rw [Fin.lt_def, hy0, hy1]; split_ifs <;> omega
      · by_cases h0 : x₀.1 + r' < k
        · refine ⟨y₁, y₂, y₃, y₀, ?_, ?_, ?_,
            hmem.elim (fun ⟨a0, b1, a2, b3⟩ ↦ Or.inr ⟨b1, a2, b3, a0⟩)
              (fun ⟨b0, a1, b2, a3⟩ ↦ Or.inl ⟨a1, b2, a3, b0⟩)⟩
          · rw [Fin.lt_def, hy1, hy2]; split_ifs; omega
          · rw [Fin.lt_def, hy2, hy3]; split_ifs; omega
          · rw [Fin.lt_def, hy3, hy0]; split_ifs; omega
        · refine ⟨y₀, y₁, y₂, y₃, ?_, ?_, ?_, hmem⟩
          · rw [Fin.lt_def, hy0, hy1]; split_ifs; omega
          · rw [Fin.lt_def, hy1, hy2]; split_ifs; omega
          · rw [Fin.lt_def, hy2, hy3]; split_ifs; omega

/-- **Cyclic Interval Partition Lemma**: if `A ∪ B = Finset.univ` on `Fin k` ($k \ge 3$) with
$|A|, |B| \ge 2$ and neither $3$-overlap nor $4$-alternation occurs, then after some cyclic
shift `r`, `A` and `B` form two contiguous intervals `[0, m) ∪ ({m} if ov_m)` and
`[m, k) ∪ ({0} if ov_0)` with `1 ≤ m < k`. -/
theorem cyclic_interval_partition {k : ℕ} (hk : 3 ≤ k) {A B : Finset (Fin k)}
    (hcov : A ∪ B = Finset.univ) (hA2 : 2 ≤ A.card) (hB2 : 2 ≤ B.card)
    (hno3 : ¬ HasThreeOverlap A B) (hnoAlt : ¬ HasAlternatingPair A B) :
    ∃ (r m : ℕ) (ovM ov0 : Bool), 1 ≤ m ∧ m < k ∧
      (∀ j : Fin k, j ∈ shiftFinset (by omega : 0 < k) r A ↔
        j.1 < m ∨ (ovM = true ∧ j.1 = m)) ∧
      (∀ j : Fin k, j ∈ shiftFinset (by omega : 0 < k) r B ↔
        m ≤ j.1 ∨ (ov0 = true ∧ j.1 = 0)) := by
  have hk0 : 0 < k := by omega
  have hAB_le2 : (A ∩ B).card ≤ 2 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨c₀, hc₀, c₁, hc₁, c₂, hc₂, h01, h02, h12⟩ :=
      Finset.two_lt_card.mp (show 2 < (A ∩ B).card by omega)
    have hsort : ∀ x y z : Fin k, x ≠ y → x ≠ z → y ≠ z →
        x ∈ A ∩ B → y ∈ A ∩ B → z ∈ A ∩ B → HasThreeOverlap A B := by
      intro x y z hxy hxz hyz hx hy hz
      rcases lt_or_gt_of_ne hxy with h1 | h1
      · rcases lt_or_gt_of_ne hyz with h2 | h2
        · exact ⟨x, y, z, h1, h2, (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2,
            (Finset.mem_inter.mp hy).1, (Finset.mem_inter.mp hy).2,
            (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2⟩
        · rcases lt_or_gt_of_ne hxz with h3 | h3
          · exact ⟨x, z, y, h3, h2, (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2,
              (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2,
              (Finset.mem_inter.mp hy).1, (Finset.mem_inter.mp hy).2⟩
          · exact ⟨z, x, y, h3, h1, (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2,
              (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2,
              (Finset.mem_inter.mp hy).1, (Finset.mem_inter.mp hy).2⟩
      · rcases lt_or_gt_of_ne hxz with h2 | h2
        · exact ⟨y, x, z, h1, h2, (Finset.mem_inter.mp hy).1, (Finset.mem_inter.mp hy).2,
            (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2,
            (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2⟩
        · rcases lt_or_gt_of_ne hyz with h3 | h3
          · exact ⟨y, z, x, h3, h2, (Finset.mem_inter.mp hy).1, (Finset.mem_inter.mp hy).2,
              (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2,
              (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
          · exact ⟨z, y, x, h3, h1, (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2,
              (Finset.mem_inter.mp hy).1, (Finset.mem_inter.mp hy).2,
              (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
    exact hno3 (hsort c₀ c₁ c₂ h01 h02 h12 hc₀ hc₁ hc₂)
  have hcov_shift : ∀ r : ℕ, ∀ j : Fin k,
      j ∈ shiftFinset hk0 r A ∨ j ∈ shiftFinset hk0 r B := fun r j ↦ by
    have := Finset.mem_union.mp (hcov ▸ Finset.mem_univ (rotFin hk0 r j))
    simpa [mem_shiftFinset] using this
  have hnoAlt_shift : ∀ r : ℕ,
      ¬ HasAlternatingPair (shiftFinset hk0 r A) (shiftFinset hk0 r B) :=
    fun r h ↦ hnoAlt (hasAlternatingPair_of_shift hk0 r h)
  -- Case split on (A ∩ B).card ∈ {0, 1, 2}
  rcases Nat.le_iff_lt_or_eq.mp hAB_le2 with hlt2 | hcard2
  · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt2) with hcard0 | hcard1
    · -- Case 0: A ∩ B = ∅
      have hdisj : ∀ r : ℕ, ∀ j : Fin k,
          ¬ (j ∈ shiftFinset hk0 r A ∧ j ∈ shiftFinset hk0 r B) := by
        intro r j ⟨hA, hB⟩
        have hmem : rotFin hk0 r j ∈ A ∩ B :=
          Finset.mem_inter.mpr ⟨mem_shiftFinset.mp hA, mem_shiftFinset.mp hB⟩
        have hemp : A ∩ B = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
      -- Find r with r ∈ A and (r + k - 1) % k ∈ B
      have hex_trans : ∃ r : ℕ, ∃ hr : r < k,
          (⟨r, hr⟩ : Fin k) ∈ A ∧
          (⟨(r + k - 1) % k, Nat.mod_lt _ hk0⟩ : Fin k) ∈ B := by
        by_contra hno
        push Not at hno
        have hstep : ∀ i : ℕ, (⟨i % k, Nat.mod_lt _ hk0⟩ : Fin k) ∈ A →
            (⟨(i + k - 1) % k, Nat.mod_lt _ hk0⟩ : Fin k) ∈ A := by
          intro i hi
          have hnotB : (⟨(i % k + k - 1) % k, Nat.mod_lt _ hk0⟩ : Fin k) ∉ B :=
            hno (i % k) (Nat.mod_lt _ hk0) hi
          have hmod_eq : (i % k + k - 1) % k = (i + k - 1) % k := by
            have h1 : i % k + k - 1 = i % k + (k - 1) := by omega
            have h2 : i + k - 1 = i + (k - 1) := by omega
            rw [h1, h2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hfin_eq : (⟨(i % k + k - 1) % k, Nat.mod_lt _ hk0⟩ : Fin k) =
              ⟨(i + k - 1) % k, Nat.mod_lt _ hk0⟩ := Fin.ext hmod_eq
          rw [hfin_eq] at hnotB
          exact (Finset.mem_union.mp (hcov ▸ Finset.mem_univ _)).resolve_right hnotB
        obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
        have hall : ∀ t : ℕ,
            (⟨(a₀.1 + t * (k - 1)) % k, Nat.mod_lt _ hk0⟩ : Fin k) ∈ A := fun t ↦ by
          induction t with
          | zero => simpa [Nat.mod_eq_of_lt a₀.2] using ha₀
          | succ t ih =>
            have hs := hstep (a₀.1 + t * (k - 1)) ih
            have hEq : (a₀.1 + t * (k - 1) + k - 1) % k =
                (a₀.1 + (t + 1) * (k - 1)) % k := by
              congr 1; rw [add_mul, one_mul]; omega
            have hfin_eq : (⟨(a₀.1 + t * (k - 1) + k - 1) % k, Nat.mod_lt _ hk0⟩ : Fin k) =
                ⟨(a₀.1 + (t + 1) * (k - 1)) % k, Nat.mod_lt _ hk0⟩ := Fin.ext hEq
            rwa [hfin_eq] at hs
        have hbA : b₀ ∈ A := by
          let t := (a₀.1 + k - b₀.1) % k
          have h := hall t
          have hEq : (a₀.1 + t * (k - 1)) % k = b₀.1 := by
            have h1 : (a₀.1 + t * (k - 1) + t) % k = (a₀.1 + t * k) % k := by
              have htk : t ≤ t * k := Nat.le_mul_of_pos_right t hk0
              congr 1; rw [mul_tsub, mul_one]; omega
            have h2 : t = (a₀.1 + k - b₀.1) % k := rfl
            have h3 : (b₀.1 + t) % k = a₀.1 := by
              rw [h2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have : b₀.1 + (a₀.1 + k - b₀.1) = a₀.1 + k := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt a₀.2]
            have h4 : ((a₀.1 + t * (k - 1)) % k + t) % k = (b₀.1 + t) % k := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1, Nat.add_mul_mod_self_right,
                Nat.mod_eq_of_lt a₀.2, h3]
            have h5 : ∀ u v : ℕ, u < k → v < k → (u + t) % k = (v + t) % k → u = v := by
              intro u v hu hv hEq'
              have ht : t < k := Nat.mod_lt _ hk0
              by_cases hu' : u + t < k <;> by_cases hv' : v + t < k
              · rw [Nat.mod_eq_of_lt hu', Nat.mod_eq_of_lt hv'] at hEq'; omega
              · rw [Nat.mod_eq_of_lt hu', Nat.mod_eq_sub_mod (by omega),
                  Nat.mod_eq_of_lt (by omega)] at hEq'; omega
              · rw [Nat.mod_eq_of_lt hv', Nat.mod_eq_sub_mod (by omega),
                  Nat.mod_eq_of_lt (by omega)] at hEq'; omega
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hEq'; omega
            exact h5 _ _ (Nat.mod_lt _ hk0) b₀.2 h4
          have hfin : (⟨(a₀.1 + t * (k - 1)) % k, Nat.mod_lt _ hk0⟩ : Fin k) = b₀ :=
            Fin.ext hEq
          rwa [hfin] at h
        have hmem : b₀ ∈ A ∩ B := Finset.mem_inter.mpr ⟨hbA, hb₀⟩
        have hemp : A ∩ B = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
      obtain ⟨r, hrk, hrA, hrB⟩ := hex_trans
      let A' := shiftFinset hk0 r A
      let B' := shiftFinset hk0 r B
      have h0A' : (⟨0, hk0⟩ : Fin k) ∈ A' := by
        rw [mem_shiftFinset]; convert hrA using 1
        apply Fin.ext; simp [rotFin, Nat.mod_eq_of_lt hrk]
      have hlastB' : (⟨k - 1, by omega⟩ : Fin k) ∈ B' := by
        rw [mem_shiftFinset]; convert hrB using 1; apply Fin.ext
        change (k - 1 + r) % k = (r + k - 1) % k
        congr 1; omega
      have hexB' : ∃ j : ℕ, ∃ hj : j < k, (⟨j, hj⟩ : Fin k) ∈ B' :=
        ⟨k - 1, by omega, hlastB'⟩
      let m := Nat.find hexB'
      obtain ⟨hmk, hmB'⟩ := Nat.find_spec hexB'
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        have hfin : (⟨m, hmk⟩ : Fin k) = ⟨0, hk0⟩ := Fin.ext hm0
        rw [hfin] at hmB'
        exact hdisj r ⟨0, hk0⟩ ⟨h0A', hmB'⟩
      have hlt_A' : ∀ j : Fin k, j.1 < m → j ∈ A' := fun j hj ↦
        (hcov_shift r j).resolve_right (fun hB ↦ Nat.find_min hexB' hj ⟨j.2, hB⟩)
      have hge_B' : ∀ j : Fin k, m ≤ j.1 → j ∈ B' := by
        intro j hj
        by_contra hnotB
        have hjA : j ∈ A' := (hcov_shift r j).resolve_right hnotB
        have hne_m : j.1 ≠ m := fun h ↦ hnotB (by convert hmB' using 1; exact Fin.ext h)
        have hne_last : j.1 ≠ k - 1 := fun h ↦ hnotB (by convert hlastB' using 1; exact Fin.ext h)
        exact hnoAlt_shift r ⟨⟨0, hk0⟩, ⟨m, hmk⟩, j, ⟨k - 1, by omega⟩,
          by simp only [Fin.lt_def]; omega, by simp only [Fin.lt_def]; omega,
          by simp only [Fin.lt_def]; omega, Or.inl ⟨h0A', hmB', hjA, hlastB'⟩⟩
      refine ⟨r, m, false, false, hm1, hmk, fun j ↦ ?_, fun j ↦ ?_⟩
      · simp only [Bool.false_eq_true, false_and, or_false]
        exact ⟨fun hjA ↦ by
          by_contra hge; exact hdisj r j ⟨hjA, hge_B' j (by omega)⟩, hlt_A' j⟩
      · simp only [Bool.false_eq_true, false_and, or_false]
        exact ⟨fun hjB ↦ by
          by_contra hlt; exact hdisj r j ⟨hlt_A' j (by omega), hjB⟩, hge_B' j⟩
    · -- Case 1: |A ∩ B| = 1
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
      let A₁ := shiftFinset hk0 p.1 A
      let B₁ := shiftFinset hk0 p.1 B
      have h0A₁ : (⟨0, hk0⟩ : Fin k) ∈ A₁ := by
        rw [mem_shiftFinset]
        have hpAB : p ∈ A ∩ B := hp_eq ▸ Finset.mem_singleton_self p
        convert (Finset.mem_inter.mp hpAB).1 using 1
        apply Fin.ext; simp [rotFin, Nat.mod_eq_of_lt p.2]
      have h0B₁ : (⟨0, hk0⟩ : Fin k) ∈ B₁ := by
        rw [mem_shiftFinset]
        have hpAB : p ∈ A ∩ B := hp_eq ▸ Finset.mem_singleton_self p
        convert (Finset.mem_inter.mp hpAB).2 using 1
        apply Fin.ext; simp [rotFin, Nat.mod_eq_of_lt p.2]
      have hdisj_pos : ∀ j : Fin k, 0 < j.1 → ¬ (j ∈ A₁ ∧ j ∈ B₁) := by
        intro j hj ⟨hA, hB⟩
        have hmem : rotFin hk0 p.1 j ∈ A ∩ B :=
          Finset.mem_inter.mpr ⟨mem_shiftFinset.mp hA, mem_shiftFinset.mp hB⟩
        rw [hp_eq, Finset.mem_singleton] at hmem
        have hval : (j.1 + p.1) % k = p.1 := congrArg Fin.val hmem
        by_cases hsum : j.1 + p.1 < k
        · rw [Nat.mod_eq_of_lt hsum] at hval; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
      have hexA_pos : ∃ j : Fin k, 0 < j.1 ∧ j ∈ A₁ := by
        have hcardA₁ : 2 ≤ A₁.card := by rw [shiftFinset_card]; exact hA2
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < A₁.card)
        by_cases hx0 : x.1 = 0
        · exact ⟨y, by have : y.1 ≠ 0 := fun h ↦ hxy (Fin.ext (hx0.trans h.symm)); omega, hy⟩
        · exact ⟨x, by omega, hx⟩
      have hexB_pos : ∃ j : Fin k, 0 < j.1 ∧ j ∈ B₁ := by
        have hcardB₁ : 2 ≤ B₁.card := by rw [shiftFinset_card]; exact hB2
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < B₁.card)
        by_cases hx0 : x.1 = 0
        · exact ⟨y, by have : y.1 ≠ 0 := fun h ↦ hxy (Fin.ext (hx0.trans h.symm)); omega, hy⟩
        · exact ⟨x, by omega, hx⟩
      -- Look at index 1: either 1 ∈ A₁ or 1 ∈ B₁
      rcases hcov_shift p.1 ⟨1, by omega⟩ with h1A | h1B
      · -- Subcase 1a: 1 ∈ A₁ ⇒ A₁ = [0, m), B₁ = [m, k) ∪ {0}
        have hexB_nat : ∃ j : ℕ, ∃ hj : j < k, 0 < j ∧ (⟨j, hj⟩ : Fin k) ∈ B₁ := by
          obtain ⟨b, hb0, hb⟩ := hexB_pos; exact ⟨b.1, b.2, hb0, hb⟩
        let m := Nat.find hexB_nat
        obtain ⟨hmk, hm_pos, hmB₁⟩ := Nat.find_spec hexB_nat
        have hm2 : 2 ≤ m := by
          by_contra hlt
          have hm1 : m = 1 := by omega
          exact hdisj_pos ⟨1, by omega⟩ (by simp)
            ⟨h1A, by convert hmB₁ using 1; exact Fin.ext hm1.symm⟩
        have hlt_A₁ : ∀ j : Fin k, j.1 < m → j ∈ A₁ := by
          intro j hj
          by_cases hj0 : j.1 = 0
          · convert h0A₁ using 1; exact Fin.ext hj0
          · exact (hcov_shift p.1 j).resolve_right (fun hB ↦
              Nat.find_min hexB_nat hj ⟨j.2, by omega, hB⟩)
        have hge_B₁ : ∀ j : Fin k, m ≤ j.1 → j ∈ B₁ := by
          intro j hj
          by_contra hnotB
          have hjA : j ∈ A₁ := (hcov_shift p.1 j).resolve_right hnotB
          have hne_m : j.1 ≠ m := fun h ↦ hnotB (by convert hmB₁ using 1; exact Fin.ext h)
          exact hnoAlt_shift p.1 ⟨⟨0, hk0⟩, ⟨1, by omega⟩, ⟨m, hmk⟩, j,
            by simp only [Fin.lt_def]; omega, by simp only [Fin.lt_def]; omega,
            by simp only [Fin.lt_def]; omega, Or.inr ⟨h0B₁, h1A, hmB₁, hjA⟩⟩
        refine ⟨p.1, m, false, true, by omega, hmk, fun j ↦ ?_, fun j ↦ ?_⟩
        · simp only [Bool.false_eq_true, false_and, or_false]
          exact ⟨fun hjA ↦ by
            by_contra hge
            exact hdisj_pos j (by omega) ⟨hjA, hge_B₁ j (by omega)⟩, hlt_A₁ j⟩
        · simp only [true_and]
          constructor
          · intro hjB
            by_cases hj0 : j.1 = 0
            · exact Or.inr hj0
            · left; by_contra hlt
              exact hdisj_pos j (by omega) ⟨hlt_A₁ j (by omega), hjB⟩
          · rintro (hge | hj0)
            · exact hge_B₁ j hge
            · convert h0B₁ using 1; exact Fin.ext hj0
      · -- Subcase 1b: 1 ∈ B₁ ⇒ B₁ = [0, s], A₁ = [s + 1, k) ∪ {0}; shift by p + s + 1!
        have hexA_nat : ∃ j : ℕ, ∃ hj : j < k, 0 < j ∧ (⟨j, hj⟩ : Fin k) ∈ A₁ := by
          obtain ⟨a, ha0, ha⟩ := hexA_pos; exact ⟨a.1, a.2, ha0, ha⟩
        let s1 := Nat.find hexA_nat
        obtain ⟨hs1k, hs1_pos, hs1A₁⟩ := Nat.find_spec hexA_nat
        have hs1_ge2 : 2 ≤ s1 := by
          by_contra hlt
          have hs1_1 : s1 = 1 := by omega
          exact hdisj_pos ⟨1, by omega⟩ (by simp)
            ⟨by convert hs1A₁ using 1; exact Fin.ext hs1_1.symm, h1B⟩
        have hlt_B₁ : ∀ j : Fin k, j.1 < s1 → j ∈ B₁ := by
          intro j hj
          by_cases hj0 : j.1 = 0
          · convert h0B₁ using 1; exact Fin.ext hj0
          · exact (hcov_shift p.1 j).resolve_left (fun hA ↦
              Nat.find_min hexA_nat hj ⟨j.2, by omega, hA⟩)
        have hge_A₁ : ∀ j : Fin k, s1 ≤ j.1 → j ∈ A₁ := by
          intro j hj
          by_contra hnotA
          have hjB : j ∈ B₁ := (hcov_shift p.1 j).resolve_left hnotA
          have hne_s1 : j.1 ≠ s1 := fun h ↦ hnotA (by convert hs1A₁ using 1; exact Fin.ext h)
          exact hnoAlt_shift p.1 ⟨⟨0, hk0⟩, ⟨1, by omega⟩, ⟨s1, hs1k⟩, j,
            by simp only [Fin.lt_def]; omega, by simp only [Fin.lt_def]; omega,
            by simp only [Fin.lt_def]; omega, Or.inl ⟨h0A₁, h1B, hs1A₁, hjB⟩⟩
        let m := k - s1
        refine ⟨p.1 + s1, m, true, false, by omega, by omega, fun j ↦ ?_, fun j ↦ ?_⟩
        · simp only [true_and, mem_shiftFinset]
          let j' : Fin k := ⟨(j.1 + s1) % k, Nat.mod_lt _ hk0⟩
          have hrot : rotFin hk0 (p.1 + s1) j = rotFin hk0 p.1 j' := by
            apply Fin.ext
            change (j.1 + (p.1 + s1)) % k = ((j.1 + s1) % k + p.1) % k
            calc (j.1 + (p.1 + s1)) % k = (j.1 + s1 + p.1) % k := by congr 1; omega
              _ = ((j.1 + s1) % k + p.1) % k := by simp only [Nat.add_mod, Nat.mod_mod]
          rw [hrot, ← mem_shiftFinset (S := A)]
          have hj'_val : j'.1 = if j.1 < m then j.1 + s1 else j.1 - m := by
            change (j.1 + s1) % k = _
            split_ifs with hlt
            · exact Nat.mod_eq_of_lt (by omega)
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          constructor
          · intro hA'
            by_cases hlt : j.1 < m
            · exact Or.inl hlt
            · right
              have hle : m ≤ j.1 := by omega
              by_contra hne
              have hj'_pos : 0 < j'.1 := by rw [hj'_val]; split_ifs; omega
              have hj'_lt : j'.1 < s1 := by rw [hj'_val]; split_ifs; omega
              exact hdisj_pos j' hj'_pos ⟨hA', hlt_B₁ j' hj'_lt⟩
          · rintro (hlt | heq)
            · exact hge_A₁ j' (by rw [hj'_val]; split_ifs; omega)
            · have hj'0 : j'.1 = 0 := by rw [hj'_val]; split_ifs <;> omega
              convert h0A₁ using 1; exact Fin.ext hj'0
        · simp only [Bool.false_eq_true, false_and, or_false, mem_shiftFinset]
          let j' : Fin k := ⟨(j.1 + s1) % k, Nat.mod_lt _ hk0⟩
          have hrot : rotFin hk0 (p.1 + s1) j = rotFin hk0 p.1 j' := by
            apply Fin.ext
            change (j.1 + (p.1 + s1)) % k = ((j.1 + s1) % k + p.1) % k
            calc (j.1 + (p.1 + s1)) % k = (j.1 + s1 + p.1) % k := by congr 1; omega
              _ = ((j.1 + s1) % k + p.1) % k := by simp only [Nat.add_mod, Nat.mod_mod]
          rw [hrot, ← mem_shiftFinset (S := B)]
          have hj'_val : j'.1 = if j.1 < m then j.1 + s1 else j.1 - m := by
            change (j.1 + s1) % k = _
            split_ifs with hlt
            · exact Nat.mod_eq_of_lt (by omega)
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          constructor
          · intro hB'
            by_contra hlt
            have hj'_ge : s1 ≤ j'.1 := by rw [hj'_val]; split_ifs <;> omega
            exact hdisj_pos j' (by omega) ⟨hge_A₁ j' hj'_ge, hB'⟩
          · intro hge
            exact hlt_B₁ j' (by rw [hj'_val]; split_ifs <;> omega)
  · -- Case 2: |A ∩ B| = 2
    obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp hcard2
    let A₁ := shiftFinset hk0 p.1 A
    let B₁ := shiftFinset hk0 p.1 B
    let m : ℕ := (q.1 + k - p.1) % k
    have hm1 : 1 ≤ m := by
      by_contra h0
      have hm0 : (q.1 + k - p.1) % k = 0 := by omega
      have hEq : q.1 = p.1 := by
        by_cases hqp : p.1 ≤ q.1
        · have : q.1 + k - p.1 = (q.1 - p.1) + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hm0; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hm0; omega
      exact hpq (Fin.ext hEq.symm)
    have hmk : m < k := Nat.mod_lt _ hk0
    have hrot_0 : rotFin hk0 p.1 ⟨0, hk0⟩ = p := by
      apply Fin.ext; simp [rotFin, Nat.mod_eq_of_lt p.2]
    have hrot_m : rotFin hk0 p.1 ⟨m, hmk⟩ = q := by
      apply Fin.ext
      change (m + p.1) % k = q.1
      dsimp only [m]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : q.1 + k - p.1 + p.1 = q.1 + k := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt q.2]
    have hpAB : p ∈ A ∩ B := hpq_eq ▸ Finset.mem_insert_self p {q}
    have hqAB : q ∈ A ∩ B := hpq_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
    have h0A₁ : (⟨0, hk0⟩ : Fin k) ∈ A₁ := by
      rw [mem_shiftFinset, hrot_0]; exact (Finset.mem_inter.mp hpAB).1
    have h0B₁ : (⟨0, hk0⟩ : Fin k) ∈ B₁ := by
      rw [mem_shiftFinset, hrot_0]; exact (Finset.mem_inter.mp hpAB).2
    have hmA₁ : (⟨m, hmk⟩ : Fin k) ∈ A₁ := by
      rw [mem_shiftFinset, hrot_m]; exact (Finset.mem_inter.mp hqAB).1
    have hmB₁ : (⟨m, hmk⟩ : Fin k) ∈ B₁ := by
      rw [mem_shiftFinset, hrot_m]; exact (Finset.mem_inter.mp hqAB).2
    have hdisj_other : ∀ j : Fin k, j.1 ≠ 0 → j.1 ≠ m → ¬ (j ∈ A₁ ∧ j ∈ B₁) := by
      intro j hj0 hjm ⟨hA, hB⟩
      have hmem : rotFin hk0 p.1 j ∈ A ∩ B :=
        Finset.mem_inter.mpr ⟨mem_shiftFinset.mp hA, mem_shiftFinset.mp hB⟩
      rw [hpq_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
      have hbij_inj : Function.Injective (rotFin hk0 p.1) := by
        intro a b h
        have hval : (a.1 + p.1) % k = (b.1 + p.1) % k := congrArg Fin.val h
        apply Fin.ext
        by_cases ha : a.1 + p.1 < k <;> by_cases hb : b.1 + p.1 < k
        · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval; omega
        · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod (by omega),
            Nat.mod_eq_of_lt (by omega)] at hval; omega
        · rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_sub_mod (by omega),
            Nat.mod_eq_of_lt (by omega)] at hval; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
      rcases hmem with h1 | h2
      · exact hj0 (congrArg Fin.val (hbij_inj (h1.trans hrot_0.symm)))
      · exact hjm (congrArg Fin.val (hbij_inj (h2.trans hrot_m.symm)))
    -- Open interval I₁ = (0, m) is pure (either all A₁\B₁ or all B₁\A₁)
    have hI1_pure : (∀ j : Fin k, 0 < j.1 → j.1 < m → j ∈ A₁) ∨
        (∀ j : Fin k, 0 < j.1 → j.1 < m → j ∈ B₁) := by
      by_contra hnot
      push Not at hnot
      obtain ⟨⟨b, hb0, hbm, hbNotA⟩, ⟨a, ha0, ham, haNotB⟩⟩ := hnot
      have hbB : b ∈ B₁ := (hcov_shift p.1 b).resolve_left hbNotA
      have haA : a ∈ A₁ := (hcov_shift p.1 a).resolve_right haNotB
      have hab : a ≠ b := fun h ↦ haNotB (h ▸ hbB)
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact hnoAlt_shift p.1 ⟨⟨0, hk0⟩, a, b, ⟨m, hmk⟩,
          by simp only [Fin.lt_def]; omega, hlt, by simp only [Fin.lt_def]; omega,
          Or.inr ⟨h0B₁, haA, hbB, hmA₁⟩⟩
      · exact hnoAlt_shift p.1 ⟨⟨0, hk0⟩, b, a, ⟨m, hmk⟩,
          by simp only [Fin.lt_def]; omega, hgt, by simp only [Fin.lt_def]; omega,
          Or.inl ⟨h0A₁, hbB, haA, hmB₁⟩⟩
    -- Open interval I₂ = (m, k) is pure
    have hI2_pure : (∀ j : Fin k, m < j.1 → j ∈ A₁) ∨ (∀ j : Fin k, m < j.1 → j ∈ B₁) := by
      by_contra hnot
      push Not at hnot
      obtain ⟨⟨b, hbm, hbNotA⟩, ⟨a, ham, haNotB⟩⟩ := hnot
      have hbB : b ∈ B₁ := (hcov_shift p.1 b).resolve_left hbNotA
      have haA : a ∈ A₁ := (hcov_shift p.1 a).resolve_right haNotB
      have hab : a ≠ b := fun h ↦ haNotB (h ▸ hbB)
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact hnoAlt_shift p.1 ⟨⟨0, hk0⟩, ⟨m, hmk⟩, a, b,
          by simp only [Fin.lt_def]; omega, by simp only [Fin.lt_def]; omega, hlt,
          Or.inl ⟨h0A₁, hmB₁, haA, hbB⟩⟩
      · exact hnoAlt_shift p.1 ⟨⟨0, hk0⟩, ⟨m, hmk⟩, b, a,
          by simp only [Fin.lt_def]; omega, by simp only [Fin.lt_def]; omega, hgt,
          Or.inr ⟨h0B₁, hmA₁, hbB, haA⟩⟩
    -- Moreover, I₁ and I₂ cannot both be nonempty and of the same type
    have hnot_both_A : ¬ ((∃ a₁ : Fin k, 0 < a₁.1 ∧ a₁.1 < m ∧ a₁ ∈ A₁) ∧
        (∃ a₂ : Fin k, m < a₂.1 ∧ a₂ ∈ A₁)) := by
      rintro ⟨⟨a₁, h1, h2, hA1⟩, ⟨a₂, h3, hA2'⟩⟩
      exact hnoAlt_shift p.1 ⟨⟨0, hk0⟩, a₁, ⟨m, hmk⟩, a₂,
        by simp only [Fin.lt_def]; omega, by simp only [Fin.lt_def]; omega,
        by simp only [Fin.lt_def]; omega, Or.inr ⟨h0B₁, hA1, hmB₁, hA2'⟩⟩
    have hnot_both_B : ¬ ((∃ b₁ : Fin k, 0 < b₁.1 ∧ b₁.1 < m ∧ b₁ ∈ B₁) ∧
        (∃ b₂ : Fin k, m < b₂.1 ∧ b₂ ∈ B₁)) := by
      rintro ⟨⟨b₁, h1, h2, hB1⟩, ⟨b₂, h3, hB2'⟩⟩
      exact hnoAlt_shift p.1 ⟨⟨0, hk0⟩, b₁, ⟨m, hmk⟩, b₂,
        by simp only [Fin.lt_def]; omega, by simp only [Fin.lt_def]; omega,
        by simp only [Fin.lt_def]; omega, Or.inl ⟨h0A₁, hB1, hmA₁, hB2'⟩⟩
    -- Therefore either (I₁ ⊆ A₁ ∧ I₂ ⊆ B₁) or (I₁ ⊆ B₁ ∧ I₂ ⊆ A₁)
    have hsplit : ((∀ j : Fin k, 0 < j.1 → j.1 < m → j ∈ A₁) ∧ (∀ j : Fin k, m < j.1 → j ∈ B₁)) ∨
        ((∀ j : Fin k, 0 < j.1 → j.1 < m → j ∈ B₁) ∧ (∀ j : Fin k, m < j.1 → j ∈ A₁)) := by
      rcases hI1_pure with h1A | h1B <;> rcases hI2_pure with h2A | h2B
      · by_cases hI1_ne : 1 < m
        · left
          refine ⟨h1A, fun j hjm ↦ ?_⟩
          exfalso
          exact hnot_both_A ⟨⟨⟨1, by omega⟩, by simp, hI1_ne, h1A ⟨1, by omega⟩ (by simp) hI1_ne⟩,
            ⟨j, hjm, h2A j hjm⟩⟩
        · right
          exact ⟨fun j h1 h2 ↦ by omega, h2A⟩
      · exact Or.inl ⟨h1A, h2B⟩
      · exact Or.inr ⟨h1B, h2A⟩
      · by_cases hI1_ne : 1 < m
        · right
          refine ⟨h1B, fun j hjm ↦ ?_⟩
          exfalso
          exact hnot_both_B ⟨⟨⟨1, by omega⟩, by simp, hI1_ne, h1B ⟨1, by omega⟩ (by simp) hI1_ne⟩,
            ⟨j, hjm, h2B j hjm⟩⟩
        · left
          exact ⟨fun j h1 h2 ↦ by omega, h2B⟩
    rcases hsplit with ⟨h1A, h2B⟩ | ⟨h1B, h2A⟩
    · refine ⟨p.1, m, true, true, hm1, hmk, fun j ↦ ?_, fun j ↦ ?_⟩
      · simp only [true_and]
        constructor
        · intro hjA
          by_contra hnot
          push Not at hnot
          exact hdisj_other j (by omega) (by omega) ⟨hjA, h2B j (by omega)⟩
        · rintro (hlt | heq)
          · by_cases hj0 : j.1 = 0
            · convert h0A₁ using 1; exact Fin.ext hj0
            · exact h1A j (by omega) hlt
          · convert hmA₁ using 1; exact Fin.ext heq
      · simp only [true_and]
        constructor
        · intro hjB
          by_contra hnot
          push Not at hnot
          exact hdisj_other j (by omega) (by omega) ⟨h1A j (by omega) (by omega), hjB⟩
        · rintro (hge | hj0)
          · by_cases hjm : j.1 = m
            · convert hmB₁ using 1; exact Fin.ext hjm
            · exact h2B j (by omega)
          · convert h0B₁ using 1; exact Fin.ext hj0
    · -- Shift by `q.1` (= `p.1 + m` mod `k`) so I₂ becomes [1, k - m) and I₁ becomes (k - m, k)
      let m' := k - m
      refine ⟨p.1 + m, m', true, true, by omega, by omega, fun j ↦ ?_, fun j ↦ ?_⟩
      · simp only [true_and, mem_shiftFinset]
        let j' : Fin k := ⟨(j.1 + m) % k, Nat.mod_lt _ hk0⟩
        have hrot : rotFin hk0 (p.1 + m) j = rotFin hk0 p.1 j' := by
          apply Fin.ext
          change (j.1 + (p.1 + m)) % k = ((j.1 + m) % k + p.1) % k
          calc (j.1 + (p.1 + m)) % k = (j.1 + m + p.1) % k := by congr 1; omega
            _ = ((j.1 + m) % k + p.1) % k := by simp only [Nat.add_mod, Nat.mod_mod]
        rw [hrot, ← mem_shiftFinset (S := A)]
        have hj'_val : j'.1 = if j.1 < m' then j.1 + m else j.1 - m' := by
          change (j.1 + m) % k = _
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt (by omega)
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        constructor
        · intro hA'
          by_contra hnot
          push Not at hnot
          have h1 : 0 < j'.1 := by rw [hj'_val]; split_ifs <;> omega
          have h2 : j'.1 < m := by rw [hj'_val]; split_ifs <;> omega
          exact hdisj_other j' (by omega) (by omega) ⟨hA', h1B j' h1 h2⟩
        · rintro (hlt | heq)
          · by_cases hj0 : j.1 = 0
            · convert hmA₁ using 1; apply Fin.ext; dsimp only; rw [hj'_val]; split_ifs; omega
            · exact h2A j' (by rw [hj'_val]; split_ifs; omega)
          · convert h0A₁ using 1; apply Fin.ext; dsimp only; rw [hj'_val]; split_ifs <;> omega
      · simp only [true_and, mem_shiftFinset]
        let j' : Fin k := ⟨(j.1 + m) % k, Nat.mod_lt _ hk0⟩
        have hrot : rotFin hk0 (p.1 + m) j = rotFin hk0 p.1 j' := by
          apply Fin.ext
          change (j.1 + (p.1 + m)) % k = ((j.1 + m) % k + p.1) % k
          calc (j.1 + (p.1 + m)) % k = (j.1 + m + p.1) % k := by congr 1; omega
            _ = ((j.1 + m) % k + p.1) % k := by simp only [Nat.add_mod, Nat.mod_mod]
        rw [hrot, ← mem_shiftFinset (S := B)]
        have hj'_val : j'.1 = if j.1 < m' then j.1 + m else j.1 - m' := by
          change (j.1 + m) % k = _
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt (by omega)
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        constructor
        · intro hB'
          by_contra hnot
          push Not at hnot
          have h1 : m < j'.1 := by rw [hj'_val]; split_ifs <;> omega
          exact hdisj_other j' (by omega) (by omega) ⟨h2A j' h1, hB'⟩
        · rintro (hge | hj0)
          · by_cases hjm' : j.1 = m'
            · convert h0B₁ using 1; apply Fin.ext; dsimp only; rw [hj'_val]; split_ifs <;> omega
            · exact h1B j' (by rw [hj'_val]; split_ifs <;> omega)
                (by rw [hj'_val]; split_ifs <;> omega)
          · convert hmB₁ using 1; apply Fin.ext; dsimp only; rw [hj'_val]; split_ifs <;> omega

end CyclicIntervalPartition

section CycleMinors

/-- The half-open cyclic arc `[p, q)` along a vertex cycle `L : List V`. -/
def cyclicArc {V : Type*} (L : List V) (p q : ℕ) : Set V :=
  {v : V | ∃ r < (q + L.length - p) % L.length,
    ∃ h : (p + r) % L.length < L.length, v = L[(p + r) % L.length]'h}

private theorem mem_cyclicArc_start {V : Type*} {L : List V} {p q : ℕ}
    (hp : p < L.length) (hq : q < L.length) (hpq : p ≠ q) :
    L[p]'hp ∈ cyclicArc L p q := by
  have hlen : 0 < (q + L.length - p) % L.length := by
    by_cases h : p < q
    · have : q + L.length - p = (q - p) + L.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨0, hlen, Nat.mod_lt _ (by omega), ?_⟩
  congr 1; simp [Nat.mod_eq_of_lt hp]

private theorem mem_cyclicArc_last {V : Type*} {L : List V} {p q : ℕ}
    (hp : p < L.length) (hq : q < L.length) (hpq : p ≠ q) :
    L[(q + L.length - 1) % L.length]'(Nat.mod_lt _ (by omega)) ∈ cyclicArc L p q := by
  have hlen_pos : 0 < (q + L.length - p) % L.length := by
    by_cases h : p < q
    · have : q + L.length - p = (q - p) + L.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  let d := (q + L.length - p) % L.length
  refine ⟨d - 1, by omega, Nat.mod_lt _ (by omega), ?_⟩
  congr 1
  have hmod_eq : (p + (d - 1)) % L.length = (q + L.length - 1) % L.length := by
    have hd_val : d = if p < q then q - p else q + L.length - p := by
      dsimp only [d]
      split_ifs with h
      · have : q + L.length - p = (q - p) + L.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hd_val]
    split_ifs with h
    · have h1 : p + (q - p - 1) = q - 1 := by omega
      have h2 : q + L.length - 1 = (q - 1) + L.length := by omega
      rw [h1, h2, Nat.add_mod_right]
    · congr 1; omega
  exact hmod_eq.symm

private theorem connected_induce_cyclicArc {V : Type*} {G : SimpleGraph V} {L : List V}
    (hcyc : ∀ i : Fin L.length,
      G.Adj L[i] (L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2))))
    {p q : ℕ} (hp : p < L.length) (hq : q < L.length) (hpq : p ≠ q) :
    (G.induce (cyclicArc L p q)).Connected := by
  have hlen_pos : 0 < (q + L.length - p) % L.length := by
    by_cases h : p < q
    · have : q + L.length - p = (q - p) + L.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  let base : cyclicArc L p q := ⟨L[p]'hp, mem_cyclicArc_start hp hq hpq⟩
  have hreach_base : ∀ r (hr : r < (q + L.length - p) % L.length),
      (G.induce (cyclicArc L p q)).Reachable base
        ⟨L[(p + r) % L.length]'(Nat.mod_lt _ (by omega)),
          ⟨r, hr, Nat.mod_lt _ (by omega), rfl⟩⟩ := by
    intro r
    induction r with
    | zero =>
      intro hr
      have hsub : base = ⟨L[(p + 0) % L.length]'(Nat.mod_lt _ (by omega)),
          ⟨0, hr, Nat.mod_lt _ (by omega), rfl⟩⟩ := by
        apply Subtype.ext; dsimp [base]; congr 1; simp [Nat.mod_eq_of_lt hp]
      rw [hsub]
    | succ r ih =>
      intro hr
      have h1 := ih (by omega)
      have hstep : (G.induce (cyclicArc L p q)).Adj
          ⟨L[(p + r) % L.length]'(Nat.mod_lt _ (by omega)),
            ⟨r, by omega, Nat.mod_lt _ (by omega), rfl⟩⟩
          ⟨L[(p + (r + 1)) % L.length]'(Nat.mod_lt _ (by omega)),
            ⟨r + 1, hr, Nat.mod_lt _ (by omega), rfl⟩⟩ := by
        change G.Adj (L[(p + r) % L.length]'(Nat.mod_lt _ (by omega)))
          (L[(p + (r + 1)) % L.length]'(Nat.mod_lt _ (by omega)))
        have hadj := hcyc ⟨(p + r) % L.length, Nat.mod_lt _ (by omega)⟩
        have hEq : ((p + r) % L.length + 1) % L.length = (p + (r + 1)) % L.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        have hget : L[((p + r) % L.length + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
            L[(p + (r + 1)) % L.length]'(Nat.mod_lt _ (by omega)) := by congr 1
        rw [← hget]
        exact hadj
      exact h1.trans (Adj.reachable hstep)
  rw [connected_iff]
  refine ⟨fun u v ↦ ?_, ⟨base⟩⟩
  rcases u with ⟨u, ru, hru, hu, huEq⟩
  rcases v with ⟨v, rv, hrv, hv, hvEq⟩
  subst huEq; subst hvEq
  exact (hreach_base ru hru).symm.trans (hreach_base rv hrv)

private theorem mem_cyclicArc_iff_lt {V : Type*} {L : List V} (hnodup : L.Nodup)
    {p q i : ℕ} (hq : q < L.length) (hi : i < L.length) (hpq : p < q) :
    L[i]'hi ∈ cyclicArc L p q ↔ p ≤ i ∧ i < q := by
  have hd : (q + L.length - p) % L.length = q - p := by
    have : q + L.length - p = (q - p) + L.length := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  constructor
  · rintro ⟨r, hr, hpr, hEq⟩
    rw [hd] at hr
    have hidx : i = (p + r) % L.length := by
      have hfin : (⟨i, hi⟩ : Fin L.length) = ⟨(p + r) % L.length, hpr⟩ :=
        (List.nodup_iff_injective_getElem.mp hnodup) hEq
      exact congrArg Fin.val hfin
    rw [Nat.mod_eq_of_lt (by omega)] at hidx
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨i - p, by rw [hd]; omega, Nat.mod_lt _ (by omega), ?_⟩
    congr 1
    rw [show p + (i - p) = i by omega, Nat.mod_eq_of_lt hi]

private theorem mem_cyclicArc_iff_gt {V : Type*} {L : List V} (hnodup : L.Nodup)
    {p q i : ℕ} (hp : p < L.length) (hi : i < L.length) (hqp : q < p) :
    L[i]'hi ∈ cyclicArc L p q ↔ p ≤ i ∨ i < q := by
  have hd : (q + L.length - p) % L.length = q + L.length - p := Nat.mod_eq_of_lt (by omega)
  constructor
  · rintro ⟨r, hr, hpr, hEq⟩
    rw [hd] at hr
    have hidx : i = (p + r) % L.length := by
      have hfin : (⟨i, hi⟩ : Fin L.length) = ⟨(p + r) % L.length, hpr⟩ :=
        (List.nodup_iff_injective_getElem.mp hnodup) hEq
      exact congrArg Fin.val hfin
    by_cases hlt : p + r < L.length
    · rw [Nat.mod_eq_of_lt hlt] at hidx; left; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hidx; right; omega
  · rintro (h1 | h2)
    · refine ⟨i - p, by rw [hd]; omega, Nat.mod_lt _ (by omega), ?_⟩
      congr 1; rw [show p + (i - p) = i by omega, Nat.mod_eq_of_lt hi]
    · refine ⟨i + L.length - p, by rw [hd]; omega, Nat.mod_lt _ (by omega), ?_⟩
      congr 1
      rw [show p + (i + L.length - p) = i + L.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi]

/-- Three common neighbors of an edge `x ~ y` on a disjoint cycle `L` yield a $K_5$ minor. -/
theorem isMinor_completeGraph_fin5_of_cycle_three_common {V : Type*} {G : SimpleGraph V}
    {x y : V} (hxy : G.Adj x y) {L : List V} (hnodup : L.Nodup) (hdisj_xy : ∀ z ∈ L, z ≠ x ∧ z ≠ y)
    (hcyc : ∀ i : Fin L.length,
      G.Adj L[i] (L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2))))
    {p₀ p₁ p₂ : ℕ} (h01 : p₀ < p₁) (h12 : p₁ < p₂) (h2L : p₂ < L.length)
    (hx0 : G.Adj x (L[p₀]'(by omega))) (hy0 : G.Adj y (L[p₀]'(by omega)))
    (hx1 : G.Adj x (L[p₁]'(by omega))) (hy1 : G.Adj y (L[p₁]'(by omega)))
    (hx2 : G.Adj x (L[p₂]'h2L)) (hy2 : G.Adj y (L[p₂]'h2L)) :
    IsMinor (completeGraph (Fin 5)) G := by
  let R₀ := cyclicArc L p₀ p₁
  let R₁ := cyclicArc L p₁ p₂
  let R₂ := cyclicArc L p₂ p₀
  let B : Fin 5 → Set V := fun
    | 0 => {x}
    | 1 => {y}
    | 2 => R₀
    | 3 => R₁
    | 4 => R₂
  have hdisj_xy_arc : ∀ {p q : ℕ}, Disjoint ({x} : Set V) (cyclicArc L p q) ∧
      Disjoint ({y} : Set V) (cyclicArc L p q) := by
    intro p q
    constructor <;> rw [Set.disjoint_left] <;> rintro v rfl ⟨r, _, hpr, hEq⟩
    · exact (hdisj_xy _ (hEq ▸ List.getElem_mem hpr)).1 rfl
    · exact (hdisj_xy _ (hEq ▸ List.getElem_mem hpr)).2 rfl
  have hadj_arc : ∀ (p q r : ℕ) (hp : p < L.length) (hq : q < L.length) (hr : r < L.length)
      (hpq : p ≠ q) (hqr : q ≠ r),
      ∃ u ∈ cyclicArc L p q, ∃ v ∈ cyclicArc L q r, G.Adj u v := by
    intro p q r hp hq hr hpq hqr
    refine ⟨L[(q + L.length - 1) % L.length]'(Nat.mod_lt _ (by omega)),
      mem_cyclicArc_last hp hq hpq, L[q]'hq, mem_cyclicArc_start hq hr hqr, ?_⟩
    have hadj := hcyc ⟨(q + L.length - 1) % L.length, Nat.mod_lt _ (by omega)⟩
    have hEq : ((q + L.length - 1) % L.length + 1) % L.length = q := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show q + L.length - 1 + 1 = q + L.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hq]
    have hget : L[((q + L.length - 1) % L.length + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
        L[q]'hq := by congr 1
    rw [← hget]
    exact hadj
  have hR01 : Disjoint R₀ R₁ := by
    rw [Set.disjoint_left]
    rintro v ⟨r, hr, hpr, rfl⟩ hv1
    have h0 := (mem_cyclicArc_iff_lt hnodup (by omega) hpr h01).mp ⟨r, hr, hpr, rfl⟩
    have h1 := (mem_cyclicArc_iff_lt hnodup h2L hpr h12).mp hv1
    omega
  have hR02 : Disjoint R₀ R₂ := by
    rw [Set.disjoint_left]
    rintro v ⟨r, hr, hpr, rfl⟩ hv2
    have h0 := (mem_cyclicArc_iff_lt hnodup (by omega) hpr h01).mp ⟨r, hr, hpr, rfl⟩
    have h2 := (mem_cyclicArc_iff_gt hnodup h2L hpr (by omega)).mp hv2
    omega
  have hR12 : Disjoint R₁ R₂ := by
    rw [Set.disjoint_left]
    rintro v ⟨r, hr, hpr, rfl⟩ hv2
    have h1 := (mem_cyclicArc_iff_lt hnodup h2L hpr h12).mp ⟨r, hr, hpr, rfl⟩
    have h2 := (mem_cyclicArc_iff_gt hnodup h2L hpr (by omega)).mp hv2
    omega
  refine (isMinor_iff _ _).mpr ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i
    fin_cases i
    · exact Set.singleton_nonempty x
    · exact Set.singleton_nonempty y
    · exact ⟨_, mem_cyclicArc_start (by omega) (by omega) (by omega)⟩
    · exact ⟨_, mem_cyclicArc_start (by omega) h2L (by omega)⟩
    · exact ⟨_, mem_cyclicArc_start h2L (by omega) (by omega)⟩
  · intro i
    fin_cases i
    · exact (connected_iff _).mpr ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ by simp_all [B], ⟨⟨x, rfl⟩⟩⟩
    · exact (connected_iff _).mpr ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ by simp_all [B], ⟨⟨y, rfl⟩⟩⟩
    · exact connected_induce_cyclicArc hcyc (by omega) (by omega) (by omega)
    · exact connected_induce_cyclicArc hcyc (by omega) h2L (by omega)
    · exact connected_induce_cyclicArc hcyc h2L (by omega) (by omega)
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact Set.disjoint_singleton.mpr hxy.ne
      | exact Set.disjoint_singleton.mpr hxy.ne.symm
      | exact hdisj_xy_arc.1
      | exact hdisj_xy_arc.2
      | exact hdisj_xy_arc.1.symm
      | exact hdisj_xy_arc.2.symm
      | exact hR01
      | exact hR01.symm
      | exact hR02
      | exact hR02.symm
      | exact hR12
      | exact hR12.symm
  · intro i j hij
    have hadj01 := hadj_arc p₀ p₁ p₂ (by omega) (by omega) h2L (by omega) (by omega)
    have hadj12 := hadj_arc p₁ p₂ p₀ (by omega) h2L (by omega) (by omega) (by omega)
    have hadj20 := hadj_arc p₂ p₀ p₁ h2L (by omega) (by omega) (by omega) (by omega)
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact ⟨x, rfl, y, rfl, hxy⟩
      | exact ⟨y, rfl, x, rfl, hxy.symm⟩
      | exact ⟨x, rfl, _, mem_cyclicArc_start (by omega) (by omega) (by omega), hx0⟩
      | exact ⟨_, mem_cyclicArc_start (by omega) (by omega) (by omega), x, rfl, hx0.symm⟩
      | exact ⟨x, rfl, _, mem_cyclicArc_start (by omega) h2L (by omega), hx1⟩
      | exact ⟨_, mem_cyclicArc_start (by omega) h2L (by omega), x, rfl, hx1.symm⟩
      | exact ⟨x, rfl, _, mem_cyclicArc_start h2L (by omega) (by omega), hx2⟩
      | exact ⟨_, mem_cyclicArc_start h2L (by omega) (by omega), x, rfl, hx2.symm⟩
      | exact ⟨y, rfl, _, mem_cyclicArc_start (by omega) (by omega) (by omega), hy0⟩
      | exact ⟨_, mem_cyclicArc_start (by omega) (by omega) (by omega), y, rfl, hy0.symm⟩
      | exact ⟨y, rfl, _, mem_cyclicArc_start (by omega) h2L (by omega), hy1⟩
      | exact ⟨_, mem_cyclicArc_start (by omega) h2L (by omega), y, rfl, hy1.symm⟩
      | exact ⟨y, rfl, _, mem_cyclicArc_start h2L (by omega) (by omega), hy2⟩
      | exact ⟨_, mem_cyclicArc_start h2L (by omega) (by omega), y, rfl, hy2.symm⟩
      | exact hadj01
      | (obtain ⟨u, hu, v, hv, huv⟩ := hadj01; exact ⟨v, hv, u, hu, huv.symm⟩)
      | exact hadj12
      | (obtain ⟨u, hu, v, hv, huv⟩ := hadj12; exact ⟨v, hv, u, hu, huv.symm⟩)
      | exact hadj20
      | (obtain ⟨u, hu, v, hv, huv⟩ := hadj20; exact ⟨v, hv, u, hu, huv.symm⟩)

/-- Four alternating neighbors of an edge `x ~ y` on a disjoint cycle `L` yield a $K_{3,3}$
minor. -/
theorem isMinor_completeBipartiteGraph_fin3_of_cycle_four_alternating {V : Type*}
    {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y) {L : List V} (hnodup : L.Nodup)
    (hdisj_xy : ∀ z ∈ L, z ≠ x ∧ z ≠ y)
    (hcyc : ∀ i : Fin L.length,
      G.Adj L[i] (L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2))))
    {p₀ p₁ p₂ p₃ : ℕ} (h01 : p₀ < p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h3L : p₃ < L.length)
    (hx0 : G.Adj x (L[p₀]'(by omega))) (hy1 : G.Adj y (L[p₁]'(by omega)))
    (hx2 : G.Adj x (L[p₂]'(by omega))) (hy3 : G.Adj y (L[p₃]'h3L)) :
    IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
  let P₁ := cyclicArc L p₀ p₁
  let Q₁ := cyclicArc L p₁ p₂
  let P₂ := cyclicArc L p₂ p₃
  let Q₂ := cyclicArc L p₃ p₀
  let B : Fin 3 ⊕ Fin 3 → Set V := Sum.elim
    (fun | 0 => {x} | 1 => Q₁ | 2 => Q₂)
    (fun | 0 => {y} | 1 => P₁ | 2 => P₂)
  have hdisj_xy_arc : ∀ {p q : ℕ}, Disjoint ({x} : Set V) (cyclicArc L p q) ∧
      Disjoint ({y} : Set V) (cyclicArc L p q) := by
    intro p q
    constructor <;> rw [Set.disjoint_left] <;> rintro v rfl ⟨r, _, hpr, hEq⟩
    · exact (hdisj_xy _ (hEq ▸ List.getElem_mem hpr)).1 rfl
    · exact (hdisj_xy _ (hEq ▸ List.getElem_mem hpr)).2 rfl
  have hadj_arc : ∀ (p q r : ℕ) (hp : p < L.length) (hq : q < L.length) (hr : r < L.length)
      (hpq : p ≠ q) (hqr : q ≠ r),
      ∃ u ∈ cyclicArc L p q, ∃ v ∈ cyclicArc L q r, G.Adj u v := by
    intro p q r hp hq hr hpq hqr
    refine ⟨L[(q + L.length - 1) % L.length]'(Nat.mod_lt _ (by omega)),
      mem_cyclicArc_last hp hq hpq, L[q]'hq, mem_cyclicArc_start hq hr hqr, ?_⟩
    have hadj := hcyc ⟨(q + L.length - 1) % L.length, Nat.mod_lt _ (by omega)⟩
    have hEq : ((q + L.length - 1) % L.length + 1) % L.length = q := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show q + L.length - 1 + 1 = q + L.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hq]
    have hget : L[((q + L.length - 1) % L.length + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
        L[q]'hq := by congr 1
    rw [← hget]
    exact hadj
  have hP1Q1 : Disjoint P₁ Q₁ := by
    rw [Set.disjoint_left]; rintro v ⟨r, hr, hpr, rfl⟩ hv
    have := (mem_cyclicArc_iff_lt hnodup (by omega) hpr h01).mp ⟨r, hr, hpr, rfl⟩
    have := (mem_cyclicArc_iff_lt hnodup (by omega) hpr h12).mp hv; omega
  have hP1P2 : Disjoint P₁ P₂ := by
    rw [Set.disjoint_left]; rintro v ⟨r, hr, hpr, rfl⟩ hv
    have := (mem_cyclicArc_iff_lt hnodup (by omega) hpr h01).mp ⟨r, hr, hpr, rfl⟩
    have := (mem_cyclicArc_iff_lt hnodup h3L hpr h23).mp hv; omega
  have hP1Q2 : Disjoint P₁ Q₂ := by
    rw [Set.disjoint_left]; rintro v ⟨r, hr, hpr, rfl⟩ hv
    have := (mem_cyclicArc_iff_lt hnodup (by omega) hpr h01).mp ⟨r, hr, hpr, rfl⟩
    have := (mem_cyclicArc_iff_gt hnodup h3L hpr (by omega)).mp hv; omega
  have hQ1P2 : Disjoint Q₁ P₂ := by
    rw [Set.disjoint_left]; rintro v ⟨r, hr, hpr, rfl⟩ hv
    have := (mem_cyclicArc_iff_lt hnodup (by omega) hpr h12).mp ⟨r, hr, hpr, rfl⟩
    have := (mem_cyclicArc_iff_lt hnodup h3L hpr h23).mp hv; omega
  have hQ1Q2 : Disjoint Q₁ Q₂ := by
    rw [Set.disjoint_left]; rintro v ⟨r, hr, hpr, rfl⟩ hv
    have := (mem_cyclicArc_iff_lt hnodup (by omega) hpr h12).mp ⟨r, hr, hpr, rfl⟩
    have := (mem_cyclicArc_iff_gt hnodup h3L hpr (by omega)).mp hv; omega
  have hP2Q2 : Disjoint P₂ Q₂ := by
    rw [Set.disjoint_left]; rintro v ⟨r, hr, hpr, rfl⟩ hv
    have := (mem_cyclicArc_iff_lt hnodup h3L hpr h23).mp ⟨r, hr, hpr, rfl⟩
    have := (mem_cyclicArc_iff_gt hnodup h3L hpr (by omega)).mp hv; omega
  refine (isMinor_iff _ _).mpr ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro (i | i) <;> fin_cases i
    · exact Set.singleton_nonempty x
    · exact ⟨_, mem_cyclicArc_start (by omega) (by omega) (by omega)⟩
    · exact ⟨_, mem_cyclicArc_start h3L (by omega) (by omega)⟩
    · exact Set.singleton_nonempty y
    · exact ⟨_, mem_cyclicArc_start (by omega) (by omega) (by omega)⟩
    · exact ⟨_, mem_cyclicArc_start (by omega) h3L (by omega)⟩
  · rintro (i | i) <;> fin_cases i
    · exact (connected_iff _).mpr ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ by simp_all [B], ⟨⟨x, rfl⟩⟩⟩
    · exact connected_induce_cyclicArc hcyc (by omega) (by omega) (by omega)
    · exact connected_induce_cyclicArc hcyc h3L (by omega) (by omega)
    · exact (connected_iff _).mpr ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ by simp_all [B], ⟨⟨y, rfl⟩⟩⟩
    · exact connected_induce_cyclicArc hcyc (by omega) (by omega) (by omega)
    · exact connected_induce_cyclicArc hcyc (by omega) h3L (by omega)
  · rintro (i | i) (j | j) hij <;> fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact Set.disjoint_singleton.mpr hxy.ne
      | exact Set.disjoint_singleton.mpr hxy.ne.symm
      | exact hdisj_xy_arc.1 | exact hdisj_xy_arc.2
      | exact hdisj_xy_arc.1.symm | exact hdisj_xy_arc.2.symm
      | exact hP1Q1 | exact hP1Q1.symm | exact hP1P2 | exact hP1P2.symm
      | exact hP1Q2 | exact hP1Q2.symm | exact hQ1P2 | exact hQ1P2.symm
      | exact hQ1Q2 | exact hQ1Q2.symm | exact hP2Q2 | exact hP2Q2.symm
  · have hP1Q1_a := hadj_arc p₀ p₁ p₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    have hQ1P2_a := hadj_arc p₁ p₂ p₃ (by omega) (by omega) h3L (by omega) (by omega)
    have hP2Q2_a := hadj_arc p₂ p₃ p₀ (by omega) h3L (by omega) (by omega) (by omega)
    have hQ2P1_a := hadj_arc p₃ p₀ p₁ h3L (by omega) (by omega) (by omega) (by omega)
    rintro (i | i) (j | j) hadj
    · simp at hadj
    · fin_cases i <;> fin_cases j
      · exact ⟨x, rfl, y, rfl, hxy⟩
      · exact ⟨x, rfl, _, mem_cyclicArc_start (by omega) (by omega) (by omega), hx0⟩
      · exact ⟨x, rfl, _, mem_cyclicArc_start (by omega) h3L (by omega), hx2⟩
      · exact ⟨_, mem_cyclicArc_start (by omega) (by omega) (by omega), y, rfl, hy1.symm⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hP1Q1_a; exact ⟨v, hv, u, hu, huv.symm⟩
      · exact hQ1P2_a
      · exact ⟨_, mem_cyclicArc_start h3L (by omega) (by omega), y, rfl, hy3.symm⟩
      · exact hQ2P1_a
      · obtain ⟨u, hu, v, hv, huv⟩ := hP2Q2_a; exact ⟨v, hv, u, hu, huv.symm⟩
    · fin_cases i <;> fin_cases j
      · exact ⟨y, rfl, x, rfl, hxy.symm⟩
      · exact ⟨y, rfl, _, mem_cyclicArc_start (by omega) (by omega) (by omega), hy1⟩
      · exact ⟨y, rfl, _, mem_cyclicArc_start h3L (by omega) (by omega), hy3⟩
      · exact ⟨_, mem_cyclicArc_start (by omega) (by omega) (by omega), x, rfl, hx0.symm⟩
      · exact hP1Q1_a
      · obtain ⟨u, hu, v, hv, huv⟩ := hQ2P1_a; exact ⟨v, hv, u, hu, huv.symm⟩
      · exact ⟨_, mem_cyclicArc_start (by omega) h3L (by omega), x, rfl, hx2.symm⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hQ1P2_a; exact ⟨v, hv, u, hu, huv.symm⟩
      · exact hP2Q2_a
    · simp at hadj

end CycleMinors

end SimpleGraph
