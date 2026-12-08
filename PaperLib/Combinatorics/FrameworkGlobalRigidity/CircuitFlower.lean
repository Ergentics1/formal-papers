module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.CircuitCleavage

/-!
# Two-Separation Cleavage, Circuit-Admissibility, and the Three-Way Flower Lemma

Pure-formalization under standard Lean axioms of the cleavage and flower machinery for planar
$\mathcal{R}_2$-circuits
(Berg–Jordán 2003, Lemmas 2.5 and 3.1):
* `exists_isTwoSep_of_not_isVertexConnected_three` and
  `PaperLib.FrameworkGlobalRigidity.IsTwoSep.not_isVertexConnected_three`,
* `SimpleGraph.IsPlanarCircuit.cleave_twoSep`: cleaving a planar circuit across a $2$-separation,
* `SimpleGraph.IsPlanarCircuit.isCircuitAdmAt_iff_no_critical`: critical-set characterization of
  circuit-admissible reductions,
* `SimpleGraph.ThreeWayFlower` and `SimpleGraph.IsPlanarCircuit.exists_threeWayFlower`: the
  $3$-way flower decomposition around a non-circuit-admissible degree-$3$ vertex.
-/

@[expose] public section

namespace PaperLib.FrameworkGlobalRigidity

section TwoSepHelpers

variable {V : Type*}

/-- Symmetry of a $2$-separation. -/
theorem IsTwoSep.symm [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A B : Finset V} {p q : V}
    (h : IsTwoSep G A B p q) : IsTwoSep G B A p q :=
  ⟨Finset.union_comm B A ▸ h.1, Finset.inter_comm B A ▸ h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.1,
    fun u huB huA v hvA hvB hadj ↦ h.2.2.2.2.2 v hvA hvB u huB huA hadj.symm⟩

/-- A graph with a $2$-separation is not $3$-vertex-connected. -/
theorem IsTwoSep.not_isVertexConnected_three [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} {p q : V} (h : IsTwoSep G A B p q) : ¬ G.IsVertexConnected 3 := by
  intro hconn
  rw [SimpleGraph.isVertexConnected_iff] at hconn
  let s : Finset V := {p, q}
  have hs_lt : (s : Set V).encard < 3 := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    have hcard : s.card = 2 := Finset.card_pair h.2.2.1
    rw [hcard]; norm_num
  have hpre := hconn.2 hs_lt
  have hA_sdiff : (A \ B).Nonempty := by
    have hcard : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
    have hinter : (A ∩ B).card = 2 := by rw [h.2.1, Finset.card_pair h.2.2.1]
    exact Finset.card_pos.mp (by have := h.2.2.2.1; omega)
  have hB_sdiff : (B \ A).Nonempty := by
    have hcard : (B \ A).card + (B ∩ A).card = B.card := Finset.card_sdiff_add_card_inter B A
    have hinter : (B ∩ A).card = 2 := by rw [Finset.inter_comm, h.2.1, Finset.card_pair h.2.2.1]
    exact Finset.card_pos.mp (by have := h.2.2.2.2.1; omega)
  obtain ⟨a, ha⟩ := hA_sdiff
  obtain ⟨b, hb⟩ := hB_sdiff
  have haA : a ∈ A := (Finset.mem_sdiff.mp ha).1
  have haB : a ∉ B := (Finset.mem_sdiff.mp ha).2
  have hbB : b ∈ B := (Finset.mem_sdiff.mp hb).1
  have hbA : b ∉ A := (Finset.mem_sdiff.mp hb).2
  have ha_ns : a ∉ (s : Set V) := fun hs ↦ by
    have : a ∈ A ∩ B := h.2.1.symm ▸ Finset.mem_coe.mp hs
    exact haB (Finset.mem_inter.mp this).2
  have hb_ns : b ∉ (s : Set V) := fun hs ↦ by
    have : b ∈ A ∩ B := h.2.1.symm ▸ Finset.mem_coe.mp hs
    exact hbA (Finset.mem_inter.mp this).1
  obtain ⟨w⟩ := hpre ⟨a, ha_ns⟩ ⟨b, hb_ns⟩
  have hstay : ∀ {u v : ↑(s : Set V)ᶜ},
      (G.induce (s : Set V)ᶜ).Walk u v → u.1 ∈ A → v.1 ∈ A := by
    intro u v walk
    induction walk with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hxA
      apply ih
      have hxB : x.1 ∉ B := fun hxB ↦
        x.2 (Finset.mem_coe.mpr (by
          change x.1 ∈ ({p, q} : Finset V)
          rw [← h.2.1]; exact Finset.mem_inter.mpr ⟨hxA, hxB⟩))
      by_contra hyA
      have hyB : y.1 ∈ B := by
        rcases Finset.mem_union.mp (h.1.symm ▸ Finset.mem_univ y.1) with hyA' | hyB'
        · exact (hyA hyA').elim
        · exact hyB'
      exact h.2.2.2.2.2 x.1 hxA hxB y.1 hyB hyA hxy
  exact hbA (hstay w haA)

end TwoSepHelpers

end PaperLib.FrameworkGlobalRigidity

namespace SimpleGraph

open PaperLib.FrameworkGlobalRigidity (IsTwoSep)

variable {V : Type*}

private lemma card_coe_set_finset (A : Finset V) :
    Fintype.card ↥(A : Set V) = A.card :=
  Fintype.card_of_subtype A fun _ ↦ Finset.mem_coe

/-! ### 1. Two-Separations and Induced Subgraph Helpers -/

section TwoSepHelpers

/-- A $2$-connected graph on at least $4$ vertices that is not $3$-connected has a $2$-sep. -/
theorem exists_isTwoSep_of_not_isVertexConnected_three [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h4 : 4 ≤ Fintype.card V) (h2 : G.IsVertexConnected 2)
    (h3 : ¬ G.IsVertexConnected 3) :
    ∃ A B : Finset V, ∃ p q : V, IsTwoSep G A B p q := by
  classical
  rw [SimpleGraph.isVertexConnected_iff] at h2 h3
  have hcard4 : (3 : ℕ∞) + 1 ≤ ENat.card V := by
    rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast h4
  have hnot : ¬ ∀ ⦃s : Set V⦄, s.encard < 3 → (G.induce sᶜ).Preconnected := fun hall ↦
    h3 ⟨hcard4, hall⟩
  push Not at hnot
  obtain ⟨s, hs_lt, hnotpre⟩ := hnot
  lift s to Finset V using s.toFinite
  rw [Set.encard_coe_eq_coe_finsetCard] at hs_lt
  have hs_lt3 : s.card < 3 := by exact_mod_cast hs_lt
  have hs_ge2 : 2 ≤ s.card := by
    by_contra hlt
    have hs2 : (s : Set V).encard < 2 := by
      rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast (by omega : s.card < 2)
    exact hnotpre (h2.2 hs2)
  have hs_eq2 : s.card = 2 := by omega
  obtain ⟨p, q, hpq, hs_pair⟩ := Finset.card_eq_two.mp hs_eq2
  have hnot' : ¬ ∀ u v : ↑(s : Set V)ᶜ, (G.induce (s : Set V)ᶜ).Reachable u v := hnotpre
  push Not at hnot'
  obtain ⟨u₀, v₀, huv⟩ := hnot'
  let B₀ : Finset V := Finset.univ.filter fun x ↦
    ∃ hx : x ∉ s, (G.induce (s : Set V)ᶜ).Reachable v₀ ⟨x, hx⟩
  let A₀ : Finset V := (s ∪ B₀)ᶜ
  have huA : u₀.1 ∈ A₀ := by
    simp only [A₀, B₀, Finset.mem_compl, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rintro (h1 | ⟨_, hr⟩)
    · exact u₀.2 h1
    · exact huv hr.symm
  have hvB : v₀.1 ∈ B₀ := by
    simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨v₀.2, .rfl⟩
  have hdisj_AB : Disjoint A₀ B₀ := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    exact (Finset.mem_compl.mp hxA) (Finset.mem_union_right _ hxB)
  have hdisj_sA : Disjoint s A₀ := by
    rw [Finset.disjoint_left]; intro x hxs hxA
    exact (Finset.mem_compl.mp hxA) (Finset.mem_union_left _ hxs)
  have hdisj_sB : Disjoint s B₀ := by
    rw [Finset.disjoint_left]; intro x hxs hxB
    exact (Finset.mem_filter.mp hxB).2.1 hxs
  refine ⟨A₀ ∪ s, B₀ ∪ s, p, q, ?_, ?_, hpq, ?_, ?_, ?_⟩
  · ext x; simp only [A₀, Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]; tauto
  · rw [← hs_pair]
    ext x; simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hxA | hxs, hxB | hxs'⟩
      · exact (Finset.disjoint_left.mp hdisj_AB hxA hxB).elim
      · exact hxs'
      · exact hxs
      · exact hxs
    · intro hxs; exact ⟨Or.inr hxs, Or.inr hxs⟩
  · rw [Finset.card_union_of_disjoint hdisj_sA.symm, hs_eq2]
    have := Finset.Nonempty.card_pos ⟨u₀.1, huA⟩; omega
  · rw [Finset.card_union_of_disjoint hdisj_sB.symm, hs_eq2]
    have := Finset.Nonempty.card_pos ⟨v₀.1, hvB⟩; omega
  · intro a ha haB b hb hbA hadj
    have haA₀ : a ∈ A₀ := by
      rcases Finset.mem_union.mp ha with h | h
      · exact h
      · exact (haB (Finset.mem_union_right _ h)).elim
    have hbB₀ : b ∈ B₀ := by
      rcases Finset.mem_union.mp hb with h | h
      · exact h
      · exact (hbA (Finset.mem_union_right _ h)).elim
    obtain ⟨_, hrb⟩ := (Finset.mem_filter.mp hbB₀).2
    have ha_ns : a ∉ s := Finset.disjoint_right.mp hdisj_sA haA₀
    have hra : (G.induce (s : Set V)ᶜ).Reachable v₀ ⟨a, ha_ns⟩ :=
      hrb.trans (SimpleGraph.Adj.reachable hadj.symm)
    exact (Finset.mem_compl.mp haA₀) (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_ns, hra⟩))

/-- Edge cardinality of an induced subgraph of an induced subgraph on a `Finset`. -/
theorem natCard_edgeSet_induce_induce (G : SimpleGraph V) (A : Finset V)
    (S' : Finset ↥(A : Set V)) :
    Nat.card ((G.induce (A : Set V)).induce (S' : Set ↥(A : Set V))).edgeSet =
      Nat.card (G.induce
        ((S'.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V)).edgeSet := by
  let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
  let e : (G.induce (A : Set V)).induce (S' : Set ↥(A : Set V)) ≃g G.induce (S : Set V) :=
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)⟩
      invFun := fun y ↦
        have hy : ∃ a ∈ S', a.1 = y.1 := Finset.mem_map.mp (Finset.mem_coe.mp y.2)
        have hyA : y.1 ∈ (A : Set V) := by obtain ⟨a, _, ha⟩ := hy; exact ha ▸ a.2
        ⟨⟨y.1, hyA⟩, Finset.mem_coe.mpr (by
          obtain ⟨a, ha, haeq⟩ := hy
          have heq : (⟨y.1, hyA⟩ : ↥(A : Set V)) = a := Subtype.ext haeq.symm
          exact heq ▸ ha)⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  exact Nat.card_congr e.mapEdgeSet

/-- Every non-complete planar circuit has at least $5$ vertices. -/
theorem IsPlanarCircuit.five_le_card_of_not_adj [Fintype V] {G : SimpleGraph V}
    (hG : G.IsPlanarCircuit) {x y : V} (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    5 ≤ Fintype.card V := by
  by_contra hlt
  have h4 : Fintype.card V = 4 := by have := hG.1; omega
  have htop : G = ⊤ := (isPlanarCircuit_iff_eq_top_of_card_eq_four h4).mp hG
  exact hnadj (htop.symm ▸ hxy)

/-- Unpack the three distinct neighbors of a degree-$3$ vertex. -/
theorem exists_three_neighbors_of_degree_eq_three [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} (hdeg : G.degree v = 3) :
    ∃ x₁ x₂ x₃ : V, x₁ ≠ x₂ ∧ x₂ ≠ x₃ ∧ x₃ ≠ x₁ ∧ G.neighborFinset v = {x₁, x₂, x₃} := by
  have hcard : (G.neighborFinset v).card = 3 := by rwa [G.card_neighborFinset_eq_degree]
  obtain ⟨x₁, x₂, x₃, h12, h13, h23, heq⟩ := Finset.card_eq_three.mp hcard
  exact ⟨x₁, x₂, x₃, h12, h23, h13.symm, heq⟩

end TwoSepHelpers

/-! ### 2. Cleavage Across a 2-Separation (Berg–Jordán Lemma 2.5) -/

section CleaveTwoSep

variable [Fintype V] [DecidableEq V]

private lemma cleave_side_isPlanarCircuit {G : SimpleGraph V}
    (hG : G.IsPlanarCircuit) {A B : Finset V} {p q : V} (hsep : IsTwoSep G A B p q)
    (hnadj : ¬ G.Adj p q) (hA4 : 4 ≤ A.card) (hAcrit : G.IsCritical A) (hBcrit : G.IsCritical B) :
    ((G.addEdge p q).induce (A : Set V)).IsPlanarCircuit := by
  classical
  have hG' := (isPlanarCircuit_iff_edgeFinsetOn G).mp hG
  have hA' := (isCritical_iff_edgeFinsetOn G A).mp hAcrit
  have hB' := (isCritical_iff_edgeFinsetOn G B).mp hBcrit
  have hpA : p ∈ A := (Finset.mem_inter.mp (hsep.2.1.symm ▸ Finset.mem_insert_self p {q})).1
  have hqA : q ∈ A := (Finset.mem_inter.mp
    (hsep.2.1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1
  have hpB : p ∈ B := (Finset.mem_inter.mp (hsep.2.1.symm ▸ Finset.mem_insert_self p {q})).2
  have hqB : q ∈ B := (Finset.mem_inter.mp
    (hsep.2.1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).2
  refine ⟨by rw [card_coe_set_finset]; exact hA4, ?_, ?_⟩
  · rw [← card_edgeFinsetOn_eq_natCard_induce,
      card_edgeFinsetOn_addEdge_of_mem G hsep.2.2.1 hnadj hpA hqA, hA'.2.2, card_coe_set_finset]
    omega
  · intro S' hS'_ne hS'2
    let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hSA : S ⊆ A := fun x hx ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx; exact a.2
    have hScard : S.card = S'.card := Finset.card_map _
    have hSneA : S ≠ A := fun h ↦ hS'_ne <| by
      ext a
      simp only [Finset.mem_univ, iff_true]
      have haS : a.1 ∈ S := h.symm ▸ Finset.mem_coe.mp a.2
      obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp haS
      dsimp only [Function.Embedding.coeFn_mk] at hba
      exact Subtype.ext hba ▸ hb
    have hSneU : S ≠ Finset.univ := fun h ↦ hA'.1 <|
      Finset.eq_univ_iff_forall.mpr fun x ↦ hSA (h.symm ▸ Finset.mem_univ x)
    rw [natCard_edgeSet_induce_induce, ← card_edgeFinsetOn_eq_natCard_induce]
    by_cases hpqS : p ∈ S ∧ q ∈ S
    · rw [card_edgeFinsetOn_addEdge_of_mem G hsep.2.2.1 hnadj hpqS.1 hpqS.2]
      have hSB_inter : S ∩ B = {p, q} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hxS, hxB⟩
          have hxAB : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨hSA hxS, hxB⟩
          rw [hsep.2.1] at hxAB
          exact Finset.mem_insert.mp hxAB |> Or.imp id Finset.mem_singleton.mp
        · rintro (rfl | rfl)
          · exact ⟨hpqS.1, hpB⟩
          · exact ⟨hpqS.2, hqB⟩
      have hSB_ne : S ∪ B ≠ Finset.univ := fun h ↦ hSneA <| by
        refine Finset.Subset.antisymm hSA fun x hxA ↦ ?_
        rcases Finset.mem_union.mp (h.symm ▸ Finset.mem_univ x) with hxS | hxB
        · exact hxS
        · have hxAB : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨hxA, hxB⟩
          rw [hsep.2.1] at hxAB
          rcases Finset.mem_insert.mp hxAB with rfl | hx
          · exact hpqS.1
          · rw [Finset.mem_singleton.mp hx]; exact hpqS.2
      have hsub := G.card_edgeFinsetOn_union_add_inter S B
      have hpq0 : (G.edgeFinsetOn {p, q}).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        induction e using Sym2.inductionOn with
        | _ u v =>
          obtain ⟨huv, hu, hv⟩ := edgeFinsetOn_mk_mem.mp he
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact huv.ne rfl
          · exact hnadj huv
          · exact hnadj huv.symm
          · exact huv.ne rfl
      have hcross0 : (G.crossEdgeFinset (S \ B) (B \ S)).card = 0 := by
        rw [Finset.card_eq_zero, crossEdgeFinset_eq_empty_iff]
        intro u hu v hv
        have huA : u ∈ A := hSA (Finset.mem_sdiff.mp hu).1
        have huB : u ∉ B := (Finset.mem_sdiff.mp hu).2
        have hvB : v ∈ B := (Finset.mem_sdiff.mp hv).1
        have hvA : v ∉ A := fun hvA ↦ by
          have hvAB : v ∈ A ∩ B := Finset.mem_inter.mpr ⟨hvA, hvB⟩
          rw [hsep.2.1] at hvAB
          rcases Finset.mem_insert.mp hvAB with rfl | hv'
          · exact (Finset.mem_sdiff.mp hv).2 hpqS.1
          · exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_singleton.mp hv' ▸ hpqS.2)
        exact hsep.2.2.2.2.2 u huA huB v hvB hvA
      rw [hSB_inter, hpq0, hcross0, hB'.2.2, add_zero, add_zero] at hsub
      have hcard_SB : (S ∪ B).card + 2 = S.card + B.card := by
        have := Finset.card_union_add_card_inter S B
        rw [hSB_inter, Finset.card_pair hsep.2.2.1] at this; exact this
      have hSB_le := hG'.2.2 (S ∪ B) hSB_ne (by have := hB'.2.1; omega)
      omega
    · rw [edgeFinsetOn_addEdge_of_not_mem G hpqS]
      have := hG'.2.2 S hSneU (by omega)
      omega

/-- Berg–Jordán Lemma 2.5 (Cleavage across a $2$-separation): if `(A, B, p, q)` is a $2$-separation
of a planar circuit `G`, then `p` and `q` are non-adjacent, `|A|, |B| ≥ 4`, `A` and `B` are
critical in `G`, and both `(G + pq)[A]` and `(G + pq)[B]` are planar circuits. -/
theorem IsPlanarCircuit.cleave_twoSep {G : SimpleGraph V} (hG : G.IsPlanarCircuit)
    {A B : Finset V} {p q : V} (hsep : IsTwoSep G A B p q) :
    ¬ G.Adj p q ∧ 4 ≤ A.card ∧ 4 ≤ B.card ∧ G.IsCritical A ∧ G.IsCritical B ∧
      ((G.addEdge p q).induce (A : Set V)).IsPlanarCircuit ∧
      ((G.addEdge p q).induce (B : Set V)).IsPlanarCircuit := by
  classical
  have hG' := (isPlanarCircuit_iff_edgeFinsetOn G).mp hG
  have hA3 : 3 ≤ A.card := hsep.2.2.2.1
  have hB3 : 3 ≤ B.card := hsep.2.2.2.2.1
  have hcard_sum : Fintype.card V + 2 = A.card + B.card := by
    have := Finset.card_union_add_card_inter A B
    rw [hsep.1, hsep.2.1, Finset.card_univ, Finset.card_pair hsep.2.2.1] at this
    omega
  have hAne : A ≠ Finset.univ := fun h ↦ by
    have : A.card = Fintype.card V := by rw [h, Finset.card_univ]
    omega
  have hBne : B ≠ Finset.univ := fun h ↦ by
    have : B.card = Fintype.card V := by rw [h, Finset.card_univ]
    omega
  have hAle := hG'.2.2 A hAne (by omega)
  have hBle := hG'.2.2 B hBne (by omega)
  have hsub := G.card_edgeFinsetOn_union_add_inter A B
  have hcross0 : (G.crossEdgeFinset (A \ B) (B \ A)).card = 0 := by
    rw [Finset.card_eq_zero, crossEdgeFinset_eq_empty_iff]
    intro u hu v hv
    exact hsep.2.2.2.2.2 u (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hu).2
      v (Finset.mem_sdiff.mp hv).1 (Finset.mem_sdiff.mp hv).2
  rw [hsep.1, G.edgeFinsetOn_univ, hG'.2.1, hsep.2.1, hcross0, add_zero] at hsub
  have hpq0 : (G.edgeFinsetOn {p, q}).card = 0 := by omega
  have hnadj : ¬ G.Adj p q := fun hadj ↦ by
    have hmem : s(p, q) ∈ G.edgeFinsetOn {p, q} :=
      edgeFinsetOn_mk_mem.mpr ⟨hadj, Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    have := Finset.card_pos.mpr ⟨s(p, q), hmem⟩; omega
  have hAcrit : G.IsCritical A :=
    (isCritical_iff_edgeFinsetOn G A).mpr ⟨hAne, by omega, by omega⟩
  have hBcrit : G.IsCritical B :=
    (isCritical_iff_edgeFinsetOn G B).mpr ⟨hBne, by omega, by omega⟩
  have hcard4 : ∀ X : Finset V, 3 ≤ X.card → p ∈ X → q ∈ X →
      (G.edgeFinsetOn X).card = 2 * X.card - 3 → 4 ≤ X.card := by
    intro X hX3 hpX hqX hXeq
    by_contra hlt
    have hX3eq : X.card = 3 := by omega
    have hsubX : G.edgeFinsetOn X ⊆ ((⊤ : SimpleGraph V).edgeFinsetOn X).erase s(p, q) := by
      intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨huv, hu, hv⟩ := edgeFinsetOn_mk_mem.mp he
        refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_,
          edgeFinsetOn_mk_mem.mpr ⟨huv.ne, hu, hv⟩⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnadj huv
        · exact hnadj huv.symm
    have hmem_top : s(p, q) ∈ (⊤ : SimpleGraph V).edgeFinsetOn X :=
      edgeFinsetOn_mk_mem.mpr ⟨hsep.2.2.1, hpX, hqX⟩
    have htop_card : ((⊤ : SimpleGraph V).edgeFinsetOn X).card ≤ 3 := by
      rw [card_edgeFinsetOn_eq_natCard_induce, Nat.card_eq_fintype_card, card_edgeSet]
      have := ((⊤ : SimpleGraph V).induce (X : Set V)).card_edgeFinset_le_card_choose_two
      rw [card_coe_set_finset, hX3eq] at this
      exact this.trans (by decide)
    have hle := Finset.card_le_card hsubX
    rw [Finset.card_erase_of_mem hmem_top] at hle
    omega
  have hpA : p ∈ A := (Finset.mem_inter.mp (hsep.2.1.symm ▸ Finset.mem_insert_self p {q})).1
  have hqA : q ∈ A := (Finset.mem_inter.mp
    (hsep.2.1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1
  have hpB : p ∈ B := (Finset.mem_inter.mp (hsep.2.1.symm ▸ Finset.mem_insert_self p {q})).2
  have hqB : q ∈ B := (Finset.mem_inter.mp
    (hsep.2.1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).2
  have hA4 : 4 ≤ A.card :=
    hcard4 A hA3 hpA hqA ((isCritical_iff_edgeFinsetOn G A).mp hAcrit).2.2
  have hB4 : 4 ≤ B.card :=
    hcard4 B hB3 hpB hqB ((isCritical_iff_edgeFinsetOn G B).mp hBcrit).2.2
  exact ⟨hnadj, hA4, hB4, hAcrit, hBcrit,
    cleave_side_isPlanarCircuit hG hsep hnadj hA4 hAcrit hBcrit,
    cleave_side_isPlanarCircuit hG hsep.symm hnadj hB4 hBcrit hAcrit⟩

end CleaveTwoSep

/-! ### 3. Critical-Set Characterization of Circuit-Admissibility -/

section CircuitAdmChar

variable [Fintype V] [DecidableEq V]

/-- A critical set `X ≠ {v}ᶜ` not containing `v` cannot contain all neighbors of `v`. -/
theorem IsPlanarCircuit.not_isCritical_of_nbrs_subset {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) {X : Finset V} (hX : G.IsCritical X) {v : V}
    (hv : v ∉ X) (hXne : X ≠ ({v} : Finset V)ᶜ) (hsub : G.neighborFinset v ⊆ X) : False := by
  have hG' := (isPlanarCircuit_iff_edgeFinsetOn G).mp hG
  have hX' := (isCritical_iff_edgeFinsetOn G X).mp hX
  have hdisj : Disjoint ({v} : Finset V) X := Finset.disjoint_singleton_left.mpr hv
  have hcnt := G.card_edgeFinsetOn_union_of_disjoint hdisj
  have hv0 : (G.edgeFinsetOn {v}).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨hab, ha, hb⟩ := edgeFinsetOn_mk_mem.mp he
      rw [Finset.mem_singleton] at ha hb; exact hab.ne (ha.trans hb.symm)
  rw [Finset.singleton_union, hv0, zero_add, hX'.2.2,
    G.card_crossEdgeFinset_singleton hv, Finset.inter_eq_left.mpr hsub,
    G.card_neighborFinset_eq_degree] at hcnt
  have hdeg3 : 3 ≤ G.degree v := hG.three_le_degree v
  have hins_ne : insert v X ≠ Finset.univ := fun h ↦ hXne <| by
    ext u
    simp only [Finset.mem_compl, Finset.mem_singleton]
    constructor
    · intro hu huv; exact hv (huv ▸ hu)
    · intro huv
      rcases Finset.mem_insert.mp (h.symm ▸ Finset.mem_univ u) with rfl | huX
      · exact (huv rfl).elim
      · exact huX
  have hcard : (insert v X).card = X.card + 1 := Finset.card_insert_of_notMem hv
  have hle := hG'.2.2 (insert v X) hins_ne (by omega)
  omega

/-- Critical-set characterization of circuit-admissibility at `(v, x, y)`. -/
theorem IsPlanarCircuit.isCircuitAdmAt_iff_no_critical {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) {v x y : V} (hdeg : G.degree v = 3)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    G.IsCircuitAdmAt v x y ↔
      ∀ X : Finset V, G.IsCritical X → v ∉ X → X ≠ ({v} : Finset V)ᶜ → ¬ (x ∈ X ∧ y ∈ X) := by
  classical
  have hG' := (isPlanarCircuit_iff_edgeFinsetOn G).mp hG
  have h5 : 5 ≤ Fintype.card V := hG.five_le_card_of_not_adj hxy hnadj
  let U : Finset V := ({v} : Finset V)ᶜ
  have hUcrit : G.IsCritical U := hG.isCritical_compl_singleton.mpr hdeg
  have hU' := (isCritical_iff_edgeFinsetOn G U).mp hUcrit
  have hUcard : U.card = Fintype.card V - 1 := by
    rw [Finset.card_compl, Finset.card_singleton]
  have hxU : x ∈ U := by simpa [U] using hvx.ne'
  have hyU : y ∈ U := by simpa [U] using hvy.ne'
  let eU : G.oneReduce v x y ≃g (G.addEdge x y).induce (U : Set V) :=
    { toFun := fun a ↦ ⟨a.1, Finset.mem_coe.mpr (by simpa [U] using a.2)⟩
      invFun := fun a ↦ ⟨a.1, fun heq ↦
        (Finset.mem_compl.mp (Finset.mem_coe.mp a.2)) (Finset.mem_singleton.mpr heq)⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  have hcard_red : Fintype.card {u : V // u ≠ v} = U.card := by
    rw [Fintype.card_congr eU.toEquiv, card_coe_set_finset]
  have hE_red : Nat.card (G.oneReduce v x y).edgeSet = 2 * U.card - 2 := by
    rw [Nat.card_congr eU.mapEdgeSet, ← card_edgeFinsetOn_eq_natCard_induce,
      card_edgeFinsetOn_addEdge_of_mem G hxy hnadj hxU hyU, hU'.2.2]
    omega
  constructor
  · intro hadm X hX hvX hXne hxyX
    have hred := hadm.2.2.2.2.2
    let S' : Finset {u : V // u ≠ v} := Finset.univ.filter fun a ↦ a.1 ∈ X
    have hmap : S'.map ⟨Subtype.val, Subtype.val_injective⟩ = X := by
      ext u
      simp only [S', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hu; exact ⟨⟨u, fun h ↦ hvX (h ▸ hu)⟩, hu, rfl⟩
    have hS'card : S'.card = X.card := by rw [← Finset.card_map, hmap]
    have hS'ne : S' ≠ Finset.univ := fun h ↦ hXne <| by
      ext u
      simp only [Finset.mem_compl, Finset.mem_singleton]
      constructor
      · intro hu huv; exact hvX (huv ▸ hu)
      · intro huv
        have hmem : (⟨u, huv⟩ : {a : V // a ≠ v}) ∈ S' := h.symm ▸ Finset.mem_univ _
        exact (Finset.mem_filter.mp hmem).2
    have hle := hred.2.2 S' hS'ne (by have := hX.2.1; omega)
    let eS : (G.oneReduce v x y).induce (S' : Set {u : V // u ≠ v}) ≃g
        (G.addEdge x y).induce (X : Set V) :=
      { toFun := fun a ↦ ⟨a.1.1, Finset.mem_coe.mpr (Finset.mem_filter.mp a.2).2⟩
        invFun := fun a ↦ ⟨⟨a.1, fun h ↦ hvX (h ▸ Finset.mem_coe.mp a.2)⟩,
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_coe.mp a.2⟩)⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := Iff.rfl }
    have hnat : Nat.card ((G.oneReduce v x y).induce (S' : Set {u : V // u ≠ v})).edgeSet =
        ((G.addEdge x y).edgeFinsetOn X).card := by
      rw [Nat.card_congr eS.mapEdgeSet, ← card_edgeFinsetOn_eq_natCard_induce]
    rw [hnat, card_edgeFinsetOn_addEdge_of_mem G hxy hnadj hxyX.1 hxyX.2,
      ((isCritical_iff_edgeFinsetOn G X).mp hX).2.2, hS'card] at hle
    omega
  · intro hnocrit
    refine ⟨by rw [natCard_neighborSet_eq_degree]; exact hdeg, hvx, hvy, hxy, hnadj, ?_⟩
    refine ⟨by omega, by rw [hE_red, hcard_red], fun S' hS'ne hS'2 ↦ ?_⟩
    let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hvS : v ∉ S := fun h ↦ by
      obtain ⟨a, _, ha⟩ := Finset.mem_map.mp h; exact a.2 ha
    have hScard : S.card = S'.card := Finset.card_map _
    have hSneU : S ≠ U := fun h ↦ hS'ne <| by
      ext a
      simp only [Finset.mem_univ, iff_true]
      have haU : a.1 ∈ U := by simpa [U] using a.2
      obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp (h.symm ▸ haU)
      dsimp only [Function.Embedding.coeFn_mk] at hba
      exact Subtype.ext hba ▸ hb
    have hSne : S ≠ Finset.univ := fun h ↦ hvS (h.symm ▸ Finset.mem_univ v)
    let eS : (G.oneReduce v x y).induce (S' : Set {u : V // u ≠ v}) ≃g
        (G.addEdge x y).induce (S : Set V) :=
      { toFun := fun a ↦ ⟨a.1.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩)⟩
        invFun := fun a ↦
          have ha : ∃ b ∈ S', b.1 = a.1 := Finset.mem_map.mp (Finset.mem_coe.mp a.2)
          have hav : a.1 ≠ v := fun h ↦ hvS (h ▸ Finset.mem_coe.mp a.2)
          ⟨⟨a.1, hav⟩, Finset.mem_coe.mpr (by
            obtain ⟨b, hb, hba⟩ := ha
            have heq : (⟨a.1, hav⟩ : {u : V // u ≠ v}) = b := Subtype.ext hba.symm
            exact heq ▸ hb)⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := Iff.rfl }
    rw [Nat.card_congr eS.mapEdgeSet, ← card_edgeFinsetOn_eq_natCard_induce]
    have hSle := hG'.2.2 S hSne (by omega)
    by_cases hxyS : x ∈ S ∧ y ∈ S
    · rw [card_edgeFinsetOn_addEdge_of_mem G hxy hnadj hxyS.1 hxyS.2]
      have hlt : (G.edgeFinsetOn S).card ≠ 2 * S.card - 3 := fun heq ↦
        hnocrit S ((isCritical_iff_edgeFinsetOn G S).mpr ⟨hSne, by omega, heq⟩) hvS hSneU hxyS
      omega
    · rw [edgeFinsetOn_addEdge_of_not_mem G hxyS]
      omega

end CircuitAdmChar

/-! ### 4. The Three-Way Flower Lemma (Berg–Jordán Lemma 3.1) -/

section ThreeWayFlowerSection

variable [Fintype V] [DecidableEq V]

/-- A $3$-way flower centered at a degree-$3$ vertex `v` with neighbors `x₁, x₂, x₃`: a partition
of `{v}ᶜ` into a critical core `T` and three pairwise non-adjacent nonempty petals `A₁, A₂, A₃`
with `xᵢ ∈ Aᵢ` such that `T`, `T ∪ Aᵢ`, and `T ∪ Aⱼ ∪ Aₖ` are all critical. -/
structure ThreeWayFlower (G : SimpleGraph V) (v x₁ x₂ x₃ : V) where
  /-- Critical core shared by all three petals. -/
  T : Finset V
  /-- First petal containing `x₁`. -/
  A₁ : Finset V
  /-- Second petal containing `x₂`. -/
  A₂ : Finset V
  /-- Third petal containing `x₃`. -/
  A₃ : Finset V
  union_eq : T ∪ A₁ ∪ A₂ ∪ A₃ = ({v} : Finset V)ᶜ
  disj_T_A₁ : Disjoint T A₁
  disj_T_A₂ : Disjoint T A₂
  disj_T_A₃ : Disjoint T A₃
  disj_A₁_A₂ : Disjoint A₁ A₂
  disj_A₂_A₃ : Disjoint A₂ A₃
  disj_A₃_A₁ : Disjoint A₃ A₁
  x₁_mem : x₁ ∈ A₁
  x₂_mem : x₂ ∈ A₂
  x₃_mem : x₃ ∈ A₃
  T_crit : G.IsCritical T
  TA₁_crit : G.IsCritical (T ∪ A₁)
  TA₂_crit : G.IsCritical (T ∪ A₂)
  TA₃_crit : G.IsCritical (T ∪ A₃)
  X₁_crit : G.IsCritical (T ∪ A₂ ∪ A₃)
  X₂_crit : G.IsCritical (T ∪ A₃ ∪ A₁)
  X₃_crit : G.IsCritical (T ∪ A₁ ∪ A₂)
  no_edge_12 : ∀ a ∈ A₁, ∀ b ∈ A₂, ¬ G.Adj a b
  no_edge_23 : ∀ a ∈ A₂, ∀ b ∈ A₃, ¬ G.Adj a b
  no_edge_31 : ∀ a ∈ A₃, ∀ b ∈ A₁, ¬ G.Adj a b

private lemma exists_critical_pair_avoiding {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) {v x y z : V} (hdeg : G.degree v = 3)
    (hnotadm : ¬ G.IsCircuitAdm v) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hnbrs : G.neighborFinset v = {x, y, z}) :
    ∃ X : Finset V, G.IsCritical X ∧ v ∉ X ∧ X ≠ ({v} : Finset V)ᶜ ∧
      x ∈ X ∧ y ∈ X ∧ z ∉ X := by
  have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp (hnbrs.symm ▸ by simp)
  have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp (hnbrs.symm ▸ by simp)
  have hvz : G.Adj v z := (G.mem_neighborFinset v z).mp (hnbrs.symm ▸ by simp)
  have hz_avoid : ∀ X : Finset V, G.IsCritical X → v ∉ X → X ≠ ({v} : Finset V)ᶜ →
      x ∈ X → y ∈ X → z ∉ X := by
    intro X hX hvX hXne hxX hyX hzX
    apply hG.not_isCritical_of_nbrs_subset hX hvX hXne
    rw [hnbrs]
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  by_cases hadj : G.Adj x y
  · let X : Finset V := {x, y}
    have hvX : v ∉ X := by
      simp only [X, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hvx.ne, hvy.ne⟩
    have hzX : z ∉ X := by
      simp only [X, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hxz.symm, hyz.symm⟩
    have hXne : X ≠ ({v} : Finset V)ᶜ := fun h ↦ hzX (h.symm ▸ by simpa using hvz.ne')
    have hXneU : X ≠ Finset.univ := fun h ↦ hvX (h.symm ▸ Finset.mem_univ v)
    have hXcard : X.card = 2 := Finset.card_pair hxy
    have hXedges : (G.edgeFinsetOn X).card = 1 := by
      have heq : G.edgeFinsetOn X = {s(x, y)} := by
        ext e
        induction e using Sym2.inductionOn with
        | _ a b =>
          simp only [edgeFinsetOn_mk_mem, X, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hab, rfl | rfl, rfl | rfl⟩
            · exact (hab.ne rfl).elim
            · rfl
            · exact Sym2.eq_swap
            · exact (hab.ne rfl).elim
          · intro heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hadj, Or.inl rfl, Or.inr rfl⟩
            · exact ⟨hadj.symm, Or.inr rfl, Or.inl rfl⟩
      rw [heq, Finset.card_singleton]
    refine ⟨X, (isCritical_iff_edgeFinsetOn G X).mpr ⟨hXneU, by omega, by omega⟩,
      hvX, hXne, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      hzX⟩
  · have hna : ¬ G.IsCircuitAdmAt v x y := fun h ↦ hnotadm ⟨x, y, h⟩
    rw [hG.isCircuitAdmAt_iff_no_critical hdeg hvx hvy hxy hadj] at hna
    push Not at hna
    obtain ⟨X, hX, hvX, hXne, hxX, hyX⟩ := hna
    exact ⟨X, hX, hvX, hXne, hxX, hyX, hz_avoid X hX hvX hXne hxX hyX⟩

private lemma card_edgeFinsetOn_le_two_mul_sub {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) {P : Finset V} (hPne : P.Nonempty) (hPnu : P ≠ Finset.univ) :
    (G.edgeFinsetOn P).card ≤ 2 * P.card - 2 ∧
      (2 ≤ P.card → (G.edgeFinsetOn P).card ≤ 2 * P.card - 3) := by
  have hG' := (isPlanarCircuit_iff_edgeFinsetOn G).mp hG
  refine ⟨?_, fun h2 ↦ hG'.2.2 P hPnu h2⟩
  by_cases h2 : 2 ≤ P.card
  · have := hG'.2.2 P hPnu h2; omega
  · have hP1 : P.card ≤ 1 := by omega
    have h0 : (G.edgeFinsetOn P).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.inductionOn with
      | _ a b =>
        obtain ⟨hab, ha, hb⟩ := edgeFinsetOn_mk_mem.mp he
        exact hab.ne (Finset.card_le_one.mp hP1 a ha b hb)
    have := hPne.card_pos; omega

end ThreeWayFlowerSection

private lemma eq_pair_of_no_escape_threeConn [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3)
    {X : Finset V} {a b c d : V} (hab : a ≠ b) (haX : a ∈ X) (hbX : b ∈ X)
    (hcX : c ∉ X) (hdX : d ∉ X) (hcd : c ≠ d)
    (hno : ∀ u ∈ X, u ≠ a → u ≠ b → ∀ w ∉ X, ¬ G.Adj u w) :
    X = {a, b} := by
  cases nonempty_fintype V
  by_contra hne
  have hsub : ({a, b} : Finset V) ⊆ X := by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  have hss : ({a, b} : Finset V) ⊂ X := lt_of_le_of_ne hsub (Ne.symm hne)
  have hsep : IsTwoSep G X (Xᶜ ∪ {a, b}) a b := by
    refine ⟨?_, ?_, hab, ?_, ?_, ?_⟩
    · ext u; simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]; tauto
    · ext u
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨huX, huX' | rfl | rfl⟩
        · exact (huX' huX).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨haX, Or.inr (Or.inl rfl)⟩
        · exact ⟨hbX, Or.inr (Or.inr rfl)⟩
    · have := Finset.card_lt_card hss; rw [Finset.card_pair hab] at this; omega
    · have hsub4 : ({c, d, a, b} : Finset V) ⊆ Xᶜ ∪ {a, b} := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_compl.mpr hcX)
        · exact Finset.mem_union_left _ (Finset.mem_compl.mpr hdX)
        · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hca : c ≠ a := fun h ↦ hcX (h ▸ haX)
      have hcb : c ≠ b := fun h ↦ hcX (h ▸ hbX)
      have hda : d ≠ a := fun h ↦ hdX (h ▸ haX)
      have hdb : d ≠ b := fun h ↦ hdX (h ▸ hbX)
      have hc4 : ({c, d, a, b} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hcd, hca, hcb]),
          Finset.card_insert_of_notMem (by simp [hda, hdb]), Finset.card_pair hab]
      have := Finset.card_le_card hsub4; omega
    · intro u huX huR w _ hwX hadj
      have hua : u ≠ a := fun h ↦ huR (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self _ _))
      have hub : u ≠ b := fun h ↦ huR (Finset.mem_union_right _
        (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      exact hno u huX hua hub w hwX hadj
  exact hsep.not_isVertexConnected_three h3

section ThreeWayFlowerSection

variable [Fintype V] [DecidableEq V]

private lemma card_edgeFinsetOn_singleton_eq_zero (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) :
    (G.edgeFinsetOn ({x} : Finset V)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨hab, ha, hb⟩ := edgeFinsetOn_mk_mem.mp he
    rw [Finset.mem_singleton] at ha hb; exact hab.ne (ha.trans hb.symm)

private lemma triple_critical_inter_nonempty {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) (h3 : G.IsVertexConnected 3) (h5 : 5 ≤ Fintype.card V)
    {v x₁ x₂ x₃ : V} (hnbrs : G.neighborFinset v = {x₁, x₂, x₃})
    {X₁ X₂ X₃ : Finset V}
    (hX₁ : G.IsCritical X₁) (hX₂ : G.IsCritical X₂) (hX₃ : G.IsCritical X₃)
    (hv₁ : v ∉ X₁) (hv₂ : v ∉ X₂) (hv₃ : v ∉ X₃)
    (hx₁₂ : x₂ ∈ X₁) (hx₁₃ : x₃ ∈ X₁) (hx₁n : x₁ ∉ X₁)
    (hx₂₃ : x₃ ∈ X₂) (hx₂₁ : x₁ ∈ X₂) (hx₂n : x₂ ∉ X₂)
    (hx₃₁ : x₁ ∈ X₃) (hx₃₂ : x₂ ∈ X₃) (hx₃n : x₃ ∉ X₃) :
    (X₁ ∩ X₂ ∩ X₃).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hG' := (isPlanarCircuit_iff_edgeFinsetOn G).mp hG
  have hX₁' := (isCritical_iff_edgeFinsetOn G X₁).mp hX₁
  have hX₂' := (isCritical_iff_edgeFinsetOn G X₂).mp hX₂
  have hX₃' := (isCritical_iff_edgeFinsetOn G X₃).mp hX₃
  set P₁ := X₂ ∩ X₃ with hP₁_def
  set P₂ := X₃ ∩ X₁ with hP₂_def
  set P₃ := X₁ ∩ X₂ with hP₃_def
  set U := X₁ ∪ X₂ with hU_def
  set S := U ∪ X₃ with hS_def
  have hP₁_ne : P₁.Nonempty := ⟨x₁, Finset.mem_inter.mpr ⟨hx₂₁, hx₃₁⟩⟩
  have hP₂_ne : P₂.Nonempty := ⟨x₂, Finset.mem_inter.mpr ⟨hx₃₂, hx₁₂⟩⟩
  have hP₃_ne : P₃.Nonempty := ⟨x₃, Finset.mem_inter.mpr ⟨hx₁₃, hx₂₃⟩⟩
  have hdisj_12 : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    have hmem : u ∈ P₃ ∩ X₃ :=
      Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu2).2,
        (Finset.mem_inter.mp hu1).1⟩, (Finset.mem_inter.mp hu1).2⟩
    rw [hemp] at hmem; exact Finset.notMem_empty u hmem
  have hW_eq : U ∩ X₃ = P₁ ∪ P₂ := by
    ext u; simp only [U, P₁, P₂, Finset.mem_inter, Finset.mem_union]; tauto
  have hsub1 := G.card_edgeFinsetOn_union_add_inter X₁ X₂
  rw [hX₁'.2.2, hX₂'.2.2, ← hU_def, ← hP₃_def] at hsub1
  have hsub2 := G.card_edgeFinsetOn_union_add_inter U X₃
  rw [hX₃'.2.2, ← hS_def, hW_eq, G.card_edgeFinsetOn_union_of_disjoint hdisj_12] at hsub2
  have hcross_sub : G.crossEdgeFinset P₂ P₁ ⊆ G.crossEdgeFinset (X₁ \ X₂) (X₂ \ X₁) := by
    intro e he
    obtain ⟨heG, a, ha, b, hb, rfl⟩ := mem_crossEdgeFinset.mp he
    have ha1 : a ∈ X₁ := (Finset.mem_inter.mp ha).2
    have ha3 : a ∈ X₃ := (Finset.mem_inter.mp ha).1
    have ha2 : a ∉ X₂ := fun ha2 ↦ by
      have : a ∈ P₃ ∩ X₃ := Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨ha1, ha2⟩, ha3⟩
      rw [hemp] at this; exact Finset.notMem_empty a this
    have hb2 : b ∈ X₂ := (Finset.mem_inter.mp hb).1
    have hb3 : b ∈ X₃ := (Finset.mem_inter.mp hb).2
    have hb1 : b ∉ X₁ := fun hb1 ↦ by
      have : b ∈ P₃ ∩ X₃ := Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hb1, hb2⟩, hb3⟩
      rw [hemp] at this; exact Finset.notMem_empty b this
    exact mem_crossEdgeFinset.mpr ⟨heG, a, Finset.mem_sdiff.mpr ⟨ha1, ha2⟩,
      b, Finset.mem_sdiff.mpr ⟨hb2, hb1⟩, rfl⟩
  have hcross_le :
      (G.crossEdgeFinset P₁ P₂).card ≤ (G.crossEdgeFinset (X₁ \ X₂) (X₂ \ X₁)).card := by
    rw [G.crossEdgeFinset_comm P₁ P₂]; exact Finset.card_le_card hcross_sub
  have hcard1 := Finset.card_union_add_card_inter X₁ X₂
  rw [← hU_def, ← hP₃_def] at hcard1
  have hcard2 := Finset.card_union_add_card_inter U X₃
  rw [← hS_def, hW_eq, Finset.card_union_of_disjoint hdisj_12] at hcard2
  have hvS : v ∉ S := by
    simp only [S, U, Finset.mem_union, not_or]; exact ⟨⟨hv₁, hv₂⟩, hv₃⟩
  have hSne : S ≠ Finset.univ := fun h ↦ hvS (h.symm ▸ Finset.mem_univ v)
  have hP₁_nu : P₁ ≠ Finset.univ := fun h ↦ hv₂ (Finset.mem_inter.mp (h.symm ▸ Finset.mem_univ v)).1
  have hP₂_nu : P₂ ≠ Finset.univ := fun h ↦ hv₃ (Finset.mem_inter.mp (h.symm ▸ Finset.mem_univ v)).1
  have hP₃_nu : P₃ ≠ Finset.univ := fun h ↦ hv₁ (Finset.mem_inter.mp (h.symm ▸ Finset.mem_univ v)).1
  have hS2 : 2 ≤ S.card := by
    have h12 : x₁ ≠ x₂ := fun h ↦ hx₁n (h ▸ hx₁₂)
    have hsub12 : ({x₁, x₂} : Finset V) ⊆ S := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Finset.mem_union_right _ hx₃₁
      · exact Finset.mem_union_right _ hx₃₂
    have := Finset.card_le_card hsub12
    rwa [Finset.card_pair h12] at this
  have hS_le : (G.edgeFinsetOn S).card ≤ 2 * S.card - 3 := hG'.2.2 S hSne hS2
  have hP₁_bd := card_edgeFinsetOn_le_two_mul_sub hG hP₁_ne hP₁_nu
  have hP₂_bd := card_edgeFinsetOn_le_two_mul_sub hG hP₂_ne hP₂_nu
  have hP₃_bd := card_edgeFinsetOn_le_two_mul_sub hG hP₃_ne hP₃_nu
  have hP₁_pos : 1 ≤ P₁.card := hP₁_ne.card_pos
  have hP₂_pos : 1 ≤ P₂.card := hP₂_ne.card_pos
  have hP₃_pos : 1 ≤ P₃.card := hP₃_ne.card_pos
  have hX₁_two : 2 ≤ X₁.card := hX₁'.2.1
  have hX₂_two : 2 ≤ X₂.card := hX₂'.2.1
  have hX₃_two : 2 ≤ X₃.card := hX₃'.2.1
  have hP₁_card : P₁.card = 1 := by
    by_contra hne
    have h2 : 2 ≤ P₁.card := by omega
    have := hP₁_bd.2 h2; have := hP₂_bd.1; have := hP₃_bd.1
    omega
  have hP₂_card : P₂.card = 1 := by
    by_contra hne
    have h2 : 2 ≤ P₂.card := by omega
    have := hP₂_bd.2 h2; have := hP₁_bd.1; have := hP₃_bd.1
    omega
  have hP₃_card : P₃.card = 1 := by
    by_contra hne
    have h2 : 2 ≤ P₃.card := by omega
    have := hP₃_bd.2 h2; have := hP₁_bd.1; have := hP₂_bd.1
    omega
  have hP₁_eq : P₁ = {x₁} := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hP₁_card
    have : x₁ ∈ ({a} : Finset V) := ha ▸ Finset.mem_inter.mpr ⟨hx₂₁, hx₃₁⟩
    rw [← Finset.mem_singleton.mp this] at ha; exact ha
  have hP₂_eq : P₂ = {x₂} := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hP₂_card
    have : x₂ ∈ ({a} : Finset V) := ha ▸ Finset.mem_inter.mpr ⟨hx₃₂, hx₁₂⟩
    rw [← Finset.mem_singleton.mp this] at ha; exact ha
  have hP₃_eq : P₃ = {x₃} := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hP₃_card
    have : x₃ ∈ ({a} : Finset V) := ha ▸ Finset.mem_inter.mpr ⟨hx₁₃, hx₂₃⟩
    rw [← Finset.mem_singleton.mp this] at ha; exact ha
  have hP₁_0 : (G.edgeFinsetOn P₁).card = 0 := hP₁_eq ▸ card_edgeFinsetOn_singleton_eq_zero G x₁
  have hP₂_0 : (G.edgeFinsetOn P₂).card = 0 := hP₂_eq ▸ card_edgeFinsetOn_singleton_eq_zero G x₂
  have hP₃_0 : (G.edgeFinsetOn P₃).card = 0 := hP₃_eq ▸ card_edgeFinsetOn_singleton_eq_zero G x₃
  have hScrit : G.IsCritical S :=
    (isCritical_iff_edgeFinsetOn G S).mpr ⟨hSne, hS2, by omega⟩
  have hS_eq : S = ({v} : Finset V)ᶜ := by
    by_contra hSneC
    apply hG.not_isCritical_of_nbrs_subset hScrit hvS hSneC
    rw [hnbrs]
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact Finset.mem_union_right _ hx₃₁
    · exact Finset.mem_union_right _ hx₃₂
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx₁₃)
  have hcross_eq : G.crossEdgeFinset P₂ P₁ = G.crossEdgeFinset (X₁ \ X₂) (X₂ \ X₁) :=
    Finset.eq_of_subset_of_card_le hcross_sub (by rw [G.crossEdgeFinset_comm P₂ P₁]; omega)
  have hcross2_0 : (G.crossEdgeFinset (U \ X₃) (X₃ \ U)).card = 0 := by omega
  have hno_cross2 : ∀ a ∈ U \ X₃, ∀ b ∈ X₃ \ U, ¬ G.Adj a b :=
    crossEdgeFinset_eq_empty_iff.mp (Finset.card_eq_zero.mp hcross2_0)
  have hno_cross12 : ∀ a ∈ X₁ \ X₂, a ∉ X₃ → ∀ b ∈ X₂ \ X₁, ¬ G.Adj a b := by
    intro a ha ha3 b hb hadj
    have he : s(a, b) ∈ G.crossEdgeFinset (X₁ \ X₂) (X₂ \ X₁) :=
      mem_crossEdgeFinset.mpr ⟨G.mem_edgeFinset.mpr hadj, a, ha, b, hb, rfl⟩
    rw [← hcross_eq] at he
    obtain ⟨_, c, hcP₂, d, hdP₁, heq⟩ := mem_crossEdgeFinset.mp he
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ha3 (Finset.mem_inter.mp hcP₂).1
    · exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp hdP₁).1
  have hno_cross21 : ∀ a ∈ X₂ \ X₁, a ∉ X₃ → ∀ b ∈ X₁ \ X₂, ¬ G.Adj a b := by
    intro a ha ha3 b hb hadj
    have he : s(b, a) ∈ G.crossEdgeFinset (X₁ \ X₂) (X₂ \ X₁) :=
      mem_crossEdgeFinset.mpr ⟨G.mem_edgeFinset.mpr hadj.symm, b, hb, a, ha, rfl⟩
    rw [← hcross_eq] at he
    obtain ⟨_, c, hcP₂, d, hdP₁, heq⟩ := mem_crossEdgeFinset.mp he
    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ha3 (Finset.mem_inter.mp hdP₁).2
    · exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp hcP₂).2
  have hvx₁ : v ≠ x₁ := ((G.mem_neighborFinset v x₁).mp (hnbrs.symm ▸ by simp)).ne
  have hvx₂ : v ≠ x₂ := ((G.mem_neighborFinset v x₂).mp (hnbrs.symm ▸ by simp)).ne
  have hvx₃ : v ≠ x₃ := ((G.mem_neighborFinset v x₃).mp (hnbrs.symm ▸ by simp)).ne
  have h12 : x₁ ≠ x₂ := fun h ↦ hx₁n (h ▸ hx₁₂)
  have h23 : x₂ ≠ x₃ := fun h ↦ hx₃n (h ▸ hx₃₂)
  have h31 : x₃ ≠ x₁ := fun h ↦ hx₁n (h ▸ hx₁₃)
  have hX₁_eq : X₁ = {x₂, x₃} :=
    eq_pair_of_no_escape_threeConn h3 h23 hx₁₂ hx₁₃ hv₁ hx₁n hvx₁ fun u hu1 hu2 hu3 w hw1 hadj ↦ by
      have hu_n2 : u ∉ X₂ := fun h2 ↦
        hu3 (Finset.mem_singleton.mp (hP₃_eq ▸ Finset.mem_inter.mpr ⟨hu1, h2⟩))
      have hu_n3 : u ∉ X₃ := fun h3' ↦
        hu2 (Finset.mem_singleton.mp (hP₂_eq ▸ Finset.mem_inter.mpr ⟨h3', hu1⟩))
      by_cases hwv : w = v
      · subst hwv
        have hmem := (G.mem_neighborFinset w u).mpr hadj.symm
        rw [hnbrs] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact hx₁n hu1
        · exact hu2 rfl
        · exact hu3 rfl
      · have hwS : w ∈ S := hS_eq.symm ▸ Finset.mem_compl.mpr (by simpa using hwv)
        by_cases hw2 : w ∈ X₂
        · exact hno_cross12 u (Finset.mem_sdiff.mpr ⟨hu1, hu_n2⟩) hu_n3 w
            (Finset.mem_sdiff.mpr ⟨hw2, hw1⟩) hadj
        · have hw3 : w ∈ X₃ := by
            rcases Finset.mem_union.mp hwS with hwU | hw3
            · rcases Finset.mem_union.mp hwU with h1 | h2
              · exact (hw1 h1).elim
              · exact (hw2 h2).elim
            · exact hw3
          exact hno_cross2 u (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hu1, hu_n3⟩) w
            (Finset.mem_sdiff.mpr ⟨hw3, by simp [U, hw1, hw2]⟩) hadj
  have hX₂_eq : X₂ = {x₃, x₁} :=
    eq_pair_of_no_escape_threeConn h3 h31 hx₂₃ hx₂₁ hv₂ hx₂n hvx₂ fun u hu2 hu3 hu1 w hw2 hadj ↦ by
      have hu_n1 : u ∉ X₁ := fun h1 ↦
        hu3 (Finset.mem_singleton.mp (hP₃_eq ▸ Finset.mem_inter.mpr ⟨h1, hu2⟩))
      have hu_n3 : u ∉ X₃ := fun h3' ↦
        hu1 (Finset.mem_singleton.mp (hP₁_eq ▸ Finset.mem_inter.mpr ⟨hu2, h3'⟩))
      by_cases hwv : w = v
      · subst hwv
        have hmem := (G.mem_neighborFinset w u).mpr hadj.symm
        rw [hnbrs] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact hu1 rfl
        · exact hx₂n hu2
        · exact hu3 rfl
      · have hwS : w ∈ S := hS_eq.symm ▸ Finset.mem_compl.mpr (by simpa using hwv)
        by_cases hw1 : w ∈ X₁
        · exact hno_cross21 u (Finset.mem_sdiff.mpr ⟨hu2, hu_n1⟩) hu_n3 w
            (Finset.mem_sdiff.mpr ⟨hw1, hw2⟩) hadj
        · have hw3 : w ∈ X₃ := by
            rcases Finset.mem_union.mp hwS with hwU | hw3
            · rcases Finset.mem_union.mp hwU with h1 | h2
              · exact (hw1 h1).elim
              · exact (hw2 h2).elim
            · exact hw3
          exact hno_cross2 u (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hu2, hu_n3⟩) w
            (Finset.mem_sdiff.mpr ⟨hw3, by simp [U, hw1, hw2]⟩) hadj
  have hX₃_eq : X₃ = {x₁, x₂} :=
    eq_pair_of_no_escape_threeConn h3 h12 hx₃₁ hx₃₂ hv₃ hx₃n hvx₃ fun u hu3 hu1 hu2 w hw3 hadj ↦ by
      have hu_n1 : u ∉ X₁ := fun h1 ↦
        hu2 (Finset.mem_singleton.mp (hP₂_eq ▸ Finset.mem_inter.mpr ⟨hu3, h1⟩))
      have hu_n2 : u ∉ X₂ := fun h2 ↦
        hu1 (Finset.mem_singleton.mp (hP₁_eq ▸ Finset.mem_inter.mpr ⟨h2, hu3⟩))
      by_cases hwv : w = v
      · subst hwv
        have hmem := (G.mem_neighborFinset w u).mpr hadj.symm
        rw [hnbrs] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact hu1 rfl
        · exact hu2 rfl
        · exact hx₃n hu3
      · have hwS : w ∈ S := hS_eq.symm ▸ Finset.mem_compl.mpr (by simpa using hwv)
        have hwU : w ∈ U := (Finset.mem_union.mp hwS).resolve_right hw3
        exact hno_cross2 w (Finset.mem_sdiff.mpr ⟨hwU, hw3⟩) u
          (Finset.mem_sdiff.mpr ⟨hu3, by simp [U, hu_n1, hu_n2]⟩) hadj.symm
  have hS3 : S.card ≤ 3 := by
    have hSsub : S ⊆ {x₁, x₂, x₃} := by
      intro u hu
      simp only [S, U, hX₁_eq, hX₂_eq, hX₃_eq, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hu ⊢
      rcases hu with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    exact (Finset.card_le_card hSsub).trans (by
      calc ({x₁, x₂, x₃} : Finset V).card
          ≤ ({x₂, x₃} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({x₃} : Finset V).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 3 := by simp)
  have hScard_eq : S.card = Fintype.card V - 1 := by
    rw [hS_eq, Finset.card_compl, Finset.card_singleton]
  omega

/-- Berg–Jordán Lemma 3.1 (Three-Way Flower Lemma): every non-circuit-admissible degree-$3$ vertex
`v` in a $3$-connected planar circuit on at least $5$ vertices admits a $3$-way flower. -/
theorem IsPlanarCircuit.exists_threeWayFlower {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) (h3 : G.IsVertexConnected 3) (h5 : 5 ≤ Fintype.card V)
    {v x₁ x₂ x₃ : V} (hdeg : G.degree v = 3) (hnotadm : ¬ G.IsCircuitAdm v)
    (h12 : x₁ ≠ x₂) (h23 : x₂ ≠ x₃) (h31 : x₃ ≠ x₁)
    (hnbrs : G.neighborFinset v = {x₁, x₂, x₃}) :
    Nonempty (ThreeWayFlower G v x₁ x₂ x₃) := by
  have hnbrs_231 : G.neighborFinset v = {x₂, x₃, x₁} := by
    rw [hnbrs]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hnbrs_312 : G.neighborFinset v = {x₃, x₁, x₂} := by
    rw [hnbrs]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  obtain ⟨X₁, hX₁, hv₁, _, hx₁₂, hx₁₃, hx₁n⟩ :=
    exists_critical_pair_avoiding hG hdeg hnotadm h23 h12.symm h31 hnbrs_231
  obtain ⟨X₂, hX₂, hv₂, _, hx₂₃, hx₂₁, hx₂n⟩ :=
    exists_critical_pair_avoiding hG hdeg hnotadm h31 h23.symm h12 hnbrs_312
  obtain ⟨X₃, hX₃, hv₃, _, hx₃₁, hx₃₂, hx₃n⟩ :=
    exists_critical_pair_avoiding hG hdeg hnotadm h12 h31.symm h23 hnbrs
  let T := X₁ ∩ X₂ ∩ X₃
  have hTne : T.Nonempty :=
    triple_critical_inter_nonempty hG h3 h5 hnbrs hX₁ hX₂ hX₃ hv₁ hv₂ hv₃
      hx₁₂ hx₁₃ hx₁n hx₂₃ hx₂₁ hx₂n hx₃₁ hx₃₂ hx₃n
  obtain ⟨t₀, ht₀⟩ := hTne
  have ht₁ : t₀ ∈ X₁ := (Finset.mem_inter.mp (Finset.mem_inter.mp ht₀).1).1
  have ht₂ : t₀ ∈ X₂ := (Finset.mem_inter.mp (Finset.mem_inter.mp ht₀).1).2
  have ht₃ : t₀ ∈ X₃ := (Finset.mem_inter.mp ht₀).2
  have h12_ge2 : 2 ≤ (X₁ ∩ X₂).card := by
    have hne : t₀ ≠ x₃ := fun h ↦ hx₃n (h ▸ ht₃)
    have hsub : ({t₀, x₃} : Finset V) ⊆ X₁ ∩ X₂ := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨ht₁, ht₂⟩
      · exact Finset.mem_inter.mpr ⟨hx₁₃, hx₂₃⟩
    have := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at this
  have h23_ge2 : 2 ≤ (X₂ ∩ X₃).card := by
    have hne : t₀ ≠ x₁ := fun h ↦ hx₁n (h ▸ ht₁)
    have hsub : ({t₀, x₁} : Finset V) ⊆ X₂ ∩ X₃ := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨ht₂, ht₃⟩
      · exact Finset.mem_inter.mpr ⟨hx₂₁, hx₃₁⟩
    have := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at this
  have h31_ge2 : 2 ≤ (X₃ ∩ X₁).card := by
    have hne : t₀ ≠ x₂ := fun h ↦ hx₂n (h ▸ ht₂)
    have hsub : ({t₀, x₂} : Finset V) ⊆ X₃ ∩ X₁ := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨ht₃, ht₁⟩
      · exact Finset.mem_inter.mpr ⟨hx₃₂, hx₁₂⟩
    have := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at this
  have hu12_ne : X₁ ∪ X₂ ≠ Finset.univ := fun h ↦ by
    rcases Finset.mem_union.mp (h.symm ▸ Finset.mem_univ v) with h1 | h2
    · exact hv₁ h1
    · exact hv₂ h2
  have hu23_ne : X₂ ∪ X₃ ≠ Finset.univ := fun h ↦ by
    rcases Finset.mem_union.mp (h.symm ▸ Finset.mem_univ v) with h2 | h3
    · exact hv₂ h2
    · exact hv₃ h3
  have hu31_ne : X₃ ∪ X₁ ≠ Finset.univ := fun h ↦ by
    rcases Finset.mem_union.mp (h.symm ▸ Finset.mem_univ v) with h3 | h1
    · exact hv₃ h3
    · exact hv₁ h1
  obtain ⟨hu12_crit, hi12_crit, hcross12⟩ := hX₁.union_and_inter hG hX₂ h12_ge2 hu12_ne
  obtain ⟨hu23_crit, hi23_crit, hcross23⟩ := hX₂.union_and_inter hG hX₃ h23_ge2 hu23_ne
  obtain ⟨hu31_crit, hi31_crit, hcross31⟩ := hX₃.union_and_inter hG hX₁ h31_ge2 hu31_ne
  have hu12_eq : X₁ ∪ X₂ = ({v} : Finset V)ᶜ := by
    by_contra hne
    apply hG.not_isCritical_of_nbrs_subset hu12_crit (by simp [hv₁, hv₂]) hne
    rw [hnbrs]; intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact Finset.mem_union_right _ hx₂₁
    · exact Finset.mem_union_left _ hx₁₂
    · exact Finset.mem_union_left _ hx₁₃
  have hu23_eq : X₂ ∪ X₃ = ({v} : Finset V)ᶜ := by
    by_contra hne
    apply hG.not_isCritical_of_nbrs_subset hu23_crit (by simp [hv₂, hv₃]) hne
    rw [hnbrs]; intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact Finset.mem_union_left _ hx₂₁
    · exact Finset.mem_union_right _ hx₃₂
    · exact Finset.mem_union_left _ hx₂₃
  have hu31_eq : X₃ ∪ X₁ = ({v} : Finset V)ᶜ := by
    by_contra hne
    apply hG.not_isCritical_of_nbrs_subset hu31_crit (by simp [hv₃, hv₁]) hne
    rw [hnbrs]; intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact Finset.mem_union_left _ hx₃₁
    · exact Finset.mem_union_left _ hx₃₂
    · exact Finset.mem_union_right _ hx₁₃
  have hY23_union : (X₂ ∩ X₃) ∪ (X₃ ∩ X₁) = X₃ := by
    ext u
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨_, h3⟩ | ⟨h3, _⟩) <;> exact h3
    · intro hu3
      have huv : u ≠ v := fun h ↦ hv₃ (h ▸ hu3)
      have hu12 : u ∈ X₁ ∪ X₂ := hu12_eq.symm ▸ by simpa using huv
      rcases Finset.mem_union.mp hu12 with h1 | h2
      · exact Or.inr ⟨hu3, h1⟩
      · exact Or.inl ⟨h2, hu3⟩
  have hY23_inter : (X₂ ∩ X₃) ∩ (X₃ ∩ X₁) = T := by
    ext u; simp only [T, Finset.mem_inter]; tauto
  have hY23_cross :
      (G.crossEdgeFinset ((X₂ ∩ X₃) \ (X₃ ∩ X₁)) ((X₃ ∩ X₁) \ (X₂ ∩ X₃))).card = 0 := by
    rw [Finset.card_eq_zero, crossEdgeFinset_eq_empty_iff]
    have hno := crossEdgeFinset_eq_empty_iff.mp (Finset.card_eq_zero.mp hcross12)
    intro a ha b hb hadj
    have ha2 : a ∈ X₂ := (Finset.mem_inter.mp (Finset.mem_sdiff.mp ha).1).1
    have ha3 : a ∈ X₃ := (Finset.mem_inter.mp (Finset.mem_sdiff.mp ha).1).2
    have ha1 : a ∉ X₁ := fun h1 ↦ (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mpr ⟨ha3, h1⟩)
    have hb3 : b ∈ X₃ := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hb).1).1
    have hb1 : b ∈ X₁ := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hb).1).2
    have hb2 : b ∉ X₂ := fun h2 ↦ (Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mpr ⟨h2, hb3⟩)
    exact hno b (Finset.mem_sdiff.mpr ⟨hb1, hb2⟩) a (Finset.mem_sdiff.mpr ⟨ha2, ha1⟩) hadj.symm
  have hTcrit : G.IsCritical T := by
    have hsub := G.card_edgeFinsetOn_union_add_inter (X₂ ∩ X₃) (X₃ ∩ X₁)
    rw [hY23_union, hY23_inter, hY23_cross, add_zero,
      ((isCritical_iff_edgeFinsetOn G _).mp hX₃).2.2,
      ((isCritical_iff_edgeFinsetOn G _).mp hi23_crit).2.2,
      ((isCritical_iff_edgeFinsetOn G _).mp hi31_crit).2.2] at hsub
    have hcard := Finset.card_union_add_card_inter (X₂ ∩ X₃) (X₃ ∩ X₁)
    rw [hY23_union, hY23_inter] at hcard
    have hTneU : T ≠ Finset.univ := fun h ↦
      hv₃ (Finset.mem_inter.mp (h.symm ▸ Finset.mem_univ v)).2
    have h23 := hi23_crit.2.1
    have h31' := hi31_crit.2.1
    have h3' := hX₃.2.1
    have hT2 : 2 ≤ T.card := by
      by_contra hlt
      have hT1 : T.card = 1 := by have := Finset.Nonempty.card_pos ⟨t₀, ht₀⟩; omega
      omega
    exact (isCritical_iff_edgeFinsetOn G T).mpr ⟨hTneU, hT2, by omega⟩
  let A₁ := ({v} : Finset V)ᶜ \ X₁
  let A₂ := ({v} : Finset V)ᶜ \ X₂
  let A₃ := ({v} : Finset V)ᶜ \ X₃
  have hA₁_eq_21 : A₁ = X₂ \ X₁ := by
    ext u; simp only [A₁, ← hu12_eq, Finset.mem_sdiff, Finset.mem_union]; tauto
  have hA₂_eq_12 : A₂ = X₁ \ X₂ := by
    ext u; simp only [A₂, ← hu12_eq, Finset.mem_sdiff, Finset.mem_union]; tauto
  have hA₂_eq_32 : A₂ = X₃ \ X₂ := by
    ext u; simp only [A₂, ← hu23_eq, Finset.mem_sdiff, Finset.mem_union]; tauto
  have hA₃_eq_23 : A₃ = X₂ \ X₃ := by
    ext u; simp only [A₃, ← hu23_eq, Finset.mem_sdiff, Finset.mem_union]; tauto
  have hA₃_eq_13 : A₃ = X₁ \ X₃ := by
    ext u; simp only [A₃, ← hu31_eq, Finset.mem_sdiff, Finset.mem_union]; tauto
  have hA₁_eq_31 : A₁ = X₃ \ X₁ := by
    ext u; simp only [A₁, ← hu31_eq, Finset.mem_sdiff, Finset.mem_union]; tauto
  have hTA₁ : T ∪ A₁ = X₂ ∩ X₃ := by
    ext u
    simp only [T, A₁, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro (⟨⟨_, h2⟩, h3⟩ | ⟨huv, h1⟩)
      · exact ⟨h2, h3⟩
      · have h12' : u ∈ X₁ ∪ X₂ := hu12_eq.symm ▸ huv
        have h31' : u ∈ X₃ ∪ X₁ := hu31_eq.symm ▸ huv
        exact ⟨(Finset.mem_union.mp h12').resolve_left h1,
          (Finset.mem_union.mp h31').resolve_right h1⟩
    · rintro ⟨h2, h3⟩
      by_cases h1 : u ∈ X₁
      · exact Or.inl ⟨⟨h1, h2⟩, h3⟩
      · exact Or.inr ⟨hu23_eq ▸ Finset.mem_union_left _ h2, h1⟩
  have hTA₂ : T ∪ A₂ = X₃ ∩ X₁ := by
    ext u
    simp only [T, A₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro (⟨⟨h1, _⟩, h3⟩ | ⟨huv, h2⟩)
      · exact ⟨h3, h1⟩
      · have h12' : u ∈ X₁ ∪ X₂ := hu12_eq.symm ▸ huv
        have h23' : u ∈ X₂ ∪ X₃ := hu23_eq.symm ▸ huv
        exact ⟨(Finset.mem_union.mp h23').resolve_left h2,
          (Finset.mem_union.mp h12').resolve_right h2⟩
    · rintro ⟨h3, h1⟩
      by_cases h2 : u ∈ X₂
      · exact Or.inl ⟨⟨h1, h2⟩, h3⟩
      · exact Or.inr ⟨hu31_eq ▸ Finset.mem_union_left _ h3, h2⟩
  have hTA₃ : T ∪ A₃ = X₁ ∩ X₂ := by
    ext u
    simp only [T, A₃, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro (⟨⟨h1, h2⟩, _⟩ | ⟨huv, h3⟩)
      · exact ⟨h1, h2⟩
      · have h23' : u ∈ X₂ ∪ X₃ := hu23_eq.symm ▸ huv
        have h31' : u ∈ X₃ ∪ X₁ := hu31_eq.symm ▸ huv
        exact ⟨(Finset.mem_union.mp h31').resolve_left h3,
          (Finset.mem_union.mp h23').resolve_right h3⟩
    · rintro ⟨h1, h2⟩
      by_cases h3 : u ∈ X₃
      · exact Or.inl ⟨⟨h1, h2⟩, h3⟩
      · exact Or.inr ⟨hu12_eq ▸ Finset.mem_union_left _ h1, h3⟩
  have hX₁_eq' : T ∪ A₂ ∪ A₃ = X₁ := by
    rw [hTA₂]
    ext u; simp only [A₃, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro (⟨_, h1⟩ | ⟨huv, h3⟩)
      · exact h1
      · exact (Finset.mem_union.mp (hu31_eq.symm ▸ huv)).resolve_left h3
    · intro h1
      by_cases h3 : u ∈ X₃
      · exact Or.inl ⟨h3, h1⟩
      · exact Or.inr ⟨hu31_eq ▸ Finset.mem_union_right _ h1, h3⟩
  have hX₂_eq' : T ∪ A₃ ∪ A₁ = X₂ := by
    rw [hTA₃]
    ext u; simp only [A₁, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro (⟨_, h2⟩ | ⟨huv, h1⟩)
      · exact h2
      · exact (Finset.mem_union.mp (hu12_eq.symm ▸ huv)).resolve_left h1
    · intro h2
      by_cases h1 : u ∈ X₁
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨hu12_eq ▸ Finset.mem_union_right _ h2, h1⟩
  have hX₃_eq' : T ∪ A₁ ∪ A₂ = X₃ := by
    rw [hTA₁]
    ext u; simp only [A₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro (⟨_, h3⟩ | ⟨huv, h2⟩)
      · exact h3
      · exact (Finset.mem_union.mp (hu23_eq.symm ▸ huv)).resolve_left h2
    · intro h3
      by_cases h2 : u ∈ X₂
      · exact Or.inl ⟨h2, h3⟩
      · exact Or.inr ⟨hu23_eq ▸ Finset.mem_union_right _ h3, h2⟩
  refine ⟨⟨T, A₁, A₂, A₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hTcrit, hTA₁ ▸ hi23_crit, hTA₂ ▸ hi31_crit, hTA₃ ▸ hi12_crit,
    hX₁_eq' ▸ hX₁, hX₂_eq' ▸ hX₂, hX₃_eq' ▸ hX₃, ?_, ?_, ?_⟩⟩
  · rw [hX₃_eq']
    ext u; simp only [A₃, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h3 | ⟨huv, _⟩)
      · exact hu23_eq ▸ Finset.mem_union_right _ h3
      · exact huv
    · intro huv
      by_cases h3 : u ∈ X₃
      · exact Or.inl h3
      · exact Or.inr ⟨huv, h3⟩
  · rw [Finset.disjoint_left]; intro u huT huA
    exact (Finset.mem_sdiff.mp huA).2 (Finset.mem_inter.mp (Finset.mem_inter.mp huT).1).1
  · rw [Finset.disjoint_left]; intro u huT huA
    exact (Finset.mem_sdiff.mp huA).2 (Finset.mem_inter.mp (Finset.mem_inter.mp huT).1).2
  · rw [Finset.disjoint_left]; intro u huT huA
    exact (Finset.mem_sdiff.mp huA).2 (Finset.mem_inter.mp huT).2
  · rw [Finset.disjoint_left]; intro u hu1 hu2
    rcases Finset.mem_union.mp (hu12_eq.symm ▸ (Finset.mem_sdiff.mp hu1).1) with h1 | h2
    · exact (Finset.mem_sdiff.mp hu1).2 h1
    · exact (Finset.mem_sdiff.mp hu2).2 h2
  · rw [Finset.disjoint_left]; intro u hu2 hu3
    rcases Finset.mem_union.mp (hu23_eq.symm ▸ (Finset.mem_sdiff.mp hu2).1) with h2 | h3
    · exact (Finset.mem_sdiff.mp hu2).2 h2
    · exact (Finset.mem_sdiff.mp hu3).2 h3
  · rw [Finset.disjoint_left]; intro u hu3 hu1
    rcases Finset.mem_union.mp (hu31_eq.symm ▸ (Finset.mem_sdiff.mp hu3).1) with h3 | h1
    · exact (Finset.mem_sdiff.mp hu3).2 h3
    · exact (Finset.mem_sdiff.mp hu1).2 h1
  · exact Finset.mem_sdiff.mpr ⟨hu23_eq ▸ Finset.mem_union_left _ hx₂₁, hx₁n⟩
  · exact Finset.mem_sdiff.mpr ⟨hu12_eq ▸ Finset.mem_union_left _ hx₁₂, hx₂n⟩
  · exact Finset.mem_sdiff.mpr ⟨hu12_eq ▸ Finset.mem_union_left _ hx₁₃, hx₃n⟩
  · intro a ha b hb hadj
    exact crossEdgeFinset_eq_empty_iff.mp (Finset.card_eq_zero.mp hcross12)
      b (hA₂_eq_12 ▸ hb) a (hA₁_eq_21 ▸ ha) hadj.symm
  · intro a ha b hb hadj
    exact crossEdgeFinset_eq_empty_iff.mp (Finset.card_eq_zero.mp hcross23)
      b (hA₃_eq_23 ▸ hb) a (hA₂_eq_32 ▸ ha) hadj.symm
  · intro a ha b hb hadj
    exact crossEdgeFinset_eq_empty_iff.mp (Finset.card_eq_zero.mp hcross31)
      b (hA₁_eq_31 ▸ hb) a (hA₃_eq_13 ▸ ha) hadj.symm

end ThreeWayFlowerSection

end SimpleGraph
