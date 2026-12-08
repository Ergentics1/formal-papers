module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.PendantTransfer
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Circuit-Admissible Vertices in $3$-Connected Planar Circuits

This module proves that every $3$-connected planar circuit `G` on at least $5$ vertices, together
with an edge `ab` and a vertex `c`, admits a circuit-admissible vertex `w ∉ {a, b, c}`
(`IsPlanarCircuit.exists_isCircuitAdm_avoid_edge_vertex`).

The proof constructs a minimal $3$-way flower (`exists_minimal_threeWayFlower`) around any
non-admissible degree-$3$ vertex and proves by strong induction on the complementary petal size
(`exists_isCircuitAdm_in_petal`) that every minimal complementary petal contains a
circuit-admissible vertex.
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.FrameworkGlobalRigidity (IsTwoSep)

section CircuitAdmAvoid

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every vertex in a critical set `K` with `3 ≤ K.card` has at least two neighbors inside `K`. -/
private lemma two_le_card_nbrs_in_critical {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) {K : Finset V} (hK : G.IsCritical K) (hK3 : 3 ≤ K.card)
    {v : V} (hvK : v ∈ K) :
    2 ≤ (G.neighborFinset v ∩ K.erase v).card := by
  classical
  have hK2 : (G.induce (K : Set V)).IsVertexConnected 2 := hK.isVertexConnected_two hG hK3
  set N := G.neighborFinset v ∩ K.erase v
  by_contra hlt
  have hle1 : N.card ≤ 1 := by omega
  let liftK : Finset V → Finset ↥(K : Set V) := fun T ↦ Finset.univ.filter fun r ↦ r.1 ∈ T
  have hv_in : (⟨v, hvK⟩ : ↥(K : Set V)) ∈ liftK {v} := by simp [liftK]
  have hL_ne : (liftK {v}).Nonempty := ⟨⟨v, hvK⟩, hv_in⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · have hNemp : N = ∅ := Finset.card_eq_zero.mp h0
    have hR_ne : (liftK (K.erase v)).Nonempty := by
      have hpos : 0 < (K.erase v).card := by rw [Finset.card_erase_of_mem hvK]; omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      exact ⟨⟨u, Finset.mem_of_mem_erase hu⟩, by
        simp only [liftK, Finset.mem_filter, Finset.mem_univ, true_and]; exact hu⟩
    apply not_zero_cut_of_isVertexConnected_two hK2 hL_ne hR_ne
    · rw [Finset.disjoint_left]; intro r hrL hrR
      simp only [liftK, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Finset.mem_erase] at hrL hrR
      exact hrR.1 hrL
    · ext r; simp only [liftK, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_erase, iff_true]
      by_cases hrv : r.1 = v
      · exact Or.inl hrv
      · exact Or.inr ⟨hrv, Finset.mem_coe.mp r.2⟩
    · intro r hrL t htR hadj
      simp only [liftK, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hrL
      simp only [liftK, Finset.mem_filter, Finset.mem_univ, true_and] at htR
      have hmem : t.1 ∈ N := Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset v t.1).mpr (hrL ▸ hadj), htR⟩
      rw [hNemp] at hmem; exact Finset.notMem_empty _ hmem
  · obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1
    have hcN : c ∈ N := hc.symm ▸ Finset.mem_singleton_self c
    have hcKe : c ∈ K.erase v := (Finset.mem_inter.mp hcN).2
    have hcK : c ∈ K := Finset.mem_of_mem_erase hcKe
    have hcv : c ≠ v := Finset.ne_of_mem_erase hcKe
    have hR_ne : (liftK ((K.erase v).erase c)).Nonempty := by
      have hpos : 0 < ((K.erase v).erase c).card := by
        rw [Finset.card_erase_of_mem hcKe, Finset.card_erase_of_mem hvK]; omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      exact ⟨⟨u, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)⟩, by
        simp only [liftK, Finset.mem_filter, Finset.mem_univ, true_and]; exact hu⟩
    apply not_one_cut_of_isVertexConnected_two hK2 hL_ne hR_ne (c := ⟨c, hcK⟩)
    · simp only [liftK, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact hcv
    · simp only [liftK, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      exact fun h' ↦ h'.1 rfl
    · rw [Finset.disjoint_left]; intro r hrL hrR
      simp only [liftK, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Finset.mem_erase] at hrL hrR
      exact hrR.2.1 hrL
    · ext r; simp only [liftK, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_erase, iff_true]
      by_cases hrc : r.1 = c
      · exact Or.inr (Subtype.ext hrc)
      · by_cases hrv : r.1 = v
        · exact Or.inl (Or.inl hrv)
        · exact Or.inl (Or.inr ⟨hrc, hrv, Finset.mem_coe.mp r.2⟩)
    · intro r hrL t htR hadj
      simp only [liftK, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hrL
      simp only [liftK, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at htR
      have hmem : t.1 ∈ ({c} : Finset V) := hc ▸ Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset v t.1).mpr (hrL ▸ hadj), Finset.mem_erase.mpr htR.2⟩
      exact htR.1 (Finset.mem_singleton.mp hmem)

/-- Removing a vertex of internal degree $2$ from a critical set of size $\ge 3$ yields a
critical set. -/
private lemma isCritical_erase_of_deg_two {G : SimpleGraph V} [DecidableRel G.Adj]
    {K : Finset V} (hK : G.IsCritical K) (hK3 : 3 ≤ K.card)
    {v : V} (hvK : v ∈ K) (hd2 : (G.neighborFinset v ∩ K.erase v).card = 2) :
    G.IsCritical (K.erase v) := by
  have hK' := (isCritical_iff_edgeFinsetOn G K).mp hK
  have hdisj : Disjoint ({v} : Finset V) (K.erase v) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase v K)
  have hcnt := G.card_edgeFinsetOn_union_of_disjoint hdisj
  rw [Finset.singleton_union, Finset.insert_erase hvK, hK'.2.2,
    card_edgeFinsetOn_singleton, zero_add,
    G.card_crossEdgeFinset_singleton (Finset.notMem_erase v K), hd2] at hcnt
  have hcard : (K.erase v).card = K.card - 1 := Finset.card_erase_of_mem hvK
  have hne : K.erase v ≠ Finset.univ := fun hU ↦
    Finset.notMem_erase v K (hU.symm ▸ Finset.mem_univ v)
  exact (isCritical_iff_edgeFinsetOn G (K.erase v)).mpr ⟨hne, by omega, by omega⟩

omit [DecidableEq V] in
/-- Every planar circuit has at least four vertices of degree $3$. -/
private lemma four_le_card_degree_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) :
    4 ≤ (Finset.univ.filter fun v : V ↦ G.degree v = 3).card := by
  classical
  have hG' := (isPlanarCircuit_iff_edgeFinsetOn G).mp hG
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  rw [hG'.2.1] at hsum
  set V3 := Finset.univ.filter fun v : V ↦ G.degree v = 3
  set V4 := Finset.univ \ V3
  have hV3_sub : V3 ⊆ Finset.univ := Finset.subset_univ _
  have hcard : V4.card + V3.card = Fintype.card V := by
    have := Finset.card_sdiff_add_card_eq_card hV3_sub
    rwa [Finset.card_univ] at this
  have hdisj : Disjoint V3 V4 := disjoint_sdiff_self_right
  have hunion : V3 ∪ V4 = Finset.univ := Finset.union_sdiff_of_subset hV3_sub
  have hsplit : ∑ v : V, G.degree v = (∑ v ∈ V3, G.degree v) + ∑ v ∈ V4, G.degree v := by
    rw [← Finset.sum_union hdisj, hunion]
  have h3eq : ∑ v ∈ V3, G.degree v = 3 * V3.card := by
    rw [Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2, Finset.sum_const,
      smul_eq_mul, mul_comm]
  have h4le : 4 * V4.card ≤ ∑ v ∈ V4, G.degree v := by
    have hconst : ∑ _ ∈ V4, 4 = 4 * V4.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    exact Finset.sum_le_sum fun v hv ↦ by
      have h3v := hG.three_le_degree v
      have hne3 : G.degree v ≠ 3 := fun h ↦
        (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
      omega
  omega

omit [Fintype V] [DecidableEq V] in
/-- Helper: if a walk in `G[S]` starts in `L`, stays inside `L ∪ R`, and there are no edges
between `L` and `R`, then the endpoint lies in `L`. -/
private lemma walk_mem_left_of_no_cross {G : SimpleGraph V} {S L R : Finset V}
    (hpart : ∀ u ∈ S, u ∈ L ∨ u ∈ R) (hdisj : Disjoint L R)
    (hno : ∀ a ∈ L, ∀ b ∈ R, ¬ G.Adj a b) :
    ∀ {r t : ↥(S : Set V)}, (G.induce (S : Set V)).Walk r t → r.1 ∈ L → t.1 ∈ L
  | _, _, .nil, hr => hr
  | r, _, @SimpleGraph.Walk.cons _ _ _ b _ hrb w, hr =>
    have hbL : b.1 ∈ L := (hpart b.1 (Finset.mem_coe.mp b.2)).resolve_right fun hbR ↦
      hno r.1 hr b.1 hbR hrb
    walk_mem_left_of_no_cross hpart hdisj hno w hbL

/-- Helper: if two of three critical petals `(X₁, X₂, X₃)` around a degree-$3$ vertex `v`
intersect in at least two vertices, then all three petals share a common vertex. -/
private lemma triple_inter_nonempty_of_pair_ge_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) {v x₁ x₂ x₃ : V} (hnbrs : G.neighborFinset v = {x₁, x₂, x₃})
    {X₁ X₂ X₃ : Finset V} (hX₁ : G.IsCritical X₁) (hX₂ : G.IsCritical X₂) (hX₃ : G.IsCritical X₃)
    (hv₁ : v ∉ X₁) (hv₂ : v ∉ X₂) (hv₃ : v ∉ X₃)
    (hx₁₂ : x₂ ∈ X₁) (hx₁₃ : x₃ ∈ X₁) (hx₁n : x₁ ∉ X₁)
    (hx₂₁ : x₁ ∈ X₂) (hx₂n : x₂ ∉ X₂)
    (hx₃₁ : x₁ ∈ X₃) (hx₃₂ : x₂ ∈ X₃)
    (h12 : 2 ≤ (X₁ ∩ X₂).card) :
    (X₁ ∩ X₂ ∩ X₃).Nonempty := by
  have hu12_ne : X₁ ∪ X₂ ≠ Finset.univ := fun hU ↦ by
    rcases Finset.mem_union.mp (hU.symm ▸ Finset.mem_univ v) with h1 | h2
    · exact hv₁ h1
    · exact hv₂ h2
  obtain ⟨hu12_crit, _, hcross12⟩ := hX₁.union_and_inter hG hX₂ h12 hu12_ne
  have hno12 := crossEdgeFinset_eq_empty_iff.mp (Finset.card_eq_zero.mp hcross12)
  have hu12_eq : X₁ ∪ X₂ = ({v} : Finset V)ᶜ := by
    by_contra hne
    apply hG.not_isCritical_of_nbrs_subset hu12_crit (by simp [hv₁, hv₂]) hne
    rw [hnbrs]; intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact Finset.mem_union_right _ hx₂₁
    · exact Finset.mem_union_left _ hx₁₂
    · exact Finset.mem_union_left _ hx₁₃
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hpart : ∀ u ∈ X₃, u ∈ X₁ \ X₂ ∨ u ∈ X₂ \ X₁ := by
    intro u hu3
    have huv : u ≠ v := fun heq ↦ hv₃ (heq ▸ hu3)
    have hu12 : u ∈ X₁ ∪ X₂ := hu12_eq.symm ▸ Finset.mem_compl.mpr (by simp [huv])
    have hnot_both : ¬ (u ∈ X₁ ∧ u ∈ X₂) := fun ⟨h1, h2⟩ ↦ by
      have hmem : u ∈ X₁ ∩ X₂ ∩ X₃ :=
        Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h1, h2⟩, hu3⟩
      rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
    rcases Finset.mem_union.mp hu12 with h1 | h2
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨h1, fun h2 ↦ hnot_both ⟨h1, h2⟩⟩)
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨h2, fun h1 ↦ hnot_both ⟨h1, h2⟩⟩)
  have hdisj : Disjoint (X₁ \ X₂) (X₂ \ X₁) := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    exact (Finset.mem_sdiff.mp ha1).2 (Finset.mem_sdiff.mp ha2).1
  obtain ⟨walk⟩ := (hX₃.connected hG) ⟨x₂, hx₃₂⟩ ⟨x₁, hx₃₁⟩
  have hx1_in : x₁ ∈ X₁ \ X₂ := walk_mem_left_of_no_cross hpart hdisj hno12 walk
    (Finset.mem_sdiff.mpr ⟨hx₁₂, hx₂n⟩)
  exact hx₁n (Finset.mem_sdiff.mp hx1_in).1

/-- Helper: if three critical petals around `v` meet only at `{x₁}, {x₂}, {x₃}`, cover all edges
of `{v}ᶜ`, and `3 ≤ X₁.card`, then `{x₂, x₃}` is a $2$-separator of `G`. -/
private lemma not_threeConn_of_disjoint_petal_ge_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (h3 : G.IsVertexConnected 3) {v x₁ x₂ x₃ : V} (hnbrs : G.neighborFinset v = {x₁, x₂, x₃})
    (h12 : x₁ ≠ x₂) (h23 : x₂ ≠ x₃) (h31 : x₃ ≠ x₁)
    {X₁ X₂ X₃ : Finset V} (hv₁ : v ∉ X₁)
    (hx₁₂ : x₂ ∈ X₁) (hx₁₃ : x₃ ∈ X₁) (hx₁n : x₁ ∉ X₁)
    (hx₂₃ : x₃ ∈ X₂) (hx₂₁ : x₁ ∈ X₂) (hx₂n : x₂ ∉ X₂)
    (hx₃₁ : x₁ ∈ X₃) (hx₃₂ : x₂ ∈ X₃) (hx₃n : x₃ ∉ X₃)
    (hi12 : X₁ ∩ X₂ = {x₃}) (hi31 : X₃ ∩ X₁ = {x₂})
    (hcov : X₁ ∪ X₂ ∪ X₃ = ({v} : Finset V)ᶜ)
    (hedge_cov : ∀ a b : V, G.Adj a b → a ≠ v → b ≠ v →
      (a ∈ X₁ ∧ b ∈ X₁) ∨ (a ∈ X₂ ∧ b ∈ X₂) ∨ (a ∈ X₃ ∧ b ∈ X₃))
    (hX₁3 : 3 ≤ X₁.card) :
    False := by
  let B := insert v (X₂ ∪ X₃)
  have hsep : IsTwoSep G X₁ B x₂ x₃ := by
    refine ⟨?_, ?_, h23, hX₁3, ?_, ?_⟩
    · ext u; simp only [B, Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
      by_cases huv : u = v
      · exact Or.inr (Or.inl huv)
      · have hu := hcov.symm ▸ Finset.mem_compl.mpr (by simp [huv] : u ∉ ({v} : Finset V))
        rcases Finset.mem_union.mp hu with h12' | h3'
        · rcases Finset.mem_union.mp h12' with h1' | h2'
          · exact Or.inl h1'
          · exact Or.inr (Or.inr (Or.inl h2'))
        · exact Or.inr (Or.inr (Or.inr h3'))
    · ext u; simp only [B, Finset.mem_inter, Finset.mem_insert, Finset.mem_union,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hu1, rfl | hu2 | hu3⟩
        · exact (hv₁ hu1).elim
        · have hmem : u ∈ ({x₃} : Finset V) := hi12 ▸ Finset.mem_inter.mpr ⟨hu1, hu2⟩
          exact Or.inr (Finset.mem_singleton.mp hmem)
        · have hmem : u ∈ ({x₂} : Finset V) := hi31 ▸ Finset.mem_inter.mpr ⟨hu3, hu1⟩
          exact Or.inl (Finset.mem_singleton.mp hmem)
      · rintro (rfl | rfl)
        · exact ⟨hx₁₂, Or.inr (Or.inr hx₃₂)⟩
        · exact ⟨hx₁₃, Or.inr (Or.inl hx₂₃)⟩
    · have hsub : ({v, x₁, x₂} : Finset V) ⊆ B := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hx₂₁)
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hx₃₂)
      have hvx1 : v ≠ x₁ := fun h ↦ by
        have hadj : G.Adj v x₁ := (G.mem_neighborFinset v x₁).mp (hnbrs.symm ▸ by simp)
        exact hadj.ne h
      have hvx2 : v ≠ x₂ := fun h ↦ hv₁ (h ▸ hx₁₂)
      have h3v : ({v, x₁, x₂} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair h12]; simp [hvx1, hvx2]
      exact h3v ▸ Finset.card_le_card hsub
    · intro a ha1 haB b hbB hb1 hab
      have hav : a ≠ v := fun h ↦ hv₁ (h ▸ ha1)
      by_cases hbv : b = v
      · subst hbv
        have haN : a ∈ ({x₁, x₂, x₃} : Finset V) :=
          hnbrs ▸ (G.mem_neighborFinset b a).mpr hab.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at haN
        rcases haN with rfl | rfl | rfl
        · exact hx₁n ha1
        · exact haB (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx₃₂))
        · exact haB (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx₂₃))
      · rcases hedge_cov a b hab hav hbv with ⟨_, hb1'⟩ | ⟨ha2, _⟩ | ⟨ha3, _⟩
        · exact hb1 hb1'
        · exact haB (Finset.mem_insert_of_mem (Finset.mem_union_left _ ha2))
        · exact haB (Finset.mem_insert_of_mem (Finset.mem_union_right _ ha3))
  exact hsep.not_isVertexConnected_three h3

/-- Build a `ThreeWayFlower` whose three petals `T ∪ A₂ ∪ A₃`, `T ∪ A₃ ∪ A₁`, `T ∪ A₁ ∪ A₂` are
equal to any given triple of critical sets `(X₁, X₂, X₃)` avoiding `v` and separating the
neighbors of `v`. -/
private lemma threeWayFlower_of_triples {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) (h3 : G.IsVertexConnected 3) (h5 : 5 ≤ Fintype.card V)
    {v x₁ x₂ x₃ : V} (h12 : x₁ ≠ x₂) (h23 : x₂ ≠ x₃) (h31 : x₃ ≠ x₁)
    (hnbrs : G.neighborFinset v = {x₁, x₂, x₃})
    {X₁ X₂ X₃ : Finset V} (hX₁ : G.IsCritical X₁) (hX₂ : G.IsCritical X₂) (hX₃ : G.IsCritical X₃)
    (hv₁ : v ∉ X₁) (hv₂ : v ∉ X₂) (hv₃ : v ∉ X₃)
    (hx₁₂ : x₂ ∈ X₁) (hx₁₃ : x₃ ∈ X₁) (hx₁n : x₁ ∉ X₁)
    (hx₂₃ : x₃ ∈ X₂) (hx₂₁ : x₁ ∈ X₂) (hx₂n : x₂ ∉ X₂)
    (hx₃₁ : x₁ ∈ X₃) (hx₃₂ : x₂ ∈ X₃) (hx₃n : x₃ ∉ X₃) :
    ∃ F : ThreeWayFlower G v x₁ x₂ x₃,
      F.T ∪ F.A₂ ∪ F.A₃ = X₁ ∧ F.T ∪ F.A₃ ∪ F.A₁ = X₂ ∧ F.T ∪ F.A₁ ∪ F.A₂ = X₃ := by
  have hG' := (isPlanarCircuit_iff_edgeFinsetOn G).mp hG
  have hX₁' := (isCritical_iff_edgeFinsetOn G X₁).mp hX₁
  have hX₂' := (isCritical_iff_edgeFinsetOn G X₂).mp hX₂
  have hX₃' := (isCritical_iff_edgeFinsetOn G X₃).mp hX₃
  have hnbrs_231 : G.neighborFinset v = {x₂, x₃, x₁} := by
    rw [hnbrs]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
      fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
  have hnbrs_312 : G.neighborFinset v = {x₃, x₁, x₂} := by
    rw [hnbrs]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
      fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
  let T := X₁ ∩ X₂ ∩ X₃
  have hTne : T.Nonempty := by
    by_cases h12g : 2 ≤ (X₁ ∩ X₂).card
    · exact triple_inter_nonempty_of_pair_ge_two hG hnbrs hX₁ hX₂ hX₃ hv₁ hv₂ hv₃
        hx₁₂ hx₁₃ hx₁n hx₂₁ hx₂n hx₃₁ hx₃₂ h12g
    · by_cases h23g : 2 ≤ (X₂ ∩ X₃).card
      · have hne := triple_inter_nonempty_of_pair_ge_two hG hnbrs_231 hX₂ hX₃ hX₁ hv₂ hv₃ hv₁
          hx₂₃ hx₂₁ hx₂n hx₃₂ hx₃n hx₁₂ hx₁₃ h23g
        obtain ⟨t, ht⟩ := hne
        exact ⟨t, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp ht).2, (Finset.mem_inter.mp (Finset.mem_inter.mp ht).1).1⟩,
          (Finset.mem_inter.mp (Finset.mem_inter.mp ht).1).2⟩⟩
      · by_cases h31g : 2 ≤ (X₃ ∩ X₁).card
        · have hne := triple_inter_nonempty_of_pair_ge_two hG hnbrs_312 hX₃ hX₁ hX₂ hv₃ hv₁ hv₂
            hx₃₁ hx₃₂ hx₃n hx₁₃ hx₁n hx₂₃ hx₂₁ h31g
          obtain ⟨t, ht⟩ := hne
          exact ⟨t, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp ht).1).2, (Finset.mem_inter.mp ht).2⟩,
            (Finset.mem_inter.mp (Finset.mem_inter.mp ht).1).1⟩⟩
        · exfalso
          have hi12 : X₁ ∩ X₂ = {x₃} := by
            have h1 : (X₁ ∩ X₂).card = 1 := by
              have hpos : 0 < (X₁ ∩ X₂).card := Finset.card_pos.mpr
                ⟨x₃, Finset.mem_inter.mpr ⟨hx₁₃, hx₂₃⟩⟩
              omega
            obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1
            have hmem : x₃ ∈ ({c} : Finset V) := hc ▸ Finset.mem_inter.mpr ⟨hx₁₃, hx₂₃⟩
            rw [← Finset.mem_singleton.mp hmem] at hc; exact hc
          have hi23 : X₂ ∩ X₃ = {x₁} := by
            have h1 : (X₂ ∩ X₃).card = 1 := by
              have hpos : 0 < (X₂ ∩ X₃).card := Finset.card_pos.mpr
                ⟨x₁, Finset.mem_inter.mpr ⟨hx₂₁, hx₃₁⟩⟩
              omega
            obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1
            have hmem : x₁ ∈ ({c} : Finset V) := hc ▸ Finset.mem_inter.mpr ⟨hx₂₁, hx₃₁⟩
            rw [← Finset.mem_singleton.mp hmem] at hc; exact hc
          have hi31 : X₃ ∩ X₁ = {x₂} := by
            have h1 : (X₃ ∩ X₁).card = 1 := by
              have hpos : 0 < (X₃ ∩ X₁).card := Finset.card_pos.mpr
                ⟨x₂, Finset.mem_inter.mpr ⟨hx₃₂, hx₁₂⟩⟩
              omega
            obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1
            have hmem : x₂ ∈ ({c} : Finset V) := hc ▸ Finset.mem_inter.mpr ⟨hx₃₂, hx₁₂⟩
            rw [← Finset.mem_singleton.mp hmem] at hc; exact hc
          let U := X₁ ∪ X₂ ∪ X₃
          have hU_card : U.card + 3 = X₁.card + X₂.card + X₃.card := by
            have hc12 : (X₁ ∪ X₂).card + 1 = X₁.card + X₂.card := by
              have := Finset.card_union_add_card_inter X₁ X₂
              rw [hi12, Finset.card_singleton] at this; omega
            have hiU : (X₁ ∪ X₂) ∩ X₃ = {x₁, x₂} := by
              ext u; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
                Finset.mem_singleton]
              constructor
              · rintro ⟨h1 | h2, h3'⟩
                · have : u ∈ ({x₂} : Finset V) := hi31 ▸ Finset.mem_inter.mpr ⟨h3', h1⟩
                  exact Or.inr (Finset.mem_singleton.mp this)
                · have : u ∈ ({x₁} : Finset V) := hi23 ▸ Finset.mem_inter.mpr ⟨h2, h3'⟩
                  exact Or.inl (Finset.mem_singleton.mp this)
              · rintro (rfl | rfl)
                · exact ⟨Or.inr hx₂₁, hx₃₁⟩
                · exact ⟨Or.inl hx₁₂, hx₃₂⟩
            have hc123 := Finset.card_union_add_card_inter (X₁ ∪ X₂) X₃
            rw [hiU, Finset.card_pair h12] at hc123
            change U.card + 2 = (X₁ ∪ X₂).card + X₃.card at hc123
            omega
          have hdisj_e : ∀ {A B : Finset V}, (A ∩ B).card ≤ 1 →
              Disjoint (G.edgeFinsetOn A) (G.edgeFinsetOn B) := by
            intro A B hle1
            rw [Finset.disjoint_left]; intro e heA heB
            induction e using Sym2.inductionOn with
            | _ a b =>
              obtain ⟨hab, haA, hbA⟩ := edgeFinsetOn_mk_mem.mp heA
              obtain ⟨_, haB, hbB⟩ := edgeFinsetOn_mk_mem.mp heB
              have hsub : ({a, b} : Finset V) ⊆ A ∩ B := by
                intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
                · exact Finset.mem_inter.mpr ⟨haA, haB⟩
                · rw [Finset.mem_singleton.mp ht']; exact Finset.mem_inter.mpr ⟨hbA, hbB⟩
              have h2 := Finset.card_pair hab.ne ▸ Finset.card_le_card hsub
              omega
          have he12 : Disjoint (G.edgeFinsetOn X₁) (G.edgeFinsetOn X₂) :=
            hdisj_e (by rw [hi12, Finset.card_singleton])
          have he23 : Disjoint (G.edgeFinsetOn X₂) (G.edgeFinsetOn X₃) :=
            hdisj_e (by rw [hi23, Finset.card_singleton])
          have he31 : Disjoint (G.edgeFinsetOn X₃) (G.edgeFinsetOn X₁) :=
            hdisj_e (by rw [hi31, Finset.card_singleton])
          let EU := G.edgeFinsetOn X₁ ∪ G.edgeFinsetOn X₂ ∪ G.edgeFinsetOn X₃
          have hEU_sub : EU ⊆ G.edgeFinsetOn U := by
            intro e he
            induction e using Sym2.inductionOn with
            | _ a b =>
              simp only [EU, Finset.mem_union, edgeFinsetOn_mk_mem] at he
              rw [edgeFinsetOn_mk_mem]
              rcases he with (⟨hab, ha, hb⟩ | ⟨hab, ha, hb⟩) | ⟨hab, ha, hb⟩
              · exact ⟨hab, Finset.mem_union_left _ (Finset.mem_union_left _ ha),
                  Finset.mem_union_left _ (Finset.mem_union_left _ hb)⟩
              · exact ⟨hab, Finset.mem_union_left _ (Finset.mem_union_right _ ha),
                  Finset.mem_union_left _ (Finset.mem_union_right _ hb)⟩
              · exact ⟨hab, Finset.mem_union_right _ ha, Finset.mem_union_right _ hb⟩
          have hEU_card : EU.card = 2 * U.card - 3 := by
            have hd3 : Disjoint (G.edgeFinsetOn X₁ ∪ G.edgeFinsetOn X₂) (G.edgeFinsetOn X₃) :=
              Finset.disjoint_union_left.mpr ⟨he31.symm, he23⟩
            rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint he12,
              hX₁'.2.2, hX₂'.2.2, hX₃'.2.2]
            omega
          have hvU : v ∉ U := by simp [U, hv₁, hv₂, hv₃]
          have hU_ne : U ≠ Finset.univ := fun hEq ↦ hvU (hEq.symm ▸ Finset.mem_univ v)
          have hU2 : 2 ≤ U.card := by omega
          have hU_le := hG'.2.2 U hU_ne hU2
          have hEU_le := Finset.card_le_card hEU_sub
          have hU_crit : G.IsCritical U :=
            (isCritical_iff_edgeFinsetOn G U).mpr ⟨hU_ne, hU2, by omega⟩
          have hU_eq : U = ({v} : Finset V)ᶜ := by
            by_contra hne
            apply hG.not_isCritical_of_nbrs_subset hU_crit hvU hne
            rw [hnbrs]; intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl
            · exact Finset.mem_union_right _ hx₃₁
            · exact Finset.mem_union_right _ hx₃₂
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx₁₃)
          have hEU_eq : EU = G.edgeFinsetOn U :=
            Finset.eq_of_subset_of_card_le hEU_sub (by omega)
          have hedge_cov : ∀ a b : V, G.Adj a b → a ≠ v → b ≠ v →
              (a ∈ X₁ ∧ b ∈ X₁) ∨ (a ∈ X₂ ∧ b ∈ X₂) ∨ (a ∈ X₃ ∧ b ∈ X₃) := by
            intro a b hab hav hbv
            have haU : a ∈ U := hU_eq.symm ▸ Finset.mem_compl.mpr (by simp [hav])
            have hbU : b ∈ U := hU_eq.symm ▸ Finset.mem_compl.mpr (by simp [hbv])
            have he : s(a, b) ∈ EU := hEU_eq.symm ▸ edgeFinsetOn_mk_mem.mpr ⟨hab, haU, hbU⟩
            simp only [EU, Finset.mem_union, edgeFinsetOn_mk_mem] at he
            rcases he with (⟨_, ha, hb⟩ | ⟨_, ha, hb⟩) | ⟨_, ha, hb⟩
            · exact Or.inl ⟨ha, hb⟩
            · exact Or.inr (Or.inl ⟨ha, hb⟩)
            · exact Or.inr (Or.inr ⟨ha, hb⟩)
          have hUcard_eq : U.card = Fintype.card V - 1 := by
            rw [hU_eq, Finset.card_compl, Finset.card_singleton]
          by_cases h1 : 3 ≤ X₁.card
          · exact not_threeConn_of_disjoint_petal_ge_three h3 hnbrs h12 h23 h31 hv₁
              hx₁₂ hx₁₃ hx₁n hx₂₃ hx₂₁ hx₂n hx₃₁ hx₃₂ hx₃n hi12 hi31 hU_eq hedge_cov h1
          · by_cases h2 : 3 ≤ X₂.card
            · exact not_threeConn_of_disjoint_petal_ge_three h3 hnbrs_231 h23 h31 h12 hv₂
                hx₂₃ hx₂₁ hx₂n hx₃₁ hx₃₂ hx₃n hx₁₂ hx₁₃ hx₁n hi23 hi12
                (by
                  rw [← hU_eq]; ext u; simp only [U, Finset.mem_union]
                  exact ⟨fun h ↦ by rcases h with (h | h) | h <;> simp [h],
                    fun h ↦ by rcases h with (h | h) | h <;> simp [h]⟩)
                (fun a b hab hav hbv ↦ by
                  rcases hedge_cov a b hab hav hbv with h' | h' | h'
                  · exact Or.inr (Or.inr h')
                  · exact Or.inl h'
                  · exact Or.inr (Or.inl h')) h2
            · have h3c : 3 ≤ X₃.card := by omega
              exact not_threeConn_of_disjoint_petal_ge_three h3 hnbrs_312 h31 h12 h23 hv₃
                hx₃₁ hx₃₂ hx₃n hx₁₂ hx₁₃ hx₁n hx₂₃ hx₂₁ hx₂n hi31 hi23
                (by
                  rw [← hU_eq]; ext u; simp only [U, Finset.mem_union]
                  exact ⟨fun h ↦ by rcases h with (h | h) | h <;> simp [h],
                    fun h ↦ by rcases h with (h | h) | h <;> simp [h]⟩)
                (fun a b hab hav hbv ↦ by
                  rcases hedge_cov a b hab hav hbv with h' | h' | h'
                  · exact Or.inr (Or.inl h')
                  · exact Or.inr (Or.inr h')
                  · exact Or.inl h') h3c
  obtain ⟨t₀, ht₀⟩ := hTne
  have ht₁ : t₀ ∈ X₁ := (Finset.mem_inter.mp (Finset.mem_inter.mp ht₀).1).1
  have ht₂ : t₀ ∈ X₂ := (Finset.mem_inter.mp (Finset.mem_inter.mp ht₀).1).2
  have ht₃ : t₀ ∈ X₃ := (Finset.mem_inter.mp ht₀).2
  have h12_ge2 : 2 ≤ (X₁ ∩ X₂).card := by
    have hne : t₀ ≠ x₃ := fun h ↦ hx₃n (h ▸ ht₃)
    have hsub : ({t₀, x₃} : Finset V) ⊆ X₁ ∩ X₂ := by
      intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact Finset.mem_inter.mpr ⟨ht₁, ht₂⟩
      · rw [Finset.mem_singleton.mp hu']; exact Finset.mem_inter.mpr ⟨hx₁₃, hx₂₃⟩
    exact Finset.card_pair hne ▸ Finset.card_le_card hsub
  have h23_ge2 : 2 ≤ (X₂ ∩ X₃).card := by
    have hne : t₀ ≠ x₁ := fun h ↦ hx₁n (h ▸ ht₁)
    have hsub : ({t₀, x₁} : Finset V) ⊆ X₂ ∩ X₃ := by
      intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact Finset.mem_inter.mpr ⟨ht₂, ht₃⟩
      · rw [Finset.mem_singleton.mp hu']; exact Finset.mem_inter.mpr ⟨hx₂₁, hx₃₁⟩
    exact Finset.card_pair hne ▸ Finset.card_le_card hsub
  have h31_ge2 : 2 ≤ (X₃ ∩ X₁).card := by
    have hne : t₀ ≠ x₂ := fun h ↦ hx₂n (h ▸ ht₂)
    have hsub : ({t₀, x₂} : Finset V) ⊆ X₃ ∩ X₁ := by
      intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact Finset.mem_inter.mpr ⟨ht₃, ht₁⟩
      · rw [Finset.mem_singleton.mp hu']; exact Finset.mem_inter.mpr ⟨hx₃₂, hx₁₂⟩
    exact Finset.card_pair hne ▸ Finset.card_le_card hsub
  have hu12_ne : X₁ ∪ X₂ ≠ Finset.univ := fun hU ↦ by
    rcases Finset.mem_union.mp (hU.symm ▸ Finset.mem_univ v) with h1 | h2
    · exact hv₁ h1
    · exact hv₂ h2
  have hu23_ne : X₂ ∪ X₃ ≠ Finset.univ := fun hU ↦ by
    rcases Finset.mem_union.mp (hU.symm ▸ Finset.mem_univ v) with h2 | h3'
    · exact hv₂ h2
    · exact hv₃ h3'
  have hu31_ne : X₃ ∪ X₁ ≠ Finset.univ := fun hU ↦ by
    rcases Finset.mem_union.mp (hU.symm ▸ Finset.mem_univ v) with h3' | h1
    · exact hv₃ h3'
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
  have hno12 := crossEdgeFinset_eq_empty_iff.mp (Finset.card_eq_zero.mp hcross12)
  have hno23 := crossEdgeFinset_eq_empty_iff.mp (Finset.card_eq_zero.mp hcross23)
  have hno31 := crossEdgeFinset_eq_empty_iff.mp (Finset.card_eq_zero.mp hcross31)
  have hT_crit : G.IsCritical T := by
    have hY_union : (X₂ ∩ X₃) ∪ (X₃ ∩ X₁) = X₃ := by
      ext u; simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨_, h3'⟩ | ⟨h3', _⟩) <;> exact h3'
      · intro hu3
        have huv : u ≠ v := fun h ↦ hv₃ (h ▸ hu3)
        rcases Finset.mem_union.mp (hu12_eq.symm ▸ Finset.mem_compl.mpr
          (Finset.notMem_singleton.mpr huv)) with h1 | h2
        · exact Or.inr ⟨hu3, h1⟩
        · exact Or.inl ⟨h2, hu3⟩
    have hY_inter : (X₂ ∩ X₃) ∩ (X₃ ∩ X₁) = T := by
      ext u; simp only [T, Finset.mem_inter]
      exact ⟨fun ⟨⟨h2, h3'⟩, _, h1⟩ ↦ ⟨⟨h1, h2⟩, h3'⟩, fun ⟨⟨h1, h2⟩, h3'⟩ ↦ ⟨⟨h2, h3'⟩, ⟨h3', h1⟩⟩⟩
    have hY_cross :
        (G.crossEdgeFinset ((X₂ ∩ X₃) \ (X₃ ∩ X₁)) ((X₃ ∩ X₁) \ (X₂ ∩ X₃))).card = 0 := by
      rw [Finset.card_eq_zero, crossEdgeFinset_eq_empty_iff]
      intro a ha b hb hab
      have ha2 := (Finset.mem_inter.mp (Finset.mem_sdiff.mp ha).1).1
      have ha3 := (Finset.mem_inter.mp (Finset.mem_sdiff.mp ha).1).2
      have ha1 : a ∉ X₁ := fun h1 ↦ (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mpr ⟨ha3, h1⟩)
      have hb3 := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hb).1).1
      have hb1 := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hb).1).2
      have hb2 : b ∉ X₂ := fun h2 ↦ (Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mpr ⟨h2, hb3⟩)
      exact hno12 b (Finset.mem_sdiff.mpr ⟨hb1, hb2⟩) a (Finset.mem_sdiff.mpr ⟨ha2, ha1⟩) hab.symm
    have hsub := G.card_edgeFinsetOn_union_add_inter (X₂ ∩ X₃) (X₃ ∩ X₁)
    rw [hY_union, hY_inter, hY_cross, add_zero, hX₃'.2.2,
      ((isCritical_iff_edgeFinsetOn G _).mp hi23_crit).2.2,
      ((isCritical_iff_edgeFinsetOn G _).mp hi31_crit).2.2] at hsub
    have hcard := Finset.card_union_add_card_inter (X₂ ∩ X₃) (X₃ ∩ X₁)
    rw [hY_union, hY_inter] at hcard
    have hTneU : T ≠ Finset.univ := fun hU ↦
      hv₁ (Finset.mem_inter.mp (Finset.mem_inter.mp (hU.symm ▸ Finset.mem_univ v)).1).1
    have hT2 : 2 ≤ T.card := by
      by_contra hlt
      have hT0 : (G.edgeFinsetOn T).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        induction e using Sym2.inductionOn with
        | _ a b =>
          obtain ⟨hab, ha, hb⟩ := edgeFinsetOn_mk_mem.mp he
          have hpair : ({a, b} : Finset V) ⊆ T := by
            intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
            · exact ha
            · rw [Finset.mem_singleton.mp ht']; exact hb
          have := Finset.card_pair hab.ne ▸ Finset.card_le_card hpair
          omega
      omega
    exact (isCritical_iff_edgeFinsetOn G T).mpr ⟨hTneU, hT2, by omega⟩
  let A₁ := ({v} : Finset V)ᶜ \ X₁
  let A₂ := ({v} : Finset V)ᶜ \ X₂
  let A₃ := ({v} : Finset V)ᶜ \ X₃
  have hA₁_eq : A₁ = (X₂ ∩ X₃) \ X₁ := by
    ext u; simp only [A₁, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_compl,
      Finset.mem_singleton]
    constructor
    · rintro ⟨huv, hu1⟩
      have hu12 := hu12_eq.symm ▸ Finset.mem_compl.mpr (Finset.notMem_singleton.mpr huv)
      have hu31 := hu31_eq.symm ▸ Finset.mem_compl.mpr (Finset.notMem_singleton.mpr huv)
      exact ⟨⟨(Finset.mem_union.mp hu12).resolve_left hu1,
        (Finset.mem_union.mp hu31).resolve_right hu1⟩, hu1⟩
    · rintro ⟨⟨hu2, _⟩, hu1⟩
      exact ⟨fun h ↦ hv₂ (h ▸ hu2), hu1⟩
  have hA₂_eq : A₂ = (X₃ ∩ X₁) \ X₂ := by
    ext u; simp only [A₂, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_compl,
      Finset.mem_singleton]
    constructor
    · rintro ⟨huv, hu2⟩
      have hu23 := hu23_eq.symm ▸ Finset.mem_compl.mpr (Finset.notMem_singleton.mpr huv)
      have hu12 := hu12_eq.symm ▸ Finset.mem_compl.mpr (Finset.notMem_singleton.mpr huv)
      exact ⟨⟨(Finset.mem_union.mp hu23).resolve_left hu2,
        (Finset.mem_union.mp hu12).resolve_right hu2⟩, hu2⟩
    · rintro ⟨⟨hu3, _⟩, hu2⟩
      exact ⟨fun h ↦ hv₃ (h ▸ hu3), hu2⟩
  have hA₃_eq : A₃ = (X₁ ∩ X₂) \ X₃ := by
    ext u; simp only [A₃, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_compl,
      Finset.mem_singleton]
    constructor
    · rintro ⟨huv, hu3⟩
      have hu31 := hu31_eq.symm ▸ Finset.mem_compl.mpr (Finset.notMem_singleton.mpr huv)
      have hu23 := hu23_eq.symm ▸ Finset.mem_compl.mpr (Finset.notMem_singleton.mpr huv)
      exact ⟨⟨(Finset.mem_union.mp hu31).resolve_left hu3,
        (Finset.mem_union.mp hu23).resolve_right hu3⟩, hu3⟩
    · rintro ⟨⟨hu1, _⟩, hu3⟩
      exact ⟨fun h ↦ hv₁ (h ▸ hu1), hu3⟩
  have hTA₁ : T ∪ A₁ = X₂ ∩ X₃ := by
    rw [hA₁_eq]; ext u; simp only [T, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases h1 : u ∈ X₁ <;> simp [h1]
  have hTA₂ : T ∪ A₂ = X₃ ∩ X₁ := by
    rw [hA₂_eq]; ext u; simp only [T, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases h2 : u ∈ X₂ <;> simp [h2, and_comm]
  have hTA₃ : T ∪ A₃ = X₁ ∩ X₂ := by
    rw [hA₃_eq]; ext u; simp only [T, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases h3' : u ∈ X₃ <;> simp [h3']
  have hX₁_eq : T ∪ A₂ ∪ A₃ = X₁ := by
    rw [hTA₂, hA₃_eq]; ext u; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro (⟨_, h1⟩ | ⟨⟨h1, _⟩, _⟩) <;> exact h1
    · intro h1
      have huv : u ≠ v := fun h ↦ hv₁ (h ▸ h1)
      rcases Finset.mem_union.mp (hu23_eq.symm ▸ Finset.mem_compl.mpr
        (Finset.notMem_singleton.mpr huv)) with h2 | h3'
      · by_cases h3'' : u ∈ X₃
        · exact Or.inl ⟨h3'', h1⟩
        · exact Or.inr ⟨⟨h1, h2⟩, h3''⟩
      · exact Or.inl ⟨h3', h1⟩
  have hX₂_eq : T ∪ A₃ ∪ A₁ = X₂ := by
    rw [hTA₃, hA₁_eq]; ext u; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro (⟨_, h2⟩ | ⟨⟨h2, _⟩, _⟩) <;> exact h2
    · intro h2
      have huv : u ≠ v := fun h ↦ hv₂ (h ▸ h2)
      rcases Finset.mem_union.mp (hu31_eq.symm ▸ Finset.mem_compl.mpr
        (Finset.notMem_singleton.mpr huv)) with h3' | h1
      · by_cases h1'' : u ∈ X₁
        · exact Or.inl ⟨h1'', h2⟩
        · exact Or.inr ⟨⟨h2, h3'⟩, h1''⟩
      · exact Or.inl ⟨h1, h2⟩
  have hX₃_eq : T ∪ A₁ ∪ A₂ = X₃ := by
    rw [hTA₁, hA₂_eq]; ext u; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro (⟨_, h3'⟩ | ⟨⟨h3', _⟩, _⟩) <;> exact h3'
    · intro h3'
      have huv : u ≠ v := fun h ↦ hv₃ (h ▸ h3')
      rcases Finset.mem_union.mp (hu12_eq.symm ▸ Finset.mem_compl.mpr
        (Finset.notMem_singleton.mpr huv)) with h1 | h2
      · by_cases h2'' : u ∈ X₂
        · exact Or.inl ⟨h2'', h3'⟩
        · exact Or.inr ⟨⟨h3', h1⟩, h2''⟩
      · exact Or.inl ⟨h2, h3'⟩
  refine ⟨{
    T := T, A₁ := A₁, A₂ := A₂, A₃ := A₃
    union_eq := by
      rw [hX₃_eq, hA₃_eq]; ext u
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_compl,
        Finset.mem_singleton]
      constructor
      · rintro (h3' | ⟨⟨h1, _⟩, _⟩)
        · exact fun h ↦ hv₃ (h ▸ h3')
        · exact fun h ↦ hv₁ (h ▸ h1)
      · intro huv
        by_cases h3' : u ∈ X₃
        · exact Or.inl h3'
        · have hu1 := (Finset.mem_union.mp
            (hu31_eq.symm ▸ Finset.mem_compl.mpr (by simp [huv]))).resolve_left h3'
          have hu2 := (Finset.mem_union.mp
            (hu23_eq.symm ▸ Finset.mem_compl.mpr (by simp [huv]))).resolve_right h3'
          exact Or.inr ⟨⟨hu1, hu2⟩, h3'⟩
    disj_T_A₁ := by
      rw [Finset.disjoint_left]; intro u huT huA
      exact (Finset.mem_sdiff.mp huA).2 (Finset.mem_inter.mp (Finset.mem_inter.mp huT).1).1
    disj_T_A₂ := by
      rw [Finset.disjoint_left]; intro u huT huA
      exact (Finset.mem_sdiff.mp huA).2 (Finset.mem_inter.mp (Finset.mem_inter.mp huT).1).2
    disj_T_A₃ := by
      rw [Finset.disjoint_left]; intro u huT huA
      exact (Finset.mem_sdiff.mp huA).2 (Finset.mem_inter.mp huT).2
    disj_A₁_A₂ := by
      rw [hA₁_eq, hA₂_eq, Finset.disjoint_left]; intro u hu1 hu2
      exact (Finset.mem_sdiff.mp hu1).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu2).1).2
    disj_A₂_A₃ := by
      rw [hA₂_eq, hA₃_eq, Finset.disjoint_left]; intro u hu2 hu3
      exact (Finset.mem_sdiff.mp hu2).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu3).1).2
    disj_A₃_A₁ := by
      rw [hA₃_eq, hA₁_eq, Finset.disjoint_left]; intro u hu3 hu1
      exact (Finset.mem_sdiff.mp hu3).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu1).1).2
    x₁_mem := by
      rw [hA₁_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hx₂₁, hx₃₁⟩, hx₁n⟩
    x₂_mem := by
      rw [hA₂_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hx₃₂, hx₁₂⟩, hx₂n⟩
    x₃_mem := by
      rw [hA₃_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hx₁₃, hx₂₃⟩, hx₃n⟩
    T_crit := hT_crit
    TA₁_crit := hTA₁.symm ▸ hi23_crit
    TA₂_crit := hTA₂.symm ▸ hi31_crit
    TA₃_crit := hTA₃.symm ▸ hi12_crit
    X₁_crit := hX₁_eq.symm ▸ hX₁
    X₂_crit := hX₂_eq.symm ▸ hX₂
    X₃_crit := hX₃_eq.symm ▸ hX₃
    no_edge_12 := by
      rw [hA₁_eq, hA₂_eq]; intro a ha b hb hadj
      exact hno12 b (Finset.mem_sdiff.mpr
        ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hb).1).2, (Finset.mem_sdiff.mp hb).2⟩)
        a (Finset.mem_sdiff.mpr
        ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp ha).1).1, (Finset.mem_sdiff.mp ha).2⟩)
        hadj.symm
    no_edge_23 := by
      rw [hA₂_eq, hA₃_eq]; intro a ha b hb hadj
      exact hno23 b (Finset.mem_sdiff.mpr
        ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hb).1).2, (Finset.mem_sdiff.mp hb).2⟩)
        a (Finset.mem_sdiff.mpr
        ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp ha).1).1, (Finset.mem_sdiff.mp ha).2⟩)
        hadj.symm
    no_edge_31 := by
      rw [hA₃_eq, hA₁_eq]; intro a ha b hb hadj
      exact hno31 b (Finset.mem_sdiff.mpr
        ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hb).1).2, (Finset.mem_sdiff.mp hb).2⟩)
        a (Finset.mem_sdiff.mpr
        ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp ha).1).1, (Finset.mem_sdiff.mp ha).2⟩)
        hadj.symm
  }, hX₁_eq, hX₂_eq, hX₃_eq⟩

/-- An inclusion-minimal critical set `X` avoiding `v` and `x₁` while containing `x₂` and `x₃`. -/
def IsMinPetal (G : SimpleGraph V) (v x₁ x₂ x₃ : V) (X : Finset V) : Prop :=
  G.IsCritical X ∧ v ∉ X ∧ x₂ ∈ X ∧ x₃ ∈ X ∧ x₁ ∉ X ∧
    ∀ W : Finset V, G.IsCritical W → W ⊆ X → x₂ ∈ W → x₃ ∈ W → W = X

/-- Every non-circuit-admissible degree-$3$ vertex admits a `ThreeWayFlower` whose three petals
`T ∪ A₂ ∪ A₃`, `T ∪ A₃ ∪ A₁`, `T ∪ A₁ ∪ A₂` are all inclusion-minimal. -/
theorem exists_minimal_threeWayFlower {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) (h3 : G.IsVertexConnected 3) (h5 : 5 ≤ Fintype.card V)
    {v x₁ x₂ x₃ : V} (hdeg : G.degree v = 3) (hnotadm : ¬ G.IsCircuitAdm v)
    (h12 : x₁ ≠ x₂) (h23 : x₂ ≠ x₃) (h31 : x₃ ≠ x₁)
    (hnbrs : G.neighborFinset v = {x₁, x₂, x₃}) :
    ∃ F : ThreeWayFlower G v x₁ x₂ x₃,
      IsMinPetal G v x₁ x₂ x₃ (F.T ∪ F.A₂ ∪ F.A₃) ∧
      IsMinPetal G v x₂ x₃ x₁ (F.T ∪ F.A₃ ∪ F.A₁) ∧
      IsMinPetal G v x₃ x₁ x₂ (F.T ∪ F.A₁ ∪ F.A₂) := by
  classical
  obtain ⟨F₀⟩ := hG.exists_threeWayFlower h3 h5 hdeg hnotadm h12 h23 h31 hnbrs
  have hmin : ∀ {a b c : V} {X₀ : Finset V},
      G.IsCritical X₀ → v ∉ X₀ → b ∈ X₀ → c ∈ X₀ → a ∉ X₀ →
      ∃ X : Finset V, IsMinPetal G v a b c X := by
    intro a b c X₀ hX₀ hv₀ hb₀ hc₀ ha₀
    let P : ℕ → Prop := fun n ↦
      ∃ X : Finset V, X.card = n ∧ G.IsCritical X ∧ v ∉ X ∧ b ∈ X ∧ c ∈ X ∧ a ∉ X
    have hex : ∃ n, P n := ⟨X₀.card, X₀, rfl, hX₀, hv₀, hb₀, hc₀, ha₀⟩
    obtain ⟨X, hXc, hX, hvX, hbX, hcX, haX⟩ := Nat.find_spec hex
    refine ⟨X, hX, hvX, hbX, hcX, haX, fun W hW hWX hbW hcW ↦ ?_⟩
    have hle : Nat.find hex ≤ W.card :=
      Nat.find_min' hex ⟨W, rfl, hW, fun h ↦ hvX (hWX h), hbW, hcW, fun h ↦ haX (hWX h)⟩
    exact Finset.eq_of_subset_of_card_le hWX (by omega)
  have hmem_F₀ : ∀ {S : Finset V}, S ⊆ F₀.T ∪ F₀.A₁ ∪ F₀.A₂ ∪ F₀.A₃ → v ∉ S := fun hS hvS ↦ by
    have hv' : v ∈ ({v} : Finset V)ᶜ := F₀.union_eq ▸ hS hvS
    simp at hv'
  have hX₁_v : v ∉ F₀.T ∪ F₀.A₂ ∪ F₀.A₃ := hmem_F₀ (fun u hu ↦ by
    simp only [Finset.mem_union] at hu ⊢; rcases hu with (h | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h)
  have hX₂_v : v ∉ F₀.T ∪ F₀.A₃ ∪ F₀.A₁ := hmem_F₀ (fun u hu ↦ by
    simp only [Finset.mem_union] at hu ⊢; rcases hu with (h | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inr h
    · exact Or.inl (Or.inl (Or.inr h)))
  have hX₃_v : v ∉ F₀.T ∪ F₀.A₁ ∪ F₀.A₂ := hmem_F₀ (fun u hu ↦ by
    simp only [Finset.mem_union] at hu ⊢; rcases hu with (h | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h))
  obtain ⟨X₁, hmin₁⟩ := hmin F₀.X₁_crit hX₁_v
    (Finset.mem_union_left _ (Finset.mem_union_right _ F₀.x₂_mem))
    (Finset.mem_union_right _ F₀.x₃_mem)
    (fun h ↦ by
      simp only [Finset.mem_union] at h; rcases h with (h | h) | h
      · exact Finset.disjoint_left.mp F₀.disj_T_A₁ h F₀.x₁_mem
      · exact Finset.disjoint_left.mp F₀.disj_A₁_A₂ F₀.x₁_mem h
      · exact Finset.disjoint_left.mp F₀.disj_A₃_A₁ h F₀.x₁_mem)
  obtain ⟨X₂, hmin₂⟩ := hmin F₀.X₂_crit hX₂_v
    (Finset.mem_union_left _ (Finset.mem_union_right _ F₀.x₃_mem))
    (Finset.mem_union_right _ F₀.x₁_mem)
    (fun h ↦ by
      simp only [Finset.mem_union] at h; rcases h with (h | h) | h
      · exact Finset.disjoint_left.mp F₀.disj_T_A₂ h F₀.x₂_mem
      · exact Finset.disjoint_left.mp F₀.disj_A₂_A₃ F₀.x₂_mem h
      · exact Finset.disjoint_left.mp F₀.disj_A₁_A₂ h F₀.x₂_mem)
  obtain ⟨X₃, hmin₃⟩ := hmin F₀.X₃_crit hX₃_v
    (Finset.mem_union_left _ (Finset.mem_union_right _ F₀.x₁_mem))
    (Finset.mem_union_right _ F₀.x₂_mem)
    (fun h ↦ by
      simp only [Finset.mem_union] at h; rcases h with (h | h) | h
      · exact Finset.disjoint_left.mp F₀.disj_T_A₃ h F₀.x₃_mem
      · exact Finset.disjoint_left.mp F₀.disj_A₃_A₁ F₀.x₃_mem h
      · exact Finset.disjoint_left.mp F₀.disj_A₂_A₃ h F₀.x₃_mem)
  obtain ⟨F, hF1, hF2, hF3⟩ := threeWayFlower_of_triples hG h3 h5 h12 h23 h31 hnbrs
    hmin₁.1 hmin₂.1 hmin₃.1 hmin₁.2.1 hmin₂.2.1 hmin₃.2.1
    hmin₁.2.2.1 hmin₁.2.2.2.1 hmin₁.2.2.2.2.1
    hmin₂.2.2.1 hmin₂.2.2.2.1 hmin₂.2.2.2.2.1
    hmin₃.2.2.1 hmin₃.2.2.2.1 hmin₃.2.2.2.2.1
  exact ⟨F, hF1.symm ▸ hmin₁, hF2.symm ▸ hmin₂, hF3.symm ▸ hmin₃⟩

/-- Helper: given a degree-$3$ vertex `u` with a known neighbor `r`, list its three distinct
neighbors with `r` first. -/
private lemma exists_other_two_neighbors {G : SimpleGraph V} [DecidableRel G.Adj]
    {u r : V} (hdeg : G.degree u = 3) (hur : G.Adj u r) :
    ∃ a b : V, r ≠ a ∧ a ≠ b ∧ b ≠ r ∧ G.neighborFinset u = {r, a, b} := by
  obtain ⟨p, q, s, hpq, hqs, hsp, hnbrs⟩ := exists_three_neighbors_of_degree_eq_three hdeg
  have hr : r ∈ ({p, q, s} : Finset V) := hnbrs ▸ (G.mem_neighborFinset u r).mpr hur
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨q, s, hpq, hqs, hsp, hnbrs⟩
  · refine ⟨p, s, hpq.symm, hsp.symm, hqs.symm, ?_⟩
    rw [hnbrs]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
      fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
  · refine ⟨p, q, hsp, hpq, hqs, ?_⟩
    rw [hnbrs]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
      fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩

/-- Helper for Petal Admissibility: when `Y = insert v X` meets all three petals of `w`'s flower,
a petal avoiding `v` yields a proper critical subset of `X` containing `{x₂, x₃}`. -/
private lemma kill_all_three_petals_meet {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) {v x₁ x₂ x₃ : V}
    (hnbrs : G.neighborFinset v = {x₁, x₂, x₃}) {X : Finset V}
    (hmin : IsMinPetal G v x₁ x₂ x₃ X) (hY : G.IsCritical (insert v X))
    {w : V} (hwY : w ∉ insert v X)
    {T P₁ P₂ P₃ : Finset V}
    (hunion : T ∪ P₁ ∪ P₂ ∪ P₃ = ({w} : Finset V)ᶜ)
    (hZ : G.IsCritical (T ∪ P₂ ∪ P₃))
    (hd12 : Disjoint P₁ P₂) (hd23 : Disjoint P₂ P₃) (hd31 : Disjoint P₃ P₁)
    (hdT1 : Disjoint T P₁)
    (hno23 : ∀ a ∈ P₂, ∀ b ∈ P₃, ¬ G.Adj a b)
    (hvP₁ : v ∉ P₁)
    (hm1 : (insert v X ∩ P₁).Nonempty)
    (hm2 : (insert v X ∩ P₂).Nonempty)
    (hm3 : (insert v X ∩ P₃).Nonempty) :
    False := by
  let Y := insert v X
  let Z := T ∪ P₂ ∪ P₃
  have hvw : v ≠ w := fun h ↦ hwY (h ▸ Finset.mem_insert_self v X)
  have hvU : v ∈ T ∪ P₁ ∪ P₂ ∪ P₃ := hunion.symm ▸ Finset.mem_compl.mpr (by simp [hvw])
  have hvZ : v ∈ Z := by
    simp only [Finset.mem_union] at hvU
    rcases hvU with ((h | h) | h) | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact (hvP₁ h).elim
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    · exact Finset.mem_union_right _ h
  obtain ⟨u₁, hu₁⟩ := hm1
  obtain ⟨u₂, hu₂⟩ := hm2
  obtain ⟨u₃, hu₃⟩ := hm3
  have hu₂_in : u₂ ∈ Y ∩ Z := Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp hu₂).1, Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_inter.mp hu₂).2)⟩
  have hu₃_in : u₃ ∈ Y ∩ Z := Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp hu₃).1, Finset.mem_union_right _ (Finset.mem_inter.mp hu₃).2⟩
  have hu23 : u₂ ≠ u₃ := fun h ↦
    Finset.disjoint_left.mp hd23 (Finset.mem_inter.mp hu₂).2 (h ▸ (Finset.mem_inter.mp hu₃).2)
  have hYZ2 : 2 ≤ (Y ∩ Z).card := by
    have hsub : ({u₂, u₃} : Finset V) ⊆ Y ∩ Z := by
      intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact hu₂_in
      · rw [Finset.mem_singleton.mp ht']; exact hu₃_in
    exact Finset.card_pair hu23 ▸ Finset.card_le_card hsub
  have hwZ : w ∉ Z := fun hwZ' ↦ by
    have hmem : w ∈ ({w} : Finset V)ᶜ := hunion ▸ by
      simp only [Z, Finset.mem_union] at hwZ' ⊢
      rcases hwZ' with (h | h) | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    simp at hmem
  have hYZu_ne : Y ∪ Z ≠ Finset.univ := fun hU ↦ by
    rcases Finset.mem_union.mp (hU.symm ▸ Finset.mem_univ w) with h1 | h2
    · exact hwY h1
    · exact hwZ h2
  have ⟨_, hYZ_crit, _⟩ := hY.union_and_inter hG hZ hYZ2 hYZu_ne
  have hYZ3 : 3 ≤ (Y ∩ Z).card := by
    by_contra hlt
    have hcard2 : (Y ∩ Z).card = 2 := by omega
    have hEq2 : Y ∩ Z = {u₂, u₃} := Finset.eq_of_subset_of_card_le (by
      intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact hu₂_in
      · rw [Finset.mem_singleton.mp ht']; exact hu₃_in)
      (by rw [Finset.card_pair hu23]; omega) |>.symm
    have hYZ' := (isCritical_iff_edgeFinsetOn G (Y ∩ Z)).mp hYZ_crit
    rw [hcard2] at hYZ'
    have hedge1 : (G.edgeFinsetOn {u₂, u₃}).card = 1 := hEq2 ▸ hYZ'.2.2
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (G.edgeFinsetOn {u₂, u₃}).card)
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨hab, ha, hb⟩ := edgeFinsetOn_mk_mem.mp he
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hab.ne rfl
      · exact hno23 _ (Finset.mem_inter.mp hu₂).2 _ (Finset.mem_inter.mp hu₃).2 hab
      · exact hno23 _ (Finset.mem_inter.mp hu₂).2 _ (Finset.mem_inter.mp hu₃).2 hab.symm
      · exact hab.ne rfl
  have hvYZ : v ∈ Y ∩ Z := Finset.mem_inter.mpr ⟨Finset.mem_insert_self v X, hvZ⟩
  have hd_ge2 := two_le_card_nbrs_in_critical hG hYZ_crit hYZ3 hvYZ
  change 2 ≤ (G.neighborFinset v ∩ (Y ∩ Z).erase v).card at hd_ge2
  have hnbr_sub : G.neighborFinset v ∩ (Y ∩ Z).erase v ⊆ {x₂, x₃} := by
    intro t ht
    have htN : t ∈ ({x₁, x₂, x₃} : Finset V) := hnbrs ▸ (Finset.mem_inter.mp ht).1
    have htY : t ∈ Y := (Finset.mem_inter.mp (Finset.mem_of_mem_erase (Finset.mem_inter.mp ht).2)).1
    have htv : t ≠ v := Finset.ne_of_mem_erase (Finset.mem_inter.mp ht).2
    have htX : t ∈ X := (Finset.mem_insert.mp htY).resolve_left htv
    simp only [Finset.mem_insert, Finset.mem_singleton] at htN ⊢
    rcases htN with rfl | rfl | rfl
    · exact (hmin.2.2.2.2.1 htX).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hd_le2 : (G.neighborFinset v ∩ (Y ∩ Z).erase v).card ≤ 2 :=
    (Finset.card_le_card hnbr_sub).trans Finset.card_le_two
  have h23 : x₂ ≠ x₃ := by
    intro heq
    have hcard : ({x₂, x₃} : Finset V).card ≤ 1 := by rw [heq]; simp
    have := Finset.card_le_card hnbr_sub; omega
  have hnbr_eq : G.neighborFinset v ∩ (Y ∩ Z).erase v = {x₂, x₃} :=
    Finset.eq_of_subset_of_card_le hnbr_sub (by rw [Finset.card_pair h23]; omega)
  have hd_eq2 : (G.neighborFinset v ∩ (Y ∩ Z).erase v).card = 2 := by omega
  have hW_crit := isCritical_erase_of_deg_two hYZ_crit hYZ3 hvYZ hd_eq2
  have hW_sub : (Y ∩ Z).erase v ⊆ X := fun t ht ↦
    (Finset.mem_insert.mp (Finset.mem_inter.mp (Finset.mem_of_mem_erase ht)).1).resolve_left
      (Finset.ne_of_mem_erase ht)
  have hx₂W : x₂ ∈ (Y ∩ Z).erase v :=
    (Finset.mem_inter.mp (hnbr_eq.symm ▸ Finset.mem_insert_self x₂ {x₃})).2
  have hx₃W : x₃ ∈ (Y ∩ Z).erase v :=
    (Finset.mem_inter.mp (hnbr_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₃))).2
  have hW_eq := hmin.2.2.2.2.2 _ hW_crit hW_sub hx₂W hx₃W
  have hu₁v : u₁ ≠ v := fun h ↦ hvP₁ (h ▸ (Finset.mem_inter.mp hu₁).2)
  have hu₁X : u₁ ∈ X := (Finset.mem_insert.mp (Finset.mem_inter.mp hu₁).1).resolve_left hu₁v
  have hu₁Z : u₁ ∈ Z := (Finset.mem_inter.mp (Finset.mem_of_mem_erase (hW_eq.symm ▸ hu₁X))).2
  have hu₁P₁ : u₁ ∈ P₁ := (Finset.mem_inter.mp hu₁).2
  simp only [Z, Finset.mem_union] at hu₁Z
  rcases hu₁Z with (h | h) | h
  · exact Finset.disjoint_left.mp hdT1 h hu₁P₁
  · exact Finset.disjoint_left.mp hd12 hu₁P₁ h
  · exact Finset.disjoint_left.mp hd31 h hu₁P₁

/-- Petal Admissibility Theorem: for any inclusion-minimal critical petal `X` around a degree-$3$
vertex `v` in a $3$-connected planar circuit on $\ge 5$ vertices, the complementary petal
`(insert v X)ᶜ` contains a circuit-admissible vertex. -/
theorem exists_isCircuitAdm_in_petal {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) (h3 : G.IsVertexConnected 3) (h5 : 5 ≤ Fintype.card V) :
    ∀ n : ℕ, ∀ {v x₁ x₂ x₃ : V} {X : Finset V},
      G.degree v = 3 → x₁ ≠ x₂ → x₂ ≠ x₃ → x₃ ≠ x₁ →
      G.neighborFinset v = {x₁, x₂, x₃} →
      IsMinPetal G v x₁ x₂ x₃ X →
      (insert v X)ᶜ.card = n →
      ∃ w ∈ (insert v X)ᶜ, G.IsCircuitAdm w := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v x₁ x₂ x₃ X hdeg h12 h23 h31 hnbrs hmin hncard
    let Y := insert v X
    let D := Yᶜ
    have hvx1 : G.Adj v x₁ := (G.mem_neighborFinset v x₁).mp (hnbrs.symm ▸ by simp)
    have hx₁Y : x₁ ∉ Y := by
      simp only [Y, Finset.mem_insert, not_or]; exact ⟨hvx1.ne', hmin.2.2.2.2.1⟩
    have hx₁D : x₁ ∈ D := Finset.mem_compl.mpr hx₁Y
    have hYne : Y ≠ Finset.univ := fun hU ↦ hx₁Y (hU.symm ▸ Finset.mem_univ x₁)
    have hdvX : (G.neighborFinset v ∩ X).card = 2 := by
      have hEq : G.neighborFinset v ∩ X = {x₂, x₃} := by
        rw [hnbrs]; ext t; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, htX⟩
          · exact (hmin.2.2.2.2.1 htX).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), hmin.2.2.1⟩
          · exact ⟨Or.inr (Or.inr rfl), hmin.2.2.2.1⟩
      rw [hEq, Finset.card_pair h23]
    have hY_crit : G.IsCritical Y := hmin.1.insert_degThree hmin.2.1 hdvX hYne
    have hD_pos : 1 ≤ D.card := Finset.card_pos.mpr ⟨x₁, hx₁D⟩
    by_cases hD1 : D.card = 1
    · -- Base case: `D = {x₁}`
      have hDeq : D = {x₁} := by
        obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hD1
        have hmem : x₁ ∈ ({c} : Finset V) := hc ▸ hx₁D
        rw [← Finset.mem_singleton.mp hmem] at hc; exact hc
      have hYeq : Y = ({x₁} : Finset V)ᶜ := by rw [← compl_compl Y, ← hDeq]
      have hdeg_x1 : G.degree x₁ = 3 := hG.isCritical_compl_singleton.mp (hYeq ▸ hY_crit)
      refine ⟨x₁, hx₁D, ?_⟩
      by_contra hnotadm
      obtain ⟨a, b, hva, hab, hbv, hnbrs_x1⟩ := exists_other_two_neighbors hdeg_x1 hvx1.symm
      obtain ⟨F⟩ := hG.exists_threeWayFlower h3 h5 hdeg_x1 hnotadm hva hab hbv hnbrs_x1
      let K := F.T ∪ F.A₁
      have hK_crit : G.IsCritical K := F.TA₁_crit
      have hT2 : 2 ≤ F.T.card := ((isCritical_iff_edgeFinsetOn G F.T).mp F.T_crit).2.1
      have hA1_pos : 1 ≤ F.A₁.card := Finset.card_pos.mpr ⟨v, F.x₁_mem⟩
      have hK3 : 3 ≤ K.card := by
        rw [Finset.card_union_of_disjoint F.disj_T_A₁]; omega
      have hvK : v ∈ K := Finset.mem_union_right _ F.x₁_mem
      have hx₁K : x₁ ∉ K := fun h ↦ by
        have hmem : x₁ ∈ ({x₁} : Finset V)ᶜ := F.union_eq ▸ by
          simp only [K, Finset.mem_union] at h ⊢
          rcases h with h1 | h2
          · exact Or.inl (Or.inl (Or.inl h1))
          · exact Or.inl (Or.inl (Or.inr h2))
        simp at hmem
      have haK : a ∉ K := fun h ↦ by
        simp only [K, Finset.mem_union] at h
        rcases h with h1 | h2
        · exact Finset.disjoint_left.mp F.disj_T_A₂ h1 F.x₂_mem
        · exact Finset.disjoint_left.mp F.disj_A₁_A₂ h2 F.x₂_mem
      have haX : a ∈ X := by
        have hax1 : a ≠ x₁ := fun h ↦ by
          have : G.Adj x₁ a := (G.mem_neighborFinset x₁ a).mp (hnbrs_x1.symm ▸ by simp)
          exact this.ne h.symm
        have haY : a ∈ Y := hYeq.symm ▸ Finset.mem_compl.mpr (by simp [hax1])
        exact (Finset.mem_insert.mp haY).resolve_left hva.symm
      have hd_ge2 := two_le_card_nbrs_in_critical hG hK_crit hK3 hvK
      have hsub : G.neighborFinset v ∩ K.erase v ⊆ {x₂, x₃} := by
        intro t ht
        have htN : t ∈ ({x₁, x₂, x₃} : Finset V) := hnbrs ▸ (Finset.mem_inter.mp ht).1
        have htK : t ∈ K := Finset.mem_of_mem_erase (Finset.mem_inter.mp ht).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at htN ⊢
        rcases htN with rfl | rfl | rfl
        · exact (hx₁K htK).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hd_le2 : (G.neighborFinset v ∩ K.erase v).card ≤ 2 :=
        (Finset.card_le_card hsub).trans Finset.card_le_two
      have hnbr_eq : G.neighborFinset v ∩ K.erase v = {x₂, x₃} :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair h23]; omega)
      have hW_crit := isCritical_erase_of_deg_two hK_crit hK3 hvK (by omega)
      have hW_sub : K.erase v ⊆ X := fun t ht ↦ by
        have htv : t ≠ v := Finset.ne_of_mem_erase ht
        have htx1 : t ≠ x₁ := fun h ↦ hx₁K (h ▸ Finset.mem_of_mem_erase ht)
        have htY : t ∈ Y := hYeq.symm ▸ Finset.mem_compl.mpr (by simp [htx1])
        exact (Finset.mem_insert.mp htY).resolve_left htv
      have hx₂W : x₂ ∈ K.erase v :=
        (Finset.mem_inter.mp (hnbr_eq.symm ▸ Finset.mem_insert_self x₂ {x₃})).2
      have hx₃W : x₃ ∈ K.erase v :=
        (Finset.mem_inter.mp (hnbr_eq.symm ▸
          Finset.mem_insert_of_mem (Finset.mem_singleton_self x₃))).2
      have hW_eq := hmin.2.2.2.2.2 _ hW_crit hW_sub hx₂W hx₃W
      exact haK (Finset.mem_of_mem_erase (hW_eq.symm ▸ haX))
    · -- Inductive step: `2 ≤ D.card`
      change D.card = n at hncard
      have hD2 : 2 ≤ D.card := by omega
      have hcnt := hY_crit.compl_counting hG hD2
      change (G.edgeFinsetOn D).card + (G.crossEdgeFinset D Y).card = 2 * D.card + 1 ∧
        4 ≤ (G.crossEdgeFinset D Y).card ∧
        (G.crossEdgeFinset D Y).card - 2 ≤ (D.filter fun u ↦ G.degree u = 3).card at hcnt
      have hw_ex : ∃ w ∈ D, G.degree w = 3 := by
        obtain ⟨w, hw⟩ := Finset.card_pos.mp
          (by omega : 0 < (D.filter fun u ↦ G.degree u = 3).card)
        exact ⟨w, (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩
      obtain ⟨w, hwD, hdeg_w⟩ := hw_ex
      by_cases hwadm : G.IsCircuitAdm w
      · exact ⟨w, hwD, hwadm⟩
      · obtain ⟨y₁, y₂, y₃, hy12, hy23, hy31, hnbrs_w⟩ :=
          exists_three_neighbors_of_degree_eq_three hdeg_w
        obtain ⟨F, hmin1, hmin2, hmin3⟩ := exists_minimal_threeWayFlower hG h3 h5 hdeg_w hwadm
          hy12 hy23 hy31 hnbrs_w
        have hA_compl : ∀ {P Z : Finset V},
            P ∪ Z = ({w} : Finset V)ᶜ → Disjoint P Z → (insert w Z)ᶜ = P := by
          intro P Z hPZ hdisj
          ext u; simp only [Finset.mem_compl, Finset.mem_insert, not_or]
          constructor
          · rintro ⟨huw, huZ⟩
            have hu := hPZ.symm ▸ Finset.mem_compl.mpr (by simp [huw] : u ∉ ({w} : Finset V))
            exact (Finset.mem_union.mp hu).resolve_right huZ
          · intro huP
            have huw : u ≠ w := fun h ↦ by
              have : u ∈ ({w} : Finset V)ᶜ := hPZ ▸ Finset.mem_union_left _ huP
              simp [h] at this
            exact ⟨huw, Finset.disjoint_left.mp hdisj huP⟩
        have hA1_eq : (insert w (F.T ∪ F.A₂ ∪ F.A₃))ᶜ = F.A₁ :=
          hA_compl (by
            rw [← F.union_eq]; ext u; simp only [Finset.mem_union]
            exact ⟨fun h ↦ by rcases h with h | (h | h) | h <;> simp [h],
              fun h ↦ by rcases h with ((h | h) | h) | h <;> simp [h]⟩)
            (by
              rw [Finset.disjoint_left]; intro u hu1 huZ
              simp only [Finset.mem_union] at huZ
              rcases huZ with (h | h) | h
              · exact Finset.disjoint_left.mp F.disj_T_A₁ h hu1
              · exact Finset.disjoint_left.mp F.disj_A₁_A₂ hu1 h
              · exact Finset.disjoint_left.mp F.disj_A₃_A₁ h hu1)
        have hA2_eq : (insert w (F.T ∪ F.A₃ ∪ F.A₁))ᶜ = F.A₂ :=
          hA_compl (by
            rw [← F.union_eq]; ext u; simp only [Finset.mem_union]
            exact ⟨fun h ↦ by rcases h with h | (h | h) | h <;> simp [h],
              fun h ↦ by rcases h with ((h | h) | h) | h <;> simp [h]⟩)
            (by
              rw [Finset.disjoint_left]; intro u hu2 huZ
              simp only [Finset.mem_union] at huZ
              rcases huZ with (h | h) | h
              · exact Finset.disjoint_left.mp F.disj_T_A₂ h hu2
              · exact Finset.disjoint_left.mp F.disj_A₂_A₃ hu2 h
              · exact Finset.disjoint_left.mp F.disj_A₁_A₂ h hu2)
        have hA3_eq : (insert w (F.T ∪ F.A₁ ∪ F.A₂))ᶜ = F.A₃ :=
          hA_compl (by
            rw [← F.union_eq]; ext u; simp only [Finset.mem_union]
            exact ⟨fun h ↦ by rcases h with h | (h | h) | h <;> simp [h],
              fun h ↦ by rcases h with ((h | h) | h) | h <;> simp [h]⟩)
            (by
              rw [Finset.disjoint_left]; intro u hu3 huZ
              simp only [Finset.mem_union] at huZ
              rcases huZ with (h | h) | h
              · exact Finset.disjoint_left.mp F.disj_T_A₃ h hu3
              · exact Finset.disjoint_left.mp F.disj_A₃_A₁ hu3 h
              · exact Finset.disjoint_left.mp F.disj_A₂_A₃ h hu3)
        have hw_not_A : ∀ {P : Finset V}, P ⊆ ({w} : Finset V)ᶜ → w ∉ P := fun hP hwP ↦ by
          have := hP hwP; simp at this
        have hlt_of_disj : ∀ {P : Finset V}, P ⊆ ({w} : Finset V)ᶜ → Disjoint Y P →
            P ⊆ D ∧ P.card < n := by
          intro P hPc hdisj
          have hPD : P ⊆ D := fun u huP ↦ Finset.mem_compl.mpr (Finset.disjoint_right.mp hdisj huP)
          have hsub : P ⊆ D.erase w := fun u huP ↦
            Finset.mem_erase.mpr ⟨fun h ↦ hw_not_A hPc (h ▸ huP), hPD huP⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hwD] at hle
          exact ⟨hPD, by omega⟩
        have hA1_c : F.A₁ ⊆ ({w} : Finset V)ᶜ := fun u hu ↦ F.union_eq ▸ by simp [hu]
        have hA2_c : F.A₂ ⊆ ({w} : Finset V)ᶜ := fun u hu ↦ F.union_eq ▸ by simp [hu]
        have hA3_c : F.A₃ ⊆ ({w} : Finset V)ᶜ := fun u hu ↦ F.union_eq ▸ by simp [hu]
        by_cases hd1 : Disjoint Y F.A₁
        · obtain ⟨hsub, hlt⟩ := hlt_of_disj hA1_c hd1
          obtain ⟨u, hu, huadm⟩ := ih F.A₁.card hlt hdeg_w hy12 hy23 hy31 hnbrs_w hmin1
            (by rw [hA1_eq])
          exact ⟨u, hsub (hA1_eq ▸ hu), huadm⟩
        · by_cases hd2 : Disjoint Y F.A₂
          · obtain ⟨hsub, hlt⟩ := hlt_of_disj hA2_c hd2
            have hnbrs_231 : G.neighborFinset w = {y₂, y₃, y₁} := by
              rw [hnbrs_w]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
                fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
            obtain ⟨u, hu, huadm⟩ := ih F.A₂.card hlt hdeg_w hy23 hy31 hy12 hnbrs_231 hmin2
              (by rw [hA2_eq])
            exact ⟨u, hsub (hA2_eq ▸ hu), huadm⟩
          · by_cases hd3 : Disjoint Y F.A₃
            · obtain ⟨hsub, hlt⟩ := hlt_of_disj hA3_c hd3
              have hnbrs_312 : G.neighborFinset w = {y₃, y₁, y₂} := by
                rw [hnbrs_w]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
                  fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
              obtain ⟨u, hu, huadm⟩ := ih F.A₃.card hlt hdeg_w hy31 hy12 hy23 hnbrs_312 hmin3
                (by rw [hA3_eq])
              exact ⟨u, hsub (hA3_eq ▸ hu), huadm⟩
            · exfalso
              have hm1 : (Y ∩ F.A₁).Nonempty := Finset.not_disjoint_iff.mp hd1 |>
                fun ⟨u, h1, h2⟩ ↦ ⟨u, Finset.mem_inter.mpr ⟨h1, h2⟩⟩
              have hm2 : (Y ∩ F.A₂).Nonempty := Finset.not_disjoint_iff.mp hd2 |>
                fun ⟨u, h1, h2⟩ ↦ ⟨u, Finset.mem_inter.mpr ⟨h1, h2⟩⟩
              have hm3 : (Y ∩ F.A₃).Nonempty := Finset.not_disjoint_iff.mp hd3 |>
                fun ⟨u, h1, h2⟩ ↦ ⟨u, Finset.mem_inter.mpr ⟨h1, h2⟩⟩
              have hwY : w ∉ Y := Finset.mem_compl.mp hwD
              by_cases hv1 : v ∈ F.A₁
              · have hv2 : v ∉ F.A₂ := Finset.disjoint_left.mp F.disj_A₁_A₂ hv1
                have hunion2 : F.T ∪ F.A₂ ∪ F.A₃ ∪ F.A₁ = ({w} : Finset V)ᶜ := by
                  rw [← F.union_eq]; ext u; simp only [Finset.mem_union]
                  exact ⟨fun h ↦ by rcases h with ((h | h) | h) | h <;> simp [h],
                    fun h ↦ by rcases h with ((h | h) | h) | h <;> simp [h]⟩
                exact kill_all_three_petals_meet hG hnbrs hmin hY_crit hwY hunion2 F.X₂_crit
                  F.disj_A₂_A₃ F.disj_A₃_A₁ F.disj_A₁_A₂ F.disj_T_A₂
                  F.no_edge_31 hv2 hm2 hm3 hm1
              · exact kill_all_three_petals_meet hG hnbrs hmin hY_crit hwY F.union_eq F.X₁_crit
                  F.disj_A₁_A₂ F.disj_A₂_A₃ F.disj_A₃_A₁ F.disj_T_A₁
                  F.no_edge_23 hv1 hm1 hm2 hm3

/-- Every $3$-connected planar circuit on at least $5$ vertices contains a circuit-admissible
vertex avoiding any given edge `ab` and vertex `c`. -/
theorem IsPlanarCircuit.exists_isCircuitAdm_avoid_edge_vertex {G : SimpleGraph V}
    (hG : G.IsPlanarCircuit) (h3 : G.IsVertexConnected 3)
    (h5 : 5 ≤ Fintype.card V) {a b : V} (hab : G.Adj a b) (c : V) :
    ∃ w : V, G.IsCircuitAdm w ∧ w ∉ ({a, b, c} : Finset V) := by
  classical
  by_cases hall : ∀ v : V, G.degree v = 3 → G.IsCircuitAdm v
  · let V3 := Finset.univ.filter fun v : V ↦ G.degree v = 3
    have h4 : 4 ≤ V3.card := four_le_card_degree_three hG
    have hle3 : ({a, b, c} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le a {b, c}).trans
        (by have := Finset.card_le_two (a := b) (b := c); omega)
    have hne : (V3 \ {a, b, c}).Nonempty := by
      have hsub := Finset.card_sdiff_add_card_inter V3 {a, b, c}
      have hinter : (V3 ∩ {a, b, c}).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_right).trans hle3
      exact Finset.card_pos.mp (by omega)
    obtain ⟨w, hw⟩ := hne
    obtain ⟨hw3, hwn⟩ := Finset.mem_sdiff.mp hw
    exact ⟨w, hall w (Finset.mem_filter.mp hw3).2, hwn⟩
  · push Not at hall
    obtain ⟨v, hdeg_v, hnotadm⟩ := hall
    obtain ⟨x₁, x₂, x₃, h12, h23, h31, hnbrs⟩ := exists_three_neighbors_of_degree_eq_three hdeg_v
    obtain ⟨F, hmin1, hmin2, hmin3⟩ :=
      exists_minimal_threeWayFlower hG h3 h5 hdeg_v hnotadm h12 h23 h31 hnbrs
    have hA_compl : ∀ {P Z : Finset V},
        P ∪ Z = ({v} : Finset V)ᶜ → Disjoint P Z → (insert v Z)ᶜ = P := by
      intro P Z hPZ hdisj
      ext u; simp only [Finset.mem_compl, Finset.mem_insert, not_or]
      constructor
      · rintro ⟨huv, huZ⟩
        have hu := hPZ.symm ▸ Finset.mem_compl.mpr (by simp [huv] : u ∉ ({v} : Finset V))
        exact (Finset.mem_union.mp hu).resolve_right huZ
      · intro huP
        have huv : u ≠ v := fun h ↦ by
          have : u ∈ ({v} : Finset V)ᶜ := hPZ ▸ Finset.mem_union_left _ huP
          simp [h] at this
        exact ⟨huv, Finset.disjoint_left.mp hdisj huP⟩
    have hA1_eq : (insert v (F.T ∪ F.A₂ ∪ F.A₃))ᶜ = F.A₁ :=
      hA_compl (by
        rw [← F.union_eq]; ext u; simp only [Finset.mem_union]
        exact ⟨fun h ↦ by rcases h with h | (h | h) | h <;> simp [h],
          fun h ↦ by rcases h with ((h | h) | h) | h <;> simp [h]⟩)
        (by
          rw [Finset.disjoint_left]; intro u hu1 huZ
          simp only [Finset.mem_union] at huZ
          rcases huZ with (h | h) | h
          · exact Finset.disjoint_left.mp F.disj_T_A₁ h hu1
          · exact Finset.disjoint_left.mp F.disj_A₁_A₂ hu1 h
          · exact Finset.disjoint_left.mp F.disj_A₃_A₁ h hu1)
    have hA2_eq : (insert v (F.T ∪ F.A₃ ∪ F.A₁))ᶜ = F.A₂ :=
      hA_compl (by
        rw [← F.union_eq]; ext u; simp only [Finset.mem_union]
        exact ⟨fun h ↦ by rcases h with h | (h | h) | h <;> simp [h],
          fun h ↦ by rcases h with ((h | h) | h) | h <;> simp [h]⟩)
        (by
          rw [Finset.disjoint_left]; intro u hu2 huZ
          simp only [Finset.mem_union] at huZ
          rcases huZ with (h | h) | h
          · exact Finset.disjoint_left.mp F.disj_T_A₂ h hu2
          · exact Finset.disjoint_left.mp F.disj_A₂_A₃ hu2 h
          · exact Finset.disjoint_left.mp F.disj_A₁_A₂ h hu2)
    have hA3_eq : (insert v (F.T ∪ F.A₁ ∪ F.A₂))ᶜ = F.A₃ :=
      hA_compl (by
        rw [← F.union_eq]; ext u; simp only [Finset.mem_union]
        exact ⟨fun h ↦ by rcases h with h | (h | h) | h <;> simp [h],
          fun h ↦ by rcases h with ((h | h) | h) | h <;> simp [h]⟩)
        (by
          rw [Finset.disjoint_left]; intro u hu3 huZ
          simp only [Finset.mem_union] at huZ
          rcases huZ with (h | h) | h
          · exact Finset.disjoint_left.mp F.disj_T_A₃ h hu3
          · exact Finset.disjoint_left.mp F.disj_A₃_A₁ hu3 h
          · exact Finset.disjoint_left.mp F.disj_A₂_A₃ h hu3)
    have hnbrs_231 : G.neighborFinset v = {x₂, x₃, x₁} := by
      rw [hnbrs]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
        fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
    have hnbrs_312 : G.neighborFinset v = {x₃, x₁, x₂} := by
      rw [hnbrs]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
        fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
    obtain ⟨w₁, hw₁, hadm₁⟩ := exists_isCircuitAdm_in_petal hG h3 h5 _ hdeg_v h12 h23 h31
      hnbrs hmin1 rfl
    obtain ⟨w₂, hw₂, hadm₂⟩ := exists_isCircuitAdm_in_petal hG h3 h5 _ hdeg_v h23 h31 h12
      hnbrs_231 hmin2 rfl
    obtain ⟨w₃, hw₃, hadm₃⟩ := exists_isCircuitAdm_in_petal hG h3 h5 _ hdeg_v h31 h12 h23
      hnbrs_312 hmin3 rfl
    rw [hA1_eq] at hw₁
    rw [hA2_eq] at hw₂
    rw [hA3_eq] at hw₃
    by_cases h1 : w₁ ∉ ({a, b, c} : Finset V)
    · exact ⟨w₁, hadm₁, h1⟩
    · by_cases h2 : w₂ ∉ ({a, b, c} : Finset V)
      · exact ⟨w₂, hadm₂, h2⟩
      · by_cases h3' : w₃ ∉ ({a, b, c} : Finset V)
        · exact ⟨w₃, hadm₃, h3'⟩
        · exfalso
          push Not at h1 h2 h3'
          have hw12 : w₁ ≠ w₂ := fun h ↦ Finset.disjoint_left.mp F.disj_A₁_A₂ hw₁ (h ▸ hw₂)
          have hw23 : w₂ ≠ w₃ := fun h ↦ Finset.disjoint_left.mp F.disj_A₂_A₃ hw₂ (h ▸ hw₃)
          have hw31 : w₃ ≠ w₁ := fun h ↦ Finset.disjoint_left.mp F.disj_A₃_A₁ hw₃ (h ▸ hw₁)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3'
          rcases h1 with rfl | rfl | rfl <;>
            rcases h2 with rfl | rfl | rfl <;>
            rcases h3' with rfl | rfl | rfl
          all_goals first
            | exact hw12 rfl
            | exact hw23 rfl
            | exact hw31 rfl
            | exact F.no_edge_12 _ hw₁ _ hw₂ hab
            | exact F.no_edge_12 _ hw₁ _ hw₂ hab.symm
            | exact F.no_edge_23 _ hw₂ _ hw₃ hab
            | exact F.no_edge_23 _ hw₂ _ hw₃ hab.symm
            | exact F.no_edge_31 _ hw₃ _ hw₁ hab
            | exact F.no_edge_31 _ hw₃ _ hw₁ hab.symm

end CircuitAdmAvoid

end SimpleGraph
