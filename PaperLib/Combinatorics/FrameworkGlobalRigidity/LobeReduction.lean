module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.MShrinkLift

/-!
# Jackson–Jordán Lobe Reduction for Minimally $M$-Connected Graphs

This module proves **Jackson–Jordán Theorem 5.4** (Jackson–Jordán 2005,
*J. Combin. Theory Ser. B* 94(1), 1–29): every $3$-connected graph `G` on `|V| ≥ 5` vertices with
an edge `ab` that is minimally $M$-connected except possibly at `ab` (`G.IsMinMConnExcept a b`),
and any vertex `c`, admits a $3$-$M$-admissible vertex `w ∉ {a, b, c}`
(`SimpleGraph.exists_isThreeAdmM_avoid_edge_vertex_of_isMinMConnExcept`).
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.FrameworkGlobalRigidity (IsTwoSep)

section LobeReduction

universe u
variable {V : Type u}

private lemma card_coe_set {S : Finset V} : Fintype.card ↥(S : Set V) = S.card :=
  Fintype.card_of_subtype S fun _ ↦ Finset.mem_coe

private lemma edgeFinset_card_le_sq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.edgeFinset.card ≤ Fintype.card V * Fintype.card V := by
  have h1 := G.card_edgeFinset_le_card_choose_two
  rw [Nat.choose_two_right] at h1
  have h2 : Fintype.card V * (Fintype.card V - 1) ≤ Fintype.card V * Fintype.card V :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  omega

private lemma measure_lt_of_card_lt [Fintype V] {W : Type u} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hlt : Fintype.card W < Fintype.card V) :
    Fintype.card W ^ 3 + H.edgeFinset.card < Fintype.card V ^ 3 + G.edgeFinset.card := by
  have hsq : H.edgeFinset.card ≤ Fintype.card W * Fintype.card W := edgeFinset_card_le_sq
  have h1 : Fintype.card W + 1 ≤ Fintype.card V := hlt
  have hpow : (Fintype.card W + 1) ^ 3 ≤ Fintype.card V ^ 3 := Nat.pow_le_pow_left h1 3
  have hexp : (Fintype.card W + 1) ^ 3 =
      Fintype.card W ^ 3 + 3 * (Fintype.card W * Fintype.card W) + 3 * Fintype.card W + 1 := by
    ring
  omega

private lemma measure_deleteEdge_lt [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} (hab : G.Adj a b) :
    Fintype.card V ^ 3 + (G.deleteEdges {s(a, b)}).edgeFinset.card <
      Fintype.card V ^ 3 + G.edgeFinset.card := by
  have hlt : (G.deleteEdges {s(a, b)}).edgeFinset.card < G.edgeFinset.card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun e he ↦ ?_, fun heq ↦ ?_⟩
    · rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact SimpleGraph.edgeSet_mono (G.deleteEdges_le _) he
    · have hmem : s(a, b) ∈ (G.deleteEdges {s(a, b)}).edgeFinset :=
        heq ▸ SimpleGraph.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hab)
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges] at hmem
      exact hmem.2 (Set.mem_singleton _)
  omega

private lemma deleteEdge_isMinMConnected_of_isMinMConnExcept [Fintype V] {G : SimpleGraph V}
    {a b : V} (hmin : G.IsMinMConnExcept a b) (hKM : (G.deleteEdges {s(a, b)}).IsMConnected) :
    (G.deleteEdges {s(a, b)}).IsMinMConnected := by
  refine ⟨hKM, fun e he hdel ↦ ?_⟩
  rw [SimpleGraph.edgeSet_deleteEdges] at he
  have hne : e ≠ s(a, b) := fun h ↦ he.2 (Set.mem_singleton_iff.mpr h)
  have hle : (G.deleteEdges {s(a, b)}).deleteEdges {e} ≤ G.deleteEdges {e} := fun u v huv ↦ by
    obtain ⟨h1, h2⟩ := deleteEdges_adj.mp huv
    exact deleteEdges_adj.mpr ⟨G.deleteEdges_le _ h1, h2⟩
  exact hmin.2 e he.1 hne (hdel.of_le hle)

variable [Fintype V] [DecidableEq V]

private lemma not_isMAdm_left_of_isMinMConnExcept {G : SimpleGraph V} {a b : V}
    (hab : G.Adj a b) (hmin : G.IsMinMConnExcept a b) :
    ¬ (G.deleteEdges {s(a, b)}).IsMAdm a := by
  classical
  rintro ⟨x, y, hdeg, hax, hay, hxy, _, hredM⟩
  let K := G.deleteEdges {s(a, b)}
  rw [natCard_neighborSet_eq_degree] at hdeg
  have hsub : ({x, y} : Finset V) ⊆ K.neighborFinset a := by
    intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rw [K.mem_neighborFinset]; rcases ht with rfl | rfl <;> assumption
  have hcard_sdiff : (K.neighborFinset a \ {x, y}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, K.card_neighborFinset_eq_degree,
      Finset.card_pair hxy, hdeg]
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (K.neighborFinset a \ {x, y}).card)
  obtain ⟨huK, hunxy⟩ := Finset.mem_sdiff.mp hu
  have hauK : K.Adj a u := (K.mem_neighborFinset a u).mp huK
  have hauG : G.Adj a u := G.deleteEdges_le _ hauK
  have hne_ab : s(a, u) ≠ s(a, b) := (deleteEdges_adj.mp hauK).2
  have hux : u ≠ x := fun h ↦ hunxy (by simp [h])
  have huy : u ≠ y := fun h ↦ hunxy (by simp [h])
  have hub : u ≠ b := fun h ↦ hne_ab (by simp [h])
  have hxb : x ≠ b := fun h ↦ (deleteEdges_adj.mp hax).2 (by simp [h])
  have hyb : y ≠ b := fun h ↦ (deleteEdges_adj.mp hay).2 (by simp [h])
  let G' := G.deleteEdges {s(a, u)}
  have hG'ax : G'.Adj a x := deleteEdges_adj.mpr ⟨G.deleteEdges_le _ hax, fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hux h2.symm
    · exact hauG.ne h1⟩
  have hG'ay : G'.Adj a y := deleteEdges_adj.mpr ⟨G.deleteEdges_le _ hay, fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact huy h2.symm
    · exact hauG.ne h1⟩
  have hG'ab : G'.Adj a b := deleteEdges_adj.mpr ⟨hab, fun h ↦ hne_ab h.symm⟩
  have hdeg3 : 3 ≤ G'.degree a := by
    rw [← G'.card_neighborFinset_eq_degree]
    have hsub3 : ({x, y, b} : Finset V) ⊆ G'.neighborFinset a := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rw [G'.mem_neighborFinset]
      rcases ht with rfl | rfl | rfl <;> assumption
    have hcard3 : ({x, y, b} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hyb]; simp [hxy, hxb]
    exact hcard3 ▸ Finset.card_le_card hsub3
  have heq_red : G'.oneReduce a x y = K.oneReduce a x y := by
    ext r t
    simp only [oneReduce_adj, G', K, deleteEdges_adj, Set.mem_singleton_iff]
    constructor
    · rintro (⟨hG, _⟩ | h2)
      · refine Or.inl ⟨hG, fun h ↦ ?_⟩
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact r.2 h1
        · exact t.2 h2
      · exact Or.inr h2
    · rintro (⟨hG, _⟩ | h2)
      · refine Or.inl ⟨hG, fun h ↦ ?_⟩
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact r.2 h1
        · exact t.2 h2
      · exact Or.inr h2
  have hG'M : G'.IsMConnected :=
    isMConnected_of_oneReduce hdeg3 hG'ax hG'ay hxy (heq_red ▸ hredM)
  exact hmin.2 s(a, u) (G.mem_edgeSet.mpr hauG) hne_ab hG'M

private lemma not_isMAdm_right_of_isMinMConnExcept {G : SimpleGraph V} {a b : V}
    (hab : G.Adj a b) (hmin : G.IsMinMConnExcept a b) :
    ¬ (G.deleteEdges {s(a, b)}).IsMAdm b := by
  have heq : G.deleteEdges {s(a, b)} = G.deleteEdges {s(b, a)} := by rw [Sym2.eq_swap]
  rw [heq]
  exact not_isMAdm_left_of_isMinMConnExcept hab.symm hmin.symm

private lemma isThreeAdmM_of_deleteEdge_isThreeAdmM {G : SimpleGraph V} {a b w : V}
    (hmin : G.IsMinMConnExcept a b) (hwa : w ≠ a) (hwb : w ≠ b)
    (hadm : (G.deleteEdges {s(a, b)}).IsThreeAdmM w) : G.IsThreeAdmM w := by
  classical
  let K := G.deleteEdges {s(a, b)}
  obtain ⟨x, y, ⟨hdegK, hwxK, hwyK, hxy, hnxyK, hredM⟩, hred3⟩ := hadm
  have hleKG : K ≤ G := G.deleteEdges_le _
  have hnbr_eq : G.neighborSet w = K.neighborSet w := by
    ext t
    simp only [SimpleGraph.mem_neighborSet, K, deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ⟨h, fun h' ↦ ?_⟩, fun h ↦ h.1⟩
    rcases Sym2.eq_iff.mp h' with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hwa h1
    · exact hwb h1
  have hdegG : Nat.card (G.neighborSet w) = 3 := hnbr_eq ▸ hdegK
  have hwxG : G.Adj w x := hleKG hwxK
  have hwyG : G.Adj w y := hleKG hwyK
  by_cases hxyG : G.Adj x y
  · -- Must have `s(x, y) = s(a, b)`; pick the 3rd neighbor `u` of `w`
    have hs_eq : s(x, y) = s(a, b) := by
      by_contra hne
      exact hnxyK (deleteEdges_adj.mpr ⟨hxyG, hne⟩)
    rw [natCard_neighborSet_eq_degree] at hdegK
    have hsub : ({x, y} : Finset V) ⊆ K.neighborFinset w := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rw [K.mem_neighborFinset]; rcases ht with rfl | rfl <;> assumption
    have hcard_sdiff : (K.neighborFinset w \ {x, y}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, K.card_neighborFinset_eq_degree,
        Finset.card_pair hxy, hdegK]
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (K.neighborFinset w \ {x, y}).card)
    obtain ⟨huK, hunxy⟩ := Finset.mem_sdiff.mp hu
    have hwuK : K.Adj w u := (K.mem_neighborFinset w u).mp huK
    have hwuG : G.Adj w u := hleKG hwuK
    have hux : u ≠ x := fun h ↦ hunxy (by simp [h])
    have huy : u ≠ y := fun h ↦ hunxy (by simp [h])
    have hxu_ne_ab : s(x, u) ≠ s(a, b) := fun h ↦ by
      have h1 : s(x, u) = s(x, y) := h.trans hs_eq.symm
      rcases Sym2.eq_iff.mp h1 with ⟨_, h2⟩ | ⟨h2, _⟩
      · exact huy h2
      · exact hxy h2
    have hKred_eq : K.oneReduce w x y = G.induce {t : V | t ≠ w} := by
      ext r t
      simp only [oneReduce_adj, SimpleGraph.induce_adj, K, deleteEdges_adj, Set.mem_singleton_iff]
      constructor
      · rintro (⟨hG, _⟩ | ⟨_, h2⟩)
        · exact hG
        · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hxyG
          · exact hxyG.symm
      · intro hG
        by_cases h1 : s(r.1, t.1) = s(a, b)
        · exact Or.inr ⟨hG.ne, h1.trans hs_eq.symm⟩
        · exact Or.inl ⟨hG, h1⟩
    have hnadj_xu : ¬ G.Adj x u := fun hxuG ↦ by
      let G' := G.deleteEdges {s(x, u)}
      have hG'red_eq : G'.oneReduce w x u = K.oneReduce w x y := by
        rw [hKred_eq]
        ext r t
        simp only [oneReduce_adj, SimpleGraph.induce_adj, G', deleteEdges_adj,
          Set.mem_singleton_iff]
        constructor
        · rintro (⟨hG, _⟩ | ⟨_, h2⟩)
          · exact hG
          · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hxuG
            · exact hxuG.symm
        · intro hG
          by_cases h1 : s(r.1, t.1) = s(x, u)
          · exact Or.inr ⟨hG.ne, h1⟩
          · exact Or.inl ⟨hG, h1⟩
      have hdeg3' : 3 ≤ G'.degree w := by
        have hwx' : G'.Adj w x := deleteEdges_adj.mpr ⟨hwxG, fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact hwxG.ne h1
          · exact hwuG.ne h1⟩
        have hwy' : G'.Adj w y := deleteEdges_adj.mpr ⟨hwyG, fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hwxG.ne h1
          · exact hwuG.ne h1⟩
        have hwu' : G'.Adj w u := deleteEdges_adj.mpr ⟨hwuG, fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hwxG.ne h1
          · exact hwuG.ne h1⟩
        rw [← G'.card_neighborFinset_eq_degree]
        have hsub3 : ({x, y, u} : Finset V) ⊆ G'.neighborFinset w := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rw [G'.mem_neighborFinset]; rcases ht with rfl | rfl | rfl <;> assumption
        have hcard3 : ({x, y, u} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair huy.symm]; simp [hxy, hux.symm]
        exact hcard3 ▸ Finset.card_le_card hsub3
      have hwx' : G'.Adj w x := deleteEdges_adj.mpr ⟨hwxG, fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hwxG.ne h1
        · exact hwuG.ne h1⟩
      have hwu' : G'.Adj w u := deleteEdges_adj.mpr ⟨hwuG, fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hwxG.ne h1
        · exact hwuG.ne h1⟩
      have hG'M : G'.IsMConnected :=
        isMConnected_of_oneReduce hdeg3' hwx' hwu' hux.symm (hG'red_eq.symm ▸ hredM)
      exact hmin.2 s(x, u) (G.mem_edgeSet.mpr hxuG) hxu_ne_ab hG'M
    have hle_red : K.oneReduce w x y ≤ G.oneReduce w x u := by
      rw [hKred_eq]
      intro r t hrt
      exact (G.oneReduce_adj w x u r t).mpr (Or.inl hrt)
    exact ⟨x, u, ⟨hdegG, hwxG, hwuG, hux.symm, hnadj_xu, hredM.of_le hle_red⟩,
      hred3.of_le hle_red⟩
  · have hle_red : K.oneReduce w x y ≤ G.oneReduce w x y := fun r t hrt ↦ by
      rcases (K.oneReduce_adj w x y r t).mp hrt with h1 | h2
      · exact (G.oneReduce_adj w x y r t).mpr (Or.inl (hleKG h1))
      · exact (G.oneReduce_adj w x y r t).mpr (Or.inr h2)
    exact ⟨x, y, ⟨hdegG, hwxG, hwyG, hxy, hxyG, hredM.of_le hle_red⟩, hred3.of_le hle_red⟩

/-- If `G` is $3$-vertex-connected on `|V| ≥ 4` vertices and `G - ab` is `IsMConnected` but not
$3$-vertex-connected, then `G - ab` admits a $2$-separation `(A, B, p, q)` with `a ∈ A \ {p, q}`
and `b ∈ B \ {p, q}`. -/
theorem exists_crossing_twoSep_of_deleteEdge {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (h4 : 4 ≤ Fintype.card V) {a b : V}
    (hKM : (G.deleteEdges {s(a, b)}).IsMConnected)
    (hnot3 : ¬ (G.deleteEdges {s(a, b)}).IsVertexConnected 3) :
    ∃ A B : Finset V, ∃ p q : V,
      IsTwoSep (G.deleteEdges {s(a, b)}) A B p q ∧ a ∈ A \ {p, q} ∧ b ∈ B \ {p, q} := by
  let K := G.deleteEdges {s(a, b)}
  obtain ⟨A₀, B₀, p, q, hsep₀⟩ :=
    exists_isTwoSep_of_not_isVertexConnected_three h4 hKM.isVertexConnected_two hnot3
  have hcross : (a ∈ A₀ \ {p, q} ∧ b ∈ B₀ \ {p, q}) ∨
      (b ∈ A₀ \ {p, q} ∧ a ∈ B₀ \ {p, q}) := by
    by_contra hnc
    push Not at hnc
    have hGsep : IsTwoSep G A₀ B₀ p q := by
      refine ⟨hsep₀.1, hsep₀.2.1, hsep₀.2.2.1, hsep₀.2.2.2.1, hsep₀.2.2.2.2.1,
        fun u huA huB v hvB hvA huv ↦ ?_⟩
      have hne : s(u, v) ≠ s(a, b) := fun heq ↦ by
        have hu_sd : u ∈ A₀ \ {p, q} := Finset.mem_sdiff.mpr ⟨huA, fun h ↦
          huB (Finset.mem_inter.mp (hsep₀.2.1.symm ▸ h)).2⟩
        have hv_sd : v ∈ B₀ \ {p, q} := Finset.mem_sdiff.mpr ⟨hvB, fun h ↦
          hvA (Finset.mem_inter.mp (hsep₀.2.1.symm ▸ h)).1⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnc.1 hu_sd hv_sd
        · exact hnc.2 hu_sd hv_sd
      exact hsep₀.2.2.2.2.2 u huA huB v hvB hvA (deleteEdges_adj.mpr ⟨huv, hne⟩)
    exact hGsep.not_isVertexConnected_three h3
  rcases hcross with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact ⟨A₀, B₀, p, q, hsep₀, ha, hb⟩
  · exact ⟨B₀, A₀, p, q, hsep₀.symm, ha, hb⟩

private lemma isTwoSep_compl_of_isMPendant_deleteEdge {G : SimpleGraph V} {B : Finset V}
    {p q b a : V} (hP : G.IsMPendant B p q b a) :
    IsTwoSep (G.deleteEdges {s(a, b)}) (Bᶜ ∪ {p, q}) B p q ∧
      a ∈ (Bᶜ ∪ {p, q}) \ {p, q} ∧ b ∈ B \ {p, q} := by
  have ⟨hB4, hB2, hpB, hqB, hbB, hpq, hpb, hqb, haB, _, _, hcr⟩ := hP
  let A : Finset V := Bᶜ ∪ {p, q}
  have hcov : A ∪ B = Finset.univ := by
    ext t; simp only [A, Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]; tauto
  have hinter : A ∩ B = {p, q} := by
    ext t; simp only [A, Finset.mem_inter, Finset.mem_union, Finset.mem_compl,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h2, htB⟩
      · exact (h1 htB).elim
      · exact h2
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), hpB⟩
      · exact ⟨Or.inr (Or.inr rfl), hqB⟩
  have hAcard : 3 ≤ A.card := by
    have hdisj : Disjoint Bᶜ ({p, q} : Finset V) := by
      rw [Finset.disjoint_right]; intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> simp [hpB, hqB]
    have hc : Bᶜ.card = Fintype.card V - B.card := Finset.card_compl B
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hpq, hc]
    omega
  have hno : ∀ u ∈ A, u ∉ B → ∀ v ∈ B, v ∉ A → ¬ (G.deleteEdges {s(a, b)}).Adj u v := by
    intro u _ huB v hvB hvA hadj
    obtain ⟨hGuv, hne⟩ := deleteEdges_adj.mp hadj
    have hv_sd : v ∈ B \ {p, q} := Finset.mem_sdiff.mpr ⟨hvB, fun h ↦
      hvA (Finset.mem_union_right _ h)⟩
    obtain ⟨hvb, hua⟩ := hcr v hv_sd u (Finset.mem_compl.mpr huB) hGuv.symm
    exact hne (by simp [hua, hvb])
  refine ⟨⟨hcov, hinter, hpq, hAcard, by omega, hno⟩, ?_, ?_⟩
  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_compl.mpr haB), fun h ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> contradiction⟩
  · exact Finset.mem_sdiff.mpr ⟨hbB, by simp [hpb.symm, hqb.symm]⟩

/-- Strong-induction hypothesis for Jackson–Jordán Theorem 5.4 below measure `m`. -/
private def Theorem54IH (m : ℕ) : Prop :=
  ∀ n < m, ∀ {W : Type u} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {a b : W} (c : W),
    Fintype.card W ^ 3 + H.edgeFinset.card = n →
    5 ≤ Fintype.card W → H.IsVertexConnected 3 → H.Adj a b → H.IsMinMConnExcept a b →
    ∃ w : W, H.IsThreeAdmM w ∧ w ∉ ({a, b, c} : Finset W)

private lemma find_threeAdmM_in_lobe {m : ℕ} (ih : Theorem54IH.{u} m)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hm : Fintype.card V ^ 3 + G.edgeFinset.card = m)
    (h3 : G.IsVertexConnected 3) {B : Finset V} {p q z v : V} (hP : G.IsMPendant B p q z v)
    (hGtM : (shrinkGraph G B p q z).IsMConnected)
    (hH3 : ((G.addEdge p q).induce (B : Set V)).IsVertexConnected 3)
    (hHmin : ((G.addEdge p q).induce (B : Set V)).IsMinMConnExcept ⟨p, hP.2.2.1⟩ ⟨q, hP.2.2.2.1⟩)
    (hnadj_pq : ¬ G.Adj p q) :
    ∃ w : V, w ∈ B ∧ w ≠ p ∧ w ≠ q ∧ w ≠ z ∧ G.IsThreeAdmM w := by
  classical
  have ⟨hB4, hB2, hpB, hqB, hzB, hpq, hpz, hqz, _, _, _, _⟩ := hP
  let H := (G.addEdge p q).induce (B : Set V)
  by_cases hB5 : 5 ≤ B.card
  · have hHcard : Fintype.card ↥(B : Set V) = B.card := card_coe_set
    have hHlt : Fintype.card ↥(B : Set V) < Fintype.card V := by omega
    have hpqH : H.Adj ⟨p, hpB⟩ ⟨q, hqB⟩ := (G.addEdge_adj p q p q).mpr (Or.inr ⟨hpq, rfl⟩)
    obtain ⟨w', hadm_w', hw'_not⟩ := ih _ (hm ▸ measure_lt_of_card_lt hHlt)
      ⟨z, hzB⟩ rfl (by omega) hH3 hpqH hHmin
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'_not
    have hwp : w'.1 ≠ p := fun h ↦ hw'_not.1 (Subtype.ext h)
    have hwq : w'.1 ≠ q := fun h ↦ hw'_not.2.1 (Subtype.ext h)
    have hwz : w'.1 ≠ z := fun h ↦ hw'_not.2.2 (Subtype.ext h)
    exact ⟨w'.1, Finset.mem_coe.mp w'.2, hwp, hwq, hwz,
      hP.isThreeAdmM_of_induce h3 hGtM hB5 (Finset.mem_coe.mp w'.2) hwp hwq hwz hadm_w'⟩
  · have hB4_eq : B.card = 4 := by omega
    have hGt3 : (shrinkGraph G B p q z).IsVertexConnected 3 :=
      hP.shrinkGraph_isVertexConnected_three h3 hGtM
    have hsub : ({p, q, z} : Finset V) ⊆ B := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    have hcard3 : ({p, q, z} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hqz]; simp [hpq, hpz]
    have hsdiff_pos : 0 < (B \ {p, q, z}).card := by
      rw [Finset.card_sdiff_of_subset hsub, hB4_eq, hcard3]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hsdiff_pos
    obtain ⟨hwB, hwn⟩ := Finset.mem_sdiff.mp hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwn
    exact ⟨w, hwB, hwn.1, hwn.2.1, hwn.2.2,
      hP.isThreeAdmM_of_card_eq_four hB4_eq hnadj_pq hGtM hGt3 hwB hwn.1 hwn.2.1 hwn.2.2⟩

private lemma find_threeAdmM_in_side_of_deleteEdge {m : ℕ} (ih : Theorem54IH.{u} m)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hm : Fintype.card V ^ 3 + G.edgeFinset.card = m)
    (h3 : G.IsVertexConnected 3) {x y : V} {X Y : Finset V} {r s : V}
    (hxy : G.Adj x y) (hmin_xy : G.IsMinMConnExcept x y)
    (hKxy : (G.deleteEdges {s(x, y)}).IsMConnected)
    (hsep_xy : IsTwoSep (G.deleteEdges {s(x, y)}) X Y r s)
    (hxX : x ∈ X \ {r, s}) (hyY : y ∈ Y \ {r, s}) :
    ∃ w : V, w ∈ Y \ {r, s} ∧ w ≠ y ∧ G.IsThreeAdmM w := by
  classical
  have hP₀ : G.IsMPendant Y r s y x :=
    isMPendant_of_twoSep_deleteEdge hxy hKxy hsep_xy hxX hyY
  have hsep_swap : IsTwoSep (G.deleteEdges {s(x, y)}) X Y s r :=
    ⟨hsep_xy.1, hsep_xy.2.1.trans (Finset.pair_comm r s), hsep_xy.2.2.1.symm,
      hsep_xy.2.2.2.1, hsep_xy.2.2.2.2.1, hsep_xy.2.2.2.2.2⟩
  have hr_ext0 := hKxy.two_le_card_nbrs_sdiff hsep_xy
  have hs_ext0 := hKxy.two_le_card_nbrs_sdiff hsep_swap
  have hsub_ext : ∀ t : V,
      (G.deleteEdges {s(x, y)}).neighborFinset t ∩ (X \ Y) ⊆ G.neighborFinset t ∩ Yᶜ := by
    intro t u hu
    obtain ⟨huN, huX⟩ := Finset.mem_inter.mp hu
    exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t u).mpr
      (G.deleteEdges_le _ (((G.deleteEdges {s(x, y)}).mem_neighborFinset t u).mp huN)),
      Finset.mem_compl.mpr (Finset.mem_sdiff.mp huX).2⟩
  have hr_ext : 2 ≤ (G.neighborFinset r ∩ Yᶜ).card :=
    hr_ext0.trans (Finset.card_le_card (hsub_ext r))
  have hs_ext : 2 ≤ (G.neighborFinset s ∩ Yᶜ).card :=
    hs_ext0.trans (Finset.card_le_card (hsub_ext s))
  obtain ⟨Y₁, r₁, s₁, z₁, _, hY₁_sd, hP₁, hH₁_3, _, _⟩ :=
    hP₀.exists_minimal_threeConn_extDeg h3 hr_ext hs_ext
  have hz₁_sd : z₁ ∈ Y \ {r, s} := hY₁_sd (Finset.mem_sdiff.mpr
    ⟨hP₁.2.2.2.2.1, by simp [hP₁.2.2.2.2.2.2.1.symm, hP₁.2.2.2.2.2.2.2.1.symm]⟩)
  have hz₁_eq : z₁ = y := (hP₀.eq_zv_of_adj hz₁_sd
    (Finset.mem_compl.mpr hP₀.2.2.2.2.2.2.2.2.1) hP₁.2.2.2.2.2.2.2.2.2.1).1
  subst z₁
  obtain ⟨hsep₁, hxA₁, hyY₁⟩ := isTwoSep_compl_of_isMPendant_deleteEdge hP₁
  have hGt₁_M : (shrinkGraph G Y₁ r₁ s₁ y).IsMConnected :=
    shrinkGraph_isMConnected_of_twoSep_deleteEdge hxy hKxy hsep₁ hxA₁ hyY₁
  have hH₁_min : ((G.addEdge r₁ s₁).induce (Y₁ : Set V)).IsMinMConnExcept
      ⟨r₁, hP₁.2.2.1⟩ ⟨s₁, hP₁.2.2.2.1⟩ :=
    hP₁.isMinMConnExcept_induce hmin_xy (Or.inl fun h ↦ hP₁.2.2.2.2.2.2.2.2.1 h.1) hGt₁_M
  have hne_rs_xy : s(r₁, s₁) ≠ s(x, y) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hP₁.2.2.2.2.2.2.2.2.1 (h1 ▸ hP₁.2.2.1)
    · exact hP₁.2.2.2.2.2.2.2.2.1 (h2 ▸ hP₁.2.2.2.1)
  have hnadj_rs : ¬ G.Adj r₁ s₁ :=
    hP₁.not_adj_pq_of_isMinMConnExcept hmin_xy hne_rs_xy hGt₁_M
  obtain ⟨w, hwY₁, hwr₁, hws₁, hwy, hw3⟩ :=
    find_threeAdmM_in_lobe ih hm h3 hP₁ hGt₁_M hH₁_3 hH₁_min hnadj_rs
  exact ⟨w, hY₁_sd (Finset.mem_sdiff.mpr ⟨hwY₁, by simp [hwr₁, hws₁]⟩), hwy, hw3⟩

private lemma four_le_degree_shrinkGraph_q_of_extDeg {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} {p q z v : V} (hP : G.IsMPendant B p q z v)
    (hq_ext : 2 ≤ (G.neighborFinset q ∩ Bᶜ).card) :
    4 ≤ Nat.card ((shrinkGraph G B p q z).neighborSet
      ⟨q, mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩) := by
  classical
  have ⟨_, _, hpB, hqB, hzB, hpq, hpz, hqz, _, _, _, _⟩ := hP
  let S := shrinkSet B p q z
  let Gt := shrinkGraph G B p q z
  let p' : ↥(S : Set V) := ⟨p, mem_shrinkSet.mpr (Or.inr (Or.inl rfl))⟩
  let q' : ↥(S : Set V) := ⟨q, mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
  let z' : ↥(S : Set V) := ⟨z, mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
  let extQ : Finset ↥(S : Set V) := Finset.univ.filter fun u ↦ u.1 ∈ G.neighborFinset q ∩ Bᶜ
  have hextQ_card : extQ.card = (G.neighborFinset q ∩ Bᶜ).card := by
    let f : ↥(S : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have hmap : extQ.map f = G.neighborFinset q ∩ Bᶜ := by
      ext u
      simp only [extQ, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, hr, rfl⟩; exact hr
      · intro hu
        have huc : u ∉ B := Finset.mem_compl.mp (Finset.mem_inter.mp hu).2
        exact ⟨⟨u, mem_shrinkSet.mpr (Or.inl huc)⟩, hu, rfl⟩
    rw [← Finset.card_map f, hmap]
  have hdisj_pz : Disjoint extQ ({p', z'} : Finset ↥(S : Set V)) := by
    rw [Finset.disjoint_right]; intro u hu huE
    have huc : u.1 ∉ B :=
      Finset.mem_compl.mp (Finset.mem_inter.mp (Finset.mem_filter.mp huE).2).2
    rcases Finset.mem_insert.mp hu with rfl | h'
    · exact huc hpB
    · rw [Finset.mem_singleton.mp h'] at huc; exact huc hzB
  have hsub_q : extQ ∪ {p', z'} ⊆ Gt.neighborFinset q' := by
    intro u hu
    rw [Gt.mem_neighborFinset]
    rcases Finset.mem_union.mp hu with huE | hupz
    · obtain ⟨huN, huc⟩ := Finset.mem_inter.mp (Finset.mem_filter.mp huE).2
      exact ((shrinkGraph_adj_of_mem_compl hpB hqB hzB huc).mpr
        ((G.mem_neighborFinset q u.1).mp huN).symm).symm
    · rcases Finset.mem_insert.mp hupz with rfl | h'
      · exact (shrinkGraph_adj_of_mem_triple (by simp [p']) (by simp [q'])
          (fun h ↦ hpq (congrArg Subtype.val h))).symm
      · rw [Finset.mem_singleton.mp h']
        exact shrinkGraph_adj_of_mem_triple (by simp [q']) (by simp [z'])
          (fun h ↦ hqz (congrArg Subtype.val h))
  have hpz' : p' ≠ z' := fun h ↦ hpz (congrArg Subtype.val h)
  have hc := Finset.card_le_card hsub_q
  rw [Finset.card_union_of_disjoint hdisj_pz, hextQ_card, Finset.card_pair hpz',
    Gt.card_neighborFinset_eq_degree] at hc
  rw [natCard_neighborSet_eq_degree]
  change 4 ≤ Gt.degree q'
  omega

private lemma case1_deleteEdge_isMConnected {m : ℕ} (ih : Theorem54IH.{u} m)
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V} (c : V)
    (hm : Fintype.card V ^ 3 + G.edgeFinset.card = m)
    (h5 : 5 ≤ Fintype.card V) (h3 : G.IsVertexConnected 3)
    (hab : G.Adj a b) (hmin : G.IsMinMConnExcept a b)
    (hKM : (G.deleteEdges {s(a, b)}).IsMConnected) :
    ∃ w : V, G.IsThreeAdmM w ∧ w ∉ ({a, b, c} : Finset V) := by
  classical
  let K := G.deleteEdges {s(a, b)}
  have hKmin : K.IsMinMConnected := deleteEdge_isMinMConnected_of_isMinMConnExcept hmin hKM
  by_cases hK3 : K.IsVertexConnected 3
  · obtain ⟨u, hcu⟩ := hKM.2 c
    have hmK : Fintype.card V ^ 3 + K.edgeFinset.card < m := hm ▸ measure_deleteEdge_lt hab
    obtain ⟨w, hKadm, hwn⟩ := ih _ hmK a rfl h5 hK3 hcu (hKmin.isMinMConnExcept c u)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwn
    have hwa : w ≠ a := hwn.2.2
    have hw_adm : K.IsMAdm w := let ⟨x, y, hxy⟩ := hKadm; ⟨x, y, hxy.1⟩
    have hwb : w ≠ b := fun heq ↦ by
      rw [heq] at hw_adm
      exact not_isMAdm_right_of_isMinMConnExcept hab hmin hw_adm
    refine ⟨w, isThreeAdmM_of_deleteEdge_isThreeAdmM hmin hwa hwb hKadm, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hwa, hwb, hwn.1⟩
  · obtain ⟨A, B, p, q, hsep, haA, hbB⟩ :=
      exists_crossing_twoSep_of_deleteEdge h3 (by omega) hKM hK3
    obtain ⟨w₁, hw₁B, hw₁b, hw₁_3⟩ :=
      find_threeAdmM_in_side_of_deleteEdge ih hm h3 hab hmin hKM hsep haA hbB
    have hKsym : G.deleteEdges {s(b, a)} = K := by simp [K, Sym2.eq_swap]
    obtain ⟨w₂, hw₂A, hw₂a, hw₂_3⟩ := find_threeAdmM_in_side_of_deleteEdge ih hm h3 hab.symm
      hmin.symm (hKsym.symm ▸ hKM) (hKsym.symm ▸ hsep.symm) hbB haA
    have hw₁a : w₁ ≠ a := fun h ↦ (Finset.mem_sdiff.mp hw₁B).2
      (hsep.2.1 ▸ Finset.mem_inter.mpr ⟨h ▸ (Finset.mem_sdiff.mp haA).1,
        (Finset.mem_sdiff.mp hw₁B).1⟩)
    have hw₂b : w₂ ≠ b := fun h ↦ (Finset.mem_sdiff.mp hw₂A).2
      (hsep.2.1 ▸ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hw₂A).1,
        h ▸ (Finset.mem_sdiff.mp hbB).1⟩)
    have hw₁₂ : w₁ ≠ w₂ := fun h ↦ (Finset.mem_sdiff.mp hw₁B).2
      (hsep.2.1 ▸ Finset.mem_inter.mpr ⟨h ▸ (Finset.mem_sdiff.mp hw₂A).1,
        (Finset.mem_sdiff.mp hw₁B).1⟩)
    by_cases hw₁c : w₁ = c
    · refine ⟨w₂, hw₂_3, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hw₂a, hw₂b, fun h ↦ hw₁₂ (hw₁c.trans h.symm)⟩
    · refine ⟨w₁, hw₁_3, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hw₁a, hw₁b, hw₁c⟩

private lemma case2_isMinMConnected {m : ℕ} (ih : Theorem54IH.{u} m)
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V} (c : V)
    (hm : Fintype.card V ^ 3 + G.edgeFinset.card = m)
    (h5 : 5 ≤ Fintype.card V) (h3 : G.IsVertexConnected 3)
    (hab : G.Adj a b) (hminG : G.IsMinMConnected) :
    ∃ w : V, G.IsThreeAdmM w ∧ w ∉ ({a, b, c} : Finset V) := by
  classical
  by_cases hall : ∀ v : V, G.IsMAdm v → G.IsThreeAdmM v
  · obtain ⟨w, hadm, hwn⟩ := exists_isMAdm_avoid_edge_vertex_of_isMinMConn hminG h3 h5 hab c
    exact ⟨w, hall w hadm, hwn⟩
  · push Not at hall
    obtain ⟨v, ⟨x, y, hadm_vxy⟩, hnot_three⟩ := hall
    have hnot3 : ¬ (G.oneReduce v x y).IsVertexConnected 3 := fun h3_red ↦
      hnot_three ⟨x, y, hadm_vxy, h3_red⟩
    obtain ⟨B₀, p₀, q₀, z₀, hP₀, hx₀, hy₀, hxyB₀, hp₀_ext, hq₀_ext⟩ :=
      exists_isMPendant_extDeg_of_not_threeConn h3 hadm_vxy hnot3
    obtain ⟨B, p, q, z, hBsub, hBsd, hP, hH3, hp_ext, hq_ext⟩ :=
      hP₀.exists_minimal_threeConn_extDeg h3 hp₀_ext hq₀_ext
    have hx : x ∉ B \ {p, q} := fun h ↦ hx₀ (hBsd h)
    have hy : y ∉ B \ {p, q} := fun h ↦ hy₀ (hBsd h)
    have hxyB : ¬ (x ∈ B ∧ y ∈ B) := fun h ↦ hxyB₀ ⟨hBsub h.1, hBsub h.2⟩
    have hGtM : (shrinkGraph G B p q z).IsMConnected :=
      hP.shrinkGraph_isMConnected_of_isMAdmAt hadm_vxy hx hy hxyB
    have hGt3 : (shrinkGraph G B p q z).IsVertexConnected 3 :=
      hP.shrinkGraph_isVertexConnected_three h3 hGtM
    have ⟨_, _, hpB, hqB, hzB, hpq, hpz, hqz, hvB, _, _, _⟩ := hP
    have hHmin : ((G.addEdge p q).induce (B : Set V)).IsMinMConnExcept ⟨p, hpB⟩ ⟨q, hqB⟩ :=
      hP.isMinMConnExcept_induce (hminG.isMinMConnExcept p q) (Or.inr rfl) hGtM
    have hne_pq_vz : s(p, q) ≠ s(v, z) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hvB (h1 ▸ hpB)
      · exact hvB (h2 ▸ hqB)
    have hnadj_pq : ¬ G.Adj p q :=
      hP.not_adj_pq_of_isMinMConnExcept (hminG.isMinMConnExcept v z) hne_pq_vz hGtM
    obtain ⟨w₁, hw₁B, hw₁p, hw₁q, hw₁z, hw₁_3⟩ :=
      find_threeAdmM_in_lobe ih hm h3 hP hGtM hH3 hHmin hnadj_pq
    by_cases hw₁_out : w₁ ∉ ({a, b, c} : Finset V)
    · exact ⟨w₁, hw₁_3, hw₁_out⟩
    · push Not at hw₁_out
      let S := shrinkSet B p q z
      let Gt := shrinkGraph G B p q z
      have ⟨hGt5, hGt_lt⟩ := hP.shrinkGraph_card
      have hpS : p ∈ S := mem_shrinkSet.mpr (Or.inr (Or.inl rfl))
      have hqS : q ∈ S := mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl rfl)))
      have hzS : z ∈ S := mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inr rfl)))
      let p' : ↥(S : Set V) := ⟨p, hpS⟩
      let q' : ↥(S : Set V) := ⟨q, hqS⟩
      let z' : ↥(S : Set V) := ⟨z, hzS⟩
      have hGt_min : Gt.IsMinMConnExcept p' q' := hP.isMinMConnExcept_shrinkGraph hminG hGtM
      have hpq_Gt : Gt.Adj p' q' := shrinkGraph_adj_of_mem_triple (by simp [p']) (by simp [q'])
        (fun h ↦ hpq (congrArg Subtype.val h))
      have hzp_Gt : Gt.Adj z' p' := shrinkGraph_adj_of_mem_triple (by simp [z']) (by simp [p'])
        (fun h ↦ hpz (congrArg Subtype.val h).symm)
      have hzp_ne_pq : s(z', p') ≠ s(p', q') := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hpz (congrArg Subtype.val h1).symm
        · exact hqz (congrArg Subtype.val h1).symm
      have hGt_find : ∀ {u₁ u₂ : ↥(S : Set V)}, Gt.Adj u₁ u₂ →
          s(u₁, u₂) ≠ s(p', q') → ∀ d : ↥(S : Set V),
          ∃ w₂' : ↥(S : Set V), Gt.IsThreeAdmM w₂' ∧
            w₂' ∉ ({u₁, u₂, d} : Finset ↥(S : Set V)) := by
        intro u₁ u₂ hu₁₂ hu_ne d
        let Gt₀ := Gt.deleteEdges {s(p', q')}
        by_cases hGt₀M : Gt₀.IsMConnected
        · have hGt₀_min : Gt₀.IsMinMConnected :=
            deleteEdge_isMinMConnected_of_isMinMConnExcept hGt_min hGt₀M
          have hGt₀_3 : Gt₀.IsVertexConnected 3 :=
            hP.shrinkGraph_deleteEdges_pq_isVertexConnected_three hGt3 hGt₀M
          have hu₁₂' : Gt₀.Adj u₁ u₂ := deleteEdges_adj.mpr ⟨hu₁₂, hu_ne⟩
          obtain ⟨w₂', hadm₂, hw₂'n⟩ := ih _ (hm ▸ measure_lt_of_card_lt hGt_lt) d rfl
            hGt5 hGt₀_3 hu₁₂' (hGt₀_min.isMinMConnExcept u₁ u₂)
          have h_adm : Gt₀.IsMAdm w₂' := let ⟨x', y', hxy'⟩ := hadm₂; ⟨x', y', hxy'.1⟩
          have hw₂p : w₂' ≠ p' := fun h ↦ by
            rw [h] at h_adm
            exact not_isMAdm_left_of_isMinMConnExcept hpq_Gt hGt_min h_adm
          have hw₂q : w₂' ≠ q' := fun h ↦ by
            rw [h] at h_adm
            exact not_isMAdm_right_of_isMinMConnExcept hpq_Gt hGt_min h_adm
          exact ⟨w₂', isThreeAdmM_of_deleteEdge_isThreeAdmM hGt_min hw₂p hw₂q hadm₂, hw₂'n⟩
        · have hGt_minAll : Gt.IsMinMConnected := ⟨hGtM, fun e he hdel ↦ by
            by_cases hepq : e = s(p', q')
            · subst hepq; exact hGt₀M hdel
            · exact hGt_min.2 e he hepq hdel⟩
          exact ih _ (hm ▸ measure_lt_of_card_lt hGt_lt) d rfl
            hGt5 hGt3 hu₁₂ (hGt_minAll.isMinMConnExcept u₁ u₂)
      have hdeg_p4 : 4 ≤ Gt.degree p' := hP.four_le_degree_shrinkGraph_of_extDeg hp_ext
      have hdeg_q4 : 4 ≤ Gt.degree q' := by
        have h1 := four_le_degree_shrinkGraph_q_of_extDeg hP hq_ext
        rwa [natCard_neighborSet_eq_degree] at h1
      have hlift_w2 : ∀ w₂' : ↥(S : Set V), Gt.IsThreeAdmM w₂' → w₂'.1 ≠ z →
          w₂'.1 ∈ Bᶜ ∧ G.IsThreeAdmM w₂'.1 := by
        intro w₂' hadm₂ hne_z
        obtain ⟨x', y', hxy'⟩ := hadm₂
        have hdeg3 : Gt.degree w₂' = 3 := by
          have h1 := hxy'.1.1; rwa [natCard_neighborSet_eq_degree] at h1
        have hne_p : w₂'.1 ≠ p := fun h ↦ by
          have : w₂' = p' := Subtype.ext h; rw [this] at hdeg3; omega
        have hne_q : w₂'.1 ≠ q := fun h ↦ by
          have : w₂' = q' := Subtype.ext h; rw [this] at hdeg3; omega
        have hw₂c : w₂'.1 ∈ Bᶜ := by
          rcases mem_shrinkSet.mp (Finset.mem_coe.mp w₂'.2) with h1 | h1 | h1 | h1
          · exact Finset.mem_compl.mpr h1
          · exact (hne_p h1).elim
          · exact (hne_q h1).elim
          · exact (hne_z h1).elim
        exact ⟨hw₂c, hP.isThreeAdmM_of_shrinkGraph h3 hH3 hw₂c ⟨x', y', hxy'⟩⟩
      have havoid_one : ∀ d : V, ∃ w₂ : V, G.IsThreeAdmM w₂ ∧ w₂ ∈ Bᶜ ∧ w₂ ≠ d := by
        intro d
        let d' : ↥(S : Set V) := if hd : d ∈ S then ⟨d, hd⟩ else z'
        obtain ⟨w₂', hadm₂, hw₂'n⟩ := hGt_find hzp_Gt hzp_ne_pq d'
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw₂'n
        have hne_z : w₂'.1 ≠ z := fun h ↦ hw₂'n.1 (Subtype.ext h)
        obtain ⟨hw₂c, hw₂_3⟩ := hlift_w2 w₂' hadm₂ hne_z
        refine ⟨w₂'.1, hw₂_3, hw₂c, fun h ↦ ?_⟩
        have hdS : d ∈ S := h ▸ Finset.mem_coe.mp w₂'.2
        exact hw₂'n.2.2 (by simp only [d', hdS, ↓reduceDIte]; exact Subtype.ext h)
      have hw₁_nbrs_B : ∀ u : V, G.Adj w₁ u → u ∈ B := by
        intro u hu; by_contra huB
        have hsd : w₁ ∈ B \ {p, q} := Finset.mem_sdiff.mpr ⟨hw₁B, by simp [hw₁p, hw₁q]⟩
        exact hw₁z (hP.eq_zv_of_adj hsd (Finset.mem_compl.mpr huB) hu).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁_out
      rcases hw₁_out with rfl | rfl | rfl
      · have hbB : b ∈ B := hw₁_nbrs_B b hab
        obtain ⟨w₂, hw₂_3, hw₂c, hw₂c'⟩ := havoid_one c
        refine ⟨w₂, hw₂_3, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ Finset.mem_compl.mp hw₂c (h ▸ hw₁B),
          fun h ↦ Finset.mem_compl.mp hw₂c (h ▸ hbB), hw₂c'⟩
      · have haB : a ∈ B := hw₁_nbrs_B a hab.symm
        obtain ⟨w₂, hw₂_3, hw₂c, hw₂c'⟩ := havoid_one c
        refine ⟨w₂, hw₂_3, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ Finset.mem_compl.mp hw₂c (h ▸ haB),
          fun h ↦ Finset.mem_compl.mp hw₂c (h ▸ hw₁B), hw₂c'⟩
      · by_cases haB : a ∈ B
        · obtain ⟨w₂, hw₂_3, hw₂c, hw₂b⟩ := havoid_one b
          refine ⟨w₂, hw₂_3, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ Finset.mem_compl.mp hw₂c (h ▸ haB), hw₂b,
            fun h ↦ Finset.mem_compl.mp hw₂c (h ▸ hw₁B)⟩
        · by_cases hbB : b ∈ B
          · obtain ⟨w₂, hw₂_3, hw₂c, hw₂a⟩ := havoid_one a
            refine ⟨w₂, hw₂_3, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hw₂a, fun h ↦ Finset.mem_compl.mp hw₂c (h ▸ hbB),
              fun h ↦ Finset.mem_compl.mp hw₂c (h ▸ hw₁B)⟩
          · have haS : a ∈ S := mem_shrinkSet.mpr (Or.inl haB)
            have hbS : b ∈ S := mem_shrinkSet.mpr (Or.inl hbB)
            have hab_Gt : Gt.Adj ⟨a, haS⟩ ⟨b, hbS⟩ :=
              (shrinkGraph_adj_of_mem_compl hpB hqB hzB (Finset.mem_compl.mpr haB)).mpr hab
            have hab_ne_pq : s(⟨a, haS⟩, ⟨b, hbS⟩) ≠ s(p', q') := fun h ↦ by
              rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
              · have hap : a = p := congrArg Subtype.val h1; exact haB (hap ▸ hpB)
              · have haq : a = q := congrArg Subtype.val h1; exact haB (haq ▸ hqB)
            obtain ⟨w₂', hadm₂, hw₂'n⟩ := hGt_find hab_Gt hab_ne_pq z'
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw₂'n
            have hne_z : w₂'.1 ≠ z := fun h ↦ hw₂'n.2.2 (Subtype.ext h)
            obtain ⟨hw₂c, hw₂_3⟩ := hlift_w2 w₂' hadm₂ hne_z
            refine ⟨w₂'.1, hw₂_3, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h ↦ hw₂'n.1 (Subtype.ext h), fun h ↦ hw₂'n.2.1 (Subtype.ext h),
              fun h ↦ Finset.mem_compl.mp hw₂c (h ▸ hw₁B)⟩

/-- Strong-induction engine for Jackson–Jordán Theorem 5.4, inducting on
`m = |V|^3 + |E(G)|`. -/
private lemma exists_isThreeAdmM_avoid_edge_vertex_aux (m : ℕ) :
    ∀ {W : Type u} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
      {a b : W} (c : W),
      Fintype.card W ^ 3 + H.edgeFinset.card = m →
      5 ≤ Fintype.card W → H.IsVertexConnected 3 → H.Adj a b → H.IsMinMConnExcept a b →
      ∃ w : W, H.IsThreeAdmM w ∧ w ∉ ({a, b, c} : Finset W) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro W _ _ H _ a b c hm h5 h3 hab hmin
    by_cases hKM : (H.deleteEdges {s(a, b)}).IsMConnected
    · exact case1_deleteEdge_isMConnected ih c hm h5 h3 hab hmin hKM
    · have hminH : H.IsMinMConnected := ⟨hmin.1, fun e he hdel ↦ by
        by_cases heab : e = s(a, b)
        · subst heab; exact hKM hdel
        · exact hmin.2 e he heab hdel⟩
      exact case2_isMinMConnected ih c hm h5 h3 hab hminH

/-- **Jackson–Jordán Theorem 5.4**: every $3$-connected graph `G` on `|V| ≥ 5` vertices with an
edge `ab` that is minimally $M$-connected except possibly at `ab`, and any vertex `c`, admits a
$3$-$M$-admissible vertex `w ∉ {a, b, c}`. -/
theorem exists_isThreeAdmM_avoid_edge_vertex_of_isMinMConnExcept {G : SimpleGraph V}
    (h5 : 5 ≤ Fintype.card V) (h3 : G.IsVertexConnected 3) {a b : V} (hab : G.Adj a b)
    (hmin : G.IsMinMConnExcept a b) (c : V) :
    ∃ w : V, G.IsThreeAdmM w ∧ w ∉ ({a, b, c} : Finset V) := by
  classical
  exact exists_isThreeAdmM_avoid_edge_vertex_aux (Fintype.card V ^ 3 + G.edgeFinset.card)
    c rfl h5 h3 hab hmin

end LobeReduction

end SimpleGraph
