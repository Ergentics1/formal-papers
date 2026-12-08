module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.PendantTransfer

/-!
# Transfer of $3$-Admissibility Across Triangle-Shrinking of $1$-Pendants

This module proves Berg–Jordán's triangle-shrinking transfer theorem for a $1$-pendant
`(B, p, q, z, v)` of a $3$-connected planar circuit `G` whose cleaved side `(G + pq)[B]` is
$3$-connected: every vertex `w ∈ Bᶜ` (including `v`) that is $3$-admissible in the shrunken
circuit `shrinkGraph G B p q z` is $3$-admissible in `G`.
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.FrameworkGlobalRigidity (IsTwoSep)

variable {V : Type*}

section ShrinkTransfer

variable [Fintype V] [DecidableEq V]

/-- Every vertex of a clique in a simple graph contributes `k * (k - 1) / 2` edges; in particular,
for a subset `T` of a triangle `{p, q, z}` in `H`, `2 * |T| - 3 ≤ i_H(T)` holds for `|T| = 2, 3`
and exact counts `0, 0, 1, 3` hold for `|T| = 0, 1, 2, 3`. -/
private lemma card_edgeFinsetOn_sub_triple {H : SimpleGraph V} [DecidableRel H.Adj]
    {p q z : V} (hpq : H.Adj p q) (hpz : H.Adj p z) (hqz : H.Adj q z)
    {T : Finset V} (hT : T ⊆ {p, q, z}) :
    (T.card ≤ 1 → (H.edgeFinsetOn T).card = 0) ∧
    (T.card = 2 → (H.edgeFinsetOn T).card = 1) ∧
    (T.card = 3 → (H.edgeFinsetOn T).card = 3) := by
  have hadj_ne : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → H.Adj a b := by
    intro a ha b hb hab
    have ha' := hT ha; have hb' := hT hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
    rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact hpq
    · exact hpz
    · exact hpq.symm
    · exact (hab rfl).elim
    · exact hqz
    · exact hpz.symm
    · exact hqz.symm
    · exact (hab rfl).elim
  refine ⟨fun hle ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨hab, ha, hb⟩ := edgeFinsetOn_mk_mem.mp he
      have hpair : ({a, b} : Finset V) ⊆ T := by
        intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact ha
        · rw [Finset.mem_singleton.mp ht']; exact hb
      have h2 := Finset.card_pair hab.ne ▸ Finset.card_le_card hpair
      omega
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    have hEq : H.edgeFinsetOn {a, b} = {s(a, b)} := by
      ext e
      induction e using Sym2.inductionOn with
      | _ c d =>
        simp only [edgeFinsetOn_mk_mem, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
        constructor
        · rintro ⟨hcd, rfl | rfl, rfl | rfl⟩
          · exact (hcd.ne rfl).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (hcd.ne rfl).elim
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hadj_ne c (by simp) d (by simp) hab, Or.inl rfl, Or.inr rfl⟩
          · exact ⟨(hadj_ne d (by simp) c (by simp) hab).symm, Or.inr rfl, Or.inl rfl⟩
    rw [hEq, Finset.card_singleton]
  · have h3_tri : ({p, q, z} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hqz.ne]
      simp [hpq.ne, hpz.ne]
    have hTeq : T = {p, q, z} := Finset.eq_of_subset_of_card_le hT (by omega)
    rw [hTeq]
    have hEq : H.edgeFinsetOn {p, q, z} = {s(p, q), s(p, z), s(q, z)} := by
      ext e
      induction e using Sym2.inductionOn with
      | _ c d =>
        simp only [edgeFinsetOn_mk_mem, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
        constructor
        · rintro ⟨hcd, rfl | rfl | rfl, rfl | rfl | rfl⟩
          · exact (hcd.ne rfl).elim
          · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
          · exact (hcd.ne rfl).elim
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
          · exact (hcd.ne rfl).elim
        · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
            (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
          · exact ⟨hpq, Or.inl rfl, Or.inr (Or.inl rfl)⟩
          · exact ⟨hpq.symm, Or.inr (Or.inl rfl), Or.inl rfl⟩
          · exact ⟨hpz, Or.inl rfl, Or.inr (Or.inr rfl)⟩
          · exact ⟨hpz.symm, Or.inr (Or.inr rfl), Or.inl rfl⟩
          · exact ⟨hqz, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
          · exact ⟨hqz.symm, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
    rw [hEq, Finset.card_insert_of_notMem, Finset.card_pair]
    · intro heq; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hpq.ne h1
      · exact hpz.ne h1
    · simp [hpq.ne, hpz.ne, hqz.ne, hpq.ne.symm]

/-- Triangle-shrinking transfer for circuit-admissibility: if `w ∈ Bᶜ` is circuit-admissible in
`shrinkGraph G B p q z` at `(x, y)`, then `w` is circuit-admissible in `G` at `(x, y)`. -/
private lemma isCircuitAdmAt_of_shrinkGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) {B : Finset V} {p q z v w x y : V}
    (h : G.IsOnePendant B p q z v) (hwc : w ∈ Bᶜ)
    (hxS : x ∈ shrinkSet B p q z) (hyS : y ∈ shrinkSet B p q z)
    (hadm : (shrinkGraph G B p q z).IsCircuitAdmAt
      ⟨w, Finset.mem_union_left _ hwc⟩ ⟨x, hxS⟩ ⟨y, hyS⟩) :
    G.IsCircuitAdmAt w x y := by
  classical
  have ⟨_, _, hpB, hqB, hzB, hpq, hpz, hqz, hnadj_pq, _, _, hBcrit, hGB, _⟩ := h
  have hGt := h.shrinkGraph_isPlanarCircuit hG
  have hGt' := (isPlanarCircuit_iff_edgeFinsetOn _).mp hGt
  have hGB' := (isPlanarCircuit_iff_edgeFinsetOn _).mp hGB
  have hB' := (isCritical_iff_edgeFinsetOn G B).mp hBcrit
  let S : Finset V := shrinkSet B p q z
  let H : SimpleGraph V := ((G.addEdge p q).addEdge p z).addEdge q z
  have hwB : w ∉ B := Finset.mem_compl.mp hwc
  have hwS : w ∈ S := Finset.mem_union_left _ hwc
  let w' : ↥(S : Set V) := ⟨w, hwS⟩
  let x' : ↥(S : Set V) := ⟨x, hxS⟩
  let y' : ↥(S : Set V) := ⟨y, hyS⟩
  have ⟨hdeg', hwx', hwy', hxy', hnadj_xy', _⟩ := hadm
  have hdegGt : (shrinkGraph G B p q z).degree w' = 3 := by
    rwa [← natCard_neighborSet_eq_degree]
  have hwx : G.Adj w x :=
    (shrinkGraph_adj_of_mem_compl hpB hqB hzB hwc).mp hwx'
  have hwy : G.Adj w y :=
    (shrinkGraph_adj_of_mem_compl hpB hqB hzB hwc).mp hwy'
  have hxy : x ≠ y := fun heq ↦ hxy' (Subtype.ext heq)
  have hxy_notB : ¬ (x ∈ B ∧ y ∈ B) := by
    rintro ⟨hxB, hyB⟩
    have hx3 : x ∈ ({p, q, z} : Finset V) := by
      rcases mem_shrinkSet.mp hxS with h1 | h1 | h1 | h1
      · exact (h1 hxB).elim
      · simp [h1]
      · simp [h1]
      · simp [h1]
    have hy3 : y ∈ ({p, q, z} : Finset V) := by
      rcases mem_shrinkSet.mp hyS with h1 | h1 | h1 | h1
      · exact (h1 hyB).elim
      · simp [h1]
      · simp [h1]
      · simp [h1]
    exact hnadj_xy' (shrinkGraph_adj_of_mem_triple hx3 hy3 hxy')
  have hnadj_xy : ¬ G.Adj x y := by
    intro hadj
    by_cases hxB : x ∈ B
    · have hyc : y ∈ Bᶜ := Finset.mem_compl.mpr (fun hyB ↦ hxy_notB ⟨hxB, hyB⟩)
      exact hnadj_xy'
        ((shrinkGraph_adj_of_mem_compl hpB hqB hzB hyc).mpr hadj.symm).symm
    · exact hnadj_xy'
        ((shrinkGraph_adj_of_mem_compl hpB hqB hzB (Finset.mem_compl.mpr hxB)).mpr hadj)
  have hw_nbrs_S : ∀ u, G.Adj w u → u ∈ S := by
    intro u hwu
    by_cases huB : u ∈ B
    · by_cases hup : u = p
      · exact mem_shrinkSet.mpr (Or.inr (Or.inl hup))
      · by_cases huq : u = q
        · exact mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl huq)))
        · have hu_sd : u ∈ B \ {p, q} := Finset.mem_sdiff.mpr ⟨huB, by simp [hup, huq]⟩
          have huz := (h.eq_zv_of_adj hu_sd hwc hwu.symm).1
          exact mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inr huz)))
    · exact mem_shrinkSet.mpr (Or.inl huB)
  have hdeg_w : G.degree w = 3 := by
    have hmap : ((shrinkGraph G B p q z).neighborFinset w').map
        ⟨Subtype.val, Subtype.val_injective⟩ = G.neighborFinset w := by
      ext u; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, G.mem_neighborFinset]
      constructor
      · rintro ⟨a, ha, rfl⟩
        have hadj : (shrinkGraph G B p q z).Adj w' a :=
          ((shrinkGraph G B p q z).mem_neighborFinset w' a).mp ha
        exact (shrinkGraph_adj_of_mem_compl hpB hqB hzB hwc).mp hadj
      · intro hwu
        have huS : u ∈ S := hw_nbrs_S u hwu
        exact ⟨⟨u, huS⟩, ((shrinkGraph G B p q z).mem_neighborFinset w' ⟨u, huS⟩).mpr
          ((shrinkGraph_adj_of_mem_compl hpB hqB hzB hwc).mpr hwu), rfl⟩
    rw [← G.card_neighborFinset_eq_degree, ← hmap, Finset.card_map,
      SimpleGraph.card_neighborFinset_eq_degree _ _, hdegGt]
  rw [hG.isCircuitAdmAt_iff_no_critical hdeg_w hwx hwy hxy hnadj_xy]
  intro X hX hwX hXne ⟨hxX, hyX⟩
  have hX' := (isCritical_iff_edgeFinsetOn G X).mp hX
  let Z : Finset V := X ∩ S
  let Z' : Finset ↥(S : Set V) := Finset.univ.filter fun a ↦ a.1 ∈ Z
  have hZ'_map : Z'.map ⟨Subtype.val, Subtype.val_injective⟩ = Z := by
    ext u; simp only [Z', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hu; exact ⟨⟨u, (Finset.mem_inter.mp hu).2⟩, hu, rfl⟩
  have hZ'_card : Z'.card = Z.card := by
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hZ'_map]
  have hZ2 : 2 ≤ Z.card := by
    have hsub : ({x, y} : Finset V) ⊆ Z := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hxX, hxS⟩
      · exact Finset.mem_inter.mpr ⟨hyX, hyS⟩
    exact Finset.card_pair hxy ▸ Finset.card_le_card hsub
  have hwZ : w ∉ Z := fun h' ↦ hwX (Finset.mem_inter.mp h').1
  have hwZ' : w' ∉ Z' := by simp [Z', w', hwZ]
  have hZ'_neU : Z' ≠ Finset.univ := fun hU ↦ hwZ' (hU.symm ▸ Finset.mem_univ w')
  have hZ'_edges : ((shrinkGraph G B p q z).edgeFinsetOn Z').card = (H.edgeFinsetOn Z).card := by
    rw [card_edgeFinsetOn_eq_natCard_induce]
    change Nat.card (((H.induce (S : Set V)).induce (Z' : Set _))).edgeSet = _
    rw [natCard_edgeSet_induce_induce, hZ'_map, ← card_edgeFinsetOn_eq_natCard_induce]
  have hcontra : Z ≠ S.erase w → 2 * Z.card - 3 ≤ (H.edgeFinsetOn Z).card → False := by
    intro hZne hge
    have hle : (H.edgeFinsetOn Z).card ≤ 2 * Z.card - 3 := by
      rw [← hZ'_edges, ← hZ'_card]; exact hGt'.2.2 Z' hZ'_neU (by omega)
    have hZ'_crit : (shrinkGraph G B p q z).IsCritical Z' :=
      (isCritical_iff_edgeFinsetOn _ Z').mpr
        ⟨hZ'_neU, by omega, by rw [hZ'_edges, hZ'_card]; omega⟩
    have hZ'_neC : Z' ≠ ({w'} : Finset ↥(S : Set V))ᶜ := fun hEq ↦ hZne <| by
      ext u; simp only [Finset.mem_erase]
      constructor
      · intro huZ; exact ⟨fun heq ↦ hwZ (heq ▸ huZ), (Finset.mem_inter.mp huZ).2⟩
      · rintro ⟨huw, huS⟩
        have hmem : (⟨u, huS⟩ : ↥(S : Set V)) ∈ Z' := by
          rw [hEq, Finset.mem_compl, Finset.mem_singleton]
          exact fun heq ↦ huw (congrArg Subtype.val heq)
        exact (Finset.mem_filter.mp hmem).2
    have hno := (hGt.isCircuitAdmAt_iff_no_critical hdegGt hwx' hwy' hxy' hnadj_xy').mp hadm
    exact hno Z' hZ'_crit hwZ' hZ'_neC ⟨by
        simp only [Z', Z, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
        exact ⟨hxX, hxS⟩,
      by
        simp only [Z', Z, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
        exact ⟨hyX, hyS⟩⟩
  -- Decompose `X = K ∪ I` and `Z = K ∪ T`
  let I : Finset V := X ∩ B
  let K : Finset V := X \ B
  let T : Finset V := X ∩ {p, q, z}
  have hK_disj_I : Disjoint K I := by
    rw [Finset.disjoint_left]; intro a haK haI
    exact (Finset.mem_sdiff.mp haK).2 (Finset.mem_inter.mp haI).2
  have hK_disj_T : Disjoint K T := by
    rw [Finset.disjoint_left]; intro a haK haT
    have haB : a ∈ B := by
      have h3 := (Finset.mem_inter.mp haT).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with rfl | rfl | rfl <;> assumption
    exact (Finset.mem_sdiff.mp haK).2 haB
  have hX_eq : K ∪ I = X := by
    ext a; simp only [K, I, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    by_cases ha : a ∈ B <;> simp [ha]
  have hZ_eq : K ∪ T = Z := by
    ext a; simp only [K, T, Z, S, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter,
      mem_shrinkSet, Finset.mem_insert, Finset.mem_singleton]
    by_cases ha : a ∈ B
    · simp [ha]
    · constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact ⟨hx, Or.inl ha⟩
      · rintro ⟨hx, _⟩; exact Or.inl ⟨hx, ha⟩
  have hX_card : X.card = K.card + I.card := by
    rw [← hX_eq, Finset.card_union_of_disjoint hK_disj_I]
  have hZ_card : Z.card = K.card + T.card := by
    rw [← hZ_eq, Finset.card_union_of_disjoint hK_disj_T]
  have hH_adj_compl : ∀ a ∈ K, ∀ b : V, H.Adj a b ↔ G.Adj a b := by
    intro a haK b
    have haB : a ∉ B := (Finset.mem_sdiff.mp haK).2
    have hap : a ≠ p := fun heq ↦ haB (heq ▸ hpB)
    have haq : a ≠ q := fun heq ↦ haB (heq ▸ hqB)
    have haz : a ≠ z := fun heq ↦ haB (heq ▸ hzB)
    simp [H, addEdge_adj, hap, haq, haz]
  have hH_K : (H.edgeFinsetOn K).card = (G.edgeFinsetOn K).card := by
    congr 1; ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [edgeFinsetOn_mk_mem]
      constructor
      · rintro ⟨hab, ha, hb⟩; exact ⟨(hH_adj_compl a ha b).mp hab, ha, hb⟩
      · rintro ⟨hab, ha, hb⟩; exact ⟨(hH_adj_compl a ha b).mpr hab, ha, hb⟩
  have hcross_eq : G.crossEdgeFinset K I = G.crossEdgeFinset K T := by
    ext e
    simp only [mem_crossEdgeFinset, mem_edgeFinset]
    constructor
    · rintro ⟨heG, a, haK, b, hbI, rfl⟩
      refine ⟨heG, a, haK, b, ?_, rfl⟩
      have hbX := (Finset.mem_inter.mp hbI).1
      have hbB := (Finset.mem_inter.mp hbI).2
      by_cases hbp : b = p
      · exact Finset.mem_inter.mpr ⟨hbX, by simp [hbp]⟩
      · by_cases hbq : b = q
        · exact Finset.mem_inter.mpr ⟨hbX, by simp [hbq]⟩
        · have hb_sd : b ∈ B \ {p, q} := Finset.mem_sdiff.mpr ⟨hbB, by simp [hbp, hbq]⟩
          have hac : a ∈ Bᶜ := Finset.mem_compl.mpr (Finset.mem_sdiff.mp haK).2
          have hbz := (h.eq_zv_of_adj hb_sd hac heG.symm).1
          exact Finset.mem_inter.mpr ⟨hbX, by simp [hbz]⟩
    · rintro ⟨heG, a, haK, b, hbT, rfl⟩
      have hbX := (Finset.mem_inter.mp hbT).1
      have hbB : b ∈ B := by
        have h3 := (Finset.mem_inter.mp hbT).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h3
        rcases h3 with rfl | rfl | rfl <;> assumption
      exact ⟨heG, a, haK, b, Finset.mem_inter.mpr ⟨hbX, hbB⟩, rfl⟩
  have hH_cross : (H.crossEdgeFinset K T).card = (G.crossEdgeFinset K I).card := by
    rw [hcross_eq]; congr 1; ext e
    simp only [mem_crossEdgeFinset, mem_edgeFinset]
    constructor
    · rintro ⟨heH, a, haK, b, hbT, rfl⟩
      exact ⟨(hH_adj_compl a haK b).mp heH, a, haK, b, hbT, rfl⟩
    · rintro ⟨heG, a, haK, b, hbT, rfl⟩
      exact ⟨(hH_adj_compl a haK b).mpr heG, a, haK, b, hbT, rfl⟩
  have hX_edges := G.card_edgeFinsetOn_union_of_disjoint hK_disj_I
  rw [hX_eq, hX'.2.2] at hX_edges
  have hZ_edges := H.card_edgeFinsetOn_union_of_disjoint hK_disj_T
  rw [hZ_eq, hH_K, hH_cross] at hZ_edges
  have hH_pq : H.Adj p q := by simp [H, addEdge_adj, hpq]
  have hH_pz : H.Adj p z := by simp [H, addEdge_adj, hpz]
  have hH_qz : H.Adj q z := by simp [H, addEdge_adj, hqz]
  have hTsub : T ⊆ {p, q, z} := Finset.inter_subset_right
  have hT_cnt := card_edgeFinsetOn_sub_triple hH_pq hH_pz hH_qz hTsub
  by_cases hBX : B ⊆ X
  · -- Case 1: `B ⊆ X`
    have hIeqB : I = B := Finset.inter_eq_right.mpr hBX
    have hTeq : T = {p, q, z} := Finset.inter_eq_right.mpr (fun u hu ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> exact hBX ‹_›)
    have hT3 : T.card = 3 := by
      rw [hTeq, Finset.card_insert_of_notMem, Finset.card_pair hqz]; simp [hpq, hpz]
    have hHT3 := hT_cnt.2.2 hT3
    have hZne : Z ≠ S.erase w := fun hEq ↦ hXne <| by
      ext u; simp only [Finset.mem_compl, Finset.mem_singleton]
      constructor
      · exact fun huX heq ↦ hwX (heq ▸ huX)
      · intro huw
        by_cases huB : u ∈ B
        · exact hBX huB
        · have huS : u ∈ S := mem_shrinkSet.mpr (Or.inl huB)
          exact (Finset.mem_inter.mp (hEq.symm ▸ Finset.mem_erase.mpr ⟨huw, huS⟩)).1
    rw [hIeqB, hB'.2.2] at hX_edges
    rw [hIeqB] at hX_card hZ_edges
    exact hcontra hZne (by omega)
  · by_cases hI2 : 2 ≤ I.card
    · -- Case 2: `2 ≤ |X ∩ B|` and `B ⊄ X`
      have hXBu_ne : X ∪ B ≠ Finset.univ := fun hU ↦ by
        rcases Finset.mem_union.mp (hU.symm ▸ Finset.mem_univ w) with h1 | h2
        · exact hwX h1
        · exact hwB h2
      have ⟨_, hIcrit, _⟩ := hX.union_and_inter hG hBcrit hI2 hXBu_ne
      have hI' := (isCritical_iff_edgeFinsetOn G I).mp hIcrit
      have hpq_notI : ¬ (p ∈ I ∧ q ∈ I) := by
        rintro ⟨hpI, hqI⟩
        let I' : Finset ↥(B : Set V) := Finset.univ.filter fun a ↦ a.1 ∈ I
        have hI'_map : I'.map ⟨Subtype.val, Subtype.val_injective⟩ = I := by
          ext u; simp only [I', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ha
          · intro hu; exact ⟨⟨u, (Finset.mem_inter.mp hu).2⟩, hu, rfl⟩
        have hI'_card : I'.card = I.card := by
          rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hI'_map]
        have hI'_neU : I' ≠ Finset.univ := fun hU ↦ hBX fun u huB ↦ by
          have hmem : (⟨u, huB⟩ : ↥(B : Set V)) ∈ I' := hU.symm ▸ Finset.mem_univ _
          exact (Finset.mem_inter.mp (Finset.mem_filter.mp hmem).2).1
        have hI'_edges : (((G.addEdge p q).induce (B : Set V)).edgeFinsetOn I').card =
            ((G.addEdge p q).edgeFinsetOn I).card := by
          rw [card_edgeFinsetOn_eq_natCard_induce, natCard_edgeSet_induce_induce, hI'_map,
            ← card_edgeFinsetOn_eq_natCard_induce]
        have hle := hGB'.2.2 I' hI'_neU (by omega)
        rw [hI'_edges, hI'_card, card_edgeFinsetOn_addEdge_of_mem G hpq hnadj_pq hpI hqI,
          hI'.2.2] at hle
        omega
      have hZne : Z ≠ S.erase w := fun hEq ↦ hpq_notI <| by
        have hpS : p ∈ S.erase w := Finset.mem_erase.mpr
          ⟨fun heq ↦ hwB (heq ▸ hpB), mem_shrinkSet.mpr (Or.inr (Or.inl rfl))⟩
        have hqS : q ∈ S.erase w := Finset.mem_erase.mpr
          ⟨fun heq ↦ hwB (heq ▸ hqB), mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
        exact ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hEq.symm ▸ hpS)).1, hpB⟩,
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hEq.symm ▸ hqS)).1, hqB⟩⟩
      have hT_le2 : T.card ≤ 2 := by
        have h3_tri : ({p, q, z} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hqz]; simp [hpq, hpz]
        have hlt : T.card < 3 := by
          by_contra hge
          have hEq : T = {p, q, z} :=
            Finset.eq_of_subset_of_card_le hTsub (by omega)
          have hpT : p ∈ T := hEq.symm ▸ by simp
          have hqT : q ∈ T := hEq.symm ▸ by simp
          exact hpq_notI ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hpT).1, hpB⟩,
            Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hqT).1, hqB⟩⟩
        omega
      rw [hI'.2.2] at hX_edges
      by_cases hT2 : T.card = 2
      · have hHT1 := hT_cnt.2.1 hT2; exact hcontra hZne (by omega)
      · exact hcontra hZne (by omega)
    · -- Case 3: `|X ∩ B| ≤ 1`
      have hI_le1 : I.card ≤ 1 := by omega
      have hI_eq_T : I = T := by
        apply Finset.Subset.antisymm _ (fun a haT ↦ by
          have haX := (Finset.mem_inter.mp haT).1
          have ha3 := (Finset.mem_inter.mp haT).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha3
          refine Finset.mem_inter.mpr ⟨haX, ?_⟩
          rcases ha3 with rfl | rfl | rfl <;> assumption)
        intro u huI
        by_contra huT
        have huX := (Finset.mem_inter.mp huI).1
        have huB := (Finset.mem_inter.mp huI).2
        have hI_eq_u : I = {u} := by
          have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨u, huI⟩
          obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (by omega : I.card = 1)
          have huc : u = c := Finset.mem_singleton.mp (hc ▸ huI)
          rw [huc]; exact hc
        have hK_ne : K.Nonempty := by
          have h2 := hX'.2.1; exact Finset.card_pos.mp (by omega)
        obtain ⟨a, haK⟩ := hK_ne
        have haX : a ∈ X := (Finset.mem_sdiff.mp haK).1
        have hconn := hX.connected hG
        obtain ⟨walk⟩ := hconn ⟨u, huX⟩ ⟨a, haX⟩
        have hu_ne_a : (⟨u, huX⟩ : ↥(X : Set V)) ≠ ⟨a, haX⟩ := fun heq ↦ by
          have hval : u = a := congrArg Subtype.val heq
          exact (Finset.mem_sdiff.mp haK).2 (hval ▸ huB)
        cases walk with
        | nil => exact hu_ne_a rfl
        | @cons _ b _ hub _ =>
          have hbK : b.1 ∈ K := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp b.2, fun hbB ↦ ?_⟩
            have hbI : b.1 ∈ ({u} : Finset V) :=
              hI_eq_u ▸ Finset.mem_inter.mpr ⟨Finset.mem_coe.mp b.2, hbB⟩
            exact hub.ne (Subtype.ext (Finset.mem_singleton.mp hbI).symm)
          have hup : u ≠ p := fun heq ↦ huT (Finset.mem_inter.mpr ⟨huX, by simp [heq]⟩)
          have huq : u ≠ q := fun heq ↦ huT (Finset.mem_inter.mpr ⟨huX, by simp [heq]⟩)
          have hu_sd : u ∈ B \ {p, q} := Finset.mem_sdiff.mpr ⟨huB, by simp [hup, huq]⟩
          have hbc : b.1 ∈ Bᶜ := Finset.mem_compl.mpr (Finset.mem_sdiff.mp hbK).2
          have huz := (h.eq_zv_of_adj hu_sd hbc hub).1
          exact huT (Finset.mem_inter.mpr ⟨huX, by simp [huz]⟩)
      have hI_edges0 : (G.edgeFinsetOn I).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        induction e using Sym2.inductionOn with
        | _ a b =>
          obtain ⟨hab, ha, hb⟩ := edgeFinsetOn_mk_mem.mp he
          have hpair : ({a, b} : Finset V) ⊆ I := by
            intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
            · exact ha
            · rw [Finset.mem_singleton.mp ht']; exact hb
          have h2 := Finset.card_pair hab.ne ▸ Finset.card_le_card hpair
          omega
      have hZne : Z ≠ S.erase w := fun hEq ↦ by
        have hpS : p ∈ S.erase w := Finset.mem_erase.mpr
          ⟨fun heq ↦ hwB (heq ▸ hpB), mem_shrinkSet.mpr (Or.inr (Or.inl rfl))⟩
        have hqS : q ∈ S.erase w := Finset.mem_erase.mpr
          ⟨fun heq ↦ hwB (heq ▸ hqB), mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
        have hsub : ({p, q} : Finset V) ⊆ I := by
          intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hEq.symm ▸ hpS)).1, hpB⟩
          · rw [Finset.mem_singleton.mp ht']
            exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hEq.symm ▸ hqS)).1, hqB⟩
        have h2 := Finset.card_pair hpq ▸ Finset.card_le_card hsub
        omega
      rw [hI_eq_T] at hX_card hX_edges hI_edges0 hZ_edges
      exact hcontra hZne (by omega)

/-- Helper for `isThreeAdmAt_of_shrinkGraph`: rules out the case where `B` splits across both
sides of `(A, B₂)` with `p₁ ∈ B ∩ (A \ B₂)` and `q₁ ∈ B ∩ (B₂ \ A)`. -/
private lemma shrink_threeConn_opp {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) {B A B₂ : Finset V} {p q p₁ q₁ z v w x y a b : V}
    (h : G.IsOnePendant B p q z v) (hpq₁ : (p₁ = p ∧ q₁ = q) ∨ (p₁ = q ∧ q₁ = p))
    (hwc : w ∈ Bᶜ) (hxS : x ∈ shrinkSet B p q z) (hyS : y ∈ shrinkSet B p q z)
    (hGt₁_3 : ((shrinkGraph G B p q z).oneReduce
      ⟨w, Finset.mem_union_left _ hwc⟩ ⟨x, hxS⟩ ⟨y, hyS⟩).IsVertexConnected 3)
    (hGt₁_circ : ((shrinkGraph G B p q z).oneReduce
      ⟨w, Finset.mem_union_left _ hwc⟩ ⟨x, hxS⟩ ⟨y, hyS⟩).IsPlanarCircuit)
    (hAB_union : A ∪ B₂ = ({w} : Finset V)ᶜ) (hAB_inter : A ∩ B₂ = {a, b})
    (hwB₂ : w ∉ B₂) (hxA : x ∈ A) (hyA : y ∈ A) (hB₂crit : G.IsCritical B₂)
    (hno_cross : ∀ r ∈ A, r ∉ B₂ → ∀ t ∈ B₂, t ∉ A → ¬ (G.addEdge x y).Adj r t)
    (haB : a ∈ B) (hbB : b ∈ B)
    (hp₁L : p₁ ∈ B ∩ (A \ B₂)) (hq₁R : q₁ ∈ B ∩ (B₂ \ A)) :
    False := by
  classical
  have ⟨_, _, hpB, hqB, hzB, hpq, hpz, hqz, _, _, _, hBcrit, _, _⟩ := h
  have hwB : w ∉ B := Finset.mem_compl.mp hwc
  let S : Finset V := shrinkSet B p q z
  let w' : ↥(S : Set V) := ⟨w, Finset.mem_union_left _ hwc⟩
  let Gt₁ := (shrinkGraph G B p q z).oneReduce w' ⟨x, hxS⟩ ⟨y, hyS⟩
  let Vt₁ := {r : ↥(S : Set V) // r ≠ w'}
  have hp₁q₁ : p₁ ≠ q₁ := hpq₁.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hpq)
    (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hpq.symm)
  have hp₁z : p₁ ≠ z := hpq₁.elim (fun ⟨h1, _⟩ ↦ h1 ▸ hpz) (fun ⟨h1, _⟩ ↦ h1 ▸ hqz)
  have hq₁z : q₁ ≠ z := hpq₁.elim (fun ⟨_, h2⟩ ↦ h2 ▸ hqz) (fun ⟨_, h2⟩ ↦ h2 ▸ hpz)
  have hp₁S : p₁ ∈ S := by
    rcases hpq₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact mem_shrinkSet.mpr (Or.inr (Or.inl rfl))
    · exact mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hq₁S : q₁ ∈ S := by
    rcases hpq₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl rfl)))
    · exact mem_shrinkSet.mpr (Or.inr (Or.inl rfl))
  have hzS : z ∈ S := mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hp₁w : p₁ ≠ w := fun heq ↦ hwB (heq ▸ (Finset.mem_inter.mp hp₁L).1)
  have hq₁w : q₁ ≠ w := fun heq ↦ hwB (heq ▸ (Finset.mem_inter.mp hq₁R).1)
  have hzw : z ≠ w := fun heq ↦ hwB (heq ▸ hzB)
  let p₁' : Vt₁ := ⟨⟨p₁, hp₁S⟩, fun heq ↦ hp₁w (congrArg Subtype.val heq)⟩
  let q₁' : Vt₁ := ⟨⟨q₁, hq₁S⟩, fun heq ↦ hq₁w (congrArg Subtype.val heq)⟩
  let z' : Vt₁ := ⟨⟨z, hzS⟩, fun heq ↦ hzw (congrArg Subtype.val heq)⟩
  have htri_eq : ({p, q, z} : Finset V) = {p₁, q₁, z} := by
    rcases hpq₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  by_cases hD_ne : (B₂ \ B).Nonempty
  · -- Subcase 3b-ii: `(B₂ \ B).Nonempty` -> `((B₂ \ B) ∪ {q₁, z}, (S \ {w}) \ (B₂ \ B), q₁, z)`
    let D : Finset V := B₂ \ B
    have hB₂B_ge2 : 2 ≤ (B₂ ∩ B).card := by
      have haAB : a ∈ A ∩ B₂ := hAB_inter.symm ▸ Finset.mem_insert_self a {b}
      have hsub : ({a, q₁} : Finset V) ⊆ B₂ ∩ B := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp haAB).2, haB⟩
        · exact Finset.mem_inter.mpr
            ⟨(Finset.mem_sdiff.mp (Finset.mem_inter.mp hq₁R).2).1, (Finset.mem_inter.mp hq₁R).1⟩
      have haq : a ≠ q₁ := fun heq ↦
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hq₁R).2).2 (heq ▸ (Finset.mem_inter.mp haAB).1)
      exact Finset.card_pair haq ▸ Finset.card_le_card hsub
    have hB₂Bu_ne : B₂ ∪ B ≠ Finset.univ := fun hU ↦ by
      rcases Finset.mem_union.mp (hU.symm ▸ Finset.mem_univ w) with h1 | h2
      · exact hwB₂ h1
      · exact hwB h2
    have ⟨_, _, hcross_0⟩ := hB₂crit.union_and_inter hG hBcrit hB₂B_ge2 hB₂Bu_ne
    have hno_DB : ∀ r ∈ D, ∀ t ∈ B \ B₂, ¬ G.Adj r t :=
      crossEdgeFinset_eq_empty_iff.mp (Finset.card_eq_zero.mp hcross_0)
    have hD_notA : ∀ r ∈ D, r ∉ A := fun r hrD hrA ↦ by
      have hrB₂ := (Finset.mem_sdiff.mp hrD).1
      have hrB := (Finset.mem_sdiff.mp hrD).2
      have hab' : r ∈ ({a, b} : Finset V) := hAB_inter ▸ Finset.mem_inter.mpr ⟨hrA, hrB₂⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hab'
      rcases hab' with rfl | rfl <;> contradiction
    let Sw : Finset V := S.erase w
    let liftS : Finset V → Finset Vt₁ := fun T ↦ Finset.univ.filter fun r ↦ r.1.1 ∈ T
    have hlift_card : ∀ T ⊆ Sw, (liftS T).card = T.card := by
      intro T hT
      let f : Vt₁ ↪ V := ⟨fun r ↦ r.1.1, fun _ _ heq ↦ Subtype.ext (Subtype.ext heq)⟩
      have hmap : (liftS T).map f = T := by
        ext t; simp only [liftS, f, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r, hr, rfl⟩; exact hr
        · intro ht
          obtain ⟨htw, htS⟩ := Finset.mem_erase.mp (hT ht)
          exact ⟨⟨⟨t, htS⟩, fun heq ↦ htw (congrArg Subtype.val heq)⟩, ht, rfl⟩
      rw [← Finset.card_map f, hmap]
    have hD_sub : D ⊆ Sw := fun r hrD ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ hwB₂ (heq ▸ (Finset.mem_sdiff.mp hrD).1),
        mem_shrinkSet.mpr (Or.inl (Finset.mem_sdiff.mp hrD).2)⟩
    have hq₁D : q₁ ∉ D := fun h' ↦ (Finset.mem_sdiff.mp h').2 (Finset.mem_inter.mp hq₁R).1
    have hzD : z ∉ D := fun h' ↦ (Finset.mem_sdiff.mp h').2 hzB
    have hp₁D : p₁ ∉ D := fun h' ↦ (Finset.mem_sdiff.mp h').2 (Finset.mem_inter.mp hp₁L).1
    let C₁ : Finset Vt₁ := liftS (D ∪ {q₁, z})
    let C₂ : Finset Vt₁ := liftS (Sw \ D)
    have hC₁_sub : D ∪ {q₁, z} ⊆ Sw := Finset.union_subset hD_sub (by
      intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact Finset.mem_erase.mpr ⟨hq₁w, hq₁S⟩
      · rw [Finset.mem_singleton.mp ht']; exact Finset.mem_erase.mpr ⟨hzw, hzS⟩)
    have hsep : IsTwoSep Gt₁ C₁ C₂ q₁' z' := by
      refine ⟨?_, ?_, fun heq ↦ hq₁z (congrArg (fun r : Vt₁ ↦ r.1.1) heq), ?_, ?_, ?_⟩
      · ext r; simp only [C₁, C₂, liftS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, iff_true]
        have hrSw : r.1.1 ∈ Sw := Finset.mem_erase.mpr
          ⟨fun heq ↦ r.2 (Subtype.ext heq), Finset.mem_coe.mp r.1.2⟩
        by_cases hrD : r.1.1 ∈ D
        · exact Or.inl (Or.inl hrD)
        · exact Or.inr ⟨hrSw, hrD⟩
      · ext r; simp only [C₁, C₂, liftS, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hrD | hrq | hrz, _, hrnD⟩
          · exact (hrnD hrD).elim
          · exact Or.inl (Subtype.ext (Subtype.ext hrq))
          · exact Or.inr (Subtype.ext (Subtype.ext hrz))
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), Finset.mem_erase.mpr ⟨hq₁w, hq₁S⟩, hq₁D⟩
          · exact ⟨Or.inr (Or.inr rfl), Finset.mem_erase.mpr ⟨hzw, hzS⟩, hzD⟩
      · rw [hlift_card _ hC₁_sub, Finset.card_union_of_disjoint (by
          rw [Finset.disjoint_right]; intro t ht
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · exact hq₁D
          · rw [Finset.mem_singleton.mp ht']; exact hzD), Finset.card_pair hq₁z]
        have hDpos : 0 < D.card := hD_ne.card_pos
        omega
      · rw [hlift_card _ Finset.sdiff_subset]
        have hsub3 : ({p₁, q₁, z} : Finset V) ⊆ Sw \ D := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hp₁w, hp₁S⟩, hp₁D⟩
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hq₁w, hq₁S⟩, hq₁D⟩
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzw, hzS⟩, hzD⟩
        have h3 : ({p₁, q₁, z} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hq₁z]; simp [hp₁q₁, hp₁z]
        exact h3 ▸ Finset.card_le_card hsub3
      · intro r hr1 hr2 t ht2 ht1 hadj
        simp only [C₁, C₂, liftS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hr1 hr2 ht2 ht1
        have hrD : r.1.1 ∈ D := by
          rcases hr1 with h1 | h1 | h1
          · exact h1
          · exact (hr2 ⟨Finset.mem_erase.mpr ⟨h1.symm ▸ hq₁w, h1.symm ▸ hq₁S⟩,
              h1.symm ▸ hq₁D⟩).elim
          · exact (hr2 ⟨Finset.mem_erase.mpr ⟨h1.symm ▸ hzw, h1.symm ▸ hzS⟩,
              h1.symm ▸ hzD⟩).elim
        have hrA : r.1.1 ∉ A := hD_notA r.1.1 hrD
        have hrc : r.1.1 ∈ Bᶜ := Finset.mem_compl.mpr (Finset.mem_sdiff.mp hrD).2
        have hrB₂ : r.1.1 ∈ B₂ := (Finset.mem_sdiff.mp hrD).1
        have htD : t.1.1 ∉ D := ht2.2
        have htq : t.1.1 ≠ q₁ := fun heq ↦ ht1 (Or.inr (Or.inl heq))
        have htz : t.1.1 ≠ z := fun heq ↦ ht1 (Or.inr (Or.inr heq))
        have hGadj : G.Adj r.1.1 t.1.1 := by
          rcases ((shrinkGraph G B p q z).oneReduce_adj w' ⟨x, hxS⟩ ⟨y, hyS⟩ r t).mp hadj with
            h1 | ⟨_, h2⟩
          · exact (shrinkGraph_adj_of_mem_compl hpB hqB hzB hrc).mp h1
          · exfalso; rcases Sym2.eq_iff.mp h2 with ⟨hrx, _⟩ | ⟨hry, _⟩
            · exact hrA (congrArg Subtype.val hrx ▸ hxA)
            · exact hrA (congrArg Subtype.val hry ▸ hyA)
        by_cases htB : t.1.1 ∈ B
        · have htp₁ : t.1.1 = p₁ := by
            have h3 : t.1.1 ∈ ({p₁, q₁, z} : Finset V) := by
              rw [← htri_eq]
              rcases mem_shrinkSet.mp (Finset.mem_coe.mp t.1.2) with h1 | h1 | h1 | h1
              · exact (h1 htB).elim
              · simp [h1]
              · simp [h1]
              · simp [h1]
            simp only [Finset.mem_insert, Finset.mem_singleton] at h3
            rcases h3 with h1 | h1 | h1
            · exact h1
            · exact (htq h1).elim
            · exact (htz h1).elim
          exact hno_DB r.1.1 hrD t.1.1 (Finset.mem_sdiff.mpr
            ⟨htB, htp₁ ▸ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp₁L).2).2⟩) hGadj
        · have htB₂ : t.1.1 ∉ B₂ := fun htB₂ ↦ htD (Finset.mem_sdiff.mpr ⟨htB₂, htB⟩)
          have htw : t.1.1 ≠ w := fun heq ↦ t.2 (Subtype.ext heq)
          have ht_cw : t.1.1 ∈ ({w} : Finset V)ᶜ := Finset.mem_compl.mpr (by simp [htw])
          have htA : t.1.1 ∈ A := (Finset.mem_union.mp (hAB_union.symm ▸ ht_cw)).resolve_right htB₂
          exact hno_cross t.1.1 htA htB₂ r.1.1 hrB₂ hrA
            ((G.addEdge_adj x y t.1.1 r.1.1).mpr (Or.inl hGadj.symm))
    exact hsep.not_isVertexConnected_three hGt₁_3
  · -- Subcase 3b-i: `B₂ ⊆ B` -> `Gt₁.neighborFinset q₁' ⊆ {p₁', z'}`, contradicting `3 ≤ deg`
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hD_ne
    have hsub : Gt₁.neighborFinset q₁' ⊆ {p₁', z'} := by
      intro r hr
      have hadj : Gt₁.Adj q₁' r := (Gt₁.mem_neighborFinset q₁' r).mp hr
      by_cases hrB : r.1.1 ∈ B
      · have h3 : r.1.1 ∈ ({p₁, q₁, z} : Finset V) := by
          rw [← htri_eq]
          rcases mem_shrinkSet.mp (Finset.mem_coe.mp r.1.2) with h1 | h1 | h1 | h1
          · exact (h1 hrB).elim
          · simp [h1]
          · simp [h1]
          · simp [h1]
        simp only [Finset.mem_insert, Finset.mem_singleton] at h3
        rcases h3 with h1 | h1 | h1
        · have heq : r = p₁' := Subtype.ext (Subtype.ext h1); simp [heq]
        · exact (hadj.ne (Subtype.ext (Subtype.ext h1.symm))).elim
        · have heq : r = z' := Subtype.ext (Subtype.ext h1); simp [heq]
      · exfalso
        have hrB₂ : r.1.1 ∉ B₂ := fun hrB₂ ↦ hrB (hD_ne hrB₂)
        have hrw : r.1.1 ≠ w := fun heq ↦ r.2 (Subtype.ext heq)
        have hr_cw : r.1.1 ∈ ({w} : Finset V)ᶜ := Finset.mem_compl.mpr (by simp [hrw])
        have hrA : r.1.1 ∈ A := (Finset.mem_union.mp (hAB_union.symm ▸ hr_cw)).resolve_right hrB₂
        have hadd_adj : (G.addEdge x y).Adj r.1.1 q₁ := by
          rcases ((shrinkGraph G B p q z).oneReduce_adj w' ⟨x, hxS⟩ ⟨y, hyS⟩ q₁' r).mp hadj with
            h1 | ⟨hne, h2⟩
          · have hGadj := ((shrinkGraph_adj_of_mem_compl hpB hqB hzB
              (Finset.mem_compl.mpr hrB)).mp h1.symm)
            exact (G.addEdge_adj x y r.1.1 q₁).mpr (Or.inl hGadj)
          · refine (G.addEdge_adj x y r.1.1 q₁).mpr
              (Or.inr ⟨fun heq ↦ hne (Subtype.ext heq.symm), ?_⟩)
            rcases Sym2.eq_iff.mp h2 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
            · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val h2', congrArg Subtype.val h1⟩)
            · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val h2', congrArg Subtype.val h1⟩)
        exact hno_cross r.1.1 hrA hrB₂ q₁ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hq₁R).2).1
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hq₁R).2).2 hadd_adj
    have hdeg3 : 3 ≤ Gt₁.degree q₁' := hGt₁_circ.three_le_degree q₁'
    have hle2 : Gt₁.degree q₁' ≤ 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    omega

/-- Triangle-shrinking transfer: if `(B, p, q, z, v)` is a $1$-pendant of a $3$-connected planar
circuit `G` with `(G + pq)[B]` $3$-connected, then every `w ∈ Bᶜ` that is $3$-admissible in
`shrinkGraph G B p q z` at `(x, y)` is $3$-admissible in `G` at `(x, y)`. -/
theorem IsOnePendant.isThreeAdmAt_of_shrinkGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) (h3 : G.IsVertexConnected 3)
    {B : Finset V} {p q z v w x y : V} (h : G.IsOnePendant B p q z v)
    (hGB3 : ((G.addEdge p q).induce (B : Set V)).IsVertexConnected 3)
    (hwc : w ∈ Bᶜ) (hxS : x ∈ shrinkSet B p q z) (hyS : y ∈ shrinkSet B p q z)
    (hadm : (shrinkGraph G B p q z).IsThreeAdmAt
      ⟨w, Finset.mem_union_left _ hwc⟩ ⟨x, hxS⟩ ⟨y, hyS⟩) :
    G.IsThreeAdmAt w x y := by
  classical
  have hcirc := isCircuitAdmAt_of_shrinkGraph hG h hwc hxS hyS hadm.1
  refine ⟨hcirc, ?_⟩
  by_contra hnot3
  obtain ⟨A, B₂, a, b, u, hAB_union, hAB_inter, hab, _, _, hwA, hwB₂, hxA, hyA, hxy_notB₂,
    _, hwu, huB₂, huA, _, hB₂crit, hno_cross, hda_A, hdb_A, hda_B₂, hdb_B₂⟩ :=
    extract_twoSep_of_oneReduce hG h3 hcirc hnot3
  have ⟨_, _, hpB, hqB, hzB, hpq, hpz, hqz, _, _, _, hBcrit, _, _⟩ := h
  have hwB : w ∉ B := Finset.mem_compl.mp hwc
  let S : Finset V := shrinkSet B p q z
  let w' : ↥(S : Set V) := ⟨w, Finset.mem_union_left _ hwc⟩
  let Gt₁ := (shrinkGraph G B p q z).oneReduce w' ⟨x, hxS⟩ ⟨y, hyS⟩
  have hGt₁_3 : Gt₁.IsVertexConnected 3 := hadm.2
  have hGt₁_circ : Gt₁.IsPlanarCircuit := hadm.1.2.2.2.2.2
  let Vt₁ := {r : ↥(S : Set V) // r ≠ w'}
  let Sw : Finset V := S.erase w
  let liftS : Finset V → Finset Vt₁ := fun T ↦ Finset.univ.filter fun r ↦ r.1.1 ∈ T
  have hlift_card : ∀ T ⊆ Sw, (liftS T).card = T.card := by
    intro T hT
    let f : Vt₁ ↪ V := ⟨fun r ↦ r.1.1, fun _ _ heq ↦ Subtype.ext (Subtype.ext heq)⟩
    have hmap : (liftS T).map f = T := by
      ext t; simp only [liftS, f, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, hr, rfl⟩; exact hr
      · intro ht
        obtain ⟨htw, htS⟩ := Finset.mem_erase.mp (hT ht)
        exact ⟨⟨⟨t, htS⟩, fun heq ↦ htw (congrArg Subtype.val heq)⟩, ht, rfl⟩
    rw [← Finset.card_map f, hmap]
  have huS : u ∈ S := by
    by_cases huB : u ∈ B
    · by_cases hup : u = p
      · exact mem_shrinkSet.mpr (Or.inr (Or.inl hup))
      · by_cases huq : u = q
        · exact mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl huq)))
        · have hu_sd : u ∈ B \ {p, q} := Finset.mem_sdiff.mpr ⟨huB, by simp [hup, huq]⟩
          exact mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inr (h.eq_zv_of_adj hu_sd hwc hwu.symm).1)))
    · exact mem_shrinkSet.mpr (Or.inl huB)
  have haAB : a ∈ A ∩ B₂ := hAB_inter.symm ▸ Finset.mem_insert_self a {b}
  have hbAB : b ∈ A ∩ B₂ :=
    hAB_inter.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have haw : a ≠ w := fun heq ↦ hwA (heq ▸ (Finset.mem_inter.mp haAB).1)
  have hbw : b ≠ w := fun heq ↦ hwA (heq ▸ (Finset.mem_inter.mp hbAB).1)
  have hzw : z ≠ w := fun heq ↦ hwB (heq ▸ hzB)
  have hzS : z ∈ S := mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inr rfl)))
  -- Helper: build a 2-separation of `Gt₁` from `(A ∩ S, B₂ ∩ S, a, b)` whenever `a, b ∈ S` and
  -- one of `B ⊆ A` or `B ⊆ B₂` holds (giving `z` on one side and `u`/`x`/`y` on the other)
  have hkill_lift : a ∈ S → b ∈ S → 3 ≤ (A ∩ S).card → 3 ≤ (B₂ ∩ S).card →
      (B ⊆ A ∨ B ⊆ B₂) → False := by
    intro haS hbS hAS3 hBS3 hBside
    let a' : Vt₁ := ⟨⟨a, haS⟩, fun heq ↦ haw (congrArg Subtype.val heq)⟩
    let b' : Vt₁ := ⟨⟨b, hbS⟩, fun heq ↦ hbw (congrArg Subtype.val heq)⟩
    have hAS_sub : A ∩ S ⊆ Sw := fun t ht ↦ Finset.mem_erase.mpr
      ⟨fun heq ↦ hwA (heq ▸ (Finset.mem_inter.mp ht).1), (Finset.mem_inter.mp ht).2⟩
    have hBS_sub : B₂ ∩ S ⊆ Sw := fun t ht ↦ Finset.mem_erase.mpr
      ⟨fun heq ↦ hwB₂ (heq ▸ (Finset.mem_inter.mp ht).1), (Finset.mem_inter.mp ht).2⟩
    have hsep : IsTwoSep Gt₁ (liftS (A ∩ S)) (liftS (B₂ ∩ S)) a' b' := by
      refine ⟨?_, ?_, fun heq ↦ hab (congrArg (fun r : Vt₁ ↦ r.1.1) heq), ?_, ?_, ?_⟩
      · ext r; simp only [liftS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter, iff_true]
        have hrw : r.1.1 ≠ w := fun heq ↦ r.2 (Subtype.ext heq)
        have hrc : r.1.1 ∈ ({w} : Finset V)ᶜ := Finset.mem_compl.mpr (by simp [hrw])
        rcases Finset.mem_union.mp (hAB_union.symm ▸ hrc) with hrA | hrB₂
        · exact Or.inl ⟨hrA, Finset.mem_coe.mp r.1.2⟩
        · exact Or.inr ⟨hrB₂, Finset.mem_coe.mp r.1.2⟩
      · ext r; simp only [liftS, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hrA, _⟩, ⟨hrB₂, _⟩⟩
          have hab' : r.1.1 ∈ ({a, b} : Finset V) := hAB_inter ▸ Finset.mem_inter.mpr ⟨hrA, hrB₂⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hab'
          rcases hab' with h1 | h1
          · exact Or.inl (Subtype.ext (Subtype.ext h1))
          · exact Or.inr (Subtype.ext (Subtype.ext h1))
        · rintro (rfl | rfl)
          · exact ⟨⟨(Finset.mem_inter.mp haAB).1, haS⟩, ⟨(Finset.mem_inter.mp haAB).2, haS⟩⟩
          · exact ⟨⟨(Finset.mem_inter.mp hbAB).1, hbS⟩, ⟨(Finset.mem_inter.mp hbAB).2, hbS⟩⟩
      · rw [hlift_card _ hAS_sub]; exact hAS3
      · rw [hlift_card _ hBS_sub]; exact hBS3
      · intro r hrA hrB₂ t htB₂ htA hadj
        simp only [liftS, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter] at hrA hrB₂ htB₂ htA
        have hr_nB₂ : r.1.1 ∉ B₂ := fun h' ↦ hrB₂ ⟨h', hrA.2⟩
        have ht_nA : t.1.1 ∉ A := fun h' ↦ htA ⟨h', htB₂.2⟩
        have hadd_adj : (G.addEdge x y).Adj r.1.1 t.1.1 := by
          rcases ((shrinkGraph G B p q z).oneReduce_adj w' ⟨x, hxS⟩ ⟨y, hyS⟩ r t).mp hadj with
            h1 | ⟨hne, h2⟩
          · have hGadj : G.Adj r.1.1 t.1.1 := by
              rcases hBside with hBA | hBB₂
              · have htc : t.1.1 ∈ Bᶜ := Finset.mem_compl.mpr fun htB ↦ ht_nA (hBA htB)
                exact ((shrinkGraph_adj_of_mem_compl hpB hqB hzB htc).mp h1.symm).symm
              · have hrc : r.1.1 ∈ Bᶜ := Finset.mem_compl.mpr fun hrB ↦ hr_nB₂ (hBB₂ hrB)
                exact (shrinkGraph_adj_of_mem_compl hpB hqB hzB hrc).mp h1
            exact (G.addEdge_adj x y r.1.1 t.1.1).mpr (Or.inl hGadj)
          · refine (G.addEdge_adj x y r.1.1 t.1.1).mpr
              (Or.inr ⟨fun heq ↦ hne (Subtype.ext heq), ?_⟩)
            rcases Sym2.eq_iff.mp h2 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
            · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2'⟩)
            · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2'⟩)
        exact hno_cross r.1.1 hrA.1 hr_nB₂ t.1.1 htB₂.1 ht_nA hadd_adj
    exact hsep.not_isVertexConnected_three hGt₁_3
  let L : Finset V := B ∩ (A \ B₂)
  let R : Finset V := B ∩ (B₂ \ A)
  by_cases hR_ne : R.Nonempty
  · by_cases hL_ne : L.Nonempty
    · -- Case 3: Both `L` and `R` nonempty
      have hB_cov : ∀ t : ↥(B : Set V), t.1 ∈ L ∨ t.1 ∈ R ∨ t.1 = a ∨ t.1 = b := by
        intro t
        have htw : t.1 ≠ w := fun heq ↦ hwB (heq ▸ Finset.mem_coe.mp t.2)
        have htc : t.1 ∈ ({w} : Finset V)ᶜ := Finset.mem_compl.mpr (by simp [htw])
        by_cases htA : t.1 ∈ A
        · by_cases htB₂ : t.1 ∈ B₂
          · have hab' : t.1 ∈ ({a, b} : Finset V) := hAB_inter ▸ Finset.mem_inter.mpr ⟨htA, htB₂⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hab'
            exact Or.inr (Or.inr hab')
          · exact Or.inl (Finset.mem_inter.mpr ⟨Finset.mem_coe.mp t.2,
              Finset.mem_sdiff.mpr ⟨htA, htB₂⟩⟩)
        · have htB₂ : t.1 ∈ B₂ := (Finset.mem_union.mp (hAB_union.symm ▸ htc)).resolve_left htA
          exact Or.inr (Or.inl (Finset.mem_inter.mpr ⟨Finset.mem_coe.mp t.2,
            Finset.mem_sdiff.mpr ⟨htB₂, htA⟩⟩))
      let liftB : Finset V → Finset ↥(B : Set V) := fun T ↦ Finset.univ.filter fun r ↦ r.1 ∈ T
      have hliftB_card : ∀ T ⊆ B, (liftB T).card = T.card := by
        intro T hT
        let f : ↥(B : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
        have hmap : (liftB T).map f = T := by
          ext t; simp only [liftB, f, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨r, hr, rfl⟩; exact hr
          · intro ht; exact ⟨⟨t, hT ht⟩, ht, rfl⟩
        rw [← Finset.card_map f, hmap]
      have hB2 := hBcrit.isVertexConnected_two hG
      have hno_LR_G : ∀ r ∈ liftB L, ∀ t ∈ liftB R, ¬ (G.induce (B : Set V)).Adj r t := by
        intro r hrL t htR hadj
        simp only [liftB, Finset.mem_filter, Finset.mem_univ, true_and] at hrL htR
        exact hno_cross r.1 (Finset.mem_sdiff.mp (Finset.mem_inter.mp hrL).2).1
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hrL).2).2 t.1
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp htR).2).1
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp htR).2).2
          ((G.addEdge_adj x y r.1 t.1).mpr (Or.inl hadj))
      have hLB_ne : (liftB L).Nonempty := by
        obtain ⟨t, ht⟩ := hL_ne
        exact ⟨⟨t, (Finset.mem_inter.mp ht).1⟩, by simp [liftB, ht]⟩
      have hRB_ne : (liftB R).Nonempty := by
        obtain ⟨t, ht⟩ := hR_ne
        exact ⟨⟨t, (Finset.mem_inter.mp ht).1⟩, by simp [liftB, ht]⟩
      have hdisj_LRB : Disjoint (liftB L) (liftB R) := by
        rw [Finset.disjoint_left]; intro r hrL hrR
        simp only [liftB, Finset.mem_filter, Finset.mem_univ, true_and] at hrL hrR
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hrL).2).2
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hrR).2).1
      have haB_hbB : a ∈ B ∧ b ∈ B := by
        by_contra hnot
        by_cases haB : a ∈ B
        · have hbB : b ∉ B := fun h' ↦ hnot ⟨haB, h'⟩
          apply not_one_cut_of_isVertexConnected_two (hB2 (by omega)) hLB_ne hRB_ne (c := ⟨a, haB⟩)
          · simp only [liftB, Finset.mem_filter, Finset.mem_univ, true_and]
            exact fun h' ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp h').2).2
              (Finset.mem_inter.mp haAB).2
          · simp only [liftB, Finset.mem_filter, Finset.mem_univ, true_and]
            exact fun h' ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp h').2).2
              (Finset.mem_inter.mp haAB).1
          · exact hdisj_LRB
          · ext r; simp only [liftB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_singleton, iff_true]
            rcases hB_cov r with h1 | h2 | h3' | h4
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr h2)
            · exact Or.inr (Subtype.ext h3')
            · exact (hbB (h4 ▸ Finset.mem_coe.mp r.2)).elim
          · exact hno_LR_G
        · by_cases hbB : b ∈ B
          · apply not_one_cut_of_isVertexConnected_two (hB2 (by omega))
              hLB_ne hRB_ne (c := ⟨b, hbB⟩)
            · simp only [liftB, Finset.mem_filter, Finset.mem_univ, true_and]
              exact fun h' ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp h').2).2
                (Finset.mem_inter.mp hbAB).2
            · simp only [liftB, Finset.mem_filter, Finset.mem_univ, true_and]
              exact fun h' ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp h').2).2
                (Finset.mem_inter.mp hbAB).1
            · exact hdisj_LRB
            · ext r; simp only [liftB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                true_and, Finset.mem_singleton, iff_true]
              rcases hB_cov r with h1 | h2 | h3' | h4
              · exact Or.inl (Or.inl h1)
              · exact Or.inl (Or.inr h2)
              · exact (haB (h3' ▸ Finset.mem_coe.mp r.2)).elim
              · exact Or.inr (Subtype.ext h4)
            · exact hno_LR_G
          · apply not_zero_cut_of_isVertexConnected_two (hB2 (by omega)) hLB_ne hRB_ne hdisj_LRB
            · ext r; simp only [liftB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                true_and, iff_true]
              rcases hB_cov r with h1 | h2 | h3' | h4
              · exact Or.inl h1
              · exact Or.inr h2
              · exact (haB (h3' ▸ Finset.mem_coe.mp r.2)).elim
              · exact (hbB (h4 ▸ Finset.mem_coe.mp r.2)).elim
            · exact hno_LR_G
      obtain ⟨haB, hbB⟩ := haB_hbB
      by_cases hopp : (p ∈ L ∧ q ∈ R) ∨ (q ∈ L ∧ p ∈ R)
      · rcases hopp with ⟨hpL, hqR⟩ | ⟨hqL, hpR⟩
        · exact shrink_threeConn_opp hG h (Or.inl ⟨rfl, rfl⟩) hwc hxS hyS hGt₁_3 hGt₁_circ
            hAB_union hAB_inter hwB₂ hxA hyA hB₂crit hno_cross haB hbB hpL hqR
        · exact shrink_threeConn_opp hG h (Or.inr ⟨rfl, rfl⟩) hwc hxS hyS hGt₁_3 hGt₁_circ
            hAB_union hAB_inter hwB₂ hxA hyA hB₂crit hno_cross haB hbB hqL hpR
      · push Not at hopp
        have haL : a ∉ L := fun h' ↦
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h').2).2 (Finset.mem_inter.mp haAB).2
        have hbL : b ∉ L := fun h' ↦
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h').2).2 (Finset.mem_inter.mp hbAB).2
        have haR : a ∉ R := fun h' ↦
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h').2).2 (Finset.mem_inter.mp haAB).1
        have hbR : b ∉ R := fun h' ↦
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h').2).2 (Finset.mem_inter.mp hbAB).1
        have hsepB : IsTwoSep ((G.addEdge p q).induce (B : Set V))
            (liftB (L ∪ {a, b})) (liftB (R ∪ {a, b})) ⟨a, haB⟩ ⟨b, hbB⟩ := by
          refine ⟨?_, ?_, fun heq ↦ hab (congrArg Subtype.val heq), ?_, ?_, ?_⟩
          · ext r; simp only [liftB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, Finset.mem_singleton, iff_true]
            rcases hB_cov r with h1 | h2 | h3' | h4
            · exact Or.inl (Or.inl h1)
            · exact Or.inr (Or.inl h2)
            · exact Or.inl (Or.inr (Or.inl h3'))
            · exact Or.inl (Or.inr (Or.inr h4))
          · ext r; simp only [liftB, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hr1, hr2⟩
              rcases hr1 with h1 | h1 | h1
              · rcases hr2 with h2 | h2 | h2
                · exact ((Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2
                    (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).1).elim
                · exact Or.inl (Subtype.ext h2)
                · exact Or.inr (Subtype.ext h2)
              · exact Or.inl (Subtype.ext h1)
              · exact Or.inr (Subtype.ext h1)
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
              · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩
          · have hLsubB : L ⊆ B := Finset.inter_subset_left
            rw [hliftB_card _ (Finset.union_subset hLsubB (by
              intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
              · exact haB
              · rw [Finset.mem_singleton.mp ht']; exact hbB)), Finset.card_union_of_disjoint (by
              rw [Finset.disjoint_right]; intro t ht
              rcases Finset.mem_insert.mp ht with rfl | ht'
              · exact haL
              · rw [Finset.mem_singleton.mp ht']; exact hbL), Finset.card_pair hab]
            have hLpos : 0 < L.card := hL_ne.card_pos; omega
          · have hRsubB : R ⊆ B := Finset.inter_subset_left
            rw [hliftB_card _ (Finset.union_subset hRsubB (by
              intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
              · exact haB
              · rw [Finset.mem_singleton.mp ht']; exact hbB)), Finset.card_union_of_disjoint (by
              rw [Finset.disjoint_right]; intro t ht
              rcases Finset.mem_insert.mp ht with rfl | ht'
              · exact haR
              · rw [Finset.mem_singleton.mp ht']; exact hbR), Finset.card_pair hab]
            have hRpos : 0 < R.card := hR_ne.card_pos; omega
          · intro r hr1 hr2 t ht2 ht1 hadj
            simp only [liftB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_insert, Finset.mem_singleton] at hr1 hr2 ht2 ht1
            have hrL : r.1 ∈ L := hr1.resolve_right (fun h' ↦ hr2 (Or.inr h'))
            have htR : t.1 ∈ R := ht2.resolve_right (fun h' ↦ ht1 (Or.inr h'))
            rcases (G.addEdge_adj p q r.1 t.1).mp hadj with h1 | ⟨_, h2⟩
            · exact hno_LR_G r (by simp [liftB, hrL]) t (by simp [liftB, htR]) h1
            · rcases Sym2.eq_iff.mp h2 with ⟨hrp, htq⟩ | ⟨hrq, htp⟩
              · exact hopp.1 (hrp ▸ hrL) (htq ▸ htR)
              · exact hopp.2 (hrq ▸ hrL) (htp ▸ htR)
        exact hsepB.not_isVertexConnected_three hGB3
    · -- Case 2: `L = ∅`, so `B ⊆ B₂`
      rw [Finset.not_nonempty_iff_eq_empty] at hL_ne
      have hBB₂ : B ⊆ B₂ := fun t htB ↦ by
        by_contra htB₂
        have htw : t ≠ w := fun heq ↦ hwB (heq ▸ htB)
        have htc : t ∈ ({w} : Finset V)ᶜ := Finset.mem_compl.mpr (by simp [htw])
        have htA : t ∈ A := (Finset.mem_union.mp (hAB_union.symm ▸ htc)).resolve_right htB₂
        have : t ∈ L := Finset.mem_inter.mpr ⟨htB, Finset.mem_sdiff.mpr ⟨htA, htB₂⟩⟩
        rw [hL_ne] at this; exact Finset.notMem_empty t this
      have hnot_sdiff : ∀ c : V,
          2 ≤ ((A \ B₂).filter fun t ↦ G.Adj c t ∨ (c ≠ t ∧ s(c, t) = s(x, y))).card →
          c ∉ B \ {p, q} := by
        intro c hc2 hc_sd
        let F := (A \ B₂).filter fun t ↦ G.Adj c t ∨ (c ≠ t ∧ s(c, t) = s(x, y))
        change 2 ≤ F.card at hc2
        by_cases hcz : c = z
        · subst hcz
          by_cases hzx : c = x ∨ c = y
          · have hwc_adj : G.Adj w c := by
              rcases hzx with h1 | h1
              · rw [h1]; exact hcirc.2.1
              · rw [h1]; exact hcirc.2.2.1
            have hwv : w = v := (h.eq_zv_of_adj hc_sd hwc hwc_adj.symm).2
            have hsub : F ⊆ if c = x then {y} else {x} := by
              intro t ht
              obtain ⟨htAB, h1 | ⟨_, h2⟩⟩ := Finset.mem_filter.mp ht
              · have htc : t ∈ Bᶜ := Finset.mem_compl.mpr fun htB ↦
                  (Finset.mem_sdiff.mp htAB).2 (hBB₂ htB)
                have htv := (h.eq_zv_of_adj hc_sd htc h1).2
                exact (hwA (hwv ▸ htv ▸ (Finset.mem_sdiff.mp htAB).1)).elim
              · rcases Sym2.eq_iff.mp h2 with ⟨hcx, hty⟩ | ⟨hcy, htx⟩
                · simp [hcx, hty]
                · have hcx : c ≠ x := fun h' ↦ hcirc.2.2.2.1 (h'.symm.trans hcy)
                  simp [hcx, htx]
            have hle1 : F.card ≤ 1 := (Finset.card_le_card hsub).trans (by split_ifs <;> simp)
            omega
          · push Not at hzx
            have hsub : F ⊆ {v} := by
              intro t ht
              obtain ⟨htAB, h1 | ⟨_, h2⟩⟩ := Finset.mem_filter.mp ht
              · have htc : t ∈ Bᶜ := Finset.mem_compl.mpr fun htB ↦
                  (Finset.mem_sdiff.mp htAB).2 (hBB₂ htB)
                exact Finset.mem_singleton.mpr (h.eq_zv_of_adj hc_sd htc h1).2
              · rcases Sym2.eq_iff.mp h2 with ⟨hcx, _⟩ | ⟨hcy, _⟩
                · exact (hzx.1 hcx).elim
                · exact (hzx.2 hcy).elim
            have hle1 : F.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
            omega
        · have hsub : F ⊆ if c = x then {y} else {x} := by
            intro t ht
            obtain ⟨htAB, h1 | ⟨_, h2⟩⟩ := Finset.mem_filter.mp ht
            · have htc : t ∈ Bᶜ := Finset.mem_compl.mpr fun htB ↦
                (Finset.mem_sdiff.mp htAB).2 (hBB₂ htB)
              exact (hcz (h.eq_zv_of_adj hc_sd htc h1).1).elim
            · rcases Sym2.eq_iff.mp h2 with ⟨hcx, hty⟩ | ⟨hcy, htx⟩
              · simp [hcx, hty]
              · have hcx : c ≠ x := fun h' ↦ hcirc.2.2.2.1 (h'.symm.trans hcy)
                simp [hcx, htx]
          have hle1 : F.card ≤ 1 := (Finset.card_le_card hsub).trans (by split_ifs <;> simp)
          omega
      have ha_nsd := hnot_sdiff a hda_A
      have hb_nsd := hnot_sdiff b hdb_A
      have haS : a ∈ S := by
        by_cases haB : a ∈ B
        · by_contra haS'
          exact ha_nsd (Finset.mem_sdiff.mpr ⟨haB, by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h' ↦ haS' (mem_shrinkSet.mpr (Or.inr (Or.inl h'))),
              fun h' ↦ haS' (mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl h'))))⟩⟩)
        · exact mem_shrinkSet.mpr (Or.inl haB)
      have hbS : b ∈ S := by
        by_cases hbB : b ∈ B
        · by_contra hbS'
          exact hb_nsd (Finset.mem_sdiff.mpr ⟨hbB, by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h' ↦ hbS' (mem_shrinkSet.mpr (Or.inr (Or.inl h'))),
              fun h' ↦ hbS' (mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl h'))))⟩⟩)
        · exact mem_shrinkSet.mpr (Or.inl hbB)
      have hza : z ≠ a := fun heq ↦ ha_nsd (heq ▸ Finset.mem_sdiff.mpr ⟨hzB, by
        simp [hpz.symm, hqz.symm]⟩)
      have hzb : z ≠ b := fun heq ↦ hb_nsd (heq ▸ Finset.mem_sdiff.mpr ⟨hzB, by
        simp [hpz.symm, hqz.symm]⟩)
      have hBS3 : 3 ≤ (B₂ ∩ S).card := by
        have hsub : ({a, b, z} : Finset V) ⊆ B₂ ∩ S := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp haAB).2, haS⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hbAB).2, hbS⟩
          · exact Finset.mem_inter.mpr ⟨hBB₂ hzB, hzS⟩
        have h3 : ({a, b, z} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hzb.symm]; simp [hab, hza.symm]
        exact h3 ▸ Finset.card_le_card hsub
      have hAS3 : 3 ≤ (A ∩ S).card := by
        obtain ⟨c, hcA, hcB₂, hcS⟩ : ∃ c, c ∈ A ∧ c ∉ B₂ ∧ c ∈ S := by
          by_cases hxB₂ : x ∈ B₂
          · exact ⟨y, hyA, fun hyB₂ ↦ hxy_notB₂ ⟨hxB₂, hyB₂⟩, hyS⟩
          · exact ⟨x, hxA, hxB₂, hxS⟩
        have hca : c ≠ a := fun heq ↦ hcB₂ (heq ▸ (Finset.mem_inter.mp haAB).2)
        have hcb : c ≠ b := fun heq ↦ hcB₂ (heq ▸ (Finset.mem_inter.mp hbAB).2)
        have hsub : ({a, b, c} : Finset V) ⊆ A ∩ S := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp haAB).1, haS⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hbAB).1, hbS⟩
          · exact Finset.mem_inter.mpr ⟨hcA, hcS⟩
        have h3 : ({a, b, c} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hcb.symm]; simp [hab, hca.symm]
        exact h3 ▸ Finset.card_le_card hsub
      exact hkill_lift haS hbS hAS3 hBS3 (Or.inr hBB₂)
  · -- Case 1: `R = ∅`, so `B ⊆ A`
    rw [Finset.not_nonempty_iff_eq_empty] at hR_ne
    have hBA : B ⊆ A := fun t htB ↦ by
      by_contra htA
      have htw : t ≠ w := fun heq ↦ hwB (heq ▸ htB)
      have htc : t ∈ ({w} : Finset V)ᶜ := Finset.mem_compl.mpr (by simp [htw])
      have htB₂ : t ∈ B₂ := (Finset.mem_union.mp (hAB_union.symm ▸ htc)).resolve_left htA
      have : t ∈ R := Finset.mem_inter.mpr ⟨htB, Finset.mem_sdiff.mpr ⟨htB₂, htA⟩⟩
      rw [hR_ne] at this; exact Finset.notMem_empty t this
    have hnot_sdiff : ∀ c : V, 2 ≤ (G.neighborFinset c ∩ (B₂ \ A)).card → c ∉ B \ {p, q} := by
      intro c hc2 hc_sd
      have hsub : G.neighborFinset c ∩ (B₂ \ A) ⊆ {v} := by
        intro t ht
        obtain ⟨hnbr, ht_sd⟩ := Finset.mem_inter.mp ht
        have htc : t ∈ Bᶜ := Finset.mem_compl.mpr fun htB ↦
          (Finset.mem_sdiff.mp ht_sd).2 (hBA htB)
        exact Finset.mem_singleton.mpr
          (h.eq_zv_of_adj hc_sd htc ((G.mem_neighborFinset c t).mp hnbr)).2
      have hle1 : (G.neighborFinset c ∩ (B₂ \ A)).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      omega
    have ha_nsd := hnot_sdiff a hda_B₂
    have hb_nsd := hnot_sdiff b hdb_B₂
    have haS : a ∈ S := by
      by_cases haB : a ∈ B
      · by_contra haS'
        exact ha_nsd (Finset.mem_sdiff.mpr ⟨haB, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h' ↦ haS' (mem_shrinkSet.mpr (Or.inr (Or.inl h'))),
            fun h' ↦ haS' (mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl h'))))⟩⟩)
      · exact mem_shrinkSet.mpr (Or.inl haB)
    have hbS : b ∈ S := by
      by_cases hbB : b ∈ B
      · by_contra hbS'
        exact hb_nsd (Finset.mem_sdiff.mpr ⟨hbB, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h' ↦ hbS' (mem_shrinkSet.mpr (Or.inr (Or.inl h'))),
            fun h' ↦ hbS' (mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl h'))))⟩⟩)
      · exact mem_shrinkSet.mpr (Or.inl hbB)
    have hza : z ≠ a := fun heq ↦ ha_nsd (heq ▸ Finset.mem_sdiff.mpr ⟨hzB, by
      simp [hpz.symm, hqz.symm]⟩)
    have hzb : z ≠ b := fun heq ↦ hb_nsd (heq ▸ Finset.mem_sdiff.mpr ⟨hzB, by
      simp [hpz.symm, hqz.symm]⟩)
    have hua : u ≠ a := fun heq ↦ huA (heq ▸ (Finset.mem_inter.mp haAB).1)
    have hub : u ≠ b := fun heq ↦ huA (heq ▸ (Finset.mem_inter.mp hbAB).1)
    have hAS3 : 3 ≤ (A ∩ S).card := by
      have hsub : ({a, b, z} : Finset V) ⊆ A ∩ S := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp haAB).1, haS⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hbAB).1, hbS⟩
        · exact Finset.mem_inter.mpr ⟨hBA hzB, hzS⟩
      have h3 : ({a, b, z} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hzb.symm]; simp [hab, hza.symm]
      exact h3 ▸ Finset.card_le_card hsub
    have hBS3 : 3 ≤ (B₂ ∩ S).card := by
      have hsub : ({a, b, u} : Finset V) ⊆ B₂ ∩ S := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp haAB).2, haS⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hbAB).2, hbS⟩
        · exact Finset.mem_inter.mpr ⟨huB₂, huS⟩
      have h3 : ({a, b, u} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hub.symm]; simp [hab, hua.symm]
      exact h3 ▸ Finset.card_le_card hsub
    exact hkill_lift haS hbS hAS3 hBS3 (Or.inl hBA)

/-- Corollary of triangle-shrinking transfer: if `(B, p, q, z, v)` is a $1$-pendant of a
$3$-connected planar circuit `G` with `(G + pq)[B]` $3$-connected, then every `w ∈ Bᶜ` that is
$3$-admissible in `shrinkGraph G B p q z` is $3$-admissible in `G`. -/
theorem IsOnePendant.isThreeAdm_of_shrinkGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) (h3 : G.IsVertexConnected 3)
    {B : Finset V} {p q z v w : V} (h : G.IsOnePendant B p q z v)
    (hGB3 : ((G.addEdge p q).induce (B : Set V)).IsVertexConnected 3)
    (hwc : w ∈ Bᶜ)
    (hadm : (shrinkGraph G B p q z).IsThreeAdm ⟨w, Finset.mem_union_left _ hwc⟩) :
    G.IsThreeAdm w := by
  obtain ⟨x', y', hxy⟩ := hadm
  exact ⟨x'.1, y'.1, h.isThreeAdmAt_of_shrinkGraph hG h3 hGB3 hwc x'.2 y'.2 hxy⟩

end ShrinkTransfer

end SimpleGraph
