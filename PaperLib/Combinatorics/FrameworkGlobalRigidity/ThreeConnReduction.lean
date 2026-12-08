module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.LobeReduction

/-!
# Jackson–Jordán Inductive Reduction for $3$-Connected $M$-Connected Graphs

This module proves **Jackson–Jordán Theorem 6.1** (Jackson–Jordán 2005, *J. Combin. Theory Ser. B*
94(1), 1–29): every $3$-vertex-connected, $M$-connected graph `G` on `|V| ≥ 5` vertices either has
an edge whose deletion preserves both $3$-vertex-connectivity and $M$-connectivity, or has a
$3$-$M$-admissible vertex (`SimpleGraph.exists_edge_delete_or_oneReduce_threeConn_isMConnected`).
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.FrameworkGlobalRigidity (IsTwoSep)

section ThreeConnReduction

universe u
variable {V : Type u}

private lemma card_coe_set {S : Finset V} : Fintype.card ↥(S : Set V) = S.card :=
  Fintype.card_of_subtype S fun _ ↦ Finset.mem_coe

private lemma not_zero_cut_deleteEdge_of_isVertexConnected_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h4 : 4 ≤ Fintype.card V) (h2 : G.IsVertexConnected 2) {x y : V}
    {L R : Finset V} (hxL : x ∈ L) (hyR : y ∈ R) (hdisj : Disjoint L R)
    (hcov : L ∪ R = Finset.univ)
    (hno : ∀ u ∈ L, ∀ v ∈ R, ¬ (G.deleteEdges {s(x, y)}).Adj u v) : False := by
  have hLR_card : L.card + R.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hcov, Finset.card_univ]
  by_cases hL2 : 2 ≤ L.card
  · have hLe_ne : (L.erase x).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hxL]; omega)
    apply not_one_cut_of_isVertexConnected_two h2 hLe_ne ⟨y, hyR⟩
      (Finset.notMem_erase x L) (fun hxR ↦ Finset.disjoint_left.mp hdisj hxL hxR)
      (Finset.disjoint_of_subset_left (Finset.erase_subset x L) hdisj)
    · ext t; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, Finset.mem_univ,
        iff_true]
      by_cases htx : t = x
      · exact Or.inr htx
      · rcases Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ t) with hL | hR
        · exact Or.inl (Or.inl ⟨htx, hL⟩)
        · exact Or.inl (Or.inr hR)
    · intro u hu v hv hadj
      obtain ⟨hux, huL⟩ := Finset.mem_erase.mp hu
      have hne : s(u, v) ≠ s(x, y) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hux h1
        · exact Finset.disjoint_left.mp hdisj huL (h1 ▸ hyR)
      exact hno u huL v hv (deleteEdges_adj.mpr ⟨hadj, hne⟩)
  · have hR2 : 2 ≤ R.card := by omega
    have hRe_ne : (R.erase y).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hyR]; omega)
    apply not_one_cut_of_isVertexConnected_two h2 ⟨x, hxL⟩ hRe_ne
      (fun hyL ↦ Finset.disjoint_left.mp hdisj hyL hyR) (Finset.notMem_erase y R)
      (Finset.disjoint_of_subset_right (Finset.erase_subset y R) hdisj)
    · ext t; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, Finset.mem_univ,
        iff_true]
      by_cases hty : t = y
      · exact Or.inr hty
      · rcases Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ t) with hL | hR
        · exact Or.inl (Or.inl hL)
        · exact Or.inl (Or.inr ⟨hty, hR⟩)
    · intro u hu v hv hadj
      obtain ⟨hvy, hvR⟩ := Finset.mem_erase.mp hv
      have hne : s(u, v) ≠ s(x, y) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hvy h2
        · exact Finset.disjoint_left.mp hdisj hu (h1 ▸ hyR)
      exact hno u hu v hvR (deleteEdges_adj.mpr ⟨hadj, hne⟩)

private lemma not_small_boundary_of_isVertexConnected_three {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) {U S : Finset V} {w : V} (hUne : U.Nonempty)
    (hdisj : Disjoint U S) (hScard : S.card ≤ 2) (hwU : w ∉ U) (hwS : w ∉ S)
    (hno : ∀ u ∈ U, ∀ t : V, t ∉ U → t ∉ S → ¬ G.Adj u t) : False := by
  have hS_lt : ((S : Set V).encard) < 3 := by
    rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast (by omega : S.card < 3)
  obtain ⟨u₀, hu₀⟩ := hUne
  have hu₀S : u₀ ∉ S := Finset.disjoint_left.mp hdisj hu₀
  have hpre := (SimpleGraph.isVertexConnected_iff.mp h3).2 hS_lt
  obtain ⟨p⟩ := hpre ⟨u₀, hu₀S⟩ ⟨w, hwS⟩
  have hstay : ∀ {a b : ↥((S : Set V)ᶜ)}, (G.induce (S : Set V)ᶜ).Walk a b →
      a.1 ∈ U → b.1 ∈ U := by
    intro a b walk
    induction walk with
    | nil => exact id
    | @cons x y z hadj _ ih =>
      intro hxU
      apply ih
      by_contra hyU
      exact hno x.1 hxU y.1 hyU y.2 hadj
  exact hwU (hstay p hu₀)

variable [Fintype V] [DecidableEq V]

private lemma kill_zero_twoSep_lobe {G : SimpleGraph V} {B X Y : Finset V} {x y r s : V}
    (hB4 : 4 ≤ B.card) (hB2 : (G.induce (B : Set V)).IsVertexConnected 2)
    (hxB : x ∈ B) (hyB : y ∈ B)
    (hsep : IsTwoSep (G.deleteEdges {s(x, y)}) X Y r s)
    (hxX : x ∈ X \ {r, s}) (hyY : y ∈ Y \ {r, s})
    (hrB : r ∉ B) (hsB : s ∉ B) : False := by
  have hx_notY : x ∉ Y := fun h ↦ (Finset.mem_sdiff.mp hxX).2
    (hsep.2.1 ▸ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hxX).1, h⟩)
  have hy_notX : y ∉ X := fun h ↦ (Finset.mem_sdiff.mp hyY).2
    (hsep.2.1 ▸ Finset.mem_inter.mpr ⟨h, (Finset.mem_sdiff.mp hyY).1⟩)
  let L : Finset V := B ∩ (X \ Y)
  let R : Finset V := B ∩ (Y \ X)
  let Lb : Finset ↥(B : Set V) := Finset.univ.filter fun u ↦ u.1 ∈ L
  let Rb : Finset ↥(B : Set V) := Finset.univ.filter fun u ↦ u.1 ∈ R
  apply not_zero_cut_deleteEdge_of_isVertexConnected_two (by rwa [card_coe_set]) hB2
    (x := ⟨x, hxB⟩) (y := ⟨y, hyB⟩) (L := Lb) (R := Rb)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_inter.mpr
      ⟨hxB, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hxX).1, hx_notY⟩⟩⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_inter.mpr
      ⟨hyB, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hyY).1, hy_notX⟩⟩⟩)
  · rw [Finset.disjoint_left]; intro u huL huR
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_filter.mp huL).2).2).2
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_filter.mp huR).2).2).1
  · ext u; simp only [Lb, Rb, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    have huB : u.1 ∈ B := Finset.mem_coe.mp u.2
    have hnot_rs : u.1 ∉ ({r, s} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hrB (h ▸ huB), fun h ↦ hsB (h ▸ huB)⟩
    rcases Finset.mem_union.mp (hsep.1.symm ▸ Finset.mem_univ u.1) with huX | huY
    · exact Or.inl (Finset.mem_inter.mpr ⟨huB, Finset.mem_sdiff.mpr ⟨huX, fun huY ↦
        hnot_rs (hsep.2.1 ▸ Finset.mem_inter.mpr ⟨huX, huY⟩)⟩⟩)
    · exact Or.inr (Finset.mem_inter.mpr ⟨huB, Finset.mem_sdiff.mpr ⟨huY, fun huX ↦
        hnot_rs (hsep.2.1 ▸ Finset.mem_inter.mpr ⟨huX, huY⟩)⟩⟩)
  · intro u huL v hvR hadj
    obtain ⟨hGuv, hne'⟩ := deleteEdges_adj.mp hadj
    have hG'uv : (G.deleteEdges {s(x, y)}).Adj u.1 v.1 :=
      deleteEdges_adj.mpr ⟨hGuv, fun h ↦ hne' (by
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩))⟩
    exact hsep.2.2.2.2.2 u.1
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_filter.mp huL).2).2).1
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_filter.mp huL).2).2).2
      v.1 (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hvR).2).2).1
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hvR).2).2).2 hG'uv

private lemma kill_one_twoSep_lobe {G : SimpleGraph V} {B X Y : Finset V} {p q x y r s c : V}
    (hxB : x ∈ B) (hyB : y ∈ B)
    (hH'2 : (((G.deleteEdges {s(x, y)}).addEdge p q).induce (B : Set V)).IsVertexConnected 2)
    (hsep : IsTwoSep (G.deleteEdges {s(x, y)}) X Y r s)
    (hxX : x ∈ X \ {r, s}) (hyY : y ∈ Y \ {r, s})
    (hcB : c ∈ B) (hc_rs : c ∈ ({r, s} : Finset V))
    (huniq : ∀ t ∈ ({r, s} : Finset V), t ∈ B → t = c)
    (hno_pq : ¬ ((p ∈ B ∩ (X \ Y) ∧ q ∈ B ∩ (Y \ X)) ∨
      (q ∈ B ∩ (X \ Y) ∧ p ∈ B ∩ (Y \ X)))) : False := by
  have hx_notY : x ∉ Y := fun h ↦ (Finset.mem_sdiff.mp hxX).2
    (hsep.2.1 ▸ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hxX).1, h⟩)
  have hy_notX : y ∉ X := fun h ↦ (Finset.mem_sdiff.mp hyY).2
    (hsep.2.1 ▸ Finset.mem_inter.mpr ⟨h, (Finset.mem_sdiff.mp hyY).1⟩)
  let L : Finset V := B ∩ (X \ Y)
  let R : Finset V := B ∩ (Y \ X)
  let Lb : Finset ↥(B : Set V) := Finset.univ.filter fun u ↦ u.1 ∈ L
  let Rb : Finset ↥(B : Set V) := Finset.univ.filter fun u ↦ u.1 ∈ R
  let c' : ↥(B : Set V) := ⟨c, hcB⟩
  have hcX : c ∈ X := (Finset.mem_inter.mp (hsep.2.1.symm ▸ hc_rs)).1
  have hcY : c ∈ Y := (Finset.mem_inter.mp (hsep.2.1.symm ▸ hc_rs)).2
  have hcL : c ∉ L := fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2 hcY
  have hcR : c ∉ R := fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2 hcX
  apply not_one_cut_of_isVertexConnected_two hH'2 (L := Lb) (R := Rb) (c := c')
    ⟨⟨x, hxB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_inter.mpr
      ⟨hxB, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hxX).1, hx_notY⟩⟩⟩⟩
    ⟨⟨y, hyB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_inter.mpr
      ⟨hyB, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hyY).1, hy_notX⟩⟩⟩⟩
    (by simp [Lb, c', hcL]) (by simp [Rb, c', hcR])
  · rw [Finset.disjoint_left]; intro u huL huR
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_filter.mp huL).2).2).2
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_filter.mp huR).2).2).1
  · ext u; simp only [Lb, Rb, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton, iff_true]
    have huB : u.1 ∈ B := Finset.mem_coe.mp u.2
    by_cases hu_rs : u.1 ∈ ({r, s} : Finset V)
    · exact Or.inr (Subtype.ext (huniq u.1 hu_rs huB))
    · rcases Finset.mem_union.mp (hsep.1.symm ▸ Finset.mem_univ u.1) with huX | huY
      · exact Or.inl (Or.inl (Finset.mem_inter.mpr ⟨huB, Finset.mem_sdiff.mpr ⟨huX, fun huY ↦
          hu_rs (hsep.2.1 ▸ Finset.mem_inter.mpr ⟨huX, huY⟩)⟩⟩))
      · exact Or.inl (Or.inr (Finset.mem_inter.mpr ⟨huB, Finset.mem_sdiff.mpr ⟨huY, fun huX ↦
          hu_rs (hsep.2.1 ▸ Finset.mem_inter.mpr ⟨huX, huY⟩)⟩⟩))
  · intro u huL v hvR hadj
    have huL' : u.1 ∈ L := (Finset.mem_filter.mp huL).2
    have hvR' : v.1 ∈ R := (Finset.mem_filter.mp hvR).2
    rcases ((G.deleteEdges {s(x, y)}).addEdge_adj p q u.1 v.1).mp hadj with hG'uv | ⟨_, hpq'⟩
    · exact hsep.2.2.2.2.2 u.1 (Finset.mem_sdiff.mp (Finset.mem_inter.mp huL').2).1
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp huL').2).2
        v.1 (Finset.mem_sdiff.mp (Finset.mem_inter.mp hvR').2).1
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hvR').2).2 hG'uv
    · rcases Sym2.eq_iff.mp hpq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hno_pq (Or.inl ⟨huL', hvR'⟩)
      · exact hno_pq (Or.inr ⟨huL', hvR'⟩)

private lemma kill_nonempty_U_pq_in_R {G : SimpleGraph V} {B X Y : Finset V}
    {a b p q x y r s : V} (h3 : G.IsVertexConnected 3)
    (hB4 : 4 ≤ B.card) (hB2 : (G.induce (B : Set V)).IsVertexConnected 2)
    (hbB : b ∈ B) (haB : a ∉ B)
    (hcr : ∀ u ∈ B \ {p, q}, ∀ v ∈ Bᶜ, G.Adj u v → u = b ∧ v = a)
    (hxB : x ∈ B) (hyB : y ∈ B)
    (hH'2 : (((G.deleteEdges {s(x, y)}).addEdge p q).induce (B : Set V)).IsVertexConnected 2)
    (hsep : IsTwoSep (G.deleteEdges {s(x, y)}) X Y r s)
    (hxX : x ∈ X \ {r, s}) (hyY : y ∈ Y \ {r, s}) (haX : a ∈ X) (hbX : b ∈ X)
    (hpR : p ∈ B ∩ (Y \ X)) (hqR : q ∈ B ∩ (Y \ X)) : False := by
  let L : Finset V := B ∩ (X \ Y)
  let R : Finset V := B ∩ (Y \ X)
  let W : Finset V := Bᶜ ∩ (X \ Y)
  have hrs : r ≠ s := hsep.2.2.1
  have hdisj_LR : Disjoint L R := by
    rw [Finset.disjoint_left]; intro t htL htR
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp htL).2).2
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp htR).2).1
  have hp_not_rs : p ∉ ({r, s} : Finset V) := fun h ↦
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp hpR).2).2
      (Finset.mem_inter.mp (hsep.2.1.symm ▸ h)).1
  have hq_not_rs : q ∉ ({r, s} : Finset V) := fun h ↦
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp hqR).2).2
      (Finset.mem_inter.mp (hsep.2.1.symm ▸ h)).1
  have hno_pq_LR : ¬ ((p ∈ L ∧ q ∈ R) ∨ (q ∈ L ∧ p ∈ R)) := by
    rintro (⟨hpL, _⟩ | ⟨hqL, _⟩)
    · exact Finset.disjoint_left.mp hdisj_LR hpL hpR
    · exact Finset.disjoint_left.mp hdisj_LR hqL hqR
  by_cases hW : W.Nonempty
  · have hdisj_W_rs : Disjoint W ({r, s} : Finset V) := by
      rw [Finset.disjoint_left]; intro w hwW hwrs
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hwW).2).2
        (Finset.mem_inter.mp (hsep.2.1.symm ▸ hwrs)).2
    have hW_out : ∀ w ∈ W, ∀ t : V, t ∉ W → t ∉ ({r, s} : Finset V) → t ≠ b → ¬ G.Adj w t := by
      intro w hwW t htW htrs htb hGwt
      obtain ⟨hwc, hwXY⟩ := Finset.mem_inter.mp hwW
      obtain ⟨hwX, hwY⟩ := Finset.mem_sdiff.mp hwXY
      have hwB : w ∉ B := Finset.mem_compl.mp hwc
      have hG'wt : (G.deleteEdges {s(x, y)}).Adj w t := deleteEdges_adj.mpr ⟨hGwt, fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hwB (h1 ▸ hxB)
        · exact hwB (h1 ▸ hyB)⟩
      have htX : t ∈ X := by
        by_contra htX'
        have htY : t ∈ Y := (Finset.mem_union.mp (hsep.1.symm ▸ Finset.mem_univ t)).resolve_left
          htX'
        exact hsep.2.2.2.2.2 w hwX hwY t htY htX' hG'wt
      have htY : t ∉ Y := fun htY ↦ htrs (hsep.2.1 ▸ Finset.mem_inter.mpr ⟨htX, htY⟩)
      have htXY : t ∈ X \ Y := Finset.mem_sdiff.mpr ⟨htX, htY⟩
      have htB : t ∈ B := by
        by_contra htB'
        exact htW (Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr htB', htXY⟩)
      have htL : t ∈ L := Finset.mem_inter.mpr ⟨htB, htXY⟩
      have htpq : t ∉ ({p, q} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ Finset.disjoint_left.mp hdisj_LR (h ▸ htL) hpR,
          fun h ↦ Finset.disjoint_left.mp hdisj_LR (h ▸ htL) hqR⟩
      exact htb (hcr t (Finset.mem_sdiff.mpr ⟨htB, htpq⟩) w hwc hGwt.symm).1
    have hy_notW : y ∉ W := fun h ↦ Finset.mem_compl.mp (Finset.mem_inter.mp h).1 hyB
    have hy_not_rs : y ∉ ({r, s} : Finset V) := (Finset.mem_sdiff.mp hyY).2
    have hy_notX : y ∉ X := fun h ↦ hy_not_rs
      (hsep.2.1 ▸ Finset.mem_inter.mpr ⟨h, (Finset.mem_sdiff.mp hyY).1⟩)
    have hy_ne_b : y ≠ b := fun h ↦ hy_notX (h ▸ hbX)
    by_cases hbrs : b ∈ ({r, s} : Finset V)
    · exact not_small_boundary_of_isVertexConnected_three h3 hW hdisj_W_rs
        Finset.card_le_two hy_notW hy_not_rs (fun w hw t htW htrs ↦
          hW_out w hw t htW htrs (fun h ↦ htrs (h ▸ hbrs)))
    · have hnbr_W : ∀ c ∈ ({r, s} : Finset V), ∃ w ∈ W, G.Adj w c := by
        intro c hc
        by_contra hno_c; push Not at hno_c
        let d := if c = r then s else r
        have hd_rs : d ∈ ({r, s} : Finset V) := by simp only [d]; split_ifs <;> simp
        have hcov_rs : ∀ t ∈ ({r, s} : Finset V), t = c ∨ t = d := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht hc
          simp only [d]; rcases hc with rfl | rfl
          · simp only [↓reduceIte]; exact ht
          · simp only [hrs.symm, ↓reduceIte]; exact ht.symm
        have hdisj_db : Disjoint W ({d, b} : Finset V) := by
          rw [Finset.disjoint_left]; intro w hwW hwd
          rcases Finset.mem_insert.mp hwd with rfl | h'
          · exact Finset.disjoint_left.mp hdisj_W_rs hwW hd_rs
          · exact Finset.mem_compl.mp (Finset.mem_inter.mp hwW).1
              (Finset.mem_singleton.mp h' ▸ hbB)
        exact not_small_boundary_of_isVertexConnected_three h3 hW hdisj_db
          Finset.card_le_two hy_notW (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h ↦ hy_not_rs (h ▸ hd_rs), hy_ne_b⟩)
          (fun w hw t htW htS hadj ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htS
            by_cases htrs : t ∈ ({r, s} : Finset V)
            · rcases hcov_rs t htrs with rfl | rfl
              · exact hno_c w hw hadj
              · exact htS.1 rfl
            · exact hW_out w hw t htW htrs htS.2 hadj)
      have hnotB_rs : ∀ c ∈ ({r, s} : Finset V), c ∉ B := by
        intro c hc hcB
        obtain ⟨w, hwW, hGwc⟩ := hnbr_W c hc
        have hcpq : c ∉ ({p, q} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ hp_not_rs (h ▸ hc), fun h ↦ hq_not_rs (h ▸ hc)⟩
        have hcb : c = b :=
          (hcr c (Finset.mem_sdiff.mpr ⟨hcB, hcpq⟩) w (Finset.mem_inter.mp hwW).1 hGwc.symm).1
        exact hbrs (hcb ▸ hc)
      exact kill_zero_twoSep_lobe hB4 hB2 hxB hyB hsep hxX hyY
        (hnotB_rs r (by simp)) (hnotB_rs s (by simp))
  · have ha_rs : a ∈ ({r, s} : Finset V) := by
      by_contra ha_not
      have haY : a ∉ Y := fun haY ↦ ha_not (hsep.2.1 ▸ Finset.mem_inter.mpr ⟨haX, haY⟩)
      exact hW ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr haB,
        Finset.mem_sdiff.mpr ⟨haX, haY⟩⟩⟩
    by_cases hrB : r ∈ B
    · have hsB : s ∉ B := by
        rcases Finset.mem_insert.mp ha_rs with rfl | h'
        · exact (haB hrB).elim
        · rw [← Finset.mem_singleton.mp h']; exact haB
      exact kill_one_twoSep_lobe hxB hyB hH'2 hsep hxX hyY hrB (by simp) (fun t ht htB ↦ by
        rcases Finset.mem_insert.mp ht with rfl | h'
        · rfl
        · exact (hsB (Finset.mem_singleton.mp h' ▸ htB)).elim) hno_pq_LR
    · by_cases hsB : s ∈ B
      · exact kill_one_twoSep_lobe hxB hyB hH'2 hsep hxX hyY hsB (by simp) (fun t ht htB ↦ by
          rcases Finset.mem_insert.mp ht with rfl | h'
          · exact (hrB htB).elim
          · exact Finset.mem_singleton.mp h') hno_pq_LR
      · exact kill_zero_twoSep_lobe hB4 hB2 hxB hyB hsep hxX hyY hrB hsB

private lemma kill_nonempty_U_twoSep_lobe {G : SimpleGraph V} {B X Y : Finset V}
    {a b p q x y r s : V} (h3 : G.IsVertexConnected 3)
    (hB4 : 4 ≤ B.card) (hB2 : (G.induce (B : Set V)).IsVertexConnected 2)
    (hpB : p ∈ B) (hqB : q ∈ B) (hbB : b ∈ B) (haB : a ∉ B)
    (hcr : ∀ u ∈ B \ {p, q}, ∀ v ∈ Bᶜ, G.Adj u v → u = b ∧ v = a)
    (hxB : x ∈ B) (hyB : y ∈ B)
    (hH'2 : (((G.deleteEdges {s(x, y)}).addEdge p q).induce (B : Set V)).IsVertexConnected 2)
    (hsep : IsTwoSep (G.deleteEdges {s(x, y)}) X Y r s)
    (hxX : x ∈ X \ {r, s}) (hyY : y ∈ Y \ {r, s}) (haX : a ∈ X) (hbX : b ∈ X)
    (hU : (Bᶜ ∩ (Y \ X)).Nonempty) : False := by
  let L : Finset V := B ∩ (X \ Y)
  let R : Finset V := B ∩ (Y \ X)
  let U : Finset V := Bᶜ ∩ (Y \ X)
  have hrs : r ≠ s := hsep.2.2.1
  have hdisj_LR : Disjoint L R := by
    rw [Finset.disjoint_left]; intro t htL htR
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp htL).2).2
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp htR).2).1
  have hU_out : ∀ u ∈ U, ∀ t : V, t ∉ U → t ∉ ({r, s} : Finset V) →
      t ∉ ({p, q} ∩ R : Finset V) → ¬ G.Adj u t := by
    intro u huU t htU htrs htpqR hGut
    obtain ⟨huc, huYX⟩ := Finset.mem_inter.mp huU
    obtain ⟨huY, huX⟩ := Finset.mem_sdiff.mp huYX
    have huB : u ∉ B := Finset.mem_compl.mp huc
    have hG'ut : (G.deleteEdges {s(x, y)}).Adj u t := deleteEdges_adj.mpr ⟨hGut, fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact huB (h1 ▸ hxB)
      · exact huB (h1 ▸ hyB)⟩
    have htY : t ∈ Y := by
      by_contra htY'
      have htX : t ∈ X := (Finset.mem_union.mp (hsep.1.symm ▸ Finset.mem_univ t)).resolve_right
        htY'
      exact hsep.2.2.2.2.2 t htX htY' u huY huX hG'ut.symm
    have htX : t ∉ X := fun htX ↦ htrs (hsep.2.1 ▸ Finset.mem_inter.mpr ⟨htX, htY⟩)
    have htYX : t ∈ Y \ X := Finset.mem_sdiff.mpr ⟨htY, htX⟩
    have htB : t ∈ B := by
      by_contra htB'
      exact htU (Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr htB', htYX⟩)
    have htR : t ∈ R := Finset.mem_inter.mpr ⟨htB, htYX⟩
    have htpq : t ∉ ({p, q} : Finset V) := fun h ↦ htpqR (Finset.mem_inter.mpr ⟨h, htR⟩)
    have hua : u = a := (hcr t (Finset.mem_sdiff.mpr ⟨htB, htpq⟩) u huc hGut.symm).2
    exact huX (hua ▸ haX)
  have hx_notU : x ∉ U := fun h ↦ Finset.mem_compl.mp (Finset.mem_inter.mp h).1 hxB
  have hx_not_rs : x ∉ ({r, s} : Finset V) := (Finset.mem_sdiff.mp hxX).2
  have hx_notR : x ∉ R := fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2
    (Finset.mem_sdiff.mp hxX).1
  have hdisj_U_rs : Disjoint U ({r, s} : Finset V) := by
    rw [Finset.disjoint_left]; intro u huU hurs
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp huU).2).2
      (Finset.mem_inter.mp (hsep.2.1.symm ▸ hurs)).1
  have hkill_one_pq : ∀ {p₁ q₁ : V}, ({p₁, q₁} : Finset V) = {p, q} →
      p₁ ∈ R → q₁ ∉ R → q₁ ∈ B → False := by
    intro p₁ q₁ hpq_eq hp₁R hq₁R hq₁B
    have hp₁_not_rs : p₁ ∉ ({r, s} : Finset V) := fun h ↦
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp₁R).2).2
        (Finset.mem_inter.mp (hsep.2.1.symm ▸ h)).1
    have hp₁B : p₁ ∈ B := (Finset.mem_inter.mp hp₁R).1
    have hnbr_U : ∀ c ∈ ({r, s} : Finset V), ∃ u ∈ U, G.Adj u c := by
      intro c hc
      by_contra hno_c; push Not at hno_c
      let d := if c = r then s else r
      have hd_rs : d ∈ ({r, s} : Finset V) := by simp only [d]; split_ifs <;> simp
      have hcov_rs : ∀ t ∈ ({r, s} : Finset V), t = c ∨ t = d := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht hc
        simp only [d]; rcases hc with rfl | rfl
        · simp only [↓reduceIte]; exact ht
        · simp only [hrs.symm, ↓reduceIte]; exact ht.symm
      have hdisj_dp : Disjoint U ({d, p₁} : Finset V) := by
        rw [Finset.disjoint_left]; intro u huU hud
        rcases Finset.mem_insert.mp hud with rfl | h'
        · exact Finset.disjoint_left.mp hdisj_U_rs huU hd_rs
        · exact Finset.mem_compl.mp (Finset.mem_inter.mp huU).1
            (Finset.mem_singleton.mp h' ▸ hp₁B)
      exact not_small_boundary_of_isVertexConnected_three h3 hU hdisj_dp
        Finset.card_le_two hx_notU (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ hx_not_rs (h ▸ hd_rs), fun h ↦ hx_notR (h ▸ hp₁R)⟩)
        (fun u hu t htU htS hadj ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htS
          by_cases htrs : t ∈ ({r, s} : Finset V)
          · rcases hcov_rs t htrs with rfl | rfl
            · exact hno_c u hu hadj
            · exact htS.1 rfl
          · exact hU_out u hu t htU htrs (fun h ↦ by
              obtain ⟨htpq, htR⟩ := Finset.mem_inter.mp h
              rw [← hpq_eq] at htpq
              rcases Finset.mem_insert.mp htpq with rfl | h'
              · exact htS.2 rfl
              · exact hq₁R (Finset.mem_singleton.mp h' ▸ htR)) hadj)
    have hB_eq_q₁ : ∀ c ∈ ({r, s} : Finset V), c ∈ B → c = q₁ := by
      intro c hc hcB
      obtain ⟨u, huU, hGuc⟩ := hnbr_U c hc
      by_contra hcq₁
      have hcp₁ : c ≠ p₁ := fun h ↦ hp₁_not_rs (h ▸ hc)
      have hcpq : c ∉ ({p, q} : Finset V) := by rw [← hpq_eq]; simp [hcp₁, hcq₁]
      have hua : u = a :=
        (hcr c (Finset.mem_sdiff.mpr ⟨hcB, hcpq⟩) u (Finset.mem_inter.mp huU).1 hGuc.symm).2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp huU).2).2 (hua ▸ haX)
    by_cases hq₁_rs : q₁ ∈ ({r, s} : Finset V)
    · have hq₁L : q₁ ∉ L := fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2
        (Finset.mem_inter.mp (hsep.2.1.symm ▸ hq₁_rs)).2
      have hno_pq : ¬ ((p ∈ L ∧ q ∈ R) ∨ (q ∈ L ∧ p ∈ R)) := by
        have hp_or : p = p₁ ∨ p = q₁ := by
          have h1 : p ∈ ({p₁, q₁} : Finset V) := hpq_eq.symm ▸ by simp
          simpa using h1
        have hq_or : q = p₁ ∨ q = q₁ := by
          have h1 : q ∈ ({p₁, q₁} : Finset V) := hpq_eq.symm ▸ by simp
          simpa using h1
        rintro (⟨hpL, _⟩ | ⟨hqL, _⟩)
        · rcases hp_or with rfl | rfl
          · exact Finset.disjoint_left.mp hdisj_LR hpL hp₁R
          · exact hq₁L hpL
        · rcases hq_or with rfl | rfl
          · exact Finset.disjoint_left.mp hdisj_LR hqL hp₁R
          · exact hq₁L hqL
      exact kill_one_twoSep_lobe hxB hyB hH'2 hsep hxX hyY hq₁B hq₁_rs hB_eq_q₁ hno_pq
    · exact kill_zero_twoSep_lobe hB4 hB2 hxB hyB hsep hxX hyY
        (fun h ↦ hq₁_rs (hB_eq_q₁ r (by simp) h ▸ by simp))
        (fun h ↦ hq₁_rs (hB_eq_q₁ s (by simp) h ▸ by simp))
  by_cases hpR : p ∈ R
  · by_cases hqR : q ∈ R
    · exact kill_nonempty_U_pq_in_R h3 hB4 hB2 hbB haB hcr hxB hyB hH'2 hsep hxX hyY
        haX hbX hpR hqR
    · exact hkill_one_pq rfl hpR hqR hqB
  · by_cases hqR : q ∈ R
    · exact hkill_one_pq (Finset.pair_comm q p) hqR hpR hpB
    · exact not_small_boundary_of_isVertexConnected_three h3 hU hdisj_U_rs
        Finset.card_le_two hx_notU hx_not_rs (fun u hu t htU htrs ↦
          hU_out u hu t htU htrs (fun h ↦ by
            obtain ⟨htpq, htR⟩ := Finset.mem_inter.mp h
            rcases Finset.mem_insert.mp htpq with rfl | h'
            · exact hpR htR
            · exact hqR (Finset.mem_singleton.mp h' ▸ htR)))

private lemma kill_empty_U_twoSep_lobe {G : SimpleGraph V} {B X Y : Finset V}
    {p q x y r s : V} (hB4 : 4 ≤ B.card) (hB2 : (G.induce (B : Set V)).IsVertexConnected 2)
    (hpB : p ∈ B) (hqB : q ∈ B) (hpq : p ≠ q) (hxB : x ∈ B) (hyB : y ∈ B)
    (hH'M : (((G.deleteEdges {s(x, y)}).addEdge p q).induce (B : Set V)).IsMConnected)
    (hsep : IsTwoSep (G.deleteEdges {s(x, y)}) X Y r s)
    (hxX : x ∈ X \ {r, s}) (hyY : y ∈ Y \ {r, s})
    (hB_le_Y : B.card ≤ Y.card) (hU : ¬ (Bᶜ ∩ (Y \ X)).Nonempty) : False := by
  classical
  let L : Finset V := B ∩ (X \ Y)
  let R : Finset V := B ∩ (Y \ X)
  let U : Finset V := Bᶜ ∩ (Y \ X)
  have hrs : r ≠ s := hsep.2.2.1
  have hx_notY : x ∉ Y := fun h ↦ (Finset.mem_sdiff.mp hxX).2
    (hsep.2.1 ▸ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hxX).1, h⟩)
  have hxL : x ∈ L := Finset.mem_inter.mpr ⟨hxB, Finset.mem_sdiff.mpr
    ⟨(Finset.mem_sdiff.mp hxX).1, hx_notY⟩⟩
  have hdisj_LR : Disjoint L R := by
    rw [Finset.disjoint_left]; intro t htL htR
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp htL).2).2
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp htR).2).1
  rw [Finset.not_nonempty_iff_eq_empty] at hU
  have hYX_eq_R : Y \ X = R := by
    ext t; simp only [R, Finset.mem_inter]
    refine ⟨fun htYX ↦ ⟨?_, htYX⟩, fun h ↦ h.2⟩
    by_contra htB
    have : t ∈ Bᶜ ∩ (Y \ X) := Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr htB, htYX⟩
    rw [hU] at this; exact Finset.notMem_empty t this
  have hY_eq : Y = R ∪ {r, s} := by
    ext t; simp only [Finset.mem_union, ← hYX_eq_R, Finset.mem_sdiff]
    constructor
    · intro htY
      by_cases htX : t ∈ X
      · exact Or.inr (hsep.2.1 ▸ Finset.mem_inter.mpr ⟨htX, htY⟩)
      · exact Or.inl ⟨htY, htX⟩
    · rintro (⟨htY, _⟩ | htrs)
      · exact htY
      · exact (Finset.mem_inter.mp (hsep.2.1.symm ▸ htrs)).2
  have hY_card : Y.card = R.card + 2 := by
    rw [hY_eq, Finset.card_union_of_disjoint, Finset.card_pair hrs]
    rw [Finset.disjoint_left]; intro t htR htrs
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp htR).2).2
      (Finset.mem_inter.mp (hsep.2.1.symm ▸ htrs)).1
  have hkill_one_cut_in_B : ∀ {c d : V}, ({c, d} : Finset V) = {r, s} →
      c ∈ B → d ∉ B → False := by
    intro c d hcd hcB hdB
    have hB_eq : B = L ∪ R ∪ {c} := by
      ext t; simp only [L, R, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
        Finset.mem_singleton]
      constructor
      · intro htB
        by_cases htc : t = c
        · exact Or.inr htc
        · have htd : t ≠ d := fun h ↦ hdB (h ▸ htB)
          have ht_not_rs : t ∉ ({r, s} : Finset V) := by rw [← hcd]; simp [htc, htd]
          rcases Finset.mem_union.mp (hsep.1.symm ▸ Finset.mem_univ t) with htX | htY
          · exact Or.inl (Or.inl ⟨htB, htX, fun htY ↦
              ht_not_rs (hsep.2.1 ▸ Finset.mem_inter.mpr ⟨htX, htY⟩)⟩)
          · exact Or.inl (Or.inr ⟨htB, htY, fun htX ↦
              ht_not_rs (hsep.2.1 ▸ Finset.mem_inter.mpr ⟨htX, htY⟩)⟩)
      · rintro ((⟨htB, _⟩ | ⟨htB, _⟩) | rfl)
        · exact htB
        · exact htB
        · exact hcB
    have hc_rs : c ∈ ({r, s} : Finset V) := hcd ▸ by simp
    have hc_notLR : c ∉ L ∪ R := by
      simp only [Finset.mem_union, not_or]
      have hcX : c ∈ X := (Finset.mem_inter.mp (hsep.2.1.symm ▸ hc_rs)).1
      have hcY : c ∈ Y := (Finset.mem_inter.mp (hsep.2.1.symm ▸ hc_rs)).2
      exact ⟨fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2 hcY,
        fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2 hcX⟩
    have hB_card : B.card = L.card + R.card + 1 := by
      rw [hB_eq, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hc_notLR),
        Finset.card_union_of_disjoint hdisj_LR, Finset.card_singleton]
    have hL_eq : L = {x} := by
      have hL1 : L.card = 1 := by have := Finset.card_pos.mpr ⟨x, hxL⟩; omega
      exact Finset.card_eq_one.mp hL1 |> fun ⟨u, hu⟩ ↦ by
        rw [hu] at hxL ⊢; rw [Finset.mem_singleton.mp hxL]
    let H' := ((G.deleteEdges {s(x, y)}).addEdge p q).induce (B : Set V)
    have hdeg3 : 3 ≤ H'.degree ⟨x, hxB⟩ := hH'M.three_le_degree ⟨x, hxB⟩
    have hsub_x : H'.neighborFinset ⟨x, hxB⟩ ⊆
        ({⟨c, hcB⟩, ⟨if x = p then q else p, by split_ifs <;> assumption⟩} :
          Finset ↥(B : Set V)) := by
      intro u hu
      have hadj : H'.Adj ⟨x, hxB⟩ u := (H'.mem_neighborFinset _ _).mp hu
      rcases ((G.deleteEdges {s(x, y)}).addEdge_adj p q x u.1).mp hadj with hG'xu | ⟨_, hpq'⟩
      · have hu_eq_c : u.1 = c := by
          have huB : u.1 ∈ L ∪ R ∪ {c} :=
            (Finset.ext_iff.mp hB_eq u.1).mp (Finset.mem_coe.mp u.2)
          rcases Finset.mem_union.mp huB with huLR | huc
          · rcases Finset.mem_union.mp huLR with huL | huR
            · rw [hL_eq, Finset.mem_singleton] at huL
              exact (hG'xu.ne huL.symm).elim
            · exact (hsep.2.2.2.2.2 x (Finset.mem_sdiff.mp (Finset.mem_inter.mp hxL).2).1
                (Finset.mem_sdiff.mp (Finset.mem_inter.mp hxL).2).2
                u.1 (Finset.mem_sdiff.mp (Finset.mem_inter.mp huR).2).1
                (Finset.mem_sdiff.mp (Finset.mem_inter.mp huR).2).2 hG'xu).elim
          · exact Finset.mem_singleton.mp huc
        exact Finset.mem_insert.mpr (Or.inl (Subtype.ext hu_eq_c))
      · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext ?_)))
        rcases Sym2.eq_iff.mp hpq' with ⟨hxp, huq⟩ | ⟨hxq, hup⟩
        · simp [hxp, huq]
        · simp [hxq, hpq.symm, hup]
    have hle2 : H'.degree ⟨x, hxB⟩ ≤ 2 := by
      rw [← H'.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub_x).trans Finset.card_le_two
    omega
  by_cases hrB : r ∈ B
  · by_cases hsB : s ∈ B
    · have hY_sub_B : Y ⊆ B := by
        rw [hY_eq]; exact Finset.union_subset Finset.inter_subset_left (by
          intro t ht; rcases Finset.mem_insert.mp ht with rfl | h'
          · exact hrB
          · rw [Finset.mem_singleton.mp h']; exact hsB)
      have hY_lt : Y.card < B.card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hY_sub_B, fun h ↦ hx_notY (h ▸ hxB)⟩)
      omega
    · exact hkill_one_cut_in_B rfl hrB hsB
  · by_cases hsB : s ∈ B
    · exact hkill_one_cut_in_B (Finset.pair_comm s r) hsB hrB
    · exact kill_zero_twoSep_lobe hB4 hB2 hxB hyB hsep hxX hyY hrB hsB

/-- Helper for Jackson–Jordán Theorem 6.1: for a globally smallest $2$-separation lobe `B` of a
removable edge `ab` in a graph with no $3$-removable edges, `(G + pq)[B]` is minimally
$M$-connected except possibly at `pq`. -/
private lemma minimal_twoSep_lobe_isMinMConnExcept {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (h5 : 5 ≤ Fintype.card V)
    (hno_rem : ∀ e ∈ G.edgeSet, ¬ ((G.deleteEdges {e}).IsVertexConnected 3 ∧
      (G.deleteEdges {e}).IsMConnected))
    {a b : V} {B : Finset V} {p q : V}
    (hP : G.IsMPendant B p q b a) (hGtM : (shrinkGraph G B p q b).IsMConnected)
    (hH3 : ((G.addEdge p q).induce (B : Set V)).IsVertexConnected 3)
    (hBmin : ∀ (x y : V) (X Y : Finset V) (r s : V),
      G.Adj x y → (G.deleteEdges {s(x, y)}).IsMConnected →
      IsTwoSep (G.deleteEdges {s(x, y)}) X Y r s →
      x ∈ X \ {r, s} → y ∈ Y \ {r, s} → B.card ≤ Y.card) :
    ((G.addEdge p q).induce (B : Set V)).IsMinMConnExcept ⟨p, hP.2.2.1⟩ ⟨q, hP.2.2.2.1⟩ := by
  classical
  have ⟨hB4, _, hpB, hqB, hbB, hpq, hpb, hqb, haB, hab, hHM, hcr⟩ := hP
  let H := (G.addEdge p q).induce (B : Set V)
  have hB2 : (G.induce (B : Set V)).IsVertexConnected 2 := hP.isVertexConnected_two_induce hH3
  refine ⟨hHM, fun e he hne hdelM ↦ ?_⟩
  induction e using Sym2.inductionOn with
  | _ x₀ y₀ =>
    have hxy_add : (G.addEdge p q).Adj x₀.1 y₀.1 := he
    have hxy_ne_pq : s(x₀.1, y₀.1) ≠ s(p, q) := fun h ↦ hne (by
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩))
    have hxyG : G.Adj x₀.1 y₀.1 :=
      ((G.addEdge_adj p q x₀.1 y₀.1).mp hxy_add).resolve_right fun ⟨_, hp⟩ ↦ hxy_ne_pq hp
    have hx₀B : x₀.1 ∈ B := Finset.mem_coe.mp x₀.2
    have hy₀B : y₀.1 ∈ B := Finset.mem_coe.mp y₀.2
    let G' := G.deleteEdges {s(x₀.1, y₀.1)}
    have hab' : G'.Adj b a := deleteEdges_adj.mpr ⟨hab, fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact haB (h2 ▸ hy₀B)
      · exact haB (h2 ▸ hx₀B)⟩
    have hH1_eq : (G'.addEdge p q).induce (B : Set V) = H.deleteEdges {s(x₀, y₀)} := by
      ext u v
      simp only [SimpleGraph.induce_adj, addEdge_adj, G', H, deleteEdges_adj,
        Set.mem_singleton_iff]
      constructor
      · rintro (⟨hG, hne'⟩ | ⟨huv, hpq'⟩)
        · exact ⟨Or.inl hG, fun h ↦ hne' (by
            rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
            · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩))⟩
        · exact ⟨Or.inr ⟨huv, hpq'⟩, fun h ↦ hxy_ne_pq (by
            rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact (Sym2.eq_iff.mpr (Or.inl ⟨(congrArg Subtype.val h1).symm,
                (congrArg Subtype.val h2).symm⟩)).trans hpq'
            · exact (Sym2.eq_iff.mpr (Or.inr ⟨(congrArg Subtype.val h2).symm,
                (congrArg Subtype.val h1).symm⟩)).trans hpq')⟩
      · rintro ⟨hG | ⟨huv, hpq'⟩, hne'⟩
        · exact Or.inl ⟨hG, fun h ↦ hne' (by
            rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
            · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩))⟩
        · exact Or.inr ⟨huv, hpq'⟩
    have hGt_eq : shrinkGraph G' B p q b = shrinkGraph G B p q b := by
      ext u v
      by_cases huB : u.1 ∈ B
      · by_cases hvB : v.1 ∈ B
        · have hu_t : u.1 ∈ ({p, q, b} : Finset V) := by
            rcases mem_shrinkSet.mp (Finset.mem_coe.mp u.2) with h1 | h1 | h1 | h1
            · exact (h1 huB).elim
            · simp [h1]
            · simp [h1]
            · simp [h1]
          have hv_t : v.1 ∈ ({p, q, b} : Finset V) := by
            rcases mem_shrinkSet.mp (Finset.mem_coe.mp v.2) with h1 | h1 | h1 | h1
            · exact (h1 hvB).elim
            · simp [h1]
            · simp [h1]
            · simp [h1]
          constructor <;> intro hadj
          · exact shrinkGraph_adj_of_mem_triple hu_t hv_t hadj.ne
          · exact shrinkGraph_adj_of_mem_triple hu_t hv_t hadj.ne
        · rw [SimpleGraph.adj_comm (shrinkGraph G' _ _ _ _),
            SimpleGraph.adj_comm (shrinkGraph G _ _ _ _),
            shrinkGraph_adj_of_mem_compl hpB hqB hbB (Finset.mem_compl.mpr hvB),
            shrinkGraph_adj_of_mem_compl hpB hqB hbB (Finset.mem_compl.mpr hvB)]
          simp only [G', deleteEdges_adj, Set.mem_singleton_iff, and_iff_left_iff_imp]
          intro _ h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hvB (h1 ▸ hx₀B)
          · exact hvB (h1 ▸ hy₀B)
      · rw [shrinkGraph_adj_of_mem_compl hpB hqB hbB (Finset.mem_compl.mpr huB),
          shrinkGraph_adj_of_mem_compl hpB hqB hbB (Finset.mem_compl.mpr huB)]
        simp only [G', deleteEdges_adj, Set.mem_singleton_iff, and_iff_left_iff_imp]
        intro _ h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact huB (h1 ▸ hx₀B)
        · exact huB (h1 ▸ hy₀B)
    have hG'M : G'.IsMConnected := isMConnected_of_shrink_gluing hpB hqB hbB hpq hpb hqb haB hab'
      (fun u hu w hw hadj ↦ hcr u hu w hw (G.deleteEdges_le _ hadj))
      (hH1_eq.symm ▸ hdelM) (hGt_eq.symm ▸ hGtM)
    have hG'not3 : ¬ G'.IsVertexConnected 3 := fun h3' ↦
      hno_rem s(x₀.1, y₀.1) (G.mem_edgeSet.mpr hxyG) ⟨h3', hG'M⟩
    obtain ⟨X₀, Y₀, r, s, hsep₀, hx₀X, hy₀Y⟩ :=
      exists_crossing_twoSep_of_deleteEdge h3 (by omega) hG'M hG'not3
    have hab_same : (a ∈ X₀ ∧ b ∈ X₀) ∨ (a ∈ Y₀ ∧ b ∈ Y₀) := by
      have ha_cov := Finset.mem_union.mp (hsep₀.1.symm ▸ Finset.mem_univ a)
      have hb_cov := Finset.mem_union.mp (hsep₀.1.symm ▸ Finset.mem_univ b)
      rcases ha_cov with haX | haY <;> rcases hb_cov with hbX | hbY
      · exact Or.inl ⟨haX, hbX⟩
      · by_cases haY : a ∈ Y₀
        · exact Or.inr ⟨haY, hbY⟩
        · by_cases hbX : b ∈ X₀
          · exact Or.inl ⟨haX, hbX⟩
          · exact (hsep₀.2.2.2.2.2 a haX haY b hbY hbX hab'.symm).elim
      · by_cases hbY : b ∈ Y₀
        · exact Or.inr ⟨haY, hbY⟩
        · by_cases haX : a ∈ X₀
          · exact Or.inl ⟨haX, hbX⟩
          · exact (hsep₀.2.2.2.2.2 b hbX hbY a haY haX hab').elim
      · exact Or.inr ⟨haY, hbY⟩
    obtain ⟨x, y, X, Y, hxB, hyB, hxyG', hG'eq, hsep, hxX, hyY, haX, hbX⟩ :
        ∃ (x y : V) (X Y : Finset V), x ∈ B ∧ y ∈ B ∧ G.Adj x y ∧
          G.deleteEdges {s(x, y)} = G' ∧ IsTwoSep (G.deleteEdges {s(x, y)}) X Y r s ∧
          x ∈ X \ {r, s} ∧ y ∈ Y \ {r, s} ∧ a ∈ X ∧ b ∈ X := by
      rcases hab_same with ⟨haX, hbX⟩ | ⟨haY, hbY⟩
      · exact ⟨x₀.1, y₀.1, X₀, Y₀, hx₀B, hy₀B, hxyG, rfl, hsep₀, hx₀X, hy₀Y, haX, hbX⟩
      · exact ⟨y₀.1, x₀.1, Y₀, X₀, hy₀B, hx₀B, hxyG.symm, by simp [G', Sym2.eq_swap],
          by simpa [G', Sym2.eq_swap] using hsep₀.symm, hy₀Y, hx₀X, haY, hbY⟩
    have hH'M : (((G.deleteEdges {s(x, y)}).addEdge p q).induce (B : Set V)).IsMConnected :=
      hG'eq.symm ▸ (hH1_eq.symm ▸ hdelM)
    by_cases hU : (Bᶜ ∩ (Y \ X)).Nonempty
    · exact kill_nonempty_U_twoSep_lobe h3 hB4 hB2 hpB hqB hbB haB hcr hxB hyB
        hH'M.isVertexConnected_two hsep hxX hyY haX hbX hU
    · exact kill_empty_U_twoSep_lobe hB4 hB2 hpB hqB hpq hxB hyB hH'M hsep hxX hyY
        (hBmin x y X Y r s hxyG' (hG'eq.symm ▸ hG'M) hsep hxX hyY) hU

/-- **Jackson–Jordán Theorem 6.1**: every $3$-connected $M$-connected graph `G` on `|V| ≥ 5`
vertices either has an edge whose deletion preserves both $3$-vertex-connectivity and
$M$-connectivity, or has a $3$-$M$-admissible vertex. -/
theorem exists_edge_delete_or_oneReduce_threeConn_isMConnected {G : SimpleGraph V}
    (h5 : 5 ≤ Fintype.card V) (h3 : G.IsVertexConnected 3) (hM : G.IsMConnected) :
    (∃ e ∈ G.edgeSet, (G.deleteEdges {e}).IsVertexConnected 3 ∧
        (G.deleteEdges {e}).IsMConnected) ∨
      (∃ w : V, G.IsThreeAdmM w) := by
  classical
  by_cases hrem : ∃ e ∈ G.edgeSet,
      (G.deleteEdges {e}).IsVertexConnected 3 ∧ (G.deleteEdges {e}).IsMConnected
  · exact Or.inl hrem
  · right
    push Not at hrem
    have hno_rem : ∀ e ∈ G.edgeSet,
        ¬ ((G.deleteEdges {e}).IsVertexConnected 3 ∧ (G.deleteEdges {e}).IsMConnected) :=
      fun e he ⟨h3', hM'⟩ ↦ hrem e he h3' hM'
    by_cases hmin : G.IsMinMConnected
    · obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
      obtain ⟨b, hab⟩ := hM.2 a
      obtain ⟨w, hw, _⟩ := exists_isThreeAdmM_avoid_edge_vertex_of_isMinMConnExcept h5 h3 hab
        (hmin.isMinMConnExcept a b) a
      exact ⟨w, hw⟩
    · -- `G` is not minimally $M$-connected, so some removable edge exists; minimize `|B|` globally.
      have hex_del : ∃ e ∈ G.edgeSet, (G.deleteEdges {e}).IsMConnected := by
        by_contra hnone; push Not at hnone
        exact hmin ⟨hM, hnone⟩
      let P : ℕ → Prop := fun n ↦
        ∃ (a b : V) (A B : Finset V) (p q : V),
          B.card = n ∧ G.Adj a b ∧ (G.deleteEdges {s(a, b)}).IsMConnected ∧
          IsTwoSep (G.deleteEdges {s(a, b)}) A B p q ∧ a ∈ A \ {p, q} ∧ b ∈ B \ {p, q}
      have hexP : ∃ n, P n := by
        obtain ⟨e, he, hdelM⟩ := hex_del
        induction e using Sym2.inductionOn with
        | _ a₀ b₀ =>
          have hab₀ : G.Adj a₀ b₀ := he
          have hnot3 : ¬ (G.deleteEdges {s(a₀, b₀)}).IsVertexConnected 3 := fun h3' ↦
            hno_rem s(a₀, b₀) he ⟨h3', hdelM⟩
          obtain ⟨A₀, B₀, p₀, q₀, hsep₀, ha₀, hb₀⟩ :=
            exists_crossing_twoSep_of_deleteEdge h3 (by omega) hdelM hnot3
          exact ⟨B₀.card, a₀, b₀, A₀, B₀, p₀, q₀, rfl, hab₀, hdelM, hsep₀, ha₀, hb₀⟩
      obtain ⟨a, b, A, B, p, q, hBm, hab, hKM, hsep, haA, hbB⟩ := Nat.find_spec hexP
      have hBmin : ∀ (x y : V) (X Y : Finset V) (r s : V),
          G.Adj x y → (G.deleteEdges {s(x, y)}).IsMConnected →
          IsTwoSep (G.deleteEdges {s(x, y)}) X Y r s →
          x ∈ X \ {r, s} → y ∈ Y \ {r, s} → B.card ≤ Y.card := by
        intro x y X Y r s hxy hKxy hsep_xy hxX hyY
        rw [hBm]
        exact Nat.find_min' hexP ⟨x, y, X, Y, r, s, rfl, hxy, hKxy, hsep_xy, hxX, hyY⟩
      have hP : G.IsMPendant B p q b a := isMPendant_of_twoSep_deleteEdge hab hKM hsep haA hbB
      have hGtM : (shrinkGraph G B p q b).IsMConnected :=
        shrinkGraph_isMConnected_of_twoSep_deleteEdge hab hKM hsep haA hbB
      have hGt3 : (shrinkGraph G B p q b).IsVertexConnected 3 :=
        hP.shrinkGraph_isVertexConnected_three h3 hGtM
      have ⟨hB4, _, hpB, hqB, hbB', hpq, hpb, hqb, haB, _, hHM, hcr⟩ := hP
      let H := (G.addEdge p q).induce (B : Set V)
      have hH3 : H.IsVertexConnected 3 := by
        by_contra hnot3
        obtain ⟨C₀, D₀, r', s', hsep₀⟩ := exists_isTwoSep_of_not_isVertexConnected_three
          (by rw [card_coe_set]; omega) hHM.isVertexConnected_two hnot3
        let p' : ↥(B : Set V) := ⟨p, hpB⟩
        let q' : ↥(B : Set V) := ⟨q, hqB⟩
        have hpqH : H.Adj p' q' := (G.addEdge_adj p q p q).mpr (Or.inr ⟨hpq, rfl⟩)
        have hpq_same : (p' ∈ C₀ ∧ q' ∈ C₀) ∨ (p' ∈ D₀ ∧ q' ∈ D₀) := by
          have hp_cov := Finset.mem_union.mp (hsep₀.1.symm ▸ Finset.mem_univ p')
          have hq_cov := Finset.mem_union.mp (hsep₀.1.symm ▸ Finset.mem_univ q')
          rcases hp_cov with hpC | hpD <;> rcases hq_cov with hqC | hqD
          · exact Or.inl ⟨hpC, hqC⟩
          · by_cases hpD : p' ∈ D₀
            · exact Or.inr ⟨hpD, hqD⟩
            · by_cases hqC : q' ∈ C₀
              · exact Or.inl ⟨hpC, hqC⟩
              · exact (hsep₀.2.2.2.2.2 p' hpC hpD q' hqD hqC hpqH).elim
          · by_cases hqD : q' ∈ D₀
            · exact Or.inr ⟨hpD, hqD⟩
            · by_cases hpC : p' ∈ C₀
              · exact Or.inl ⟨hpC, hqC⟩
              · exact (hsep₀.2.2.2.2.2 q' hqC hqD p' hpD hpC hpqH.symm).elim
          · exact Or.inr ⟨hpD, hqD⟩
        obtain ⟨C, D', hsepH, hpC, hqC⟩ :
            ∃ C D' : Finset ↥(B : Set V), IsTwoSep H C D' r' s' ∧ p' ∈ C ∧ q' ∈ C := by
          rcases hpq_same with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨C₀, D₀, hsep₀, h1, h2⟩
          · exact ⟨D₀, C₀, hsep₀.symm, h1, h2⟩
        let D : Finset V := D'.map ⟨Subtype.val, Subtype.val_injective⟩
        have hDsub : D ⊆ B := fun t ht ↦ by
          obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp ht; exact Finset.mem_coe.mp u.2
        have hDlt : D.card < B.card := by
          rw [Finset.card_map, ← card_coe_set (S := B), ← Finset.card_univ]
          have hC_sdiff : (C \ D').Nonempty := by
            have hC3 := hsepH.2.2.2.1
            have hCD : (C ∩ D').card = 2 := by rw [hsepH.2.1, Finset.card_pair hsepH.2.2.1]
            have h1 := Finset.card_sdiff_add_card_inter C D'
            exact Finset.card_pos.mp (by omega)
          obtain ⟨u, hu⟩ := hC_sdiff
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ D',
            fun heq ↦ (Finset.mem_sdiff.mp hu).2 (by rw [heq]; exact Finset.mem_univ u)⟩)
        let r : V := r'.1
        let s : V := s'.1
        have hrs : r ≠ s := fun h ↦ hsepH.2.2.1 (Subtype.ext h)
        let X : Finset V := Dᶜ ∪ {r, s}
        have hXcov : X ∪ D = Finset.univ := by
          ext t; simp only [X, Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]; tauto
        have hr_in : r' ∈ C ∩ D' := by rw [hsepH.2.1]; simp
        have hs_in : s' ∈ C ∩ D' := by rw [hsepH.2.1]; simp
        have hrD : r ∈ D := Finset.mem_map.mpr ⟨r', (Finset.mem_inter.mp hr_in).2, rfl⟩
        have hsD : s ∈ D := Finset.mem_map.mpr ⟨s', (Finset.mem_inter.mp hs_in).2, rfl⟩
        have hXinter : X ∩ D = {r, s} := by
          ext t; simp only [X, Finset.mem_inter, Finset.mem_union, Finset.mem_compl,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨h1 | h2, htD⟩
            · exact (h1 htD).elim
            · exact h2
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), hrD⟩
            · exact ⟨Or.inr (Or.inr rfl), hsD⟩
        have hXcard : 3 ≤ X.card := by
          have hdisj : Disjoint Dᶜ ({r, s} : Finset V) := by
            rw [Finset.disjoint_right]; intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl <;> simp [hrD, hsD]
          have hc : Dᶜ.card = Fintype.card V - D.card := Finset.card_compl D
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hrs, hc]
          have := hP.2.1; omega
        have hDcard : 3 ≤ D.card := by rw [Finset.card_map]; exact hsepH.2.2.2.2.1
        have hGedge_out : ∀ u ∈ X, u ∉ D → ∀ v ∈ D, v ∉ X → G.Adj u v → v = b ∧ u = a := by
          intro u _ huD v hvD hvX huv
          have hvB : v ∈ B := hDsub hvD
          have hvD' : (⟨v, hvB⟩ : ↥(B : Set V)) ∈ D' := by
            obtain ⟨w, hwD', hwv⟩ := Finset.mem_map.mp hvD
            exact (Subtype.ext hwv : w = ⟨v, hvB⟩) ▸ hwD'
          have hv_notC : (⟨v, hvB⟩ : ↥(B : Set V)) ∉ C := fun hvC ↦ by
            have h1 : (⟨v, hvB⟩ : ↥(B : Set V)) ∈ ({r', s'} : Finset ↥(B : Set V)) :=
              hsepH.2.1 ▸ Finset.mem_inter.mpr ⟨hvC, hvD'⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1
            exact hvX (Finset.mem_union_right _ (by
              rcases h1 with h1 | h1
              · exact Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val h1))
              · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
                  (congrArg Subtype.val h1)))))
          by_cases huB : u ∈ B
          · have hu_notD' : (⟨u, huB⟩ : ↥(B : Set V)) ∉ D' := fun h ↦
              huD (Finset.mem_map.mpr ⟨⟨u, huB⟩, h, rfl⟩)
            have huC : (⟨u, huB⟩ : ↥(B : Set V)) ∈ C :=
              (Finset.mem_union.mp (hsepH.1.symm ▸ Finset.mem_univ _)).resolve_right hu_notD'
            exact (hsepH.2.2.2.2.2 ⟨u, huB⟩ huC hu_notD' ⟨v, hvB⟩ hvD' hv_notC
              ((G.addEdge_adj p q u v).mpr (Or.inl huv))).elim
          · have hv_sd : v ∈ B \ {p, q} := Finset.mem_sdiff.mpr ⟨hvB, by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h ↦ hv_notC ((Subtype.ext h : (⟨v, hvB⟩ : ↥(B : Set V)) = p') ▸ hpC),
                fun h ↦ hv_notC ((Subtype.ext h : (⟨v, hvB⟩ : ↥(B : Set V)) = q') ▸ hqC)⟩⟩
            exact hcr v hv_sd u (Finset.mem_compl.mpr huB) huv.symm
        by_cases hbC : (⟨b, hbB'⟩ : ↥(B : Set V)) ∈ C
        · have hGsep : IsTwoSep G X D r s :=
            ⟨hXcov, hXinter, hrs, hXcard, hDcard, fun u huX huD v hvD hvX huv ↦ by
              obtain ⟨hvb, _⟩ := hGedge_out u huX huD v hvD hvX huv
              have hbD' : (⟨b, hbB'⟩ : ↥(B : Set V)) ∈ D' := by
                obtain ⟨w, hwD', hwv⟩ := Finset.mem_map.mp hvD
                exact (Subtype.ext (hwv.trans hvb) : w = ⟨b, hbB'⟩) ▸ hwD'
              have h1 : (⟨b, hbB'⟩ : ↥(B : Set V)) ∈ ({r', s'} : Finset ↥(B : Set V)) :=
                hsepH.2.1 ▸ Finset.mem_inter.mpr ⟨hbC, hbD'⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1
              exact hvX (hvb.symm ▸ Finset.mem_union_right _ (by
                rcases h1 with h1 | h1
                · exact Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val h1))
                · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
                    (congrArg Subtype.val h1)))))⟩
          exact hGsep.not_isVertexConnected_three h3
        · have hbD' : (⟨b, hbB'⟩ : ↥(B : Set V)) ∈ D' :=
            (Finset.mem_union.mp (hsepH.1.symm ▸ Finset.mem_univ _)).resolve_left hbC
          have hKsep : IsTwoSep (G.deleteEdges {s(a, b)}) X D r s :=
            ⟨hXcov, hXinter, hrs, hXcard, hDcard, fun u huX huD v hvD hvX huv ↦ by
              obtain ⟨hGuv, hne⟩ := deleteEdges_adj.mp huv
              obtain ⟨hvb, hua⟩ := hGedge_out u huX huD v hvD hvX hGuv
              exact hne (by simp [hua, hvb])⟩
          have haX_sd : a ∈ X \ {r, s} := Finset.mem_sdiff.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_compl.mpr fun h ↦ haB (hDsub h)), fun h ↦ by
              rcases Finset.mem_insert.mp h with rfl | h'
              · exact haB (hDsub hrD)
              · exact haB (hDsub (Finset.mem_singleton.mp h' ▸ hsD))⟩
          have hbD_sd : b ∈ D \ {r, s} := Finset.mem_sdiff.mpr
            ⟨Finset.mem_map.mpr ⟨⟨b, hbB'⟩, hbD', rfl⟩, fun h ↦ hbC (by
              rcases Finset.mem_insert.mp h with h1 | h1
              · exact (Subtype.ext h1 : (⟨b, hbB'⟩ : ↥(B : Set V)) = r') ▸
                  (Finset.mem_inter.mp hr_in).1
              · exact (Subtype.ext (Finset.mem_singleton.mp h1) :
                  (⟨b, hbB'⟩ : ↥(B : Set V)) = s') ▸
                  (Finset.mem_inter.mp hs_in).1)⟩
          have hle := hBmin a b X D r s hab hKM hKsep haX_sd hbD_sd
          omega
      by_cases hB5 : 5 ≤ B.card
      · have hHmin : H.IsMinMConnExcept ⟨p, hpB⟩ ⟨q, hqB⟩ :=
          minimal_twoSep_lobe_isMinMConnExcept h3 h5 hno_rem hP hGtM hH3 hBmin
        have hpqH : H.Adj ⟨p, hpB⟩ ⟨q, hqB⟩ := (G.addEdge_adj p q p q).mpr (Or.inr ⟨hpq, rfl⟩)
        obtain ⟨w', hadm_w', hw'_not⟩ := exists_isThreeAdmM_avoid_edge_vertex_of_isMinMConnExcept
          (by rw [card_coe_set]; omega) hH3 hpqH hHmin ⟨b, hbB'⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'_not
        have hwp : w'.1 ≠ p := fun h ↦ hw'_not.1 (Subtype.ext h)
        have hwq : w'.1 ≠ q := fun h ↦ hw'_not.2.1 (Subtype.ext h)
        have hwb : w'.1 ≠ b := fun h ↦ hw'_not.2.2 (Subtype.ext h)
        exact ⟨w'.1, hP.isThreeAdmM_of_induce h3 hGtM hB5 (Finset.mem_coe.mp w'.2)
          hwp hwq hwb hadm_w'⟩
      · have hB4_eq : B.card = 4 := by omega
        have hsub : ({p, q, b} : Finset V) ⊆ B := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> assumption
        have hcard3 : ({p, q, b} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hqb]; simp [hpq, hpb]
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
          rw [Finset.card_sdiff_of_subset hsub, hB4_eq, hcard3]; omega : 0 < (B \ {p, q, b}).card)
        obtain ⟨hwB, hwn⟩ := Finset.mem_sdiff.mp hw
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwn
        have ⟨hwp, hwq, hwb⟩ := hwn
        -- When `|B| = 4`, `¬ G.Adj p q`: else `G - pq` is `IsMConnected`, not $3$-connected,
        -- and `w` must lie in its $2$-cut while having degree `≤ 3`.
        have hnadj_pq : ¬ G.Adj p q := fun hpqG ↦ by
          let K' := G.deleteEdges {s(p, q)}
          have hK'M : K'.IsMConnected := isMConnected_deleteEdges_of_shrink_gluing
            hpB hqB hbB' hpq hpb hqb haB hab.symm hcr hHM hGtM
          have hK'not3 : ¬ K'.IsVertexConnected 3 := fun h3' ↦
            hno_rem s(p, q) (G.mem_edgeSet.mpr hpqG) ⟨h3', hK'M⟩
          obtain ⟨X, Y, r, s, hsep', hpX, hqY⟩ :=
            exists_crossing_twoSep_of_deleteEdge h3 (by omega) hK'M hK'not3
          have hHdeg : H.degree ⟨w, hwB⟩ = 3 := by
            have hge : 3 ≤ H.degree ⟨w, hwB⟩ := hHM.three_le_degree ⟨w, hwB⟩
            have hle : H.degree ⟨w, hwB⟩ ≤ 3 := by
              rw [← H.card_neighborFinset_eq_degree]
              have hsub' : H.neighborFinset ⟨w, hwB⟩ ⊆ Finset.univ.erase ⟨w, hwB⟩ := fun u hu ↦
                Finset.mem_erase.mpr ⟨((H.mem_neighborFinset _ _).mp hu).ne', Finset.mem_univ _⟩
              have h1 := Finset.card_le_card hsub'
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                card_coe_set, hB4_eq] at h1
              omega
            omega
          have hHnbr : H.neighborFinset ⟨w, hwB⟩ = Finset.univ.erase ⟨w, hwB⟩ := by
            apply Finset.eq_of_subset_of_card_le
            · intro u hu; exact Finset.mem_erase.mpr
                ⟨((H.mem_neighborFinset _ _).mp hu).ne', Finset.mem_univ _⟩
            · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                card_coe_set, hB4_eq, H.card_neighborFinset_eq_degree, hHdeg]
          have hwpG : G.Adj w p := by
            have hHwp : H.Adj ⟨w, hwB⟩ ⟨p, hpB⟩ := (H.mem_neighborFinset _ _).mp
              (hHnbr.symm ▸ Finset.mem_erase.mpr ⟨fun h ↦ hwp (congrArg Subtype.val h).symm,
                Finset.mem_univ _⟩)
            exact ((G.addEdge_adj p q w p).mp hHwp).resolve_right fun ⟨_, h⟩ ↦ by
              rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hwp h1
              · exact hwq h1
          have hwqG : G.Adj w q := by
            have hHwq : H.Adj ⟨w, hwB⟩ ⟨q, hqB⟩ := (H.mem_neighborFinset _ _).mp
              (hHnbr.symm ▸ Finset.mem_erase.mpr ⟨fun h ↦ hwq (congrArg Subtype.val h).symm,
                Finset.mem_univ _⟩)
            exact ((G.addEdge_adj p q w q).mp hHwq).resolve_right fun ⟨_, h⟩ ↦ by
              rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hwp h1
              · exact hwq h1
          have hwpK' : K'.Adj w p := deleteEdges_adj.mpr ⟨hwpG, fun h ↦ by
            rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hwp h1
            · exact hwq h1⟩
          have hwqK' : K'.Adj w q := deleteEdges_adj.mpr ⟨hwqG, fun h ↦ by
            rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hwp h1
            · exact hwq h1⟩
          have hp_notY : p ∉ Y := fun h ↦ (Finset.mem_sdiff.mp hpX).2
            (hsep'.2.1 ▸ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hpX).1, h⟩)
          have hq_notX : q ∉ X := fun h ↦ (Finset.mem_sdiff.mp hqY).2
            (hsep'.2.1 ▸ Finset.mem_inter.mpr ⟨h, (Finset.mem_sdiff.mp hqY).1⟩)
          have hw_rs : w ∈ ({r, s} : Finset V) := by
            rw [← hsep'.2.1, Finset.mem_inter]
            rcases Finset.mem_union.mp (hsep'.1.symm ▸ Finset.mem_univ w) with hwX | hwY
            · refine ⟨hwX, ?_⟩
              by_contra hwY
              exact hsep'.2.2.2.2.2 w hwX hwY q (Finset.mem_sdiff.mp hqY).1 hq_notX hwqK'
            · refine ⟨?_, hwY⟩
              by_contra hwX
              exact hsep'.2.2.2.2.2 p (Finset.mem_sdiff.mp hpX).1 hp_notY w hwY hwX hwpK'.symm
          have hdeg4 : 4 ≤ K'.degree w := by
            have ⟨hr4, hs4⟩ := hK'M.four_le_degree_of_isTwoSep hsep'
            rcases Finset.mem_insert.mp hw_rs with rfl | h'
            · exact hr4
            · rw [Finset.mem_singleton.mp h']; exact hs4
          have hdeg_le3 : K'.degree w ≤ 3 := by
            rw [← K'.card_neighborFinset_eq_degree]
            have hsub_B : K'.neighborFinset w ⊆ B.erase w := fun u hu ↦ by
              have hGwu : G.Adj w u := G.deleteEdges_le _ ((K'.mem_neighborFinset w u).mp hu)
              refine Finset.mem_erase.mpr ⟨hGwu.ne', ?_⟩
              by_contra huB
              exact hwb (hcr w (Finset.mem_sdiff.mpr ⟨hwB, by simp [hwp, hwq]⟩) u
                (Finset.mem_compl.mpr huB) hGwu).1
            have h1 := Finset.card_le_card hsub_B
            rw [Finset.card_erase_of_mem hwB, hB4_eq] at h1
            omega
          omega
        exact ⟨w, hP.isThreeAdmM_of_card_eq_four hB4_eq hnadj_pq hGtM hGt3 hwB hwp hwq hwb⟩

end ThreeConnReduction

end SimpleGraph
