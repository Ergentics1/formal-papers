module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.MPendantShrink

/-!
# Transfer of $3$-$M$-Admissibility Across $M$-Pendant Cleavages

This module generalizes cleavage transfer (`PendantTransfer`) from planar circuits to spanning
$M$-connected graphs (`SimpleGraph.IsMConnected`) for an $M$-pendant `(B, p, q, z, v)` of a
$3$-connected graph `G`:

1. **`extract_twoSep_of_oneReduce_M`**: extracts a $2$-separation `(A, B₂, a, b)` of `{w}ᶜ`
   with `x, y ∈ A`, `¬ (x ∈ B₂ ∧ y ∈ B₂)`, third neighbor `u ∈ B₂ \ A`, and degree lower bounds
   whenever `G.IsMAdmAt w x y` fails $3$-connectivity.
2. **Base cleavage transfer (`|B| = 4`)**: `IsMPendant.isThreeAdmMAt_of_card_eq_four` and
   `IsMPendant.isThreeAdmM_of_card_eq_four`.
3. **General cleavage transfer (`|B| ≥ 5`)**: `IsMPendant.isThreeAdmMAt_of_induce` and
   `IsMPendant.isThreeAdmM_of_induce`, proving `IsMAdmAt` via `isMConnected_of_shrink_gluing`
   and $3$-connectivity via $2$-cut analysis inside `(G + pq)[B]`.
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.FrameworkGlobalRigidity (IsTwoSep)

variable {V : Type*}

private lemma card_coe_set {W : Type*} (S : Finset W)
    [Fintype ↥(S : Set W)] : Fintype.card ↥(S : Set W) = S.card := by
  classical
  convert Fintype.card_ofFinset S fun _ ↦ Finset.mem_coe

/-! ### 1. $2$-Separation Extraction from a Non-$3$-Connected $M$-Admissible $1$-Reduction -/

section ExtractTwoSepM

variable [Fintype V] [DecidableEq V]

/-- Extract a $2$-separation `(A, B₂, a, b)` of `{w}ᶜ` when an $M$-admissible $1$-reduction
`G.oneReduce w x y` of a $3$-connected graph `G` fails to be $3$-connected. -/
theorem extract_twoSep_of_oneReduce_M {G : SimpleGraph V} [DecidableRel G.Adj]
    (h3 : G.IsVertexConnected 3) {w x y : V} (hadm : G.IsMAdmAt w x y)
    (hnot3 : ¬ (G.oneReduce w x y).IsVertexConnected 3) :
    ∃ A B₂ : Finset V, ∃ a b u : V,
      A ∪ B₂ = ({w} : Finset V)ᶜ ∧ A ∩ B₂ = {a, b} ∧ a ≠ b ∧
      4 ≤ A.card ∧ 4 ≤ B₂.card ∧ w ∉ A ∧ w ∉ B₂ ∧
      x ∈ A ∧ y ∈ A ∧ ¬ (x ∈ B₂ ∧ y ∈ B₂) ∧
      G.Adj w u ∧ u ∈ B₂ ∧ u ∉ A ∧ G.neighborFinset w = {x, y, u} ∧
      (∀ r ∈ A, r ∉ B₂ → ∀ t ∈ B₂, t ∉ A → ¬ (G.addEdge x y).Adj r t) ∧
      2 ≤ ((A \ B₂).filter fun t ↦ G.Adj a t ∨ (a ≠ t ∧ s(a, t) = s(x, y))).card ∧
      2 ≤ ((A \ B₂).filter fun t ↦ G.Adj b t ∨ (b ≠ t ∧ s(b, t) = s(x, y))).card ∧
      2 ≤ (G.neighborFinset a ∩ (B₂ \ A)).card ∧
      2 ≤ (G.neighborFinset b ∩ (B₂ \ A)).card := by
  classical
  obtain ⟨hdeg, hwx, hwy, hxy, _, hG₁⟩ := hadm
  rw [natCard_neighborSet_eq_degree] at hdeg
  have h4' : 4 ≤ Fintype.card {t : V // t ≠ w} := hG₁.four_le_card
  obtain ⟨A₀', B₀', a₀', b₀', hsep₀⟩ :=
    exists_isTwoSep_of_not_isVertexConnected_three h4' hG₁.isVertexConnected_two hnot3
  let x' : {t : V // t ≠ w} := ⟨x, hwx.ne'⟩
  let y' : {t : V // t ≠ w} := ⟨y, hwy.ne'⟩
  have hxy_adj : (G.oneReduce w x y).Adj x' y' := by
    rw [oneReduce_adj]; exact Or.inr ⟨hxy, rfl⟩
  have hor : (x' ∈ A₀' ∧ y' ∈ A₀') ∨ (x' ∈ B₀' ∧ y' ∈ B₀') := by
    by_contra hneither; push Not at hneither
    rcases Finset.mem_union.mp (hsep₀.1.symm ▸ Finset.mem_univ x') with hxA | hxB
    · have hyA := hneither.1 hxA
      have hyB : y' ∈ B₀' :=
        (Finset.mem_union.mp (hsep₀.1.symm ▸ Finset.mem_univ y')).resolve_left hyA
      exact hsep₀.2.2.2.2.2 x' hxA (fun h ↦ hneither.2 h hyB) y' hyB hyA hxy_adj
    · have hyB := hneither.2 hxB
      have hyA : y' ∈ A₀' :=
        (Finset.mem_union.mp (hsep₀.1.symm ▸ Finset.mem_univ y')).resolve_right hyB
      exact hsep₀.2.2.2.2.2 y' hyA hyB x' hxB (fun h ↦ hneither.1 h hyA) hxy_adj.symm
  obtain ⟨A', B₂', a', b', hsep, hxA', hyA'⟩ :
      ∃ A' B₂' : Finset {t : V // t ≠ w}, ∃ a' b' : {t : V // t ≠ w},
        IsTwoSep (G.oneReduce w x y) A' B₂' a' b' ∧ x' ∈ A' ∧ y' ∈ A' := by
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨A₀', B₀', a₀', b₀', hsep₀, h1, h2⟩
    · exact ⟨B₀', A₀', a₀', b₀', hsep₀.symm, h1, h2⟩
  have ⟨hGA', hGB'⟩ := hG₁.cleave_twoSep hsep
  have hA4' : 4 ≤ A'.card := by
    have := hGA'.four_le_card; rwa [card_coe_set] at this
  have hB4' : 4 ≤ B₂'.card := by
    have := hGB'.four_le_card; rwa [card_coe_set] at this
  let A : Finset V := A'.map ⟨Subtype.val, Subtype.val_injective⟩
  let B₂ : Finset V := B₂'.map ⟨Subtype.val, Subtype.val_injective⟩
  let a : V := a'.1
  let b : V := b'.1
  have hAcard : A.card = A'.card := Finset.card_map _
  have hBcard : B₂.card = B₂'.card := Finset.card_map _
  have hwA : w ∉ A := fun h ↦ by obtain ⟨t, _, ht⟩ := Finset.mem_map.mp h; exact t.2 ht
  have hwB : w ∉ B₂ := fun h ↦ by obtain ⟨t, _, ht⟩ := Finset.mem_map.mp h; exact t.2 ht
  have hAB_union : A ∪ B₂ = ({w} : Finset V)ᶜ := by
    ext t; simp only [A, B₂, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
      Finset.mem_compl, Finset.mem_singleton]
    constructor
    · rintro (⟨r, _, rfl⟩ | ⟨r, _, rfl⟩) <;> exact r.2
    · intro htw
      rcases Finset.mem_union.mp (hsep.1.symm ▸ Finset.mem_univ (⟨t, htw⟩ : {r : V // r ≠ w})) with
        h1 | h2
      · exact Or.inl ⟨⟨t, htw⟩, h1, rfl⟩
      · exact Or.inr ⟨⟨t, htw⟩, h2, rfl⟩
  have hAB_inter : A ∩ B₂ = {a, b} := by
    ext t; simp only [A, B₂, Finset.mem_inter, Finset.mem_map, Function.Embedding.coeFn_mk,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨r, hr, rfl⟩, ⟨s, hs, hsr⟩⟩
      have hrs : r = s := Subtype.ext hsr.symm
      have hmem : r ∈ ({a', b'} : Finset _) := hsep.2.1 ▸ Finset.mem_inter.mpr ⟨hr, hrs ▸ hs⟩
      rcases Finset.mem_insert.mp hmem with rfl | hb'
      · exact Or.inl rfl
      · exact Or.inr (congrArg Subtype.val (Finset.mem_singleton.mp hb'))
    · rintro (rfl | rfl)
      · have ha := Finset.mem_inter.mp (hsep.2.1.symm ▸ Finset.mem_insert_self a' {b'})
        exact ⟨⟨a', ha.1, rfl⟩, ⟨a', ha.2, rfl⟩⟩
      · have hb := Finset.mem_inter.mp
          (hsep.2.1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b'))
        exact ⟨⟨b', hb.1, rfl⟩, ⟨b', hb.2, rfl⟩⟩
  have hab : a ≠ b := fun h ↦ hsep.2.2.1 (Subtype.ext h)
  have hxA : x ∈ A := Finset.mem_map.mpr ⟨x', hxA', rfl⟩
  have hyA : y ∈ A := Finset.mem_map.mpr ⟨y', hyA', rfl⟩
  -- Find third neighbor `u` of `w`
  have hsub_xy : ({x, y} : Finset V) ⊆ G.neighborFinset w := by
    intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with h1 | h1
    · rw [h1]; exact (G.mem_neighborFinset w x).mpr hwx
    · rw [h1]; exact (G.mem_neighborFinset w y).mpr hwy
  have hrem : (G.neighborFinset w \ {x, y}).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_xy,
      G.card_neighborFinset_eq_degree, hdeg, Finset.card_pair hxy]
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hrem
  have hu_mem : u ∈ G.neighborFinset w \ {x, y} := hu_eq.symm ▸ Finset.mem_singleton_self u
  have hwu : G.Adj w u := (G.mem_neighborFinset w u).mp (Finset.mem_sdiff.mp hu_mem).1
  have hnbrs_w : G.neighborFinset w = {x, y, u} := by
    ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ht
      by_cases htx : t = x
      · exact Or.inl htx
      · by_cases hty : t = y
        · exact Or.inr (Or.inl hty)
        · have ht_s : t ∈ G.neighborFinset w \ {x, y} :=
            Finset.mem_sdiff.mpr ⟨ht, by simp [htx, hty]⟩
          rw [hu_eq, Finset.mem_singleton] at ht_s; exact Or.inr (Or.inr ht_s)
    · rintro (h1 | h1 | h1)
      · rw [h1]; exact (G.mem_neighborFinset w x).mpr hwx
      · rw [h1]; exact (G.mem_neighborFinset w y).mpr hwy
      · rw [h1]; exact (G.mem_neighborFinset w u).mpr hwu
  have hno_cross : ∀ r ∈ A, r ∉ B₂ → ∀ t ∈ B₂, t ∉ A → ¬ (G.addEdge x y).Adj r t := by
    intro r hr hrB t ht htA hadj
    obtain ⟨r', hr', rfl⟩ := Finset.mem_map.mp hr
    obtain ⟨t', ht', rfl⟩ := Finset.mem_map.mp ht
    exact hsep.2.2.2.2.2 r' hr' (fun h ↦ hrB (Finset.mem_map.mpr ⟨r', h, rfl⟩))
      t' ht' (fun h ↦ htA (Finset.mem_map.mpr ⟨t', h, rfl⟩)) hadj
  have hu_in_B_notA : u ∈ B₂ ∧ u ∉ A := by
    have hu_c : u ∈ ({w} : Finset V)ᶜ := Finset.mem_compl.mpr (by simp [hwu.ne'])
    by_contra hnot
    have huA : u ∈ A := by
      rcases Finset.mem_union.mp (hAB_union.symm ▸ hu_c) with hA | hB
      · exact hA
      · by_contra huA'; exact hnot ⟨hB, huA'⟩
    have hGsep : IsTwoSep G (insert w A) B₂ a b := by
      refine ⟨?_, ?_, hab, ?_, by omega, ?_⟩
      · ext t; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
        by_cases htw : t = w
        · exact Or.inl (Or.inl htw)
        · have ht_c : t ∈ ({w} : Finset V)ᶜ := Finset.mem_compl.mpr (by simp [htw])
          rcases Finset.mem_union.mp (hAB_union.symm ▸ ht_c) with hA | hB
          · exact Or.inl (Or.inr hA)
          · exact Or.inr hB
      · ext t; rw [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | htA, htB⟩
          · exact (hwB htB).elim
          · exact hAB_inter ▸ Finset.mem_inter.mpr ⟨htA, htB⟩
        · intro ht
          have h := Finset.mem_inter.mp (hAB_inter.symm ▸ ht)
          exact ⟨Or.inr h.1, h.2⟩
      · rw [Finset.card_insert_of_notMem hwA]; omega
      · intro r hr hrB t ht htA hadj
        rcases Finset.mem_insert.mp hr with hrw | hrA
        · rw [hrw] at hadj
          have ht_n : t ∈ G.neighborFinset w := (G.mem_neighborFinset w t).mpr hadj
          rw [hnbrs_w] at ht_n; simp only [Finset.mem_insert, Finset.mem_singleton] at ht_n
          rcases ht_n with h1 | h1 | h1
          · exact htA (Finset.mem_insert_of_mem (h1 ▸ hxA))
          · exact htA (Finset.mem_insert_of_mem (h1 ▸ hyA))
          · exact htA (Finset.mem_insert_of_mem (h1 ▸ huA))
        · exact hno_cross r hrA hrB t ht (fun h ↦ htA (Finset.mem_insert_of_mem h))
            ((G.addEdge_adj x y r t).mpr (Or.inl hadj))
    exact hGsep.not_isVertexConnected_three h3
  have hxy_notB : ¬ (x ∈ B₂ ∧ y ∈ B₂) := by
    rintro ⟨hxB, hyB⟩
    have hGsep : IsTwoSep G A (insert w B₂) a b := by
      refine ⟨?_, ?_, hab, by omega, ?_, ?_⟩
      · ext t; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
        by_cases htw : t = w
        · exact Or.inr (Or.inl htw)
        · have ht_c : t ∈ ({w} : Finset V)ᶜ := Finset.mem_compl.mpr (by simp [htw])
          rcases Finset.mem_union.mp (hAB_union.symm ▸ ht_c) with hA | hB
          · exact Or.inl hA
          · exact Or.inr (Or.inr hB)
      · ext t; rw [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨htA, rfl | htB⟩
          · exact (hwA htA).elim
          · exact hAB_inter ▸ Finset.mem_inter.mpr ⟨htA, htB⟩
        · intro ht
          have h := Finset.mem_inter.mp (hAB_inter.symm ▸ ht)
          exact ⟨h.1, Or.inr h.2⟩
      · rw [Finset.card_insert_of_notMem hwB]; omega
      · intro r hr hrB t ht htA hadj
        rcases Finset.mem_insert.mp ht with htw | htB
        · rw [htw] at hadj
          have hr_n : r ∈ G.neighborFinset w := (G.mem_neighborFinset w r).mpr hadj.symm
          rw [hnbrs_w] at hr_n; simp only [Finset.mem_insert, Finset.mem_singleton] at hr_n
          rcases hr_n with h1 | h1 | h1
          · exact hrB (Finset.mem_insert_of_mem (h1 ▸ hxB))
          · exact hrB (Finset.mem_insert_of_mem (h1 ▸ hyB))
          · exact hrB (Finset.mem_insert_of_mem (h1 ▸ hu_in_B_notA.1))
        · exact hno_cross r hr (fun h ↦ hrB (Finset.mem_insert_of_mem h)) t htB htA
            ((G.addEdge_adj x y r t).mpr (Or.inl hadj))
    exact hGsep.not_isVertexConnected_three h3
  have hxy_notB' : ¬ (x' ∈ B₂' ∧ y' ∈ B₂') := fun ⟨h1, h2⟩ ↦
    hxy_notB ⟨Finset.mem_map.mpr ⟨x', h1, rfl⟩, Finset.mem_map.mpr ⟨y', h2, rfl⟩⟩
  have hswap : IsTwoSep (G.oneReduce w x y) A' B₂' b' a' := by
    obtain ⟨h1, h2, h3', h4, h5', h6⟩ := hsep
    exact ⟨h1, by rwa [Finset.pair_comm], h3'.symm, h4, h5', h6⟩
  have hlift_A : ∀ {c' : {t : V // t ≠ w}},
      2 ≤ ((G.oneReduce w x y).neighborFinset c' ∩ (A' \ B₂')).card →
      2 ≤ ((A \ B₂).filter fun t ↦ G.Adj c'.1 t ∨ (c'.1 ≠ t ∧ s(c'.1, t) = s(x, y))).card := by
    intro c' hc
    let S' := (G.oneReduce w x y).neighborFinset c' ∩ (A' \ B₂')
    have hsub : S'.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        (A \ B₂).filter fun t ↦ G.Adj c'.1 t ∨ (c'.1 ≠ t ∧ s(c'.1, t) = s(x, y)) := by
      intro t ht
      obtain ⟨r, hr, hrt⟩ := Finset.mem_map.mp ht
      change r.1 = t at hrt; subst hrt
      obtain ⟨hnbr, hr_sdiff⟩ := Finset.mem_inter.mp hr
      obtain ⟨hrA', hrB'⟩ := Finset.mem_sdiff.mp hr_sdiff
      have hadj : (G.oneReduce w x y).Adj c' r :=
        ((G.oneReduce w x y).mem_neighborFinset c' r).mp hnbr
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
        ⟨Finset.mem_map.mpr ⟨r, hrA', rfl⟩, fun h ↦ ?_⟩, (G.oneReduce_adj w x y c' r).mp hadj⟩
      obtain ⟨s, hs, hsr⟩ := Finset.mem_map.mp h
      change s.1 = r.1 at hsr
      exact hrB' ((Subtype.ext hsr : s = r) ▸ hs)
    exact hc.trans ((Finset.card_map _).symm.trans_le (Finset.card_le_card hsub))
  have hlift_B : ∀ {c' : {t : V // t ≠ w}}, c' ∈ B₂' →
      2 ≤ ((G.oneReduce w x y).neighborFinset c' ∩ (B₂' \ A')).card →
      2 ≤ (G.neighborFinset c'.1 ∩ (B₂ \ A)).card := by
    intro c' hcB' hc
    let S' := (G.oneReduce w x y).neighborFinset c' ∩ (B₂' \ A')
    have hsub : S'.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        G.neighborFinset c'.1 ∩ (B₂ \ A) := by
      intro t ht
      obtain ⟨r, hr, hrt⟩ := Finset.mem_map.mp ht
      change r.1 = t at hrt; subst hrt
      obtain ⟨hnbr, hr_sdiff⟩ := Finset.mem_inter.mp hr
      obtain ⟨hrB', hrA'⟩ := Finset.mem_sdiff.mp hr_sdiff
      have hadj : (G.oneReduce w x y).Adj c' r :=
        ((G.oneReduce w x y).mem_neighborFinset c' r).mp hnbr
      have hGadj : G.Adj c'.1 r.1 := by
        rcases (G.oneReduce_adj w x y c' r).mp hadj with h1 | ⟨_, h2⟩
        · exact h1
        · exfalso
          rcases Sym2.eq_iff.mp h2 with ⟨hcx, hry⟩ | ⟨hcy, hrx⟩
          · exact hxy_notB' ⟨(Subtype.ext hcx : c' = x') ▸ hcB',
              (Subtype.ext hry : r = y') ▸ hrB'⟩
          · exact hxy_notB' ⟨(Subtype.ext hrx : r = x') ▸ hrB',
              (Subtype.ext hcy : c' = y') ▸ hcB'⟩
      refine Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hGadj,
        Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨r, hrB', rfl⟩, fun h ↦ ?_⟩⟩
      obtain ⟨s, hs, hsr⟩ := Finset.mem_map.mp h
      change s.1 = r.1 at hsr
      exact hrA' ((Subtype.ext hsr : s = r) ▸ hs)
    exact hc.trans ((Finset.card_map _).symm.trans_le (Finset.card_le_card hsub))
  have haB' : a' ∈ B₂' := (Finset.mem_inter.mp (hsep.2.1.symm ▸ Finset.mem_insert_self a' {b'})).2
  have hbB' : b' ∈ B₂' := (Finset.mem_inter.mp
    (hsep.2.1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b'))).2
  exact ⟨A, B₂, a, b, u, hAB_union, hAB_inter, hab, by omega, by omega, hwA, hwB,
    hxA, hyA, hxy_notB, hwu, hu_in_B_notA.1, hu_in_B_notA.2, hnbrs_w, hno_cross,
    hlift_A (hG₁.two_le_card_nbrs_sdiff hsep),
    hlift_A (hG₁.two_le_card_nbrs_sdiff hswap),
    hlift_B haB' (hG₁.two_le_card_nbrs_sdiff hsep.symm),
    hlift_B hbB' (hG₁.two_le_card_nbrs_sdiff hswap.symm)⟩

end ExtractTwoSepM

/-! ### 2. Cleavage Transfer (`|B| = 4` and `|B| ≥ 5`) -/

section MCleavageTransfer

variable [Fintype V] [DecidableEq V]

/-- Base cleavage transfer when `|B| = 4`: if `¬ G.Adj p q` and `shrinkGraph G B p q z` is
$M$-connected and $3$-connected, then the unique vertex `w ∈ B \ {p, q, z}` satisfies
`G.IsThreeAdmMAt w p q`. -/
theorem IsMPendant.isThreeAdmMAt_of_card_eq_four {G : SimpleGraph V}
    {B : Finset V} {p q z v w : V} (h : G.IsMPendant B p q z v)
    (hB4 : B.card = 4) (hnadj_pq : ¬ G.Adj p q)
    (hGtM : (shrinkGraph G B p q z).IsMConnected)
    (hGt3 : (shrinkGraph G B p q z).IsVertexConnected 3)
    (hwB : w ∈ B) (hwp : w ≠ p) (hwq : w ≠ q) (hwz : w ≠ z) :
    G.IsThreeAdmMAt w p q := by
  classical
  have ⟨_, _, hpB, hqB, hzB, hpq, hpz, hqz, _, _, hGB, _⟩ := h
  have hBcard : Fintype.card ↥(B : Set V) = 4 := (card_coe_set B).trans hB4
  have hGB_top : (G.addEdge p q).induce (B : Set V) = ⊤ := by
    ext a b
    simp only [SimpleGraph.top_adj]
    constructor
    · exact SimpleGraph.Adj.ne
    · intro hab
      have hdeg := hGB.three_le_degree a
      have hsub : ((G.addEdge p q).induce (B : Set V)).neighborFinset a ⊆ Finset.univ.erase a := by
        intro t ht
        exact Finset.mem_erase.mpr ⟨((SimpleGraph.mem_neighborFinset _ _ _).mp ht).ne',
          Finset.mem_univ _⟩
      have her : (Finset.univ.erase a : Finset ↥(B : Set V)).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hBcard]
      have hcard_n : (((G.addEdge p q).induce (B : Set V)).neighborFinset a).card = 3 := by
        have hle := Finset.card_le_card hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hle ⊢
        omega
      have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
      exact (SimpleGraph.mem_neighborFinset _ _ _).mp
        (heq.symm ▸ Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩)
  have hadj_B : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → (G.addEdge p q).Adj a b := by
    intro a ha b hb hab
    have htop : ((G.addEdge p q).induce (B : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
      rw [hGB_top]; exact fun heq ↦ hab (congrArg Subtype.val heq)
    exact htop
  have hGadj_not_pq : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → ¬ (a = p ∧ b = q) → ¬ (a = q ∧ b = p) →
      G.Adj a b := by
    intro a ha b hb hab h1 h2
    rcases (G.addEdge_adj p q a b).mp (hadj_B a ha b hb hab) with hG' | ⟨_, hpair⟩
    · exact hG'
    · rcases Sym2.eq_iff.mp hpair with h3' | h3'
      · exact (h1 h3').elim
      · exact (h2 h3').elim
  have hpz_adj : G.Adj p z := hGadj_not_pq p hpB z hzB hpz (fun h' ↦ hqz h'.2.symm)
    (fun h' ↦ hpq h'.1)
  have hqz_adj : G.Adj q z := hGadj_not_pq q hqB z hzB hqz (fun h' ↦ hpq h'.1.symm)
    (fun h' ↦ hpz h'.2.symm)
  have hwp_adj : G.Adj w p := hGadj_not_pq w hwB p hpB hwp (fun h' ↦ hwp h'.1) (fun h' ↦ hwq h'.1)
  have hwq_adj : G.Adj w q := hGadj_not_pq w hwB q hqB hwq (fun h' ↦ hwp h'.1) (fun h' ↦ hwq h'.1)
  have hwz_adj : G.Adj w z := hGadj_not_pq w hwB z hzB hwz (fun h' ↦ hwp h'.1) (fun h' ↦ hwq h'.1)
  have hB_eq : B = {p, q, z, w} := by
    have hsub : ({p, q, z, w} : Finset V) ⊆ B := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
    have h4 : ({p, q, z, w} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hwz.symm]
      · simp [hqz, hwq.symm]
      · simp [hpq, hpz, hwp.symm]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hdeg_w : Nat.card (G.neighborSet w) = 3 := by
    rw [natCard_neighborSet_eq_degree]
    have hnbrs : G.neighborFinset w = {p, q, z} := by
      ext u; simp only [G.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hwu
        have huB : u ∈ B := by
          by_contra huB'
          have hw_sdiff : w ∈ B \ {p, q} := Finset.mem_sdiff.mpr ⟨hwB, by simp [hwp, hwq]⟩
          exact hwz (h.eq_zv_of_adj hw_sdiff (Finset.mem_compl.mpr huB') hwu).1
        rw [hB_eq] at huB; simp only [Finset.mem_insert, Finset.mem_singleton] at huB
        rcases huB with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact (hwu.ne rfl).elim
      · rintro (rfl | rfl | rfl)
        · exact hwp_adj
        · exact hwq_adj
        · exact hwz_adj
    rw [← G.card_neighborFinset_eq_degree, hnbrs, Finset.card_insert_of_notMem,
      Finset.card_pair hqz]
    simp [hpq, hpz]
  have hS_eq : shrinkSet B p q z = ({w} : Finset V)ᶜ := by
    ext u; simp only [mem_shrinkSet, Finset.mem_compl, Finset.mem_singleton]
    rw [hB_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h1 | rfl | rfl | rfl)
      · intro rfl; exact h1 (Or.inr (Or.inr (Or.inr rfl)))
      · exact hwp.symm
      · exact hwq.symm
      · exact hwz.symm
    · intro huw
      by_cases huB : u = p ∨ u = q ∨ u = z ∨ u = w
      · rcases huB with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact (huw rfl).elim
      · exact Or.inl huB
  have hadd_eq : ((G.addEdge p q).addEdge p z).addEdge q z = G.addEdge p q := by
    have h1 : (G.addEdge p q).addEdge p z = G.addEdge p q :=
      addEdge_eq_self_of_adj ((G.addEdge_adj p q p z).mpr (Or.inl hpz_adj))
    rw [h1]
    exact addEdge_eq_self_of_adj ((G.addEdge_adj p q q z).mpr (Or.inl hqz_adj))
  let e : G.oneReduce w p q ≃g shrinkGraph G B p q z :=
    { toFun := fun a ↦ ⟨a.1, Finset.mem_coe.mpr (hS_eq.symm ▸
        Finset.mem_compl.mpr (by simp [a.2]))⟩
      invFun := fun b ↦ ⟨b.1, fun hbw ↦
        (Finset.mem_compl.mp (hS_eq ▸ Finset.mem_coe.mp b.2)) (Finset.mem_singleton.mpr hbw)⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := by
        intro a b
        change (((G.addEdge p q).addEdge p z).addEdge q z).Adj a.1 b.1 ↔
          (G.addEdge p q).Adj a.1 b.1
        rw [hadd_eq] }
  exact ⟨⟨hdeg_w, hwp_adj, hwq_adj, hpq, hnadj_pq, (Iso.isMConnected_iff e).mpr hGtM⟩,
    e.isVertexConnected_iff.mp hGt3⟩

/-- Corollary of base cleavage transfer: `w ∈ B \ {p, q, z}` is $3$-$M$-admissible in `G`. -/
theorem IsMPendant.isThreeAdmM_of_card_eq_four {G : SimpleGraph V}
    {B : Finset V} {p q z v w : V} (h : G.IsMPendant B p q z v)
    (hB4 : B.card = 4) (hnadj_pq : ¬ G.Adj p q)
    (hGtM : (shrinkGraph G B p q z).IsMConnected)
    (hGt3 : (shrinkGraph G B p q z).IsVertexConnected 3)
    (hwB : w ∈ B) (hwp : w ≠ p) (hwq : w ≠ q) (hwz : w ≠ z) :
    G.IsThreeAdmM w :=
  ⟨p, q, h.isThreeAdmMAt_of_card_eq_four hB4 hnadj_pq hGtM hGt3 hwB hwp hwq hwz⟩

/-- Cleavage transfer for $M$-admissibility (`IsMAdmAt`) when `|B| ≥ 5`, via
`isMConnected_of_shrink_gluing` on `G.oneReduce w x y`. -/
private lemma isMAdmAt_of_induce {G : SimpleGraph V}
    {B : Finset V} {p q z v w x y : V} (h : G.IsMPendant B p q z v)
    (hGtM : (shrinkGraph G B p q z).IsMConnected)
    (hwB : w ∈ B) (hwp : w ≠ p) (hwq : w ≠ q) (hwz : w ≠ z)
    (hxB : x ∈ B) (hyB : y ∈ B)
    (hadm : ((G.addEdge p q).induce (B : Set V)).IsMAdmAt ⟨w, hwB⟩ ⟨x, hxB⟩ ⟨y, hyB⟩) :
    G.IsMAdmAt w x y := by
  classical
  have ⟨_, _, hpB, hqB, hzB, hpq, hpz, hqz, hvB, hzv, _, hcr⟩ := h
  have ⟨hdegB, hwxB, hwyB, hxyB, hnadjB, hGB₁⟩ := hadm
  have hdegB' : ((G.addEdge p q).induce (B : Set V)).degree ⟨w, hwB⟩ = 3 := by
    rwa [← natCard_neighborSet_eq_degree]
  have hxy : x ≠ y := fun heq ↦ hxyB (Subtype.ext heq)
  have hnadj_xy : ¬ G.Adj x y := fun hadj ↦ hnadjB ((G.addEdge_adj p q x y).mpr (Or.inl hadj))
  have hwx : G.Adj w x := by
    rcases (G.addEdge_adj p q w x).mp hwxB with h1 | ⟨_, h2⟩
    · exact h1
    · exfalso; rcases Sym2.eq_iff.mp h2 with ⟨h3, _⟩ | ⟨h3, _⟩
      · exact hwp h3
      · exact hwq h3
  have hwy : G.Adj w y := by
    rcases (G.addEdge_adj p q w y).mp hwyB with h1 | ⟨_, h2⟩
    · exact h1
    · exfalso; rcases Sym2.eq_iff.mp h2 with ⟨h3, _⟩ | ⟨h3, _⟩
      · exact hwp h3
      · exact hwq h3
  have hw_nbrs_B : G.neighborFinset w ⊆ B := by
    intro u hu
    by_contra huB
    have hwu : G.Adj w u := (G.mem_neighborFinset w u).mp hu
    have hw_sdiff : w ∈ B \ {p, q} := Finset.mem_sdiff.mpr ⟨hwB, by simp [hwp, hwq]⟩
    exact hwz (hcr w hw_sdiff u (Finset.mem_compl.mpr huB) hwu).1
  have hdeg_w : Nat.card (G.neighborSet w) = 3 := by
    rw [natCard_neighborSet_eq_degree]
    have hmap : (((G.addEdge p q).induce (B : Set V)).neighborFinset ⟨w, hwB⟩).map
        ⟨Subtype.val, Subtype.val_injective⟩ = G.neighborFinset w := by
      ext u; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, G.mem_neighborFinset]
      constructor
      · rintro ⟨a, ha, rfl⟩
        have hadj : ((G.addEdge p q).induce (B : Set V)).Adj ⟨w, hwB⟩ a :=
          (((G.addEdge p q).induce (B : Set V)).mem_neighborFinset ⟨w, hwB⟩ a).mp ha
        rcases (G.addEdge_adj p q w a.1).mp hadj with h1 | ⟨_, h2⟩
        · exact h1
        · exfalso; rcases Sym2.eq_iff.mp h2 with ⟨h3, _⟩ | ⟨h3, _⟩
          · exact hwp h3
          · exact hwq h3
      · intro hwu
        have huB : u ∈ B := hw_nbrs_B ((G.mem_neighborFinset w u).mpr hwu)
        exact ⟨⟨u, huB⟩, (((G.addEdge p q).induce (B : Set V)).mem_neighborFinset ⟨w, hwB⟩
          ⟨u, huB⟩).mpr ((G.addEdge_adj p q w u).mpr (Or.inl hwu)), rfl⟩
    rw [← G.card_neighborFinset_eq_degree, ← hmap, Finset.card_map,
      SimpleGraph.card_neighborFinset_eq_degree _ _, hdegB']
  refine ⟨hdeg_w, hwx, hwy, hxy, hnadj_xy, ?_⟩
  -- Apply `isMConnected_of_shrink_gluing` to `G₁ = G.oneReduce w x y` with pendant `B' = B \ {w}`
  let G₁ := G.oneReduce w x y
  let V' := {t : V // t ≠ w}
  let B' : Finset V' := Finset.univ.filter fun t ↦ t.1 ∈ B
  have hv_ne_w : v ≠ w := fun heq ↦ hvB (heq ▸ hwB)
  let p' : V' := ⟨p, hwp.symm⟩
  let q' : V' := ⟨q, hwq.symm⟩
  let z' : V' := ⟨z, hwz.symm⟩
  let v' : V' := ⟨v, hv_ne_w⟩
  have hp'B : p' ∈ B' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpB⟩
  have hq'B : q' ∈ B' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqB⟩
  have hz'B : z' ∈ B' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzB⟩
  have hv'B : v' ∉ B' := fun h' ↦ hvB (Finset.mem_filter.mp h').2
  have hpq' : p' ≠ q' := fun h' ↦ hpq (congrArg Subtype.val h')
  have hpz' : p' ≠ z' := fun h' ↦ hpz (congrArg Subtype.val h')
  have hqz' : q' ≠ z' := fun h' ↦ hqz (congrArg Subtype.val h')
  have hzv' : G₁.Adj z' v' := (G.oneReduce_adj w x y z' v').mpr (Or.inl hzv)
  have hcross' : ∀ a ∈ B' \ {p', q'}, ∀ b ∈ B'ᶜ, G₁.Adj a b → a = z' ∧ b = v' := by
    intro a ha b hb hadj
    have haB : a.1 ∈ B := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2
    have hbB : b.1 ∉ B := fun hbB' ↦ (Finset.mem_compl.mp hb)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbB'⟩)
    have hGadj : G.Adj a.1 b.1 := by
      rcases (G.oneReduce_adj w x y a b).mp hadj with h1 | ⟨_, h2⟩
      · exact h1
      · exfalso; rcases Sym2.eq_iff.mp h2 with ⟨_, hby⟩ | ⟨_, hbx⟩
        · exact hbB (hby ▸ hyB)
        · exact hbB (hbx ▸ hxB)
    have ha_sd : a.1 ∈ B \ {p, q} := Finset.mem_sdiff.mpr ⟨haB, fun h' ↦
      (Finset.mem_sdiff.mp ha).2 (by
        rcases Finset.mem_insert.mp h' with h1 | h1
        · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h1))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
            (Subtype.ext (Finset.mem_singleton.mp h1)))))⟩
    obtain ⟨haz, hbv⟩ := hcr a.1 ha_sd b.1 (Finset.mem_compl.mpr hbB) hGadj
    exact ⟨Subtype.ext haz, Subtype.ext hbv⟩
  have hiso1 : ((G₁.addEdge p' q').induce (B' : Set V')) ≃g
      ((G.addEdge p q).induce (B : Set V)).oneReduce ⟨w, hwB⟩ ⟨x, hxB⟩ ⟨y, hyB⟩ :=
    { toFun := fun a ↦
        ⟨⟨a.1.1, (Finset.mem_filter.mp (Finset.mem_coe.mp a.2)).2⟩,
          fun heq ↦ a.1.2 (congrArg Subtype.val heq)⟩
      invFun := fun b ↦
        ⟨⟨b.1.1, fun heq ↦ b.2 (Subtype.ext heq)⟩,
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_coe.mp b.1.2⟩)⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_rel_iff' := by
        intro a b
        change (((G.addEdge p q).induce (B : Set V)).oneReduce ⟨w, hwB⟩ ⟨x, hxB⟩ ⟨y, hyB⟩).Adj
          ⟨⟨a.1.1, _⟩, _⟩ ⟨⟨b.1.1, _⟩, _⟩ ↔ (G₁.addEdge p' q').Adj a.1 b.1
        simp only [G₁, oneReduce_adj, SimpleGraph.induce_adj, addEdge_adj, Sym2.eq_iff]
        constructor
        · rintro ((hG | ⟨hne, hpq_e⟩) | ⟨hne, hxy_e⟩)
          · exact Or.inl (Or.inl hG)
          · refine Or.inr ⟨fun heq ↦ hne (congrArg Subtype.val heq), ?_⟩
            rcases hpq_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
            · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
          · refine Or.inl (Or.inr ⟨fun heq ↦ hne (Subtype.ext heq), ?_⟩)
            rcases hxy_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
            · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
        · rintro ((hG | ⟨hne, hxy_e⟩) | ⟨hne, hpq_e⟩)
          · exact Or.inl (Or.inl hG)
          · refine Or.inr ⟨fun heq ↦ hne (congrArg (Subtype.val : ↥(B : Set V) → V) heq), ?_⟩
            rcases hxy_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
            · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
          · refine Or.inl (Or.inr ⟨fun heq ↦ hne (Subtype.ext heq), ?_⟩)
            rcases hpq_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
            · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩ }
  have hH1 : ((G₁.addEdge p' q').induce (B' : Set V')).IsMConnected :=
    (Iso.isMConnected_iff hiso1).mpr hGB₁
  have hiso2 : shrinkGraph G₁ B' p' q' z' ≃g shrinkGraph G B p q z :=
    { toFun := fun a ↦ ⟨a.1.1, Finset.mem_coe.mpr (by
        rcases mem_shrinkSet.mp (Finset.mem_coe.mp a.2) with h1 | h1 | h1 | h1
        · exact mem_shrinkSet.mpr (Or.inl fun haB ↦ h1 (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, haB⟩))
        · exact mem_shrinkSet.mpr (Or.inr (Or.inl (congrArg Subtype.val h1)))
        · exact mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl (congrArg Subtype.val h1))))
        · exact mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inr (congrArg Subtype.val h1)))))⟩
      invFun := fun b ↦
        have hbw : b.1 ≠ w := fun heq ↦ by
          rcases mem_shrinkSet.mp (Finset.mem_coe.mp b.2) with h1 | h1 | h1 | h1
          · exact h1 (heq ▸ hwB)
          · exact hwp (heq.symm.trans h1)
          · exact hwq (heq.symm.trans h1)
          · exact hwz (heq.symm.trans h1)
        ⟨⟨b.1, hbw⟩, Finset.mem_coe.mpr (by
          rcases mem_shrinkSet.mp (Finset.mem_coe.mp b.2) with h1 | h1 | h1 | h1
          · exact mem_shrinkSet.mpr (Or.inl fun h' ↦ h1 (Finset.mem_filter.mp h').2)
          · exact mem_shrinkSet.mpr (Or.inr (Or.inl (Subtype.ext h1)))
          · exact mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl (Subtype.ext h1))))
          · exact mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inr (Subtype.ext h1)))))⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := by
        intro a b
        change (shrinkGraph G B p q z).Adj ⟨a.1.1, _⟩ ⟨b.1.1, _⟩ ↔
          (shrinkGraph G₁ B' p' q' z').Adj a b
        by_cases haB : a.1.1 ∈ B
        · by_cases hbB : b.1.1 ∈ B
          · have ha_t : a.1.1 ∈ ({p, q, z} : Finset V) := by
              rcases mem_shrinkSet.mp (Finset.mem_coe.mp a.2) with h1 | h1 | h1 | h1
              · exact (h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haB⟩)).elim
              · simp [congrArg Subtype.val h1, p']
              · simp [congrArg Subtype.val h1, q']
              · simp [congrArg Subtype.val h1, z']
            have hb_t : b.1.1 ∈ ({p, q, z} : Finset V) := by
              rcases mem_shrinkSet.mp (Finset.mem_coe.mp b.2) with h1 | h1 | h1 | h1
              · exact (h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbB⟩)).elim
              · simp [congrArg Subtype.val h1, p']
              · simp [congrArg Subtype.val h1, q']
              · simp [congrArg Subtype.val h1, z']
            have ha_t' : a.1 ∈ ({p', q', z'} : Finset V') := by
              rcases mem_shrinkSet.mp (Finset.mem_coe.mp a.2) with h1 | h1 | h1 | h1
              · exact (h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haB⟩)).elim
              · simp [h1]
              · simp [h1]
              · simp [h1]
            have hb_t' : b.1 ∈ ({p', q', z'} : Finset V') := by
              rcases mem_shrinkSet.mp (Finset.mem_coe.mp b.2) with h1 | h1 | h1 | h1
              · exact (h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbB⟩)).elim
              · simp [h1]
              · simp [h1]
              · simp [h1]
            constructor <;> intro hadj
            · exact shrinkGraph_adj_of_mem_triple ha_t' hb_t'
                (fun heq ↦ hadj.ne (Subtype.ext
                  (congrArg (fun r : ↥((shrinkSet B' p' q' z' : Finset V') : Set V') ↦ r.1.1)
                    heq)))
            · exact shrinkGraph_adj_of_mem_triple ha_t hb_t
                (fun heq ↦ hadj.ne (Subtype.ext (Subtype.ext
                  (congrArg (Subtype.val : ↥((shrinkSet B p q z : Finset V) : Set V) → V)
                    heq))))
          · have hbc : b.1.1 ∈ Bᶜ := Finset.mem_compl.mpr hbB
            have hbc' : b.1 ∈ B'ᶜ := Finset.mem_compl.mpr fun h' ↦ hbB (Finset.mem_filter.mp h').2
            rw [(shrinkGraph G B p q z).adj_comm, (shrinkGraph G₁ B' p' q' z').adj_comm,
              shrinkGraph_adj_of_mem_compl hpB hqB hzB hbc,
              shrinkGraph_adj_of_mem_compl hp'B hq'B hz'B hbc']
            simp only [G₁, oneReduce_adj, Sym2.eq_iff]
            constructor
            · exact Or.inl
            · rintro (h1 | ⟨_, ⟨h2, _⟩ | ⟨h2, _⟩⟩)
              · exact h1
              · exact (hbB (h2 ▸ hxB)).elim
              · exact (hbB (h2 ▸ hyB)).elim
        · have hac : a.1.1 ∈ Bᶜ := Finset.mem_compl.mpr haB
          have hac' : a.1 ∈ B'ᶜ := Finset.mem_compl.mpr fun h' ↦ haB (Finset.mem_filter.mp h').2
          rw [shrinkGraph_adj_of_mem_compl hpB hqB hzB hac,
            shrinkGraph_adj_of_mem_compl hp'B hq'B hz'B hac']
          simp only [G₁, oneReduce_adj, Sym2.eq_iff]
          constructor
          · exact Or.inl
          · rintro (h1 | ⟨_, ⟨h2, _⟩ | ⟨h2, _⟩⟩)
            · exact h1
            · exact (haB (h2 ▸ hxB)).elim
            · exact (haB (h2 ▸ hyB)).elim }
  have hH2 : (shrinkGraph G₁ B' p' q' z').IsMConnected :=
    (Iso.isMConnected_iff hiso2).mpr hGtM
  exact isMConnected_of_shrink_gluing hp'B hq'B hz'B hpq' hpz' hqz' hv'B hzv' hcross' hH1 hH2

omit [Fintype V] in
/-- Helper for `isThreeAdmMAt_of_induce`: rules out the case where exactly one vertex `c` of the
$2$-cut lies in `B`. -/
private lemma induce_threeConn_one_in_B_M {G : SimpleGraph V}
    {B A B₂ : Finset V} {p q w x y c : V}
    (hB5 : 5 ≤ B.card) (hwB : w ∈ B) (hxB : x ∈ B) (hyB : y ∈ B)
    (hwA : w ∉ A) (hcB : c ∈ B) (hcAB : c ∈ A ∩ B₂)
    (hGB₁_3 : (((G.addEdge p q).induce (B : Set V)).oneReduce
      ⟨w, hwB⟩ ⟨x, hxB⟩ ⟨y, hyB⟩).IsVertexConnected 3)
    (hGB₁_2 : (((G.addEdge p q).induce (B : Set V)).oneReduce
      ⟨w, hwB⟩ ⟨x, hxB⟩ ⟨y, hyB⟩).IsVertexConnected 2)
    (hL_ne : (B.erase w ∩ (A \ B₂)).Nonempty)
    (hR_ne : (B.erase w ∩ (B₂ \ A)).Nonempty)
    (hedge_LR : ∀ r s : {r : ↥(B : Set V) // r ≠ ⟨w, hwB⟩},
      r.1.1 ∈ B.erase w ∩ (A \ B₂) → s.1.1 ∈ B.erase w ∩ (B₂ \ A) →
      (((G.addEdge p q).induce (B : Set V)).oneReduce ⟨w, hwB⟩ ⟨x, hxB⟩ ⟨y, hyB⟩).Adj r s →
      (r.1.1 = p ∧ s.1.1 = q) ∨ (r.1.1 = q ∧ s.1.1 = p))
    (hcov_c : ∀ r : {r : ↥(B : Set V) // r ≠ ⟨w, hwB⟩},
      r.1.1 ∈ B.erase w ∩ (A \ B₂) ∨ r.1.1 ∈ B.erase w ∩ (B₂ \ A) ∨ r.1.1 = c) :
    False := by
  classical
  let GB₁ := ((G.addEdge p q).induce (B : Set V)).oneReduce ⟨w, hwB⟩ ⟨x, hxB⟩ ⟨y, hyB⟩
  let V_B₁ := {r : ↥(B : Set V) // r ≠ ⟨w, hwB⟩}
  let Bw : Finset V := B.erase w
  let L : Finset V := Bw ∩ (A \ B₂)
  let R : Finset V := Bw ∩ (B₂ \ A)
  change L.Nonempty at hL_ne
  change R.Nonempty at hR_ne
  change ∀ r : V_B₁, r.1.1 ∈ L ∨ r.1.1 ∈ R ∨ r.1.1 = c at hcov_c
  let liftB : Finset V → Finset V_B₁ := fun S ↦ Finset.univ.filter fun r ↦ r.1.1 ∈ S
  have hlift_card : ∀ S ⊆ Bw, (liftB S).card = S.card := by
    intro S hS
    let f : V_B₁ ↪ V := ⟨fun r ↦ r.1.1, fun _ _ heq ↦ Subtype.ext (Subtype.ext heq)⟩
    have hmap : (liftB S).map f = S := by
      ext t; simp only [liftB, f, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, hr, rfl⟩; exact hr
      · intro ht
        obtain ⟨htw, htB⟩ := Finset.mem_erase.mp (hS ht)
        exact ⟨⟨⟨t, htB⟩, fun heq ↦ htw (congrArg Subtype.val heq)⟩, ht, rfl⟩
    rw [← Finset.card_map f, hmap]
  have hcw : c ≠ w := fun heq ↦ hwA (heq ▸ (Finset.mem_inter.mp hcAB).1)
  let c' : V_B₁ := ⟨⟨c, hcB⟩, fun heq ↦ hcw (congrArg Subtype.val heq)⟩
  have hcL : c ∉ L := fun h' ↦
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp h').2).2 (Finset.mem_inter.mp hcAB).2
  have hcR : c ∉ R := fun h' ↦
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp h').2).2 (Finset.mem_inter.mp hcAB).1
  by_cases hopp : (p ∈ L ∧ q ∈ R) ∨ (q ∈ L ∧ p ∈ R)
  · have hkill_c : ∀ {p₁ q₁ : V}, p₁ ∈ L → q₁ ∈ R →
        (p₁ = p ∧ q₁ = q) ∨ (p₁ = q ∧ q₁ = p) → False := by
      intro p₁ q₁ hp₁L hq₁R hpq₁
      have hp₁_ne_c : p₁ ≠ c := fun heq ↦ hcL (heq ▸ hp₁L)
      have hq₁_ne_c : q₁ ≠ c := fun heq ↦ hcR (heq ▸ hq₁R)
      have hp₁w : p₁ ≠ w := (Finset.mem_erase.mp (Finset.mem_inter.mp hp₁L).1).1
      have hq₁w : q₁ ≠ w := (Finset.mem_erase.mp (Finset.mem_inter.mp hq₁R).1).1
      have hp₁B : p₁ ∈ B := (Finset.mem_erase.mp (Finset.mem_inter.mp hp₁L).1).2
      have hq₁B : q₁ ∈ B := (Finset.mem_erase.mp (Finset.mem_inter.mp hq₁R).1).2
      by_cases hL2 : (L.erase p₁).Nonempty
      · let p₁' : V_B₁ := ⟨⟨p₁, hp₁B⟩, fun heq ↦ hp₁w (congrArg Subtype.val heq)⟩
        let C₁ : Finset V_B₁ := liftB (L ∪ {c})
        let C₂ : Finset V_B₁ := liftB (R ∪ {c, p₁})
        have hC₁_sub : L ∪ {c} ⊆ Bw := Finset.union_subset Finset.inter_subset_left
          (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hcw, hcB⟩))
        have hC₂_sub : R ∪ {c, p₁} ⊆ Bw := Finset.union_subset Finset.inter_subset_left (by
          intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
          · exact Finset.mem_erase.mpr ⟨hcw, hcB⟩
          · rw [Finset.mem_singleton.mp ht']; exact Finset.mem_erase.mpr ⟨hp₁w, hp₁B⟩)
        have hp₁R : p₁ ∉ R := fun h' ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp₁L).2).2
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h').2).1
        have hsep : IsTwoSep GB₁ C₁ C₂ c' p₁' := by
          refine ⟨?_, ?_,
            fun heq ↦ hp₁_ne_c (congrArg (fun r : V_B₁ ↦ r.1.1) heq).symm, ?_, ?_, ?_⟩
          · ext r; simp only [C₁, C₂, liftB, Finset.mem_union, Finset.mem_filter,
              Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, iff_true]
            rcases hcov_c r with h1 | h2 | h3'
            · exact Or.inl (Or.inl h1)
            · exact Or.inr (Or.inl h2)
            · exact Or.inl (Or.inr h3')
          · ext r; simp only [C₁, C₂, liftB, Finset.mem_inter, Finset.mem_filter,
              Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hr1, hr2⟩
              rcases hr1 with h1 | h1
              · rcases hr2 with h2 | (h2 | h2)
                · exact ((Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2
                    (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).1).elim
                · exact Or.inl (Subtype.ext (Subtype.ext h2))
                · exact Or.inr (Subtype.ext (Subtype.ext h2))
              · exact Or.inl (Subtype.ext (Subtype.ext h1))
            · rintro (rfl | rfl)
              · exact ⟨Or.inr rfl, Or.inr (Or.inl rfl)⟩
              · exact ⟨Or.inl hp₁L, Or.inr (Or.inr rfl)⟩
          · rw [hlift_card _ hC₁_sub, Finset.card_union_of_disjoint
              (Finset.disjoint_singleton_right.mpr hcL), Finset.card_singleton]
            have h1 := hL2.card_pos; have h2 := Finset.card_erase_add_one hp₁L; omega
          · rw [hlift_card _ hC₂_sub, Finset.card_union_of_disjoint (by
              rw [Finset.disjoint_right]; intro t ht
              rcases Finset.mem_insert.mp ht with rfl | ht'
              · exact hcR
              · rw [Finset.mem_singleton.mp ht']; exact hp₁R), Finset.card_pair hp₁_ne_c.symm]
            have := hR_ne.card_pos; omega
          · intro r hr1 hr2 s hs2 hs1 hadj
            simp only [C₁, C₂, liftB, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hr1 hr2 hs2 hs1
            have hrL : r.1.1 ∈ L := hr1.resolve_right (fun h' ↦ hr2 (Or.inr (Or.inl h')))
            have hrp : r.1.1 ≠ p₁ := fun h' ↦ hr2 (Or.inr (Or.inr h'))
            have hsR : s.1.1 ∈ R := hs2.resolve_right (by
              rintro (h' | h')
              · exact hs1 (Or.inr h')
              · exact hs1 (Or.inl (h' ▸ hp₁L)))
            rcases hedge_LR r s hrL hsR hadj with ⟨hp, hq⟩ | ⟨hq, hp⟩
            · rcases hpq₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hrp hp
              · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp₁L).2).2
                  (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hq ▸ hsR)).2).1
            · rcases hpq₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hq₁R).2).2
                  (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hq ▸ hrL)).2).1
              · exact hrp hq
        exact hsep.not_isVertexConnected_three hGB₁_3
      · by_cases hR2 : (R.erase q₁).Nonempty
        · let q₁' : V_B₁ := ⟨⟨q₁, hq₁B⟩, fun heq ↦ hq₁w (congrArg Subtype.val heq)⟩
          let C₁ : Finset V_B₁ := liftB (L ∪ {c, q₁})
          let C₂ : Finset V_B₁ := liftB (R ∪ {c})
          have hC₁_sub : L ∪ {c, q₁} ⊆ Bw := Finset.union_subset Finset.inter_subset_left (by
            intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
            · exact Finset.mem_erase.mpr ⟨hcw, hcB⟩
            · rw [Finset.mem_singleton.mp ht']; exact Finset.mem_erase.mpr ⟨hq₁w, hq₁B⟩)
          have hC₂_sub : R ∪ {c} ⊆ Bw := Finset.union_subset Finset.inter_subset_left
            (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hcw, hcB⟩))
          have hq₁L : q₁ ∉ L := fun h' ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp h').2).2
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp hq₁R).2).1
          have hsep : IsTwoSep GB₁ C₁ C₂ c' q₁' := by
            refine ⟨?_, ?_,
              fun heq ↦ hq₁_ne_c (congrArg (fun r : V_B₁ ↦ r.1.1) heq).symm, ?_, ?_, ?_⟩
            · ext r; simp only [C₁, C₂, liftB, Finset.mem_union, Finset.mem_filter,
                Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, iff_true]
              rcases hcov_c r with h1 | h2 | h3'
              · exact Or.inl (Or.inl h1)
              · exact Or.inr (Or.inl h2)
              · exact Or.inl (Or.inr (Or.inl h3'))
            · ext r; simp only [C₁, C₂, liftB, Finset.mem_inter, Finset.mem_filter,
                Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_insert,
                Finset.mem_singleton]
              constructor
              · rintro ⟨hr1, hr2⟩
                rcases hr2 with h2 | h2
                · rcases hr1 with h1 | (h1 | h1)
                  · exact ((Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2
                      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).1).elim
                  · exact Or.inl (Subtype.ext (Subtype.ext h1))
                  · exact Or.inr (Subtype.ext (Subtype.ext h1))
                · exact Or.inl (Subtype.ext (Subtype.ext h2))
              · rintro (rfl | rfl)
                · exact ⟨Or.inr (Or.inl rfl), Or.inr rfl⟩
                · exact ⟨Or.inr (Or.inr rfl), Or.inl hq₁R⟩
            · rw [hlift_card _ hC₁_sub, Finset.card_union_of_disjoint (by
                rw [Finset.disjoint_right]; intro t ht
                rcases Finset.mem_insert.mp ht with rfl | ht'
                · exact hcL
                · rw [Finset.mem_singleton.mp ht']; exact hq₁L), Finset.card_pair hq₁_ne_c.symm]
              have := hL_ne.card_pos; omega
            · rw [hlift_card _ hC₂_sub, Finset.card_union_of_disjoint
                (Finset.disjoint_singleton_right.mpr hcR), Finset.card_singleton]
              have h1 := hR2.card_pos; have h2 := Finset.card_erase_add_one hq₁R; omega
            · intro r hr1 hr2 s hs2 hs1 hadj
              simp only [C₁, C₂, liftB, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hr1 hr2 hs2 hs1
              have hrL : r.1.1 ∈ L := hr1.resolve_right (by
                rintro (h' | h')
                · exact hr2 (Or.inr h')
                · exact hr2 (Or.inl (h' ▸ hq₁R)))
              have hsR : s.1.1 ∈ R := hs2.resolve_right (fun h' ↦ hs1 (Or.inr (Or.inl h')))
              have hsq : s.1.1 ≠ q₁ := fun h' ↦ hs1 (Or.inr (Or.inr h'))
              rcases hedge_LR r s hrL hsR hadj with ⟨hp, hq⟩ | ⟨hq, hp⟩
              · rcases hpq₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hsq hq
                · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp₁L).2).2
                    (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hq ▸ hsR)).2).1
              · rcases hpq₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hq₁R).2).2
                    (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hq ▸ hrL)).2).1
                · exact hsq hp
          exact hsep.not_isVertexConnected_three hGB₁_3
        · rw [Finset.not_nonempty_iff_eq_empty] at hL2 hR2
          have hL_eq : L = {p₁} := by rw [← Finset.insert_erase hp₁L, hL2]; rfl
          have hR_eq : R = {q₁} := by rw [← Finset.insert_erase hq₁R, hR2]; rfl
          have hBsub : B ⊆ {w, c, p₁, q₁} := by
            intro t htB
            by_cases htw : t = w
            · simp [htw]
            · let r : V_B₁ := ⟨⟨t, htB⟩, fun heq ↦ htw (congrArg Subtype.val heq)⟩
              rcases hcov_c r with h1 | h2 | h3'
              · rw [hL_eq, Finset.mem_singleton] at h1
                change t = p₁ at h1; simp [h1]
              · rw [hR_eq, Finset.mem_singleton] at h2
                change t = q₁ at h2; simp [h2]
              · change t = c at h3'; simp [h3']
          have hB4_le : B.card ≤ 4 := (Finset.card_le_card hBsub).trans (by
            calc ({w, c, p₁, q₁} : Finset V).card
                ≤ ({c, p₁, q₁} : Finset V).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({p₁, q₁} : Finset V).card + 1 + 1 := by
                  gcongr; exact Finset.card_insert_le _ _
              _ ≤ ({q₁} : Finset V).card + 1 + 1 + 1 := by
                  gcongr; exact Finset.card_insert_le _ _
              _ = 4 := by simp)
          omega
    rcases hopp with ⟨hpL, hqR⟩ | ⟨hqL, hpR⟩
    · exact hkill_c hpL hqR (Or.inl ⟨rfl, rfl⟩)
    · exact hkill_c hqL hpR (Or.inr ⟨rfl, rfl⟩)
  · push Not at hopp
    apply not_one_cut_of_isVertexConnected_two hGB₁_2 (L := liftB L) (R := liftB R) (c := c')
    · obtain ⟨t, ht⟩ := hL_ne
      have htw := (Finset.mem_erase.mp (Finset.mem_inter.mp ht).1).1
      have htB := (Finset.mem_erase.mp (Finset.mem_inter.mp ht).1).2
      exact ⟨⟨⟨t, htB⟩, fun heq ↦ htw (congrArg Subtype.val heq)⟩,
        by simp only [liftB, Finset.mem_filter, Finset.mem_univ, true_and]; exact ht⟩
    · obtain ⟨t, ht⟩ := hR_ne
      have htw := (Finset.mem_erase.mp (Finset.mem_inter.mp ht).1).1
      have htB := (Finset.mem_erase.mp (Finset.mem_inter.mp ht).1).2
      exact ⟨⟨⟨t, htB⟩, fun heq ↦ htw (congrArg Subtype.val heq)⟩,
        by simp only [liftB, Finset.mem_filter, Finset.mem_univ, true_and]; exact ht⟩
    · simp [liftB, c', hcL]
    · simp [liftB, c', hcR]
    · rw [Finset.disjoint_left]; intro r hrL hrR
      simp only [liftB, Finset.mem_filter, Finset.mem_univ, true_and] at hrL hrR
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hrL).2).2
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hrR).2).1
    · ext r; simp only [liftB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, iff_true]
      rcases hcov_c r with h1 | h2 | h3'
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (Subtype.ext (Subtype.ext h3'))
    · intro r hrL s hsR hadj
      simp only [liftB, Finset.mem_filter, Finset.mem_univ, true_and] at hrL hsR
      rcases hedge_LR r s hrL hsR hadj with ⟨hp, hq⟩ | ⟨hq, hp⟩
      · exact hopp.1 (hp ▸ hrL) (hq ▸ hsR)
      · exact hopp.2 (hq ▸ hrL) (hp ▸ hsR)

/-- Helper for `isThreeAdmMAt_of_induce`: rules out the case where both cut vertices `a, b` lie in
`B` and `p₁, q₁` lie strictly on opposite sides (`L` and `R`). -/
private lemma induce_threeConn_both_opp_M {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) {B A B₂ : Finset V} {p₁ q₁ z v w x y a b : V}
    (h₁ : G.IsMPendant B p₁ q₁ z v) (hwB : w ∈ B) (haB : a ∈ B) (hbB : b ∈ B)
    (hAB_union : A ∪ B₂ = ({w} : Finset V)ᶜ) (hAB_inter : A ∩ B₂ = {a, b})
    (hno_cross : ∀ r ∈ A, r ∉ B₂ → ∀ t ∈ B₂, t ∉ A → ¬ (G.addEdge x y).Adj r t)
    (hp₁L : p₁ ∈ B.erase w ∩ (A \ B₂)) (hq₁R : q₁ ∈ B.erase w ∩ (B₂ \ A)) :
    False := by
  let R₁ : Finset V := Bᶜ ∩ (A \ B₂)
  let R₂ : Finset V := Bᶜ ∩ (B₂ \ A)
  have hR₁_ne : R₁.Nonempty := by
    obtain ⟨t, htc, hpt⟩ := h₁.exists_nbr_in_compl_left h3
    have htw : t ≠ w := fun heq ↦ (Finset.mem_compl.mp htc) (heq ▸ hwB)
    have hta : t ≠ a := fun heq ↦ (Finset.mem_compl.mp htc) (heq ▸ haB)
    have htb : t ≠ b := fun heq ↦ (Finset.mem_compl.mp htc) (heq ▸ hbB)
    have htB₂ : t ∉ B₂ := fun htB₂ ↦ by
      have htA : t ∉ A := fun htA ↦ by
        have : t ∈ ({a, b} : Finset V) := hAB_inter ▸ Finset.mem_inter.mpr ⟨htA, htB₂⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> contradiction
      exact hno_cross p₁ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp₁L).2).1
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp₁L).2).2 t htB₂ htA
        ((G.addEdge_adj x y p₁ t).mpr (Or.inl hpt))
    have ht_cw : t ∈ ({w} : Finset V)ᶜ := Finset.mem_compl.mpr (by simp [htw])
    have htA : t ∈ A := (Finset.mem_union.mp (hAB_union.symm ▸ ht_cw)).resolve_right htB₂
    exact ⟨t, Finset.mem_inter.mpr ⟨htc, Finset.mem_sdiff.mpr ⟨htA, htB₂⟩⟩⟩
  have hR₂_ne : R₂.Nonempty := by
    obtain ⟨t, htc, hqt⟩ := h₁.symm.exists_nbr_in_compl_left h3
    have htw : t ≠ w := fun heq ↦ (Finset.mem_compl.mp htc) (heq ▸ hwB)
    have hta : t ≠ a := fun heq ↦ (Finset.mem_compl.mp htc) (heq ▸ haB)
    have htb : t ≠ b := fun heq ↦ (Finset.mem_compl.mp htc) (heq ▸ hbB)
    have htA : t ∉ A := fun htA ↦ by
      have htB₂ : t ∉ B₂ := fun htB₂ ↦ by
        have : t ∈ ({a, b} : Finset V) := hAB_inter ▸ Finset.mem_inter.mpr ⟨htA, htB₂⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> contradiction
      exact hno_cross t htA htB₂ q₁ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hq₁R).2).1
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hq₁R).2).2
        ((G.addEdge_adj x y t q₁).mpr (Or.inl hqt.symm))
    have ht_cw : t ∈ ({w} : Finset V)ᶜ := Finset.mem_compl.mpr (by simp [htw])
    have htB₂ : t ∈ B₂ := (Finset.mem_union.mp (hAB_union.symm ▸ ht_cw)).resolve_left htA
    exact ⟨t, Finset.mem_inter.mpr ⟨htc, Finset.mem_sdiff.mpr ⟨htB₂, htA⟩⟩⟩
  have hdisj_R : Disjoint R₁ R₂ := by
    rw [Finset.disjoint_left]; intro t ht1 ht2
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp ht1).2).2
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp ht2).2).1
  have hcut_one : ∀ {S : Finset V} {c : V}, S.Nonempty → c ∉ S →
      (S = R₁ ∧ c = p₁ ∧ v ∉ R₁) ∨ (S = R₂ ∧ c = q₁ ∧ v ∉ R₂) → False := by
    intro S c hSne hcS hcase
    let Q : Finset V := (S ∪ {c})ᶜ
    have hQne : Q.Nonempty := by
      rcases hcase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · refine ⟨q₁, Finset.mem_compl.mpr (by
          simp only [Finset.mem_union, Finset.mem_singleton, not_or]
          exact ⟨fun h' ↦ (Finset.mem_compl.mp (Finset.mem_inter.mp h').1) h₁.2.2.2.1,
            h₁.2.2.2.2.2.1.symm⟩)⟩
      · refine ⟨p₁, Finset.mem_compl.mpr (by
          simp only [Finset.mem_union, Finset.mem_singleton, not_or]
          exact ⟨fun h' ↦ (Finset.mem_compl.mp (Finset.mem_inter.mp h').1) h₁.2.2.1,
            h₁.2.2.2.2.2.1⟩)⟩
    have h2 : G.IsVertexConnected 2 := by
      rw [SimpleGraph.isVertexConnected_iff] at h3 ⊢
      exact ⟨le_trans (by decide : (2 + 1 : ENat) ≤ 3 + 1) h3.1,
        fun _ hT ↦ h3.2 (lt_trans hT (by decide : (2 : ENat) < 3))⟩
    apply not_one_cut_of_isVertexConnected_two h2 hSne hQne hcS (by simp [Q])
    · rw [Finset.disjoint_right]; intro t htQ htS
      exact (Finset.mem_compl.mp htQ) (Finset.mem_union_left _ htS)
    · ext t
      simp only [Q, Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]; tauto
    · intro r hr t ht hadj
      have htc : t ≠ c := fun heq ↦
        (Finset.mem_compl.mp ht) (Finset.mem_union_right _ (by simp [heq]))
      have htS : t ∉ S := fun h' ↦ (Finset.mem_compl.mp ht) (Finset.mem_union_left _ h')
      rcases hcase with ⟨hSR, hcp, hvR₁⟩ | ⟨hSR, hcq, hvR₂⟩
      · subst hSR; subst hcp
        have hrc : r ∈ Bᶜ := (Finset.mem_inter.mp hr).1
        have hrA : r ∈ A := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hr).2).1
        have hrB₂ : r ∉ B₂ := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hr).2).2
        by_cases htB : t ∈ B
        · by_cases htq : t = q₁
          · exact hno_cross r hrA hrB₂ t
              (htq ▸ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hq₁R).2).1)
              (htq ▸ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hq₁R).2).2)
              ((G.addEdge_adj x y r t).mpr (Or.inl hadj))
          · have ht_sd : t ∈ B \ {c, q₁} := Finset.mem_sdiff.mpr ⟨htB, by simp [htc, htq]⟩
            exact hvR₁ ((h₁.eq_zv_of_adj ht_sd hrc hadj.symm).2 ▸ hr)
        · have htw : t ≠ w := fun heq ↦ htB (heq ▸ hwB)
          have ht_c : t ∈ Bᶜ := Finset.mem_compl.mpr htB
          have ht_cw : t ∈ ({w} : Finset V)ᶜ := Finset.mem_compl.mpr (by simp [htw])
          have htB₂ : t ∈ B₂ := by
            by_contra htB₂'
            have htA : t ∈ A := (Finset.mem_union.mp (hAB_union.symm ▸ ht_cw)).resolve_right htB₂'
            exact htS (Finset.mem_inter.mpr ⟨ht_c, Finset.mem_sdiff.mpr ⟨htA, htB₂'⟩⟩)
          have htA : t ∉ A := fun htA ↦ by
            have : t ∈ ({a, b} : Finset V) := hAB_inter ▸ Finset.mem_inter.mpr ⟨htA, htB₂⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> contradiction
          exact hno_cross r hrA hrB₂ t htB₂ htA ((G.addEdge_adj x y r t).mpr (Or.inl hadj))
      · subst hSR; subst hcq
        have hrc : r ∈ Bᶜ := (Finset.mem_inter.mp hr).1
        have hrB₂ : r ∈ B₂ := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hr).2).1
        have hrA : r ∉ A := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hr).2).2
        by_cases htB : t ∈ B
        · by_cases htp : t = p₁
          · exact hno_cross t
              (htp ▸ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp₁L).2).1)
              (htp ▸ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp₁L).2).2)
              r hrB₂ hrA ((G.addEdge_adj x y t r).mpr (Or.inl hadj.symm))
          · have ht_sd : t ∈ B \ {p₁, c} := Finset.mem_sdiff.mpr ⟨htB, by simp [htp, htc]⟩
            exact hvR₂ ((h₁.eq_zv_of_adj ht_sd hrc hadj.symm).2 ▸ hr)
        · have htw : t ≠ w := fun heq ↦ htB (heq ▸ hwB)
          have ht_c : t ∈ Bᶜ := Finset.mem_compl.mpr htB
          have ht_cw : t ∈ ({w} : Finset V)ᶜ := Finset.mem_compl.mpr (by simp [htw])
          have htA : t ∈ A := by
            by_contra htA'
            have htB₂ : t ∈ B₂ := (Finset.mem_union.mp (hAB_union.symm ▸ ht_cw)).resolve_left htA'
            exact htS (Finset.mem_inter.mpr ⟨ht_c, Finset.mem_sdiff.mpr ⟨htB₂, htA'⟩⟩)
          have htB₂ : t ∉ B₂ := fun htB₂ ↦ by
            have : t ∈ ({a, b} : Finset V) := hAB_inter ▸ Finset.mem_inter.mpr ⟨htA, htB₂⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> contradiction
          exact hno_cross t htA htB₂ r hrB₂ hrA
            ((G.addEdge_adj x y t r).mpr (Or.inl hadj.symm))
  by_cases hv1 : v ∈ R₁
  · exact hcut_one hR₂_ne (fun h' ↦ (Finset.mem_compl.mp (Finset.mem_inter.mp h').1) h₁.2.2.2.1)
      (Or.inr ⟨rfl, rfl, Finset.disjoint_left.mp hdisj_R hv1⟩)
  · exact hcut_one hR₁_ne (fun h' ↦ (Finset.mem_compl.mp (Finset.mem_inter.mp h').1) h₁.2.2.1)
      (Or.inl ⟨rfl, rfl, hv1⟩)

/-- Cleavage transfer when `|B| ≥ 5`: every vertex `w ∈ B \ {p, q, z}` that is $3$-$M$-admissible
in `(G + pq)[B]` at `(x, y)` is $3$-$M$-admissible in `G` at `(x, y)`, assuming
`(shrinkGraph G B p q z).IsMConnected`. -/
theorem IsMPendant.isThreeAdmMAt_of_induce {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3)
    {B : Finset V} {p q z v w x y : V} (h : G.IsMPendant B p q z v)
    (hGtM : (shrinkGraph G B p q z).IsMConnected)
    (hB5 : 5 ≤ B.card) (hwB : w ∈ B) (hwp : w ≠ p) (hwq : w ≠ q) (hwz : w ≠ z)
    (hxB : x ∈ B) (hyB : y ∈ B)
    (hadm : ((G.addEdge p q).induce (B : Set V)).IsThreeAdmMAt ⟨w, hwB⟩ ⟨x, hxB⟩ ⟨y, hyB⟩) :
    G.IsThreeAdmMAt w x y := by
  classical
  have hmadm := isMAdmAt_of_induce h hGtM hwB hwp hwq hwz hxB hyB hadm.1
  refine ⟨hmadm, ?_⟩
  by_contra hnot3
  obtain ⟨A, B₂, a, b, u, hAB_union, hAB_inter, hab, _, _, hwA, _, hxA, hyA, hxy_notB,
    hwu, huB₂, huA, _, hno_cross, _, _, _, _⟩ :=
    extract_twoSep_of_oneReduce_M h3 hmadm hnot3
  let GB₁ := ((G.addEdge p q).induce (B : Set V)).oneReduce ⟨w, hwB⟩ ⟨x, hxB⟩ ⟨y, hyB⟩
  have hGB₁_3 : GB₁.IsVertexConnected 3 := hadm.2
  have hGB₁_M : GB₁.IsMConnected := hadm.1.2.2.2.2.2
  have hGB₁_2 : GB₁.IsVertexConnected 2 := hGB₁_M.isVertexConnected_two
  have huB : u ∈ B := by
    by_contra huB'
    have hw_sdiff : w ∈ B \ {p, q} := Finset.mem_sdiff.mpr ⟨hwB, by simp [hwp, hwq]⟩
    exact hwz (h.eq_zv_of_adj hw_sdiff (Finset.mem_compl.mpr huB') hwu).1
  let Bw : Finset V := B.erase w
  let L : Finset V := Bw ∩ (A \ B₂)
  let R : Finset V := Bw ∩ (B₂ \ A)
  have hL_ne : L.Nonempty := by
    by_cases hxB₂ : x ∈ B₂
    · have hyB₂ : y ∉ B₂ := fun hyB₂ ↦ hxy_notB ⟨hxB₂, hyB₂⟩
      exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hmadm.2.2.1.ne', hyB⟩,
        Finset.mem_sdiff.mpr ⟨hyA, hyB₂⟩⟩⟩
    · exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hmadm.2.1.ne', hxB⟩,
        Finset.mem_sdiff.mpr ⟨hxA, hxB₂⟩⟩⟩
  have hR_ne : R.Nonempty :=
    ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hwu.ne', huB⟩,
      Finset.mem_sdiff.mpr ⟨huB₂, huA⟩⟩⟩
  let V_B₁ := {r : ↥(B : Set V) // r ≠ ⟨w, hwB⟩}
  have hedge_LR : ∀ r s : V_B₁, r.1.1 ∈ L → s.1.1 ∈ R → GB₁.Adj r s →
      (r.1.1 = p ∧ s.1.1 = q) ∨ (r.1.1 = q ∧ s.1.1 = p) := by
    intro r s hrL hsR hadj
    have hrA : r.1.1 ∈ A := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hrL).2).1
    have hrB₂ : r.1.1 ∉ B₂ := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hrL).2).2
    have hsB₂ : s.1.1 ∈ B₂ := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hsR).2).1
    have hsA : s.1.1 ∉ A := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hsR).2).2
    simp only [GB₁, oneReduce_adj, SimpleGraph.induce_adj, addEdge_adj, Sym2.eq_iff] at hadj
    rcases hadj with (hG' | ⟨_, hpq'⟩) | ⟨hne, hxy'⟩
    · exact (hno_cross r.1.1 hrA hrB₂ s.1.1 hsB₂ hsA
        ((G.addEdge_adj x y r.1.1 s.1.1).mpr (Or.inl hG'))).elim
    · exact hpq'
    · exfalso
      have hne' : r.1.1 ≠ s.1.1 := fun heq ↦ hne (Subtype.ext heq)
      rcases hxy' with ⟨hrx, hsy⟩ | ⟨hry, hsx⟩
      · exact hno_cross r.1.1 hrA hrB₂ s.1.1 hsB₂ hsA
          ((G.addEdge_adj x y r.1.1 s.1.1).mpr
            (Or.inr ⟨hne', Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val hrx,
              congrArg Subtype.val hsy⟩)⟩))
      · exact hno_cross r.1.1 hrA hrB₂ s.1.1 hsB₂ hsA
          ((G.addEdge_adj x y r.1.1 s.1.1).mpr
            (Or.inr ⟨hne', Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val hry,
              congrArg Subtype.val hsx⟩)⟩))
  let liftB : Finset V → Finset V_B₁ := fun S ↦ Finset.univ.filter fun r ↦ r.1.1 ∈ S
  have hlift_card : ∀ S ⊆ Bw, (liftB S).card = S.card := by
    intro S hS
    let f : V_B₁ ↪ V := ⟨fun r ↦ r.1.1, fun _ _ heq ↦ Subtype.ext (Subtype.ext heq)⟩
    have hmap : (liftB S).map f = S := by
      ext t; simp only [liftB, f, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, hr, rfl⟩; exact hr
      · intro ht
        obtain ⟨htw, htB⟩ := Finset.mem_erase.mp (hS ht)
        exact ⟨⟨⟨t, htB⟩, fun heq ↦ htw (congrArg Subtype.val heq)⟩, ht, rfl⟩
    rw [← Finset.card_map f, hmap]
  have hBw_cov : ∀ r : V_B₁, r.1.1 ∈ L ∨ r.1.1 ∈ R ∨ r.1.1 = a ∨ r.1.1 = b := by
    intro r
    have hrw : r.1.1 ≠ w := fun heq ↦ r.2 (Subtype.ext heq)
    have hrBw : r.1.1 ∈ Bw := Finset.mem_erase.mpr ⟨hrw, Finset.mem_coe.mp r.1.2⟩
    have hrc : r.1.1 ∈ ({w} : Finset V)ᶜ := Finset.mem_compl.mpr (by simp [hrw])
    by_cases hrA : r.1.1 ∈ A
    · by_cases hrB₂ : r.1.1 ∈ B₂
      · have hab' : r.1.1 ∈ ({a, b} : Finset V) := hAB_inter ▸ Finset.mem_inter.mpr ⟨hrA, hrB₂⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hab'
        exact Or.inr (Or.inr hab')
      · exact Or.inl (Finset.mem_inter.mpr ⟨hrBw, Finset.mem_sdiff.mpr ⟨hrA, hrB₂⟩⟩)
    · have hrB₂ : r.1.1 ∈ B₂ := (Finset.mem_union.mp (hAB_union.symm ▸ hrc)).resolve_left hrA
      exact Or.inr (Or.inl (Finset.mem_inter.mpr ⟨hrBw, Finset.mem_sdiff.mpr ⟨hrB₂, hrA⟩⟩))
  by_cases haB : a ∈ B <;> by_cases hbB : b ∈ B
  · by_cases hopp : (p ∈ L ∧ q ∈ R) ∨ (q ∈ L ∧ p ∈ R)
    · rcases hopp with ⟨hpL, hqR⟩ | ⟨hqL, hpR⟩
      · exact induce_threeConn_both_opp_M h3 h hwB haB hbB hAB_union hAB_inter hno_cross hpL hqR
      · exact induce_threeConn_both_opp_M h3 h.symm hwB haB hbB hAB_union hAB_inter hno_cross
          hqL hpR
    · push Not at hopp
      have haAB : a ∈ A ∩ B₂ := hAB_inter.symm ▸ Finset.mem_insert_self a {b}
      have hbAB : b ∈ A ∩ B₂ :=
        hAB_inter.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      have haw : a ≠ w := fun heq ↦ hwA (heq ▸ (Finset.mem_inter.mp haAB).1)
      have hbw : b ≠ w := fun heq ↦ hwA (heq ▸ (Finset.mem_inter.mp hbAB).1)
      let a' : V_B₁ := ⟨⟨a, haB⟩, fun heq ↦ haw (congrArg Subtype.val heq)⟩
      let b' : V_B₁ := ⟨⟨b, hbB⟩, fun heq ↦ hbw (congrArg Subtype.val heq)⟩
      let A' : Finset V_B₁ := liftB (L ∪ {a, b})
      let B' : Finset V_B₁ := liftB (R ∪ {a, b})
      have hA_sub : L ∪ {a, b} ⊆ Bw := by
        intro t ht; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with hL' | rfl | rfl
        · exact (Finset.mem_inter.mp hL').1
        · exact Finset.mem_erase.mpr ⟨haw, haB⟩
        · exact Finset.mem_erase.mpr ⟨hbw, hbB⟩
      have hB_sub : R ∪ {a, b} ⊆ Bw := by
        intro t ht; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with hR' | rfl | rfl
        · exact (Finset.mem_inter.mp hR').1
        · exact Finset.mem_erase.mpr ⟨haw, haB⟩
        · exact Finset.mem_erase.mpr ⟨hbw, hbB⟩
      have haL : a ∉ L := fun h' ↦
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h').2).2 (Finset.mem_inter.mp haAB).2
      have hbL : b ∉ L := fun h' ↦
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h').2).2 (Finset.mem_inter.mp hbAB).2
      have haR : a ∉ R := fun h' ↦
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h').2).2 (Finset.mem_inter.mp haAB).1
      have hbR : b ∉ R := fun h' ↦
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h').2).2 (Finset.mem_inter.mp hbAB).1
      have hsepB₁ : IsTwoSep GB₁ A' B' a' b' := by
        refine ⟨?_, ?_, fun heq ↦ hab (congrArg (fun r : V_B₁ ↦ r.1.1) heq), ?_, ?_, ?_⟩
        · ext r; simp only [A', B', liftB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_insert, Finset.mem_singleton, iff_true]
          rcases hBw_cov r with h1 | h2 | h3' | h4
          · exact Or.inl (Or.inl h1)
          · exact Or.inr (Or.inl h2)
          · exact Or.inl (Or.inr (Or.inl h3'))
          · exact Or.inl (Or.inr (Or.inr h4))
        · ext r; simp only [A', B', liftB, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hr1, hr2⟩
            rcases hr1 with h1 | (h1 | h1)
            · rcases hr2 with h2 | (h2 | h2)
              · exact ((Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2
                  (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).1).elim
              · exact Or.inl (Subtype.ext (Subtype.ext h2))
              · exact Or.inr (Subtype.ext (Subtype.ext h2))
            · exact Or.inl (Subtype.ext (Subtype.ext h1))
            · exact Or.inr (Subtype.ext (Subtype.ext h1))
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
            · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩
        · rw [hlift_card _ hA_sub, Finset.card_union_of_disjoint (by
            rw [Finset.disjoint_right]; intro t ht
            rcases Finset.mem_insert.mp ht with rfl | ht'
            · exact haL
            · rw [Finset.mem_singleton.mp ht']; exact hbL), Finset.card_pair hab]
          have := hL_ne.card_pos; omega
        · rw [hlift_card _ hB_sub, Finset.card_union_of_disjoint (by
            rw [Finset.disjoint_right]; intro t ht
            rcases Finset.mem_insert.mp ht with rfl | ht'
            · exact haR
            · rw [Finset.mem_singleton.mp ht']; exact hbR), Finset.card_pair hab]
          have := hR_ne.card_pos; omega
        · intro r hrA' hrB' s hsB' hsA' hadj
          have hrL : r.1.1 ∈ L := by
            simp only [A', B', liftB, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hrA' hrB'
            rcases hrA' with h1 | h2
            · exact h1
            · exact (hrB' (Or.inr h2)).elim
          have hsR : s.1.1 ∈ R := by
            simp only [A', B', liftB, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hsB' hsA'
            rcases hsB' with h1 | h2
            · exact h1
            · exact (hsA' (Or.inr h2)).elim
          rcases hedge_LR r s hrL hsR hadj with ⟨hp, hq⟩ | ⟨hq, hp⟩
          · exact hopp.1 (hp ▸ hrL) (hq ▸ hsR)
          · exact hopp.2 (hq ▸ hrL) (hp ▸ hsR)
      exact hsepB₁.not_isVertexConnected_three hGB₁_3
  · exact induce_threeConn_one_in_B_M hB5 hwB hxB hyB hwA haB
      (hAB_inter.symm ▸ Finset.mem_insert_self a {b}) hGB₁_3 hGB₁_2 hL_ne hR_ne hedge_LR fun r ↦ by
        rcases hBw_cov r with h1 | h2 | h3' | h4
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3')
        · exact (hbB (h4 ▸ Finset.mem_coe.mp r.1.2)).elim
  · exact induce_threeConn_one_in_B_M hB5 hwB hxB hyB hwA hbB
      (hAB_inter.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) hGB₁_3 hGB₁_2
      hL_ne hR_ne hedge_LR fun r ↦ by
        rcases hBw_cov r with h1 | h2 | h3' | h4
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact (haB (h3' ▸ Finset.mem_coe.mp r.1.2)).elim
        · exact Or.inr (Or.inr h4)
  · have hcov_0 : ∀ r : V_B₁, r.1.1 ∈ L ∨ r.1.1 ∈ R := fun r ↦ by
      rcases hBw_cov r with h1 | h2 | h3' | h4
      · exact Or.inl h1
      · exact Or.inr h2
      · exact (haB (h3' ▸ Finset.mem_coe.mp r.1.2)).elim
      · exact (hbB (h4 ▸ Finset.mem_coe.mp r.1.2)).elim
    by_cases hopp : (p ∈ L ∧ q ∈ R) ∨ (q ∈ L ∧ p ∈ R)
    · have hkill_0 : ∀ {p₁ q₁ : V}, p₁ ∈ L → q₁ ∈ R →
          (p₁ = p ∧ q₁ = q) ∨ (p₁ = q ∧ q₁ = p) → False := by
        intro p₁ q₁ hp₁L hq₁R hpq₁
        have hp₁w : p₁ ≠ w := (Finset.mem_erase.mp (Finset.mem_inter.mp hp₁L).1).1
        have hp₁B : p₁ ∈ B := (Finset.mem_erase.mp (Finset.mem_inter.mp hp₁L).1).2
        let p₁' : V_B₁ := ⟨⟨p₁, hp₁B⟩, fun heq ↦ hp₁w (congrArg Subtype.val heq)⟩
        by_cases hL2 : (L.erase p₁).Nonempty
        · apply not_one_cut_of_isVertexConnected_two hGB₁_2
            (L := liftB (L.erase p₁)) (R := liftB R) (c := p₁')
          · obtain ⟨t, ht⟩ := hL2
            have htL := Finset.mem_of_mem_erase ht
            have htw := (Finset.mem_erase.mp (Finset.mem_inter.mp htL).1).1
            have htB := (Finset.mem_erase.mp (Finset.mem_inter.mp htL).1).2
            exact ⟨⟨⟨t, htB⟩, fun heq ↦ htw (congrArg Subtype.val heq)⟩,
              by simp only [liftB, Finset.mem_filter, Finset.mem_univ, true_and]; exact ht⟩
          · obtain ⟨t, ht⟩ := hR_ne
            have htw := (Finset.mem_erase.mp (Finset.mem_inter.mp ht).1).1
            have htB := (Finset.mem_erase.mp (Finset.mem_inter.mp ht).1).2
            exact ⟨⟨⟨t, htB⟩, fun heq ↦ htw (congrArg Subtype.val heq)⟩, by simp [liftB, ht]⟩
          · simp [liftB, p₁']
          · simp only [liftB, p₁', Finset.mem_filter, Finset.mem_univ, true_and]
            exact fun h' ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp₁L).2).2
              (Finset.mem_sdiff.mp (Finset.mem_inter.mp h').2).1
          · rw [Finset.disjoint_left]; intro r hrL hrR
            simp only [liftB, Finset.mem_filter, Finset.mem_univ, true_and] at hrL hrR
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_of_mem_erase hrL)).2).2
              (Finset.mem_sdiff.mp (Finset.mem_inter.mp hrR).2).1
          · ext r; simp only [liftB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_erase, Finset.mem_singleton, iff_true]
            rcases hcov_0 r with h1 | h2
            · by_cases hrp : r.1.1 = p₁
              · exact Or.inr (Subtype.ext (Subtype.ext hrp))
              · exact Or.inl (Or.inl ⟨hrp, h1⟩)
            · exact Or.inl (Or.inr h2)
          · intro r hrL s hsR hadj
            simp only [liftB, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase] at hrL hsR
            rcases hedge_LR r s hrL.2 hsR hadj with ⟨hp, hq⟩ | ⟨hq, hp⟩
            · rcases hpq₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hrL.1 hp
              · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp₁L).2).2
                  (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hq ▸ hsR)).2).1
            · rcases hpq₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hq₁R).2).2
                  (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hq ▸ hrL.2)).2).1
              · exact hrL.1 hq
        · rw [Finset.not_nonempty_iff_eq_empty] at hL2
          have hL_eq : L = {p₁} := by rw [← Finset.insert_erase hp₁L, hL2]; rfl
          have hq₁w : q₁ ≠ w := (Finset.mem_erase.mp (Finset.mem_inter.mp hq₁R).1).1
          have hq₁B : q₁ ∈ B := (Finset.mem_erase.mp (Finset.mem_inter.mp hq₁R).1).2
          let q₁' : V_B₁ := ⟨⟨q₁, hq₁B⟩, fun heq ↦ hq₁w (congrArg Subtype.val heq)⟩
          have hsub_n : GB₁.neighborFinset p₁' ⊆ {q₁'} := by
            intro s hs
            have hadj := (GB₁.mem_neighborFinset p₁' s).mp hs
            rcases hcov_0 s with hsL | hsR
            · rw [hL_eq, Finset.mem_singleton] at hsL
              exact (hadj.ne (Subtype.ext (Subtype.ext hsL.symm))).elim
            · rcases hedge_LR p₁' s hp₁L hsR hadj with ⟨hp, hq⟩ | ⟨hq, hp⟩
              · rcases hpq₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Finset.mem_singleton.mpr (Subtype.ext (Subtype.ext hq))
                · exact ((Finset.mem_sdiff.mp (Finset.mem_inter.mp hp₁L).2).2
                    (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hq ▸ hsR)).2).1).elim
              · rcases hpq₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · change p₁ = q₁ at hq
                  exact ((Finset.mem_sdiff.mp (Finset.mem_inter.mp hq₁R).2).2
                    (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hq ▸ hp₁L)).2).1).elim
                · exact Finset.mem_singleton.mpr (Subtype.ext (Subtype.ext hp))
          have hdeg3 := hGB₁_M.three_le_degree p₁'
          have hle1 : GB₁.degree p₁' ≤ 1 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact (Finset.card_le_card hsub_n).trans (by simp)
          omega
      rcases hopp with ⟨hpL, hqR⟩ | ⟨hqL, hpR⟩
      · exact hkill_0 hpL hqR (Or.inl ⟨rfl, rfl⟩)
      · exact hkill_0 hqL hpR (Or.inr ⟨rfl, rfl⟩)
    · push Not at hopp
      apply not_zero_cut_of_isVertexConnected_two hGB₁_2 (L := liftB L) (R := liftB R)
      · obtain ⟨t, ht⟩ := hL_ne
        have htw := (Finset.mem_erase.mp (Finset.mem_inter.mp ht).1).1
        have htB := (Finset.mem_erase.mp (Finset.mem_inter.mp ht).1).2
        exact ⟨⟨⟨t, htB⟩, fun heq ↦ htw (congrArg Subtype.val heq)⟩, by simp [liftB, ht]⟩
      · obtain ⟨t, ht⟩ := hR_ne
        have htw := (Finset.mem_erase.mp (Finset.mem_inter.mp ht).1).1
        have htB := (Finset.mem_erase.mp (Finset.mem_inter.mp ht).1).2
        exact ⟨⟨⟨t, htB⟩, fun heq ↦ htw (congrArg Subtype.val heq)⟩, by simp [liftB, ht]⟩
      · rw [Finset.disjoint_left]; intro r hrL hrR
        simp only [liftB, Finset.mem_filter, Finset.mem_univ, true_and] at hrL hrR
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hrL).2).2
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hrR).2).1
      · ext r; simp only [liftB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact hcov_0 r
      · intro r hrL s hsR hadj
        simp only [liftB, Finset.mem_filter, Finset.mem_univ, true_and] at hrL hsR
        rcases hedge_LR r s hrL hsR hadj with ⟨hp, hq⟩ | ⟨hq, hp⟩
        · exact hopp.1 (hp ▸ hrL) (hq ▸ hsR)
        · exact hopp.2 (hq ▸ hrL) (hp ▸ hsR)

/-- Corollary of cleavage transfer: if `|B| ≥ 5`, `(shrinkGraph G B p q z).IsMConnected`, and
`w ∈ B \ {p, q, z}` is $3$-$M$-admissible in `(G + pq)[B]`, then `w` is $3$-$M$-admissible
in `G`. -/
theorem IsMPendant.isThreeAdmM_of_induce {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3)
    {B : Finset V} {p q z v w : V} (h : G.IsMPendant B p q z v)
    (hGtM : (shrinkGraph G B p q z).IsMConnected)
    (hB5 : 5 ≤ B.card) (hwB : w ∈ B) (hwp : w ≠ p) (hwq : w ≠ q) (hwz : w ≠ z)
    (hadm : ((G.addEdge p q).induce (B : Set V)).IsThreeAdmM ⟨w, hwB⟩) :
    G.IsThreeAdmM w := by
  obtain ⟨x', y', hxy⟩ := hadm
  exact ⟨x'.1, y'.1, h.isThreeAdmMAt_of_induce h3 hGtM hB5 hwB hwp hwq hwz x'.2 y'.2 hxy⟩

end MCleavageTransfer

end SimpleGraph
