module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.CircuitPendant

/-!
# Transfer of $3$-Admissibility Across $1$-Pendant Cleavages

This module proves Berg–Jordán's cleavage transfer theorem for a $1$-pendant `(B, p, q, z, v)` of
a $3$-connected planar circuit `G`:

- When `|B| = 4`, the unique vertex `w ∈ B \ {p, q, z}` satisfies `G.IsThreeAdmAt w p q`.
- When `|B| ≥ 5`, every `w ∈ B \ {p, q, z}` that is $3$-admissible in `(G + pq)[B]` is
  $3$-admissible in `G`.

It also exposes `extract_twoSep_of_oneReduce` and connectivity cut helpers reused by
triangle-shrinking transfer.
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.FrameworkGlobalRigidity (IsTwoSep)

variable {V W : Type*}

/-! ### 1. Auxiliary $1$-Cut, Neighbor, and $2$-Separation Extraction Helpers -/

section Helpers

/-- A $2$-connected graph cannot be separated by a single vertex `c` into nonempty parts `L` and
`R` with no edges between them. -/
theorem not_one_cut_of_isVertexConnected_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h2 : G.IsVertexConnected 2) {L R : Finset V} {c : V}
    (hL : L.Nonempty) (hR : R.Nonempty) (hcL : c ∉ L) (hcR : c ∉ R)
    (hdisj : Disjoint L R) (hcov : L ∪ R ∪ {c} = Finset.univ)
    (hno : ∀ a ∈ L, ∀ b ∈ R, ¬ G.Adj a b) : False := by
  rw [SimpleGraph.isVertexConnected_iff] at h2
  have hs_lt : (({c} : Set V)).encard < 2 := by
    rw [Set.encard_singleton]; exact_mod_cast (by omega : 1 < 2)
  have hpre := h2.2 hs_lt
  obtain ⟨a, ha⟩ := hL
  obtain ⟨b, hb⟩ := hR
  have ha' : a ∈ ({c} : Set V)ᶜ := fun h ↦ hcL (Set.mem_singleton_iff.mp h ▸ ha)
  have hb' : b ∈ ({c} : Set V)ᶜ := fun h ↦ hcR (Set.mem_singleton_iff.mp h ▸ hb)
  obtain ⟨w⟩ := hpre ⟨a, ha'⟩ ⟨b, hb'⟩
  have hstay : ∀ {u v : ↥({c} : Set V)ᶜ},
      (G.induce ({c} : Set V)ᶜ).Walk u v → u.1 ∈ L → v.1 ∈ L := by
    intro u v walk
    induction walk with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hxL
      apply ih
      by_contra hyL
      have hy_mem : y.1 ∈ L ∪ R ∪ {c} := hcov.symm ▸ Finset.mem_univ y.1
      simp only [Finset.mem_union, Finset.mem_singleton] at hy_mem
      rcases hy_mem with (h1 | h2') | h3
      · exact hyL h1
      · exact hno x.1 hxL y.1 h2' hxy
      · exact y.2 (Set.mem_singleton_iff.mpr h3)
  exact Finset.disjoint_left.mp hdisj (hstay w ha) hb

/-- A connected graph cannot be partitioned into two nonempty parts with no crossing edges. -/
theorem not_zero_cut_of_isVertexConnected_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h2 : G.IsVertexConnected 2) {L R : Finset V}
    (hL : L.Nonempty) (hR : R.Nonempty) (hdisj : Disjoint L R)
    (hcov : L ∪ R = Finset.univ) (hno : ∀ a ∈ L, ∀ b ∈ R, ¬ G.Adj a b) : False := by
  rw [SimpleGraph.isVertexConnected_iff] at h2
  have hs_lt : ((∅ : Set V)).encard < 2 := by simp
  have hpre := h2.2 hs_lt
  obtain ⟨a, ha⟩ := hL
  obtain ⟨b, hb⟩ := hR
  obtain ⟨w⟩ := hpre ⟨a, by simp⟩ ⟨b, by simp⟩
  have hstay : ∀ {u v : ↥(∅ : Set V)ᶜ},
      (G.induce (∅ : Set V)ᶜ).Walk u v → u.1 ∈ L → v.1 ∈ L := by
    intro u v walk
    induction walk with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hxL
      apply ih
      by_contra hyL
      rcases Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ y.1) with h1 | h2'
      · exact hyL h1
      · exact hno x.1 hxL y.1 h2' hxy
  exact Finset.disjoint_left.mp hdisj (hstay w ha) hb

/-- In a $1$-pendant `(B, p, q, z, v)` of a planar circuit `G`, `p` has at least one neighbor in
`Bᶜ`. -/
theorem IsOnePendant.exists_nbr_in_compl_left [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsPlanarCircuit)
    {B : Finset V} {p q z v : V} (h : G.IsOnePendant B p q z v) :
    ∃ u ∈ Bᶜ, G.Adj p u := by
  classical
  have hGt := h.shrinkGraph_isPlanarCircuit hG
  have hpS : p ∈ shrinkSet B p q z := Finset.mem_union_right _ (by simp)
  let p' : ↥((shrinkSet B p q z : Finset V) : Set V) := ⟨p, hpS⟩
  have hdeg3 : 3 ≤ (shrinkGraph G B p q z).degree p' := hGt.three_le_degree p'
  by_contra hnone
  push Not at hnone
  have hqS : q ∈ shrinkSet B p q z := Finset.mem_union_right _ (by simp)
  have hzS : z ∈ shrinkSet B p q z := Finset.mem_union_right _ (by simp)
  let q' : ↥((shrinkSet B p q z : Finset V) : Set V) := ⟨q, hqS⟩
  let z' : ↥((shrinkSet B p q z : Finset V) : Set V) := ⟨z, hzS⟩
  have hsub : (shrinkGraph G B p q z).neighborFinset p' ⊆ {q', z'} := by
    intro u hu
    have hadj : (shrinkGraph G B p q z).Adj p' u := (SimpleGraph.mem_neighborFinset _ _ _).mp hu
    rcases Finset.mem_union.mp (Finset.mem_coe.mp u.2) with huc | hutri
    · have hGpu : G.Adj p u.1 :=
        ((shrinkGraph_adj_of_mem_compl h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 huc).mp hadj.symm).symm
      exact (hnone u.1 huc hGpu).elim
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hutri
      rcases hutri with h1 | h1 | h1
      · exact (hadj.ne (Subtype.ext h1.symm)).elim
      · have heq : u = q' := Subtype.ext h1; simp [heq]
      · have heq : u = z' := Subtype.ext h1; simp [heq]
  have hle : (shrinkGraph G B p q z).degree p' ≤ 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  omega

/-- Extract a $2$-separation `(A, B₂, a, b)` of `{w}ᶜ` when `G.oneReduce w x y` is not
$3$-connected, with `x, y ∈ A` and the third neighbor `u` of `w` in `B₂ \ A`. -/
theorem extract_twoSep_of_oneReduce [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsPlanarCircuit)
    (h3 : G.IsVertexConnected 3) {w x y : V} (hadm : G.IsCircuitAdmAt w x y)
    (hnot3 : ¬ (G.oneReduce w x y).IsVertexConnected 3) :
    ∃ A B₂ : Finset V, ∃ a b u : V,
      A ∪ B₂ = ({w} : Finset V)ᶜ ∧ A ∩ B₂ = {a, b} ∧ a ≠ b ∧
      4 ≤ A.card ∧ 4 ≤ B₂.card ∧ w ∉ A ∧ w ∉ B₂ ∧
      x ∈ A ∧ y ∈ A ∧ ¬ (x ∈ B₂ ∧ y ∈ B₂) ∧ ¬ G.Adj a b ∧
      G.Adj w u ∧ u ∈ B₂ ∧ u ∉ A ∧ G.neighborFinset w = {x, y, u} ∧
      G.IsCritical B₂ ∧
      (∀ r ∈ A, r ∉ B₂ → ∀ t ∈ B₂, t ∉ A → ¬ (G.addEdge x y).Adj r t) ∧
      2 ≤ ((A \ B₂).filter fun t ↦ G.Adj a t ∨ (a ≠ t ∧ s(a, t) = s(x, y))).card ∧
      2 ≤ ((A \ B₂).filter fun t ↦ G.Adj b t ∨ (b ≠ t ∧ s(b, t) = s(x, y))).card ∧
      2 ≤ (G.neighborFinset a ∩ (B₂ \ A)).card ∧
      2 ≤ (G.neighborFinset b ∩ (B₂ \ A)).card := by
  classical
  obtain ⟨hdeg, hwx, hwy, hxy, hnadj_xy, hG₁⟩ := hadm
  rw [natCard_neighborSet_eq_degree] at hdeg
  have h5 : 5 ≤ Fintype.card V := hG.five_le_card_of_not_adj hxy hnadj_xy
  have hcard' : Fintype.card {t : V // t ≠ w} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  obtain ⟨A₀', B₀', a₀', b₀', hsep₀⟩ :=
    exists_isTwoSep_of_not_isVertexConnected_three (by omega) hG₁.isVertexConnected_two hnot3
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
  have ⟨hnadj_ab', hA4', hB4', _, hBcrit', _, _⟩ := hG₁.cleave_twoSep hsep
  have hxy_notB' : ¬ (x' ∈ B₂' ∧ y' ∈ B₂') := by
    rintro ⟨hxB', hyB'⟩
    have hx_ab : x' ∈ ({a', b'} : Finset _) := hsep.2.1 ▸ Finset.mem_inter.mpr ⟨hxA', hxB'⟩
    have hy_ab : y' ∈ ({a', b'} : Finset _) := hsep.2.1 ▸ Finset.mem_inter.mpr ⟨hyA', hyB'⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx_ab hy_ab
    rcases hx_ab with h1 | h1 <;> rcases hy_ab with h2 | h2
    · exact hxy_adj.ne (h1.trans h2.symm)
    · exact hnadj_ab' (h1 ▸ h2 ▸ hxy_adj)
    · exact hnadj_ab' (h1 ▸ h2 ▸ hxy_adj).symm
    · exact hxy_adj.ne (h1.trans h2.symm)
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
  have hxy_notB : ¬ (x ∈ B₂ ∧ y ∈ B₂) := by
    rintro ⟨hxB, hyB⟩
    obtain ⟨r, hr, hrx⟩ := Finset.mem_map.mp hxB
    obtain ⟨s, hs, hsy⟩ := Finset.mem_map.mp hyB
    exact hxy_notB' ⟨(Subtype.ext hrx : r = x') ▸ hr, (Subtype.ext hsy : s = y') ▸ hs⟩
  have hnadj_ab : ¬ G.Adj a b := fun hadj ↦
    hnadj_ab' ((G.oneReduce_adj w x y a' b').mpr (Or.inl hadj))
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
  have hBcrit : G.IsCritical B₂ := by
    have hBne : B₂ ≠ Finset.univ := fun h ↦ hwB (h.symm ▸ Finset.mem_univ w)
    have hB_iso : (G.oneReduce w x y).induce (B₂' : Set _) ≃g G.induce (B₂ : Set V) :=
      { toFun := fun r ↦ ⟨r.1.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨r.1, r.2, rfl⟩)⟩
        invFun := fun s ↦
          have hs : ∃ r ∈ B₂', r.1 = s.1 := Finset.mem_map.mp (Finset.mem_coe.mp s.2)
          have hsw : s.1 ≠ w := by obtain ⟨r, _, hr⟩ := hs; exact hr ▸ r.2
          ⟨⟨s.1, hsw⟩, Finset.mem_coe.mpr (by
            obtain ⟨r, hr, hreq⟩ := hs
            have heq : (⟨s.1, hsw⟩ : {t : V // t ≠ w}) = r := Subtype.ext hreq.symm
            exact heq ▸ hr)⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := by
          intro r s
          change G.Adj r.1.1 s.1.1 ↔ (G.oneReduce w x y).Adj r.1 s.1
          rw [oneReduce_adj, Sym2.eq_iff]
          constructor
          · exact Or.inl
          · rintro (h1 | ⟨_, h2⟩)
            · exact h1
            · exfalso
              rcases h2 with ⟨hrx, hsy⟩ | ⟨hry, hsx⟩
              · exact hxy_notB' ⟨(Subtype.ext hrx : r.1 = x') ▸ Finset.mem_coe.mp r.2,
                  (Subtype.ext hsy : s.1 = y') ▸ Finset.mem_coe.mp s.2⟩
              · exact hxy_notB' ⟨(Subtype.ext hsx : s.1 = x') ▸ Finset.mem_coe.mp s.2,
                  (Subtype.ext hry : r.1 = y') ▸ Finset.mem_coe.mp r.2⟩ }
    have hedge : Nat.card (G.induce (B₂ : Set V)).edgeSet = 2 * B₂.card - 3 := by
      rw [← Nat.card_congr hB_iso.mapEdgeSet, hBcrit'.2.2, hBcard]
    exact ⟨hBne, by omega, hedge⟩
  -- Degree lower bounds of `a` and `b` into `A \ B₂` (in `G + xy`) and `B₂ \ A` (in `G`)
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
    hxA, hyA, hxy_notB, hnadj_ab, hwu, hu_in_B_notA.1, hu_in_B_notA.2, hnbrs_w, hBcrit,
    hno_cross,
    hlift_A (hG₁.two_le_card_nbrs_sdiff hsep),
    hlift_A (hG₁.two_le_card_nbrs_sdiff hswap),
    hlift_B haB' (hG₁.two_le_card_nbrs_sdiff hsep.symm),
    hlift_B hbB' (hG₁.two_le_card_nbrs_sdiff hswap.symm)⟩

end Helpers

/-! ### 2. Cleavage Transfer (`|B| = 4` and `|B| ≥ 5`) -/

section CleavageTransfer

variable [Fintype V] [DecidableEq V]

/-- Cleavage transfer when `|B| = 4`: the unique vertex `w ∈ B \ {p, q, z}` satisfies
`G.IsThreeAdmAt w p q`. -/
theorem IsOnePendant.isThreeAdmAt_of_card_eq_four {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) (h3 : G.IsVertexConnected 3)
    {B : Finset V} {p q z v w : V} (h : G.IsOnePendant B p q z v)
    (hB4 : B.card = 4) (hwB : w ∈ B) (hwp : w ≠ p) (hwq : w ≠ q) (hwz : w ≠ z) :
    G.IsThreeAdmAt w p q := by
  classical
  have ⟨_, _, hpB, hqB, hzB, hpq, hpz, hqz, hnadj_pq, _, _, _, hGB, _⟩ := h
  have hBcard : Fintype.card ↥(B : Set V) = 4 :=
    (Fintype.card_of_subtype B fun _ ↦ Finset.mem_coe).trans hB4
  have hGB_top : (G.addEdge p q).induce (B : Set V) = ⊤ :=
    (isPlanarCircuit_iff_eq_top_of_card_eq_four hBcard).mp hGB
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
  -- `G.oneReduce w p q` is isomorphic to `shrinkGraph G B p q z`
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
  have hGt_circ := h.shrinkGraph_isPlanarCircuit hG
  have hGt_3 := h.shrinkGraph_isVertexConnected_three hG h3
  exact ⟨⟨hdeg_w, hwp_adj, hwq_adj, hpq, hnadj_pq, (Iso.isPlanarCircuit_iff e).mpr hGt_circ⟩,
    e.isVertexConnected_iff.mp hGt_3⟩

/-- Cleavage transfer for circuit-admissibility when `|B| ≥ 5`. -/
private lemma isCircuitAdmAt_of_induce {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) {B : Finset V} {p q z v w x y : V}
    (h : G.IsOnePendant B p q z v)
    (hwB : w ∈ B) (hwp : w ≠ p) (hwq : w ≠ q) (hwz : w ≠ z)
    (hxB : x ∈ B) (hyB : y ∈ B)
    (hadm : ((G.addEdge p q).induce (B : Set V)).IsCircuitAdmAt ⟨w, hwB⟩ ⟨x, hxB⟩ ⟨y, hyB⟩) :
    G.IsCircuitAdmAt w x y := by
  classical
  have ⟨_, _, hpB, hqB, hzB, hpq, _, _, hnadj_pq, _, _, hBcrit, hGB, _⟩ := h
  have hG' := (isPlanarCircuit_iff_edgeFinsetOn G).mp hG
  have hGB' := (isPlanarCircuit_iff_edgeFinsetOn _).mp hGB
  have hB' := (isCritical_iff_edgeFinsetOn G B).mp hBcrit
  have ⟨hdegB, hwxB, hwyB, hxyB, hnadjB, _⟩ := hadm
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
    exact hwz (h.eq_zv_of_adj hw_sdiff (Finset.mem_compl.mpr huB) hwu).1
  have hdeg_w : G.degree w = 3 := by
    have hmap : (((G.addEdge p q).induce (B : Set V)).neighborFinset ⟨w, hwB⟩).map
        ⟨Subtype.val, Subtype.val_injective⟩ = G.neighborFinset w := by
      ext u; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, G.mem_neighborFinset]
      constructor
      · rintro ⟨a, ha, rfl⟩
        have hadj : (G.addEdge p q).Adj w a.1 :=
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
  rw [hG.isCircuitAdmAt_iff_no_critical hdeg_w hwx hwy hxy hnadj_xy]
  intro X hX hwX hXne ⟨hxX, hyX⟩
  have hX' := (isCritical_iff_edgeFinsetOn G X).mp hX
  let I : Finset V := X ∩ B
  have hI2 : 2 ≤ I.card := by
    have hsub : ({x, y} : Finset V) ⊆ I := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hxX, hxB⟩
      · exact Finset.mem_inter.mpr ⟨hyX, hyB⟩
    exact Finset.card_pair hxy ▸ Finset.card_le_card hsub
  have hwI : w ∉ I := fun h' ↦ hwX (Finset.mem_inter.mp h').1
  have hIneB : I ≠ B := fun hEq ↦ hwI (hEq.symm ▸ hwB)
  have hIneBw : I ≠ B.erase w := fun hEq ↦ by
    apply hG.not_isCritical_of_nbrs_subset hX hwX hXne
    intro u hu
    have huB : u ∈ B := hw_nbrs_B hu
    have huw : u ≠ w := ((G.mem_neighborFinset w u).mp hu).ne'
    have huI : u ∈ I := hEq.symm ▸ Finset.mem_erase.mpr ⟨huw, huB⟩
    exact (Finset.mem_inter.mp huI).1
  -- Lift `I` to a Finset in `↥(B : Set V)` to contradict `hadm`
  let I' : Finset ↥(B : Set V) := Finset.univ.filter fun a ↦ a.1 ∈ I
  have hI'_map : I'.map ⟨Subtype.val, Subtype.val_injective⟩ = I := by
    ext u; simp only [I', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hu; exact ⟨⟨u, (Finset.mem_inter.mp hu).2⟩, hu, rfl⟩
  have hI'_card : I'.card = I.card := by
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hI'_map]
  have hI'_edges : (((G.addEdge p q).induce (B : Set V)).edgeFinsetOn I').card =
      ((G.addEdge p q).edgeFinsetOn I).card := by
    rw [card_edgeFinsetOn_eq_natCard_induce, natCard_edgeSet_induce_induce, hI'_map,
      ← card_edgeFinsetOn_eq_natCard_induce]
  have hwI' : (⟨w, hwB⟩ : ↥(B : Set V)) ∉ I' := by simp [I', hwI]
  have hI'_neU : I' ≠ Finset.univ := fun hU ↦ hwI' (hU.symm ▸ Finset.mem_univ _)
  have hI'_neC : I' ≠ ({⟨w, hwB⟩} : Finset ↥(B : Set V))ᶜ := fun hEq ↦ hIneBw <| by
    ext u; simp only [Finset.mem_erase]
    constructor
    · intro huI
      exact ⟨fun h ↦ hwI (h ▸ huI), (Finset.mem_inter.mp huI).2⟩
    · rintro ⟨huw, huB⟩
      have hmem : (⟨u, huB⟩ : ↥(B : Set V)) ∈ I' := by
        rw [hEq, Finset.mem_compl, Finset.mem_singleton]
        exact fun h ↦ huw (congrArg Subtype.val h)
      exact (Finset.mem_filter.mp hmem).2
  have hGB_le : ((G.addEdge p q).edgeFinsetOn I).card ≤ 2 * I.card - 3 := by
    rw [← hI'_edges, ← hI'_card]
    exact hGB'.2.2 I' hI'_neU (by omega)
  have hcontra : ((G.addEdge p q).edgeFinsetOn I).card = 2 * I.card - 3 → False := by
    intro hIeq
    have hI'_crit : ((G.addEdge p q).induce (B : Set V)).IsCritical I' :=
      (isCritical_iff_edgeFinsetOn _ I').mpr ⟨hI'_neU, by omega, by rw [hI'_edges, hI'_card, hIeq]⟩
    have hno := (hGB.isCircuitAdmAt_iff_no_critical hdegB' hwxB hwyB hxyB hnadjB).mp hadm
    exact hno I' hI'_crit hwI' hI'_neC ⟨by simp [I', I, hxX], by simp [I', I, hyX]⟩
  by_cases hU : X ∪ B = Finset.univ
  · have hsub := G.card_edgeFinsetOn_union_add_inter X B
    rw [hU, G.edgeFinsetOn_univ, hG'.2.1, hX'.2.2, hB'.2.2] at hsub
    have hcard := Finset.card_union_add_card_inter X B
    rw [hU, Finset.card_univ] at hcard
    have hI_eq : X ∩ B = I := rfl
    rw [hI_eq] at hsub hcard
    have hXsdiff : X \ B = Bᶜ := by
      ext u; simp only [Finset.mem_sdiff, Finset.mem_compl]
      constructor
      · exact fun h' ↦ h'.2
      · intro huB
        exact ⟨(Finset.mem_union.mp (hU.symm ▸ Finset.mem_univ u)).resolve_right huB, huB⟩
    rw [hXsdiff] at hsub
    have hB_sdiff_eq : B \ X = B \ I := by
      ext u; simp only [I, Finset.mem_sdiff, Finset.mem_inter]; tauto
    by_cases hpqI : p ∈ I ∧ q ∈ I
    · have hBsdiff_sub : B \ X ⊆ B \ {p, q} := by
        intro u hu
        obtain ⟨huB, huX⟩ := Finset.mem_sdiff.mp hu
        refine Finset.mem_sdiff.mpr ⟨huB, fun hupq ↦ ?_⟩
        rcases Finset.mem_insert.mp hupq with rfl | huq
        · exact huX (Finset.mem_inter.mp hpqI.1).1
        · rw [Finset.mem_singleton.mp huq] at huX
          exact huX (Finset.mem_inter.mp hpqI.2).1
      have hcross_sub : G.crossEdgeFinset Bᶜ (B \ X) ⊆ {s(z, v)} := by
        rw [G.crossEdgeFinset_comm, ← h.2.2.2.2.2.2.2.2.2.2.2.2.2]
        intro e he
        simp only [mem_crossEdgeFinset, mem_edgeFinset] at he ⊢
        obtain ⟨heG, a, ha, b, hb, rfl⟩ := he
        exact ⟨heG, a, hBsdiff_sub ha, b, hb, rfl⟩
      have hcross_le1 : (G.crossEdgeFinset Bᶜ (B \ X)).card ≤ 1 :=
        (Finset.card_le_card hcross_sub).trans (by simp)
      have hadd := card_edgeFinsetOn_addEdge_of_mem G hpq hnadj_pq hpqI.1 hpqI.2
      by_cases hc0 : (G.crossEdgeFinset Bᶜ (B \ X)).card = 0
      · exact hcontra (by omega)
      · omega
    · have hcross_pos : 1 ≤ (G.crossEdgeFinset Bᶜ (B \ X)).card := by
        have hnotX : p ∉ X ∨ q ∉ X := by
          by_contra hboth; push Not at hboth
          exact hpqI ⟨Finset.mem_inter.mpr ⟨hboth.1, hpB⟩, Finset.mem_inter.mpr ⟨hboth.2, hqB⟩⟩
        rcases hnotX with hpX | hqX
        · obtain ⟨u, huc, hpu⟩ := h.exists_nbr_in_compl_left hG
          exact Finset.card_pos.mpr ⟨s(u, p), by
            simp only [mem_crossEdgeFinset, mem_edgeFinset]
            exact ⟨hpu.symm, u, huc, p, Finset.mem_sdiff.mpr ⟨hpB, hpX⟩, rfl⟩⟩
        · obtain ⟨u, huc, hqu⟩ := h.symm.exists_nbr_in_compl_left hG
          exact Finset.card_pos.mpr ⟨s(u, q), by
            simp only [mem_crossEdgeFinset, mem_edgeFinset]
            exact ⟨hqu.symm, u, huc, q, Finset.mem_sdiff.mpr ⟨hqB, hqX⟩, rfl⟩⟩
      have hI_le : (G.edgeFinsetOn I).card ≤ 2 * I.card - 3 :=
        hG'.2.2 I (fun hEq ↦ hwI (hEq.symm ▸ Finset.mem_univ w)) hI2
      have hadd := edgeFinsetOn_addEdge_of_not_mem G hpqI
      exact hcontra (by rw [hadd]; omega)
  · have ⟨_, hIcrit, _⟩ := hX.union_and_inter hG hBcrit hI2 hU
    have hI' := (isCritical_iff_edgeFinsetOn G I).mp hIcrit
    have hle_add : (G.edgeFinsetOn I).card ≤ ((G.addEdge p q).edgeFinsetOn I).card := by
      by_cases hpqI : p ∈ I ∧ q ∈ I
      · rw [card_edgeFinsetOn_addEdge_of_mem G hpq hnadj_pq hpqI.1 hpqI.2]; omega
      · rw [edgeFinsetOn_addEdge_of_not_mem G hpqI]
    exact hcontra (by omega)

omit [Fintype V] in
/-- Helper for `isThreeAdmAt_of_induce`: rules out the case where exactly one vertex `c` of the
$2$-cut lies in `B`. -/
private lemma induce_threeConn_one_in_B {G : SimpleGraph V}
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
        · -- `L = {p₁}` and `R = {q₁}`, so `|B| = 4`, contradicting `5 ≤ B.card`
          rw [Finset.not_nonempty_iff_eq_empty] at hL2 hR2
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

/-- Helper for `isThreeAdmAt_of_induce`: rules out the case where both cut vertices `a, b` lie in
`B` and `p₁, q₁` lie strictly on opposite sides (`L` and `R`). -/
private lemma induce_threeConn_both_opp {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) {B A B₂ : Finset V} {p₁ q₁ z v w x y a b : V}
    (h₁ : G.IsOnePendant B p₁ q₁ z v) (hwB : w ∈ B) (haB : a ∈ B) (hbB : b ∈ B)
    (hAB_union : A ∪ B₂ = ({w} : Finset V)ᶜ) (hAB_inter : A ∩ B₂ = {a, b})
    (hno_cross : ∀ r ∈ A, r ∉ B₂ → ∀ t ∈ B₂, t ∉ A → ¬ (G.addEdge x y).Adj r t)
    (hp₁L : p₁ ∈ B.erase w ∩ (A \ B₂)) (hq₁R : q₁ ∈ B.erase w ∩ (B₂ \ A)) :
    False := by
  let R₁ : Finset V := Bᶜ ∩ (A \ B₂)
  let R₂ : Finset V := Bᶜ ∩ (B₂ \ A)
  have hR₁_ne : R₁.Nonempty := by
    obtain ⟨t, htc, hpt⟩ := h₁.exists_nbr_in_compl_left hG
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
    obtain ⟨t, htc, hqt⟩ := h₁.symm.exists_nbr_in_compl_left hG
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
    apply not_one_cut_of_isVertexConnected_two hG.isVertexConnected_two hSne hQne hcS (by simp [Q])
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

/-- Cleavage transfer when `|B| ≥ 5`: every vertex `w ∈ B \ {p, q, z}` that is $3$-admissible in
`(G + pq)[B]` at `(x, y)` is $3$-admissible in `G` at `(x, y)`. -/
theorem IsOnePendant.isThreeAdmAt_of_induce {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) (h3 : G.IsVertexConnected 3)
    {B : Finset V} {p q z v w x y : V} (h : G.IsOnePendant B p q z v)
    (hB5 : 5 ≤ B.card) (hwB : w ∈ B) (hwp : w ≠ p) (hwq : w ≠ q) (hwz : w ≠ z)
    (hxB : x ∈ B) (hyB : y ∈ B)
    (hadm : ((G.addEdge p q).induce (B : Set V)).IsThreeAdmAt ⟨w, hwB⟩ ⟨x, hxB⟩ ⟨y, hyB⟩) :
    G.IsThreeAdmAt w x y := by
  classical
  have hcirc := isCircuitAdmAt_of_induce hG h hwB hwp hwq hwz hxB hyB hadm.1
  refine ⟨hcirc, ?_⟩
  by_contra hnot3
  obtain ⟨A, B₂, a, b, u, hAB_union, hAB_inter, hab, _, _, hwA, _, hxA, hyA, hxy_notB,
    _, hwu, huB₂, huA, _, _, hno_cross, _, _, _, _⟩ :=
    extract_twoSep_of_oneReduce hG h3 hcirc hnot3
  let GB₁ := ((G.addEdge p q).induce (B : Set V)).oneReduce ⟨w, hwB⟩ ⟨x, hxB⟩ ⟨y, hyB⟩
  have hGB₁_3 : GB₁.IsVertexConnected 3 := hadm.2
  have hGB₁_circ : GB₁.IsPlanarCircuit := hadm.1.2.2.2.2.2
  have hGB₁_2 : GB₁.IsVertexConnected 2 := hGB₁_circ.isVertexConnected_two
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
      exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hcirc.2.2.1.ne', hyB⟩,
        Finset.mem_sdiff.mpr ⟨hyA, hyB₂⟩⟩⟩
    · exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hcirc.2.1.ne', hxB⟩,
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
  -- Split on membership of `a` and `b` in `B`
  by_cases haB : a ∈ B <;> by_cases hbB : b ∈ B
  · -- Case 1: Both `a, b ∈ B`
    by_cases hopp : (p ∈ L ∧ q ∈ R) ∨ (q ∈ L ∧ p ∈ R)
    · rcases hopp with ⟨hpL, hqR⟩ | ⟨hqL, hpR⟩
      · exact induce_threeConn_both_opp hG h hwB haB hbB hAB_union hAB_inter hno_cross hpL hqR
      · exact induce_threeConn_both_opp hG h.symm hwB haB hbB hAB_union hAB_inter hno_cross hqL hpR
    · -- Subcase 1a: `p, q` not strictly on opposite sides -> 2-sep of `GB₁`
      push Not at hopp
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
  · -- Case 2b-1: `a ∈ B`, `b ∉ B`
    exact induce_threeConn_one_in_B hB5 hwB hxB hyB hwA haB
      (hAB_inter.symm ▸ Finset.mem_insert_self a {b}) hGB₁_3 hGB₁_2 hL_ne hR_ne hedge_LR fun r ↦ by
        rcases hBw_cov r with h1 | h2 | h3' | h4
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3')
        · exact (hbB (h4 ▸ Finset.mem_coe.mp r.1.2)).elim
  · -- Case 2b-2: `a ∉ B`, `b ∈ B`
    exact induce_threeConn_one_in_B hB5 hwB hxB hyB hwA hbB
      (hAB_inter.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) hGB₁_3 hGB₁_2
      hL_ne hR_ne hedge_LR fun r ↦ by
        rcases hBw_cov r with h1 | h2 | h3' | h4
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact (haB (h3' ▸ Finset.mem_coe.mp r.1.2)).elim
        · exact Or.inr (Or.inr h4)
  · -- Case 2a: Neither `a ∈ B` nor `b ∈ B`
    have hcov_0 : ∀ r : V_B₁, r.1.1 ∈ L ∨ r.1.1 ∈ R := fun r ↦ by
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
        · -- `L = {p₁}`: degree of `p₁'` in `GB₁` is at most 1, contradicting `3 ≤ deg`
          rw [Finset.not_nonempty_iff_eq_empty] at hL2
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
          have hdeg3 := hGB₁_circ.three_le_degree p₁'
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

/-- Corollary of cleavage transfer: if `|B| ≥ 5` and `w ∈ B \ {p, q, z}` is $3$-admissible in
`(G + pq)[B]`, then `w` is $3$-admissible in `G`. -/
theorem IsOnePendant.isThreeAdm_of_induce {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) (h3 : G.IsVertexConnected 3)
    {B : Finset V} {p q z v w : V} (h : G.IsOnePendant B p q z v)
    (hB5 : 5 ≤ B.card) (hwB : w ∈ B) (hwp : w ≠ p) (hwq : w ≠ q) (hwz : w ≠ z)
    (hadm : ((G.addEdge p q).induce (B : Set V)).IsThreeAdm ⟨w, hwB⟩) :
    G.IsThreeAdm w := by
  obtain ⟨x', y', hxy⟩ := hadm
  exact ⟨x'.1, y'.1, h.isThreeAdmAt_of_induce hG h3 hB5 hwB hwp hwq hwz x'.2 y'.2 hxy⟩

end CleavageTransfer

end SimpleGraph
