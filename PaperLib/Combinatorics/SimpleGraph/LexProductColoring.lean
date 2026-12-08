/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.DynamicColoring
public import PaperLib.Combinatorics.SimpleGraph.LexProductMetric

import Mathlib.Data.ENat.Lattice

/-!
# Colorings, Chromatic Numbers, and $r$-Dynamic Decompositions of Lexicographic Products

This module develops proper and $r$-dynamic vertex colorings on lexicographic graph products
`G.lexProd H` using canonical `Mathlib` and `PaperLib` carriers:

1. **Chromatic number relations (Geller–Stahl 1975 and Klavžar 1996)**:
   - Fiber and base lower bounds (`SimpleGraph.chromaticNumber_right_le_lexProd`,
     `SimpleGraph.chromaticNumber_left_le_lexProd`).
   - Klavžar's submultiplicative upper bound `SimpleGraph.chromaticNumber_lexProd_le_mul`
     ($\chi(G[H]) \le \chi(G)\chi(H)$) and complete-fiber reduction
     `SimpleGraph.chromaticNumber_lexProd_eq_complete_of_chromaticNumber_eq`
     ($\chi(H) = n \implies \chi(G[H]) = \chi(G[K_n])$).
   - Geller–Stahl lower bound `SimpleGraph.chromaticNumber_add_two_mul_le_lexProd_add_two`
     ($\chi(G) + 2\chi(H) \le \chi(G[H]) + 2$ whenever $G \ne \bot$ and $W$ is nonempty, plus
     the natural-number subtraction corollary).
2. **Fiber color sets and $r$-dynamic neighborhood decompositions**:
   - `SimpleGraph.fiberColors`: finite set of colors assigned to the fiber `{u} ×ˢ univ`.
   - Disjointness of adjacent fiber color sets (`SimpleGraph.disjoint_fiberColors_of_adj`),
     chromatic lower bound on fiber color counts
     (`SimpleGraph.card_fiberColors_ge_chromaticNumber`), disjoint decomposition of neighbor
     color images in `G.lexProd H` (`SimpleGraph.image_neighborFinset_lexProd`,
     `SimpleGraph.card_image_neighborFinset_lexProd`), and cross-fiber lower bounds
     (`SimpleGraph.card_biUnion_fiberColors_ge`,
     `SimpleGraph.card_biUnion_fiberColors_ge_of_degree_one`).

## Main declarations

- `SimpleGraph.IsProperColoring.lexProd_fiber`,
  `SimpleGraph.IsProperColoring.lexProd_disjoint_image_of_adj`,
  `SimpleGraph.chromaticNumber_right_le_lexProd`,
  `SimpleGraph.chromaticNumber_left_le_lexProd`, `SimpleGraph.chromaticNumber_lexProd_le_mul`,
  `SimpleGraph.colorable_lexProd_iff_colorable_lexProd_top`,
  `SimpleGraph.chromaticNumber_lexProd_eq_complete_of_chromaticNumber_eq`,
  `SimpleGraph.chromaticNumber_add_two_mul_le_lexProd_add_two`,
  `SimpleGraph.chromaticNumber_toNat_add_two_mul_sub_two_le_lexProd`
- `SimpleGraph.fiberColors`, `SimpleGraph.mem_fiberColors_iff`,
  `SimpleGraph.disjoint_fiberColors_of_adj`, `SimpleGraph.card_fiberColors_ge_chromaticNumber`,
  `SimpleGraph.image_neighborFinset_lexProd`, `SimpleGraph.disjoint_cross_same_fiberColors`,
  `SimpleGraph.card_image_neighborFinset_lexProd`, `SimpleGraph.isRDynamicAt_lexProd_iff`,
  `SimpleGraph.card_biUnion_fiberColors_ge`,
  `SimpleGraph.card_biUnion_fiberColors_ge_of_degree_one`
-/

public section

open scoped Finset

namespace SimpleGraph

open PaperLib.SimpleGraph (IsProperColoring)

/-! ### 1. Chromatic Number Relations for Lexicographic Products -/

section ChromaticNumbers

variable {V W C : Type*}

/-- Restricting a proper coloring of `G.lexProd H` to a single fiber `{u} × W` yields a proper
coloring of `H`. -/
theorem IsProperColoring.lexProd_fiber {G : SimpleGraph V} {H : SimpleGraph W} {c : V × W → C}
    (hc : IsProperColoring (G.lexProd H) c) (u : V) :
    IsProperColoring H (fun w ↦ c (u, w)) := fun _ _ hadj ↦
  hc (lexProd_adj.mpr (Or.inr ⟨rfl, hadj⟩))

/-- Adjacent base vertices in `G` receive disjoint color images across their fibers in a proper
coloring of `G.lexProd H`. -/
theorem IsProperColoring.lexProd_disjoint_image_of_adj {G : SimpleGraph V} {H : SimpleGraph W}
    {c : V × W → C} (hc : IsProperColoring (G.lexProd H) c) {u v : V} (huv : G.Adj u v) :
    Disjoint (c '' ({u} ×ˢ Set.univ)) (c '' ({v} ×ˢ Set.univ)) := by
  rw [Set.disjoint_iff_forall_ne]
  rintro _ ⟨⟨u', w₁⟩, ⟨hu, _⟩, rfl⟩ _ ⟨⟨v', w₂⟩, ⟨hv, _⟩, rfl⟩
  rw [Set.mem_singleton_iff] at hu hv
  subst hu hv
  exact hc (lexProd_adj.mpr (Or.inl huv))

/-- Whenever `V` is nonempty, `χ(H) ≤ χ(G.lexProd H)`. -/
theorem chromaticNumber_right_le_lexProd (G : SimpleGraph V) (H : SimpleGraph W) [Nonempty V] :
    H.chromaticNumber ≤ (G.lexProd H).chromaticNumber := by
  obtain ⟨u⟩ := ‹Nonempty V›
  exact chromaticNumber_mono_of_hom (Embedding.lexProdFiber G H u).toHom

/-- Whenever `W` is nonempty, `χ(G) ≤ χ(G.lexProd H)`. -/
theorem chromaticNumber_left_le_lexProd (G : SimpleGraph V) (H : SimpleGraph W) [Nonempty W] :
    G.chromaticNumber ≤ (G.lexProd H).chromaticNumber := by
  obtain ⟨w⟩ := ‹Nonempty W›
  exact chromaticNumber_mono_of_hom (Embedding.lexProdBase G H w).toHom

/-- Klavžar's submultiplicative upper bound: `χ(G.lexProd H) ≤ χ(G) * χ(H)`. -/
theorem chromaticNumber_lexProd_le_mul (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.lexProd H).chromaticNumber ≤ G.chromaticNumber * H.chromaticNumber := by
  by_cases hV : IsEmpty V
  · have : IsEmpty (V × W) := isEmpty_prod.mpr (Or.inl hV)
    simp [chromaticNumber_eq_zero_of_isEmpty]
  by_cases hW : IsEmpty W
  · have : IsEmpty (V × W) := isEmpty_prod.mpr (Or.inr hW)
    simp [chromaticNumber_eq_zero_of_isEmpty]
  rw [not_isEmpty_iff] at hV hW
  by_cases hG : G.chromaticNumber = ⊤
  · have hpos : H.chromaticNumber ≠ 0 := by
      rw [ne_eq, chromaticNumber_eq_zero_iff]
      exact not_isEmpty_iff.mpr hW
    rw [hG, ENat.top_mul hpos]
    exact le_top
  by_cases hH : H.chromaticNumber = ⊤
  · have hpos : G.chromaticNumber ≠ 0 := by
      rw [ne_eq, chromaticNumber_eq_zero_iff]
      exact not_isEmpty_iff.mpr hV
    rw [hH, ENat.mul_top hpos]
    exact le_top
  have hm := colorable_of_chromaticNumber_ne_top hG
  have hn := colorable_of_chromaticNumber_ne_top hH
  obtain ⟨cG⟩ := hm
  obtain ⟨cH⟩ := hn
  let m := G.chromaticNumber.toNat
  let n := H.chromaticNumber.toNat
  have hcol : (G.lexProd H).Colorable (m * n) := by
    let e := finProdFinEquiv (m := m) (n := n)
    refine ⟨Coloring.mk (fun p ↦ e (cG p.1, cH p.2)) ?_⟩
    intro x y hxy heq
    have hpeq := e.injective heq
    rcases lexProd_adj.mp hxy with h1 | ⟨_, h2⟩
    · exact cG.valid h1 (congrArg Prod.fst hpeq)
    · exact cH.valid h2 (congrArg Prod.snd hpeq)
  calc (G.lexProd H).chromaticNumber
      ≤ ((m * n : ℕ) : ℕ∞) := hcol.chromaticNumber_le
    _ = (m : ℕ∞) * (n : ℕ∞) := Nat.cast_mul m n
    _ = G.chromaticNumber * H.chromaticNumber := by
        rw [ENat.natCast_toNat hG, ENat.natCast_toNat hH]

/-- Klavžar's colorability reduction: if `χ(H) = n`, then `G.lexProd H` is `k`-colorable iff
`G.lexProd K_n` is `k`-colorable. -/
theorem colorable_lexProd_iff_colorable_lexProd_top (G : SimpleGraph V) (H : SimpleGraph W)
    {n k : ℕ} (hH : H.chromaticNumber = n) :
    (G.lexProd H).Colorable k ↔ (G.lexProd (⊤ : SimpleGraph (Fin n))).Colorable k := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    have hH0 : H.chromaticNumber = 0 := by simpa using hH
    have hW : IsEmpty W := chromaticNumber_eq_zero_iff.mp hH0
    have _ : IsEmpty (V × W) := isEmpty_prod.mpr (Or.inr hW)
    have _ : IsEmpty (V × Fin 0) := isEmpty_prod.mpr (Or.inr inferInstance)
    exact ⟨fun _ ↦ .of_isEmpty _, fun _ ↦ .of_isEmpty _⟩
  · have hHcol : H.Colorable n := chromaticNumber_le_iff_colorable.mp hH.le
    constructor
    · rintro ⟨c⟩
      have hcard : ∀ u : V, n ≤
          (Finset.univ.filter (fun a : Fin k ↦ ∃ w : W, c (u, w) = a)).card := by
        intro u
        let S := Finset.univ.filter (fun a : Fin k ↦ ∃ w : W, c (u, w) = a)
        have hcolS : H.Colorable S.card := by
          let e := (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))
          refine ⟨Coloring.mk (fun w ↦ e ⟨c (u, w), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, w, rfl⟩⟩) ?_⟩
          intro w₁ w₂ hw heq
          have heq' : c (u, w₁) = c (u, w₂) := congrArg Subtype.val (e.injective heq)
          exact c.valid (lexProd_adj_same_fst.mpr hw) heq'
        have hle := hcolS.chromaticNumber_le
        rw [hH, Nat.cast_le] at hle
        exact hle
      let pick : ∀ u : V, Fin n ↪ {a : Fin k //
          a ∈ Finset.univ.filter (fun a : Fin k ↦ ∃ w : W, c (u, w) = a)} := fun u ↦
        (Function.Embedding.nonempty_of_card_le
          (by rw [Fintype.card_coe, Fintype.card_fin]; exact hcard u)).some
      refine ⟨Coloring.mk (fun p ↦ (pick p.1 p.2).1) ?_⟩
      intro x y hxy heq
      rcases lexProd_adj.mp hxy with hG | ⟨huv, htop⟩
      · obtain ⟨w₁, hw₁⟩ := (Finset.mem_filter.mp (pick x.1 x.2).2).2
        obtain ⟨w₂, hw₂⟩ := (Finset.mem_filter.mp (pick y.1 y.2).2).2
        have hc : c (x.1, w₁) = c (y.1, w₂) := hw₁.trans (heq.trans hw₂.symm)
        exact c.valid (lexProd_adj.mpr (Or.inl hG)) hc
      · rw [huv] at heq
        have hinj : pick y.1 x.2 = pick y.1 y.2 := Subtype.ext heq
        exact htop ((pick y.1).injective hinj)
    · rintro ⟨c⟩
      obtain ⟨cH⟩ := hHcol
      refine ⟨Coloring.mk (fun p ↦ c (p.1, cH p.2)) ?_⟩
      intro x y hxy heq
      rcases lexProd_adj.mp hxy with hG | ⟨huv, hHw⟩
      · exact c.valid (lexProd_adj.mpr (Or.inl hG)) heq
      · exact c.valid (lexProd_adj.mpr (Or.inr ⟨huv, cH.valid hHw⟩)) heq

/-- Klavžar's complete-fiber chromatic reduction: if `χ(H) = n`, then
`χ(G.lexProd H) = χ(G.lexProd K_n)`. -/
theorem chromaticNumber_lexProd_eq_complete_of_chromaticNumber_eq (G : SimpleGraph V)
    (H : SimpleGraph W) {n : ℕ} (hH : H.chromaticNumber = n) :
    (G.lexProd H).chromaticNumber = (G.lexProd (⊤ : SimpleGraph (Fin n))).chromaticNumber := by
  refine le_antisymm ?_ ?_ <;> rw [chromaticNumber_eq_biInf] <;> refine le_iInf₂ fun k hk ↦ ?_
  · rw [Set.mem_ofPred_eq, ← colorable_lexProd_iff_colorable_lexProd_top G H hH] at hk
    exact hk.chromaticNumber_le
  · rw [Set.mem_ofPred_eq, colorable_lexProd_iff_colorable_lexProd_top G H hH] at hk
    exact hk.chromaticNumber_le

/-- Geller–Stahl lower bound: whenever `G ≠ ⊥` and `W` is nonempty,
`χ(G) + 2 * χ(H) ≤ χ(G.lexProd H) + 2`. -/
theorem chromaticNumber_add_two_mul_le_lexProd_add_two {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G ≠ ⊥) [Nonempty W] :
    G.chromaticNumber + 2 * H.chromaticNumber ≤ (G.lexProd H).chromaticNumber + 2 := by
  classical
  by_cases htop : (G.lexProd H).chromaticNumber = ⊤
  · rw [htop]
    exact le_top
  obtain ⟨u₀, v₀, huv₀⟩ := ne_bot_iff_exists_adj.mp hG
  have _ : Nonempty V := ⟨u₀⟩
  have hHtop : H.chromaticNumber ≠ ⊤ := by
    intro heq
    have hle := chromaticNumber_right_le_lexProd G H
    rw [heq, top_le_iff] at hle
    exact htop hle
  let k := (G.lexProd H).chromaticNumber.toNat
  let m := H.chromaticNumber.toNat
  have hk_eq : (k : ℕ∞) = (G.lexProd H).chromaticNumber := ENat.natCast_toNat htop
  have hm_eq : (m : ℕ∞) = H.chromaticNumber := ENat.natCast_toNat hHtop
  have hm_pos : 1 ≤ m := by
    have h1 : (1 : ℕ∞) ≤ H.chromaticNumber := by
      by_contra! hlt
      have h0 : H.chromaticNumber = 0 := Order.lt_one_iff.mp hlt
      rw [chromaticNumber_eq_zero_iff] at h0
      exact h0.false (Classical.arbitrary W)
    rw [← hm_eq, ← Nat.cast_one, Nat.cast_le] at h1
    exact h1
  obtain ⟨c⟩ := colorable_of_chromaticNumber_ne_top htop
  let S : V → Finset (Fin k) := fun u ↦
    Finset.univ.filter (fun a : Fin k ↦ ∃ w : W, c (u, w) = a)
  have hS_card : ∀ u : V, m ≤ (S u).card := by
    intro u
    have hcolS : H.Colorable (S u).card := by
      let e := (Fintype.equivFin (S u)).trans (finCongr (Fintype.card_coe (S u)))
      refine ⟨Coloring.mk (fun w ↦ e ⟨c (u, w), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, w, rfl⟩⟩) ?_⟩
      intro w₁ w₂ hw heq
      have heq' : c (u, w₁) = c (u, w₂) := congrArg Subtype.val (e.injective heq)
      exact c.valid (lexProd_adj_same_fst.mpr hw) heq'
    have hle := hcolS.chromaticNumber_le
    rw [← hm_eq, Nat.cast_le] at hle
    exact hle
  have hS_disj : ∀ {u v : V}, G.Adj u v → Disjoint (S u) (S v) := by
    intro u v huv
    rw [Finset.disjoint_left]
    intro a hau hav
    dsimp only [S] at hau hav
    obtain ⟨w₁, hw₁⟩ := (Finset.mem_filter.mp hau).2
    obtain ⟨w₂, hw₂⟩ := (Finset.mem_filter.mp hav).2
    exact c.valid (lexProd_adj.mpr (Or.inl huv)) (hw₁.trans hw₂.symm)
  have h2m_le_k : 2 * m ≤ k := by
    have hd := hS_disj huv₀
    have hcard := Finset.card_le_univ (S u₀ ∪ S v₀)
    rw [Finset.card_union_of_disjoint hd, Fintype.card_fin] at hcard
    have := hS_card u₀
    have := hS_card v₀
    omega
  let t := k - (2 * m - 1)
  let A : Finset (Fin k) := Finset.univ.filter (fun a : Fin k ↦ a.val < t)
  have hA_card : A.card = t := by
    have hsub : t ≤ k := Nat.sub_le _ _
    let f : Fin t → Fin k := Fin.castLE hsub
    have heqA : A = Finset.univ.image f := by
      ext a
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
      refine ⟨fun ha ↦ ⟨⟨a.val, ha⟩, by ext; rfl⟩, ?_⟩
      rintro ⟨b, rfl⟩
      exact b.isLt
    rw [heqA, Finset.card_image_of_injective _ (Fin.castLE_injective hsub), Finset.card_fin]
  have hAc_card : Aᶜ.card = 2 * m - 1 := by
    have := Finset.card_compl_add_card A
    rw [Fintype.card_fin, hA_card] at this
    omega
  let gCol : V → Fin t ⊕ Unit := fun u ↦
    if h : (S u ∩ A).Nonempty then
      let a := (S u ∩ A).min' h
      Sum.inl ⟨a.val, (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.min'_mem _ h)).2).2⟩
    else Sum.inr ()
  have hgCol : IsProperColoring G gCol := by
    intro u v huv heq
    by_cases hu : (S u ∩ A).Nonempty <;> by_cases hv : (S v ∩ A).Nonempty
    · simp only [gCol, hu, hv, ↓reduceDIte, Sum.inl.injEq] at heq
      have hmin_eq : ((S u ∩ A).min' hu).val = ((S v ∩ A).min' hv).val :=
        congrArg (Fin.val : Fin t → ℕ) heq
      have hmin_mem_u := Finset.mem_inter.mp (Finset.min'_mem _ hu)
      have hmin_mem_v := Finset.mem_inter.mp (Finset.min'_mem _ hv)
      have hmin_eq' : (S u ∩ A).min' hu = (S v ∩ A).min' hv := Fin.ext hmin_eq
      rw [hmin_eq'] at hmin_mem_u
      exact Finset.disjoint_left.mp (hS_disj huv) hmin_mem_u.1 hmin_mem_v.1
    · simp [gCol, hu, hv] at heq
    · simp [gCol, hu, hv] at heq
    · have hu_sub : S u ⊆ Aᶜ := by
        intro a ha
        rw [Finset.mem_compl]
        intro haA
        exact hu ⟨a, Finset.mem_inter.mpr ⟨ha, haA⟩⟩
      have hv_sub : S v ⊆ Aᶜ := by
        intro a ha
        rw [Finset.mem_compl]
        intro haA
        exact hv ⟨a, Finset.mem_inter.mpr ⟨ha, haA⟩⟩
      have hcard := Finset.card_le_card (Finset.union_subset hu_sub hv_sub)
      rw [Finset.card_union_of_disjoint (hS_disj huv), hAc_card] at hcard
      have := hS_card u
      have := hS_card v
      omega
  have hGcol : G.Colorable (t + 1) := by
    let eUnit : Unit ≃ Fin 1 :=
      ⟨fun _ ↦ 0, fun _ ↦ (), fun _ ↦ rfl, fun x ↦ Subsingleton.elim _ _⟩
    let e : Fin t ⊕ Unit ≃ Fin (t + 1) :=
      (Equiv.sumCongr (Equiv.refl (Fin t)) eUnit).trans finSumFinEquiv
    exact ⟨Coloring.mk (fun u ↦ e (gCol u)) fun h heq ↦ hgCol h (e.injective heq)⟩
  have hG_le : G.chromaticNumber ≤ ((t + 1 : ℕ) : ℕ∞) := hGcol.chromaticNumber_le
  have ht_eq : t + 1 + 2 * m = k + 2 := by
    dsimp only [t]
    omega
  calc G.chromaticNumber + 2 * H.chromaticNumber
      ≤ ((t + 1 : ℕ) : ℕ∞) + 2 * (m : ℕ∞) := by
        rw [← hm_eq]
        exact add_le_add hG_le le_rfl
    _ = ((t + 1 + 2 * m : ℕ) : ℕ∞) := by
        push_cast
        rfl
    _ = ((k + 2 : ℕ) : ℕ∞) := by rw [ht_eq]
    _ = (G.lexProd H).chromaticNumber + 2 := by
        rw [← hk_eq]
        push_cast
        rfl

/-- Natural-number form of the Geller–Stahl lower bound when `χ(G.lexProd H)` is finite. -/
theorem chromaticNumber_toNat_add_two_mul_sub_two_le_lexProd {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G ≠ ⊥) [Nonempty W] (htop : (G.lexProd H).chromaticNumber ≠ ⊤) :
    G.chromaticNumber.toNat + 2 * H.chromaticNumber.toNat - 2 ≤
      (G.lexProd H).chromaticNumber.toNat := by
  obtain ⟨u₀, _⟩ := ne_bot_iff_exists_adj.mp hG
  have _ : Nonempty V := ⟨u₀⟩
  have hGtop : G.chromaticNumber ≠ ⊤ := fun h ↦ by
    have hle := chromaticNumber_left_le_lexProd G H
    rw [h, top_le_iff] at hle
    exact htop hle
  have hHtop : H.chromaticNumber ≠ ⊤ := fun h ↦ by
    have hle := chromaticNumber_right_le_lexProd G H
    rw [h, top_le_iff] at hle
    exact htop hle
  have h := chromaticNumber_add_two_mul_le_lexProd_add_two (G := G) (H := H) hG
  rw [← ENat.natCast_toNat hGtop, ← ENat.natCast_toNat hHtop, ← ENat.natCast_toNat htop] at h
  have hnat : G.chromaticNumber.toNat + 2 * H.chromaticNumber.toNat ≤
      (G.lexProd H).chromaticNumber.toNat + 2 := by
    exact_mod_cast h
  omega

end ChromaticNumbers

/-! ### 2. Fiber Color Sets and $r$-Dynamic Neighborhood Decompositions -/

section FiberColors

variable {V W C : Type*}

/-- The finite set of colors assigned to the fiber `{u} × W` by a coloring `c : V × W → C`. -/
@[expose]
def fiberColors [Fintype W] [DecidableEq C] (c : V × W → C) (u : V) : Finset C :=
  Finset.univ.image (fun w ↦ c (u, w))

theorem fiberColors_def [Fintype W] [DecidableEq C] (c : V × W → C) (u : V) :
    fiberColors c u = Finset.univ.image (fun w ↦ c (u, w)) := by
  rw [fiberColors]

@[simp, grind =]
theorem mem_fiberColors_iff [Fintype W] [DecidableEq C] {c : V × W → C} {u : V} {a : C} :
    a ∈ fiberColors c u ↔ ∃ w : W, c (u, w) = a := by
  rw [fiberColors_def]
  simp

/-- Adjacent base vertices in `G` have disjoint fiber color sets under any proper coloring of
`G.lexProd H`. -/
theorem disjoint_fiberColors_of_adj [Fintype W] [DecidableEq C] {G : SimpleGraph V}
    {H : SimpleGraph W} {c : V × W → C} (hc : IsProperColoring (G.lexProd H) c)
    {u v : V} (huv : G.Adj u v) : Disjoint (fiberColors c u) (fiberColors c v) := by
  rw [Finset.disjoint_left]
  intro a hau hav
  obtain ⟨w₁, hw₁⟩ := mem_fiberColors_iff.mp hau
  obtain ⟨w₂, hw₂⟩ := mem_fiberColors_iff.mp hav
  exact hc (lexProd_adj.mpr (Or.inl huv)) (hw₁.trans hw₂.symm)

/-- Each fiber color set under a proper coloring of `G.lexProd H` has cardinality at least
`χ(H)`. -/
theorem card_fiberColors_ge_chromaticNumber [Fintype W] [DecidableEq C] {G : SimpleGraph V}
    {H : SimpleGraph W} {c : V × W → C} (hc : IsProperColoring (G.lexProd H) c) (u : V) :
    H.chromaticNumber ≤ (fiberColors c u).card := by
  have hcol : H.Colorable (fiberColors c u).card := by
    let e := (Fintype.equivFin (fiberColors c u)).trans
      (finCongr (Fintype.card_coe (fiberColors c u)))
    refine ⟨Coloring.mk (fun w ↦ e ⟨c (u, w), mem_fiberColors_iff.mpr ⟨w, rfl⟩⟩) ?_⟩
    intro w₁ w₂ hw heq
    have heq' : c (u, w₁) = c (u, w₂) := congrArg Subtype.val (e.injective heq)
    exact hc (lexProd_adj_same_fst.mpr hw) heq'
  exact hcol.chromaticNumber_le

/-- Decomposition of the neighbor color image of `(u, w)` in `G.lexProd H` into cross-fiber
colors `⋃ v ∈ G.neighborFinset u, fiberColors c v` and same-fiber neighbor colors. -/
theorem image_neighborFinset_lexProd (G : SimpleGraph V) (H : SimpleGraph W)
    [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G.lexProd H).Adj] [DecidableEq C] (c : V × W → C) (u : V) (w : W) :
    ((G.lexProd H).neighborFinset (u, w)).image c =
      (G.neighborFinset u).biUnion (fiberColors c) ∪
        (H.neighborFinset w).image (fun w' ↦ c (u, w')) := by
  ext a
  simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_union, Finset.mem_biUnion,
    mem_fiberColors_iff, lexProd_adj, Prod.exists]
  constructor
  · rintro ⟨u', w', h | ⟨rfl, hw'⟩, rfl⟩
    · exact Or.inl ⟨u', h, w', rfl⟩
    · exact Or.inr ⟨w', hw', rfl⟩
  · rintro (⟨v, hv, w', rfl⟩ | ⟨w', hw', rfl⟩)
    · exact ⟨v, w', Or.inl hv, rfl⟩
    · exact ⟨u, w', Or.inr ⟨rfl, hw'⟩, rfl⟩

/-- Under a proper coloring of `G.lexProd H`, cross-fiber neighbor colors at `(u, w)` are
disjoint from same-fiber neighbor colors at `(u, w)`. -/
theorem disjoint_cross_same_fiberColors {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableEq C]
    {c : V × W → C} (hc : IsProperColoring (G.lexProd H) c) (u : V) (w : W) :
    Disjoint ((G.neighborFinset u).biUnion (fiberColors c))
      ((H.neighborFinset w).image (fun w' ↦ c (u, w'))) := by
  rw [Finset.disjoint_left]
  intro a ha₁ ha₂
  obtain ⟨v, hv, w₁, hw₁⟩ := by
    simpa only [Finset.mem_biUnion, mem_neighborFinset, mem_fiberColors_iff] using ha₁
  obtain ⟨w₂, _, hw₂⟩ := Finset.mem_image.mp ha₂
  exact hc (lexProd_adj.mpr (Or.inl (G.adj_symm hv))) (hw₁.trans hw₂.symm)

/-- Cardinality decomposition of the neighbor color image of `(u, w)` in `G.lexProd H`. -/
theorem card_image_neighborFinset_lexProd {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G.lexProd H).Adj] [DecidableEq C] {c : V × W → C}
    (hc : IsProperColoring (G.lexProd H) c) (u : V) (w : W) :
    (((G.lexProd H).neighborFinset (u, w)).image c).card =
      ((G.neighborFinset u).biUnion (fiberColors c)).card +
        ((H.neighborFinset w).image (fun w' ↦ c (u, w'))).card := by
  rw [image_neighborFinset_lexProd, Finset.card_union_of_disjoint
    (disjoint_cross_same_fiberColors hc u w)]

/-- Local `r`-dynamic condition at `(u, w)` in `G.lexProd H` expressed via cross-fiber and
same-fiber neighbor color cardinalities. -/
theorem isRDynamicAt_lexProd_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableEq C] {r : ℕ} {c : V × W → C}
    (hc : IsProperColoring (G.lexProd H) c) (u : V) (w : W) :
    (G.lexProd H).IsRDynamicAt r c (u, w) ↔
      min r (Fintype.card W * G.degree u + H.degree w) ≤
        ((G.neighborFinset u).biUnion (fiberColors c)).card +
          ((H.neighborFinset w).image (fun w' ↦ c (u, w'))).card := by
  classical
  rw [isRDynamicAt_iff_card_image, degree_lexProd G H (u, w),
    card_image_neighborFinset_lexProd hc u w]

/-- Cross-fiber lower bound: if `c` is `r`-dynamic on `G.lexProd H`, then at any `(u, w)` the
adjacent fibers of `u` contribute at least `min r (|W| * G.degree u + H.degree w) - H.degree w`
colors. -/
theorem card_biUnion_fiberColors_ge {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableEq C] {r : ℕ} {c : V × W → C}
    (hc : (G.lexProd H).IsRDynamicColoring r c) (u : V) (w : W) :
    min r (Fintype.card W * G.degree u + H.degree w) - H.degree w ≤
      ((G.neighborFinset u).biUnion (fiberColors c)).card := by
  have hat := (isRDynamicAt_lexProd_iff hc.isProperColoring u w).mp (hc.at (u, w))
  have hle : ((H.neighborFinset w).image (fun w' ↦ c (u, w'))).card ≤ H.degree w :=
    Finset.card_image_le.trans_eq (by rw [card_neighborFinset_eq_degree])
  omega

/-- Leaf fiber lower bound: if `H.degree w = 1` and `c` is `r`-dynamic on `G.lexProd H`, then
adjacent fibers of `u` contribute at least `min r (|W| * G.degree u + 1) - 1` colors. -/
theorem card_biUnion_fiberColors_ge_of_degree_one {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableEq C] {r : ℕ} {c : V × W → C}
    (hc : (G.lexProd H).IsRDynamicColoring r c) {u : V} {w : W} (hw : H.degree w = 1) :
    min r (Fintype.card W * G.degree u + 1) - 1 ≤
      ((G.neighborFinset u).biUnion (fiberColors c)).card := by
  have h := card_biUnion_fiberColors_ge hc u w
  rwa [hw] at h

end FiberColors

end SimpleGraph
