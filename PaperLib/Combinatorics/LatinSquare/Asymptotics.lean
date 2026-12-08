module

public import PaperLib.Combinatorics.LatinSquare.Basic
public import PaperLib.Combinatorics.LatinSquare.CriticalSet
public import PaperLib.Combinatorics.MatchingEnumeration.RegularMatching
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Asymptotics of Latin Square Enumeration

This module develops the row-by-row enumeration theory and van Lint–Wilson asymptotic formula
`L(n)^{1 / n^2} ~ e^{-2} * n` (`n → ∞`) for finite Latin squares inside `namespace LatinSquare`,
combining the bipartite row-extension graph with the Egorychev–Falikman / van der Waerden permanent
lower bound and the Brégman–Minc perfect-matching upper bound from
`PaperLib.Combinatorics.MatchingEnumeration.RegularMatching`:

1. **Latin rectangle and square counts (`LatinSquare.rectangleCount`, `LatinSquare.count`)**:
   cardinalities of `r × n` Latin rectangles and bundled `LatinSquare (Fin n)`, exact equivalences
   `LatinSquare.equivSubtype` and `LatinSquare.count_eq_rectangleCount`, positivity for `r ≤ n`,
   and exact base cases (`r = 0`, `r = 1`, and `n = 0, 1, 2`).
2. **Bipartite row-extension graph (`LatinSquare.extensionGraph`)**: the `(n - r)`-regular balanced
   bipartite graph on `Fin n ⊕ Fin n` encoding valid symbols for row `r + 1`, bijection between
   single-row extension fibers and perfect matchings
   (`LatinSquare.card_extension_fiber_eq_perfectMatchingCount`), one-step recurrence bounds, and
   telescoping product bounds `LatinSquare.prod_minBipartitePerfectMatchings_le_count` and
   `LatinSquare.count_le_prod_maxBipartitePerfectMatchings`.
3. **Explicit finite bounds and main asymptotic (`LatinSquare.exp_neg_two_mul_pow_le_count`,
   `LatinSquare.count_le_rpow_harmonic_mul`, `LatinSquare.count_rpow_isEquivalent`)**: explicit
   bounds `(e^{-2} n)^{n^2} ≤ L(n) ≤ (e √n)^{n(1 + H_n)} (e^{-2} n)^{n^2}` for `n ≥ 1`, and the
   asymptotic equivalence `L(n)^{1 / n^2} ~ e^{-2} n` as `n → ∞`.

## Main declarations

- `LatinSquare.rectangleCount`, `LatinSquare.rectangleCount_def`,
  `LatinSquare.rectangleCount_zero_left`, `LatinSquare.rectangleCount_one_left`,
  `LatinSquare.rectangleCount_pos`: enumeration of `r × n` Latin rectangles.
- `LatinSquare.equivSubtype`, `LatinSquare.count`, `LatinSquare.count_def`,
  `LatinSquare.count_eq_rectangleCount`, `LatinSquare.count_pos`, `LatinSquare.count_zero`,
  `LatinSquare.count_one`, `LatinSquare.count_two`: enumeration and base cases for
  `LatinSquare (Fin n)`.
- `LatinSquare.extensionGraph`, `LatinSquare.isBipartiteWith_extensionGraph`,
  `LatinSquare.isRegularOfDegree_extensionGraph`,
  `LatinSquare.card_extension_fiber_eq_perfectMatchingCount`,
  `LatinSquare.rectangleCount_mul_minBipartitePerfectMatchings_le`,
  `LatinSquare.rectangleCount_le_mul_maxBipartitePerfectMatchings`,
  `LatinSquare.prod_minBipartitePerfectMatchings_le_count`,
  `LatinSquare.count_le_prod_maxBipartitePerfectMatchings`: bipartite extension graph and matching
  product bounds.
- `LatinSquare.exp_neg_two_mul_pow_le_count`, `LatinSquare.count_le_rpow_harmonic_mul`,
  `LatinSquare.count_rpow_isEquivalent`: explicit finite exponential bounds and the asymptotic
  formula `L(n)^{1 / n^2} ~ e^{-2} n`.
-/

@[expose] public section

open scoped Asymptotics Finset Topology

namespace LatinSquare

/-! ### Latin rectangle and square enumeration counts -/

section Counts

/-- The number `L(r, n)` of `r × n` Latin rectangles over `Fin n`. -/
noncomputable def rectangleCount (r n : ℕ) : ℕ :=
  Nat.card {R : Fin r → Fin n → Fin n // IsLatinRectangle R}

/-- Definitional unfolding of `LatinSquare.rectangleCount`. -/
lemma rectangleCount_def (r n : ℕ) :
    rectangleCount r n = Nat.card {R : Fin r → Fin n → Fin n // IsLatinRectangle R} := rfl

/-- There is a unique `0 × n` Latin rectangle for every `n : ℕ`. -/
@[simp]
theorem rectangleCount_zero_left (n : ℕ) : rectangleCount 0 n = 1 := by
  rw [rectangleCount_def]
  let _ : Nonempty {R : Fin 0 → Fin n → Fin n // IsLatinRectangle R} :=
    ⟨⟨Fin.elim0, ⟨fun i ↦ i.elim0, fun _ i₁ i₂ _ ↦ Subsingleton.elim i₁ i₂⟩⟩⟩
  let _ : Subsingleton {R : Fin 0 → Fin n → Fin n // IsLatinRectangle R} :=
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ ↦ Subtype.ext (funext fun i ↦ i.elim0)⟩
  exact Nat.card_unique

/-- The `1 × n` Latin rectangles over `Fin n` are in bijection with permutations of `Fin n`,
so `LatinSquare.rectangleCount 1 n = n!`. -/
@[simp]
theorem rectangleCount_one_left (n : ℕ) : rectangleCount 1 n = n.factorial := by
  rw [rectangleCount_def]
  let e : {R : Fin 1 → Fin n → Fin n // IsLatinRectangle R} ≃ Equiv.Perm (Fin n) :=
    { toFun := fun ⟨R, hR⟩ ↦ Equiv.ofBijective (R 0) (Finite.injective_iff_bijective.mp (hR.1 0))
      invFun := fun σ ↦ ⟨fun _ ↦ σ,
        ⟨fun _ ↦ σ.injective, fun _ i₁ i₂ _ ↦ Subsingleton.elim i₁ i₂⟩⟩
      left_inv := fun ⟨R, _⟩ ↦ Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i]; rfl)
      right_inv := fun σ ↦ Equiv.ext fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- Whenever `r ≤ n`, there exists at least one `r × n` Latin rectangle over `Fin n`. -/
theorem rectangleCount_pos {r n : ℕ} (hr : r ≤ n) : 0 < rectangleCount r n := by
  rcases n with _ | m
  · have hr0 : r = 0 := Nat.le_zero.mp hr
    subst hr0
    simp
  · rw [rectangleCount_def]
    let R : Fin r → Fin (m + 1) → Fin (m + 1) :=
      (add (Fin (m + 1)) : Fin (m + 1) → Fin (m + 1) → Fin (m + 1)) ∘ Fin.castLE hr
    have hR : IsLatinRectangle R :=
      (add (Fin (m + 1))).isLatinRectangle.comp_injective (Fin.castLE_injective hr)
    have hne : Nonempty {R : Fin r → Fin (m + 1) → Fin (m + 1) // IsLatinRectangle R} :=
      ⟨⟨R, hR⟩⟩
    exact Nat.card_pos

/-- Canonical equivalence between `LatinSquare α` and `{L : α → α → α // IsLatinSquare L}`. -/
def equivSubtype (α : Type*) : LatinSquare α ≃ {L : α → α → α // IsLatinSquare L} where
  toFun L := ⟨L, L.isLatinSquare⟩
  invFun L := ⟨L.1, L.2.1, L.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `LatinSquare.equivSubtype`. -/
lemma equivSubtype_def (α : Type*) :
    equivSubtype α =
      ⟨fun L ↦ ⟨L, L.isLatinSquare⟩, fun L ↦ ⟨L.1, L.2.1, L.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :=
  rfl

/-- Evaluating `LatinSquare.equivSubtype α L` as a binary function recovers `L`. -/
@[simp, grind =]
lemma equivSubtype_apply {α : Type*} (L : LatinSquare α) :
    (equivSubtype α L : α → α → α) = L := rfl

/-- Evaluating `(LatinSquare.equivSubtype α).symm L` at `(i, j)` returns `L.1 i j`. -/
@[simp, grind =]
lemma equivSubtype_symm_apply {α : Type*}
    (L : {L : α → α → α // IsLatinSquare L}) (i j : α) :
    (equivSubtype α).symm L i j = L.1 i j := rfl

/-- The number `L(n)` of Latin squares of order `n` on `Fin n`. -/
noncomputable def count (n : ℕ) : ℕ :=
  Nat.card (LatinSquare (Fin n))

/-- Definitional unfolding of `LatinSquare.count`. -/
lemma count_def (n : ℕ) :
    count n = Nat.card (LatinSquare (Fin n)) := rfl

/-- The number of order-`n` Latin squares equals the number of `n × n` Latin rectangles over
`Fin n`. -/
theorem count_eq_rectangleCount (n : ℕ) :
    count n = rectangleCount n n := by
  rw [count_def, rectangleCount_def]
  have e : LatinSquare (Fin n) ≃ {R : Fin n → Fin n → Fin n // IsLatinRectangle R} :=
    (equivSubtype (Fin n)).trans
      (Equiv.subtypeEquivRight fun _ ↦ isLatinSquare_iff_isLatinRectangle)
  exact Nat.card_congr e

/-- There exists at least one Latin square of every order `n : ℕ`. -/
theorem count_pos (n : ℕ) : 0 < count n := by
  rw [count_eq_rectangleCount]
  exact rectangleCount_pos le_rfl

/-- There is a unique Latin square of order `0`. -/
@[simp]
theorem count_zero : count 0 = 1 := by
  rw [count_eq_rectangleCount, rectangleCount_zero_left]

/-- There is a unique Latin square of order `1`. -/
@[simp]
theorem count_one : count 1 = 1 := by
  rw [count_eq_rectangleCount, rectangleCount_one_left, Nat.factorial_one]

/-- There are exactly `2` Latin squares of order `2`. -/
theorem count_two : count 2 = 2 := by
  rw [count_def]
  let mkTwo (s : Fin 2) : LatinSquare (Fin 2) :=
    ⟨fun i j ↦ i + j + s,
      fun i ↦ ((Equiv.addLeft i).trans (Equiv.addRight s)).bijective,
      fun j ↦ ((Equiv.addRight j).trans (Equiv.addRight s)).bijective⟩
  let e : LatinSquare (Fin 2) ≃ Fin 2 :=
    { toFun := fun L ↦ L 0 0
      invFun := mkTwo
      left_inv := fun L ↦ by
        ext i j
        have h01 : L 0 1 ≠ L 0 0 := (L.row_injective 0).ne (by decide)
        have h10 : L 1 0 ≠ L 0 0 := (L.col_injective 0).ne (by decide)
        have h11 : L 1 1 ≠ L 1 0 := (L.row_injective 1).ne (by decide)
        fin_cases i <;> fin_cases j <;> simp [mkTwo] <;> omega
      right_inv := fun s ↦ by simp [mkTwo] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

end Counts

/-! ### Bipartite row-extension graph and matching product bounds -/

section ExtensionGraph

/-- The bipartite row-extension graph of an `r × n` array `R : Fin r → Fin n → Fin n` on
`Fin n ⊕ Fin n`, where column `.inl j` is adjacent to symbol `.inr s` iff symbol `s` has not yet
appeared in column `j` of `R`. -/
def extensionGraph {r n : ℕ} (R : Fin r → Fin n → Fin n) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj u v := match u, v with
    | .inl j, .inr s => ∀ i : Fin r, R i j ≠ s
    | .inr s, .inl j => ∀ i : Fin r, R i j ≠ s
    | _, _ => False
  symm.symm u v h := by cases u <;> cases v <;> exact h
  loopless.irrefl u h := by cases u <;> exact h

/-- Definitional unfolding of `LatinSquare.extensionGraph`. -/
lemma extensionGraph_def {r n : ℕ} (R : Fin r → Fin n → Fin n) :
    extensionGraph R =
      { Adj := fun u v ↦ match u, v with
          | .inl j, .inr s => ∀ i : Fin r, R i j ≠ s
          | .inr s, .inl j => ∀ i : Fin r, R i j ≠ s
          | _, _ => False
        symm := (extensionGraph R).symm
        loopless := (extensionGraph R).loopless } := rfl

/-- Column `.inl j` and symbol `.inr s` are adjacent iff `s` does not occur in column `j`. -/
@[simp, grind =]
theorem extensionGraph_adj_inl_inr {r n : ℕ} (R : Fin r → Fin n → Fin n) (j s : Fin n) :
    (extensionGraph R).Adj (.inl j) (.inr s) ↔ ∀ i : Fin r, R i j ≠ s := Iff.rfl

/-- Symbol `.inr s` and column `.inl j` are adjacent iff `s` does not occur in column `j`. -/
@[simp, grind =]
theorem extensionGraph_adj_inr_inl {r n : ℕ} (R : Fin r → Fin n → Fin n) (s j : Fin n) :
    (extensionGraph R).Adj (.inr s) (.inl j) ↔ ∀ i : Fin r, R i j ≠ s := Iff.rfl

/-- No two column vertices are adjacent in `LatinSquare.extensionGraph R`. -/
@[simp]
theorem extensionGraph_adj_inl_inl {r n : ℕ} (R : Fin r → Fin n → Fin n) (j₁ j₂ : Fin n) :
    ¬ (extensionGraph R).Adj (.inl j₁) (.inl j₂) := id

/-- No two symbol vertices are adjacent in `LatinSquare.extensionGraph R`. -/
@[simp]
theorem extensionGraph_adj_inr_inr {r n : ℕ} (R : Fin r → Fin n → Fin n) (s₁ s₂ : Fin n) :
    ¬ (extensionGraph R).Adj (.inr s₁) (.inr s₂) := id

/-- Decidable adjacency instance for `LatinSquare.extensionGraph`. -/
instance instDecidableRelExtensionGraphAdj {r n : ℕ} (R : Fin r → Fin n → Fin n) :
    DecidableRel (extensionGraph R).Adj := fun u v ↦ by
  cases u <;> cases v <;> dsimp [extensionGraph] <;> infer_instance

/-- `LatinSquare.extensionGraph R` is bipartite with parts `Set.range Sum.inl` and
`Set.range Sum.inr`. -/
theorem isBipartiteWith_extensionGraph {r n : ℕ} (R : Fin r → Fin n → Fin n) :
    (extensionGraph R).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
  refine ⟨Set.disjoint_left.mpr ?_, fun u v hadj ↦ ?_⟩
  · rintro _ ⟨_, rfl⟩ ⟨_, h⟩; exact Sum.inl_ne_inr h.symm
  · cases u <;> cases v
    · exact False.elim hadj
    · exact Or.inl ⟨Set.mem_range_self _, Set.mem_range_self _⟩
    · exact Or.inr ⟨Set.mem_range_self _, Set.mem_range_self _⟩
    · exact False.elim hadj

/-- If `R : Fin r → Fin n → Fin n` is a Latin rectangle, then `LatinSquare.extensionGraph R` is
`(n - r)`-regular on both vertex parts. -/
theorem isRegularOfDegree_extensionGraph {r n : ℕ} {R : Fin r → Fin n → Fin n}
    (hR : IsLatinRectangle R) :
    (extensionGraph R).IsRegularOfDegree (n - r) := by
  intro u
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  cases u with
  | inl j =>
    let used : Finset (Fin n) := Finset.univ.image (fun i : Fin r ↦ R i j)
    have hused_card : used.card = r := by
      rw [Finset.card_image_of_injective _ (hR.col_injective j), Finset.card_univ, Fintype.card_fin]
    have hnb : (extensionGraph R).neighborFinset (.inl j) =
        (Finset.univ \ used).map Function.Embedding.inr := by
      ext v
      cases v with
      | inl j' => simp
      | inr s =>
        simp [used, SimpleGraph.mem_neighborFinset]
    rw [hnb, Finset.card_map, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin, hused_card]
  | inr s =>
    let rowBij (i : Fin r) : Equiv.Perm (Fin n) :=
      Equiv.ofBijective (R i) (Finite.injective_iff_bijective.mp (hR.row_injective i))
    let hitCol : Fin r → Fin n := fun i ↦ (rowBij i).symm s
    have hhitCol_inj : Function.Injective hitCol := fun i₁ i₂ h ↦ by
      have h1 : R i₁ (hitCol i₁) = s := (rowBij i₁).apply_symm_apply s
      have h2 : R i₂ (hitCol i₂) = s := (rowBij i₂).apply_symm_apply s
      rw [h] at h1
      exact hR.col_injective (hitCol i₂) (h1.trans h2.symm)
    let usedCols : Finset (Fin n) := Finset.univ.image hitCol
    have husedCols_card : usedCols.card = r := by
      rw [Finset.card_image_of_injective _ hhitCol_inj, Finset.card_univ, Fintype.card_fin]
    have hmem_usedCols : ∀ j : Fin n, j ∈ usedCols ↔ ∃ i : Fin r, R i j = s := fun j ↦ by
      simp only [usedCols, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi ▸ (rowBij i).apply_symm_apply s⟩, fun ⟨i, hi⟩ ↦ ⟨i, ?_⟩⟩
      exact (rowBij i).symm_apply_eq.mpr hi.symm
    have hnb : (extensionGraph R).neighborFinset (.inr s) =
        (Finset.univ \ usedCols).map Function.Embedding.inl := by
      ext v
      cases v with
      | inl j =>
        simp [SimpleGraph.mem_neighborFinset, hmem_usedCols j]
      | inr s' => simp
    rw [hnb, Finset.card_map, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin, husedCols_card]

private noncomputable def extensionFiberEquivBipartitePerm {r n : ℕ}
    (R : {R : Fin r → Fin n → Fin n // IsLatinRectangle R}) :
    {R' : {R' : Fin (r + 1) → Fin n → Fin n // IsLatinRectangle R'} //
        (fun i ↦ R'.1 i.castSucc) = R.1} ≃
      {g : Fin n ≃ Fin n // ∀ j : Fin n, (extensionGraph R.1).Adj (.inl j) (.inr (g j))} where
  toFun := fun ⟨⟨R', hR'⟩, hEq⟩ ↦
    ⟨Equiv.ofBijective (R' (Fin.last r))
        (Finite.injective_iff_bijective.mp (hR'.row_injective (Fin.last r))),
      fun j i hij ↦ by
        have hij' : R' i.castSucc j = R' (Fin.last r) j :=
          (congrFun (congrFun hEq i) j).trans hij
        exact Fin.castSucc_ne_last i (hR'.col_injective j hij')⟩
  invFun := fun ⟨g, hg⟩ ↦
    ⟨⟨Fin.snoc R.1 g,
        ⟨fun k ↦ by
          cases k using Fin.lastCases with
          | cast i => simpa [Fin.snoc_castSucc] using R.2.row_injective i
          | last => simpa [Fin.snoc_last] using g.injective,
         fun j k₁ k₂ hk ↦ by
          cases k₁ using Fin.lastCases with
          | cast i₁ =>
            cases k₂ using Fin.lastCases with
            | cast i₂ =>
              simp only [Fin.snoc_castSucc] at hk
              exact congrArg Fin.castSucc (R.2.col_injective j hk)
            | last =>
              simp only [Fin.snoc_castSucc, Fin.snoc_last] at hk
              exact False.elim ((extensionGraph_adj_inl_inr R.1 j (g j)).mp (hg j) i₁ hk)
          | last =>
            cases k₂ using Fin.lastCases with
            | cast i₂ =>
              simp only [Fin.snoc_castSucc, Fin.snoc_last] at hk
              exact False.elim ((extensionGraph_adj_inl_inr R.1 j (g j)).mp (hg j) i₂ hk.symm)
            | last => rfl⟩⟩,
      funext fun i ↦ by simp [Fin.snoc_castSucc]⟩
  left_inv := fun ⟨⟨R', _⟩, hEq⟩ ↦ by
    apply Subtype.ext
    apply Subtype.ext
    have hinit : Fin.init R' = R.1 := hEq
    simp [← hinit]
  right_inv := fun ⟨g, _⟩ ↦ by
    apply Subtype.ext
    ext j
    simp

private def sumRangeEquivBipartitePerm {r n : ℕ} (R : Fin r → Fin n → Fin n) :
    {f : Set.range (Sum.inl : Fin n → Fin n ⊕ Fin n) ≃
        Set.range (Sum.inr : Fin n → Fin n ⊕ Fin n) //
      ∀ x : Set.range (Sum.inl : Fin n → Fin n ⊕ Fin n),
        (extensionGraph R).Adj x.1 (f x).1} ≃
      {g : Fin n ≃ Fin n // ∀ j : Fin n, (extensionGraph R).Adj (.inl j) (.inr (g j))} :=
  let eInl : Fin n ≃ Set.range (Sum.inl : Fin n → Fin n ⊕ Fin n) :=
    { toFun := fun j ↦ ⟨.inl j, j, rfl⟩
      invFun := fun ⟨u, hu⟩ ↦ match u, hu with
        | .inl j, _ => j
        | .inr _, h => False.elim (by obtain ⟨j, hj⟩ := h; exact Sum.inl_ne_inr hj)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨u, hu⟩ ↦ match u, hu with
        | .inl _, _ => rfl
        | .inr _, h => False.elim (by obtain ⟨j, hj⟩ := h; exact Sum.inl_ne_inr hj) }
  let eInr : Fin n ≃ Set.range (Sum.inr : Fin n → Fin n ⊕ Fin n) :=
    { toFun := fun s ↦ ⟨.inr s, s, rfl⟩
      invFun := fun ⟨v, hv⟩ ↦ match v, hv with
        | .inr s, _ => s
        | .inl _, h => False.elim (by obtain ⟨s, hs⟩ := h; exact Sum.inr_ne_inl hs)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨v, hv⟩ ↦ match v, hv with
        | .inr _, _ => rfl
        | .inl _, h => False.elim (by obtain ⟨s, hs⟩ := h; exact Sum.inr_ne_inl hs) }
  { toFun := fun ⟨f, hf⟩ ↦ ⟨(eInl.trans f).trans eInr.symm, fun j ↦ by
      have hfj := hf (eInl j)
      have he : (f (eInl j)).1 = Sum.inr (eInr.symm (f (eInl j))) :=
        (congrArg Subtype.val (eInr.apply_symm_apply (f (eInl j)))).symm
      rw [he] at hfj
      exact hfj⟩
    invFun := fun ⟨g, hg⟩ ↦ ⟨(eInl.symm.trans g).trans eInr, fun ⟨u, hu⟩ ↦ by
      rcases hu with ⟨j, rfl⟩
      simpa [eInl, eInr] using hg j⟩
    left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (Equiv.ext fun x ↦ by simp)
    right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (Equiv.ext fun j ↦ by simp) }

/-- The number of ways to extend an `r × n` Latin rectangle `R` by one row equals the number of
perfect matchings of `LatinSquare.extensionGraph R`. -/
theorem card_extension_fiber_eq_perfectMatchingCount {r n : ℕ}
    (R : {R : Fin r → Fin n → Fin n // IsLatinRectangle R}) :
    Nat.card {R' : {R' : Fin (r + 1) → Fin n → Fin n // IsLatinRectangle R'} //
        (fun i ↦ R'.1 i.castSucc) = R.1} =
      (extensionGraph R.1).perfectMatchingCount := by
  have hcov : (Set.range (Sum.inl : Fin n → Fin n ⊕ Fin n)) ∪
      (Set.range (Sum.inr : Fin n → Fin n ⊕ Fin n)) = Set.univ := by
    ext u; cases u <;> simp
  rw [(isBipartiteWith_extensionGraph R.1).perfectMatchingCount_eq_natCard_bipartiteEquiv hcov]
  exact Nat.card_congr
    ((extensionFiberEquivBipartitePerm R).trans (sumRangeEquivBipartitePerm R.1).symm)

private lemma isBipartiteWith_finset_extensionGraph {r n : ℕ} (R : Fin r → Fin n → Fin n) :
    (extensionGraph R).IsBipartiteWith
      ((Finset.univ.map Function.Embedding.inl : Finset (Fin n ⊕ Fin n)) : Set (Fin n ⊕ Fin n))
      ((Finset.univ.map Function.Embedding.inr : Finset (Fin n ⊕ Fin n)) :
        Set (Fin n ⊕ Fin n)) := by
  convert isBipartiteWith_extensionGraph R using 1 <;> (ext u; cases u <;> simp)

private lemma finset_inl_union_inr (n : ℕ) :
    (Finset.univ.map Function.Embedding.inl : Finset (Fin n ⊕ Fin n)) ∪
      Finset.univ.map Function.Embedding.inr = Finset.univ := by
  ext u; cases u <;> simp

private lemma rectangleCount_succ_eq_sum (r n : ℕ)
    [Fintype {R : Fin r → Fin n → Fin n // IsLatinRectangle R}] :
    rectangleCount (r + 1) n =
      ∑ R : {R : Fin r → Fin n → Fin n // IsLatinRectangle R},
        (extensionGraph R.1).perfectMatchingCount := by
  classical
  let _ : Fintype {R' : Fin (r + 1) → Fin n → Fin n // IsLatinRectangle R'} :=
    Fintype.ofFinite _
  let _ : ∀ R : {R : Fin r → Fin n → Fin n // IsLatinRectangle R},
      Fintype {R' : {R' : Fin (r + 1) → Fin n → Fin n // IsLatinRectangle R'} //
        (fun i ↦ R'.1 i.castSucc) = R.1} := fun _ ↦ Fintype.ofFinite _
  rw [rectangleCount_def]
  let proj : {R' : Fin (r + 1) → Fin n → Fin n // IsLatinRectangle R'} →
      {R : Fin r → Fin n → Fin n // IsLatinRectangle R} :=
    fun R' ↦ ⟨fun i ↦ R'.1 i.castSucc, R'.2.comp_injective (Fin.castSucc_injective r)⟩
  let sigmaEquiv :
      (Σ R : {R : Fin r → Fin n → Fin n // IsLatinRectangle R},
        {R' : {R' : Fin (r + 1) → Fin n → Fin n // IsLatinRectangle R'} //
          (fun i ↦ R'.1 i.castSucc) = R.1}) ≃
        {R' : Fin (r + 1) → Fin n → Fin n // IsLatinRectangle R'} :=
    (Equiv.sigmaCongrRight fun R ↦ Equiv.subtypeEquivRight fun R' ↦ by
      simp [proj, Subtype.ext_iff]).trans (Equiv.sigmaFiberEquiv proj)
  rw [← Nat.card_congr sigmaEquiv, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  rw [← Nat.card_eq_fintype_card, card_extension_fiber_eq_perfectMatchingCount R]

/-- Single-row extension lower bound: extending `r × n` Latin rectangles to `(r + 1) × n` Latin
rectangles multiplies the count by at least `SimpleGraph.minBipartitePerfectMatchings n (n - r)`. -/
theorem rectangleCount_mul_minBipartitePerfectMatchings_le (r n : ℕ) :
    rectangleCount r n * SimpleGraph.minBipartitePerfectMatchings n (n - r) ≤
      rectangleCount (r + 1) n := by
  let _ : Fintype {R : Fin r → Fin n → Fin n // IsLatinRectangle R} := Fintype.ofFinite _
  rw [rectangleCount_succ_eq_sum]
  have hconst : rectangleCount r n * SimpleGraph.minBipartitePerfectMatchings n (n - r) =
      ∑ _R : {R : Fin r → Fin n → Fin n // IsLatinRectangle R},
        SimpleGraph.minBipartitePerfectMatchings n (n - r) := by
    rw [rectangleCount_def, Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
  rw [hconst]
  refine Finset.sum_le_sum fun R _ ↦ ?_
  exact (isBipartiteWith_finset_extensionGraph R.1).minBipartitePerfectMatchings_le
    (finset_inl_union_inr n) (by simp) (by simp) (isRegularOfDegree_extensionGraph R.2)

/-- Single-row extension upper bound: extending `r × n` Latin rectangles to `(r + 1) × n` Latin
rectangles multiplies the count by at most `SimpleGraph.maxBipartitePerfectMatchings n (n - r)`. -/
theorem rectangleCount_le_mul_maxBipartitePerfectMatchings (r n : ℕ) :
    rectangleCount (r + 1) n ≤
      rectangleCount r n * SimpleGraph.maxBipartitePerfectMatchings n (n - r) := by
  let _ : Fintype {R : Fin r → Fin n → Fin n // IsLatinRectangle R} := Fintype.ofFinite _
  rw [rectangleCount_succ_eq_sum]
  have hconst : rectangleCount r n * SimpleGraph.maxBipartitePerfectMatchings n (n - r) =
      ∑ _R : {R : Fin r → Fin n → Fin n // IsLatinRectangle R},
        SimpleGraph.maxBipartitePerfectMatchings n (n - r) := by
    rw [rectangleCount_def, Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
  rw [hconst]
  refine Finset.sum_le_sum fun R _ ↦ ?_
  exact (isBipartiteWith_finset_extensionGraph R.1).le_maxBipartitePerfectMatchings
    (finset_inl_union_inr n) (by simp) (by simp) (isRegularOfDegree_extensionGraph R.2)

private lemma insert_sub_succ_Ioc {k n : ℕ} (hk : k + 1 ≤ n) :
    Finset.Ioc (n - (k + 1)) n = insert (n - k) (Finset.Ioc (n - k) n) := by
  ext d
  simp only [Finset.mem_Ioc, Finset.mem_insert]
  omega

private lemma prod_Ioc_min_le_rectangleCount (n : ℕ) :
    ∀ k ≤ n, ∏ d ∈ Finset.Ioc (n - k) n, SimpleGraph.minBipartitePerfectMatchings n d ≤
      rectangleCount k n := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    rw [insert_sub_succ_Ioc hk, Finset.prod_insert (by simp)]
    calc
      SimpleGraph.minBipartitePerfectMatchings n (n - k) *
          ∏ d ∈ Finset.Ioc (n - k) n, SimpleGraph.minBipartitePerfectMatchings n d
        = (∏ d ∈ Finset.Ioc (n - k) n, SimpleGraph.minBipartitePerfectMatchings n d) *
            SimpleGraph.minBipartitePerfectMatchings n (n - k) := mul_comm _ _
      _ ≤ rectangleCount k n * SimpleGraph.minBipartitePerfectMatchings n (n - k) :=
          Nat.mul_le_mul_right _ (ih hk')
      _ ≤ rectangleCount (k + 1) n :=
          rectangleCount_mul_minBipartitePerfectMatchings_le k n

private lemma rectangleCount_le_prod_Ioc_max (n : ℕ) :
    ∀ k ≤ n, rectangleCount k n ≤
      ∏ d ∈ Finset.Ioc (n - k) n, SimpleGraph.maxBipartitePerfectMatchings n d := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    rw [insert_sub_succ_Ioc hk, Finset.prod_insert (by simp)]
    calc
      rectangleCount (k + 1) n
        ≤ rectangleCount k n * SimpleGraph.maxBipartitePerfectMatchings n (n - k) :=
          rectangleCount_le_mul_maxBipartitePerfectMatchings k n
      _ ≤ (∏ d ∈ Finset.Ioc (n - k) n, SimpleGraph.maxBipartitePerfectMatchings n d) *
            SimpleGraph.maxBipartitePerfectMatchings n (n - k) :=
          Nat.mul_le_mul_right _ (ih hk')
      _ = SimpleGraph.maxBipartitePerfectMatchings n (n - k) *
            ∏ d ∈ Finset.Ioc (n - k) n, SimpleGraph.maxBipartitePerfectMatchings n d :=
          mul_comm _ _

/-- Product lower bound on `LatinSquare.count n` in terms of extremal regular bipartite perfect
matching counts. -/
theorem prod_minBipartitePerfectMatchings_le_count (n : ℕ) :
    ∏ d ∈ Finset.Icc 1 n, SimpleGraph.minBipartitePerfectMatchings n d ≤ count n := by
  rw [count_eq_rectangleCount]
  have hIcc : Finset.Icc 1 n = Finset.Ioc (n - n) n := by
    ext d; simp; omega
  rw [hIcc]
  exact prod_Ioc_min_le_rectangleCount n n le_rfl

/-- Product upper bound on `LatinSquare.count n` in terms of extremal regular bipartite perfect
matching counts. -/
theorem count_le_prod_maxBipartitePerfectMatchings (n : ℕ) :
    count n ≤ ∏ d ∈ Finset.Icc 1 n, SimpleGraph.maxBipartitePerfectMatchings n d := by
  rw [count_eq_rectangleCount]
  have hIcc : Finset.Icc 1 n = Finset.Ioc (n - n) n := by
    ext d; simp; omega
  rw [hIcc]
  exact rectangleCount_le_prod_Ioc_max n n le_rfl

end ExtensionGraph

/-! ### Explicit finite bounds and van Lint–Wilson asymptotics -/

section Asymptotics

private lemma div_exp_pow_le_factorial_aux (d : ℕ) :
    ((d : ℝ) / Real.exp 1) ^ d ≤ (d.factorial : ℝ) := by
  rcases d with _ | m
  · simp
  · have hpi : (1 : ℝ) ≤ 2 * Real.pi * ((m + 1 : ℕ) : ℝ) := by
      have h2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
    have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * ((m + 1 : ℕ) : ℝ)) := by
      simpa using Real.sqrt_le_sqrt hpi
    calc
      (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)
          = 1 * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := (one_mul _).symm
      _ ≤ Real.sqrt (2 * Real.pi * ((m + 1 : ℕ) : ℝ)) *
            (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by gcongr
      _ ≤ ((m + 1).factorial : ℝ) := Stirling.le_factorial_stirling (m + 1)

private lemma factorial_le_exp_mul_sqrt_mul_div_exp_pow {d : ℕ} (hd : 1 ≤ d) :
    (d.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt d * ((d : ℝ) / Real.exp 1) ^ d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd)
  have hanti : Stirling.stirlingSeq (m + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at hanti
  have hden : 0 < Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) *
      (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by positivity
  rw [div_le_iff₀ hden] at hanti
  refine hanti.trans_eq ?_
  rw [Real.sqrt_mul zero_le_two]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hs2]

private lemma prod_Icc_cast_eq_factorial (n : ℕ) :
    ∏ d ∈ Finset.Icc 1 n, (d : ℝ) = (n.factorial : ℝ) := by
  have hIcc : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := rfl
  rw [hIcc, ← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial]

private lemma prod_Icc_div_exp_pow (n : ℕ) :
    ∏ d ∈ Finset.Icc 1 n, ((d : ℝ) / Real.exp 1) ^ n =
      ((n.factorial : ℝ) / Real.exp 1 ^ n) ^ n := by
  rw [Finset.prod_pow, Finset.prod_div_distrib, prod_Icc_cast_eq_factorial, Finset.prod_const,
    Nat.card_Icc, Nat.add_sub_cancel]

private lemma div_exp_pow_div_exp_pow_eq (n : ℕ) :
    ((n : ℝ) / Real.exp 1) ^ n / Real.exp 1 ^ n = (Real.exp (-2) * (n : ℝ)) ^ n := by
  rw [← div_pow, div_div, ← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num, div_eq_mul_inv,
    ← Real.exp_neg, mul_comm]

/-- Explicit van der Waerden / Stirling finite lower bound on `LatinSquare.count n`:
for every `n ≥ 1`, `(exp (-2) * n) ^ (n ^ 2) ≤ LatinSquare.count n`. -/
theorem exp_neg_two_mul_pow_le_count {n : ℕ} (hn : 1 ≤ n) :
    (Real.exp (-2) * (n : ℝ)) ^ (n ^ 2) ≤ (count n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hstep1 :
      ∏ d ∈ Finset.Icc 1 n, ((d : ℝ) / Real.exp 1) ^ n ≤
        ∏ d ∈ Finset.Icc 1 n, (SimpleGraph.minBipartitePerfectMatchings n d : ℝ) := by
    refine Finset.prod_le_prod₀ (fun d _ ↦ by positivity) fun d hd ↦ ?_
    have hd_le : d ≤ n := (Finset.mem_Icc.mp hd).2
    have hvdw := SimpleGraph.factorial_mul_div_pow_le_minBipartitePerfectMatchings hd_le
    have hst := div_exp_pow_le_factorial_aux n
    have hmul : ((n : ℝ) / Real.exp 1) ^ n * ((d : ℝ) / (n : ℝ)) ^ n ≤
        (n.factorial : ℝ) * ((d : ℝ) / (n : ℝ)) ^ n := by gcongr
    have heq : ((n : ℝ) / Real.exp 1) ^ n * ((d : ℝ) / (n : ℝ)) ^ n =
        ((d : ℝ) / Real.exp 1) ^ n := by
      rw [← mul_pow]
      congr 1
      field_simp [hn_pos.ne']
    exact (heq ▸ hmul).trans hvdw
  have hstep2 :
      (Real.exp (-2) * (n : ℝ)) ^ (n ^ 2) ≤
        ∏ d ∈ Finset.Icc 1 n, ((d : ℝ) / Real.exp 1) ^ n := by
    rw [prod_Icc_div_exp_pow, sq, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ n
    rw [← div_exp_pow_div_exp_pow_eq]
    exact div_le_div_of_nonneg_right (div_exp_pow_le_factorial_aux n) (by positivity)
  have hprod_cast :
      (∏ d ∈ Finset.Icc 1 n, (SimpleGraph.minBipartitePerfectMatchings n d : ℝ)) ≤
        (count n : ℝ) := by
    exact_mod_cast prod_minBipartitePerfectMatchings_le_count n
  exact hstep2.trans (hstep1.trans hprod_cast)

/-- Explicit Brégman–Minc / Stirling finite upper bound on `LatinSquare.count n`:
for every `n ≥ 1`,
`LatinSquare.count n ≤ (exp 1 * √n) ^ (n * (1 + harmonic n)) * (exp (-2) * n) ^ (n ^ 2)`. -/
theorem count_le_rpow_harmonic_mul {n : ℕ} (hn : 1 ≤ n) :
    (count n : ℝ) ≤
      (Real.exp 1 * Real.sqrt n) ^ ((n : ℝ) * (1 + (harmonic n : ℝ))) *
        (Real.exp (-2) * (n : ℝ)) ^ (n ^ 2) := by
  have hprod_cast :
      (count n : ℝ) ≤
        ∏ d ∈ Finset.Icc 1 n, (SimpleGraph.maxBipartitePerfectMatchings n d : ℝ) := by
    exact_mod_cast count_le_prod_maxBipartitePerfectMatchings n
  let C : ℝ := Real.exp 1 * Real.sqrt n
  have hC_pos : 0 < C := by positivity
  have hstep1 :
      ∏ d ∈ Finset.Icc 1 n, (SimpleGraph.maxBipartitePerfectMatchings n d : ℝ) ≤
        ∏ d ∈ Finset.Icc 1 n, (C ^ ((n : ℝ) / (d : ℝ)) * ((d : ℝ) / Real.exp 1) ^ n) := by
    refine Finset.prod_le_prod₀ (fun d _ ↦ Nat.cast_nonneg _) fun d hd ↦ ?_
    obtain ⟨hd1, hd_le⟩ := Finset.mem_Icc.mp hd
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    have hbm := SimpleGraph.maxBipartitePerfectMatchings_le_factorial_rpow hd1 hd_le
    have hst : (d.factorial : ℝ) ≤ C * ((d : ℝ) / Real.exp 1) ^ d := by
      refine (factorial_le_exp_mul_sqrt_mul_div_exp_pow hd1).trans ?_
      have hsqrt_le : Real.sqrt d ≤ Real.sqrt n := Real.sqrt_le_sqrt (Nat.cast_le.mpr hd_le)
      dsimp only [C]
      gcongr
    have hrpow : (d.factorial : ℝ) ^ ((n : ℝ) / (d : ℝ)) ≤
        (C * ((d : ℝ) / Real.exp 1) ^ d) ^ ((n : ℝ) / (d : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hst (by positivity)
    have hsimp : (C * ((d : ℝ) / Real.exp 1) ^ d) ^ ((n : ℝ) / (d : ℝ)) =
        C ^ ((n : ℝ) / (d : ℝ)) * ((d : ℝ) / Real.exp 1) ^ n := by
      rw [Real.mul_rpow hC_pos.le (by positivity), ← Real.rpow_natCast ((d : ℝ) / Real.exp 1) d,
        ← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hd_pos.ne', Real.rpow_natCast]
    exact hbm.trans (hrpow.trans_eq hsimp)
  have hprod_C :
      ∏ d ∈ Finset.Icc 1 n, C ^ ((n : ℝ) / (d : ℝ)) = C ^ ((n : ℝ) * (harmonic n : ℝ)) := by
    have hsum : ∑ d ∈ Finset.Icc 1 n, (n : ℝ) / (d : ℝ) = (n : ℝ) * (harmonic n : ℝ) := by
      simp_rw [div_eq_mul_inv, ← Finset.mul_sum, harmonic_eq_sum_Icc, Rat.cast_sum,
        Rat.cast_inv, Rat.cast_natCast]
    rw [← hsum]
    clear hsum hstep1 hprod_cast
    induction Finset.Icc 1 n using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Real.rpow_add hC_pos]
  have hstep2 :
      ((n.factorial : ℝ) / Real.exp 1 ^ n) ^ n ≤
        C ^ (n : ℝ) * (Real.exp (-2) * (n : ℝ)) ^ (n ^ 2) := by
    have hfac : (n.factorial : ℝ) / Real.exp 1 ^ n ≤
        C * (Real.exp (-2) * (n : ℝ)) ^ n := by
      rw [← div_exp_pow_div_exp_pow_eq, mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
      exact factorial_le_exp_mul_sqrt_mul_div_exp_pow hn
    have hpow := pow_le_pow_left₀ (by positivity) hfac n
    refine hpow.trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast C n, ← pow_mul, sq]
  calc
    (count n : ℝ)
        ≤ ∏ d ∈ Finset.Icc 1 n, (SimpleGraph.maxBipartitePerfectMatchings n d : ℝ) := hprod_cast
    _ ≤ ∏ d ∈ Finset.Icc 1 n, (C ^ ((n : ℝ) / (d : ℝ)) * ((d : ℝ) / Real.exp 1) ^ n) := hstep1
    _ = (∏ d ∈ Finset.Icc 1 n, C ^ ((n : ℝ) / (d : ℝ))) *
          ∏ d ∈ Finset.Icc 1 n, ((d : ℝ) / Real.exp 1) ^ n := Finset.prod_mul_distrib
    _ = C ^ ((n : ℝ) * (harmonic n : ℝ)) * ((n.factorial : ℝ) / Real.exp 1 ^ n) ^ n := by
        rw [hprod_C, prod_Icc_div_exp_pow]
    _ ≤ C ^ ((n : ℝ) * (harmonic n : ℝ)) * (C ^ (n : ℝ) * (Real.exp (-2) * (n : ℝ)) ^ (n ^ 2)) :=
        mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ = C ^ ((n : ℝ) * (1 + (harmonic n : ℝ))) * (Real.exp (-2) * (n : ℝ)) ^ (n ^ 2) := by
        rw [← mul_assoc, ← Real.rpow_add hC_pos,
          show (n : ℝ) * (harmonic n : ℝ) + (n : ℝ) = (n : ℝ) * (1 + (harmonic n : ℝ)) by ring]

private lemma tendsto_harmonic_log_mul_div_atTop :
    Filter.Tendsto
      (fun n : ℕ ↦ ((1 + (harmonic n : ℝ)) / (n : ℝ)) * Real.log (Real.exp 1 * Real.sqrt n))
      Filter.atTop (𝓝 0) := by
  have hlog1 : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
      |>.congr (fun n ↦ by simp)
  have hlog_sqrt : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.sqrt n)
      Filter.atTop (𝓝 0) := by
    have h0 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    exact (h0.comp tendsto_natCast_atTop_atTop).congr fun n ↦ by
      simp [Real.sqrt_eq_rpow]
  have hlog2 : Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ))
      Filter.atTop (𝓝 0) := by
    have hsq : Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ) / Real.sqrt n) ^ 2)
        Filter.atTop (𝓝 ((0 : ℝ) ^ 2)) := hlog_sqrt.pow 2
    rw [zero_pow two_ne_zero] at hsq
    refine hsq.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [div_pow, Real.sq_sqrt hn0]
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hupper : Filter.Tendsto
      (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ) + 3 * (Real.log (n : ℝ) / (n : ℝ)) +
        (Real.log (n : ℝ)) ^ 2 / (n : ℝ))
      Filter.atTop (𝓝 0) := by
    simpa using (hinv.add (hlog1.const_mul 3)).add hlog2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hH : (0 : ℝ) ≤ (harmonic n : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      exact Finset.sum_nonneg fun _ _ ↦ by positivity
    have hlog_pos : 0 ≤ Real.log (Real.exp 1 * Real.sqrt n) := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne',
        Real.log_exp, Real.log_sqrt (Nat.cast_nonneg n)]
      have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
      linarith
    positivity
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hH_le : (harmonic n : ℝ) ≤ 1 + Real.log n := harmonic_le_one_add_log n
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have hH_nonneg : (0 : ℝ) ≤ (harmonic n : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      exact Finset.sum_nonneg fun _ _ ↦ by positivity
    have hlog_eq : Real.log (Real.exp 1 * Real.sqrt n) = 1 + Real.log n / 2 := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne',
        Real.log_exp, Real.log_sqrt (Nat.cast_nonneg n)]
    rw [hlog_eq]
    have h1 : 1 + (harmonic n : ℝ) ≤ 2 + Real.log n := by linarith
    have h2 : 1 + Real.log n / 2 ≤ 1 + Real.log n := by linarith
    have hmul : (1 + (harmonic n : ℝ)) * (1 + Real.log n / 2) ≤
        (2 + Real.log n) * (1 + Real.log n) :=
      mul_le_mul h1 h2 (by linarith) (by linarith)
    have hdiv : ((1 + (harmonic n : ℝ)) / (n : ℝ)) * (1 + Real.log n / 2) ≤
        ((2 + Real.log n) * (1 + Real.log n)) / (n : ℝ) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hmul (Nat.cast_nonneg n)
    refine hdiv.trans_eq ?_
    ring

/-- **van Lint–Wilson asymptotic formula for Latin square enumeration**:
`L(n)^{1 / n^2} ~ e^{-2} * n` as `n → ∞`. -/
theorem count_rpow_isEquivalent :
    (fun n : ℕ ↦ (count n : ℝ) ^ ((1 : ℝ) / (n : ℝ) ^ 2)) ~[Filter.atTop]
      fun n : ℕ ↦ Real.exp (-2) * (n : ℝ) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have htop : Filter.Tendsto
      (fun n : ℕ ↦ (Real.exp 1 * Real.sqrt n) ^ ((1 + (harmonic n : ℝ)) / (n : ℝ)))
      Filter.atTop (𝓝 1) := by
    have hexp : Filter.Tendsto
        (fun n : ℕ ↦ Real.exp (((1 + (harmonic n : ℝ)) / (n : ℝ)) *
          Real.log (Real.exp 1 * Real.sqrt n)))
        Filter.atTop (𝓝 (Real.exp 0)) :=
      Real.continuous_exp.tendsto 0 |>.comp tendsto_harmonic_log_mul_div_atTop
    rw [Real.exp_zero] at hexp
    refine hexp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hpos : 0 < Real.exp 1 * Real.sqrt n :=
      mul_pos (Real.exp_pos 1) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
    rw [Real.rpow_def_of_pos hpos, mul_comm]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have ha_pos : 0 < Real.exp (-2) * (n : ℝ) := mul_pos (Real.exp_pos (-2)) hn_pos
    have hlow := Real.rpow_le_rpow (by positivity)
      (exp_neg_two_mul_pow_le_count hn) (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2)
    have ha_rpow : ((Real.exp (-2) * (n : ℝ)) ^ (n ^ 2)) ^ ((1 : ℝ) / (n : ℝ) ^ 2) =
        Real.exp (-2) * (n : ℝ) := by
      rw [← Real.rpow_natCast (Real.exp (-2) * (n : ℝ)) (n ^ 2),
        ← Real.rpow_mul ha_pos.le, Nat.cast_pow, mul_one_div_cancel (pow_ne_zero 2 hn_pos.ne'),
        Real.rpow_one]
    rw [ha_rpow] at hlow
    exact (one_le_div ha_pos).mpr hlow
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have ha_pos : 0 < Real.exp (-2) * (n : ℝ) := mul_pos (Real.exp_pos (-2)) hn_pos
    have hC_pos : 0 < Real.exp 1 * Real.sqrt n :=
      mul_pos (Real.exp_pos 1) (Real.sqrt_pos.mpr hn_pos)
    have hup := Real.rpow_le_rpow (Nat.cast_nonneg _)
      (count_le_rpow_harmonic_mul hn) (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2)
    have hrhs :
        ((Real.exp 1 * Real.sqrt n) ^ ((n : ℝ) * (1 + (harmonic n : ℝ))) *
          (Real.exp (-2) * (n : ℝ)) ^ (n ^ 2)) ^ ((1 : ℝ) / (n : ℝ) ^ 2) =
        (Real.exp 1 * Real.sqrt n) ^ ((1 + (harmonic n : ℝ)) / (n : ℝ)) *
          (Real.exp (-2) * (n : ℝ)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hC_pos.le,
        ← Real.rpow_natCast (Real.exp (-2) * (n : ℝ)) (n ^ 2),
        ← Real.rpow_mul ha_pos.le, Nat.cast_pow, mul_one_div_cancel (pow_ne_zero 2 hn_pos.ne'),
        Real.rpow_one]
      congr 2
      field_simp [hn_pos.ne']
    rw [hrhs] at hup
    exact (div_le_iff₀ ha_pos).mpr hup

end Asymptotics

end LatinSquare
