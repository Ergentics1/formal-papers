module

public import PaperLib.Combinatorics.Chessboard.RookPolynomial

import Mathlib.Data.Fintype.CardEmbedding

/-!
# Classical Rook Placements, Expansion Formulas, and Full Chessboards

This module extends the classical enumerative theory of non-attacking rook placements on finite
0-indexed boards `B : Finset (ℕ × ℕ)` from `PaperLib.Combinatorics.Chessboard.RookPolynomial`
(`Combinatorics.rookPlacements`, `Combinatorics.rookNumber`, `Combinatorics.rookPoly`):

1. **Auxiliary rook-placement and base-change lemmas**: `Combinatorics.rookPlacements_empty` and
   `Combinatorics.rookPoly_map`.
2. **Single-cell deletion--contraction**: `Combinatorics.deleteCellRowCol` removes the row and
   column of a cell `c`, yielding the rook-number recurrence
   `Combinatorics.rookNumber_succ_eq_erase_add_deleteCellRowCol` and the polynomial expansion
   `Combinatorics.rookPoly_eq_erase_add_X_mul_deleteCellRowCol`.
3. **Full rectangular and square boards**: `Combinatorics.fullRectBoard` and
   `Combinatorics.fullSquareBoard`, with exact rook numbers
   $r_k(C_{m, n}) = k!\binom{m}{k}\binom{n}{k}$, $r_k(C_n) = k!\binom{n}{k}^2$,
   $r_{n - k}(C_n) = \frac{n!}{k!}\binom{n}{k}$ for $k \le n$, and both equivalent polynomial forms
   of `Combinatorics.rookPoly_fullSquareBoard`.
4. **Remainder boards of full square chessboards**: `Combinatorics.remainderSquareBoard`,
   identifying `deleteCellRowCol (fullSquareBoard (n + 1)) (n, n) = fullSquareBoard n`,
   deducing `Combinatorics.rookPoly_fullSquareBoard_succ`, explicit formulas for
   `Combinatorics.rookNumber_remainderSquareBoard`, and concrete small-board witnesses for
   $n = 1, 2, 3, 4, 5$.

## Main declarations

- `Combinatorics.rookPlacements_empty`, `Combinatorics.rookPoly_map`.
- `Combinatorics.deleteCellRowCol`, `Combinatorics.deleteCellRowCol_def`,
  `Combinatorics.mem_deleteCellRowCol`,
  `Combinatorics.rookNumber_succ_eq_erase_add_deleteCellRowCol`,
  `Combinatorics.rookPoly_eq_erase_add_X_mul_deleteCellRowCol`.
- `Combinatorics.fullRectBoard`, `Combinatorics.fullSquareBoard`,
  `Combinatorics.remainderSquareBoard`, `Combinatorics.rookNumber_fullRectBoard`,
  `Combinatorics.rookNumber_fullSquareBoard`,
  `Combinatorics.rookNumber_fullSquareBoard_eq_factorial_div`,
  `Combinatorics.rookPoly_fullRectBoard`, `Combinatorics.rookPoly_fullSquareBoard`,
  `Combinatorics.rookPoly_fullSquareBoard_eq_sum_div`,
  `Combinatorics.deleteCellRowCol_fullSquareBoard_succ`,
  `Combinatorics.rookPoly_fullSquareBoard_succ`,
  `Combinatorics.rookNumber_remainderSquareBoard_succ`,
  `Combinatorics.rookNumber_remainderSquareBoard`,
  `Combinatorics.coeff_rookPoly_remainderSquareBoard`,
  `Combinatorics.coeff_rookPoly_remainderSquareBoard_succ`.
- Concrete witnesses: `Combinatorics.rookPoly_fullSquareBoard_one` through
  `Combinatorics.rookPoly_fullSquareBoard_five`,
  `Combinatorics.rookPoly_remainderSquareBoard_one`,
  `Combinatorics.rookPoly_remainderSquareBoard_two`,
  `Combinatorics.rookNumber_fullRectBoard_two_three`.
-/

@[expose] public section

open scoped Nat Polynomial

namespace Combinatorics

open PaperLib.Combinatorics

/-! ### Section 1: Auxiliary rook-placement and base-change lemmas -/

@[simp]
theorem rookPlacements_empty : rookPlacements ∅ = {∅} := by
  ext ρ
  simp only [mem_rookPlacements, isNonAttackingRookPlacement_iff, Finset.subset_empty,
    Finset.mem_singleton]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩

/-- Base-change functoriality of the rook polynomial under semiring homomorphisms. -/
theorem rookPoly_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (B : Finset (ℕ × ℕ)) :
    (rookPoly R B).map f = rookPoly S B :=
  map_rookPoly f B

/-! ### Section 2: Single-cell deletion--contraction expansion formula -/

/-- Delete the entire row `c.1` and column `c.2` from a finite board `B : Finset (ℕ × ℕ)`. -/
def deleteCellRowCol (B : Finset (ℕ × ℕ)) (c : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  B.filter fun p ↦ p.1 ≠ c.1 ∧ p.2 ≠ c.2

/-- Definitional unfolding of `Combinatorics.deleteCellRowCol`. -/
theorem deleteCellRowCol_def (B : Finset (ℕ × ℕ)) (c : ℕ × ℕ) :
    deleteCellRowCol B c = B.filter fun p ↦ p.1 ≠ c.1 ∧ p.2 ≠ c.2 :=
  rfl

@[simp, grind =]
theorem mem_deleteCellRowCol {B : Finset (ℕ × ℕ)} {c p : ℕ × ℕ} :
    p ∈ deleteCellRowCol B c ↔ p ∈ B ∧ p.1 ≠ c.1 ∧ p.2 ≠ c.2 := by
  rw [deleteCellRowCol_def, Finset.mem_filter]

/-- **Single-cell deletion--contraction formula for rook polynomials**: for any cell `c ∈ B`,
`rookPoly R B = X * rookPoly R (deleteCellRowCol B c) + rookPoly R (B.erase c)`. -/
theorem rookPoly_eq_erase_add_X_mul_deleteCellRowCol (R : Type*) [Semiring R]
    {B : Finset (ℕ × ℕ)} {c : ℕ × ℕ} (hc : c ∈ B) :
    rookPoly R B =
      Polynomial.X * rookPoly R (deleteCellRowCol B c) + rookPoly R (B.erase c) := by
  rw [deleteCellRowCol_def]
  exact rookPoly_eq_X_mul_filter_add_erase R hc

/-- **Single-cell deletion--contraction recurrence for rook numbers**: for any cell `c ∈ B` and
`k : ℕ`,
`rookNumber B (k + 1) = rookNumber (B.erase c) (k + 1) + rookNumber (deleteCellRowCol B c) k`. -/
theorem rookNumber_succ_eq_erase_add_deleteCellRowCol {B : Finset (ℕ × ℕ)} {c : ℕ × ℕ}
    (hc : c ∈ B) (k : ℕ) :
    rookNumber B (k + 1) =
      rookNumber (B.erase c) (k + 1) + rookNumber (deleteCellRowCol B c) k := by
  have h := congrArg (fun p : ℕ[X] ↦ p.coeff (k + 1))
    (rookPoly_eq_erase_add_X_mul_deleteCellRowCol ℕ hc)
  rw [Polynomial.coeff_add, Polynomial.coeff_X_mul, coeff_rookPoly, coeff_rookPoly,
    coeff_rookPoly] at h
  simpa only [Nat.cast_id, add_comm] using h

/-! ### Section 3: Full rectangular and square boards -/

/-- The full `m × n` 0-indexed rectangular chessboard `{0, ..., m - 1} × {0, ..., n - 1}`. -/
def fullRectBoard (m n : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range m ×ˢ Finset.range n

/-- Definitional unfolding of `Combinatorics.fullRectBoard`. -/
theorem fullRectBoard_def (m n : ℕ) :
    fullRectBoard m n = Finset.range m ×ˢ Finset.range n :=
  rfl

@[simp, grind =]
theorem mem_fullRectBoard {m n : ℕ} {c : ℕ × ℕ} :
    c ∈ fullRectBoard m n ↔ c.1 < m ∧ c.2 < n := by
  rw [fullRectBoard_def, Finset.mem_product, Finset.mem_range, Finset.mem_range]

/-- The full `m × n` rectangular board has `m * n` cells. -/
theorem card_fullRectBoard (m n : ℕ) : (fullRectBoard m n).card = m * n := by
  rw [fullRectBoard_def, Finset.card_product, Finset.card_range, Finset.card_range]

/-- The full `n × n` 0-indexed square chessboard `{0, ..., n - 1}^2`. -/
def fullSquareBoard (n : ℕ) : Finset (ℕ × ℕ) :=
  fullRectBoard n n

/-- Definitional unfolding of `Combinatorics.fullSquareBoard`. -/
theorem fullSquareBoard_def (n : ℕ) : fullSquareBoard n = fullRectBoard n n :=
  rfl

@[simp, grind =]
theorem mem_fullSquareBoard {n : ℕ} {c : ℕ × ℕ} :
    c ∈ fullSquareBoard n ↔ c.1 < n ∧ c.2 < n :=
  mem_fullRectBoard

/-- The full `n × n` square board has `n * n` cells. -/
theorem card_fullSquareBoard (n : ℕ) : (fullSquareBoard n).card = n * n :=
  card_fullRectBoard n n

private def graphFinEmbedding (R : Finset ℕ) {n : ℕ} (f : ↥R ↪ Fin n) : Finset (ℕ × ℕ) :=
  R.attach.image fun x ↦ (x.1, (f x).1)

private theorem graphFinEmbedding_injective (R : Finset ℕ) {n : ℕ} :
    Function.Injective (graphFinEmbedding R (n := n)) := by
  intro f g hfg
  ext x
  have hmem : (x.1, (f x).1) ∈ graphFinEmbedding R g := by
    rw [← hfg]
    exact Finset.mem_image.mpr ⟨x, Finset.mem_attach R x, rfl⟩
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hmem
  obtain ⟨hy1, hy2⟩ := Prod.mk.inj hy
  have hyx : y = x := Subtype.ext hy1
  exact (hyx ▸ hy2).symm

private theorem graphFinEmbedding_mem_fiber {m n k : ℕ} {R : Finset ℕ}
    (hR : R ∈ (Finset.range m).powersetCard k) (f : ↥R ↪ Fin n) :
    graphFinEmbedding R f ∈
      ((rookPlacements (fullRectBoard m n)).filter fun ρ ↦ ρ.card = k).filter
        fun ρ ↦ ρ.image Prod.fst = R := by
  obtain ⟨hRsub, hRcard⟩ := Finset.mem_powersetCard.mp hR
  rw [Finset.mem_filter, Finset.mem_filter, mem_rookPlacements, isNonAttackingRookPlacement_iff]
  refine ⟨⟨⟨fun c hc ↦ ?_, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩, ?_⟩, ?_⟩
  · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
    exact mem_fullRectBoard.mpr ⟨Finset.mem_range.mp (hRsub x.2), (f x).isLt⟩
  · obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hc₁
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hc₂
    have hx : x₁ ≠ x₂ := fun h ↦ hne (congrArg (fun x : ↥R ↦ (x.1, (f x).1)) h)
    exact ⟨fun h1 ↦ hx (Subtype.ext h1), fun h2 ↦ hx (f.injective (Fin.ext h2))⟩
  · rw [graphFinEmbedding, Finset.card_image_of_injective _ (fun x y h ↦
      Subtype.ext (Prod.mk.inj h).1), Finset.card_attach, hRcard]
  · ext i
    simp only [graphFinEmbedding, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists]
    constructor
    · rintro ⟨_, ⟨x, hxR, rfl⟩, rfl⟩
      exact hxR
    · intro hiR
      exact ⟨(i, (f ⟨i, hiR⟩).1), ⟨i, hiR, rfl⟩, rfl⟩

private theorem fiber_eq_image_graphFinEmbedding {m n k : ℕ} {R : Finset ℕ}
    (hR : R ∈ (Finset.range m).powersetCard k) :
    ((rookPlacements (fullRectBoard m n)).filter fun ρ ↦ ρ.card = k).filter
        (fun ρ ↦ ρ.image Prod.fst = R) =
      (Finset.univ : Finset (↥R ↪ Fin n)).image (graphFinEmbedding R) := by
  ext ρ
  constructor
  · intro hρ
    have hρ' := hρ
    rw [Finset.mem_filter, Finset.mem_filter, mem_rookPlacements, isNonAttackingRookPlacement_iff]
      at hρ'
    obtain ⟨⟨⟨hsub, hna⟩, _⟩, hfst⟩ := hρ'
    have hex : ∀ x : ↥R, ∃ c ∈ ρ, c.1 = x.1 := fun x ↦ by
      have hx : x.1 ∈ ρ.image Prod.fst := hfst ▸ x.2
      exact Finset.mem_image.mp hx
    let toFun : ↥R → Fin n := fun x ↦
      ⟨(Classical.choose (hex x)).2,
        (mem_fullRectBoard.mp (hsub (Classical.choose_spec (hex x)).1)).2⟩
    have hinj : Function.Injective toFun := fun x₁ x₂ heq ↦ by
      have h1 := Classical.choose_spec (hex x₁)
      have h2 := Classical.choose_spec (hex x₂)
      have hcol : (Classical.choose (hex x₁)).2 = (Classical.choose (hex x₂)).2 :=
        congrArg Fin.val heq
      have hsame : Classical.choose (hex x₁) = Classical.choose (hex x₂) :=
        by_contra fun hne ↦ (hna _ h1.1 _ h2.1 hne).2 hcol
      exact Subtype.ext (by rw [← h1.2, ← h2.2, hsame])
    refine Finset.mem_image.mpr ⟨⟨toFun, hinj⟩, Finset.mem_univ _, ?_⟩
    ext c
    constructor
    · intro hc
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
      have hx := Classical.choose_spec (hex x)
      have heqc : (x.1, (toFun x).1) = Classical.choose (hex x) :=
        Prod.ext hx.2.symm rfl
      exact heqc ▸ hx.1
    · intro hc
      have hcR : c.1 ∈ R := hfst ▸ Finset.mem_image_of_mem Prod.fst hc
      let x : ↥R := ⟨c.1, hcR⟩
      have hx := Classical.choose_spec (hex x)
      have heqc : Classical.choose (hex x) = c :=
        by_contra fun hne ↦ (hna _ hx.1 _ hc hne).1 hx.2
      refine Finset.mem_image.mpr ⟨x, Finset.mem_attach R x, ?_⟩
      change (x.1, (toFun x).1) = c
      exact Prod.ext rfl (by rw [← heqc])
  · intro hρ
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hρ
    exact graphFinEmbedding_mem_fiber hR f

/-- **Rook numbers of a full rectangular board**: `rookNumber (fullRectBoard m n) k` equals
$k! \binom{m}{k} \binom{n}{k}$. -/
theorem rookNumber_fullRectBoard (m n k : ℕ) :
    rookNumber (fullRectBoard m n) k = k ! * m.choose k * n.choose k := by
  classical
  rw [rookNumber_def]
  have hmaps :
      ∀ ρ ∈ (rookPlacements (fullRectBoard m n)).filter (fun ρ ↦ ρ.card = k),
        ρ.image Prod.fst ∈ (Finset.range m).powersetCard k := by
    intro ρ hρ
    rw [Finset.mem_filter, mem_rookPlacements, isNonAttackingRookPlacement_iff] at hρ
    rw [Finset.mem_powersetCard]
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (mem_fullRectBoard.mp (hρ.1.1 hc)).1
    · rw [Finset.card_image_of_injOn, hρ.2]
      intro c₁ hc₁ c₂ hc₂ h1
      exact by_contra fun hne ↦ (hρ.1.2 c₁ hc₁ c₂ hc₂ hne).1 h1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hsum :
      ∑ R ∈ (Finset.range m).powersetCard k,
          (((rookPlacements (fullRectBoard m n)).filter fun ρ ↦ ρ.card = k).filter
            fun ρ ↦ ρ.image Prod.fst = R).card =
        ∑ _R ∈ (Finset.range m).powersetCard k, k ! * n.choose k := by
    refine Finset.sum_congr rfl fun R hR ↦ ?_
    have hRcard : Fintype.card ↥R = k := by
      rw [Fintype.card_coe, (Finset.mem_powersetCard.mp hR).2]
    rw [fiber_eq_image_graphFinEmbedding hR,
      Finset.card_image_of_injective _ (graphFinEmbedding_injective R), Finset.card_univ,
      Fintype.card_embedding_eq, Fintype.card_fin, hRcard,
      Nat.descFactorial_eq_factorial_mul_choose]
  rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_range, smul_eq_mul]
  ring

/-- **Rook numbers of a full square board**: `rookNumber (fullSquareBoard n) k` equals
$k! \binom{n}{k}^2$. -/
theorem rookNumber_fullSquareBoard (n k : ℕ) :
    rookNumber (fullSquareBoard n) k = k ! * (n.choose k) ^ 2 := by
  rw [fullSquareBoard_def, rookNumber_fullRectBoard, sq]
  ring

/-- Re-indexed factorial quotient form of the rook numbers of `fullSquareBoard n`: for `k ≤ n`,
`rookNumber (fullSquareBoard n) (n - k) = (n ! / k !) * n.choose k`. -/
theorem rookNumber_fullSquareBoard_eq_factorial_div (n k : ℕ) (hk : k ≤ n) :
    rookNumber (fullSquareBoard n) (n - k) = (n ! / k !) * n.choose k := by
  rw [rookNumber_fullSquareBoard, Nat.choose_symm hk, sq, ← Nat.mul_assoc]
  congr 1
  have hfac : (n - k)! * n.choose k * k ! = n ! := by
    rw [← Nat.choose_mul_factorial_mul_factorial hk]
    ring
  exact Nat.eq_div_of_mul_eq_left k.factorial_ne_zero hfac

/-- Closed expansion of the rook polynomial of a full rectangular board `fullRectBoard m n`. -/
theorem rookPoly_fullRectBoard (R : Type*) [Semiring R] (m n : ℕ) :
    rookPoly R (fullRectBoard m n) =
      ∑ k ∈ Finset.range (min m n + 1),
        Polynomial.C ((k ! * m.choose k * n.choose k : ℕ) : R) * Polynomial.X ^ k := by
  rw [rookPoly_eq_sum_rookNumber, card_fullRectBoard]
  have hsub : Finset.range (min m n + 1) ⊆ Finset.range (m * n + 1) := by
    refine Finset.range_mono (Nat.succ_le_succ ?_)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    exact le_trans (min_le_left m n) (Nat.le_mul_of_pos_right m hn)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [rookNumber_fullRectBoard, map_natCast]
  · intro k _ hknot
    have hlt : min m n < k := by
      rw [Finset.mem_range, not_lt] at hknot
      exact hknot
    rw [rookNumber_fullRectBoard]
    rcases min_lt_iff.mp hlt with hk | hk
    · simp [Nat.choose_eq_zero_of_lt hk]
    · simp [Nat.choose_eq_zero_of_lt hk]

/-- **Rook polynomial of a full square board**:
$r_{C_n}(X) = \sum_{k = 0}^n k! \binom{n}{k}^2 X^k$. -/
theorem rookPoly_fullSquareBoard (R : Type*) [Semiring R] (n : ℕ) :
    rookPoly R (fullSquareBoard n) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((k ! * (n.choose k) ^ 2 : ℕ) : R) * Polynomial.X ^ k := by
  rw [fullSquareBoard_def, rookPoly_fullRectBoard, min_self]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sq, Nat.mul_assoc]

/-- Reversed-index factorial-quotient expansion of the rook polynomial of `fullSquareBoard n`:
$r_{C_n}(X) = \sum_{k = 0}^n \frac{n!}{k!} \binom{n}{k} X^{n - k}$. -/
theorem rookPoly_fullSquareBoard_eq_sum_div (R : Type*) [Semiring R] (n : ℕ) :
    rookPoly R (fullSquareBoard n) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (((n ! / k !) * n.choose k : ℕ) : R) * Polynomial.X ^ (n - k) := by
  rw [rookPoly_fullSquareBoard]
  rw [← Finset.sum_range_reflect (fun k ↦ Polynomial.C ((k ! * (n.choose k) ^ 2 : ℕ) : R) *
    Polynomial.X ^ k) (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : n + 1 - 1 - k = n - k := by omega
  rw [hsub, ← rookNumber_fullSquareBoard, rookNumber_fullSquareBoard_eq_factorial_div n k hkn]

/-! ### Section 4: Remainder boards and small-board witnesses -/

/-- The **remainder board** obtained by deleting the bottom-right corner `(n, n)` from the
`(n + 1) × (n + 1)` full square board `fullSquareBoard (n + 1)`. -/
def remainderSquareBoard (n : ℕ) : Finset (ℕ × ℕ) :=
  (fullSquareBoard (n + 1)).erase (n, n)

/-- Definitional unfolding of `Combinatorics.remainderSquareBoard`. -/
theorem remainderSquareBoard_def (n : ℕ) :
    remainderSquareBoard n = (fullSquareBoard (n + 1)).erase (n, n) :=
  rfl

@[simp, grind =]
theorem mem_remainderSquareBoard {n : ℕ} {c : ℕ × ℕ} :
    c ∈ remainderSquareBoard n ↔ c ≠ (n, n) ∧ c.1 < n + 1 ∧ c.2 < n + 1 := by
  rw [remainderSquareBoard_def, Finset.mem_erase, mem_fullSquareBoard]

/-- Deleting row `n` and column `n` from `fullSquareBoard (n + 1)` leaves `fullSquareBoard n`. -/
@[simp]
theorem deleteCellRowCol_fullSquareBoard_succ (n : ℕ) :
    deleteCellRowCol (fullSquareBoard (n + 1)) (n, n) = fullSquareBoard n := by
  ext ⟨i, j⟩
  simp only [mem_deleteCellRowCol, mem_fullSquareBoard]
  omega

/-- Single-cell deletion--contraction at `(n, n)` on `fullSquareBoard (n + 1)`:
`rookPoly R (fullSquareBoard (n + 1))` equals
`X * rookPoly R (fullSquareBoard n) + rookPoly R (remainderSquareBoard n)`. -/
theorem rookPoly_fullSquareBoard_succ (R : Type*) [Semiring R] (n : ℕ) :
    rookPoly R (fullSquareBoard (n + 1)) =
      Polynomial.X * rookPoly R (fullSquareBoard n) + rookPoly R (remainderSquareBoard n) := by
  have hc : (n, n) ∈ fullSquareBoard (n + 1) := by simp
  rw [rookPoly_eq_erase_add_X_mul_deleteCellRowCol R hc,
    deleteCellRowCol_fullSquareBoard_succ n, remainderSquareBoard_def]

/-- Additive rook-number recurrence linking `fullSquareBoard (n + 1)`, `remainderSquareBoard n`,
and `fullSquareBoard n`. -/
theorem rookNumber_fullSquareBoard_succ_add (n k : ℕ) :
    rookNumber (fullSquareBoard (n + 1)) (k + 1) =
      rookNumber (remainderSquareBoard n) (k + 1) + rookNumber (fullSquareBoard n) k := by
  have hc : (n, n) ∈ fullSquareBoard (n + 1) := by simp
  rw [rookNumber_succ_eq_erase_add_deleteCellRowCol hc k,
    deleteCellRowCol_fullSquareBoard_succ n, remainderSquareBoard_def]

/-- Explicit subtraction-free formula for `rookNumber (remainderSquareBoard n) (k + 1)`. -/
theorem rookNumber_remainderSquareBoard_succ (n k : ℕ) :
    rookNumber (remainderSquareBoard n) (k + 1) =
      k ! * n.choose k * ((n + 1) * n.choose (k + 1) + n * n.choose k) := by
  have hrec := rookNumber_fullSquareBoard_succ_add n k
  rw [rookNumber_fullSquareBoard, rookNumber_fullSquareBoard] at hrec
  have hid :
      (k + 1)! * ((n + 1).choose (k + 1)) ^ 2 =
        k ! * n.choose k * ((n + 1) * n.choose (k + 1) + n * n.choose k) +
          k ! * (n.choose k) ^ 2 := by
    calc
      (k + 1)! * ((n + 1).choose (k + 1)) ^ 2
        = k ! * ((n + 1).choose (k + 1) * (k + 1)) * (n + 1).choose (k + 1) := by
          rw [Nat.factorial_succ]; ring
      _ = k ! * ((n + 1) * n.choose k) * (n.choose k + n.choose (k + 1)) := by
          rw [← Nat.add_one_mul_choose_eq n k, Nat.choose_succ_succ' n k]
      _ = k ! * n.choose k * ((n + 1) * n.choose (k + 1) + n * n.choose k) +
            k ! * (n.choose k) ^ 2 := by
          ring
  omega

/-- Closed formula for all rook numbers of `remainderSquareBoard n`. -/
theorem rookNumber_remainderSquareBoard (n k : ℕ) :
    rookNumber (remainderSquareBoard n) k =
      if k = 0 then 1
      else k ! * ((n + 1).choose k) ^ 2 - (k - 1)! * (n.choose (k - 1)) ^ 2 := by
  cases k with
  | zero => simp
  | succ m =>
    have hrec := rookNumber_fullSquareBoard_succ_add n m
    rw [rookNumber_fullSquareBoard, rookNumber_fullSquareBoard] at hrec
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    omega

/-- Coefficient formula for `rookPoly R (remainderSquareBoard n)` at all degrees `k`. -/
theorem coeff_rookPoly_remainderSquareBoard (R : Type*) [Semiring R] (n k : ℕ) :
    (rookPoly R (remainderSquareBoard n)).coeff k =
      if k = 0 then 1
      else ((k ! * ((n + 1).choose k) ^ 2 - (k - 1)! * (n.choose (k - 1)) ^ 2 : ℕ) : R) := by
  rw [coeff_rookPoly, rookNumber_remainderSquareBoard]
  split_ifs <;> simp

/-- Subtraction-free coefficient formula for `rookPoly R (remainderSquareBoard n)` at degree
`k + 1`. -/
theorem coeff_rookPoly_remainderSquareBoard_succ (R : Type*) [Semiring R] (n k : ℕ) :
    (rookPoly R (remainderSquareBoard n)).coeff (k + 1) =
      ((k ! * n.choose k * ((n + 1) * n.choose (k + 1) + n * n.choose k) : ℕ) : R) := by
  rw [coeff_rookPoly, rookNumber_remainderSquareBoard_succ]

/-! #### Small-board concrete witnesses -/

/-- Exact rook polynomial of the `1 × 1` full square board. -/
theorem rookPoly_fullSquareBoard_one : rookPoly ℕ (fullSquareBoard 1) = 1 + Polynomial.X := by
  rw [rookPoly_fullSquareBoard, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.factorial, Nat.choose]

/-- Exact rook polynomial of the `2 × 2` full square board. -/
theorem rookPoly_fullSquareBoard_two :
    rookPoly ℕ (fullSquareBoard 2) = 1 + 4 * Polynomial.X + 2 * Polynomial.X ^ 2 := by
  rw [rookPoly_fullSquareBoard]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_id]
  norm_num [Nat.factorial, Nat.choose, Polynomial.C_eq_natCast]

/-- Exact rook polynomial of the `3 × 3` full square board. -/
theorem rookPoly_fullSquareBoard_three :
    rookPoly ℕ (fullSquareBoard 3) =
      1 + 9 * Polynomial.X + 18 * Polynomial.X ^ 2 + 6 * Polynomial.X ^ 3 := by
  rw [rookPoly_fullSquareBoard]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_id]
  norm_num [Nat.factorial, Nat.choose, Polynomial.C_eq_natCast]

/-- Exact rook polynomial of the `4 × 4` full square board. -/
theorem rookPoly_fullSquareBoard_four :
    rookPoly ℕ (fullSquareBoard 4) =
      1 + 16 * Polynomial.X + 72 * Polynomial.X ^ 2 + 96 * Polynomial.X ^ 3 +
        24 * Polynomial.X ^ 4 := by
  rw [rookPoly_fullSquareBoard]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_id]
  norm_num [Nat.factorial, Nat.choose, Polynomial.C_eq_natCast]

/-- Exact rook polynomial of the `5 × 5` full square board. -/
theorem rookPoly_fullSquareBoard_five :
    rookPoly ℕ (fullSquareBoard 5) =
      1 + 25 * Polynomial.X + 200 * Polynomial.X ^ 2 + 600 * Polynomial.X ^ 3 +
        600 * Polynomial.X ^ 4 + 120 * Polynomial.X ^ 5 := by
  rw [rookPoly_fullSquareBoard]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_id]
  norm_num [Nat.factorial, Nat.choose, Polynomial.C_eq_natCast]

private lemma add_left_cancel_natPoly {a b c : ℕ[X]} (h : a + b = a + c) : b = c := by
  ext k
  have hk := congrArg (fun p : ℕ[X] ↦ p.coeff k) h
  simp only [Polynomial.coeff_add] at hk
  omega

/-- Exact rook polynomial of the `2 × 2` remainder board `remainderSquareBoard 1`. -/
theorem rookPoly_remainderSquareBoard_one :
    rookPoly ℕ (remainderSquareBoard 1) = 1 + 3 * Polynomial.X + Polynomial.X ^ 2 := by
  have h := rookPoly_fullSquareBoard_succ ℕ 1
  rw [rookPoly_fullSquareBoard_two, rookPoly_fullSquareBoard_one] at h
  refine (add_left_cancel_natPoly (a := Polynomial.X * (1 + Polynomial.X)) ?_).symm
  rw [← h]; ring

/-- Exact rook polynomial of the `3 × 3` remainder board `remainderSquareBoard 2`. -/
theorem rookPoly_remainderSquareBoard_two :
    rookPoly ℕ (remainderSquareBoard 2) =
      1 + 8 * Polynomial.X + 14 * Polynomial.X ^ 2 + 4 * Polynomial.X ^ 3 := by
  have h := rookPoly_fullSquareBoard_succ ℕ 2
  rw [rookPoly_fullSquareBoard_three, rookPoly_fullSquareBoard_two] at h
  refine (add_left_cancel_natPoly
    (a := Polynomial.X * (1 + 4 * Polynomial.X + 2 * Polynomial.X ^ 2)) ?_).symm
  rw [← h]; ring

/-- Concrete rectangular rook-number witnesses on the `2 × 3` board (non-vanishing up to `k = 2`
and vanishing at `k = 3`). -/
theorem rookNumber_fullRectBoard_two_three :
    rookNumber (fullRectBoard 2 3) 2 = 6 ∧ rookNumber (fullRectBoard 2 3) 3 = 0 := by
  simp [rookNumber_fullRectBoard]

end Combinatorics
