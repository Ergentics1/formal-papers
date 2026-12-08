module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Best Rational Approximations: Definitions, Comparisons, and Separation Witnesses

This module introduces best rational approximations of the first and second kind to a real number
$\xi \in \mathbb{R}$ and best approximation denominators for the homogeneous linear form
$\|q\xi\|_{\mathbb{Z}}$, establishes their fundamental structural properties, and constructs
explicit separation and `[Nontrivial]` witnesses:

- Definitions and basic APIs for best approximations of the first kind
  (`Real.IsBestApproxFirstKind`), best approximations of the second kind
  (`Real.IsBestApproxSecondKind`), and best approximation denominators (`Real.IsBestApproxDen`),
  together with half-integer characterizations of `Real.distInt` (`Real.distInt_inv_two`,
  `Real.distInt_half`, `Real.distInt_intCast_add_half`, `Real.distInt_lt_half_iff`,
  `Irrational.distInt_lt_half`).
- Structural properties of best approximations: coprimality (`Real.IsBestApproxFirstKind.coprime`,
  `Real.isBestApproxFirstKind_iff_coprime`, `Real.IsBestApproxSecondKind.coprime`),
  strict error decrease and finiteness on rationals
  (`Real.IsBestApproxFirstKind.abs_sub_div_lt_of_lt`,
  `Real.IsBestApproxFirstKind.den_le_of_ratCast`,
  `Real.finite_setOf_isBestApproxFirstKind_ratCast`), nearest-integer identification
  (`Real.IsBestApproxFirstKind.abs_mul_sub_lt_half`, `Real.IsBestApproxFirstKind.eq_round`,
  `Real.IsBestApproxSecondKind.abs_mul_sub_lt_half`,
  `Real.IsBestApproxSecondKind.eq_round`, `Real.IsBestApproxSecondKind.abs_mul_sub_eq_distInt`,
  `Real.IsBestApproxSecondKind.distInt_lt_half`), bridge to best approximation denominators
  (`Real.IsBestApproxSecondKind.isBestApproxDen`,
  `Real.IsBestApproxDen.isBestApproxSecondKind_round`, `Real.isBestApproxSecondKind_round_iff`,
  `Real.IsBestApproxDen.isBestApproxSecondKind_round_of_irrational`), and the implication from
  second kind to first kind (`Real.IsBestApproxSecondKind.isBestApproxFirstKind`).
- Strict separation between first and second kind at $\xi = \sqrt{2}/2$, $(p, q) = (1, 2)$
  (`Real.isBestApproxFirstKind_sqrt_two_div_two_one_two`,
  `Real.not_isBestApproxDen_sqrt_two_div_two_two`,
  `Real.not_isBestApproxSecondKind_sqrt_two_div_two_one_two`,
  `Real.exists_isBestApproxFirstKind_and_not_isBestApproxSecondKind`), half-integer tie failure at
  $\xi = 1/2$ (`Real.not_isBestApproxSecondKind_half_one`), and `[Nontrivial]` positive and
  negative witnesses for all three predicates.

## Main declarations

- `Real.IsBestApproxFirstKind`, `Real.IsBestApproxSecondKind`, `Real.IsBestApproxDen`: best
  rational approximations of the first and second kind and best approximation denominators.
- `Real.distInt_lt_half_iff`, `Irrational.distInt_lt_half`: half-integer characterization of
  `Real.distInt ξ < 1 / 2`.
- `Real.IsBestApproxFirstKind.coprime`, `Real.isBestApproxFirstKind_iff_coprime`,
  `Real.finite_setOf_isBestApproxFirstKind_ratCast`, `Real.IsBestApproxSecondKind.coprime`,
  `Real.IsBestApproxSecondKind.eq_round`, `Real.IsBestApproxDen.isBestApproxSecondKind_round`,
  `Real.IsBestApproxSecondKind.isBestApproxFirstKind`: coprimality, finiteness on rationals,
  nearest-integer identification, and implication from second kind to first kind.
- `Real.isBestApproxFirstKind_sqrt_two_div_two_one_two`,
  `Real.not_isBestApproxSecondKind_sqrt_two_div_two_one_two`,
  `Real.exists_isBestApproxFirstKind_and_not_isBestApproxSecondKind`,
  `Real.isBestApproxSecondKind_sqrt_two_three_two`: quadratic separation and non-vacuity witnesses.
-/

@[expose] public section

namespace Real

/-! ### Definitions and basic properties of best approximations -/

/-- A pair `(p, q) ∈ ℤ × ℕ` is a *best approximation of the first kind* to `ξ ∈ ℝ` if `1 ≤ q`
and every pair `(p', q') ≠ (p, q)` with `1 ≤ q' ≤ q` satisfies
`|ξ - p / q| < |ξ - p' / q'|`. Equivalently, `1 ≤ q`, `Nat.Coprime p.natAbs q`, and
`|ξ - p / q| < |ξ - p' / q'|` for every `1 ≤ q' ≤ q` with `(p' : ℚ) / q' ≠ (p : ℚ) / q`. -/
def IsBestApproxFirstKind (ξ : ℝ) (p : ℤ) (q : ℕ) : Prop :=
  1 ≤ q ∧ ∀ p' : ℤ, ∀ q' : ℕ, 1 ≤ q' → q' ≤ q → (p', q') ≠ (p, q) →
    |ξ - (p : ℝ) / q| < |ξ - (p' : ℝ) / q'|

/-- Definitional equality for `Real.IsBestApproxFirstKind`. -/
theorem isBestApproxFirstKind_def (ξ : ℝ) (p : ℤ) (q : ℕ) :
    IsBestApproxFirstKind ξ p q =
      (1 ≤ q ∧ ∀ p' : ℤ, ∀ q' : ℕ, 1 ≤ q' → q' ≤ q → (p', q') ≠ (p, q) →
        |ξ - (p : ℝ) / q| < |ξ - (p' : ℝ) / q'|) := by rfl

/-- Unfolding characterization of `Real.IsBestApproxFirstKind`. -/
@[grind =]
theorem isBestApproxFirstKind_iff {ξ : ℝ} {p : ℤ} {q : ℕ} :
    IsBestApproxFirstKind ξ p q ↔
      1 ≤ q ∧ ∀ p' : ℤ, ∀ q' : ℕ, 1 ≤ q' → q' ≤ q → (p', q') ≠ (p, q) →
        |ξ - (p : ℝ) / q| < |ξ - (p' : ℝ) / q'| := by rfl

/-- Every best approximation of the first kind has denominator at least `1`. -/
theorem IsBestApproxFirstKind.one_le_den {ξ : ℝ} {p : ℤ} {q : ℕ}
    (h : IsBestApproxFirstKind ξ p q) : 1 ≤ q := h.1

/-- Denominator `0` never yields a best approximation of the first kind. -/
theorem not_isBestApproxFirstKind_zero (ξ : ℝ) (p : ℤ) : ¬IsBestApproxFirstKind ξ p 0 :=
  fun h ↦ Nat.not_succ_le_zero 0 h.1

/-- At denominator `q = 1`, `(p, 1)` is a best approximation of the first kind to `ξ` if and only
if `p` is strictly closer to `ξ` than every other integer `p' ≠ p`. -/
theorem isBestApproxFirstKind_one_iff {ξ : ℝ} {p : ℤ} :
    IsBestApproxFirstKind ξ p 1 ↔ ∀ p' : ℤ, p' ≠ p → |ξ - p| < |ξ - p'| := by
  rw [isBestApproxFirstKind_iff]
  refine ⟨fun ⟨_, h⟩ p' hp' ↦ by simpa using h p' 1 le_rfl le_rfl (by simpa using hp'),
    fun h ↦ ⟨le_rfl, fun p' q' hq'1 hq'le hne ↦ ?_⟩⟩
  obtain rfl : q' = 1 := le_antisymm hq'le hq'1
  simpa using h p' (by simpa using hne)

/-- A pair `(p, q) ∈ ℤ × ℕ` is a *best approximation of the second kind* to `ξ ∈ ℝ` if `1 ≤ q`,
`|q * ξ - p| < |q * ξ - p'|` for every integer `p' ≠ p`, and `|q * ξ - p| < |q' * ξ - p'|` for
every `1 ≤ q' < q` and every `p' ∈ ℤ`. -/
def IsBestApproxSecondKind (ξ : ℝ) (p : ℤ) (q : ℕ) : Prop :=
  1 ≤ q ∧ (∀ p' : ℤ, p' ≠ p → |(q : ℝ) * ξ - p| < |(q : ℝ) * ξ - p'|) ∧
    ∀ q' : ℕ, 1 ≤ q' → q' < q → ∀ p' : ℤ, |(q : ℝ) * ξ - p| < |(q' : ℝ) * ξ - p'|

/-- Definitional equality for `Real.IsBestApproxSecondKind`. -/
theorem isBestApproxSecondKind_def (ξ : ℝ) (p : ℤ) (q : ℕ) :
    IsBestApproxSecondKind ξ p q =
      (1 ≤ q ∧ (∀ p' : ℤ, p' ≠ p → |(q : ℝ) * ξ - p| < |(q : ℝ) * ξ - p'|) ∧
        ∀ q' : ℕ, 1 ≤ q' → q' < q → ∀ p' : ℤ, |(q : ℝ) * ξ - p| < |(q' : ℝ) * ξ - p'|) := by rfl

/-- Unfolding characterization of `Real.IsBestApproxSecondKind`. -/
@[grind =]
theorem isBestApproxSecondKind_iff {ξ : ℝ} {p : ℤ} {q : ℕ} :
    IsBestApproxSecondKind ξ p q ↔
      1 ≤ q ∧ (∀ p' : ℤ, p' ≠ p → |(q : ℝ) * ξ - p| < |(q : ℝ) * ξ - p'|) ∧
        ∀ q' : ℕ, 1 ≤ q' → q' < q → ∀ p' : ℤ, |(q : ℝ) * ξ - p| < |(q' : ℝ) * ξ - p'| := by rfl

/-- Every best approximation of the second kind has denominator at least `1`. -/
theorem IsBestApproxSecondKind.one_le_den {ξ : ℝ} {p : ℤ} {q : ℕ}
    (h : IsBestApproxSecondKind ξ p q) : 1 ≤ q := h.1

/-- Denominator `0` never yields a best approximation of the second kind. -/
theorem not_isBestApproxSecondKind_zero (ξ : ℝ) (p : ℤ) : ¬IsBestApproxSecondKind ξ p 0 :=
  fun h ↦ Nat.not_succ_le_zero 0 h.1

/-- At denominator `q = 1`, `(p, 1)` is a best approximation of the second kind to `ξ` if and only
if `|ξ - p| < |ξ - p'|` for every `p' ≠ p`. -/
theorem isBestApproxSecondKind_one_iff {ξ : ℝ} {p : ℤ} :
    IsBestApproxSecondKind ξ p 1 ↔ ∀ p' : ℤ, p' ≠ p → |ξ - p| < |ξ - p'| := by
  rw [isBestApproxSecondKind_iff]
  exact ⟨fun ⟨_, h, _⟩ p' hp' ↦ by simpa using h p' hp',
    fun h ↦ ⟨le_rfl, fun p' hp' ↦ by simpa using h p' hp', fun _ hq'1 hq'lt _ ↦ by omega⟩⟩

/-- A natural number `q ∈ ℕ` is a *best approximation denominator* for `ξ ∈ ℝ` if `1 ≤ q` and
`Real.distInt (q * ξ) < Real.distInt (q' * ξ)` for every `1 ≤ q' < q`. -/
def IsBestApproxDen (ξ : ℝ) (q : ℕ) : Prop :=
  1 ≤ q ∧ ∀ q' : ℕ, 1 ≤ q' → q' < q → distInt (q * ξ) < distInt (q' * ξ)

/-- Definitional equality for `Real.IsBestApproxDen`. -/
theorem isBestApproxDen_def (ξ : ℝ) (q : ℕ) :
    IsBestApproxDen ξ q =
      (1 ≤ q ∧ ∀ q' : ℕ, 1 ≤ q' → q' < q → distInt (q * ξ) < distInt (q' * ξ)) := by rfl

/-- Unfolding characterization of `Real.IsBestApproxDen`. -/
@[grind =]
theorem isBestApproxDen_iff {ξ : ℝ} {q : ℕ} :
    IsBestApproxDen ξ q ↔
      1 ≤ q ∧ ∀ q' : ℕ, 1 ≤ q' → q' < q → distInt (q * ξ) < distInt (q' * ξ) := by rfl

/-- Every best approximation denominator is at least `1`. -/
theorem IsBestApproxDen.one_le {ξ : ℝ} {q : ℕ} (h : IsBestApproxDen ξ q) : 1 ≤ q := h.1

/-- `0` is never a best approximation denominator. -/
theorem not_isBestApproxDen_zero (ξ : ℝ) : ¬IsBestApproxDen ξ 0 :=
  fun h ↦ Nat.not_succ_le_zero 0 h.1

/-- `1` is always a best approximation denominator for every real number `ξ`. -/
theorem isBestApproxDen_one (ξ : ℝ) : IsBestApproxDen ξ 1 :=
  ⟨le_rfl, fun _ hq'1 hq'lt ↦ by omega⟩

/-- Integer-shift invariance of `Real.IsBestApproxDen`. -/
theorem isBestApproxDen_add_intCast_iff {ξ : ℝ} {m : ℤ} {q : ℕ} :
    IsBestApproxDen (ξ + m) q ↔ IsBestApproxDen ξ q := by
  have hshift : ∀ r : ℕ, distInt ((r : ℝ) * (ξ + m)) = distInt ((r : ℝ) * ξ) := fun r ↦ by
    rw [show (r : ℝ) * (ξ + m) = (r : ℝ) * ξ + ((r * m : ℤ) : ℝ) by push_cast; ring,
      distInt_add_intCast]
  simp only [isBestApproxDen_iff, hshift]

/-- Negation invariance of `Real.IsBestApproxDen`. -/
theorem isBestApproxDen_neg_iff {ξ : ℝ} {q : ℕ} :
    IsBestApproxDen (-ξ) q ↔ IsBestApproxDen ξ q := by
  have hneg : ∀ r : ℕ, distInt ((r : ℝ) * (-ξ)) = distInt ((r : ℝ) * ξ) := fun r ↦ by
    rw [mul_neg, distInt_neg]
  simp only [isBestApproxDen_iff, hneg]

/-! ### Half-integer characterizations of nearest-integer distance -/

/-- The nearest-integer distance of `2⁻¹` is `1 / 2`. -/
@[simp, grind =]
theorem distInt_inv_two : distInt (2 : ℝ)⁻¹ = 1 / 2 := by
  refine le_antisymm (distInt_le_half (2 : ℝ)⁻¹) ?_
  obtain ⟨m, hm⟩ := exists_int_distInt_eq (2 : ℝ)⁻¹
  rw [hm]
  rcases le_or_gt m 0 with hm0 | hm1
  · have hmR : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr hm0
    rw [abs_of_nonneg (by linarith)]; linarith
  · have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    rw [abs_of_nonpos (by linarith)]; linarith

/-- The nearest-integer distance of `1 / 2` is `1 / 2`. -/
theorem distInt_half : distInt (1 / 2) = 1 / 2 := by
  simp [one_div]

/-- Every half-integer `m + 1 / 2` (`m ∈ ℤ`) has nearest-integer distance `1 / 2`. -/
theorem distInt_intCast_add_half (m : ℤ) : distInt ((m : ℝ) + 1 / 2) = 1 / 2 := by
  rw [add_comm, distInt_add_intCast, distInt_half]

/-- A real number `ξ` satisfies `Real.distInt ξ < 1 / 2` if and only if `ξ` is not a
half-integer `m + 1 / 2` (`m ∈ ℤ`). -/
theorem distInt_lt_half_iff {ξ : ℝ} : distInt ξ < 1 / 2 ↔ ∀ m : ℤ, ξ ≠ m + 1 / 2 := by
  refine ⟨fun hlt m hm ↦ ?_, fun hne ↦ (distInt_le_half ξ).lt_of_ne fun heq ↦ ?_⟩
  · subst hm; rw [distInt_intCast_add_half] at hlt; exact lt_irrefl _ hlt
  · rw [distInt_def] at heq
    rcases (abs_eq (by positivity : (0 : ℝ) ≤ 1 / 2)).mp heq with hpos | hneg
    · exact hne (round ξ) (by linarith)
    · exact hne (round ξ - 1) (by push_cast; linarith)

/-- Every irrational real number `ξ` satisfies `Real.distInt ξ < 1 / 2`. -/
theorem _root_.Irrational.distInt_lt_half {ξ : ℝ} (hξ : Irrational ξ) : distInt ξ < 1 / 2 :=
  distInt_lt_half_iff.mpr fun m hm ↦ hξ.ne_rat (m + 1 / 2) (by push_cast; exact hm)

private lemma round_eq_of_abs_sub_lt_half {x : ℝ} {m : ℤ} (h : |x - m| < 1 / 2) :
    round x = m := by
  have hr : |x - round x| ≤ 1 / 2 := abs_sub_round x
  have hdiff : |((round x - m : ℤ) : ℝ)| < 1 := by
    calc |((round x - m : ℤ) : ℝ)| = |(x - m) - (x - round x)| := by push_cast; ring_nf
      _ ≤ |x - m| + |x - round x| := abs_sub _ _
      _ < 1 := by linarith
  exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp (by exact_mod_cast hdiff))

private lemma abs_sub_lt_of_abs_sub_lt_half {x : ℝ} {m p' : ℤ}
    (hm : |x - m| < 1 / 2) (hp' : p' ≠ m) : |x - m| < |x - p'| := by
  have h1 : (1 : ℝ) ≤ |(m - p' : ℤ)| :=
    by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hp'.symm)
  have htri : |(m : ℝ) - p'| ≤ |x - m| + |x - p'| := by
    calc |(m : ℝ) - p'| = |(x - p') - (x - m)| := by ring_nf
      _ ≤ |x - p'| + |x - m| := abs_sub _ _
      _ = |x - m| + |x - p'| := add_comm _ _
  push_cast at h1; linarith

private lemma abs_sub_lt_half_of_forall_ne {x : ℝ} {p : ℤ}
    (h : ∀ p' : ℤ, p' ≠ p → |x - p| < |x - p'|) : |x - p| < 1 / 2 := by
  rcases le_or_gt (p : ℝ) x with hle | hgt
  · have hlt := h (p + 1) (by omega)
    rw [abs_of_nonneg (by linarith)] at hlt ⊢; push_cast at hlt
    rcases le_or_gt x (p + 1) with hle' | hgt'
    · rw [abs_of_nonpos (by linarith)] at hlt; linarith
    · rw [abs_of_nonneg (by linarith)] at hlt; linarith
  · have hlt := h (p - 1) (by omega)
    rw [abs_of_nonpos (by linarith)] at hlt ⊢; push_cast at hlt
    rcases le_or_gt (p - 1 : ℝ) x with hle' | hgt'
    · rw [abs_of_nonneg (by linarith)] at hlt; linarith
    · rw [abs_of_nonpos (by linarith)] at hlt; linarith

/-! ### Coprimality, nearest-integer identification, comparison of kinds, and separation -/

/-- Every best approximation `(p, q)` of the first kind is reduced (`gcd(|p|, q) = 1`). -/
theorem IsBestApproxFirstKind.coprime {ξ : ℝ} {p : ℤ} {q : ℕ}
    (h : IsBestApproxFirstKind ξ p q) : Nat.Coprime p.natAbs q := by
  rw [Nat.Coprime]
  set d := Nat.gcd p.natAbs q
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right p.natAbs h.1
  by_contra hd1
  obtain ⟨q', hq'⟩ : d ∣ q := Nat.gcd_dvd_right p.natAbs q
  obtain ⟨p', hp'⟩ : (d : ℤ) ∣ p := Int.natCast_dvd.mpr (Nat.gcd_dvd_left p.natAbs q)
  have hq'1 : 1 ≤ q' := by
    rcases eq_or_ne q' 0 with rfl | hne
    · exact absurd (hq'.trans (mul_zero d)) (by have := h.1; omega)
    · omega
  have hq'lt : q' < q := by
    calc q' = 1 * q' := (one_mul q').symm
      _ < d * q' := Nat.mul_lt_mul_of_pos_right (by omega) hq'1
      _ = q := hq'.symm
  have hlt := h.2 p' q' hq'1 hq'lt.le (fun heq ↦ hq'lt.ne (congrArg Prod.snd heq))
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have heq : (p : ℝ) / q = (p' : ℝ) / q' := by
    rw [hp', hq']; push_cast; exact mul_div_mul_left (p' : ℝ) (q' : ℝ) hdR
  exact lt_irrefl _ (heq ▸ hlt)

/-- Equivalent characterization of `Real.IsBestApproxFirstKind` via coprimality and strict
comparison against all distinct rationals `(p' : ℚ) / q' ≠ (p : ℚ) / q` with `1 ≤ q' ≤ q`. -/
theorem isBestApproxFirstKind_iff_coprime {ξ : ℝ} {p : ℤ} {q : ℕ} :
    IsBestApproxFirstKind ξ p q ↔
      1 ≤ q ∧ Nat.Coprime p.natAbs q ∧
        ∀ p' : ℤ, ∀ q' : ℕ, 1 ≤ q' → q' ≤ q → (p' : ℚ) / q' ≠ (p : ℚ) / q →
          |ξ - (p : ℝ) / q| < |ξ - (p' : ℝ) / q'| := by
  refine ⟨fun h ↦ ⟨h.1, h.coprime, fun p' q' hq'1 hq'q hne ↦
      h.2 p' q' hq'1 hq'q (fun heq ↦ hne (by cases heq; rfl))⟩,
    fun ⟨hq1, hcop, h⟩ ↦ ⟨hq1, fun p' q' hq'1 hq'q hne ↦ h p' q' hq'1 hq'q fun hrat ↦ hne ?_⟩⟩
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq'_ne : (q' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcrossQ : (p' : ℚ) * q = (p : ℚ) * q' := by
    have := (div_eq_div_iff hq'_ne hq_ne).mp hrat
    exact this
  have hcross : p' * (q : ℤ) = p * (q' : ℤ) := by exact_mod_cast hcrossQ
  have habs : p'.natAbs * q = p.natAbs * q' := by
    have := congrArg Int.natAbs hcross
    simpa [Int.natAbs_mul] using this
  have hdvd : q ∣ q' :=
    hcop.symm.dvd_of_dvd_mul_left ⟨p'.natAbs, habs.symm.trans (mul_comm _ _)⟩
  have hq_eq : q' = q := le_antisymm hq'q (Nat.le_of_dvd hq'1 hdvd)
  subst hq_eq
  have hp_eq : p' = p := mul_right_cancel₀ (Int.natCast_ne_zero.mpr (by omega)) hcross
  exact Prod.ext hp_eq rfl

/-- Strict error decrease for best approximations of the first kind: if `(p, q)` is a best
approximation of the first kind to `ξ`, then `|ξ - p / q| < |ξ - p' / q'|` for every
`1 ≤ q' < q` and every `p' ∈ ℤ`. -/
theorem IsBestApproxFirstKind.abs_sub_div_lt_of_lt {ξ : ℝ} {p : ℤ} {q : ℕ}
    (h : IsBestApproxFirstKind ξ p q) {p' : ℤ} {q' : ℕ} (hq'1 : 1 ≤ q') (hq'lt : q' < q) :
    |ξ - (p : ℝ) / q| < |ξ - (p' : ℝ) / q'| :=
  h.2 p' q' hq'1 hq'lt.le (fun heq ↦ hq'lt.ne (congrArg Prod.snd heq))

/-- For every best approximation `(p, q)` of the first kind to `ξ`, the homogeneous error
satisfies `|q * ξ - p| < 1 / 2`. -/
theorem IsBestApproxFirstKind.abs_mul_sub_lt_half {ξ : ℝ} {p : ℤ} {q : ℕ}
    (h : IsBestApproxFirstKind ξ p q) : |(q : ℝ) * ξ - p| < 1 / 2 := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast h.1
  refine abs_sub_lt_half_of_forall_ne fun p' hp' ↦ ?_
  have hlt := h.2 p' q h.1 le_rfl (fun heq ↦ hp' (congrArg Prod.fst heq))
  have hmul := mul_lt_mul_of_pos_left hlt hq_pos
  have heq : ∀ m : ℤ, (q : ℝ) * |ξ - (m : ℝ) / q| = |(q : ℝ) * ξ - m| := fun m ↦ by
    calc (q : ℝ) * |ξ - (m : ℝ) / q|
        = |(q : ℝ)| * |ξ - (m : ℝ) / q| := by rw [abs_of_pos hq_pos]
      _ = |(q : ℝ) * (ξ - (m : ℝ) / q)| := (abs_mul _ _).symm
      _ = |(q : ℝ) * ξ - m| := by rw [mul_sub, mul_div_cancel₀ _ hq_pos.ne']
  rwa [heq p, heq p'] at hmul

/-- For every best approximation `(p, q)` of the first kind to `ξ`, `p = round (q * ξ)`. -/
theorem IsBestApproxFirstKind.eq_round {ξ : ℝ} {p : ℤ} {q : ℕ}
    (h : IsBestApproxFirstKind ξ p q) : p = round ((q : ℝ) * ξ) :=
  (round_eq_of_abs_sub_lt_half h.abs_mul_sub_lt_half).symm

/-- Every best approximation `(p, q)` of the first kind to a rational number `r : ℚ` satisfies
`q ≤ r.den`. -/
theorem IsBestApproxFirstKind.den_le_of_ratCast {r : ℚ} {p : ℤ} {q : ℕ}
    (h : IsBestApproxFirstKind (r : ℝ) p q) : q ≤ r.den := by
  by_contra hlt
  have herr := h.abs_sub_div_lt_of_lt (p' := r.num) r.pos (Nat.lt_of_not_le hlt)
  rw [← Rat.cast_def, sub_self, abs_zero] at herr
  exact herr.not_ge (abs_nonneg _)

/-- Every rational number `r : ℚ` has only finitely many best approximations of the first kind. -/
theorem finite_setOf_isBestApproxFirstKind_ratCast (r : ℚ) :
    {x : ℤ × ℕ | IsBestApproxFirstKind (r : ℝ) x.1 x.2}.Finite := by
  refine (((Finset.Icc 1 r.den).image fun q : ℕ ↦
    (round ((q : ℝ) * r), q)).finite_toSet).subset ?_
  rintro ⟨p, q⟩ h
  change IsBestApproxFirstKind (r : ℝ) p q at h
  simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_Icc]
  exact ⟨q, ⟨h.1, h.den_le_of_ratCast⟩, Prod.ext h.eq_round.symm rfl⟩

/-- Every best approximation `(p, q)` of the second kind is reduced (`gcd(|p|, q) = 1`). -/
theorem IsBestApproxSecondKind.coprime {ξ : ℝ} {p : ℤ} {q : ℕ}
    (h : IsBestApproxSecondKind ξ p q) : Nat.Coprime p.natAbs q := by
  rw [Nat.Coprime]
  set d := Nat.gcd p.natAbs q
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right p.natAbs h.1
  by_contra hd1
  obtain ⟨q', hq'⟩ : d ∣ q := Nat.gcd_dvd_right p.natAbs q
  obtain ⟨p', hp'⟩ : (d : ℤ) ∣ p := Int.natCast_dvd.mpr (Nat.gcd_dvd_left p.natAbs q)
  have hq'1 : 1 ≤ q' := by
    rcases eq_or_ne q' 0 with rfl | hne
    · exact absurd (hq'.trans (mul_zero d)) (by have := h.1; omega)
    · omega
  have hq'lt : q' < q := by
    calc q' = 1 * q' := (one_mul q').symm
      _ < d * q' := Nat.mul_lt_mul_of_pos_right (by omega) hq'1
      _ = q := hq'.symm
  have hlt := h.2.2 q' hq'1 hq'lt p'
  have hscale : |(q : ℝ) * ξ - p| = (d : ℝ) * |(q' : ℝ) * ξ - p'| := by
    rw [show (q : ℝ) * ξ - p = (d : ℝ) * ((q' : ℝ) * ξ - p') by rw [hq', hp']; push_cast; ring,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  exact hlt.not_ge (hscale ▸ le_mul_of_one_le_left (abs_nonneg _) hdR)

/-- For every best approximation `(p, q)` of the second kind to `ξ`, the homogeneous error
satisfies `|q * ξ - p| < 1 / 2`. -/
theorem IsBestApproxSecondKind.abs_mul_sub_lt_half {ξ : ℝ} {p : ℤ} {q : ℕ}
    (h : IsBestApproxSecondKind ξ p q) : |(q : ℝ) * ξ - p| < 1 / 2 :=
  abs_sub_lt_half_of_forall_ne h.2.1

/-- For every best approximation `(p, q)` of the second kind to `ξ`, `p = round (q * ξ)`. -/
theorem IsBestApproxSecondKind.eq_round {ξ : ℝ} {p : ℤ} {q : ℕ}
    (h : IsBestApproxSecondKind ξ p q) : p = round ((q : ℝ) * ξ) :=
  (round_eq_of_abs_sub_lt_half h.abs_mul_sub_lt_half).symm

/-- For every best approximation `(p, q)` of the second kind to `ξ`,
`|q * ξ - p| = Real.distInt (q * ξ)`. -/
theorem IsBestApproxSecondKind.abs_mul_sub_eq_distInt {ξ : ℝ} {p : ℤ} {q : ℕ}
    (h : IsBestApproxSecondKind ξ p q) : |(q : ℝ) * ξ - p| = distInt (q * ξ) := by
  rw [h.eq_round, distInt_def]

/-- For every best approximation `(p, q)` of the second kind to `ξ`,
`Real.distInt (q * ξ) < 1 / 2`. -/
theorem IsBestApproxSecondKind.distInt_lt_half {ξ : ℝ} {p : ℤ} {q : ℕ}
    (h : IsBestApproxSecondKind ξ p q) : distInt (q * ξ) < 1 / 2 := by
  rw [← h.abs_mul_sub_eq_distInt]; exact h.abs_mul_sub_lt_half

/-- If `(p, q)` is a best approximation of the second kind to `ξ`, then `q` is a best
approximation denominator for `ξ`. -/
theorem IsBestApproxSecondKind.isBestApproxDen {ξ : ℝ} {p : ℤ} {q : ℕ}
    (h : IsBestApproxSecondKind ξ p q) : IsBestApproxDen ξ q :=
  ⟨h.1, fun q' hq'1 hq'lt ↦ by
    rw [← h.abs_mul_sub_eq_distInt, distInt_def]
    exact h.2.2 q' hq'1 hq'lt (round ((q' : ℝ) * ξ))⟩

/-- Conversely, if `q` is a best approximation denominator for `ξ` and either `2 ≤ q` or
`Real.distInt ξ < 1 / 2`, then `(round (q * ξ), q)` is a best approximation of the second kind
to `ξ`. -/
theorem IsBestApproxDen.isBestApproxSecondKind_round {ξ : ℝ} {q : ℕ}
    (hq : IsBestApproxDen ξ q) (h : 2 ≤ q ∨ distInt ξ < 1 / 2) :
    IsBestApproxSecondKind ξ (round ((q : ℝ) * ξ)) q := by
  have hlt_half : distInt (q * ξ) < 1 / 2 := by
    rcases eq_or_ne q 1 with rfl | hq1
    · simpa using h.resolve_left (by decide)
    · calc distInt (q * ξ) < distInt ((1 : ℕ) * ξ) := hq.2 1 le_rfl (by have := hq.1; omega)
        _ = distInt ξ := by simp
        _ ≤ 1 / 2 := distInt_le_half ξ
  rw [distInt_def] at hlt_half
  refine ⟨hq.1, fun p' hp' ↦ abs_sub_lt_of_abs_sub_lt_half hlt_half hp',
    fun q' hq'1 hq'lt p' ↦ ?_⟩
  rw [← distInt_def]
  exact (hq.2 q' hq'1 hq'lt).trans_le (distInt_le_abs_sub_int (q' * ξ) p')

/-- When `2 ≤ q` or `Real.distInt ξ < 1 / 2`, `(round (q * ξ), q)` is a best approximation of the
second kind to `ξ` if and only if `q` is a best approximation denominator for `ξ`. -/
theorem isBestApproxSecondKind_round_iff {ξ : ℝ} {q : ℕ} (h : 2 ≤ q ∨ distInt ξ < 1 / 2) :
    IsBestApproxSecondKind ξ (round ((q : ℝ) * ξ)) q ↔ IsBestApproxDen ξ q :=
  ⟨IsBestApproxSecondKind.isBestApproxDen, fun hq ↦ hq.isBestApproxSecondKind_round h⟩

/-- For irrational `ξ`, every best approximation denominator `q` yields a best approximation
`(round (q * ξ), q)` of the second kind. -/
theorem IsBestApproxDen.isBestApproxSecondKind_round_of_irrational {ξ : ℝ} (hξ : Irrational ξ)
    {q : ℕ} (hq : IsBestApproxDen ξ q) :
    IsBestApproxSecondKind ξ (round ((q : ℝ) * ξ)) q :=
  hq.isBestApproxSecondKind_round (Or.inr hξ.distInt_lt_half)

/-- Every best approximation `(p, q)` of the second kind to `ξ` is a best approximation of the
first kind to `ξ`. -/
theorem IsBestApproxSecondKind.isBestApproxFirstKind {ξ : ℝ} {p : ℤ} {q : ℕ}
    (h : IsBestApproxSecondKind ξ p q) : IsBestApproxFirstKind ξ p q := by
  refine ⟨h.1, fun p' q' hq'1 hq'q hne ↦ ?_⟩
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast h.1
  have hq'_pos : (0 : ℝ) < q' := by exact_mod_cast hq'1
  have eq1 : |ξ - (p : ℝ) / q| = |(q : ℝ) * ξ - p| / q := by
    rw [show ξ - (p : ℝ) / q = ((q : ℝ) * ξ - p) / q by field_simp, abs_div, abs_of_pos hq_pos]
  have eq2 : |ξ - (p' : ℝ) / q'| = |(q' : ℝ) * ξ - p'| / q' := by
    rw [show ξ - (p' : ℝ) / q' = ((q' : ℝ) * ξ - p') / q' by field_simp,
      abs_div, abs_of_pos hq'_pos]
  rw [eq1, eq2]
  rcases eq_or_lt_of_le hq'q with rfl | hlt
  · exact div_lt_div_of_pos_right (h.2.1 p' fun hp ↦ hne (by rw [hp])) hq'_pos
  · have hlin := h.2.2 q' hq'1 hlt p'
    calc |(q : ℝ) * ξ - p| / q < |(q' : ℝ) * ξ - p'| / q := div_lt_div_of_pos_right hlin hq_pos
      _ < |(q' : ℝ) * ξ - p'| / q' :=
        div_lt_div_of_pos_left ((abs_nonneg _).trans_lt hlin) hq'_pos (by exact_mod_cast hlt)

/-! ### Explicit separation and non-vacuity witnesses -/

private lemma seven_div_five_lt_sqrt_two : (7 / 5 : ℝ) < √2 := by
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 7 / 5)]
  exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

private lemma sqrt_two_lt_three_div_two : √2 < (3 / 2 : ℝ) := by
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 / 2)]
  exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

private lemma two_div_five_lt_distInt_sqrt_two : (2 / 5 : ℝ) < distInt √2 := by
  have hlo := seven_div_five_lt_sqrt_two
  have hhi := sqrt_two_lt_three_div_two
  obtain ⟨m, hm⟩ := exists_int_distInt_eq √2
  rw [hm]
  rcases le_or_gt m 1 with hm1 | hm2
  · have hmR : (m : ℝ) ≤ 1 := by exact_mod_cast hm1
    rw [abs_of_nonneg (by linarith)]; linarith
  · have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    rw [abs_of_nonpos (by linarith)]; linarith

private lemma irrational_sqrt_two_div_two : Irrational (√2 / 2) := by
  simpa [div_eq_mul_inv] using irrational_sqrt_two.mul_ratCast (q := (2 : ℚ)⁻¹) (by norm_num)

/-- At `ξ = √2 / 2`, `q = 2` is *not* a best approximation denominator:
`Real.distInt (2 * (√2 / 2)) = √2 - 1 > 1 - √2 / 2 = Real.distInt (√2 / 2)`. -/
theorem not_isBestApproxDen_sqrt_two_div_two_two : ¬IsBestApproxDen (√2 / 2) 2 := by
  intro h
  have hlt := h.2 1 le_rfl one_lt_two
  have h2 : distInt ((2 : ℕ) * (√2 / 2)) = distInt √2 := by congr 1; push_cast; ring
  have hlo := seven_div_five_lt_sqrt_two
  have hhi := sqrt_two_lt_three_div_two
  have h1 : distInt ((1 : ℕ) * (√2 / 2)) ≤ 3 / 10 := by
    calc distInt ((1 : ℕ) * (√2 / 2)) = distInt (√2 / 2) := by simp
      _ ≤ |√2 / 2 - (1 : ℤ)| := distInt_le_abs_sub_int (√2 / 2) 1
      _ = 1 - √2 / 2 := by push_cast; rw [abs_of_nonpos (by linarith)]; ring
      _ ≤ 3 / 10 := by linarith
  linarith [two_div_five_lt_distInt_sqrt_two]

/-- At `ξ = √2 / 2`, the coprime pair `(1, 2)` is *not* a best approximation of the second kind. -/
theorem not_isBestApproxSecondKind_sqrt_two_div_two_one_two :
    ¬IsBestApproxSecondKind (√2 / 2) 1 2 :=
  fun h ↦ not_isBestApproxDen_sqrt_two_div_two_two h.isBestApproxDen

/-- At `ξ = √2 / 2`, the coprime pair `(1, 2)` *is* a best approximation of the first kind. -/
theorem isBestApproxFirstKind_sqrt_two_div_two_one_two :
    IsBestApproxFirstKind (√2 / 2) 1 2 := by
  have hlo := seven_div_five_lt_sqrt_two
  have hhi := sqrt_two_lt_three_div_two
  have herr : |√2 / 2 - (1 : ℤ) / (2 : ℕ)| < 1 / 4 := by
    push_cast; rw [abs_of_nonneg (by linarith)]; linarith
  refine ⟨by decide, fun p' q' hq'1 hq'2 hne ↦ herr.trans ?_⟩
  rcases (by omega : q' = 1 ∨ q' = 2) with rfl | rfl
  · push_cast; rw [div_one]
    rcases le_or_gt p' 0 with hp0 | hp1
    · have hpR : (p' : ℝ) ≤ 0 := Int.cast_nonpos.mpr hp0
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hpR : (1 : ℝ) ≤ p' := by exact_mod_cast hp1
      rw [abs_of_nonpos (by linarith)]; linarith
  · have hp'1 : p' ≠ 1 := fun hp ↦ hne (by subst hp; rfl)
    push_cast
    rcases lt_trichotomy p' 1 with hp0 | rfl | hp2
    · have hpR : (p' : ℝ) ≤ 0 := by exact_mod_cast (show p' ≤ 0 by omega)
      rw [abs_of_nonneg (by linarith)]; linarith
    · exact absurd rfl hp'1
    · have hpR : (2 : ℝ) ≤ p' := by exact_mod_cast hp2
      rw [abs_of_nonpos (by linarith)]; linarith

/-- At `ξ = √2 / 2`, `(0, 1)` is not a best approximation of the first kind. -/
theorem not_isBestApproxFirstKind_sqrt_two_div_two_zero_one :
    ¬IsBestApproxFirstKind (√2 / 2) 0 1 := by
  rw [isBestApproxFirstKind_one_iff]; intro h
  have hlo := seven_div_five_lt_sqrt_two
  have hhi := sqrt_two_lt_three_div_two
  have hlt := h 1 one_ne_zero
  push_cast at hlt
  rw [sub_zero, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)] at hlt
  linarith

/-- At `ξ = √2`, `(3, 2)` is a best approximation of the second kind. -/
theorem isBestApproxSecondKind_sqrt_two_three_two : IsBestApproxSecondKind √2 3 2 := by
  have h2sqrt : (14 / 5 : ℝ) < 2 * √2 := by
    have hsq : (14 / 5 : ℝ) ^ 2 < (2 * √2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hhi := sqrt_two_lt_three_div_two
  have herr : |(2 : ℕ) * √2 - (3 : ℤ)| < 1 / 5 := by
    push_cast; rw [abs_of_nonpos (by linarith)]; linarith
  refine ⟨by decide, fun p' hp' ↦ abs_sub_lt_of_abs_sub_lt_half (by linarith) hp',
    fun q' hq'1 hq'lt p' ↦ ?_⟩
  obtain rfl : q' = 1 := by omega
  calc |(2 : ℕ) * √2 - (3 : ℤ)| < 1 / 5 := herr
    _ < 2 / 5 := by norm_num
    _ < distInt √2 := two_div_five_lt_distInt_sqrt_two
    _ = distInt ((1 : ℕ) * √2) := by simp
    _ ≤ |((1 : ℕ) : ℝ) * √2 - p'| := distInt_le_abs_sub_int _ p'

/-- At `ξ = √2`, `q = 2` is a best approximation denominator. -/
theorem isBestApproxDen_sqrt_two_two : IsBestApproxDen √2 2 :=
  isBestApproxSecondKind_sqrt_two_three_two.isBestApproxDen

/-- At `ξ = √2`, `(3, 2)` is a best approximation of the first kind. -/
theorem isBestApproxFirstKind_sqrt_two_three_two : IsBestApproxFirstKind √2 3 2 :=
  isBestApproxSecondKind_sqrt_two_three_two.isBestApproxFirstKind

/-- At the half-integer `ξ = 1 / 2`, no integer `p` forms a best approximation `(p, 1)` of the
second kind, even though `q = 1` is a best approximation denominator. -/
theorem not_isBestApproxSecondKind_half_one (p : ℤ) : ¬IsBestApproxSecondKind (1 / 2) p 1 := by
  intro h
  have hlt := h.distInt_lt_half
  simp only [Nat.cast_one, one_mul, distInt_half] at hlt
  exact lt_irrefl _ hlt

/-- Strict separation witness: there exist an irrational `ξ ∈ ℝ` and a coprime pair `(p, q)` that
is a best approximation of the first kind to `ξ`, while `q` is not a best approximation
denominator and `(p, q)` is not a best approximation of the second kind. -/
theorem exists_isBestApproxFirstKind_and_not_isBestApproxSecondKind :
    ∃ (ξ : ℝ) (p : ℤ) (q : ℕ), Irrational ξ ∧ Nat.Coprime p.natAbs q ∧
      IsBestApproxFirstKind ξ p q ∧ ¬IsBestApproxDen ξ q ∧ ¬IsBestApproxSecondKind ξ p q :=
  ⟨√2 / 2, 1, 2, irrational_sqrt_two_div_two, by decide,
    isBestApproxFirstKind_sqrt_two_div_two_one_two, not_isBestApproxDen_sqrt_two_div_two_two,
    not_isBestApproxSecondKind_sqrt_two_div_two_one_two⟩

/-- Nontrivial positive witness for `Real.IsBestApproxFirstKind` with irrational `ξ` and
`q ≥ 2`. -/
theorem exists_isBestApproxFirstKind :
    ∃ (ξ : ℝ) (p : ℤ) (q : ℕ), Irrational ξ ∧ 2 ≤ q ∧ IsBestApproxFirstKind ξ p q :=
  ⟨√2, 3, 2, irrational_sqrt_two, le_rfl, isBestApproxFirstKind_sqrt_two_three_two⟩

/-- Nontrivial negative witness for `Real.IsBestApproxFirstKind` with irrational `ξ` and
`q ≥ 1`. -/
theorem exists_not_isBestApproxFirstKind :
    ∃ (ξ : ℝ) (p : ℤ) (q : ℕ), Irrational ξ ∧ 1 ≤ q ∧ ¬IsBestApproxFirstKind ξ p q :=
  ⟨√2 / 2, 0, 1, irrational_sqrt_two_div_two, le_rfl,
    not_isBestApproxFirstKind_sqrt_two_div_two_zero_one⟩

/-- Nontrivial positive witness for `Real.IsBestApproxSecondKind` with irrational `ξ` and
`q ≥ 2`. -/
theorem exists_isBestApproxSecondKind :
    ∃ (ξ : ℝ) (p : ℤ) (q : ℕ), Irrational ξ ∧ 2 ≤ q ∧ IsBestApproxSecondKind ξ p q :=
  ⟨√2, 3, 2, irrational_sqrt_two, le_rfl, isBestApproxSecondKind_sqrt_two_three_two⟩

/-- Nontrivial negative witness for `Real.IsBestApproxSecondKind` with irrational `ξ` and
`q ≥ 2`. -/
theorem exists_not_isBestApproxSecondKind :
    ∃ (ξ : ℝ) (p : ℤ) (q : ℕ), Irrational ξ ∧ 2 ≤ q ∧ ¬IsBestApproxSecondKind ξ p q :=
  ⟨√2 / 2, 1, 2, irrational_sqrt_two_div_two, le_rfl,
    not_isBestApproxSecondKind_sqrt_two_div_two_one_two⟩

/-- Nontrivial positive witness for `Real.IsBestApproxDen` with irrational `ξ` and `q ≥ 2`. -/
theorem exists_isBestApproxDen :
    ∃ (ξ : ℝ) (q : ℕ), Irrational ξ ∧ 2 ≤ q ∧ IsBestApproxDen ξ q :=
  ⟨√2, 2, irrational_sqrt_two, le_rfl, isBestApproxDen_sqrt_two_two⟩

/-- Nontrivial negative witness for `Real.IsBestApproxDen` with irrational `ξ` and `q ≥ 1`. -/
theorem exists_not_isBestApproxDen :
    ∃ (ξ : ℝ) (q : ℕ), Irrational ξ ∧ 1 ≤ q ∧ ¬IsBestApproxDen ξ q :=
  ⟨√2 / 2, 2, irrational_sqrt_two_div_two, by decide, not_isBestApproxDen_sqrt_two_div_two_two⟩

end Real
