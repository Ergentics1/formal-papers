module

public import Mathlib.Algebra.Order.Floor.Semifield
public import TauCeti.Algebra.Order.Floor.Div

import Mathlib.Algebra.Order.Floor.Ring

/-!
# Ceiling and Floor Division Identities over Linearly Ordered Semifields and Fields

This file establishes exact Euclidean quotient formulas and ceiling-to-floor identities for the
natural-number and integer ceiling and floor maps (`Nat.ceil`, `Nat.floor`, `Int.ceil`,
`Int.floor`) applied to quotients over linearly ordered semifields (`FloorSemiring`) and linearly
ordered fields (`FloorRing`), extending `TauCeti.Algebra.Order.Floor.Div` and Mathlib's `CeilDiv`
interface.

## Main declarations

- `Int.neg_ediv_of_pos`, `Int.neg_neg_ediv_of_pos`, `Int.exists_neg_ediv_ne_of_neg`: negation
  duality between `(-a) / b` and `-((a + b - 1) / b)` for positive Euclidean divisors `b > 0` in
  `ℤ`, together with a negative-divisor sharpness witness.
- `Nat.ceil_div_natCast`, `Nat.ceil_div_ofNat`, `Nat.ceil_div_natCast_eq_ceilDiv`,
  `Nat.ceil_natCast_div_eq_ceilDiv`, `Nat.ceil_div_eq_add_sub_one_div`, `Nat.ceil_sub_div_of_lt`,
  `Nat.sum_range_ceil_sub_div`: unconditional natural-ceiling quotient identities over a linearly
  ordered semifield, agreement with `CeilDiv` (`⌈(a : K) / (b : K)⌉₊ = a ⌈/⌉ b`), and Hermite's
  shifted ceiling-division identity in `K`.
- `Int.ceil_div_intCast_of_pos`, `Int.ceil_div_natCast`, `Int.ceil_intCast_div_intCast_of_pos`,
  `Int.ceil_intCast_div_natCast`, `Int.ceil_natCast_div_natCast`: exact integer-ceiling quotient
  formulas over a linearly ordered field.
- `Int.ceil_intCast_div_eq_floor`, `Int.ceil_intCast_div_natCast_eq_floor`,
  `Int.exists_ceil_intCast_div_ne_floor_of_neg`, `Nat.ceil_natCast_div_eq_floor`,
  `Nat.ceil_natCast_div_eq_floor_add_sub_one`: ceiling-to-floor identities rewriting ceilings of
  integer and natural quotients as floors of shifted quotients `(a + b - 1) / b`.
-/

public section

section IntEuclideanCeiling

namespace Int

/-- For integers `a, b : ℤ` with `0 < b`, the Euclidean quotient `(-a) / b` equals
`-((a + b - 1) / b)`. -/
theorem neg_ediv_of_pos {b : ℤ} (hb : 0 < b) (a : ℤ) :
    (-a) / b = -((a + b - 1) / b) := by
  refine eq_of_forall_le_iff fun c ↦ ?_
  rw [Int.le_ediv_iff_mul_le hb, le_neg (a := c),
    ← Int.lt_add_one_iff (a := (a + b - 1) / b), Int.ediv_lt_iff_lt_mul hb]
  have hmul : (-c + 1) * b = -(c * b) + b := by
    rw [add_mul, neg_mul, one_mul]
  omega

/-- For integers `a, b : ℤ` with `0 < b`, negating the Euclidean quotient `(-a) / b` recovers
`(a + b - 1) / b`. -/
theorem neg_neg_ediv_of_pos {b : ℤ} (hb : 0 < b) (a : ℤ) :
    -((-a) / b) = (a + b - 1) / b := by
  rw [neg_ediv_of_pos hb, neg_neg]

/-- Sharpness of `0 < b` in `Int.neg_ediv_of_pos`: Euclidean division in `ℤ` uses non-negative
remainders `0 ≤ r < |b|`, so `(-a) / b = -((a + b - 1) / b)` can fail when `b < 0`. -/
theorem exists_neg_ediv_ne_of_neg :
    ∃ a b : ℤ, b < 0 ∧ (-a) / b ≠ -((a + b - 1) / b) :=
  ⟨1, -2, by decide, by decide⟩

end Int

end IntEuclideanCeiling

section LinearOrderedSemifield

namespace Nat

variable {K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]

/-- Over a linearly ordered semifield `K` with a natural floor and ceiling structure, for every
`a : K` and every `n : ℕ` (including `n = 0`), `⌈a / (n : K)⌉₊ = (⌈a⌉₊ + n - 1) / n`. -/
theorem ceil_div_natCast (a : K) (n : ℕ) :
    ⌈a / (n : K)⌉₊ = (⌈a⌉₊ + n - 1) / n := by
  by_cases hn : n = 0
  · subst hn
    simp
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    refine eq_of_forall_ge_iff fun c ↦ ?_
    rw [Nat.ceil_le, div_le_iff₀ (Nat.cast_pos.mpr hn_pos), Nat.div_le_iff_le_mul_add_pred hn_pos,
      Nat.add_sub_assoc hn_pos, Nat.add_le_add_iff_right, mul_comm, ← Nat.cast_mul, Nat.ceil_le]

/-- `ofNat` specialization of `Nat.ceil_div_natCast` for numeric denominators `n ≥ 2`. -/
theorem ceil_div_ofNat (a : K) (n : ℕ) [n.AtLeastTwo] :
    ⌈a / ofNat(n)⌉₊ = (⌈a⌉₊ + ofNat(n) - 1) / ofNat(n) :=
  ceil_div_natCast a n

/-- Over a linearly ordered semifield `K` with a natural floor and ceiling structure, for every
`a : K` and every `n : ℕ`, `⌈a / (n : K)⌉₊` agrees with `⌈a⌉₊ ⌈/⌉ n`. -/
theorem ceil_div_natCast_eq_ceilDiv (a : K) (n : ℕ) :
    ⌈a / (n : K)⌉₊ = ⌈a⌉₊ ⌈/⌉ n := by
  rw [ceil_div_natCast, ceilDiv_eq_add_pred_div]

/-- Natural ceiling division `a ⌈/⌉ b` coincides unconditionally with the semifield quotient
ceiling `⌈(a : K) / (b : K)⌉₊` for all `a, b : ℕ`. -/
@[simp]
theorem ceil_natCast_div_eq_ceilDiv (a b : ℕ) :
    ⌈(a : K) / (b : K)⌉₊ = a ⌈/⌉ b := by
  rw [ceil_div_natCast_eq_ceilDiv, ceil_natCast]

/-- Explicit Euclidean quotient form of `Nat.ceil_natCast_div_eq_ceilDiv` for all `a, b : ℕ`. -/
theorem ceil_div_eq_add_sub_one_div (a b : ℕ) :
    ⌈(a : K) / (b : K)⌉₊ = (a + b - 1) / b := by
  rw [ceil_natCast_div_eq_ceilDiv, ceilDiv_eq_add_pred_div]

/-- Over a linearly ordered semifield `K` with `FloorSemiring K`, subtracting a natural shift
`i < e` from `e * ρ` and dividing by `e` has natural ceiling `ρ`. -/
theorem ceil_sub_div_of_lt {e i : ℕ} (hi : i < e) (ρ : ℕ) :
    ⌈((e * ρ - i : ℕ) : K) / (e : K)⌉₊ = ρ := by
  rw [ceil_natCast_div_eq_ceilDiv, ceilDiv_mul_sub_of_lt hi]

variable (K) in
/-- Hermite's truncated ceiling-division identity in a linearly ordered semifield `K`: for `0 < n`
and `r : ℕ`, summing `⌈((r - i : ℕ) : K) / (n : K)⌉₊` over `0 ≤ i < n` recovers `r`. -/
theorem sum_range_ceil_sub_div (r : ℕ) {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.range n, ⌈((r - i : ℕ) : K) / (n : K)⌉₊ = r := by
  simp [ceil_natCast_div_eq_ceilDiv, sum_range_sub_ceilDiv r hn]

/-- Over a linearly ordered semifield `K` with `FloorSemiring K`, for `0 < b` and any `a : ℕ`,
the ceiling `⌈(a : K) / (b : K)⌉₊` equals the floor `⌊((a + b - 1 : ℕ) : K) / (b : K)⌋₊`. -/
theorem ceil_natCast_div_eq_floor {b : ℕ} (hb : 0 < b) (a : ℕ) :
    ⌈(a : K) / (b : K)⌉₊ = ⌊((a + b - 1 : ℕ) : K) / (b : K)⌋₊ := by
  have hbK : (0 : K) < b := Nat.cast_pos.mpr hb
  refine le_antisymm ?_ ?_
  · set q := ⌊((a + b - 1 : ℕ) : K) / (b : K)⌋₊
    have hlt : ((a + b - 1 : ℕ) : K) < ((q + 1) * b : ℕ) := by
      rw [Nat.cast_mul, ← div_lt_iff₀ hbK]
      exact_mod_cast Nat.lt_floor_add_one (((a + b - 1 : ℕ) : K) / (b : K))
    have hnat : a + b - 1 < (q + 1) * b := Nat.cast_lt.mp hlt
    have haq : a ≤ q * b := by
      have hexp : (q + 1) * b = q * b + b := Nat.succ_mul q b
      omega
    exact Nat.ceil_le.mpr ((div_le_iff₀ hbK).mpr (by exact_mod_cast haq))
  · set c := ⌈(a : K) / (b : K)⌉₊
    have hac : a ≤ c * b := by
      have hK : (a : K) ≤ ((c * b : ℕ) : K) := by
        rw [Nat.cast_mul, ← div_le_iff₀ hbK]
        exact Nat.le_ceil _
      exact Nat.cast_le.mp hK
    have hlt : a + b - 1 < (c + 1) * b := by
      have hexp : (c + 1) * b = c * b + b := Nat.succ_mul c b
      omega
    have hltK : ((a + b - 1 : ℕ) : K) / (b : K) < ((c + 1 : ℕ) : K) := by
      rw [div_lt_iff₀ hbK, ← Nat.cast_mul]
      exact Nat.cast_lt.mpr hlt
    exact Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr hltK)

end Nat

end LinearOrderedSemifield

section LinearOrderedFieldFloorSemiring

namespace Nat

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]

/-- Over a linearly ordered field `K` with `FloorSemiring K`, for `0 < b` and `a : ℕ`,
`⌈(a : K) / (b : K)⌉₊ = ⌊((a : K) + (b : K) - 1) / (b : K)⌋₊`. -/
theorem ceil_natCast_div_eq_floor_add_sub_one {b : ℕ} (hb : 0 < b) (a : ℕ) :
    ⌈(a : K) / (b : K)⌉₊ = ⌊((a : K) + (b : K) - 1) / (b : K)⌋₊ := by
  have hsub : (a : K) + (b : K) - 1 = ((a + b - 1 : ℕ) : K) := by
    rw [Nat.cast_sub (le_trans hb (Nat.le_add_left b a)), Nat.cast_add, Nat.cast_one]
  rw [hsub, ceil_natCast_div_eq_floor hb]

end Nat

end LinearOrderedFieldFloorSemiring

section LinearOrderedFieldFloorRing

namespace Int

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- Over a linearly ordered field `K` with `FloorRing K`, for any integer `b > 0` and `a : K`,
`⌈a / (b : K)⌉ = (⌈a⌉ + b - 1) / b`. -/
theorem ceil_div_intCast_of_pos {b : ℤ} (hb : 0 < b) (a : K) :
    ⌈a / (b : K)⌉ = (⌈a⌉ + b - 1) / b := by
  rw [← neg_neg (a / (b : K)), ceil_neg, ← neg_div, floor_div_cast_of_nonneg hb.le, floor_neg,
    neg_neg_ediv_of_pos hb]

/-- Over a linearly ordered field `K` with `FloorRing K`, for any natural number `n > 0` and
`a : K`, `⌈a / (n : K)⌉ = (⌈a⌉ + (n : ℤ) - 1) / (n : ℤ)`. -/
theorem ceil_div_natCast {n : ℕ} (hn : 0 < n) (a : K) :
    ⌈a / (n : K)⌉ = (⌈a⌉ + (n : ℤ) - 1) / (n : ℤ) := by
  have h := ceil_div_intCast_of_pos (Int.natCast_pos.mpr hn) a
  rwa [Int.cast_natCast] at h

/-- Over a linearly ordered field `K` with `FloorRing K`, for integers `a, b : ℤ` with `0 < b`,
`⌈(a : K) / (b : K)⌉ = (a + b - 1) / b`. -/
theorem ceil_intCast_div_intCast_of_pos {b : ℤ} (hb : 0 < b) (a : ℤ) :
    ⌈(a : K) / (b : K)⌉ = (a + b - 1) / b := by
  rw [ceil_div_intCast_of_pos hb (a : K), ceil_intCast]

/-- Over a linearly ordered field `K` with `FloorRing K`, for `0 < n` and `a : ℤ`,
`⌈(a : K) / (n : K)⌉ = (a + (n : ℤ) - 1) / (n : ℤ)`. -/
theorem ceil_intCast_div_natCast {n : ℕ} (hn : 0 < n) (a : ℤ) :
    ⌈(a : K) / (n : K)⌉ = (a + (n : ℤ) - 1) / (n : ℤ) := by
  rw [ceil_div_natCast hn (a : K), ceil_intCast]

/-- Over a linearly ordered field `K` with `FloorRing K`, for `0 < n` and `a : ℕ`,
`⌈(a : K) / (n : K)⌉ = ((a : ℤ) + (n : ℤ) - 1) / (n : ℤ)`. -/
theorem ceil_natCast_div_natCast {n : ℕ} (hn : 0 < n) (a : ℕ) :
    ⌈(a : K) / (n : K)⌉ = ((a : ℤ) + (n : ℤ) - 1) / (n : ℤ) := by
  have h := ceil_intCast_div_natCast (K := K) hn (a : ℤ)
  rwa [Int.cast_natCast] at h

/-- Over a linearly ordered field `K` with `FloorRing K`, for integers `a, b : ℤ` with `0 < b`,
`⌈(a : K) / (b : K)⌉ = ⌊((a + b - 1 : ℤ) : K) / (b : K)⌋`. -/
theorem ceil_intCast_div_eq_floor {b : ℤ} (hb : 0 < b) (a : ℤ) :
    ⌈(a : K) / (b : K)⌉ = ⌊((a + b - 1 : ℤ) : K) / (b : K)⌋ := by
  rw [ceil_intCast_div_intCast_of_pos hb, floor_div_cast_of_nonneg hb.le, floor_intCast]

/-- Over a linearly ordered field `K` with `FloorRing K`, for `0 < n` and `a : ℤ`,
`⌈(a : K) / (n : K)⌉ = ⌊((a : K) + (n : K) - 1) / (n : K)⌋`. -/
theorem ceil_intCast_div_natCast_eq_floor {n : ℕ} (hn : 0 < n) (a : ℤ) :
    ⌈(a : K) / (n : K)⌉ = ⌊((a : K) + (n : K) - 1) / (n : K)⌋ := by
  have h := ceil_intCast_div_eq_floor (K := K) (Int.natCast_pos.mpr hn) a
  rwa [Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_natCast] at h

/-- Sharpness of `0 < b` in `Int.ceil_intCast_div_eq_floor`: for negative denominators `b < 0`,
`⌈(a : K) / (b : K)⌉` need not equal `⌊((a + b - 1 : ℤ) : K) / (b : K)⌋`. -/
theorem exists_ceil_intCast_div_ne_floor_of_neg :
    ∃ a b : ℤ, b < 0 ∧ ⌈(a : K) / (b : K)⌉ ≠ ⌊((a + b - 1 : ℤ) : K) / (b : K)⌋ := by
  refine ⟨1, -2, by decide, ?_⟩
  have hceil : ⌈((1 : ℤ) : K) / ((-2 : ℤ) : K)⌉ = 0 := by
    refine Int.ceil_eq_iff.mpr ⟨?_, ?_⟩
    · rw [Int.cast_zero, zero_sub, Int.cast_one, Int.cast_neg, Int.cast_ofNat, div_neg, lt_neg]
      norm_num
    · rw [Int.cast_zero, Int.cast_one]
      exact (div_neg_of_pos_of_neg zero_lt_one (by norm_num)).le
  have hfloor : ⌊((1 + -2 - 1 : ℤ) : K) / ((-2 : ℤ) : K)⌋ = 1 := by
    have hdiv : ((1 + -2 - 1 : ℤ) : K) / ((-2 : ℤ) : K) = 1 := by
      have hne : ((-2 : ℤ) : K) ≠ 0 := by norm_num
      exact (div_eq_one_iff_eq hne).mpr (by norm_num)
    rw [hdiv, Int.floor_one]
  rw [hceil, hfloor]
  exact zero_ne_one

end Int

end LinearOrderedFieldFloorRing
