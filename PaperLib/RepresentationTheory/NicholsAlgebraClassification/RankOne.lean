module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.NicholsQuotient
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.RingTheory.AdjoinRoot

/-!
# Quantum Truncation Orders and Complete Rank-One Nichols Algebra Classification

In rank one (`[Unique I]`), the free associative algebra `FreeAlgebra R I` on a single generator is
canonically isomorphic to `Polynomial R`, and the Woronowicz–Kharchenko Nichols algebra
`NicholsAlgebra q` over a field `K` is governed completely by the quantum truncation order
`NicholsAlgebra.quantumTruncOrder (q default default) ∈ ℕ∞`:

1. **Quantum truncation orders (`NicholsAlgebra.quantumTruncOrder`)**: for `v : R` in a semiring
   `R`, `quantumTruncOrder v : ℕ∞` is the least `n ≥ 2` with `QAnalogue.qInt v n = 0`, or `⊤`
   otherwise. Over integral domains, we prove exact $q$-factorial vanishing criteria
   (`quantumTruncOrder v = (n : ℕ∞) → ([m]_v! = 0 ↔ n ≤ m)` and
   `quantumTruncOrder v = ⊤ → [m]_v! ≠ 0`) and arithmetic formulas across characteristics,
   multiplicative orders, and primitive roots of unity (including `ζ_{12}`, `ζ_{12}^4`, `ζ_{12}^6`).
2. **Singleton free algebra polynomial isomorphism (`NicholsAlgebra.freeAlgebraUniqueAlgEquiv`)**:
   over any commutative semiring `R` and `[Unique I]`, sending `FreeAlgebra.ι R default` to
   `Polynomial.X` yields `FreeAlgebra R I ≃ₐ[R] Polynomial R` and identifies degree-`m` homogeneous
   projections with `(φ u).coeff m • (FreeAlgebra.ι R default ^ m)`.
3. **Rank-one Nichols algebra classification (`NicholsAlgebra.rankOneTruncatedAlgEquiv`,
   `NicholsAlgebra.rankOnePolyAlgEquiv`, `NicholsAlgebra.finite_nicholsAlgebra_unique_iff`)**:
   over `[Field K]` and `[Unique I]`, `NicholsAlgebra q` is isomorphic to
   `Polynomial K ⧸ Ideal.span {X ^ n}` of dimension `n` with power basis `(x_0^j)_{j < n}` when
   `N(v) = n` (specializing to `K[X]/(X^2)` at `v = -1` and `K[X]/(X^p)` at `v = 1` in prime
   characteristic `p`), isomorphic to `Polynomial K` with basis `(x_0^m)_{m ∈ ℕ}` when `N(v) = ⊤`,
   and finite-dimensional iff `N(v) < ⊤`.

## Main declarations

- `NicholsAlgebra.quantumTruncOrder`, `NicholsAlgebra.quantumTruncOrder_eq_top_iff`,
  `NicholsAlgebra.quantumTruncOrder_eq_coe_iff`,
  `NicholsAlgebra.qFactorial_eq_zero_iff_of_quantumTruncOrder_eq_coe`,
  `NicholsAlgebra.qFactorial_ne_zero_of_quantumTruncOrder_eq_top`: quantum truncation order in `ℕ∞`
  and exact $q$-factorial vanishing criteria.
- `NicholsAlgebra.quantumTruncOrder_one_of_charZero`,
  `NicholsAlgebra.quantumTruncOrder_one_of_charP`, `NicholsAlgebra.quantumTruncOrder_neg_one`,
  `NicholsAlgebra.quantumTruncOrder_eq_orderOf_of_isOfFinOrder`,
  `NicholsAlgebra.quantumTruncOrder_eq_top_of_not_isOfFinOrder`,
  `IsPrimitiveRoot.quantumTruncOrder_eq`: arithmetic characterization of `N(v)` across
  characteristic, multiplicative order, and primitive roots of unity.
- `NicholsAlgebra.freeAlgebraUniqueAlgEquiv`, `NicholsAlgebra.homogeneousProj_unique_eq`,
  `NicholsAlgebra.mem_homogeneousSubmodule_unique_iff`: graded polynomial isomorphism.
- `NicholsAlgebra.map_nicholsIdeal_eq_span_X_pow`, `NicholsAlgebra.rankOneTruncatedAlgEquiv`,
  `NicholsAlgebra.rankOneTruncatedBasis`, `NicholsAlgebra.finrank_of_quantumTruncOrder_eq_coe`,
  `NicholsAlgebra.finrank_nicholsHomogeneousSubmodule_of_lt`,
  `NicholsAlgebra.nicholsHomogeneousSubmodule_eq_bot_of_le`,
  `NicholsAlgebra.rankOneExteriorAlgEquiv`, `NicholsAlgebra.rankOneFrobeniusAlgEquiv`: truncated
  rank-one classification, monomial basis, dimension formula, and exterior / Frobenius regimes.
- `NicholsAlgebra.nicholsRadical_eq_bot_of_quantumTruncOrder_eq_top`,
  `NicholsAlgebra.rankOnePolyAlgEquiv`, `NicholsAlgebra.rankOnePolyBasis`,
  `NicholsAlgebra.not_finite_of_quantumTruncOrder_eq_top`,
  `NicholsAlgebra.finite_nicholsAlgebra_unique_iff`,
  `NicholsAlgebra.quantumTruncOrder_eq_finrank_of_finite`: non-truncated polynomial regime and
  exact finite-dimensionality dichotomy.
-/

@[expose] public section

open scoped Matrix

namespace NicholsAlgebra

/-! ### 1. Quantum truncation order `N(v) ∈ ℕ∞` and $q$-factorial vanishing -/

section QuantumTruncOrderSemiring

variable {R : Type*} [Semiring R]

/-- The quantum truncation order `N(v) ∈ ℕ∞` of a scalar `v : R` in a semiring `R`, defined as
the least integer `n ≥ 2` such that `[n]_v = 0` (`QAnalogue.qInt v n = 0`), or `⊤` when `[n]_v ≠ 0`
for every `n ≥ 2`. -/
noncomputable def quantumTruncOrder (v : R) : ℕ∞ := by
  classical
  exact if h : ∃ n : ℕ, 2 ≤ n ∧ QAnalogue.qInt v n = 0 then (Nat.find h : ℕ∞) else ⊤

theorem quantumTruncOrder_def (v : R) :
    quantumTruncOrder v = by
      classical
      exact if h : ∃ n : ℕ, 2 ≤ n ∧ QAnalogue.qInt v n = 0 then (Nat.find h : ℕ∞) else ⊤ := rfl

/-- For every `v : R`, the quantum truncation order satisfies `2 ≤ quantumTruncOrder v`. -/
theorem two_le_quantumTruncOrder (v : R) : (2 : ℕ∞) ≤ quantumTruncOrder v := by
  classical
  rw [quantumTruncOrder_def]
  split_ifs with h
  · exact Nat.cast_le.mpr (Nat.find_spec h).1
  · exact le_top

@[simp] theorem quantumTruncOrder_ne_zero (v : R) : quantumTruncOrder v ≠ 0 :=
  fun h0 ↦ absurd (h0 ▸ two_le_quantumTruncOrder v) (by decide)

@[simp] theorem quantumTruncOrder_ne_one (v : R) : quantumTruncOrder v ≠ 1 :=
  fun h1 ↦ absurd (h1 ▸ two_le_quantumTruncOrder v) (by decide)

/-- `quantumTruncOrder v = ⊤` if and only if `[n]_v ≠ 0` for every `n ≥ 2`. -/
@[simp, grind =] theorem quantumTruncOrder_eq_top_iff {v : R} :
    quantumTruncOrder v = ⊤ ↔ ∀ n : ℕ, 2 ≤ n → QAnalogue.qInt v n ≠ 0 := by
  classical
  rw [quantumTruncOrder_def]
  split_ifs with h
  · obtain ⟨n, hn2, hn0⟩ := h
    simp only [ENat.natCast_ne_top, false_iff]; exact fun hall ↦ hall n hn2 hn0
  · simp only [true_iff]; exact fun n hn2 hn0 ↦ h ⟨n, hn2, hn0⟩

/-- `quantumTruncOrder v < ⊤` if and only if there exists `n ≥ 2` with `[n]_v = 0`. -/
theorem quantumTruncOrder_lt_top_iff {v : R} :
    quantumTruncOrder v < ⊤ ↔ ∃ n : ℕ, 2 ≤ n ∧ QAnalogue.qInt v n = 0 := by
  rw [lt_top_iff_ne_top, Ne, quantumTruncOrder_eq_top_iff]; push Not; rfl

/-- `quantumTruncOrder v = (n : ℕ∞)` if and only if `2 ≤ n`, `[n]_v = 0`, and `[m]_v ≠ 0` for all
`2 ≤ m < n`. -/
@[grind =] theorem quantumTruncOrder_eq_coe_iff {v : R} {n : ℕ} :
    quantumTruncOrder v = (n : ℕ∞) ↔
      2 ≤ n ∧ QAnalogue.qInt v n = 0 ∧ ∀ m : ℕ, 2 ≤ m → m < n → QAnalogue.qInt v m ≠ 0 := by
  classical
  rw [quantumTruncOrder_def]
  split_ifs with h
  · rw [Nat.cast_inj, Nat.find_eq_iff]
    exact ⟨fun ⟨⟨hn2, hn0⟩, hmin⟩ ↦ ⟨hn2, hn0, fun m hm2 hmn hm0 ↦ hmin m hmn ⟨hm2, hm0⟩⟩,
      fun ⟨hn2, hn0, hmin⟩ ↦ ⟨⟨hn2, hn0⟩, fun m hmn ⟨hm2, hm0⟩ ↦ hmin m hm2 hmn hm0⟩⟩
  · simp only [ENat.top_ne_natCast, false_iff]; exact fun ⟨hn2, hn0, _⟩ ↦ h ⟨n, hn2, hn0⟩

/-- If `quantumTruncOrder v = (n : ℕ∞)`, then `2 ≤ n`. -/
theorem two_le_of_quantumTruncOrder_eq_coe {v : R} {n : ℕ}
    (hn : quantumTruncOrder v = (n : ℕ∞)) : 2 ≤ n :=
  (quantumTruncOrder_eq_coe_iff.mp hn).1

/-- If `quantumTruncOrder v = (n : ℕ∞)`, then `[n]_v = 0`. -/
theorem qInt_eq_zero_of_quantumTruncOrder_eq_coe {v : R} {n : ℕ}
    (hn : quantumTruncOrder v = (n : ℕ∞)) : QAnalogue.qInt v n = 0 :=
  (quantumTruncOrder_eq_coe_iff.mp hn).2.1

/-- If `2 ≤ m` and `(m : ℕ∞) < quantumTruncOrder v`, then `[m]_v ≠ 0`. -/
theorem qInt_ne_zero_of_two_le_of_lt_quantumTruncOrder {v : R} {m : ℕ}
    (hm2 : 2 ≤ m) (hlt : (m : ℕ∞) < quantumTruncOrder v) : QAnalogue.qInt v m ≠ 0 := by
  rcases eq_or_ne (quantumTruncOrder v) ⊤ with htop | hne
  · exact quantumTruncOrder_eq_top_iff.mp htop m hm2
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    rw [← hn] at hlt
    exact (quantumTruncOrder_eq_coe_iff.mp hn.symm).2.2 m hm2 (Nat.cast_lt.mp hlt)

/-- Over a nontrivial semiring `R`, `[m]_v ≠ 0` for every `1 ≤ m` with
`(m : ℕ∞) < quantumTruncOrder v`. -/
theorem qInt_ne_zero_of_lt_quantumTruncOrder [Nontrivial R] {v : R} {m : ℕ}
    (hm1 : 1 ≤ m) (hlt : (m : ℕ∞) < quantumTruncOrder v) : QAnalogue.qInt v m ≠ 0 := by
  by_cases hm_eq : m = 1
  · subst hm_eq; simp
  · exact qInt_ne_zero_of_two_le_of_lt_quantumTruncOrder (by omega) hlt

/-- If `[n]_v = 0` for some `2 ≤ n`, then `quantumTruncOrder v ≤ (n : ℕ∞)`. -/
theorem quantumTruncOrder_le_of_qInt_eq_zero {v : R} {n : ℕ}
    (hn2 : 2 ≤ n) (hn0 : QAnalogue.qInt v n = 0) : quantumTruncOrder v ≤ (n : ℕ∞) := by
  by_contra hnot
  exact qInt_ne_zero_of_two_le_of_lt_quantumTruncOrder hn2 (lt_of_not_ge hnot) hn0

/-- Every injective ring homomorphism preserves `quantumTruncOrder`. -/
theorem quantumTruncOrder_map_of_injective {S : Type*} [Semiring S] (f : R →+* S)
    (hf : Function.Injective f) (v : R) :
    quantumTruncOrder (f v) = quantumTruncOrder v := by
  have hiff : ∀ m : ℕ, QAnalogue.qInt (f v) m = 0 ↔ QAnalogue.qInt v m = 0 := fun m ↦ by
    rw [← QAnalogue.map_qInt, map_eq_zero_iff f hf]
  rcases eq_or_ne (quantumTruncOrder v) ⊤ with htop | hne
  · rw [htop, quantumTruncOrder_eq_top_iff]
    intro m hm2 hm0
    exact quantumTruncOrder_eq_top_iff.mp htop m hm2 ((hiff m).mp hm0)
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    rw [← hn, quantumTruncOrder_eq_coe_iff]
    rcases quantumTruncOrder_eq_coe_iff.mp hn.symm with ⟨hn2, hn0, hmin⟩
    exact ⟨hn2, (hiff n).mpr hn0, fun m hm2 hmn hm0 ↦ hmin m hm2 hmn ((hiff m).mp hm0)⟩

/-- Over a characteristic-zero semiring `R`, `quantumTruncOrder (1 : R) = ⊤`. -/
@[simp, grind =] theorem quantumTruncOrder_one_of_charZero [CharZero R] :
    quantumTruncOrder (1 : R) = ⊤ :=
  quantumTruncOrder_eq_top_iff.mpr fun n hn2 ↦ by
    rw [QAnalogue.qInt_one_left]; exact Nat.cast_ne_zero.mpr (by omega)

/-- Over a semiring `R` of prime characteristic `p`, `quantumTruncOrder (1 : R) = (p : ℕ∞)`. -/
@[grind =] theorem quantumTruncOrder_one_of_charP (p : ℕ) [Fact p.Prime] [CharP R p] :
    quantumTruncOrder (1 : R) = (p : ℕ∞) := by
  have hp : p.Prime := Fact.out
  rw [quantumTruncOrder_eq_coe_iff]
  refine ⟨hp.two_le, by rw [QAnalogue.qInt_one_left, CharP.cast_eq_zero], fun m _ hmp hm0 ↦ ?_⟩
  rw [QAnalogue.qInt_one_left, CharP.cast_eq_zero_iff R p] at hm0
  exact Nat.not_le_of_gt hmp (Nat.le_of_dvd (by omega) hm0)

/-- Over any nontrivial semiring `R`, `quantumTruncOrder (0 : R) = ⊤`. -/
@[simp, grind =] theorem quantumTruncOrder_zero [Nontrivial R] :
    quantumTruncOrder (0 : R) = ⊤ :=
  quantumTruncOrder_eq_top_iff.mpr fun n hn2 ↦ by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [QAnalogue.qInt_succ', zero_mul, add_zero]; exact one_ne_zero

end QuantumTruncOrderSemiring

section QuantumTruncOrderRing

/-- Over any ring `R`, `[2]_{-1} = 1 + (-1) = 0`, so `quantumTruncOrder (-1 : R) = 2`. -/
@[simp, grind =] theorem quantumTruncOrder_neg_one {R : Type*} [Ring R] :
    quantumTruncOrder (-1 : R) = 2 := by
  change quantumTruncOrder (-1 : R) = ((2 : ℕ) : ℕ∞)
  rw [quantumTruncOrder_eq_coe_iff]
  refine ⟨le_rfl, ?_, fun m hm2 hlt _ ↦ by omega⟩
  rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one, add_neg_cancel]

/-- Field specialization of `quantumTruncOrder_neg_one`: when `(2 : K) ≠ 0` (so `-1 ≠ 1`),
`quantumTruncOrder (-1 : K) = 2`. -/
theorem quantumTruncOrder_neg_one_of_two_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (-1 : K) ≠ 1 ∧ quantumTruncOrder (-1 : K) = 2 := by
  refine ⟨fun h ↦ h2 ?_, quantumTruncOrder_neg_one⟩
  have hsum := congrArg (· + (1 : K)) h
  rwa [neg_add_cancel, one_add_one_eq_two, eq_comm] at hsum

end QuantumTruncOrderRing

section QuantumTruncOrderDomain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over an integral domain `R`, if `quantumTruncOrder v = (n : ℕ∞)`, then for every `m : ℕ`,
`QAnalogue.qFactorial v m = 0 ↔ n ≤ m`. -/
theorem qFactorial_eq_zero_iff_of_quantumTruncOrder_eq_coe {v : R} {n : ℕ}
    (hn : quantumTruncOrder v = (n : ℕ∞)) (m : ℕ) :
    QAnalogue.qFactorial v m = 0 ↔ n ≤ m := by
  rcases quantumTruncOrder_eq_coe_iff.mp hn with ⟨hn2, hn0, hmin⟩
  rw [QAnalogue.qFactorial_eq_prod_Icc, Finset.prod_eq_zero_iff]
  refine ⟨?_, fun hnm ↦ ⟨n, Finset.mem_Icc.mpr ⟨by omega, hnm⟩, hn0⟩⟩
  rintro ⟨r, hr_mem, hr0⟩
  rcases Finset.mem_Icc.mp hr_mem with ⟨hr1, hrm⟩
  by_cases hr_eq1 : r = 1
  · subst hr_eq1; simp at hr0
  · by_contra hnot
    exact hmin r (by omega) (by omega) hr0

/-- Over an integral domain `R`, if `quantumTruncOrder v = (n : ℕ∞)` and `m < n`, then
`QAnalogue.qFactorial v m ≠ 0`. -/
theorem qFactorial_ne_zero_of_lt_of_quantumTruncOrder_eq_coe {v : R} {n m : ℕ}
    (hn : quantumTruncOrder v = (n : ℕ∞)) (hmn : m < n) :
    QAnalogue.qFactorial v m ≠ 0 := by
  rw [Ne, qFactorial_eq_zero_iff_of_quantumTruncOrder_eq_coe hn]
  omega

/-- Over an integral domain `R`, if `quantumTruncOrder v = ⊤`, then `QAnalogue.qFactorial v m ≠ 0`
for every `m : ℕ`. -/
theorem qFactorial_ne_zero_of_quantumTruncOrder_eq_top {v : R}
    (htop : quantumTruncOrder v = ⊤) (m : ℕ) :
    QAnalogue.qFactorial v m ≠ 0 := by
  rw [QAnalogue.qFactorial_eq_prod_Icc, Finset.prod_ne_zero_iff]
  intro r hr_mem
  rcases eq_or_ne r 1 with rfl | hr1
  · simp
  · exact quantumTruncOrder_eq_top_iff.mp htop r (by have := (Finset.mem_Icc.mp hr_mem).1; omega)

/-- Over an integral domain `R`, for any `v ≠ 1` and `n : ℕ`, `[n]_v = 0 ↔ v ^ n = 1` via the
telescoping identity `(1 - v) [n]_v = 1 - v ^ n`. -/
theorem qInt_eq_zero_iff_pow_eq_one {v : R} (hv1 : v ≠ 1) {n : ℕ} :
    QAnalogue.qInt v n = 0 ↔ v ^ n = 1 := by
  have hsub : 1 - v ≠ 0 := sub_ne_zero.mpr hv1.symm
  rw [← mul_eq_zero_iff_left hsub, QAnalogue.one_sub_mul_qInt, sub_eq_zero, eq_comm]

/-- Over an integral domain `R`, if `v ≠ 1` has finite multiplicative order (`IsOfFinOrder v`),
then `quantumTruncOrder v = (orderOf v : ℕ∞)`. -/
theorem quantumTruncOrder_eq_orderOf_of_isOfFinOrder {v : R} (hv1 : v ≠ 1)
    (hfin : IsOfFinOrder v) :
    quantumTruncOrder v = (orderOf v : ℕ∞) := by
  rw [quantumTruncOrder_eq_coe_iff]
  have hpos : 0 < orderOf v := IsOfFinOrder.orderOf_pos hfin
  have hne1 : orderOf v ≠ 1 := fun h1 ↦ hv1 (orderOf_eq_one_iff.mp h1)
  refine ⟨by omega, (qInt_eq_zero_iff_pow_eq_one hv1).mpr (pow_orderOf_eq_one v),
    fun m hm2 hlt hm0 ↦ ?_⟩
  have hpow : v ^ m = 1 := (qInt_eq_zero_iff_pow_eq_one hv1).mp hm0
  exact Nat.not_le_of_gt hlt (orderOf_le_of_pow_eq_one (by omega) hpow)

/-- Over an integral domain `R`, if `v ≠ 1` does not have finite multiplicative order
(`¬ IsOfFinOrder v`), then `quantumTruncOrder v = ⊤`. -/
theorem quantumTruncOrder_eq_top_of_not_isOfFinOrder {v : R} (hv1 : v ≠ 1)
    (hinf : ¬ IsOfFinOrder v) :
    quantumTruncOrder v = ⊤ :=
  quantumTruncOrder_eq_top_iff.mpr fun n hn2 hn0 ↦
    hinf (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, by omega, (qInt_eq_zero_iff_pow_eq_one hv1).mp hn0⟩)

/-- For any unit `u : Rˣ` over an integral domain `R` with `u ≠ 1` and `IsOfFinOrder u`,
`quantumTruncOrder (u : R) = (orderOf u : ℕ∞)`. -/
theorem quantumTruncOrder_units_eq_orderOf_of_isOfFinOrder {u : Rˣ} (hu1 : u ≠ 1)
    (hfin : IsOfFinOrder u) :
    quantumTruncOrder (u : R) = (orderOf u : ℕ∞) := by
  rw [quantumTruncOrder_eq_orderOf_of_isOfFinOrder (fun h ↦ hu1 (Units.ext h))
    (orderOf_pos_iff.mp (by rw [orderOf_units]; exact IsOfFinOrder.orderOf_pos hfin)),
    orderOf_units]

end QuantumTruncOrderDomain

end NicholsAlgebra

/-- Over an integral domain `R`, any primitive `m`-th root of unity `ζ : R` with `2 ≤ m` has
quantum truncation order `NicholsAlgebra.quantumTruncOrder ζ = (m : ℕ∞)`. -/
theorem IsPrimitiveRoot.quantumTruncOrder_eq {R : Type*} [CommRing R] [IsDomain R]
    {ζ : R} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (hm : 2 ≤ m) :
    NicholsAlgebra.quantumTruncOrder ζ = (m : ℕ∞) := by
  have hζ1 : ζ ≠ 1 := by
    rintro rfl
    have hm1 : 1 = m := IsPrimitiveRoot.unique IsPrimitiveRoot.one hζ
    omega
  rw [NicholsAlgebra.quantumTruncOrder_eq_coe_iff]
  refine ⟨hm, (NicholsAlgebra.qInt_eq_zero_iff_pow_eq_one hζ1).mpr hζ.pow_eq_one,
    fun r _ hlt hr0 ↦ ?_⟩
  have hpow : ζ ^ r = 1 := (NicholsAlgebra.qInt_eq_zero_iff_pow_eq_one hζ1).mp hr0
  exact Nat.not_le_of_gt hlt (Nat.le_of_dvd (by omega) (hζ.dvd_of_pow_eq_one r hpow))

/-- For a primitive `12`-th root of unity `ζ` in an integral domain `R`,
`NicholsAlgebra.quantumTruncOrder ζ = (12 : ℕ)`. -/
theorem IsPrimitiveRoot.quantumTruncOrder_twelve {R : Type*} [CommRing R] [IsDomain R]
    {ζ : R} (hζ : IsPrimitiveRoot ζ 12) :
    NicholsAlgebra.quantumTruncOrder ζ = (12 : ℕ) :=
  hζ.quantumTruncOrder_eq (by decide)

/-- For a primitive `12`-th root of unity `ζ` in an integral domain `R`, `ζ ^ 4` is a primitive
`3`-rd root of unity and has `NicholsAlgebra.quantumTruncOrder (ζ ^ 4) = (3 : ℕ)`. -/
theorem IsPrimitiveRoot.quantumTruncOrder_twelve_pow_four {R : Type*} [CommRing R] [IsDomain R]
    {ζ : R} (hζ : IsPrimitiveRoot ζ 12) :
    NicholsAlgebra.quantumTruncOrder (ζ ^ 4) = (3 : ℕ) :=
  (hζ.pow (by decide) (show 12 = 4 * 3 by decide)).quantumTruncOrder_eq (by decide)

/-- For a primitive `12`-th root of unity `ζ` in an integral domain `R`, `ζ ^ 6` is a primitive
`2`-nd root of unity and has `NicholsAlgebra.quantumTruncOrder (ζ ^ 6) = (2 : ℕ)`. -/
theorem IsPrimitiveRoot.quantumTruncOrder_twelve_pow_six {R : Type*} [CommRing R] [IsDomain R]
    {ζ : R} (hζ : IsPrimitiveRoot ζ 12) :
    NicholsAlgebra.quantumTruncOrder (ζ ^ 6) = (2 : ℕ) :=
  (hζ.pow (by decide) (show 12 = 6 * 2 by decide)).quantumTruncOrder_eq (by decide)

namespace NicholsAlgebra

/-! ### 2. Singleton free algebra polynomial isomorphism (`[Unique I]`) -/

section SingletonFreeAlgebra

variable (R I : Type*) [CommSemiring R] [Unique I]

/-- Canonical `R`-algebra isomorphism `FreeAlgebra R I ≃ₐ[R] Polynomial R` on a singleton alphabet
`[Unique I]`, sending the unique generator `FreeAlgebra.ι R default` to `Polynomial.X` with
explicit inverse `Polynomial.aeval (FreeAlgebra.ι R default)`. -/
noncomputable def freeAlgebraUniqueAlgEquiv : FreeAlgebra R I ≃ₐ[R] Polynomial R :=
  AlgEquiv.ofAlgHom (FreeAlgebra.lift R fun _ ↦ Polynomial.X)
    (Polynomial.aeval (FreeAlgebra.ι R default))
    (Polynomial.algHom_ext (by simp))
    (FreeAlgebra.hom_ext (funext fun i ↦ by simp [Subsingleton.elim i default]))

theorem freeAlgebraUniqueAlgEquiv_def :
    (freeAlgebraUniqueAlgEquiv R I).toAlgHom = FreeAlgebra.lift R fun _ ↦ Polynomial.X := rfl

variable {R I}

@[simp, grind =] theorem freeAlgebraUniqueAlgEquiv_ι (i : I) :
    freeAlgebraUniqueAlgEquiv R I (FreeAlgebra.ι R i) = Polynomial.X := by
  simp [freeAlgebraUniqueAlgEquiv]

@[simp, grind =] theorem freeAlgebraUniqueAlgEquiv_ι_pow (i : I) (m : ℕ) :
    freeAlgebraUniqueAlgEquiv R I (FreeAlgebra.ι R i ^ m) = Polynomial.X ^ m := by
  rw [map_pow, freeAlgebraUniqueAlgEquiv_ι]

theorem freeAlgebraUniqueAlgEquiv_symm_apply (p : Polynomial R) :
    (freeAlgebraUniqueAlgEquiv R I).symm p = Polynomial.aeval (FreeAlgebra.ι R default) p := rfl

@[simp, grind =] theorem freeAlgebraUniqueAlgEquiv_symm_X :
    (freeAlgebraUniqueAlgEquiv R I).symm Polynomial.X = FreeAlgebra.ι R default := by
  simp [freeAlgebraUniqueAlgEquiv_symm_apply]

@[simp, grind =] theorem freeAlgebraUniqueAlgEquiv_symm_X_pow (m : ℕ) :
    (freeAlgebraUniqueAlgEquiv R I).symm (Polynomial.X ^ m) = FreeAlgebra.ι R default ^ m := by
  rw [map_pow, freeAlgebraUniqueAlgEquiv_symm_X]

@[simp, grind =] theorem freeAlgebraUniqueAlgEquiv_symm_monomial (m : ℕ) (c : R) :
    (freeAlgebraUniqueAlgEquiv R I).symm (Polynomial.monomial m c) =
      c • (FreeAlgebra.ι R default ^ m) := by
  rw [freeAlgebraUniqueAlgEquiv_symm_apply, Polynomial.aeval_monomial, Algebra.smul_def]

/-- On a singleton alphabet `[Unique I]`, every word-basis element `basisFreeMonoid R I w` equals
`FreeAlgebra.ι R default ^ w.toList.length`. -/
theorem basisFreeMonoid_unique_eq_ι_pow (w : FreeMonoid I) :
    FreeAlgebra.basisFreeMonoid R I w = FreeAlgebra.ι R default ^ w.toList.length := by
  conv_lhs =>
    rw [TauCeti.basisFreeMonoid_apply,
      List.eq_replicate_iff (l := w.toList) |>.mpr ⟨rfl, fun a _ ↦ Subsingleton.elim a default⟩]
  rw [List.map_replicate, List.prod_replicate]

/-- The `m`-th polynomial coefficient of `freeAlgebraUniqueAlgEquiv R I u` coincides with the
word-basis coordinate of the unique length-`m` word `List.replicate m default`. -/
@[simp, grind =] theorem coeff_freeAlgebraUniqueAlgEquiv (m : ℕ) (u : FreeAlgebra R I) :
    (freeAlgebraUniqueAlgEquiv R I u).coeff m =
      FreeAlgebra.coeff (FreeMonoid.ofList (List.replicate m (default : I))) u := by
  let coeffPoly : Polynomial R →ₗ[R] R := Polynomial.lcoeff R m
  refine LinearMap.congr_fun
    (f := coeffPoly.comp (freeAlgebraUniqueAlgEquiv R I).toLinearMap)
    (g := FreeAlgebra.coeff (FreeMonoid.ofList (List.replicate m (default : I))))
    ((FreeAlgebra.basisFreeMonoid R I).ext fun w ↦ ?_) u
  classical
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, coeffPoly,
    Polynomial.lcoeff_apply, basisFreeMonoid_unique_eq_ι_pow, freeAlgebraUniqueAlgEquiv_ι_pow,
    Polynomial.coeff_X_pow]
  have h1 : FreeAlgebra.ι R (default : I) ^ w.toList.length =
      ((List.replicate w.toList.length (default : I)).map (FreeAlgebra.ι R)).prod := by
    rw [List.map_replicate, List.prod_replicate]
  rw [h1, FreeAlgebra.coeff_list_prod_map_ι, FreeMonoid.toList_ofList]
  have heq : (m = w.toList.length) ↔
      (List.replicate w.toList.length (default : I) = List.replicate m (default : I)) :=
    ⟨fun h ↦ by rw [h], fun h ↦ by simpa using (congrArg List.length h).symm⟩
  by_cases hm : m = w.toList.length
  · simp [hm, heq.mp hm]
  · have hne : List.replicate w.toList.length (default : I) ≠ List.replicate m (default : I) :=
      fun h ↦ hm (heq.mpr h)
    simp [hm, hne]

/-- On a singleton alphabet `[Unique I]`, the degree-`m` homogeneous projection of
`u : FreeAlgebra R I` equals
`(freeAlgebraUniqueAlgEquiv R I u).coeff m • (FreeAlgebra.ι R default ^ m)`. -/
theorem homogeneousProj_unique_eq (m : ℕ) (u : FreeAlgebra R I) :
    FreeAlgebra.homogeneousProj R I m u =
      (freeAlgebraUniqueAlgEquiv R I u).coeff m • (FreeAlgebra.ι R (default : I) ^ m) := by
  apply FreeAlgebra.ext_coeff fun w ↦ ?_
  classical
  rw [FreeAlgebra.coeff_homogeneousProj, map_smul, smul_eq_mul, coeff_freeAlgebraUniqueAlgEquiv]
  have hpow : FreeAlgebra.ι R (default : I) ^ m =
      ((List.replicate m (default : I)).map (FreeAlgebra.ι R)).prod := by
    rw [List.map_replicate, List.prod_replicate]
  rw [hpow, FreeAlgebra.coeff_list_prod_map_ι]
  by_cases hw : w.toList.length = m
  · have hw_rep : w = FreeMonoid.ofList (List.replicate m (default : I)) := by
      ext1; rw [FreeMonoid.toList_ofList, ← hw]
      exact List.eq_replicate_iff.mpr ⟨rfl, fun a _ ↦ Subsingleton.elim a default⟩
    subst hw_rep; simp
  · have hne : List.replicate m (default : I) ≠ w.toList :=
      fun h ↦ hw (by simpa using (congrArg List.length h).symm)
    simp [hw, hne]

/-- On a singleton alphabet `[Unique I]`, `u ∈ FreeAlgebra.homogeneousSubmodule R I m` if and only
if `u = c • (FreeAlgebra.ι R default ^ m)` for some scalar `c : R`. -/
theorem mem_homogeneousSubmodule_unique_iff {m : ℕ} {u : FreeAlgebra R I} :
    u ∈ FreeAlgebra.homogeneousSubmodule R I m ↔
      ∃ c : R, u = c • (FreeAlgebra.ι R (default : I) ^ m) := by
  refine ⟨fun hu ↦ ⟨(freeAlgebraUniqueAlgEquiv R I u).coeff m, ?_⟩, ?_⟩
  · have hproj : FreeAlgebra.homogeneousProj R I m u = u := by
      rw [FreeAlgebra.homogeneousProj_def, GradedAlgebra.proj_apply]
      exact DirectSum.decompose_of_mem_same (FreeAlgebra.homogeneousSubmodule R I) hu
    exact hproj.symm.trans (homogeneousProj_unique_eq m u)
  · rintro ⟨c, rfl⟩
    refine Submodule.smul_mem _ c ?_
    have hbw : FreeAlgebra.basisFreeMonoid R I
        (FreeMonoid.ofList (List.replicate m (default : I))) =
        FreeAlgebra.ι R (default : I) ^ m := by
      rw [basisFreeMonoid_unique_eq_ι_pow, FreeMonoid.toList_ofList, List.length_replicate]
    rw [← hbw]
    exact FreeAlgebra.basisFreeMonoid_mem_homogeneousSubmodule R I (by simp)

end SingletonFreeAlgebra

/-! ### 3. Complete rank-one Nichols algebra classification over a field -/

section RankOneClassification

variable {K I : Type*} [Field K] [Unique I]

/-- Truncated rank-one Nichols ideal identification: when
`quantumTruncOrder (q default default) = (n : ℕ∞)`, `freeAlgebraUniqueAlgEquiv K I` maps
`nicholsIdeal q` onto the principal monomial ideal `Ideal.span {Polynomial.X ^ n}`. -/
theorem map_nicholsIdeal_eq_span_X_pow {q : Matrix I I K} {n : ℕ}
    (hn : quantumTruncOrder (q default default) = (n : ℕ∞)) :
    Ideal.map (freeAlgebraUniqueAlgEquiv K I) (nicholsIdeal q) =
      Ideal.span {(Polynomial.X : Polynomial K) ^ n} := by
  ext p
  rw [Ideal.mem_map_iff_of_surjective _ (freeAlgebraUniqueAlgEquiv K I).surjective,
    Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨u, hu, rfl⟩ m hm
    rw [mem_nicholsIdeal_iff, mem_nicholsRadical_iff_homogeneousProj] at hu
    have hum := hu m
    rw [homogeneousProj_unique_eq] at hum
    by_contra hc
    have hmem : FreeAlgebra.ι K (default : I) ^ m ∈ nicholsRadical q := by
      have hsmul := (nicholsRadical q).smul_mem ((freeAlgebraUniqueAlgEquiv K I u).coeff m)⁻¹ hum
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hsmul
    rw [ι_pow_mem_nicholsRadical_iff,
      qFactorial_eq_zero_iff_of_quantumTruncOrder_eq_coe hn] at hmem
    omega
  · refine ⟨(freeAlgebraUniqueAlgEquiv K I).symm p, ?_,
      (freeAlgebraUniqueAlgEquiv K I).apply_symm_apply p⟩
    rw [mem_nicholsIdeal_iff, mem_nicholsRadical_iff_homogeneousProj]
    intro m
    rw [homogeneousProj_unique_eq, (freeAlgebraUniqueAlgEquiv K I).apply_symm_apply]
    by_cases hmn : m < n
    · rw [hp m hmn, zero_smul]; exact (nicholsRadical q).zero_mem
    · refine (nicholsRadical q).smul_mem _ ?_
      rw [ι_pow_mem_nicholsRadical_iff, qFactorial_eq_zero_iff_of_quantumTruncOrder_eq_coe hn]
      omega

/-- Submodule-level form of `map_nicholsIdeal_eq_span_X_pow`: `freeAlgebraUniqueAlgEquiv K I` maps
`nicholsRadical q` onto `(Ideal.span {Polynomial.X ^ n}).restrictScalars K`. -/
theorem map_nicholsRadical_eq_span_X_pow {q : Matrix I I K} {n : ℕ}
    (hn : quantumTruncOrder (q default default) = (n : ℕ∞)) :
    Submodule.map (freeAlgebraUniqueAlgEquiv K I).toLinearMap (nicholsRadical q) =
      (Ideal.span {(Polynomial.X : Polynomial K) ^ n}).restrictScalars K := by
  ext p
  rw [Submodule.mem_map, Submodule.restrictScalars_mem, ← map_nicholsIdeal_eq_span_X_pow hn,
    Ideal.mem_map_iff_of_surjective _ (freeAlgebraUniqueAlgEquiv K I).surjective]
  rfl

/-- Canonical `K`-algebra isomorphism `NicholsAlgebra q ≃ₐ[K] Polynomial K ⧸ Ideal.span {X ^ n}`
in the truncated rank-one regime `quantumTruncOrder (q default default) = (n : ℕ∞)`. -/
noncomputable def rankOneTruncatedAlgEquiv {q : Matrix I I K} {n : ℕ}
    (hn : quantumTruncOrder (q default default) = (n : ℕ∞)) :
    NicholsAlgebra q ≃ₐ[K] (Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ n}) :=
  Ideal.quotientEquivAlg (nicholsIdeal q)
    (Ideal.span {(Polynomial.X : Polynomial K) ^ n})
    (freeAlgebraUniqueAlgEquiv K I) (map_nicholsIdeal_eq_span_X_pow hn).symm

theorem rankOneTruncatedAlgEquiv_def {q : Matrix I I K} {n : ℕ}
    (hn : quantumTruncOrder (q default default) = (n : ℕ∞)) :
    rankOneTruncatedAlgEquiv hn = Ideal.quotientEquivAlg (nicholsIdeal q)
      (Ideal.span {(Polynomial.X : Polynomial K) ^ n})
      (freeAlgebraUniqueAlgEquiv K I) (map_nicholsIdeal_eq_span_X_pow hn).symm := rfl

@[simp, grind =] theorem rankOneTruncatedAlgEquiv_mk {q : Matrix I I K} {n : ℕ}
    (hn : quantumTruncOrder (q default default) = (n : ℕ∞)) (u : FreeAlgebra K I) :
    rankOneTruncatedAlgEquiv hn (mk q u) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ n})
        (freeAlgebraUniqueAlgEquiv K I u) := rfl

@[simp, grind =] theorem rankOneTruncatedAlgEquiv_ι {q : Matrix I I K} {n : ℕ}
    (hn : quantumTruncOrder (q default default) = (n : ℕ∞)) (i : I) :
    rankOneTruncatedAlgEquiv hn (ι q i) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ n}) Polynomial.X := by
  rw [← mk_ι, rankOneTruncatedAlgEquiv_mk, freeAlgebraUniqueAlgEquiv_ι]

@[simp, grind =] theorem rankOneTruncatedAlgEquiv_symm_mk_X {q : Matrix I I K} {n : ℕ}
    (hn : quantumTruncOrder (q default default) = (n : ℕ∞)) :
    (rankOneTruncatedAlgEquiv hn).symm
      (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ n}) Polynomial.X) =
      ι q default :=
  (rankOneTruncatedAlgEquiv hn).injective (by simp)

/-- Explicit `Fin n`-indexed monomial `K`-basis `(1, x_0, …, x_0^{n - 1})` of `NicholsAlgebra q`
when `quantumTruncOrder (q default default) = (n : ℕ∞)`. -/
@[no_expose] noncomputable def rankOneTruncatedBasis {q : Matrix I I K} {n : ℕ}
    (hn : quantumTruncOrder (q default default) = (n : ℕ∞)) :
    Module.Basis (Fin n) K (NicholsAlgebra q) :=
  ((AdjoinRoot.powerBasis' (Polynomial.monic_X_pow (R := K) n)).basis.reindex
    (finCongr ((AdjoinRoot.powerBasis'_dim _).trans (Polynomial.natDegree_X_pow n)))).map
    (rankOneTruncatedAlgEquiv hn).symm.toLinearEquiv

@[simp, grind =] theorem rankOneTruncatedBasis_apply {q : Matrix I I K} {n : ℕ}
    (hn : quantumTruncOrder (q default default) = (n : ℕ∞)) (j : Fin n) :
    rankOneTruncatedBasis hn j = ι q default ^ (j : ℕ) := by
  change (rankOneTruncatedAlgEquiv hn).symm
    (((AdjoinRoot.powerBasis' (Polynomial.monic_X_pow (R := K) n)).basis.reindex
      (finCongr ((AdjoinRoot.powerBasis'_dim _).trans (Polynomial.natDegree_X_pow n)))) j) = _
  rw [Module.Basis.reindex_apply, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
  change (rankOneTruncatedAlgEquiv hn).symm
    ((Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ n})
      Polynomial.X) ^ (j : ℕ)) = _
  rw [map_pow, rankOneTruncatedAlgEquiv_symm_mk_X]

/-- When `quantumTruncOrder (q default default) = (n : ℕ∞)`, `NicholsAlgebra q` is
finite-dimensional over `K`. -/
theorem finite_of_quantumTruncOrder_eq_coe {q : Matrix I I K} {n : ℕ}
    (hn : quantumTruncOrder (q default default) = (n : ℕ∞)) :
    Module.Finite K (NicholsAlgebra q) :=
  Module.Finite.of_basis (rankOneTruncatedBasis hn)

/-- Exact dimension formula in the truncated rank-one regime: when
`quantumTruncOrder (q default default) = (n : ℕ∞)`, `NicholsAlgebra q` is finite-dimensional over
`K` and `Module.finrank K (NicholsAlgebra q) = n`. -/
theorem finrank_of_quantumTruncOrder_eq_coe {q : Matrix I I K} {n : ℕ}
    (hn : quantumTruncOrder (q default default) = (n : ℕ∞)) :
    Module.Finite K (NicholsAlgebra q) ∧ Module.finrank K (NicholsAlgebra q) = n :=
  ⟨finite_of_quantumTruncOrder_eq_coe hn, by
    rw [Module.finrank_eq_card_basis (rankOneTruncatedBasis hn), Fintype.card_fin]⟩

/-- On `[Unique I]` over any commutative ring `R`, the `m`-th homogeneous component of
`NicholsAlgebra q` is spanned over `R` by `ι q default ^ m`. -/
theorem nicholsHomogeneousSubmodule_unique_eq_span {R : Type*} [CommRing R]
    (q : Matrix I I R) (m : ℕ) :
    nicholsHomogeneousSubmodule q m = Submodule.span R {ι q default ^ m} := by
  ext x
  rw [mem_nicholsHomogeneousSubmodule_iff, Submodule.mem_span_singleton]
  refine ⟨fun ⟨u, hu, hmk⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := mem_homogeneousSubmodule_unique_iff.mp hu
    exact ⟨c, by rw [← hmk, map_smul, map_pow, mk_ι]⟩
  · refine ⟨c • (FreeAlgebra.ι R (default : I) ^ m),
      mem_homogeneousSubmodule_unique_iff.mpr ⟨c, rfl⟩, ?_⟩
    rw [map_smul, map_pow, mk_ι, hc]

/-- Canonical `K`-linear isomorphism `K ≃ₗ[K] nicholsHomogeneousSubmodule q m` (`c ↦ c • x_0^m`)
in the truncated rank-one regime for every degree `m < n`. -/
noncomputable def rankOneHomogeneousLinearEquiv {q : Matrix I I K} {n m : ℕ}
    (hn : quantumTruncOrder (q default default) = (n : ℕ∞)) (hm : m < n) :
    K ≃ₗ[K] nicholsHomogeneousSubmodule q m :=
  LinearEquiv.ofBijective
    ((LinearMap.toSpanSingleton K (NicholsAlgebra q) (ι q default ^ m)).codRestrict
      (nicholsHomogeneousSubmodule q m) fun c ↦ by
        rw [LinearMap.toSpanSingleton_apply]
        exact Submodule.smul_mem _ c (ι_pow_mem_nicholsHomogeneousSubmodule q default m))
    ⟨fun c₁ c₂ h ↦ by
        have hne : ι q (default : I) ^ m ≠ 0 := by
          rw [Ne, ι_pow_eq_zero_iff, qFactorial_eq_zero_iff_of_quantumTruncOrder_eq_coe hn]
          exact not_le.mpr hm
        by_contra hc
        have h0 : (c₁ - c₂) • (ι q (default : I) ^ m) = 0 := by
          have hval : c₁ • (ι q (default : I) ^ m) = c₂ • (ι q (default : I) ^ m) :=
            congrArg Subtype.val h
          rw [Algebra.smul_def, map_sub, sub_mul, ← Algebra.smul_def, ← Algebra.smul_def,
            hval, sub_self]
        exact hne (by
          simpa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hc)] using
            congrArg ((c₁ - c₂)⁻¹ • ·) h0),
      fun ⟨x, hx⟩ ↦ by
        rw [nicholsHomogeneousSubmodule_unique_eq_span, Submodule.mem_span_singleton] at hx
        obtain ⟨c, rfl⟩ := hx
        exact ⟨c, rfl⟩⟩

/-- In the truncated rank-one regime `quantumTruncOrder (q default default) = (n : ℕ∞)`, every
homogeneous component `nicholsHomogeneousSubmodule q m` with `m < n` is `1`-dimensional over `K`. -/
theorem finrank_nicholsHomogeneousSubmodule_of_lt {q : Matrix I I K} {n m : ℕ}
    (hn : quantumTruncOrder (q default default) = (n : ℕ∞)) (hm : m < n) :
    Module.Finite K (nicholsHomogeneousSubmodule q m) ∧
      Module.finrank K (nicholsHomogeneousSubmodule q m) = 1 := by
  let e := rankOneHomogeneousLinearEquiv hn hm
  exact ⟨Module.Finite.equiv e, by rw [← e.finrank_eq, Module.finrank_self]⟩

/-- In the truncated rank-one regime `quantumTruncOrder (q default default) = (n : ℕ∞)`, every
homogeneous component `nicholsHomogeneousSubmodule q m` with `n ≤ m` vanishes (`= ⊥`). -/
theorem nicholsHomogeneousSubmodule_eq_bot_of_le {q : Matrix I I K} {n m : ℕ}
    (hn : quantumTruncOrder (q default default) = (n : ℕ∞)) (hm : n ≤ m) :
    nicholsHomogeneousSubmodule q m = ⊥ := by
  have hz : ι q (default : I) ^ m = 0 :=
    (ι_pow_eq_zero_iff q default m).mpr
      ((qFactorial_eq_zero_iff_of_quantumTruncOrder_eq_coe hn m).mpr hm)
  rw [nicholsHomogeneousSubmodule_unique_eq_span, hz, Submodule.span_zero_singleton]

/-- Exterior-algebra specialization (`q default default = -1`): `NicholsAlgebra q` is canonically
isomorphic as a `K`-algebra to `Polynomial K ⧸ Ideal.span {Polynomial.X ^ 2}`. -/
noncomputable def rankOneExteriorAlgEquiv {q : Matrix I I K}
    (hv : q default default = -1) :
    NicholsAlgebra q ≃ₐ[K] (Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ 2}) :=
  rankOneTruncatedAlgEquiv (n := 2) (by rw [hv, quantumTruncOrder_neg_one]; rfl)

@[simp, grind =] theorem rankOneExteriorAlgEquiv_ι {q : Matrix I I K}
    (hv : q default default = -1) (i : I) :
    rankOneExteriorAlgEquiv hv (ι q i) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ 2}) Polynomial.X :=
  rankOneTruncatedAlgEquiv_ι _ i

/-- When `q default default = -1`, `NicholsAlgebra q` is finite-dimensional over `K`. -/
theorem finite_of_self_braiding_eq_neg_one {q : Matrix I I K} (hv : q default default = -1) :
    Module.Finite K (NicholsAlgebra q) :=
  finite_of_quantumTruncOrder_eq_coe (n := 2) (by rw [hv, quantumTruncOrder_neg_one]; rfl)

/-- When `q default default = -1` (in particular whenever `(2 : K) ≠ 0`), `NicholsAlgebra q` is
finite-dimensional over `K` of dimension `2`. -/
theorem finrank_of_self_braiding_eq_neg_one {q : Matrix I I K} (hv : q default default = -1) :
    Module.Finite K (NicholsAlgebra q) ∧ Module.finrank K (NicholsAlgebra q) = 2 :=
  finrank_of_quantumTruncOrder_eq_coe (n := 2) (by rw [hv, quantumTruncOrder_neg_one]; rfl)

/-- Frobenius-truncated polynomial specialization (`v = 1` in prime characteristic `p`):
`NicholsAlgebra q` is canonically isomorphic as a `K`-algebra to
`Polynomial K ⧸ Ideal.span {Polynomial.X ^ p}`. -/
noncomputable def rankOneFrobeniusAlgEquiv (p : ℕ) [Fact p.Prime] [CharP K p]
    {q : Matrix I I K} (hv : q default default = 1) :
    NicholsAlgebra q ≃ₐ[K] (Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ p}) :=
  rankOneTruncatedAlgEquiv (by rw [hv, quantumTruncOrder_one_of_charP p])

@[simp, grind =] theorem rankOneFrobeniusAlgEquiv_ι (p : ℕ) [Fact p.Prime] [CharP K p]
    {q : Matrix I I K} (hv : q default default = 1) (i : I) :
    rankOneFrobeniusAlgEquiv p hv (ι q i) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ p}) Polynomial.X :=
  rankOneTruncatedAlgEquiv_ι _ i

/-- When `q default default = 1` in prime characteristic `p`, `NicholsAlgebra q` is
finite-dimensional over `K`. -/
theorem finite_of_self_braiding_eq_one_charP (p : ℕ) [Fact p.Prime] [CharP K p]
    {q : Matrix I I K} (hv : q default default = 1) :
    Module.Finite K (NicholsAlgebra q) :=
  finite_of_quantumTruncOrder_eq_coe (n := p) (by rw [hv, quantumTruncOrder_one_of_charP p])

/-- When `q default default = 1` in prime characteristic `p`, `NicholsAlgebra q` is
finite-dimensional over `K` of dimension `p`. -/
theorem finrank_of_self_braiding_eq_one_charP (p : ℕ) [Fact p.Prime] [CharP K p]
    {q : Matrix I I K} (hv : q default default = 1) :
    Module.Finite K (NicholsAlgebra q) ∧ Module.finrank K (NicholsAlgebra q) = p :=
  finrank_of_quantumTruncOrder_eq_coe (by rw [hv, quantumTruncOrder_one_of_charP p])

/-- Non-truncated rank-one regime: when `quantumTruncOrder (q default default) = ⊤`, the
Woronowicz–Kharchenko Nichols radical `nicholsRadical q` vanishes (`= ⊥`). -/
theorem nicholsRadical_eq_bot_of_quantumTruncOrder_eq_top {q : Matrix I I K}
    (htop : quantumTruncOrder (q default default) = ⊤) :
    nicholsRadical q = ⊥ := by
  rw [eq_bot_iff]; intro u hu; rw [Submodule.mem_bot]
  apply (freeAlgebraUniqueAlgEquiv K I).injective; rw [map_zero]; ext m
  rw [Polynomial.coeff_zero]; by_contra hc
  have hum := (mem_nicholsRadical_iff_homogeneousProj.mp hu) m
  rw [homogeneousProj_unique_eq] at hum
  have hsmul := (nicholsRadical q).smul_mem ((freeAlgebraUniqueAlgEquiv K I u).coeff m)⁻¹ hum
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul, ι_pow_mem_nicholsRadical_iff] at hsmul
  exact qFactorial_ne_zero_of_quantumTruncOrder_eq_top htop m hsmul

/-- Ideal-level form of `nicholsRadical_eq_bot_of_quantumTruncOrder_eq_top`: when
`quantumTruncOrder (q default default) = ⊤`, `nicholsIdeal q = ⊥`. -/
theorem nicholsIdeal_eq_bot_of_quantumTruncOrder_eq_top {q : Matrix I I K}
    (htop : quantumTruncOrder (q default default) = ⊤) :
    nicholsIdeal q = ⊥ := by
  ext u
  rw [mem_nicholsIdeal_iff, nicholsRadical_eq_bot_of_quantumTruncOrder_eq_top htop,
    Submodule.mem_bot, Ideal.mem_bot]

/-- Canonical `K`-algebra isomorphism `NicholsAlgebra q ≃ₐ[K] Polynomial K` in the non-truncated
rank-one regime `quantumTruncOrder (q default default) = ⊤`. -/
noncomputable def rankOnePolyAlgEquiv {q : Matrix I I K}
    (htop : quantumTruncOrder (q default default) = ⊤) :
    NicholsAlgebra q ≃ₐ[K] Polynomial K :=
  AlgEquiv.ofAlgHom
    (lift q (freeAlgebraUniqueAlgEquiv K I).toAlgHom fun u hu ↦ by
      rw [nicholsRadical_eq_bot_of_quantumTruncOrder_eq_top htop, Submodule.mem_bot] at hu
      rw [hu, map_zero])
    ((mk q).comp (freeAlgebraUniqueAlgEquiv K I).symm.toAlgHom)
    (Polynomial.algHom_ext (by simp))
    (algHom_ext (FreeAlgebra.hom_ext (funext fun i ↦ by
      simp [Subsingleton.elim i default])))

theorem rankOnePolyAlgEquiv_def {q : Matrix I I K}
    (htop : quantumTruncOrder (q default default) = ⊤) :
    (rankOnePolyAlgEquiv htop).toAlgHom =
      lift q (freeAlgebraUniqueAlgEquiv K I).toAlgHom fun u hu ↦ by
        rw [nicholsRadical_eq_bot_of_quantumTruncOrder_eq_top htop, Submodule.mem_bot] at hu
        rw [hu, map_zero] := rfl

@[simp, grind =] theorem rankOnePolyAlgEquiv_mk {q : Matrix I I K}
    (htop : quantumTruncOrder (q default default) = ⊤) (u : FreeAlgebra K I) :
    rankOnePolyAlgEquiv htop (mk q u) = freeAlgebraUniqueAlgEquiv K I u := rfl

@[simp, grind =] theorem rankOnePolyAlgEquiv_ι {q : Matrix I I K}
    (htop : quantumTruncOrder (q default default) = ⊤) (i : I) :
    rankOnePolyAlgEquiv htop (ι q i) = Polynomial.X := by
  rw [← mk_ι, rankOnePolyAlgEquiv_mk, freeAlgebraUniqueAlgEquiv_ι]

@[simp, grind =] theorem rankOnePolyAlgEquiv_symm_X {q : Matrix I I K}
    (htop : quantumTruncOrder (q default default) = ⊤) :
    (rankOnePolyAlgEquiv htop).symm Polynomial.X = ι q default :=
  (rankOnePolyAlgEquiv htop).injective (by simp)

/-- Explicit `ℕ`-indexed monomial `K`-basis `(x_0^m)_{m ∈ ℕ}` of `NicholsAlgebra q` in the
non-truncated rank-one regime `quantumTruncOrder (q default default) = ⊤`. -/
noncomputable def rankOnePolyBasis {q : Matrix I I K}
    (htop : quantumTruncOrder (q default default) = ⊤) :
    Module.Basis ℕ K (NicholsAlgebra q) :=
  (Polynomial.basisMonomials K).map (rankOnePolyAlgEquiv htop).symm.toLinearEquiv

@[simp, grind =] theorem rankOnePolyBasis_apply {q : Matrix I I K}
    (htop : quantumTruncOrder (q default default) = ⊤) (m : ℕ) :
    rankOnePolyBasis htop m = ι q default ^ m := by
  rw [rankOnePolyBasis, Module.Basis.map_apply]
  have hbm : Polynomial.basisMonomials K m = (Polynomial.X : Polynomial K) ^ m := by
    simp [Polynomial.monomial_one_right_eq_X_pow]
  rw [hbm]
  change (rankOnePolyAlgEquiv htop).symm (Polynomial.X ^ m) = _
  rw [map_pow, rankOnePolyAlgEquiv_symm_X]

/-- In the non-truncated rank-one regime `quantumTruncOrder (q default default) = ⊤`,
`NicholsAlgebra q` is infinite-dimensional over `K` (`¬ Module.Finite K (NicholsAlgebra q)`). -/
theorem not_finite_of_quantumTruncOrder_eq_top {q : Matrix I I K}
    (htop : quantumTruncOrder (q default default) = ⊤) :
    ¬ Module.Finite K (NicholsAlgebra q) := fun _ ↦
  Module.Finite.not_linearIndependent_of_infinite _ (rankOnePolyBasis htop).linearIndependent

/-- Exact finite-dimensionality dichotomy in rank one (`[Unique I]`): `NicholsAlgebra q` is
finite-dimensional over `K` if and only if `quantumTruncOrder (q default default) < ⊤`. -/
theorem finite_nicholsAlgebra_unique_iff {q : Matrix I I K} :
    Module.Finite K (NicholsAlgebra q) ↔ quantumTruncOrder (q default default) < ⊤ := by
  rcases eq_or_ne (quantumTruncOrder (q default default)) ⊤ with htop | hne
  · simp [htop, not_finite_of_quantumTruncOrder_eq_top htop]
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    exact ⟨fun _ ↦ lt_top_iff_ne_top.mpr hne, fun _ ↦ finite_of_quantumTruncOrder_eq_coe hn.symm⟩

/-- `≠ ⊤` formulation of `finite_nicholsAlgebra_unique_iff`. -/
theorem finite_nicholsAlgebra_unique_iff_ne_top {q : Matrix I I K} :
    Module.Finite K (NicholsAlgebra q) ↔ quantumTruncOrder (q default default) ≠ ⊤ := by
  rw [finite_nicholsAlgebra_unique_iff, lt_top_iff_ne_top]

/-- When `NicholsAlgebra q` is finite-dimensional over `K` in rank one, its `ℕ∞`-coerced
dimension `(Module.finrank K (NicholsAlgebra q) : ℕ∞)` equals
`quantumTruncOrder (q default default)`. -/
theorem quantumTruncOrder_eq_finrank_of_finite {q : Matrix I I K}
    [hfin : Module.Finite K (NicholsAlgebra q)] :
    (Module.finrank K (NicholsAlgebra q) : ℕ∞) = quantumTruncOrder (q default default) := by
  have hne : quantumTruncOrder (q default default) ≠ ⊤ :=
    finite_nicholsAlgebra_unique_iff_ne_top.mp hfin
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hn, (finrank_of_quantumTruncOrder_eq_coe hn.symm).2]

/-- Unit-matrix specialization (`q : Matrix I I Kˣ`) of the rank-one finite-dimensionality
dichotomy via `valMatrix q`. -/
theorem finite_nicholsAlgebra_valMatrix_unique_iff {q : Matrix I I Kˣ} :
    Module.Finite K (NicholsAlgebra (valMatrix q)) ↔
      quantumTruncOrder ((q default default : Kˣ) : K) < ⊤ :=
  finite_nicholsAlgebra_unique_iff

/-- Unit-matrix specialization (`q : Matrix I I Kˣ`) of `quantumTruncOrder_eq_finrank_of_finite`. -/
theorem quantumTruncOrder_valMatrix_eq_finrank_of_finite {q : Matrix I I Kˣ}
    [Module.Finite K (NicholsAlgebra (valMatrix q))] :
    (Module.finrank K (NicholsAlgebra (valMatrix q)) : ℕ∞) =
      quantumTruncOrder ((q default default : Kˣ) : K) :=
  quantumTruncOrder_eq_finrank_of_finite

end RankOneClassification

/-! ### 4. Concrete `[Nontrivial]` witnesses over `ℚ` -/

section ConcreteRatWitnesses

/-- Rank-one braiding matrix `[[-1]]` on `Fin 1` over `ℚˣ` (`quantumTruncOrder = 2`). -/
def sampleRankOneNegOneBraiding : Matrix (Fin 1) (Fin 1) ℚˣ :=
  Matrix.of fun _ _ ↦ -1

/-- Rank-one braiding matrix `[[2]]` on `Fin 1` over `ℚˣ` (`quantumTruncOrder = ⊤`). -/
def sampleRankOneTwoBraiding : Matrix (Fin 1) (Fin 1) ℚˣ :=
  Matrix.of fun _ _ ↦ Units.mk0 2 (by decide)

/-- Non-vacuity and non-tautology witness over `ℚ`:
`NicholsAlgebra (valMatrix sampleRankOneNegOneBraiding)` is finite-dimensional of `ℚ`-dimension `2`
with `quantumTruncOrder (-1 : ℚ) = 2`, whereas `NicholsAlgebra (valMatrix sampleRankOneTwoBraiding)`
is infinite-dimensional over `ℚ` with `quantumTruncOrder (2 : ℚ) = ⊤`. -/
theorem finite_sampleRankOneNegOne_and_not_finite_sampleRankOneTwo :
    quantumTruncOrder (-1 : ℚ) = 2 ∧
      Module.Finite ℚ (NicholsAlgebra (valMatrix sampleRankOneNegOneBraiding)) ∧
      Module.finrank ℚ (NicholsAlgebra (valMatrix sampleRankOneNegOneBraiding)) = 2 ∧
      quantumTruncOrder (2 : ℚ) = ⊤ ∧
      ¬ Module.Finite ℚ (NicholsAlgebra (valMatrix sampleRankOneTwoBraiding)) := by
  have hneg : valMatrix sampleRankOneNegOneBraiding default default = (-1 : ℚ) := by
    simp [sampleRankOneNegOneBraiding]
  have htwo_top : quantumTruncOrder (2 : ℚ) = ⊤ := by
    refine quantumTruncOrder_eq_top_of_not_isOfFinOrder (by norm_num) fun hfin ↦ ?_
    rcases isOfFinOrder_iff_pow_eq_one.mp hfin with ⟨n, hn, hpow⟩
    have hgt : (1 : ℚ) < (2 : ℚ) ^ n := one_lt_pow₀ (by norm_num) (by omega)
    exact ne_of_gt hgt hpow
  exact ⟨quantumTruncOrder_neg_one, finite_of_self_braiding_eq_neg_one hneg,
    (finrank_of_self_braiding_eq_neg_one hneg).2, htwo_top,
    not_finite_of_quantumTruncOrder_eq_top (by simpa [sampleRankOneTwoBraiding] using htwo_top)⟩

end ConcreteRatWitnesses

end NicholsAlgebra
