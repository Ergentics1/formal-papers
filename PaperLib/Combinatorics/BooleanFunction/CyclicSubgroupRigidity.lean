module

public import PaperLib.Data.Nat.Popcount
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Bounded Bit Supports, Characteristic-Two Monomials, and Cyclic Subgroup-Minus-One Rigidity

This module develops bounded binary digit supports bridged to canonical `Nat.popcount`,
characteristic-two Lucas–Frobenius monomial expansions, reduced polynomial evaluation uniqueness
over finite fields of order $2^m$, and the subgroup-minus-one rigidity theorem in finite cyclic
abelian groups under standard Lean axioms:

1. **Bounded bit supports and binary Hamming weight**: for $m, s \in \mathbb{N}$,
   `BooleanFunction.bitSupport` records the coordinates $b \in \mathrm{Fin}\,m$ where bit $b$ of
   $s$ is $1$. For $s < 2^m$, summing $2^b$ over `BooleanFunction.bitSupport` reconstructs $s$
   (`BooleanFunction.sum_two_pow_bitSupport`), its cardinality equals `Nat.popcount`
   (`BooleanFunction.card_bitSupport_eq_popcount`), and weight-two exponents $s < 2^m$ are
   characterized as $2^j(2^i + 1)$ with $1 \le i$ and $j + i < m$
   (`BooleanFunction.popcount_eq_two_iff_two_pow_mul_add_one`, with unbounded form
   `BooleanFunction.popcount_eq_two_iff`).
2. **Characteristic-two binomial expansion and polynomial uniqueness**: in any commutative ring of
   characteristic $2$, $(x + 1)^s$ expands over the powerset of `BooleanFunction.bitSupport`
   (`BooleanFunction.add_one_pow_eq_sum_powerset_bitSupport`), and over any finite field $F$ of
   cardinality $2^m$ a linear combination of bit-support products $\prod_{b \in A} x^{2^b}$ with
   top coefficient $c_{\mathrm{univ}} = 0$ that vanishes identically on $F$ has all coefficients
   equal to zero (`BooleanFunction.eq_zero_of_sum_pow_bitSum_eq_zero`).
3. **Subgroup-minus-one rigidity in finite cyclic abelian groups**: if a finite subset $B$ of a
   finite cyclic additive commutative group $G$ satisfies $|B| \ge 3$, trivial translation
   stabilizer, and the single-deletion translation property ($B \setminus \{x\} \subseteq B + r$
   for some $r \ne 0$ at each $x \in B$), then $B = (g + H) \setminus \{g + y\}$ for a subgroup
   $H \le G$ and $y \in H$ (`BooleanFunction.exists_addSubgroup_sdiff_singleton_of_stepOne`),
   together with the converse for punctured subgroup cosets and a sharpness witness on
   $\mathbb{Z}/5\mathbb{Z}$ for $|B| = 2$.

## Main declarations

- `BooleanFunction.bitSupport`, `BooleanFunction.bitSupport_def`,
  `BooleanFunction.mem_bitSupport`, `BooleanFunction.bitSupport_zero`,
  `BooleanFunction.bitSupport_two_pow_sub_one`, `BooleanFunction.bitSupport_sum_two_pow`,
  `BooleanFunction.sum_two_pow_bitSupport`: bounded bit support and binary subset reconstruction.
- `BooleanFunction.card_bitSupport_eq_popcount`, `BooleanFunction.popcount_eq_two_iff`,
  `BooleanFunction.popcount_eq_two_iff_two_pow_mul_add_one`: bridge to `Nat.popcount` and exact
  weight-two exponent decomposition.
- `BooleanFunction.add_one_pow_eq_sum_powerset_bitSupport`,
  `BooleanFunction.eq_zero_of_sum_pow_bitSum_eq_zero`: characteristic-two powerset expansion and
  reduced polynomial evaluation uniqueness over finite fields of cardinality $2^m$.
- `BooleanFunction.exists_addSubgroup_sdiff_singleton_of_stepOne`,
  `BooleanFunction.stab_and_stepOne_of_addSubgroup_sdiff_singleton`,
  `BooleanFunction.exists_card_two_stepOne_not_addSubgroup_sdiff_singleton`: cyclic
  subgroup-minus-one rigidity, punctured-coset converse, and $|B| \ge 3$ sharpness witness.
-/

public section

namespace BooleanFunction

open Finset

/-! ### 1. Bounded Bit Support, `Nat.popcount` Bridge, and Reduced Polynomial Uniqueness -/

section BitSupport

/-- The finite set of coordinate positions $b \in \mathrm{Fin}\,m$ where the $b$-th binary bit of
$s$ equals $1$. -/
def bitSupport (m s : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun b : Fin m ↦ Nat.testBit s b.1

/-- Definitional expansion of `BooleanFunction.bitSupport` as a filtered `Finset`. -/
theorem bitSupport_def (m s : ℕ) :
    bitSupport m s = Finset.univ.filter fun b : Fin m ↦ Nat.testBit s b.1 := by rfl

/-- A coordinate $b \in \mathrm{Fin}\,m$ lies in `BooleanFunction.bitSupport m s` if and only if
bit $b$ of $s$ is $1$. -/
@[simp, grind =]
theorem mem_bitSupport {m s : ℕ} {b : Fin m} :
    b ∈ bitSupport m s ↔ Nat.testBit s b.1 = true := by
  simp [bitSupport]

/-- The bounded bit support of `0` is empty. -/
@[simp, grind =]
theorem bitSupport_zero (m : ℕ) : bitSupport m 0 = ∅ := by
  ext b
  simp

/-- Every coordinate in `Fin m` is set in `2 ^ m - 1`. -/
theorem bitSupport_two_pow_sub_one (m : ℕ) : bitSupport m (2 ^ m - 1) = Finset.univ := by
  ext b
  simp only [mem_bitSupport, Finset.mem_univ, iff_true, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true b.2

private lemma testBit_add_of_disjoint :
    ∀ (n x y : ℕ), x < 2 ^ n → y < 2 ^ n →
      (∀ k, (Nat.testBit x k && Nat.testBit y k) = false) →
      ∀ k, Nat.testBit (x + y) k = (Nat.testBit x k ^^ Nat.testBit y k)
  | 0, x, y, hx, hy, _, k => by
      have hx0 : x = 0 := by omega
      have hy0 : y = 0 := by omega
      subst hx0; subst hy0; simp
  | n + 1, x, y, hx, hy, hdj, k => by
      have h0 := hdj 0
      simp only [Nat.testBit_zero] at h0
      have hmod_le : x % 2 + y % 2 ≤ 1 := by
        rcases Nat.mod_two_eq_zero_or_one x with hx2 | hx2 <;>
          rcases Nat.mod_two_eq_zero_or_one y with hy2 | hy2
        · omega
        · omega
        · omega
        · simp [hx2, hy2] at h0
      have hdiv : (x + y) / 2 = x / 2 + y / 2 := by omega
      have hmod : (x + y) % 2 = x % 2 + y % 2 := by omega
      cases k with
      | zero =>
        simp only [Nat.testBit_zero, hmod]
        rcases Nat.mod_two_eq_zero_or_one x with hx2 | hx2 <;>
          rcases Nat.mod_two_eq_zero_or_one y with hy2 | hy2 <;>
          simp [hx2, hy2] at h0 ⊢
      | succ k =>
        rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hdiv]
        have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
        exact testBit_add_of_disjoint n (x / 2) (y / 2) (by omega) (by omega) (fun j ↦ by
          have := hdj (j + 1); simpa [Nat.testBit_succ] using this) k

private lemma testBit_sum_two_pow {m : ℕ} (S : Finset (Fin m)) (t : ℕ) :
    Nat.testBit (∑ b ∈ S, 2 ^ b.1) t = decide (∃ b ∈ S, b.1 = t) := by
  induction S using Finset.induction_on generalizing t with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    have hdisj : ∀ k, (Nat.testBit (2 ^ a.1) k && Nat.testBit (∑ b ∈ S, 2 ^ b.1) k) = false := by
      intro k
      rw [Nat.testBit_two_pow]
      by_cases hak : a.1 = k
      · subst hak
        rw [ih a.1]
        have hnot : ¬ ∃ b ∈ S, b.1 = a.1 := by
          rintro ⟨b, hb, hba⟩
          exact ha (Fin.ext hba ▸ hb)
        simp [hnot]
      · simp [hak]
    have hmax_lt : ∀ u : ℕ, u < 2 ^ (u + 1) := fun u ↦
      (Nat.lt_succ_self u).trans Nat.lt_two_pow_self
    have hadd := testBit_add_of_disjoint (max (2 ^ a.1) (∑ b ∈ S, 2 ^ b.1) + 1)
      (2 ^ a.1) (∑ b ∈ S, 2 ^ b.1)
      ((le_max_left _ _).trans_lt (hmax_lt _))
      ((le_max_right _ _).trans_lt (hmax_lt _)) hdisj t
    rw [hadd, Nat.testBit_two_pow, ih t]
    by_cases hat : a.1 = t
    · subst hat
      have hnot : ¬ ∃ b ∈ S, b.1 = a.1 := by
        rintro ⟨b, hb, hba⟩
        exact ha (Fin.ext hba ▸ hb)
      simp [hnot]
    · simp [hat]

/-- Summing $2^b$ over a subset $S \subseteq \mathrm{Fin}\,m$ has $m$-bounded bit support $S$. -/
theorem bitSupport_sum_two_pow {m : ℕ} (S : Finset (Fin m)) :
    bitSupport m (∑ b ∈ S, 2 ^ b.1) = S := by
  ext k
  rw [mem_bitSupport, testBit_sum_two_pow]
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨b, hb, hbk⟩ ↦ Fin.ext hbk ▸ hb, fun hk ↦ ⟨k, hk, rfl⟩⟩

/-- Every $s < 2^m$ equals the sum of $2^b$ over `BooleanFunction.bitSupport m s`. -/
theorem sum_two_pow_bitSupport {m s : ℕ} (hs : s < 2 ^ m) :
    ∑ b ∈ bitSupport m s, 2 ^ b.1 = s := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [testBit_sum_two_pow]
  by_cases htm : t < m
  · simp only [mem_bitSupport]
    have hiff : (∃ b : Fin m, Nat.testBit s b.1 = true ∧ b.1 = t) ↔ Nat.testBit s t = true :=
      ⟨fun ⟨b, hb, hbt⟩ ↦ hbt ▸ hb, fun ht ↦ ⟨⟨t, htm⟩, ht, rfl⟩⟩
    cases h : Nat.testBit s t <;> simp [hiff, h]
  · have hfalse : Nat.testBit s t = false :=
      Nat.testBit_lt_two_pow (hs.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hfalse]
    simp only [decide_eq_false_iff_not, mem_bitSupport]
    rintro ⟨b, _, hbt⟩
    exact htm (hbt ▸ b.2)

/-- For $s < 2^m$, the cardinality of `BooleanFunction.bitSupport m s` equals `s.popcount`. -/
theorem card_bitSupport_eq_popcount {m s : ℕ} (hs : s < 2 ^ m) :
    (bitSupport m s).card = s.popcount := by
  induction m generalizing s with
  | zero =>
    have hs0 : s = 0 := by simp only [pow_zero] at hs; omega
    subst hs0
    simp
  | succ m ih =>
    have hdiv : s / 2 < 2 ^ m := by
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    have hcard :
        (bitSupport (m + 1) s).card =
          (if Nat.testBit s 0 then 1 else 0) + (bitSupport m (s / 2)).card := by
      rw [bitSupport, Finset.card_filter, Fin.sum_univ_succ, bitSupport, Finset.card_filter]
      congr 1
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Fin.val_succ, Nat.testBit_succ]
    rw [hcard, ih hdiv]
    rcases Nat.mod_two_eq_zero_or_one s with h0 | h1
    · have hs_eq : s = 2 * (s / 2) := by omega
      have hbit : Nat.testBit s 0 = false := by simp [Nat.testBit_zero, h0]
      rw [hbit]
      conv_rhs => rw [hs_eq]
      simp
    · have hs_eq : s = 2 * (s / 2) + 1 := by omega
      have hbit : Nat.testBit s 0 = true := by simp [Nat.testBit_zero, h1]
      simp only [hbit, ↓reduceIte]
      conv_rhs => rw [hs_eq, Nat.popcount_two_mul_add_one]
      omega

/-- For $s < 2^m$, `s.popcount = 2` holds if and only if $s = 2^j (2^i + 1)$ for some $1 \le i$
and $j + i < m$. -/
theorem popcount_eq_two_iff_two_pow_mul_add_one {m s : ℕ} (hs : s < 2 ^ m) :
    s.popcount = 2 ↔ ∃ j i : ℕ, 1 ≤ i ∧ j + i < m ∧ s = 2 ^ j * (2 ^ i + 1) := by
  rw [← card_bitSupport_eq_popcount hs]
  constructor
  · intro hcard
    rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, hset⟩
    have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
    have hsum : s = 2 ^ a.1 + 2 ^ b.1 := by
      rw [← sum_two_pow_bitSupport hs, hset, Finset.sum_pair hab]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨a.1, b.1 - a.1, by omega, by omega, ?_⟩
      rw [hsum, mul_add, mul_one, ← pow_add, Nat.add_sub_cancel' hlt.le, add_comm]
    · refine ⟨b.1, a.1 - b.1, by omega, by omega, ?_⟩
      rw [hsum, mul_add, mul_one, ← pow_add, Nat.add_sub_cancel' hgt.le]
  · rintro ⟨j, i, hi, hji, rfl⟩
    let a : Fin m := ⟨j, by omega⟩
    let b : Fin m := ⟨j + i, hji⟩
    have hab : a ≠ b := fun h ↦ by
      have := congrArg Fin.val h; dsimp [a, b] at this; omega
    have heq : 2 ^ j * (2 ^ i + 1) = ∑ k ∈ ({a, b} : Finset (Fin m)), 2 ^ k.1 := by
      rw [Finset.sum_pair hab]
      dsimp [a, b]
      rw [mul_add, mul_one, ← pow_add, add_comm]
    rw [heq, bitSupport_sum_two_pow, Finset.card_pair hab]

/-- Unbounded characterization of binary Hamming weight two: `s.popcount = 2` holds if and only if
$s = 2^j (2^i + 1)$ for some $j \in \mathbb{N}$ and $i \ge 1$. -/
theorem popcount_eq_two_iff {s : ℕ} :
    s.popcount = 2 ↔ ∃ j i : ℕ, 1 ≤ i ∧ s = 2 ^ j * (2 ^ i + 1) := by
  constructor
  · intro hs
    rcases (popcount_eq_two_iff_two_pow_mul_add_one Nat.lt_two_pow_self).mp hs with
      ⟨j, i, hi, _, rfl⟩
    exact ⟨j, i, hi, rfl⟩
  · rintro ⟨j, i, hi, rfl⟩
    have hlt : 2 ^ j * (2 ^ i + 1) < 2 ^ (j + i + 1) := by
      calc 2 ^ j * (2 ^ i + 1) = 2 ^ (j + i) + 2 ^ j := by rw [mul_add, mul_one, ← pow_add]
        _ < 2 ^ (j + i) + 2 ^ (j + i) :=
          Nat.add_lt_add_left (Nat.pow_lt_pow_right (by decide) (by omega)) _
        _ = 2 ^ (j + i + 1) := by rw [pow_succ, mul_two]
    exact (popcount_eq_two_iff_two_pow_mul_add_one hlt).mpr ⟨j, i, hi, by omega, rfl⟩

/-- Characteristic-two Lucas–Frobenius expansion: in any commutative ring $R$ of characteristic
$2$, $(x + 1)^s = \sum_{A \subseteq \mathrm{supp}_m(s)} \prod_{b \in A} x^{2^b}$ whenever
$s < 2^m$. -/
theorem add_one_pow_eq_sum_powerset_bitSupport {R : Type*} [CommRing R] [CharP R 2]
    {m s : ℕ} (hs : s < 2 ^ m) (x : R) :
    (x + 1) ^ s = ∑ A ∈ (bitSupport m s).powerset, ∏ b ∈ A, x ^ (2 ^ b.1) := by
  have hprod : (x + 1) ^ s = ∏ b ∈ bitSupport m s, (x ^ (2 ^ b.1) + 1) := by
    conv_lhs => rw [← sum_two_pow_bitSupport hs]
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    have hchar : (x + 1) ^ (2 ^ b.1) = x ^ (2 ^ b.1) + 1 ^ (2 ^ b.1) :=
      add_pow_char_pow x 1 2 b.1
    simpa only [one_pow] using hchar
  rw [hprod, Finset.prod_add]
  refine Finset.sum_congr rfl fun A _ ↦ by simp

/-- Over a finite field $F$ of cardinality $2^m$, if $\sum_{A \subseteq \mathrm{Fin}\,m}
c_A \prod_{b \in A} x^{2^b} = 0$ for all $x \in F$ and $c_{\mathrm{univ}} = 0$, then $c_A = 0$
for every subset $A \subseteq \mathrm{Fin}\,m$. -/
theorem eq_zero_of_sum_pow_bitSum_eq_zero {m : ℕ} {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 2 ^ m)
    {c : Finset (Fin m) → F} (hc_univ : c Finset.univ = 0)
    (heval : ∀ x : F, (∑ A : Finset (Fin m), c A * ∏ b ∈ A, x ^ (2 ^ b.1)) = 0) :
    ∀ A : Finset (Fin m), c A = 0 := by
  let P : Polynomial F :=
    ∑ A ∈ (Finset.univ : Finset (Finset (Fin m))).erase Finset.univ,
      Polynomial.C (c A) * Polynomial.X ^ (∑ b ∈ A, 2 ^ b.1)
  have hsum_all : ∑ b : Fin m, 2 ^ b.1 = 2 ^ m - 1 := by
    have h1 := sum_two_pow_bitSupport (m := m) (s := 2 ^ m - 1)
      (Nat.sub_lt (Nat.two_pow_pos m) one_pos)
    rwa [bitSupport_two_pow_sub_one] at h1
  have hlt : ∀ A : Finset (Fin m), A ≠ Finset.univ → ∑ b ∈ A, 2 ^ b.1 < 2 ^ m - 1 := by
    intro A hA
    obtain ⟨b₀, _, hb₀⟩ := Finset.exists_of_ssubset (Finset.ssubset_univ_iff.mpr hA)
    have hle : 2 ^ b₀.1 + ∑ b ∈ A, 2 ^ b.1 ≤ ∑ b : Fin m, 2 ^ b.1 := by
      rw [← Finset.sum_insert (f := fun b : Fin m ↦ 2 ^ b.1) hb₀]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hpos : 0 < 2 ^ b₀.1 := Nat.two_pow_pos b₀.1
    omega
  have hdeg : P.degree < (Finset.univ : Finset F).card := by
    rw [Finset.card_univ, hcard]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe (2 ^ m))]
    intro A hA
    have hA_lt : ∑ b ∈ A, 2 ^ b.1 < 2 ^ m :=
      (hlt A (Finset.mem_erase.mp hA).1).trans (Nat.sub_lt (Nat.two_pow_pos m) one_pos)
    calc (Polynomial.C (c A) * Polynomial.X ^ (∑ b ∈ A, 2 ^ b.1)).degree
        ≤ (Polynomial.C (c A)).degree +
            (Polynomial.X ^ (∑ b ∈ A, 2 ^ b.1) : Polynomial F).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + (∑ b ∈ A, 2 ^ b.1 : ℕ) := by
          gcongr
          · exact Polynomial.degree_C_le
          · exact Polynomial.degree_X_pow_le _
      _ < (2 ^ m : ℕ) := by rw [zero_add]; exact_mod_cast hA_lt
  have hPeval : ∀ x : F, P.eval x = 0 := fun x ↦ by
    have h1 := heval x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Finset.univ), hc_univ, zero_mul, zero_add] at h1
    rw [← h1]
    change (Polynomial.evalRingHom x)
      (∑ A ∈ (Finset.univ : Finset (Finset (Fin m))).erase Finset.univ,
        Polynomial.C (c A) * Polynomial.X ^ (∑ b ∈ A, 2 ^ b.1)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Finset.prod_pow_eq_pow_sum]
  have hP0 : P = 0 :=
    Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero Finset.univ hdeg fun x _ ↦ hPeval x
  have hinj : Function.Injective (fun A : Finset (Fin m) ↦ ∑ b ∈ A, 2 ^ b.1) := fun A₁ A₂ h ↦ by
    dsimp only at h
    rw [← bitSupport_sum_two_pow A₁, h, bitSupport_sum_two_pow A₂]
  intro A
  by_cases hAu : A = Finset.univ
  · exact hAu ▸ hc_univ
  · have hcoeff : (Polynomial.lcoeff F (∑ b ∈ A, 2 ^ b.1)) P = 0 :=
      congrArg (fun Q : Polynomial F ↦ Q.coeff (∑ b ∈ A, 2 ^ b.1)) hP0
    change (Polynomial.lcoeff F (∑ b ∈ A, 2 ^ b.1))
        (∑ B ∈ (Finset.univ : Finset (Finset (Fin m))).erase Finset.univ,
          Polynomial.C (c B) * Polynomial.X ^ (∑ b ∈ B, 2 ^ b.1)) = 0 at hcoeff
    rw [map_sum, Finset.sum_eq_single A] at hcoeff
    · simpa [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hcoeff
    · intro B _ hBA
      have hne : ∑ b ∈ A, 2 ^ b.1 ≠ ∑ b ∈ B, 2 ^ b.1 := fun h ↦ hBA (hinj h.symm)
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    · intro hnot
      exact absurd (Finset.mem_erase.mpr ⟨hAu, Finset.mem_univ A⟩) hnot

end BitSupport

/-! ### 2. Subgroup-Minus-One Rigidity in Finite Cyclic Abelian Groups -/

section SubgroupMinusOne

private def translateStabilizer {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) : AddSubgroup G where
  carrier := { s : G | S.image (· + s) = S }
  zero_mem' := by change S.image (· + 0) = S; ext x; simp
  add_mem' := fun {a b} ha hb ↦ by
    change S.image (· + (a + b)) = S
    have : S.image (· + (a + b)) = (S.image (· + a)).image (· + b) := by
      rw [Finset.image_image]; congr 1; ext x; dsimp; abel
    rw [this, ha, hb]
  neg_mem' := fun {a} ha ↦ by
    change S.image (· + (-a)) = S
    conv_lhs => rw [← ha]
    rw [Finset.image_image]
    ext x
    simp only [Finset.mem_image, Function.comp_apply]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ (show y = x by rw [← hyx]; abel) ▸ hy,
      fun hx ↦ ⟨x, hx, by abel⟩⟩

private lemma card_sdiff_translate_eq_symm {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B : Finset G) (r : G) :
    (B.image (· + r) \ B).card = (B \ B.image (· + r)).card := by
  have h1 : (B.image (· + r)).card = B.card :=
    Finset.card_image_of_injective B (add_left_injective r)
  have h2 := Finset.card_sdiff_add_card_inter B (B.image (· + r))
  have h3 := Finset.card_sdiff_add_card_inter (B.image (· + r)) B
  rw [Finset.inter_comm] at h3
  omega

private lemma sdiff_translate_eq_empty_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B : Finset G) (r : G) :
    B \ B.image (· + r) = ∅ ↔ B.image (· + r) = B := by
  constructor
  · intro h
    exact (Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp h)
      (le_of_eq (Finset.card_image_of_injective B (add_left_injective r)))).symm
  · intro h
    rw [h, Finset.sdiff_self]

private lemma translate_image_eq_nsmul_mem {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B : Finset G) (r : G) (h : B.image (· + r) = B) :
    ∀ k : ℕ, ∀ x ∈ B, x + k • r ∈ B
  | 0, x, hx => by simpa using hx
  | k + 1, x, hx => by
      have h2 : (x + k • r) + r ∈ B.image (· + r) :=
        Finset.mem_image_of_mem _ (translate_image_eq_nsmul_mem B r h k x hx)
      rw [h] at h2
      simpa [succ_nsmul, add_assoc] using h2

private lemma zsmul_mod_addOrderOf_eq {G : Type*} [AddCommGroup G] [Finite G]
    (a : G) (n : ℤ) :
    ((n % (addOrderOf a : ℤ)).toNat : ℕ) • a = n • a := by
  have ha_pos : 0 < addOrderOf a := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite a)
  have hnn : 0 ≤ n % (addOrderOf a : ℤ) := Int.emod_nonneg n (by positivity)
  have htn : (((n % (addOrderOf a : ℤ)).toNat : ℕ) : ℤ) =
      n + (addOrderOf a : ℤ) * (-(n / (addOrderOf a : ℤ))) := by
    rw [Int.toNat_of_nonneg hnn]
    have hdiv := Int.emod_add_mul_ediv n (addOrderOf a : ℤ)
    linarith
  rw [← natCast_zsmul, htn, add_zsmul, mul_comm, mul_zsmul, natCast_zsmul,
    addOrderOf_nsmul_eq_zero, smul_zero, add_zero]

private lemma subset_closure_stepOne_of_zero_mem {G : Type*} [AddCommGroup G] [DecidableEq G]
    {B' : Finset G} (h0B' : (0 : G) ∈ B')
    (hstep : ∀ x ∈ B', ∃ r : G,
      (B' \ B'.image (· + r)).card = 1 ∧ B' \ B'.image (· + r) = {x}) :
    ∀ x ∈ B', x ∈ AddSubgroup.closure { r : G | (B' \ B'.image (· + r)).card = 1 } := by
  classical
  set Rset : Set G := { r : G | (B' \ B'.image (· + r)).card = 1 }
  set H : AddSubgroup G := AddSubgroup.closure Rset
  intro x hx
  by_contra hxH
  obtain ⟨r₁, hr₁R, hr₁⟩ := hstep 0 h0B'
  obtain ⟨r₂, hr₂R, hr₂⟩ := hstep x hx
  have hr₁H : r₁ ∈ H := AddSubgroup.subset_closure hr₁R
  have hr₂H : r₂ ∈ H := AddSubgroup.subset_closure hr₂R
  let C : Finset G := B'.filter (· ∈ H)
  have hC_inv : C.image (· + r₂) = C := by
    rw [← sdiff_translate_eq_empty_iff]
    apply Finset.eq_empty_of_forall_notMem
    intro z hz
    rw [Finset.mem_sdiff, Finset.mem_filter] at hz
    have hz_sdiff : z ∈ B' \ B'.image (· + r₂) := by
      rw [Finset.mem_sdiff]
      refine ⟨hz.1.1, fun hmem ↦ hz.2 ?_⟩
      rcases Finset.mem_image.mp hmem with ⟨w, hwB', hwz⟩
      exact Finset.mem_image.mpr
        ⟨w, Finset.mem_filter.mpr ⟨hwB', eq_sub_of_add_eq hwz ▸ H.sub_mem hz.1.2 hr₂H⟩, hwz⟩
    rw [hr₂, Finset.mem_singleton] at hz_sdiff
    exact hxH (hz_sdiff ▸ hz.1.2)
  have h0_sdiff : C \ C.image (· + r₁) = {0} := by
    ext z
    simp only [C, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hzB', hzH⟩, hnot⟩
      have hz_sdiff : z ∈ B' \ B'.image (· + r₁) := by
        rw [Finset.mem_sdiff]
        refine ⟨hzB', fun hmem ↦ hnot ?_⟩
        rcases Finset.mem_image.mp hmem with ⟨w, hwB', hwz⟩
        exact ⟨w, ⟨hwB', eq_sub_of_add_eq hwz ▸ H.sub_mem hzH hr₁H⟩, hwz⟩
      rwa [hr₁, Finset.mem_singleton] at hz_sdiff
    · rintro rfl
      refine ⟨⟨h0B', H.zero_mem⟩, ?_⟩
      rintro ⟨w, ⟨hwB', _⟩, hw0⟩
      have h0_mem : (0 : G) ∈ B' \ B'.image (· + r₁) := hr₁ ▸ Finset.mem_singleton_self 0
      exact (Finset.mem_sdiff.mp h0_mem).2 (Finset.mem_image.mpr ⟨w, hwB', hw0⟩)
  have hshift0 : (0 : G) + r₂ ∈ C \ C.image (· + r₁) := by
    have h0C : (0 : G) ∈ C := Finset.mem_filter.mpr ⟨h0B', H.zero_mem⟩
    rw [Finset.mem_sdiff]
    refine ⟨hC_inv ▸ Finset.mem_image_of_mem (· + r₂) h0C, fun hmem ↦ ?_⟩
    rcases Finset.mem_image.mp hmem with ⟨w, hwC, hwr⟩
    have hw' : w + (-r₂) ∈ C := by
      rcases Finset.mem_image.mp (hC_inv.symm ▸ hwC) with ⟨u, huC, hur⟩
      exact (show u = w + (-r₂) by rw [← hur]; abel) ▸ huC
    have h0_mem : (0 : G) ∈ C.image (· + r₁) :=
      Finset.mem_image.mpr ⟨w + (-r₂), hw', by
        have h1 : w + (-r₂) + r₁ = (w + r₁) + (-r₂) := by abel
        rw [h1, hwr]; abel⟩
    exact (Finset.mem_sdiff.mp (h0_sdiff ▸ Finset.mem_singleton_self 0)).2 h0_mem
  rw [h0_sdiff, Finset.mem_singleton, zero_add] at hshift0
  have hcard0 : (B' \ B'.image (· + r₂)).card = 0 := by rw [hshift0]; simp
  have hcard1 : (B' \ B'.image (· + r₂)).card = 1 := hr₂R
  omega

private lemma coset_subset_or_disjoint_of_sdiff_eq_singleton {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {B' : Finset G} {r x₀ : G}
    (hx₀ : B' \ B'.image (· + r) = {x₀}) {c : G} (hcnot : c - x₀ ∉ AddSubgroup.zmultiples r) :
    let Kfin := Finset.univ.filter (· ∈ AddSubgroup.zmultiples r)
    (∀ z ∈ Kfin.image (c + ·), z ∈ B') ∨ (∀ z ∈ Kfin.image (c + ·), z ∉ B') := by
  let K : AddSubgroup G := AddSubgroup.zmultiples r
  let Kfin : Finset G := Finset.univ.filter (· ∈ K)
  change (∀ z ∈ Kfin.image (c + ·), z ∈ B') ∨ (∀ z ∈ Kfin.image (c + ·), z ∉ B')
  by_cases hex : ∃ u ∈ Kfin.image (c + ·), u ∈ B'
  · left
    rcases hex with ⟨u, huC, huB'⟩
    rcases Finset.mem_image.mp huC with ⟨ku, hku, rfl⟩
    have hinvC : (B' ∩ Kfin.image (c + ·)).image (· + r) = B' ∩ Kfin.image (c + ·) := by
      rw [← sdiff_translate_eq_empty_iff]
      apply Finset.eq_empty_of_forall_notMem
      intro z hz
      rw [Finset.mem_sdiff, Finset.mem_inter] at hz
      have hz_ne_x0 : z ≠ x₀ := by
        intro hzx
        rcases Finset.mem_image.mp hz.1.2 with ⟨kz, hkz, hcz⟩
        exact hcnot ((show c - x₀ = -kz by rw [← hzx, ← hcz]; abel) ▸
          K.neg_mem (Finset.mem_filter.mp hkz).2)
      have hz_im : z ∈ B'.image (· + r) := by
        by_contra hnot
        have hmem : z ∈ B' \ B'.image (· + r) := Finset.mem_sdiff.mpr ⟨hz.1.1, hnot⟩
        rw [hx₀, Finset.mem_singleton] at hmem
        exact hz_ne_x0 hmem
      rcases Finset.mem_image.mp hz_im with ⟨w, hwB', hwz⟩
      apply hz.2
      refine Finset.mem_image.mpr ⟨w, Finset.mem_inter.mpr ⟨hwB', ?_⟩, hwz⟩
      rcases Finset.mem_image.mp hz.1.2 with ⟨kz, hkz, hcz⟩
      refine Finset.mem_image.mpr ⟨kz - r, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, K.sub_mem (Finset.mem_filter.mp hkz).2
          (AddSubgroup.mem_zmultiples r)⟩, ?_⟩
      rw [← hwz] at hcz
      rw [← sub_eq_of_eq_add hcz.symm]; abel
    intro z hzC
    rcases Finset.mem_image.mp hzC with ⟨kz, hkz, rfl⟩
    have hdiff : kz - ku ∈ K :=
      K.sub_mem (Finset.mem_filter.mp hkz).2 (Finset.mem_filter.mp hku).2
    rcases AddSubgroup.mem_zmultiples_iff.mp hdiff with ⟨n, hn⟩
    let t : ℕ := (n % (addOrderOf r : ℤ)).toNat
    have hz_eq : c + kz = (c + ku) + t • r := by rw [zsmul_mod_addOrderOf_eq r n, hn]; abel
    rw [hz_eq]
    exact (Finset.mem_inter.mp (translate_image_eq_nsmul_mem _ r hinvC t (c + ku)
      (Finset.mem_inter.mpr ⟨huB', huC⟩))).1
  · right
    push Not at hex
    exact hex

private lemma not_exists_sdiff_card_one_addOrderOf_ge_three {G : Type*} [AddCommGroup G]
    [Finite G] [DecidableEq G] {B' D' : Finset G} (hB3 : 3 ≤ B'.card) (h0B' : (0 : G) ∈ B')
    (hstep : ∀ x ∈ B', ∃ r : G,
      (B' \ B'.image (· + r)).card = 1 ∧ B' \ B'.image (· + r) = {x})
    (hD' : ∀ z : G, z ∈ D' ↔
      z ∈ AddSubgroup.closure { r : G | (B' \ B'.image (· + r)).card = 1 } ∧ z ∉ B')
    (hD2 : 2 ≤ D'.card)
    {r : G} (hrR : (B' \ B'.image (· + r)).card = 1) (hk3 : 3 ≤ addOrderOf r)
    (hK_lt : AddSubgroup.zmultiples r <
      AddSubgroup.closure { s : G | (B' \ B'.image (· + s)).card = 1 }) :
    False := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let Rset : Set G := { s : G | (B' \ B'.image (· + s)).card = 1 }
  let H : AddSubgroup G := AddSubgroup.closure Rset
  let K : AddSubgroup G := AddSubgroup.zmultiples r
  have hB'_sub_H : ∀ x ∈ B', x ∈ H := subset_closure_stepOne_of_zero_mem h0B' hstep
  let Hfin : Finset G := Finset.univ.filter (· ∈ H)
  let D : Finset G := Hfin \ B'
  have hD_eq : D = D' := by
    ext z
    simp only [D, Hfin, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, hD']
    rfl
  rw [← hD_eq] at hD2
  let Kfin : Finset G := Finset.univ.filter (· ∈ K)
  have hKfin_card : Kfin.card = addOrderOf r := by
    rw [← Fintype.card_zmultiples, Fintype.card_subtype]
  rcases Finset.card_eq_one.mp hrR with ⟨x₀, hx₀⟩
  have hx₀B' : x₀ ∈ B' := (Finset.mem_sdiff.mp (hx₀.symm ▸ Finset.mem_singleton_self x₀)).1
  have hex_s_out : ∃ s ∈ Rset, s ∉ K := by
    by_contra! hall
    exact hK_lt.not_ge ((AddSubgroup.closure_le K).mpr hall)
  have hex_c_out : ∃ c ∈ B', c - x₀ ∉ K := by
    by_contra! hall
    rcases hex_s_out with ⟨s, hsR, hsK⟩
    have hdisj : Disjoint B' (B'.image (· + s)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz2 with ⟨w, hwB', rfl⟩
      exact hsK ((show s = (w + s - x₀) - (w - x₀) by abel) ▸
        K.sub_mem (hall (w + s) hz1) (hall w hwB'))
    have hsdiff : B' \ B'.image (· + s) = B' := Finset.sdiff_eq_self_of_disjoint hdisj
    have hcard1 : (B' \ B'.image (· + s)).card = 1 := hsR
    rw [hsdiff] at hcard1
    omega
  rcases hex_c_out with ⟨c, hcB', hcnot⟩
  have hcH : c ∈ H := hB'_sub_H c hcB'
  have hC_sub : Kfin.image (c + ·) ⊆ B' := by
    rcases coset_subset_or_disjoint_of_sdiff_eq_singleton hx₀ hcnot with hfull | hemp
    · exact hfull
    · exact absurd hcB' (hemp c (Finset.mem_image.mpr
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, K.zero_mem⟩, add_zero c⟩))
  obtain ⟨sc, hscR, hsc⟩ := hstep c hcB'
  have hscH : sc ∈ H := AddSubgroup.subset_closure hscR
  have hcoset_size : (Kfin.image ((c - sc) + ·) ∩ B').card = addOrderOf r - 1 := by
    have heq : Kfin.image ((c - sc) + ·) ∩ B' =
        ((Kfin.image (c + ·)).erase c).image (· + (-sc)) := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨⟨kz, hkz, rfl⟩, hzB'⟩
        refine ⟨c + kz, ⟨fun hcz ↦ ?_, kz, hkz, rfl⟩, by abel⟩
        have hkz0 : kz = 0 := add_left_cancel (hcz.trans (add_zero c).symm)
        have hsc_in : c ∈ B'.image (· + sc) :=
          Finset.mem_image.mpr ⟨c - sc + kz, hzB', by rw [hkz0]; abel⟩
        exact (Finset.mem_sdiff.mp (hsc ▸ Finset.mem_singleton_self c)).2 hsc_in
      · rintro ⟨u, ⟨huc, kz, hkz, rfl⟩, rfl⟩
        refine ⟨⟨kz, hkz, by abel⟩, ?_⟩
        have huB' : c + kz ∈ B' := hC_sub (Finset.mem_image.mpr ⟨kz, hkz, rfl⟩)
        have hu_im : c + kz ∈ B'.image (· + sc) := by
          by_contra hnot
          have hmem : c + kz ∈ B' \ B'.image (· + sc) := Finset.mem_sdiff.mpr ⟨huB', hnot⟩
          rw [hsc, Finset.mem_singleton] at hmem
          exact huc hmem
        rcases Finset.mem_image.mp hu_im with ⟨w, hwB', hwu⟩
        exact (show w = c + kz + -sc by rw [← hwu]; abel) ▸ hwB'
    rw [heq, Finset.card_image_of_injective _ (add_left_injective (-sc)),
      Finset.card_erase_of_mem (Finset.mem_image.mpr
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, K.zero_mem⟩, add_zero c⟩),
      Finset.card_image_of_injective _ (add_right_injective c), hKfin_card]
  have hx0_coset_eq : c - sc - x₀ ∈ K := by
    by_contra hnotK
    rcases coset_subset_or_disjoint_of_sdiff_eq_singleton hx₀ hnotK with hfull | hemp
    · rw [Finset.inter_eq_left.mpr hfull,
        Finset.card_image_of_injective _ (add_right_injective (c - sc)),
        hKfin_card] at hcoset_size
      omega
    · have hdisj : Kfin.image ((c - sc) + ·) ∩ B' = ∅ :=
        Finset.eq_empty_of_forall_notMem fun z hz ↦
          hemp z (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2
      rw [hdisj, Finset.card_empty] at hcoset_size
      omega
  have hx0_D_card : (Kfin.image (x₀ + ·) ∩ D).card = 1 := by
    have hx0_same : Kfin.image (x₀ + ·) = Kfin.image ((c - sc) + ·) := by
      ext z
      simp only [Finset.mem_image, Kfin, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨kz, hkz, h⟩ ↦ ⟨kz - (c - sc - x₀), K.sub_mem hkz hx0_coset_eq, by rw [← h]; abel⟩,
        fun ⟨kz, hkz, h⟩ ↦ ⟨kz + (c - sc - x₀), K.add_mem hkz hx0_coset_eq, by rw [← h]; abel⟩⟩
    have hsub_H : Kfin.image (x₀ + ·) ⊆ Hfin := fun z hz ↦ by
      rcases Finset.mem_image.mp hz with ⟨kz, hkz, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        H.add_mem (hB'_sub_H x₀ hx₀B') (hK_lt.le (Finset.mem_filter.mp hkz).2)⟩
    have hdisj : Disjoint (Kfin.image (x₀ + ·) ∩ B') (Kfin.image (x₀ + ·) ∩ D) :=
      Finset.disjoint_left.mpr fun z hz1 hz2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz2).2).2 (Finset.mem_inter.mp hz1).2
    have hunion : (Kfin.image (x₀ + ·) ∩ B') ∪ (Kfin.image (x₀ + ·) ∩ D) = Kfin.image (x₀ + ·) := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter, D, Finset.mem_sdiff]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hz ↦
        if hzB : z ∈ B' then Or.inl ⟨hz, hzB⟩ else Or.inr ⟨hz, hsub_H hz, hzB⟩⟩
    have hcard_sum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_image_of_injective _ (add_right_injective x₀), hKfin_card] at hcard_sum
    have hcardB : (Kfin.image (x₀ + ·) ∩ B').card = addOrderOf r - 1 := by
      rw [hx0_same, hcoset_size]
    omega
  let U_D : Finset G := D.filter fun z ↦ Kfin.image (z + ·) ⊆ D
  have hUD_ne : U_D.Nonempty := by
    have hlt : (Kfin.image (x₀ + ·) ∩ D).card < D.card := by omega
    obtain ⟨z, hzD, hznot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hzH : z ∈ H := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hzD).1).2
    have hz_notK : z - x₀ ∉ K := fun hmemK ↦ hznot (Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨z - x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmemK⟩, by abel⟩,
        hzD⟩)
    rcases coset_subset_or_disjoint_of_sdiff_eq_singleton hx₀ hz_notK with hfull | hemp
    · exact absurd (hfull z (Finset.mem_image.mpr
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, K.zero_mem⟩, add_zero z⟩))
        (Finset.mem_sdiff.mp hzD).2
    · refine ⟨z, Finset.mem_filter.mpr ⟨hzD, fun w hw ↦ ?_⟩⟩
      rcases Finset.mem_image.mp hw with ⟨kw, hkw, rfl⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        H.add_mem hzH (hK_lt.le (Finset.mem_filter.mp hkw).2)⟩, hemp _ hw⟩
  have hUD_inv_R : ∀ s ∈ Rset, s ∈ translateStabilizer U_D := by
    intro s hsR
    have hsH : s ∈ H := AddSubgroup.subset_closure hsR
    change U_D.image (· + s) = U_D
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨z, hzUD, rfl⟩
      have hzD : z ∈ D := (Finset.mem_filter.mp hzUD).1
      have hzC_sub : Kfin.image (z + ·) ⊆ D := (Finset.mem_filter.mp hzUD).2
      have hzsH : z + s ∈ H := H.add_mem (Finset.mem_filter.mp (Finset.mem_sdiff.mp hzD).1).2 hsH
      have hDsB : D.image (· + s) ∩ B' = B' \ B'.image (· + s) := by
        ext u
        simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_sdiff, D, Hfin,
          Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨a, ⟨_, haB⟩, hau⟩, huB⟩ ↦ ⟨huB, fun ⟨b, hbB, hbu⟩ ↦
            haB (add_right_cancel (hau.trans hbu.symm) ▸ hbB)⟩,
          fun ⟨huB, hnot⟩ ↦ ⟨⟨u - s, ⟨H.sub_mem (hB'_sub_H u huB) hsH, fun husB ↦
            hnot ⟨u - s, husB, sub_add_cancel u s⟩⟩, sub_add_cancel u s⟩, huB⟩⟩
      have hcoset_B_le : (Kfin.image ((z + s) + ·) ∩ B').card ≤ 1 := by
        have hsub : Kfin.image ((z + s) + ·) ∩ B' ⊆ D.image (· + s) ∩ B' := fun u hu ↦ by
          rw [Finset.mem_inter] at hu ⊢
          rcases Finset.mem_image.mp hu.1 with ⟨ku, hku, rfl⟩
          exact ⟨Finset.mem_image.mpr ⟨z + ku,
            hzC_sub (Finset.mem_image.mpr ⟨ku, hku, rfl⟩), by abel⟩, hu.2⟩
        calc (Kfin.image ((z + s) + ·) ∩ B').card
            ≤ (D.image (· + s) ∩ B').card := Finset.card_le_card hsub
          _ = 1 := by rw [hDsB]; exact hsR
      have hcoset_sub_H : Kfin.image ((z + s) + ·) ⊆ Hfin := fun u hu ↦ by
        rcases Finset.mem_image.mp hu with ⟨ku, hku, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          H.add_mem hzsH (hK_lt.le (Finset.mem_filter.mp hku).2)⟩
      have hcoset_D_ge : addOrderOf r - 1 ≤ (Kfin.image ((z + s) + ·) ∩ D).card := by
        have hdisj : Disjoint (Kfin.image ((z + s) + ·) ∩ B') (Kfin.image ((z + s) + ·) ∩ D) :=
          Finset.disjoint_left.mpr fun u hu1 hu2 ↦
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu2).2).2 (Finset.mem_inter.mp hu1).2
        have hunion : (Kfin.image ((z + s) + ·) ∩ B') ∪ (Kfin.image ((z + s) + ·) ∩ D) =
            Kfin.image ((z + s) + ·) := by
          ext u
          simp only [Finset.mem_union, Finset.mem_inter, D, Finset.mem_sdiff]
          exact ⟨fun h ↦ h.elim And.left And.left, fun hu ↦
            if huB : u ∈ B' then Or.inl ⟨hu, huB⟩ else Or.inr ⟨hu, hcoset_sub_H hu, huB⟩⟩
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_image_of_injective _ (add_right_injective (z + s)),
          hKfin_card] at hsum
        omega
      have hzs_notK : z + s - x₀ ∉ K := fun hmemK ↦ by
        have hsame : Kfin.image ((z + s) + ·) = Kfin.image (x₀ + ·) := by
          ext u
          simp only [Finset.mem_image, Kfin, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨ku, hku, h⟩ ↦ ⟨ku + (z + s - x₀), K.add_mem hku hmemK, by rw [← h]; abel⟩,
            fun ⟨ku, hku, h⟩ ↦ ⟨ku - (z + s - x₀), K.sub_mem hku hmemK, by rw [← h]; abel⟩⟩
        rw [hsame, hx0_D_card] at hcoset_D_ge
        omega
      rcases coset_subset_or_disjoint_of_sdiff_eq_singleton hx₀ hzs_notK with hfull | hemp
      · have h0 : Kfin.image ((z + s) + ·) ∩ D = ∅ :=
          Finset.eq_empty_of_forall_notMem fun u hu ↦
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).2).2
              (hfull u (Finset.mem_inter.mp hu).1)
        rw [h0, Finset.card_empty] at hcoset_D_ge
        omega
      · have hsubD : Kfin.image ((z + s) + ·) ⊆ D := fun u hu ↦
          Finset.mem_sdiff.mpr ⟨hcoset_sub_H hu, hemp u hu⟩
        exact Finset.mem_filter.mpr ⟨hsubD (Finset.mem_image.mpr
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, K.zero_mem⟩, add_zero _⟩), hsubD⟩
    · rw [Finset.card_image_of_injective _ (add_left_injective s)]
  have hH_le_stab : H ≤ translateStabilizer U_D :=
    (AddSubgroup.closure_le (translateStabilizer U_D)).mpr hUD_inv_R
  obtain ⟨u₀, hu₀⟩ := hUD_ne
  have hu₀H : u₀ ∈ H :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu₀).1).1).2
  have hneg_u0 : U_D.image (· + (-u₀)) = U_D := hH_le_stab (H.neg_mem hu₀H)
  have h0UD : (0 : G) ∈ U_D := by
    have hmem : u₀ + (-u₀) ∈ U_D.image (· + (-u₀)) := Finset.mem_image_of_mem _ hu₀
    rwa [hneg_u0, add_neg_cancel] at hmem
  exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h0UD).1).2 h0B'

private lemma eq_of_addOrderOf_eq_two_cyclic {G : Type*} [AddCommGroup G] [Finite G]
    [IsAddCyclic G] {x y : G} (hx : addOrderOf x = 2) (hy : addOrderOf y = 2) : x = y := by
  obtain ⟨a, ha⟩ := IsAddCyclic.exists_generator (α := G)
  let N := addOrderOf a
  have hN_pos : 0 < N := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite a)
  have hrep : ∀ z : G, addOrderOf z = 2 → z = (N / 2) • a := fun z hz2 ↦ by
    rcases ha z with ⟨n, hn⟩
    dsimp only at hn
    let j : ℕ := (n % (N : ℤ)).toNat
    have hj_lt : j < N := by
      have hlt := Int.emod_lt_of_pos n (by positivity : (0 : ℤ) < N)
      have hnn := Int.emod_nonneg n (by positivity : (N : ℤ) ≠ 0)
      omega
    have hz_eq : z = j • a := by rw [← hn, ← zsmul_mod_addOrderOf_eq a n]
    have h2z : (2 * j) • a = 0 := by
      calc (2 * j) • a = 2 • (j • a) := mul_nsmul' a 2 j
        _ = addOrderOf z • z := by rw [← hz_eq, hz2]
        _ = 0 := addOrderOf_nsmul_eq_zero z
    rcases addOrderOf_dvd_of_nsmul_eq_zero h2z with ⟨q, hq⟩
    have hj0 : j ≠ 0 := fun hjz ↦ by
      rw [hz_eq, hjz, zero_smul, addOrderOf_zero] at hz2; omega
    have hq1 : q = 1 := by
      have hq_pos : 0 < q := by
        by_contra h0; rw [show q = 0 by omega, mul_zero] at hq; omega
      have hq_lt : q < 2 := by
        by_contra h2
        nlinarith [show 2 ≤ q by omega]
      omega
    rw [hq1, mul_one] at hq
    rw [hz_eq, show j = N / 2 by omega]
  rw [hrep x hx, hrep y hy]

private lemma eq_image_range_nsmul_of_sdiff_singleton {G : Type*} [AddCommGroup G]
    [Finite G] [DecidableEq G] {B' : Finset G} {r x₀ : G}
    (hx₀ : B' \ B'.image (· + r) = {x₀})
    (hB'_sub : ∀ u ∈ B', u ∈ AddSubgroup.zmultiples r)
    (hk_gt : B'.card < addOrderOf r) :
    B' = (Finset.range B'.card).image (fun j ↦ x₀ + j • r) := by
  let _ : Fintype G := Fintype.ofFinite G
  have hx₀B' : x₀ ∈ B' := (Finset.mem_sdiff.mp (hx₀.symm ▸ Finset.mem_singleton_self x₀)).1
  let Hfin : Finset G := Finset.univ.filter (· ∈ AddSubgroup.zmultiples r)
  have hHfin_card : Hfin.card = addOrderOf r := by
    rw [← Fintype.card_zmultiples, Fintype.card_subtype]
  have hB'_interval : ∀ j < B'.card, x₀ + j • r ∈ B' := by
    intro j hj
    by_contra hnot
    classical
    have hex : ∃ m ≤ j, x₀ + m • r ∉ B' := ⟨j, le_rfl, hnot⟩
    let m := Nat.find hex
    have hm_spec := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra hm0
      have hnot0 : x₀ + m • r ∉ B' := hm_spec.2
      rw [show m = 0 by omega, zero_smul, add_zero] at hnot0
      exact hnot0 hx₀B'
    let C : Finset G := (Finset.range m).image (fun t ↦ x₀ + t • r)
    have hC_lt : C.card < B'.card :=
      (Finset.card_image_le.trans_eq (Finset.card_range m)).trans_lt (by omega)
    have hrest_ne : (B' \ C).Nonempty := Finset.nonempty_of_ne_empty fun hemp ↦ by
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
    have hrest_inv : (B' \ C).image (· + r) = B' \ C := by
      rw [← sdiff_translate_eq_empty_iff]
      apply Finset.eq_empty_of_forall_notMem
      intro z hz
      rw [Finset.mem_sdiff, Finset.mem_sdiff] at hz
      have hz_ne_x0 : z ≠ x₀ := fun hzx ↦ hz.1.2 (hzx ▸ Finset.mem_image.mpr
        ⟨0, Finset.mem_range.mpr hm_pos, by simp⟩)
      have hz_in_im : z ∈ B'.image (· + r) := by
        by_contra hnotim
        have hmem : z ∈ B' \ B'.image (· + r) := Finset.mem_sdiff.mpr ⟨hz.1.1, hnotim⟩
        rw [hx₀, Finset.mem_singleton] at hmem
        exact hz_ne_x0 hmem
      rcases Finset.mem_image.mp hz_in_im with ⟨u, huB', huz⟩
      apply hz.2
      refine Finset.mem_image.mpr ⟨u, Finset.mem_sdiff.mpr ⟨huB', fun huC ↦ ?_⟩, huz⟩
      rcases Finset.mem_image.mp huC with ⟨t, ht, hut⟩
      rw [Finset.mem_range] at ht
      have hz_eq : z = x₀ + (t + 1) • r := by
        rw [← huz, ← hut, add_nsmul, one_nsmul, add_assoc]
      by_cases htm : t + 1 < m
      · exact hz.1.2 (Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr htm, hz_eq.symm⟩)
      · rw [show t + 1 = m by omega] at hz_eq
        exact hm_spec.2 (hz_eq ▸ hz.1.1)
    obtain ⟨u₀, hu₀⟩ := hrest_ne
    have hall_H : Hfin ⊆ B' \ C := fun z hz ↦ by
      have hzH : z ∈ AddSubgroup.zmultiples r := (Finset.mem_filter.mp hz).2
      have hu₀H : u₀ ∈ AddSubgroup.zmultiples r := hB'_sub u₀ (Finset.mem_sdiff.mp hu₀).1
      rcases AddSubgroup.mem_zmultiples_iff.mp (AddSubgroup.sub_mem _ hzH hu₀H) with ⟨n, hn⟩
      let t : ℕ := (n % (addOrderOf r : ℤ)).toNat
      have hz_eq : z = u₀ + t • r := by rw [zsmul_mod_addOrderOf_eq r n, hn, add_sub_cancel]
      rw [hz_eq]
      exact translate_image_eq_nsmul_mem (B' \ C) r hrest_inv t u₀ hu₀
    have hle := Finset.card_le_card (hall_H.trans Finset.sdiff_subset)
    omega
  refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
  · rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
    exact hB'_interval j (Finset.mem_range.mp hj)
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have hmod : j₁ % addOrderOf r = j₂ % addOrderOf r :=
      nsmul_eq_nsmul_iff_modEq.mp (add_left_cancel heq)
    rwa [Nat.mod_eq_of_lt (hj₁.trans hk_gt), Nat.mod_eq_of_lt (hj₂.trans hk_gt)] at hmod

private lemma card_le_two_of_zmultiples_stepOne {G : Type*} [AddCommGroup G]
    [Finite G] [DecidableEq G] {B' : Finset G} (hB3 : 3 ≤ B'.card)
    (hstep : ∀ x ∈ B', ∃ s : G,
      (B' \ B'.image (· + s)).card = 1 ∧ B' \ B'.image (· + s) = {x})
    {r : G} (hrR : (B' \ B'.image (· + r)).card = 1)
    (hB'_sub : ∀ x ∈ B', x ∈ AddSubgroup.zmultiples r)
    (hR_sub_z : ∀ s : G, (B' \ B'.image (· + s)).card = 1 → s ∈ AddSubgroup.zmultiples r)
    (hk_ge : B'.card + 2 ≤ addOrderOf r) : B'.card ≤ 2 := by
  rcases Finset.card_eq_one.mp hrR with ⟨x₀, hx₀⟩
  let k := addOrderOf r
  let w := B'.card
  have hB'_eq_int : B' = (Finset.range w).image (fun j ↦ x₀ + j • r) :=
    eq_image_range_nsmul_of_sdiff_singleton hx₀ hB'_sub (by omega)
  have hB'_interval : ∀ j < w, x₀ + j • r ∈ B' := fun j hj ↦ by
    rw [hB'_eq_int]; exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
  have hR_pair : ∀ s : G, (B' \ B'.image (· + s)).card = 1 → s = r ∨ s = -r := by
    intro s hsR
    rcases AddSubgroup.mem_zmultiples_iff.mp (hR_sub_z s hsR) with ⟨n, hn⟩
    have hkpos : 0 < k := by omega
    let j : ℕ := (n % (k : ℤ)).toNat
    have hj_lt : j < k := by
      have h1 : n % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos n (by positivity)
      have h2 : 0 ≤ n % (k : ℤ) := Int.emod_nonneg n (by positivity)
      omega
    have hs_eq : s = j • r := by rw [← hn, ← zsmul_mod_addOrderOf_eq r n]
    have hj0 : j ≠ 0 := fun hjz ↦ by
      rw [hs_eq, hjz, zero_smul] at hsR; simp at hsR
    by_cases hj1 : j = 1
    · exact Or.inl (by simpa [hj1] using hs_eq)
    · by_cases hjk : j = k - 1
      · refine Or.inr ?_
        rw [hs_eq, hjk]
        apply eq_neg_of_add_eq_zero_left
        rw [← succ_nsmul, Nat.sub_add_cancel hkpos, addOrderOf_nsmul_eq_zero]
      · exfalso
        have hnotB : ∀ t : ℕ, w ≤ t → t < k → x₀ + t • r ∉ B' := by
          intro t hwt htk hmem
          rw [hB'_eq_int] at hmem
          rcases Finset.mem_image.mp hmem with ⟨u, hu, heq⟩
          rw [Finset.mem_range] at hu
          have hmod : u % k = t % k := nsmul_eq_nsmul_iff_modEq.mp (add_left_cancel heq)
          rw [Nat.mod_eq_of_lt (hu.trans (by omega)), Nat.mod_eq_of_lt htk] at hmod
          omega
        have htwo : ∀ a₁ a₂ : ℕ, a₁ < w → a₂ < w → a₁ ≠ a₂ →
            w ≤ a₁ + j → a₁ + j < k → w ≤ a₂ + j → a₂ + j < k → False := by
          intro a₁ a₂ ha₁ ha₂ hne h1w h1k h2w h2k
          let z₁ := x₀ + (a₁ + j) • r
          let z₂ := x₀ + (a₂ + j) • r
          have hz₁_mem : z₁ ∈ B'.image (· + s) \ B' := Finset.mem_sdiff.mpr
            ⟨Finset.mem_image.mpr ⟨x₀ + a₁ • r, hB'_interval a₁ ha₁,
              by rw [hs_eq, add_assoc, ← add_nsmul]⟩, hnotB (a₁ + j) h1w h1k⟩
          have hz₂_mem : z₂ ∈ B'.image (· + s) \ B' := Finset.mem_sdiff.mpr
            ⟨Finset.mem_image.mpr ⟨x₀ + a₂ • r, hB'_interval a₂ ha₂,
              by rw [hs_eq, add_assoc, ← add_nsmul]⟩, hnotB (a₂ + j) h2w h2k⟩
          have hzne : z₁ ≠ z₂ := fun heq ↦ by
            have hmod : (a₁ + j) % k = (a₂ + j) % k :=
              nsmul_eq_nsmul_iff_modEq.mp (add_left_cancel heq)
            rw [Nat.mod_eq_of_lt h1k, Nat.mod_eq_of_lt h2k] at hmod
            omega
          have hsub : ({z₁, z₂} : Finset G) ⊆ B'.image (· + s) \ B' := fun u hu ↦ by
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact hz₁_mem
            · exact Finset.mem_singleton.mp hu' ▸ hz₂_mem
          have hle2 : 2 ≤ (B'.image (· + s) \ B').card :=
            (Finset.card_pair hzne).symm.trans_le (Finset.card_le_card hsub)
          rw [card_sdiff_translate_eq_symm, hsR] at hle2
          omega
        by_cases hjw : j ≤ w
        · exact htwo (w - j) (w - j + 1) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)
        · exact htwo 0 1 (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)
  have hsub : B' ⊆ (({r, -r} : Finset G).biUnion fun s ↦ B' \ B'.image (· + s)) := by
    intro x hx
    obtain ⟨s, hsR, hs_eq⟩ := hstep x hx
    refine Finset.mem_biUnion.mpr ⟨s, ?_, hs_eq ▸ Finset.mem_singleton_self x⟩
    rcases hR_pair s hsR with rfl | rfl <;> simp
  have hneg : (B' \ B'.image (· + -r)).card = (B' \ B'.image (· + r)).card := by
    have him : B' \ B'.image (· + -r) = (B'.image (· + r) \ B').image (· + -r) := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_image]
      exact ⟨fun ⟨hz, hnot⟩ ↦ ⟨z + r, ⟨⟨z, hz, rfl⟩,
          fun hzr ↦ hnot ⟨z + r, hzr, by abel⟩⟩, by abel⟩,
        fun ⟨_, ⟨⟨u, hu, rfl⟩, hur⟩, hzu⟩ ↦ by
          have hzu' : u = z := by rw [← hzu]; abel
          subst hzu'
          exact ⟨hu, fun ⟨v, hv, hvu⟩ ↦ hur ((show v = u + r by rw [← hvu]; abel) ▸ hv)⟩⟩
    rw [him, Finset.card_image_of_injective _ (add_left_injective (-r)),
      card_sdiff_translate_eq_symm]
  calc B'.card
      ≤ (({r, -r} : Finset G).biUnion fun s ↦ B' \ B'.image (· + s)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ s ∈ ({r, -r} : Finset G), (B' \ B'.image (· + s)).card := Finset.card_biUnion_le
    _ ≤ ∑ s ∈ ({r, -r} : Finset G), 1 := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact le_of_eq hrR
        · rw [Finset.mem_singleton.mp hs', hneg, hrR]
    _ = ({r, -r} : Finset G).card := by simp
    _ ≤ 2 := Finset.card_le_two

/-- Subgroup-minus-one rigidity in finite cyclic abelian groups: if a subset $B \subseteq G$ has
$|B| \ge 3$, trivial translation stabilizer ($B + r = B \implies r = 0$), and for every $x \in B$
there exists $r \ne 0$ such that $B \setminus \{x\} \subseteq B + r$, then there exist a subgroup
$H \le G$ and elements $g \in G$, $y \in H$ such that $B = (g + H) \setminus \{g + y\}$. -/
theorem exists_addSubgroup_sdiff_singleton_of_stepOne {G : Type*} [AddCommGroup G] [Finite G]
    [DecidableEq G] [IsAddCyclic G] {B : Finset G} (hB3 : 3 ≤ B.card)
    (hstab : ∀ r : G, B.image (· + r) = B → r = 0)
    (hstep : ∀ x ∈ B, ∃ r : G, r ≠ 0 ∧ B.erase x ⊆ B.image (· + r)) :
    ∃ (H : AddSubgroup G) (g y : G),
      y ∈ H ∧ ∀ z : G, z ∈ B ↔ z - g ∈ H ∧ z ≠ g + y := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hstep_exact : ∀ x ∈ B, ∃ r : G, B \ B.image (· + r) = {x} := by
    intro x hx
    obtain ⟨r, hr0, hsub⟩ := hstep x hx
    have hne : B \ B.image (· + r) ≠ ∅ := fun hemp ↦
      hr0 (hstab r ((sdiff_translate_eq_empty_iff B r).mp hemp))
    have hsub_sing : B \ B.image (· + r) ⊆ {x} := fun z hz ↦ by
      rw [Finset.mem_sdiff] at hz
      rw [Finset.mem_singleton]
      by_contra hzx
      exact hz.2 (hsub (Finset.mem_erase.mpr ⟨hzx, hz.1⟩))
    obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    refine ⟨r, Finset.Subset.antisymm hsub_sing ?_⟩
    rw [Finset.singleton_subset_iff]
    exact Finset.mem_singleton.mp (hsub_sing hz) ▸ hz
  obtain ⟨g, hgB⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  let B' : Finset G := B.image (· + (-g))
  have hB'_card : B'.card = B.card := Finset.card_image_of_injective B (add_left_injective (-g))
  have h0B' : (0 : G) ∈ B' := Finset.mem_image.mpr ⟨g, hgB, add_neg_cancel g⟩
  have hB'_sdiff : ∀ r : G,
      (B' \ B'.image (· + r)) = (B \ B.image (· + r)).image (· + (-g)) := fun r ↦ by
    ext z
    simp only [B', Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hnot⟩
      exact ⟨a, ⟨ha, fun ⟨b, hb, hba⟩ ↦ hnot ⟨b + -g, ⟨b, hb, rfl⟩, by rw [← hba]; abel⟩⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hnot⟩, rfl⟩
      refine ⟨⟨a, ha, rfl⟩, fun ⟨_, ⟨b, hb, rfl⟩, hba⟩ ↦ hnot ⟨b, hb, ?_⟩⟩
      exact add_right_cancel (by simpa [add_assoc, add_comm (-g) r] using hba : b + r + -g = a + -g)
  let Rset : Set G := { r : G | (B' \ B'.image (· + r)).card = 1 }
  let H : AddSubgroup G := AddSubgroup.closure Rset
  have hB'_step : ∀ x ∈ B', ∃ r : G, r ∈ Rset ∧ B' \ B'.image (· + r) = {x} := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    obtain ⟨r, hr⟩ := hstep_exact a ha
    have hs : B' \ B'.image (· + r) = {a + -g} := by rw [hB'_sdiff, hr, Finset.image_singleton]
    exact ⟨r, by change (B' \ B'.image (· + r)).card = 1; rw [hs, Finset.card_singleton], hs⟩
  have hB'_sub_H : ∀ x ∈ B', x ∈ H := subset_closure_stepOne_of_zero_mem h0B' hB'_step
  let Hfin : Finset G := Finset.univ.filter (· ∈ H)
  have hB'_sub_Hfin : B' ⊆ Hfin :=
    fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hB'_sub_H x hx⟩
  let D : Finset G := Hfin \ B'
  have hD_pos : 1 ≤ D.card := by
    by_contra h0
    rw [Nat.not_le, Nat.lt_one_iff] at h0
    have hB'_eq_H : B' = Hfin := Finset.Subset.antisymm hB'_sub_Hfin
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0))
    obtain ⟨r₀, hr₀R, _⟩ := hB'_step 0 h0B'
    have hr₀H : r₀ ∈ H := AddSubgroup.subset_closure hr₀R
    have hinv : B'.image (· + r₀) = B' := by
      rw [hB'_eq_H]
      ext z
      simp only [Hfin, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨w, hw, hwr⟩ ↦ hwr ▸ H.add_mem hw hr₀H,
        fun hz ↦ ⟨z - r₀, H.sub_mem hz hr₀H, sub_add_cancel z r₀⟩⟩
    have hcard0 : (B' \ B'.image (· + r₀)).card = 0 := by
      rw [hinv, Finset.sdiff_self, Finset.card_empty]
    have hcard1 : (B' \ B'.image (· + r₀)).card = 1 := hr₀R
    omega
  have hD_card_one : D.card = 1 := by
    by_contra hD_ne1
    have hD_ge2 : 2 ≤ D.card := by omega
    have hcyc : ∃ r ∈ Rset, AddSubgroup.zmultiples r = H := by
      by_contra hno_gen
      push Not at hno_gen
      have hord2 : ∀ r ∈ Rset, addOrderOf r = 2 := by
        intro r hrR
        have hr0 : r ≠ 0 := by
          rintro rfl; have h1 : (B' \ B'.image (· + 0)).card = 1 := hrR; simp at h1
        have hr_pos : 0 < addOrderOf r := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite r)
        have hr_ne1 : addOrderOf r ≠ 1 := fun h1 ↦ hr0 (AddMonoid.addOrderOf_eq_one_iff.mp h1)
        by_contra hr_ne2
        exact not_exists_sdiff_card_one_addOrderOf_ge_three (hB'_card.symm ▸ hB3) h0B' hB'_step
          (fun z ↦ by simp [D, Hfin, H, Rset]) hD_ge2 hrR (by omega)
          (lt_of_le_of_ne
            (AddSubgroup.zmultiples_le.mpr (AddSubgroup.subset_closure hrR)) (hno_gen r hrR))
      obtain ⟨r₀, hr₀R, _⟩ := hB'_step 0 h0B'
      have hH_eq : H = AddSubgroup.zmultiples r₀ := le_antisymm
        ((AddSubgroup.closure_le _).mpr fun r hrR ↦ by
          rw [eq_of_addOrderOf_eq_two_cyclic (hord2 r hrR) (hord2 r₀ hr₀R)]
          exact AddSubgroup.mem_zmultiples r₀)
        (AddSubgroup.zmultiples_le.mpr (AddSubgroup.subset_closure hr₀R))
      exact hno_gen r₀ hr₀R hH_eq.symm
    rcases hcyc with ⟨r, hrR, hrH⟩
    have hk_eq : addOrderOf r = Hfin.card := by
      have h1 : Nat.card (AddSubgroup.zmultiples r) = addOrderOf r := Nat.card_zmultiples r
      have h2 : Nat.card H = Hfin.card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [← h1, hrH, h2]
    have hcard_union : D.card + B'.card = Hfin.card :=
      Finset.card_sdiff_add_card_eq_card hB'_sub_Hfin
    have hle2 : B'.card ≤ 2 := card_le_two_of_zmultiples_stepOne (hB'_card.symm ▸ hB3) hB'_step
      hrR (fun x hx ↦ hrH ▸ hB'_sub_H x hx)
      (fun s hsR ↦ hrH ▸ AddSubgroup.subset_closure hsR) (by omega)
    omega
  rcases Finset.card_eq_one.mp hD_card_one with ⟨y, hy⟩
  have hyD : y ∈ D := hy.symm ▸ Finset.mem_singleton_self y
  have hyH : y ∈ H := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hyD).1).2
  refine ⟨H, g, y, hyH, fun z ↦ ?_⟩
  have hzB : z ∈ B ↔ z + (-g) ∈ B' := by
    simp only [B', Finset.mem_image]
    exact ⟨fun hz ↦ ⟨z, hz, rfl⟩, fun ⟨a, ha, h⟩ ↦ add_right_cancel h ▸ ha⟩
  rw [hzB, sub_eq_add_neg]
  constructor
  · intro hzB'
    refine ⟨hB'_sub_H (z + -g) hzB', fun hzy ↦ ?_⟩
    exact (Finset.mem_sdiff.mp hyD).2 ((show z + -g = y by rw [hzy]; abel) ▸ hzB')
  · rintro ⟨hzH, hzne⟩
    by_contra hnot
    have hmem : z + -g ∈ D :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzH⟩, hnot⟩
    rw [hy, Finset.mem_singleton] at hmem
    exact hzne (by rw [← hmem]; abel)

/-- Converse of subgroup-minus-one rigidity: in any additive commutative group $G$, any nonempty
finite subset $B = (g + H) \setminus \{g + y\}$ with $y \in H$ has trivial translation stabilizer
and satisfies the single-deletion translation property. -/
theorem stab_and_stepOne_of_addSubgroup_sdiff_singleton {G : Type*} [AddCommGroup G]
    [DecidableEq G] {H : AddSubgroup G} {g y : G} (hy : y ∈ H) {B : Finset G}
    (hB_ne : B.Nonempty) (hB : ∀ z : G, z ∈ B ↔ z - g ∈ H ∧ z ≠ g + y) :
    (∀ r : G, B.image (· + r) = B → r = 0) ∧
      (∀ x ∈ B, ∃ r : G, r ≠ 0 ∧ B.erase x ⊆ B.image (· + r)) := by
  refine ⟨fun r hr ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨z₀, hz₀⟩ := hB_ne
    have hz₀r : z₀ + r ∈ B := hr ▸ Finset.mem_image_of_mem (· + r) hz₀
    have hrH : r ∈ H := by
      have h1 : z₀ + r - g ∈ H := ((hB _).mp hz₀r).1
      have h2 : z₀ - g ∈ H := ((hB _).mp hz₀).1
      exact (show r = (z₀ + r - g) - (z₀ - g) by abel) ▸ H.sub_mem h1 h2
    by_contra hr0
    have hw : g + y + r ∈ B := by
      rw [hB]
      refine ⟨(show g + y + r - g = y + r by abel) ▸ H.add_mem hy hrH, ?_⟩
      intro heq
      exact hr0 (add_left_cancel (heq.trans (add_zero (g + y)).symm))
    rcases Finset.mem_image.mp (hr.symm ▸ hw) with ⟨u, huB, hur⟩
    exact ((hB u).mp huB).2 (add_right_cancel hur)
  · have hxH : x - g ∈ H := ((hB x).mp hx).1
    have hxne : x ≠ g + y := ((hB x).mp hx).2
    refine ⟨x - (g + y), sub_ne_zero.mpr hxne, fun z hz ↦ ?_⟩
    have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
    have hzB : z ∈ B := Finset.mem_of_mem_erase hz
    refine Finset.mem_image.mpr ⟨z - (x - (g + y)), ?_, sub_add_cancel z _⟩
    rw [hB]
    refine ⟨?_, fun heq ↦ hzx ?_⟩
    · have : z - (x - (g + y)) - g = (z - g) - ((x - g) - y) := by abel
      rw [this]
      exact H.sub_mem ((hB z).mp hzB).1 (H.sub_mem hxH hy)
    · have h1 : z = (g + y) + (x - (g + y)) := eq_add_of_sub_eq heq
      rw [h1]; abel

/-- Sharpness of $|B| \ge 3$ in `BooleanFunction.exists_addSubgroup_sdiff_singleton_of_stepOne`:
in $\mathbb{Z}/5\mathbb{Z}$, the two-element subset $B = \{0, 2\}$ has trivial translation
stabilizer and satisfies the single-deletion translation property, yet is not a punctured coset
$(g + H) \setminus \{g + y\}$ of any subgroup $H \le \mathbb{Z}/5\mathbb{Z}$. -/
theorem exists_card_two_stepOne_not_addSubgroup_sdiff_singleton :
    ∃ B : Finset (ZMod 5),
      B.card = 2 ∧
      (∀ r : ZMod 5, B.image (· + r) = B → r = 0) ∧
      (∀ x ∈ B, ∃ r : ZMod 5, r ≠ 0 ∧ B.erase x ⊆ B.image (· + r)) ∧
      ¬ ∃ (H : AddSubgroup (ZMod 5)) (g y : ZMod 5),
          y ∈ H ∧ ∀ z : ZMod 5, z ∈ B ↔ z - g ∈ H ∧ z ≠ g + y := by
  refine ⟨({0, 2} : Finset (ZMod 5)), by decide, by decide, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact ⟨2, by decide, by decide⟩
    · rw [Finset.mem_singleton.mp hx2]
      exact ⟨3, by decide, by decide⟩
  · rintro ⟨H, g, y, hyH, hB⟩
    classical
    let Hfin : Finset (ZMod 5) := Finset.univ.filter (· ∈ H)
    have hB_eq : ({0, 2} : Finset (ZMod 5)) = (Hfin.image (g + ·)).erase (g + y) := by
      ext z
      simp only [hB, Finset.mem_erase, Finset.mem_image, Hfin, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨hzH, hzne⟩ ↦ ⟨hzne, z - g, hzH, by abel⟩,
        fun ⟨hzne, u, huH, hgu⟩ ↦ ⟨(show z - g = u by rw [← hgu]; abel) ▸ huH, hzne⟩⟩
    have hgy_mem : g + y ∈ Hfin.image (g + ·) :=
      Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyH⟩, rfl⟩
    have hcard_erase := Finset.card_erase_of_mem hgy_mem
    rw [← hB_eq, Finset.card_image_of_injective _ (add_right_injective g)] at hcard_erase
    have hB_card : ({0, 2} : Finset (ZMod 5)).card = 2 := by decide
    have hHfin_pos : 1 ≤ Hfin.card :=
      Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyH⟩⟩
    have hHfin_card : Hfin.card = 3 := by omega
    have h0_mem : (0 : ZMod 5) ∈ Hfin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.zero_mem⟩
    have hex_ne : (Hfin.erase 0).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem h0_mem, hHfin_card]; decide)
    obtain ⟨u, hu⟩ := hex_ne
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    have huH : u ∈ H := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).2
    have hgen : ∀ v : ZMod 5, v ≠ 0 → ∀ z : ZMod 5, ∃ k : Fin 5, k.1 • v = z := by decide
    have hall : Hfin = Finset.univ := by
      ext z
      simp only [Hfin, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      obtain ⟨k, rfl⟩ := hgen u hu0 z
      exact H.nsmul_mem huH k.1
    rw [hall, Finset.card_univ, ZMod.card] at hHfin_card
    omega

end SubgroupMinusOne

end BooleanFunction
