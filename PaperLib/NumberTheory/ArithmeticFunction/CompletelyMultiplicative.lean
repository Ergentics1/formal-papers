module

public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import TauCeti.NumberTheory.ArithmeticFunction.Additive
public import TauCeti.NumberTheory.ArithmeticFunction.Independence

import all TauCeti.NumberTheory.ArithmeticFunction.Independence

/-!
# Completely Multiplicative and Additive Arithmetic Functions, Twist Endomorphisms, and Inverses

This module develops completely multiplicative, additive (using `ArithmeticFunction.IsAdditive`
from `TauCeti`), and completely additive arithmetic functions on `ArithmeticFunction R`, pointwise
twist endomorphisms of the Dirichlet convolution algebra, the subgroup of multiplicative units,
Apostol's five-way characterization of complete multiplicativity via the Möbius twist inverse,
linear independence of completely multiplicative families over domains without zero divisors, and
generalized von Mangoldt weights.

## Main declarations

* `ArithmeticFunction.IsCompletelyMultiplicative`, `ArithmeticFunction.isAdditive_iff`,
  `ArithmeticFunction.IsCompletelyAdditive`, `ArithmeticFunction.eq_zero_of_forall_map_mul_add`,
  `ArithmeticFunction.completelyMultiplicativeEquivMonoidWithZeroHom`.
* `ArithmeticFunction.IsMultiplicative.isCompletelyMultiplicative_iff_prime_pow`,
  `ArithmeticFunction.isCompletelyMultiplicative_one`,
  `ArithmeticFunction.isCompletelyMultiplicative_zeta`,
  `ArithmeticFunction.isCompletelyMultiplicative_id`,
  `ArithmeticFunction.isCompletelyMultiplicative_pow`,
  `ArithmeticFunction.isCompletelyMultiplicative_liouville`,
  `DirichletCharacter.isCompletelyMultiplicative_toArithmeticFunction`,
  `ArithmeticFunction.not_isCompletelyMultiplicative_moebius`,
  `ArithmeticFunction.not_isCompletelyMultiplicative_moebius_int`.
* `ArithmeticFunction.IsAdditive.sum_primeFactors`,
  `ArithmeticFunction.IsCompletelyAdditive.sum_primeFactors`,
  `ArithmeticFunction.IsAdditive.eq_iff_eq_on_prime_powers`,
  `ArithmeticFunction.IsCompletelyAdditive.eq_iff_eq_on_primes`,
  `ArithmeticFunction.isAdditive_cardDistinctFactors`,
  `ArithmeticFunction.not_isCompletelyAdditive_cardDistinctFactors`,
  `ArithmeticFunction.isCompletelyAdditive_cardFactors`,
  `ArithmeticFunction.isCompletelyAdditive_log`.
* `ArithmeticFunction.single`, `ArithmeticFunction.single_mul`,
  `ArithmeticFunction.single_mul_single`,
  `ArithmeticFunction.IsCompletelyMultiplicative.pmulRingHom`,
  `ArithmeticFunction.IsCompletelyMultiplicative.pmulAlgHom`,
  `ArithmeticFunction.isCompletelyMultiplicative_of_pmul_mul`,
  `ArithmeticFunction.isCompletelyMultiplicative_iff_pmul_mul`.
* `ArithmeticFunction.IsMultiplicative.of_mul_eq_one`,
  `ArithmeticFunction.IsMultiplicative.isUnit`,
  `ArithmeticFunction.IsMultiplicative.dirichletInverse`,
  `ArithmeticFunction.IsMultiplicative.toUnit`, `ArithmeticFunction.multiplicativeSubgroup`,
  `ArithmeticFunction.IsCompletelyMultiplicative.mul_moebius_pmul`,
  `ArithmeticFunction.IsMultiplicative.isCompletelyMultiplicative_tfae`,
  `ArithmeticFunction.IsCompletelyMultiplicative.mul_right_moebius_pmul_cancel`,
  `ArithmeticFunction.IsCompletelyMultiplicative.hasPrimePowerRec_zero`,
  `ArithmeticFunction.IsCompletelyMultiplicative.linearIndependent`.
* `ArithmeticFunction.additiveVonMangoldt`,
  `ArithmeticFunction.IsCompletelyAdditive.additiveVonMangoldt_mul_zeta`,
  `ArithmeticFunction.IsCompletelyAdditive.mul_moebius_eq_additiveVonMangoldt`,
  `ArithmeticFunction.additiveVonMangoldt_log_eq_vonMangoldt`,
  `ArithmeticFunction.cardFactors_mul_moebius_apply`.
-/

public section
open Finset Nat
namespace ArithmeticFunction
open scoped zeta Moebius omega Omega

/-! ### Completely multiplicative, additive, and completely additive predicates -/

section Defs
variable {R M : Type*}
/-- An arithmetic function `f` valued in a monoid with zero `R` is completely multiplicative if
`f 1 = 1` and `f (m * n) = f m * f n` for all `m n : ℕ`. -/
def IsCompletelyMultiplicative [MonoidWithZero R] (f : ArithmeticFunction R) : Prop :=
  f 1 = 1 ∧ ∀ m n : ℕ, f (m * n) = f m * f n

/-- Definitional unfolding of `ArithmeticFunction.IsCompletelyMultiplicative`. -/
theorem isCompletelyMultiplicative_def [MonoidWithZero R] (f : ArithmeticFunction R) :
    f.IsCompletelyMultiplicative = (f 1 = 1 ∧ ∀ m n : ℕ, f (m * n) = f m * f n) := by rfl

/-- Characterization of `ArithmeticFunction.IsCompletelyMultiplicative`. -/
@[simp, grind =]
theorem isCompletelyMultiplicative_iff [MonoidWithZero R] {f : ArithmeticFunction R} :
    f.IsCompletelyMultiplicative ↔ f 1 = 1 ∧ ∀ m n : ℕ, f (m * n) = f m * f n := by rfl

/-- A completely multiplicative arithmetic function maps `1` to `1`. -/
theorem IsCompletelyMultiplicative.map_one [MonoidWithZero R] {f : ArithmeticFunction R}
    (hf : f.IsCompletelyMultiplicative) : f 1 = 1 := hf.1

/-- A completely multiplicative arithmetic function preserves all products in `ℕ`. -/
theorem IsCompletelyMultiplicative.map_mul [MonoidWithZero R] {f : ArithmeticFunction R}
    (hf : f.IsCompletelyMultiplicative) (m n : ℕ) : f (m * n) = f m * f n := hf.2 m n

/-- Complete multiplicativity on `ℕ` is equivalent to `f 1 = 1` together with
`f (m * n) = f m * f n` for all nonzero `m, n`. -/
theorem IsCompletelyMultiplicative.iff_ne_zero [MonoidWithZero R] {f : ArithmeticFunction R} :
    f.IsCompletelyMultiplicative ↔
      f 1 = 1 ∧ ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → f (m * n) = f m * f n := by
  refine and_congr_right' ⟨fun h _ _ _ _ ↦ h _ _, fun h m n ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  exact h hm hn

/-- Characterization of `ArithmeticFunction.IsAdditive`. -/
@[simp, grind =]
theorem isAdditive_iff [Zero M] [Add M] {f : ArithmeticFunction M} :
    f.IsAdditive ↔
      f 1 = 0 ∧ ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n :=
  ⟨fun h ↦ ⟨h.map_one, h.map_mul⟩, fun ⟨h1, hm⟩ ↦ ⟨⟨hm⟩, h1⟩⟩

/-- Propositional equality characterization of `ArithmeticFunction.IsAdditive`. -/
theorem isAdditive_def [Zero M] [Add M] (f : ArithmeticFunction M) :
    f.IsAdditive =
      (f 1 = 0 ∧ ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n) :=
  propext isAdditive_iff

/-- An additive arithmetic function sends a product of nonzero coprime natural numbers to the sum
of their values. -/
theorem IsAdditive.map_mul_of_coprime [Zero M] [Add M] {f : ArithmeticFunction M}
    (hf : f.IsAdditive) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hmn : m.Coprime n) :
    f (m * n) = f m + f n :=
  hf.map_mul hm hn hmn

/-- An arithmetic function `f` valued in an additive monoid `M` is completely additive if
`f 1 = 0` and `f (m * n) = f m + f n` for all nonzero `m, n : ℕ`. -/
def IsCompletelyAdditive [AddMonoid M] (f : ArithmeticFunction M) : Prop :=
  f 1 = 0 ∧ ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → f (m * n) = f m + f n

/-- Definitional unfolding of `ArithmeticFunction.IsCompletelyAdditive`. -/
theorem isCompletelyAdditive_def [AddMonoid M] (f : ArithmeticFunction M) :
    f.IsCompletelyAdditive = (f 1 = 0 ∧ ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → f (m * n) = f m + f n) := by
  rfl

/-- Characterization of `ArithmeticFunction.IsCompletelyAdditive`. -/
@[simp, grind =]
theorem isCompletelyAdditive_iff [AddMonoid M] {f : ArithmeticFunction M} :
    f.IsCompletelyAdditive ↔ f 1 = 0 ∧ ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → f (m * n) = f m + f n := by
  rfl

/-- A completely additive arithmetic function vanishes at `1`. -/
theorem IsCompletelyAdditive.map_one [AddMonoid M] {f : ArithmeticFunction M}
    (hf : f.IsCompletelyAdditive) : f 1 = 0 := hf.1

/-- A completely additive arithmetic function sends a product of nonzero natural numbers to the
sum of their values. -/
theorem IsCompletelyAdditive.map_mul [AddMonoid M] {f : ArithmeticFunction M}
    (hf : f.IsCompletelyAdditive) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    f (m * n) = f m + f n := hf.2 hm hn

/-- Requiring `f (m * n) = f m + f n` without the nonzero guards `m ≠ 0` and `n ≠ 0` forces an
arithmetic function valued in an additive monoid to vanish identically. -/
theorem eq_zero_of_forall_map_mul_add [AddMonoid M] {f : ArithmeticFunction M}
    (h : ∀ m n : ℕ, f (m * n) = f m + f n) : f = 0 := by
  ext n; simpa using (h 0 n).symm
end Defs

/-! ### Monoid-with-zero homomorphisms, closure laws, and prime-power characterizations -/

section MonoidWithZeroHom
/-- Restricting a monoid-with-zero homomorphism `ℕ →*₀ R` to an arithmetic function defines a
canonical equivalence with the subtype of completely multiplicative arithmetic functions. -/
def completelyMultiplicativeEquivMonoidWithZeroHom (R : Type*) [MonoidWithZero R] :
    {f : ArithmeticFunction R // f.IsCompletelyMultiplicative} ≃ (ℕ →*₀ R) where
  toFun f :=
    { toFun := f.1, map_zero' := f.1.map_zero, map_one' := f.2.map_one, map_mul' := f.2.map_mul }
  invFun fn := ⟨⟨fn, fn.map_zero⟩, isCompletelyMultiplicative_iff.mpr ⟨fn.map_one, fn.map_mul⟩⟩
  left_inv _ := Subtype.ext (ext fun _ ↦ rfl)
  right_inv _ := MonoidWithZeroHom.ext fun _ ↦ rfl

/-- Definitional unfolding of
`ArithmeticFunction.completelyMultiplicativeEquivMonoidWithZeroHom`. -/
theorem completelyMultiplicativeEquivMonoidWithZeroHom_def (R : Type*) [MonoidWithZero R] :
    completelyMultiplicativeEquivMonoidWithZeroHom R =
      { toFun := fun f ↦
          { toFun := f.1, map_zero' := f.1.map_zero,
            map_one' := f.2.map_one, map_mul' := f.2.map_mul }
        invFun := fun fn ↦
          ⟨⟨fn, fn.map_zero⟩, isCompletelyMultiplicative_iff.mpr ⟨fn.map_one, fn.map_mul⟩⟩
        left_inv := fun _ ↦ Subtype.ext (ext fun _ ↦ rfl)
        right_inv := fun _ ↦ MonoidWithZeroHom.ext fun _ ↦ rfl } := by rfl

/-- Pointwise evaluation of the forward map of
`completelyMultiplicativeEquivMonoidWithZeroHom`. -/
@[simp, grind =]
theorem completelyMultiplicativeEquivMonoidWithZeroHom_apply_apply {R : Type*} [MonoidWithZero R]
    (f : {f : ArithmeticFunction R // f.IsCompletelyMultiplicative}) (n : ℕ) :
    completelyMultiplicativeEquivMonoidWithZeroHom R f n = f.1 n := by rfl

/-- Pointwise evaluation of the inverse map of
`completelyMultiplicativeEquivMonoidWithZeroHom`. -/
@[simp, grind =]
theorem completelyMultiplicativeEquivMonoidWithZeroHom_symm_apply_apply {R : Type*}
    [MonoidWithZero R] (fn : ℕ →*₀ R) (n : ℕ) :
    ((completelyMultiplicativeEquivMonoidWithZeroHom R).symm fn : ArithmeticFunction R) n =
      fn n := by rfl

/-- Every completely multiplicative arithmetic function is multiplicative. -/
theorem IsCompletelyMultiplicative.isMultiplicative {R : Type*} [MonoidWithZero R]
    {f : ArithmeticFunction R} (hf : f.IsCompletelyMultiplicative) : f.IsMultiplicative :=
  ⟨hf.map_one, fun _ ↦ hf.map_mul _ _⟩

/-- Every completely multiplicative arithmetic function preserves natural powers:
`f (n ^ k) = f n ^ k` for all `n, k : ℕ`. -/
theorem IsCompletelyMultiplicative.map_pow {R : Type*} [MonoidWithZero R]
    {f : ArithmeticFunction R} (hf : f.IsCompletelyMultiplicative) (n k : ℕ) :
    f (n ^ k) = f n ^ k :=
  _root_.map_pow (completelyMultiplicativeEquivMonoidWithZeroHom R ⟨f, hf⟩) n k

/-- Over a commutative monoid with zero, a completely multiplicative arithmetic function preserves
arbitrary finite products in `ℕ`. -/
theorem IsCompletelyMultiplicative.map_prod {ι R : Type*} [CommMonoidWithZero R]
    {f : ArithmeticFunction R} (hf : f.IsCompletelyMultiplicative) (g : ι → ℕ) (s : Finset ι) :
    f (∏ i ∈ s, g i) = ∏ i ∈ s, f (g i) :=
  _root_.map_prod (completelyMultiplicativeEquivMonoidWithZeroHom R ⟨f, hf⟩) g s

/-- Over a commutative monoid with zero, a multiplicative arithmetic function `f` is completely
multiplicative if and only if `f (p ^ k) = f p ^ k` for every prime `p` and every `k : ℕ`. -/
theorem IsMultiplicative.isCompletelyMultiplicative_iff_prime_pow {R : Type*}
    [CommMonoidWithZero R] {f : ArithmeticFunction R} (hf : f.IsMultiplicative) :
    f.IsCompletelyMultiplicative ↔ ∀ p k : ℕ, p.Prime → f (p ^ k) = f p ^ k := by
  refine ⟨fun h p k _ ↦ h.map_pow p k, fun h ↦ IsCompletelyMultiplicative.iff_ne_zero.mpr ?_⟩
  refine ⟨hf.map_one, fun {m n} hm hn ↦ ?_⟩
  have hfac : ∀ {x : ℕ}, x ≠ 0 → f x = x.factorization.prod fun p k ↦ f p ^ k := fun hx ↦ by
    rw [hf.multiplicative_factorization f hx]
    exact prod_congr rfl fun p hp ↦ h p _ (prime_of_mem_primeFactors hp)
  rw [hfac (mul_ne_zero hm hn), hfac hm, hfac hn, Nat.factorization_mul hm hn]
  exact Finsupp.prod_add_index' (fun _ ↦ _root_.pow_zero _) (fun _ _ _ ↦ _root_.pow_add _ _ _)
end MonoidWithZeroHom
section ClosureAndExamples
/-- The multiplicative identity `1` of the Dirichlet algebra is completely multiplicative. -/
theorem isCompletelyMultiplicative_one {R : Type*} [MonoidWithZero R] :
    (1 : ArithmeticFunction R).IsCompletelyMultiplicative := by
  refine ⟨one_one, fun m n ↦ ?_⟩
  simp only [ArithmeticFunction.one_apply, mul_eq_one]
  by_cases hm : m = 1 <;> by_cases hn : n = 1 <;> simp [hm, hn]

/-- The arithmetic function `ζ` (`ζ 0 = 0`, `ζ n = 1` for `n ≥ 1`) is completely multiplicative. -/
theorem isCompletelyMultiplicative_zeta : IsCompletelyMultiplicative ζ :=
  IsCompletelyMultiplicative.iff_ne_zero.mpr
    ⟨by simp, fun hm hn ↦ by simp [mul_ne_zero hm hn, hm, hn]⟩

/-- The identity arithmetic function `ArithmeticFunction.id` is completely multiplicative. -/
theorem isCompletelyMultiplicative_id : ArithmeticFunction.id.IsCompletelyMultiplicative :=
  ⟨rfl, fun _ _ ↦ rfl⟩

/-- Liouville's function `λ(n) = (-1) ^ Ω(n)` (`n ≥ 1`) is completely multiplicative. -/
theorem isCompletelyMultiplicative_liouville : liouville.IsCompletelyMultiplicative :=
  ⟨liouville_apply_one, liouville_apply_mul⟩

/-- Complete multiplicativity is preserved under pointwise multiplication `pmul` over a
commutative monoid with zero. -/
theorem IsCompletelyMultiplicative.pmul {R : Type*} [CommMonoidWithZero R]
    {f g : ArithmeticFunction R} (hf : f.IsCompletelyMultiplicative)
    (hg : g.IsCompletelyMultiplicative) : (f.pmul g).IsCompletelyMultiplicative :=
  ⟨by simp [hf.map_one, hg.map_one], fun m n ↦ by
    simp only [pmul_apply, hf.map_mul, hg.map_mul, mul_mul_mul_comm]⟩

/-- Complete multiplicativity is preserved under canonical casts from `ArithmeticFunction ℕ` into
`ArithmeticFunction R` for any semiring `R`. -/
theorem IsCompletelyMultiplicative.natCast {R : Type*} [Semiring R] {f : ArithmeticFunction ℕ}
    (hf : f.IsCompletelyMultiplicative) : (f : ArithmeticFunction R).IsCompletelyMultiplicative :=
  ⟨by simp [hf.map_one], fun m n ↦ by simp [hf.map_mul]⟩

/-- Complete multiplicativity is preserved under canonical casts from `ArithmeticFunction ℤ` into
`ArithmeticFunction R` for any ring `R`. -/
theorem IsCompletelyMultiplicative.intCast {R : Type*} [Ring R] {f : ArithmeticFunction ℤ}
    (hf : f.IsCompletelyMultiplicative) : (f : ArithmeticFunction R).IsCompletelyMultiplicative :=
  ⟨by simp [hf.map_one], fun m n ↦ by simp [hf.map_mul]⟩

/-- Complete multiplicativity is preserved under pointwise powers `ppow` over a commutative
semiring. -/
theorem IsCompletelyMultiplicative.ppow {R : Type*} [CommSemiring R] {f : ArithmeticFunction R}
    (hf : f.IsCompletelyMultiplicative) (k : ℕ) : (f.ppow k).IsCompletelyMultiplicative := by
  induction k with
  | zero => simpa only [ppow_zero] using isCompletelyMultiplicative_zeta.natCast
  | succ k ih => rw [ppow_succ']; exact hf.pmul ih

/-- Complete multiplicativity is preserved under pointwise division `pdiv` over a commutative
group with zero. -/
theorem IsCompletelyMultiplicative.pdiv {R : Type*} [CommGroupWithZero R]
    {f g : ArithmeticFunction R} (hf : f.IsCompletelyMultiplicative)
    (hg : g.IsCompletelyMultiplicative) : (f.pdiv g).IsCompletelyMultiplicative :=
  ⟨by simp [hf.map_one, hg.map_one], fun m n ↦ by
    simp only [pdiv_apply, hf.map_mul, hg.map_mul, mul_div_mul_comm]⟩

/-- The `k`-th power arithmetic function `pow k` is completely multiplicative for every `k : ℕ`. -/
theorem isCompletelyMultiplicative_pow (k : ℕ) : (pow k).IsCompletelyMultiplicative :=
  isCompletelyMultiplicative_id.ppow k

/-- Over any nontrivial ring `R`, the Möbius function cast to `ArithmeticFunction R` is not
completely multiplicative because `μ 4 = 0 ≠ 1 = μ 2 * μ 2`. -/
theorem not_isCompletelyMultiplicative_moebius {R : Type*} [Ring R] [Nontrivial R] :
    ¬ ((μ : ArithmeticFunction ℤ) : ArithmeticFunction R).IsCompletelyMultiplicative := by
  intro h
  have h22 := h.map_mul 2 2
  have h4 : μ (2 * 2) = 0 := by
    simpa using moebius_apply_prime_pow Nat.prime_two (by decide : 2 ≠ 0)
  simp only [intCoe_apply, h4, moebius_apply_prime Nat.prime_two, Int.cast_zero, Int.cast_neg,
    Int.cast_one, neg_mul_neg, mul_one] at h22
  exact zero_ne_one h22

/-- The integer-valued Möbius function `μ : ArithmeticFunction ℤ` is not completely
multiplicative. -/
theorem not_isCompletelyMultiplicative_moebius_int :
    ¬ (μ : ArithmeticFunction ℤ).IsCompletelyMultiplicative := by
  simpa only [intCoe_int] using not_isCompletelyMultiplicative_moebius (R := ℤ)

/-- Over any nontrivial commutative ring `R`, there exists a completely multiplicative arithmetic
function distinct from the Dirichlet identity `1` (namely `ζ`). -/
theorem exists_isCompletelyMultiplicative (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ f : ArithmeticFunction R, f.IsCompletelyMultiplicative ∧ f ≠ 1 := by
  refine ⟨ζ, isCompletelyMultiplicative_zeta.natCast, fun h ↦ ?_⟩
  have h2 := DFunLike.congr_fun h 2
  simp only [natCoe_apply, zeta_apply, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_one,
    one_apply_ne (by decide : (2 : ℕ) ≠ 1)] at h2
  exact one_ne_zero h2

/-- Over any nontrivial commutative ring `R`, there exists a multiplicative arithmetic function
that is not completely multiplicative (namely `μ`). -/
theorem exists_not_isCompletelyMultiplicative (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ f : ArithmeticFunction R, f.IsMultiplicative ∧ ¬ f.IsCompletelyMultiplicative :=
  ⟨μ, isMultiplicative_moebius.intCast, not_isCompletelyMultiplicative_moebius⟩
end ClosureAndExamples
end ArithmeticFunction
namespace DirichletCharacter
/-- Extending any Dirichlet character `χ` modulo `N` by zero at `0` yields a completely
multiplicative arithmetic function. -/
theorem isCompletelyMultiplicative_toArithmeticFunction {N : ℕ} {R : Type*}
    [CommMonoidWithZero R] (χ : DirichletCharacter R N) :
    (toArithmeticFunction (χ ·)).IsCompletelyMultiplicative := by
  refine ArithmeticFunction.IsCompletelyMultiplicative.iff_ne_zero.mpr ⟨?_, fun {m n} hm hn ↦ ?_⟩
  · rw [← χ.apply_eq_toArithmeticFunction_apply one_ne_zero, Nat.cast_one, map_one]
  · rw [← χ.apply_eq_toArithmeticFunction_apply (mul_ne_zero hm hn),
      ← χ.apply_eq_toArithmeticFunction_apply hm,
      ← χ.apply_eq_toArithmeticFunction_apply hn, Nat.cast_mul, map_mul]
end DirichletCharacter
namespace ArithmeticFunction
open scoped zeta Moebius omega Omega

/-! ### Prime-factor expansions and uniqueness for additive and completely additive functions -/

section Additive
/-- Every completely additive arithmetic function is additive. -/
theorem IsCompletelyAdditive.isAdditive {M : Type*} [AddMonoid M] {f : ArithmeticFunction M}
    (hf : f.IsCompletelyAdditive) : f.IsAdditive :=
  ⟨⟨fun hm hn _ ↦ hf.map_mul hm hn⟩, hf.map_one⟩

/-- Every completely additive arithmetic function satisfies `f (n ^ k) = k • f n` for all nonzero
`n : ℕ` and all `k : ℕ`. -/
theorem IsCompletelyAdditive.map_pow {M : Type*} [AddMonoid M] {f : ArithmeticFunction M}
    (hf : f.IsCompletelyAdditive) {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    f (n ^ k) = k • f n := by
  induction k with
  | zero => simp [hf.map_one]
  | succ k ih => rw [_root_.pow_succ, hf.map_mul (pow_ne_zero k hn) hn, ih, succ_nsmul]

open scoped Function in
/-- Over an additive commutative monoid, an additive arithmetic function sends a finite product of
pairwise coprime nonzero natural numbers to the sum of their values. -/
theorem IsAdditive.map_prod {ι M : Type*} [AddCommMonoid M] {f : ArithmeticFunction M}
    (hf : f.IsAdditive) (g : ι → ℕ) (s : Finset ι) (hne : ∀ i ∈ s, g i ≠ 0)
    (hcop : (s : Set ι).Pairwise (Nat.Coprime on g)) :
    f (∏ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hf.map_one]
  | insert a s has ih =>
    rw [coe_insert, Set.pairwise_insert_of_symm] at hcop
    have ha0 : g a ≠ 0 := hne a (mem_insert_self a s)
    have hs0 : ∀ i ∈ s, g i ≠ 0 := fun i hi ↦ hne i (mem_insert_of_mem hi)
    have hprod0 : ∏ i ∈ s, g i ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
    have hcop_prod : (g a).Coprime (∏ i ∈ s, g i) :=
      Nat.Coprime.prod_right fun i hi ↦ hcop.2 i hi (ne_of_mem_of_not_mem hi has).symm
    rw [prod_insert has, sum_insert has, hf.map_mul_of_coprime ha0 hprod0 hcop_prod,
      ih hs0 hcop.1]

/-- Every additive arithmetic function valued in an additive commutative monoid expands at any
nonzero `n` as the sum over prime factors `p` of `f (p ^ n.factorization p)`. -/
theorem IsAdditive.sum_primeFactors {M : Type*} [AddCommMonoid M] {f : ArithmeticFunction M}
    (hf : f.IsAdditive) {n : ℕ} (hn : n ≠ 0) :
    f n = ∑ p ∈ n.primeFactors, f (p ^ n.factorization p) := by
  have hprod := congrArg f (Nat.prod_primeFactors_pow_factorization hn)
  rw [← hprod.symm]
  refine hf.map_prod (fun p ↦ p ^ n.factorization p) n.primeFactors
    (fun p hp ↦ pow_ne_zero _ (prime_of_mem_primeFactors hp).ne_zero) fun p hp q hq hpq ↦ ?_
  exact ((Nat.coprime_primes (prime_of_mem_primeFactors hp)
    (prime_of_mem_primeFactors hq)).mpr hpq).pow _ _

/-- Every completely additive arithmetic function valued in an additive commutative monoid expands
at any nonzero `n` as `∑ p ∈ n.primeFactors, n.factorization p • f p`. -/
theorem IsCompletelyAdditive.sum_primeFactors {M : Type*} [AddCommMonoid M]
    {f : ArithmeticFunction M} (hf : f.IsCompletelyAdditive) {n : ℕ} (hn : n ≠ 0) :
    f n = ∑ p ∈ n.primeFactors, n.factorization p • f p := by
  rw [hf.isAdditive.sum_primeFactors hn]
  exact sum_congr rfl fun p hp ↦ hf.map_pow (prime_of_mem_primeFactors hp).ne_zero _

/-- Two additive arithmetic functions valued in an additive commutative monoid are equal if and
only if they agree on all prime powers `p ^ k` with `p` prime and `k ≠ 0`. -/
theorem IsAdditive.eq_iff_eq_on_prime_powers {M : Type*} [AddCommMonoid M]
    {f g : ArithmeticFunction M} (hf : IsAdditive f) (hg : IsAdditive g) :
    f = g ↔ ∀ p k : ℕ, p.Prime → k ≠ 0 → f (p ^ k) = g (p ^ k) := by
  refine ⟨fun h _ _ _ _ ↦ h ▸ rfl, fun h ↦ ext fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [IsAdditive.sum_primeFactors hf hn, IsAdditive.sum_primeFactors hg hn]
  exact sum_congr rfl fun p hp ↦
    h p (n.factorization p) (prime_of_mem_primeFactors hp)
      (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))

/-- Two completely additive arithmetic functions valued in an additive commutative monoid are
equal if and only if they agree on all primes. -/
theorem IsCompletelyAdditive.eq_iff_eq_on_primes {M : Type*} [AddCommMonoid M]
    {f g : ArithmeticFunction M} (hf : IsCompletelyAdditive f) (hg : IsCompletelyAdditive g) :
    f = g ↔ ∀ p : ℕ, p.Prime → f p = g p := by
  refine ⟨fun h _ _ ↦ h ▸ rfl, fun h ↦ ext fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [IsCompletelyAdditive.sum_primeFactors hf hn, IsCompletelyAdditive.sum_primeFactors hg hn]
  exact sum_congr rfl fun p hp ↦ by rw [h p (prime_of_mem_primeFactors hp)]

/-- Additivity is preserved under canonical casts from `ArithmeticFunction ℕ` into
`ArithmeticFunction R` for any `AddMonoidWithOne R`. -/
theorem IsAdditive.natCast {R : Type*} [AddMonoidWithOne R] {f : ArithmeticFunction ℕ}
    (hf : f.IsAdditive) : (f : ArithmeticFunction R).IsAdditive :=
  ⟨⟨fun hm hn hcop ↦ by simp [hf.map_mul hm hn hcop]⟩, by simp [hf.map_one]⟩

/-- Complete additivity is preserved under canonical casts from `ArithmeticFunction ℕ` into
`ArithmeticFunction R` for any `AddMonoidWithOne R`. -/
theorem IsCompletelyAdditive.natCast {R : Type*} [AddMonoidWithOne R] {f : ArithmeticFunction ℕ}
    (hf : f.IsCompletelyAdditive) : (f : ArithmeticFunction R).IsCompletelyAdditive :=
  ⟨by simp [hf.map_one], fun hm hn ↦ by simp [hf.map_mul hm hn]⟩

/-- The distinct-prime-factor count `ω` is an additive arithmetic function. -/
theorem isAdditive_cardDistinctFactors : IsAdditive ω :=
  ⟨⟨fun _ _ hmn ↦ cardDistinctFactors_mul hmn⟩, cardDistinctFactors_one⟩

/-- The distinct-prime-factor count `ω : ArithmeticFunction ℕ` is not completely additive because
`ω 4 = 1 ≠ 2 = ω 2 + ω 2`. -/
theorem not_isCompletelyAdditive_cardDistinctFactors : ¬ IsCompletelyAdditive ω := by
  intro h
  have h22 := h.map_mul (by decide : 2 ≠ 0) (by decide : 2 ≠ 0)
  have h4 : ω (2 * 2) = 1 :=
    cardDistinctFactors_apply_prime_pow Nat.prime_two (by decide : 2 ≠ 0)
  have h2 : ω 2 = 1 := cardDistinctFactors_apply_prime Nat.prime_two
  omega

/-- The cast `(ω : ArithmeticFunction ℤ)` is not completely additive. -/
theorem not_isCompletelyAdditive_coe_cardDistinctFactors_int :
    ¬ (ω : ArithmeticFunction ℤ).IsCompletelyAdditive := by
  intro h
  have h22 := h.map_mul (by decide : 2 ≠ 0) (by decide : 2 ≠ 0)
  have h4 : ω (2 * 2) = 1 :=
    cardDistinctFactors_apply_prime_pow Nat.prime_two (by decide : 2 ≠ 0)
  have h2 : ω 2 = 1 := cardDistinctFactors_apply_prime Nat.prime_two
  simp only [natCoe_apply, h4, h2] at h22
  omega

/-- The prime-factor count with multiplicity `Ω` is completely additive. -/
theorem isCompletelyAdditive_cardFactors : IsCompletelyAdditive Ω :=
  ⟨cardFactors_one, fun hm hn ↦ cardFactors_mul hm hn⟩

/-- The real logarithm arithmetic function `ArithmeticFunction.log` (`log 0 = 0`,
`log n = Real.log n`) is completely additive. -/
theorem isCompletelyAdditive_log : ArithmeticFunction.log.IsCompletelyAdditive := by
  refine ⟨by simp, fun {m n} hm hn ↦ ?_⟩
  simp only [log_apply, Nat.cast_mul]
  exact Real.log_mul (Nat.cast_ne_zero.mpr hm) (Nat.cast_ne_zero.mpr hn)

/-- On `ArithmeticFunction ℤ`, there exists an arithmetic function that is additive but not
completely additive (namely `(ω : ArithmeticFunction ℤ)`). -/
theorem exists_isAdditive_and_not_isCompletelyAdditive :
    ∃ f : ArithmeticFunction ℤ, f.IsAdditive ∧ ¬ f.IsCompletelyAdditive :=
  ⟨ω, isAdditive_cardDistinctFactors.natCast, not_isCompletelyAdditive_coe_cardDistinctFactors_int⟩

/-- On `ArithmeticFunction ℤ`, there exists a nonzero completely additive arithmetic function
(namely `(Ω : ArithmeticFunction ℤ)`). -/
theorem exists_isCompletelyAdditive :
    ∃ f : ArithmeticFunction ℤ, f.IsCompletelyAdditive ∧ f ≠ 0 := by
  refine ⟨Ω, isCompletelyAdditive_cardFactors.natCast, fun h ↦ ?_⟩
  have h2 := DFunLike.congr_fun h 2
  simp [cardFactors_apply_prime Nat.prime_two] at h2

/-- Over any nontrivial semiring `R`, the cast `(ζ : ArithmeticFunction R)` is not additive
because `ζ 1 = 1 ≠ 0`. -/
theorem not_isAdditive_zeta {R : Type*} [Semiring R] [Nontrivial R] :
    ¬ (ζ : ArithmeticFunction R).IsAdditive := fun h ↦ by
  simpa using h.map_one

/-- On `ArithmeticFunction ℤ`, there exists an arithmetic function that is not additive (namely
`(ζ : ArithmeticFunction ℤ)`). -/
theorem exists_not_isAdditive : ∃ f : ArithmeticFunction ℤ, ¬ f.IsAdditive :=
  ⟨ζ, not_isAdditive_zeta⟩
end Additive

/-! ### Indicator basis functions and pointwise twist algebra endomorphisms -/

section Single
/-- The indicator arithmetic function supported at a nonzero index `n` with value `c` (and
vanishing everywhere when `n = 0`). -/
def single {R : Type*} [Zero R] (n : ℕ) (c : R) : ArithmeticFunction R where
  toFun x := if n ≠ 0 ∧ x = n then c else 0
  map_zero' := ite_eq_right fun h ↦ h.1 h.2.symm

/-- Definitional unfolding of `ArithmeticFunction.single`. -/
theorem single_def {R : Type*} [Zero R] (n : ℕ) (c : R) :
    single n c =
      ⟨fun x ↦ if n ≠ 0 ∧ x = n then c else 0, ite_eq_right fun h ↦ h.1 h.2.symm⟩ := by rfl

/-- Pointwise evaluation of `ArithmeticFunction.single n c` at `x : ℕ`. -/
@[simp, grind =]
theorem single_apply {R : Type*} [Zero R] (n : ℕ) (c : R) (x : ℕ) :
    single n c x = if n ≠ 0 ∧ x = n then c else 0 := by rfl

/-- At index `0`, `ArithmeticFunction.single 0 c` is the zero arithmetic function. -/
theorem single_zero {R : Type*} [Zero R] (c : R) : single 0 c = 0 := by ext x; simp

/-- At a nonzero index `n`, `single n c n = c`. -/
theorem single_apply_self {R : Type*} [Zero R] {n : ℕ} (hn : n ≠ 0) (c : R) :
    single n c n = c := by simp [hn]

/-- Away from `n`, `single n c x = 0`. -/
theorem single_apply_of_ne {R : Type*} [Zero R] {n x : ℕ} (hx : x ≠ n) (c : R) :
    single n c x = 0 := by simp [hx]

/-- The indicator `single 1 1` is the multiplicative identity `1` of `ArithmeticFunction R`. -/
theorem single_one_one {R : Type*} [Zero R] [One R] : single 1 (1 : R) = 1 := by
  ext x; simp [ArithmeticFunction.one_apply]

/-- Pointwise left multiplication by `h` scales `single n c` to `single n (h n * c)`. -/
theorem pmul_single {R : Type*} [MulZeroClass R] (h : ArithmeticFunction R) (n : ℕ) (c : R) :
    h.pmul (single n c) = single n (h n * c) := by
  ext x
  by_cases hnx : n ≠ 0 ∧ x = n
  · rcases hnx with ⟨hn, rfl⟩; simp [hn]
  · simp [hnx]

/-- Dirichlet convolution of basis indicators satisfies
`single m a * single n b = single (m * n) (a * b)` for all `m, n : ℕ` and `a, b : R`. -/
theorem single_mul {R : Type*} [Semiring R] (m n : ℕ) (a b : R) :
    single m a * single n b = single (m * n) (a * b) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [single_zero]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [single_zero]
  ext x
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  rw [ArithmeticFunction.mul_apply, single_apply]
  by_cases hx : x = m * n
  · subst hx
    rw [ite_eq_left ⟨hmn, rfl⟩, Finset.sum_eq_single (m, n)]
    · simp [hm, hn]
    · rintro ⟨u, v⟩ huv hne
      have huv_eq : u * v = m * n := (Nat.mem_divisorsAntidiagonal.mp huv).1
      have hum : u ≠ m := fun hum ↦ hne (Prod.ext hum (mul_left_cancel₀ hm (hum ▸ huv_eq)))
      simp [hum]
    · exact fun hmem ↦ (hmem (Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hmn⟩)).elim
  · rw [ite_eq_right fun h ↦ hx h.2]
    refine Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
    have huv_eq : u * v = x := (Nat.mem_divisorsAntidiagonal.mp huv).1
    by_cases hum : u = m
    · subst hum
      have hvn : v ≠ n := fun hvn ↦ hx (hvn ▸ huv_eq.symm)
      simp [hvn]
    · simp [hum]

/-- Dirichlet convolution of unit indicators satisfies
`single m 1 * single n 1 = single (m * n) 1`. -/
theorem single_mul_single {R : Type*} [Semiring R] (m n : ℕ) :
    single m (1 : R) * single n 1 = single (m * n) 1 := by rw [single_mul, mul_one]
end Single
section TwistEndomorphism
/-- Pointwise multiplication distributes over addition on the right. -/
theorem pmul_add {R : Type*} [NonUnitalNonAssocSemiring R] (h f g : ArithmeticFunction R) :
    h.pmul (f + g) = h.pmul f + h.pmul g := by ext n; simp [mul_add]

/-- Pointwise multiplication commutes with scalar multiplication over a commutative semiring. -/
theorem pmul_smul {R : Type*} [CommSemiring R] (h : ArithmeticFunction R) (c : R)
    (f : ArithmeticFunction R) : h.pmul (c • f) = c • h.pmul f := by ext n; simp [mul_left_comm]

/-- Pointwise multiplication by a completely multiplicative function fixes the Dirichlet identity
`1`. -/
theorem IsCompletelyMultiplicative.pmul_one {R : Type*} [MonoidWithZero R]
    {h : ArithmeticFunction R} (hh : h.IsCompletelyMultiplicative) : h.pmul 1 = 1 := by
  ext n
  by_cases hn : n = 1
  · subst hn; simp [hh.map_one]
  · simp [hn]

/-- Over a commutative semiring, pointwise multiplication by a completely multiplicative function
distributes over Dirichlet convolution. -/
theorem IsCompletelyMultiplicative.pmul_mul {R : Type*} [CommSemiring R]
    {h : ArithmeticFunction R} (hh : h.IsCompletelyMultiplicative) (f g : ArithmeticFunction R) :
    h.pmul (f * g) = h.pmul f * h.pmul g := by
  ext n
  rw [pmul_apply, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
  rw [← (Nat.mem_divisorsAntidiagonal.mp hab).1, hh.map_mul, pmul_apply, pmul_apply,
    mul_mul_mul_comm]

/-- Pointwise multiplication `f ↦ h.pmul f` by a completely multiplicative arithmetic function `h`
bundled as a unital ring endomorphism of `ArithmeticFunction R`. -/
def IsCompletelyMultiplicative.pmulRingHom {R : Type*} [CommSemiring R]
    (h : ArithmeticFunction R) (hh : h.IsCompletelyMultiplicative) :
    ArithmeticFunction R →+* ArithmeticFunction R where
  toFun := h.pmul
  map_one' := hh.pmul_one
  map_mul' := hh.pmul_mul
  map_zero' := by ext; simp
  map_add' := pmul_add h

/-- Definitional unfolding of `ArithmeticFunction.IsCompletelyMultiplicative.pmulRingHom`. -/
theorem IsCompletelyMultiplicative.pmulRingHom_def {R : Type*} [CommSemiring R]
    (h : ArithmeticFunction R) (hh : h.IsCompletelyMultiplicative) :
    IsCompletelyMultiplicative.pmulRingHom h hh =
      { toFun := h.pmul, map_one' := hh.pmul_one, map_mul' := hh.pmul_mul,
        map_zero' := by ext; simp, map_add' := pmul_add h } := by rfl

/-- Application of `IsCompletelyMultiplicative.pmulRingHom h hh` to `f` is `h.pmul f`. -/
@[simp, grind =]
theorem IsCompletelyMultiplicative.pmulRingHom_apply {R : Type*} [CommSemiring R]
    (h : ArithmeticFunction R) (hh : h.IsCompletelyMultiplicative) (f : ArithmeticFunction R) :
    IsCompletelyMultiplicative.pmulRingHom h hh f = h.pmul f := by rfl

/-- Pointwise multiplication `f ↦ h.pmul f` by a completely multiplicative arithmetic function `h`
bundled as an `R`-algebra endomorphism of `ArithmeticFunction R`. -/
def IsCompletelyMultiplicative.pmulAlgHom {R : Type*} [CommSemiring R]
    (h : ArithmeticFunction R) (hh : h.IsCompletelyMultiplicative) :
    ArithmeticFunction R →ₐ[R] ArithmeticFunction R where
  toFun := h.pmul
  map_one' := hh.pmul_one
  map_mul' := hh.pmul_mul
  map_zero' := by ext; simp
  map_add' := pmul_add h
  commutes' c := by rw [Algebra.algebraMap_eq_smul_one, pmul_smul, hh.pmul_one]

/-- Definitional unfolding of `ArithmeticFunction.IsCompletelyMultiplicative.pmulAlgHom`. -/
theorem IsCompletelyMultiplicative.pmulAlgHom_def {R : Type*} [CommSemiring R]
    (h : ArithmeticFunction R) (hh : h.IsCompletelyMultiplicative) :
    IsCompletelyMultiplicative.pmulAlgHom h hh =
      { toFun := h.pmul, map_one' := hh.pmul_one, map_mul' := hh.pmul_mul,
        map_zero' := by ext; simp, map_add' := pmul_add h,
        commutes' := fun c ↦ by
          rw [Algebra.algebraMap_eq_smul_one, pmul_smul, hh.pmul_one] } := by rfl

/-- Application of `IsCompletelyMultiplicative.pmulAlgHom h hh` to `f` is `h.pmul f`. -/
@[simp, grind =]
theorem IsCompletelyMultiplicative.pmulAlgHom_apply {R : Type*} [CommSemiring R]
    (h : ArithmeticFunction R) (hh : h.IsCompletelyMultiplicative) (f : ArithmeticFunction R) :
    IsCompletelyMultiplicative.pmulAlgHom h hh f = h.pmul f := by rfl

/-- Conversely, if `h 1 = 1` and pointwise multiplication by `h` preserves Dirichlet convolution,
then `h` is completely multiplicative. -/
theorem isCompletelyMultiplicative_of_pmul_mul {R : Type*} [Semiring R]
    {h : ArithmeticFunction R} (h1 : h 1 = 1)
    (hmul : ∀ f g : ArithmeticFunction R, h.pmul (f * g) = h.pmul f * h.pmul g) :
    h.IsCompletelyMultiplicative := by
  refine IsCompletelyMultiplicative.iff_ne_zero.mpr ⟨h1, fun {m n} hm hn ↦ ?_⟩
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  have heq := DFunLike.congr_fun (hmul (single m 1) (single n 1)) (m * n)
  rw [single_mul_single, pmul_single, pmul_single, pmul_single, mul_one, mul_one, mul_one,
    single_mul, single_apply_self hmn, single_apply_self hmn] at heq
  exact heq

/-- Over a commutative semiring, an arithmetic function `h` is completely multiplicative if and
only if `h 1 = 1` and `h.pmul` preserves Dirichlet convolution. -/
theorem isCompletelyMultiplicative_iff_pmul_mul {R : Type*} [CommSemiring R]
    {h : ArithmeticFunction R} :
    h.IsCompletelyMultiplicative ↔
      h 1 = 1 ∧ ∀ f g : ArithmeticFunction R, h.pmul (f * g) = h.pmul f * h.pmul g :=
  ⟨fun hh ↦ ⟨hh.map_one, hh.pmul_mul⟩, fun ⟨h1, hmul⟩ ↦
    isCompletelyMultiplicative_of_pmul_mul h1 hmul⟩
end TwistEndomorphism

/-! ### Multiplicative subgroup of units and Apostol's five-way equivalence -/

section ApostolCharacterization
private lemma sum_divisorsAntidiagonal_mul_of_coprime {α : Type*} [AddCommMonoid α] {m n : ℕ}
    (hcop : m.Coprime n) (F : ℕ × ℕ → α) :
    ∑ z ∈ (m * n).divisorsAntidiagonal, F z =
      ∑ x ∈ m.divisorsAntidiagonal ×ˢ n.divisorsAntidiagonal,
        F (x.1.1 * x.2.1, x.1.2 * x.2.2) := by
  symm
  refine Finset.sum_nbij' (fun x ↦ (x.1.1 * x.2.1, x.1.2 * x.2.2))
    (fun z ↦ ((z.1.gcd m, z.2.gcd m), (z.1.gcd n, z.2.gcd n))) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hx
    simp only [mem_product, mem_divisorsAntidiagonal] at hx ⊢
    exact ⟨by linear_combination n * hx.1.1 + a₁ * b₁ * hx.2.1, mul_ne_zero hx.1.2 hx.2.2⟩
  · rintro ⟨u, v⟩ hz
    simp only [mem_divisorsAntidiagonal] at hz
    refine mem_product.mpr ⟨mem_divisorsAntidiagonal.mpr
      ⟨Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul hcop hz.1, left_ne_zero_of_mul hz.2⟩,
      mem_divisorsAntidiagonal.mpr
      ⟨Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul hcop.symm (by rw [mul_comm n m, hz.1]),
        right_ne_zero_of_mul hz.2⟩⟩
  · rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hx
    simp only [mem_product, mem_divisorsAntidiagonal] at hx
    rcases hx with ⟨⟨rfl, _⟩, ⟨rfl, _⟩⟩
    have hc11 : a₂.Coprime b₁ := hcop.coprime_mul_left.coprime_mul_right_right.symm
    have hc12 : a₁.Coprime b₂ := hcop.coprime_mul_right.coprime_mul_left_right
    ext <;> dsimp only
    · rw [Nat.gcd_mul_left, hc11.gcd_eq_one, mul_one]
    · rw [mul_comm a₁ b₁, Nat.gcd_mul_left, hc12.symm.gcd_eq_one, mul_one]
    · rw [mul_comm a₁ a₂, Nat.gcd_mul_left, hc12.gcd_eq_one, mul_one]
    · rw [mul_comm b₁ b₂, mul_comm a₂ b₂, Nat.gcd_mul_left, hc11.symm.gcd_eq_one, mul_one]
  · rintro ⟨u, v⟩ hz
    simp only [mem_divisorsAntidiagonal] at hz
    ext <;> dsimp only
    · rw [← hcop.gcd_mul u, ← hz.1, Nat.gcd_eq_left (dvd_mul_right u v)]
    · rw [← hcop.gcd_mul v, ← hz.1, Nat.gcd_eq_left (dvd_mul_left v u)]

/-- Over a commutative ring, if `f` is multiplicative and `f * g = 1` in `ArithmeticFunction R`,
then `g` is multiplicative. -/
theorem IsMultiplicative.of_mul_eq_one {R : Type*} [CommRing R] {f g : ArithmeticFunction R}
    (hf : f.IsMultiplicative) (hfg : f * g = 1) : g.IsMultiplicative := by
  have hg1 : g 1 = 1 := by
    simpa only [mul_apply_one, hf.map_one, one_mul, one_one] using DFunLike.congr_fun hfg 1
  refine IsMultiplicative.iff_ne_zero.mpr ⟨hg1, ?_⟩
  suffices ∀ k m n : ℕ, m * n = k → m ≠ 0 → n ≠ 0 → m.Coprime n → g (m * n) = g m * g n from
    fun {m n} hm hn hcop ↦ this (m * n) m n rfl hm hn hcop
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro m n hmn hm hn hcop
    subst hmn
    by_cases hmn1 : m * n = 1
    · obtain ⟨rfl, rfl⟩ := mul_eq_one.mp hmn1; simp [hg1]
    · have hprod_zero : (f * g) m * (f * g) n = 0 := by
        rw [hfg]
        by_cases hm1 : m = 1
        · subst hm1; simp [show n ≠ 1 from fun hn1 ↦ hmn1 (by simp [hn1])]
        · simp [hm1]
      have hconv_zero : (f * g) (m * n) = 0 := by rw [hfg, one_apply_ne hmn1]
      rw [ArithmeticFunction.mul_apply, sum_divisorsAntidiagonal_mul_of_coprime hcop] at hconv_zero
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Finset.sum_mul_sum,
        ← Finset.sum_product'] at hprod_zero
      have hdiff : ∑ x ∈ m.divisorsAntidiagonal ×ˢ n.divisorsAntidiagonal,
          (f (x.1.1 * x.2.1) * g (x.1.2 * x.2.2) -
            f x.1.1 * g x.1.2 * (f x.2.1 * g x.2.2)) = 0 := by
        rw [Finset.sum_sub_distrib, hconv_zero, hprod_zero, sub_self]
      rw [Finset.sum_eq_single ((1, m), (1, n))] at hdiff
      · simp only [one_mul, hf.map_one] at hdiff; exact sub_eq_zero.mp hdiff
      · rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hx hne
        simp only [mem_product, mem_divisorsAntidiagonal] at hx
        rcases hx with ⟨⟨hab₁, hm0⟩, ⟨hab₂, hn0⟩⟩
        have hb₁0 : b₁ ≠ 0 := right_ne_zero_of_mul (hab₁.symm ▸ hm0)
        have hb₂0 : b₂ ≠ 0 := right_ne_zero_of_mul (hab₂.symm ▸ hn0)
        have ha₁0 : a₁ ≠ 0 := left_ne_zero_of_mul (hab₁.symm ▸ hm0)
        have ha₂0 : a₂ ≠ 0 := left_ne_zero_of_mul (hab₂.symm ▸ hn0)
        have ha_gt : 1 < a₁ * a₂ := by
          refine lt_of_le_of_ne (Nat.pos_of_ne_zero (mul_ne_zero ha₁0 ha₂0)) fun h1 ↦ hne ?_
          obtain ⟨rfl, rfl⟩ := mul_eq_one.mp h1.symm
          simp only [one_mul] at hab₁ hab₂; subst hab₁ hab₂; rfl
        have hlt : b₁ * b₂ < m * n := calc
          b₁ * b₂ = 1 * (b₁ * b₂) := (one_mul _).symm
          _ < (a₁ * a₂) * (b₁ * b₂) :=
              Nat.mul_lt_mul_of_pos_right ha_gt (Nat.pos_of_ne_zero (mul_ne_zero hb₁0 hb₂0))
          _ = m * n := by linear_combination b₁ * a₁ * hab₂ + n * hab₁
        have hcop_a : a₁.Coprime a₂ :=
          (hab₁ ▸ hab₂ ▸ hcop).coprime_mul_right.coprime_mul_right_right
        have hcop_b : b₁.Coprime b₂ :=
          (hab₁ ▸ hab₂ ▸ hcop).coprime_mul_left.coprime_mul_left_right
        rw [hf.map_mul_of_coprime hcop_a, ih (b₁ * b₂) hlt b₁ b₂ rfl hb₁0 hb₂0 hcop_b]
        ring
      · exact fun hnotmem ↦ (hnotmem (by simp [hm, hn])).elim

/-- Over a commutative ring, every multiplicative arithmetic function is a unit in the Dirichlet
convolution ring `ArithmeticFunction R`. -/
theorem IsMultiplicative.isUnit {R : Type*} [CommRing R] {f : ArithmeticFunction R}
    (hf : f.IsMultiplicative) : IsUnit f :=
  isUnit_iff_isUnit_apply_one.mpr (hf.map_one ▸ isUnit_one)

/-- Over a commutative ring, the Dirichlet inverse of a multiplicative arithmetic function is
multiplicative. -/
theorem IsMultiplicative.dirichletInverse {R : Type*} [CommRing R] {f : ArithmeticFunction R}
    (hf : f.IsMultiplicative) (hinv : Invertible (f 1)) :
    (ArithmeticFunction.dirichletInverse f hinv).IsMultiplicative :=
  hf.of_mul_eq_one (self_mul_dirichletInverse f hinv)

/-- Canonical bundling of a multiplicative arithmetic function `f` over a commutative ring `R` as
a unit `(ArithmeticFunction R)ˣ` with inverse given by `ArithmeticFunction.dirichletInverse`. -/
def IsMultiplicative.toUnit {R : Type*} [CommRing R] {f : ArithmeticFunction R}
    (hf : f.IsMultiplicative) : (ArithmeticFunction R)ˣ :=
  let hinv : Invertible (f 1) := ⟨1, by rw [hf.map_one, one_mul], by rw [hf.map_one, mul_one]⟩
  ⟨f, ArithmeticFunction.dirichletInverse f hinv, self_mul_dirichletInverse f hinv,
    dirichletInverse_mul_self f hinv⟩

/-- The underlying arithmetic function of the unit `hf.toUnit` is `f`. -/
@[simp, grind =]
theorem IsMultiplicative.val_toUnit {R : Type*} [CommRing R] {f : ArithmeticFunction R}
    (hf : f.IsMultiplicative) : (hf.toUnit : ArithmeticFunction R) = f := by rfl

/-- The inverse unit `hf.toUnit⁻¹` coerces to `ArithmeticFunction.dirichletInverse f hinv` for
any `Invertible (f 1)` witness `hinv`. -/
theorem IsMultiplicative.val_inv_toUnit {R : Type*} [CommRing R] {f : ArithmeticFunction R}
    (hf : f.IsMultiplicative) (hinv : Invertible (f 1)) :
    ((hf.toUnit⁻¹ : (ArithmeticFunction R)ˣ) : ArithmeticFunction R) =
      ArithmeticFunction.dirichletInverse f hinv := by
  calc
    ((hf.toUnit⁻¹ : (ArithmeticFunction R)ˣ) : ArithmeticFunction R)
      = ((hf.toUnit⁻¹ : (ArithmeticFunction R)ˣ) : ArithmeticFunction R) *
          (f * ArithmeticFunction.dirichletInverse f hinv) := by
        rw [self_mul_dirichletInverse, mul_one]
    _ = (((hf.toUnit⁻¹ : (ArithmeticFunction R)ˣ) : ArithmeticFunction R) *
          (hf.toUnit : ArithmeticFunction R)) *
          ArithmeticFunction.dirichletInverse f hinv := by rw [hf.val_toUnit, mul_assoc]
    _ = ArithmeticFunction.dirichletInverse f hinv := by rw [Units.inv_mul, one_mul]

/-- The inverse unit `(hf.toUnit⁻¹ : ArithmeticFunction R)` of a multiplicative arithmetic
function is multiplicative. -/
theorem IsMultiplicative.isMultiplicative_val_inv_toUnit {R : Type*} [CommRing R]
    {f : ArithmeticFunction R} (hf : f.IsMultiplicative) :
    ((hf.toUnit⁻¹ : (ArithmeticFunction R)ˣ) : ArithmeticFunction R).IsMultiplicative :=
  hf.of_mul_eq_one hf.toUnit.val_inv

/-- The subgroup `𝓜(R) ≤ (ArithmeticFunction R)ˣ` of multiplicative arithmetic functions over a
commutative ring `R`. -/
def multiplicativeSubgroup (R : Type*) [CommRing R] : Subgroup (ArithmeticFunction R)ˣ where
  carrier := {u | (u : ArithmeticFunction R).IsMultiplicative}
  one_mem' := isMultiplicative_one
  mul_mem' hu hv := hu.mul hv
  inv_mem' {u} hu := hu.of_mul_eq_one u.val_inv

/-- Definitional unfolding of `ArithmeticFunction.multiplicativeSubgroup`. -/
theorem multiplicativeSubgroup_def (R : Type*) [CommRing R] :
    multiplicativeSubgroup R =
      { carrier := {u | (u : ArithmeticFunction R).IsMultiplicative},
        one_mem' := isMultiplicative_one, mul_mem' := fun hu hv ↦ hu.mul hv,
        inv_mem' := fun {u} hu ↦ hu.of_mul_eq_one u.val_inv } := by rfl

/-- A unit `u : (ArithmeticFunction R)ˣ` lies in `multiplicativeSubgroup R` iff its coercion is
multiplicative. -/
@[simp, grind =]
theorem mem_multiplicativeSubgroup_iff {R : Type*} [CommRing R] {u : (ArithmeticFunction R)ˣ} :
    u ∈ multiplicativeSubgroup R ↔ (u : ArithmeticFunction R).IsMultiplicative := by rfl

/-- Over a commutative ring, every completely multiplicative arithmetic function `f` has right
Dirichlet inverse `(μ : ArithmeticFunction R).pmul f`. -/
theorem IsCompletelyMultiplicative.mul_moebius_pmul {R : Type*} [CommRing R]
    {f : ArithmeticFunction R} (hf : f.IsCompletelyMultiplicative) :
    f * (μ : ArithmeticFunction R).pmul f = 1 := by
  have h := hf.pmul_mul (ζ : ArithmeticFunction R) (μ : ArithmeticFunction R)
  rw [coe_zeta_mul_coe_moebius, hf.pmul_one, pmul_zeta, pmul_comm f] at h
  exact h.symm

/-- Over a commutative ring, every completely multiplicative arithmetic function `f` has left
Dirichlet inverse `(μ : ArithmeticFunction R).pmul f`. -/
theorem IsCompletelyMultiplicative.moebius_pmul_mul {R : Type*} [CommRing R]
    {f : ArithmeticFunction R} (hf : f.IsCompletelyMultiplicative) :
    (μ : ArithmeticFunction R).pmul f * f = 1 := by
  rw [mul_comm, hf.mul_moebius_pmul]

/-- Over a commutative ring, a multiplicative arithmetic function `f` is completely multiplicative
if and only if `f * (μ : ArithmeticFunction R).pmul f = 1`. -/
theorem IsMultiplicative.isCompletelyMultiplicative_iff_mul_moebius_pmul {R : Type*} [CommRing R]
    {f : ArithmeticFunction R} (hf : f.IsMultiplicative) :
    f.IsCompletelyMultiplicative ↔ f * (μ : ArithmeticFunction R).pmul f = 1 := by
  refine ⟨IsCompletelyMultiplicative.mul_moebius_pmul, fun hinv ↦ ?_⟩
  rw [hf.isCompletelyMultiplicative_iff_prime_pow]
  intro p k hp
  induction k with
  | zero => simp [hf.map_one]
  | succ k ih =>
    have hpk1 : p ^ (k + 1) ≠ 1 := (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)).ne'
    have h0 : ((μ : ArithmeticFunction R).pmul f * f) (p ^ (k + 1)) = 0 := by
      rw [mul_comm, hinv, one_apply_ne hpk1]
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal fun x y ↦ ((μ : ArithmeticFunction R).pmul f) x * f y,
      Nat.sum_divisors_prime_pow hp] at h0
    have hsum : (∑ j ∈ Finset.range (k + 2),
        ((μ : ArithmeticFunction R).pmul f) (p ^ j) * f (p ^ (k + 1) / p ^ j)) =
        f (p ^ (k + 1)) - f p * f (p ^ k) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have htail : ∑ j ∈ Finset.range k,
          ((μ : ArithmeticFunction R).pmul f) (p ^ (j + 2)) *
            f (p ^ (k + 1) / p ^ (j + 2)) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hμ : μ (p ^ (j + 2)) = 0 := by rw [moebius_apply_prime_pow hp (by omega)]; simp
        simp [hμ]
      rw [htail, zero_add, _root_.pow_zero, _root_.pow_one, Nat.div_one]
      have hdiv1 : p ^ (k + 1) / p = p ^ k := by
        rw [_root_.pow_succ, Nat.mul_div_cancel _ hp.pos]
      rw [hdiv1, pmul_apply, pmul_apply, intCoe_apply, intCoe_apply, moebius_apply_one,
        moebius_apply_prime hp, hf.map_one]
      push_cast; ring
    rw [hsum] at h0
    rw [sub_eq_zero.mp h0, ih, _root_.pow_succ']

/-- Over a commutative ring, a multiplicative arithmetic function `f` is completely multiplicative
if and only if its Dirichlet inverse unit equals `(μ : ArithmeticFunction R).pmul f`. -/
theorem IsMultiplicative.isCompletelyMultiplicative_iff_inv_toUnit_eq_moebius_pmul {R : Type*}
    [CommRing R] {f : ArithmeticFunction R} (hf : f.IsMultiplicative) :
    f.IsCompletelyMultiplicative ↔
      ((hf.toUnit⁻¹ : (ArithmeticFunction R)ˣ) : ArithmeticFunction R) =
        (μ : ArithmeticFunction R).pmul f := by
  rw [hf.isCompletelyMultiplicative_iff_mul_moebius_pmul]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc
      ((hf.toUnit⁻¹ : (ArithmeticFunction R)ˣ) : ArithmeticFunction R)
        = ((hf.toUnit⁻¹ : (ArithmeticFunction R)ˣ) : ArithmeticFunction R) *
            (f * (μ : ArithmeticFunction R).pmul f) := by rw [h, mul_one]
      _ = (((hf.toUnit⁻¹ : (ArithmeticFunction R)ˣ) : ArithmeticFunction R) *
            (hf.toUnit : ArithmeticFunction R)) * (μ : ArithmeticFunction R).pmul f := by
          rw [hf.val_toUnit, mul_assoc]
      _ = (μ : ArithmeticFunction R).pmul f := by rw [Units.inv_mul, one_mul]
  · calc
      f * (μ : ArithmeticFunction R).pmul f
        = (hf.toUnit : ArithmeticFunction R) *
            ((hf.toUnit⁻¹ : (ArithmeticFunction R)ˣ) : ArithmeticFunction R) := by
          rw [hf.val_toUnit, h]
      _ = 1 := Units.mul_inv hf.toUnit

/-- Over a commutative ring, the Dirichlet inverse unit of a completely multiplicative arithmetic
function `f` equals `(μ : ArithmeticFunction R).pmul f`. -/
theorem IsCompletelyMultiplicative.val_inv_toUnit {R : Type*} [CommRing R]
    {f : ArithmeticFunction R} (hf : f.IsCompletelyMultiplicative) :
    ((hf.isMultiplicative.toUnit⁻¹ : (ArithmeticFunction R)ˣ) : ArithmeticFunction R) =
      (μ : ArithmeticFunction R).pmul f :=
  (hf.isMultiplicative.isCompletelyMultiplicative_iff_inv_toUnit_eq_moebius_pmul).mp hf

/-- Over a commutative semiring, a multiplicative arithmetic function `f` is completely
multiplicative if and only if pointwise multiplication by `f` distributes over Dirichlet
convolution. -/
theorem IsMultiplicative.isCompletelyMultiplicative_iff_pmul_mul {R : Type*} [CommSemiring R]
    {f : ArithmeticFunction R} (hf : f.IsMultiplicative) :
    f.IsCompletelyMultiplicative ↔
      ∀ g u : ArithmeticFunction R, f.pmul (g * u) = f.pmul g * f.pmul u := by
  rw [ArithmeticFunction.isCompletelyMultiplicative_iff_pmul_mul]
  exact and_iff_right hf.map_one

/-- Apostol's five-way equivalence characterizing completely multiplicative functions inside the
multiplicative arithmetic functions over a commutative ring `R`. -/
theorem IsMultiplicative.isCompletelyMultiplicative_tfae {R : Type*} [CommRing R]
    {f : ArithmeticFunction R} (hf : f.IsMultiplicative) :
    List.TFAE
      [f.IsCompletelyMultiplicative,
       ∀ p k : ℕ, p.Prime → f (p ^ k) = f p ^ k,
       f * (μ : ArithmeticFunction R).pmul f = 1,
       ((hf.toUnit⁻¹ : (ArithmeticFunction R)ˣ) : ArithmeticFunction R) =
         (μ : ArithmeticFunction R).pmul f,
       ∀ g u : ArithmeticFunction R, f.pmul (g * u) = f.pmul g * f.pmul u] := by
  have h12 := hf.isCompletelyMultiplicative_iff_prime_pow
  have h13 := hf.isCompletelyMultiplicative_iff_mul_moebius_pmul
  have h14 := hf.isCompletelyMultiplicative_iff_inv_toUnit_eq_moebius_pmul
  have h15 := hf.isCompletelyMultiplicative_iff_pmul_mul
  intro P hP Q hQ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP hQ
  rcases hP with rfl | rfl | rfl | rfl | rfl <;>
    rcases hQ with rfl | rfl | rfl | rfl | rfl <;> tauto

/-- Over a commutative ring, convolving `f * g` on the right with
`(μ : ArithmeticFunction R).pmul f` recovers `g` whenever `f` is completely multiplicative. -/
theorem IsCompletelyMultiplicative.mul_right_moebius_pmul_cancel {R : Type*} [CommRing R]
    {f : ArithmeticFunction R} (hf : f.IsCompletelyMultiplicative) (g : ArithmeticFunction R) :
    (f * g) * (μ : ArithmeticFunction R).pmul f = g := by
  rw [mul_right_comm, hf.mul_moebius_pmul, one_mul]

/-- Every completely multiplicative arithmetic function valued in a ring `R` satisfies the
homogeneous two-step prime-power recurrence `HasPrimePowerRec f 0`. -/
theorem IsCompletelyMultiplicative.hasPrimePowerRec_zero {R : Type*} [Ring R]
    {f : ArithmeticFunction R} (hf : f.IsCompletelyMultiplicative) :
    HasPrimePowerRec f 0 := fun p _ r ↦ by
  rw [_root_.pow_succ', hf.map_mul, Pi.zero_apply, zero_mul, sub_zero]

/-- Over a commutative ring without zero divisors, any injective family of completely
multiplicative arithmetic functions is `R`-linearly independent. -/
theorem IsCompletelyMultiplicative.linearIndependent {ι R : Type*} [CommRing R]
    [NoZeroDivisors R] {G : ι → ArithmeticFunction R}
    (hcm : ∀ i, (G i).IsCompletelyMultiplicative) (hinj : Function.Injective G) :
    LinearIndependent R G :=
  IsMultiplicative.linearIndependent_of_rec (fun i ↦ (hcm i).isMultiplicative)
    (fun i ↦ (hcm i).hasPrimePowerRec_zero) hinj
end ApostolCharacterization

/-! ### Generalized von Mangoldt weights of completely additive functions -/

section AdditiveVonMangoldt
/-- The generalized von Mangoldt weight `Λ_f` attached to an arithmetic function `f`, equal to
`f n.minFac` when `n` is a prime power and `0` otherwise. -/
def additiveVonMangoldt {M : Type*} [Zero M] (f : ArithmeticFunction M) :
    ArithmeticFunction M where
  toFun n := if IsPrimePow n then f n.minFac else 0
  map_zero' := ite_eq_right not_isPrimePow_zero

/-- Definitional unfolding of `ArithmeticFunction.additiveVonMangoldt`. -/
theorem additiveVonMangoldt_def {M : Type*} [Zero M] (f : ArithmeticFunction M) :
    additiveVonMangoldt f =
      ⟨fun n ↦ if IsPrimePow n then f n.minFac else 0, ite_eq_right not_isPrimePow_zero⟩ := by rfl

/-- Pointwise evaluation of `ArithmeticFunction.additiveVonMangoldt f` at `n : ℕ`. -/
@[simp, grind =]
theorem additiveVonMangoldt_apply {M : Type*} [Zero M] (f : ArithmeticFunction M) (n : ℕ) :
    additiveVonMangoldt f n = if IsPrimePow n then f n.minFac else 0 := by rfl

/-- At `1`, `additiveVonMangoldt f 1 = 0`. -/
theorem additiveVonMangoldt_apply_one {M : Type*} [Zero M] (f : ArithmeticFunction M) :
    additiveVonMangoldt f 1 = 0 := by simp [not_isPrimePow_one]

/-- At any positive power `p ^ k` (`k ≠ 0`) of a prime `p`,
`additiveVonMangoldt f (p ^ k) = f p`. -/
theorem additiveVonMangoldt_apply_prime_pow {M : Type*} [Zero M] (f : ArithmeticFunction M)
    {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    additiveVonMangoldt f (p ^ k) = f p := by
  rw [additiveVonMangoldt_apply, ite_eq_left (hp.isPrimePow.pow hk), Nat.pow_minFac hk,
    hp.minFac_eq]

/-- At any prime `p`, `additiveVonMangoldt f p = f p`. -/
theorem additiveVonMangoldt_apply_prime {M : Type*} [Zero M] (f : ArithmeticFunction M)
    {p : ℕ} (hp : p.Prime) :
    additiveVonMangoldt f p = f p := by
  simpa only [_root_.pow_one] using additiveVonMangoldt_apply_prime_pow f hp one_ne_zero

/-- For any completely additive arithmetic function `f` valued in an additive commutative monoid,
summing `additiveVonMangoldt f` over the divisors of `n` recovers `f n`. -/
theorem IsCompletelyAdditive.sum_divisors_additiveVonMangoldt {M : Type*} [AddCommMonoid M]
    {f : ArithmeticFunction M} (hf : f.IsCompletelyAdditive) (n : ℕ) :
    ∑ d ∈ n.divisors, additiveVonMangoldt f d = f n := by
  refine recOnPrimeCoprime ?_ ?_ ?_ n
  · simp
  · intro p k hp
    rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ', _root_.pow_zero,
      additiveVonMangoldt_apply_one, add_zero, hf.map_pow hp.ne_zero k]
    simp [additiveVonMangoldt_apply_prime_pow f hp (Nat.succ_ne_zero _)]
  · intro a b ha1 hb1 hab iha ihb
    simp only [additiveVonMangoldt_apply, ← Finset.sum_filter] at iha ihb ⊢
    rw [Nat.mul_divisors_filter_prime_pow hab, Finset.filter_union,
      Finset.sum_union (Nat.disjoint_divisors_filter_isPrimePow hab), iha, ihb,
      hf.map_mul (by omega) (by omega)]

/-- Over a semiring `R`, every completely additive arithmetic function `f` satisfies
`additiveVonMangoldt f * ζ = f`. -/
theorem IsCompletelyAdditive.additiveVonMangoldt_mul_zeta {R : Type*} [Semiring R]
    {f : ArithmeticFunction R} (hf : f.IsCompletelyAdditive) :
    additiveVonMangoldt f * ζ = f := by
  ext n; rw [coe_mul_zeta_apply, hf.sum_divisors_additiveVonMangoldt]

/-- Over a ring `R`, every completely additive arithmetic function `f` satisfies
`f * μ = additiveVonMangoldt f`. -/
theorem IsCompletelyAdditive.mul_moebius_eq_additiveVonMangoldt {R : Type*} [Ring R]
    {f : ArithmeticFunction R} (hf : f.IsCompletelyAdditive) :
    f * μ = additiveVonMangoldt f := by
  calc
    f * μ = additiveVonMangoldt f * ζ * μ := by rw [hf.additiveVonMangoldt_mul_zeta]
    _ = additiveVonMangoldt f * (ζ * μ) := mul_assoc _ _ _
    _ = additiveVonMangoldt f := by rw [coe_zeta_mul_coe_moebius, mul_one]

/-- Applied to `ArithmeticFunction.log`, `additiveVonMangoldt` recovers the classical von Mangoldt
function `ArithmeticFunction.vonMangoldt`. -/
theorem additiveVonMangoldt_log_eq_vonMangoldt :
    additiveVonMangoldt ArithmeticFunction.log = ArithmeticFunction.vonMangoldt := by
  ext n; rw [additiveVonMangoldt_apply, vonMangoldt_apply]; rfl

/-- Convolving the prime-factor multiplicity function `(Ω : ArithmeticFunction ℤ)` with `μ` yields
the prime-power indicator function. -/
theorem cardFactors_mul_moebius_apply (n : ℕ) :
    ((Ω : ArithmeticFunction ℤ) * μ) n = if IsPrimePow n then 1 else 0 := by
  have hΩ : (Ω : ArithmeticFunction ℤ).IsCompletelyAdditive :=
    isCompletelyAdditive_cardFactors.natCast
  have hmul : (Ω : ArithmeticFunction ℤ) * μ =
      additiveVonMangoldt (Ω : ArithmeticFunction ℤ) :=
    hΩ.mul_moebius_eq_additiveVonMangoldt
  rw [hmul, additiveVonMangoldt_apply]
  split_ifs with hn
  · simp [cardFactors_apply_prime (Nat.minFac_prime hn.ne_one)]
  · rfl
end AdditiveVonMangoldt
end ArithmeticFunction
