module

public import PaperLib.RingTheory.BigCohenMacaulay.Basic
public import PaperLib.RingTheory.Flat.Splinter
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.RegularLocalRing.Normal

/-!
# Direct Summand and Balanced Big Cohen–Macaulay Base Cases and Sharpness Witnesses

This module uses only standard Lean axioms (independent of any megatheorem axioms) and
establishes two
complementary families of theorems supporting André's Direct Summand Theorem and Balanced Big
Cohen–Macaulay Algebra Existence Theorem:

1. **Unconditional (under standard Lean axioms) Direct Summand base cases**:
   * Every commutative regular integral domain `R` of equal characteristic zero (`[Algebra ℚ R]`),
     and in particular every regular local ring of equal characteristic zero and `Polynomial ℚ`,
     splits `R`-linearly out of every injective module-finite commutative `R`-algebra `S`
     (`IsRegularRing.isLinearlySplit_of_ratAlgebra`,
     `IsRegularLocalRing.isLinearlySplit_of_ratAlgebra`,
     `Polynomial.isLinearlySplit_rat_of_finite`).
   * Every discrete valuation ring `R` — in equal characteristic OR mixed characteristic `(0, p)` —
     splits `R`-linearly out of every injective module-finite commutative `R`-algebra `S`
     (`IsDiscreteValuationRing.isLinearlySplit_of_finite`), by passing to the quotient `S ⧸ T` by
     the `R`-torsion ideal `T` (which is finitely generated, torsion-free, and hence free over the
     PID `R`) and descending splitting via `Algebra.IsLinearlySplit.of_tower_left`. Specializing to
     `ℤ_(2)` and `ℤ_[2]` yields concrete mixed-characteristic `(0, 2)` witnesses
     (`Localization.AtPrime.isLinearlySplit_two_int_of_finite`,
     `PadicInt.isLinearlySplit_two_of_finite`).
2. **Unconditional (under standard Lean axioms) balanced big Cohen–Macaulay algebra base cases**:
   Every Cohen–Macaulay local ring, regular local ring, and field unconditionally admits a balanced
   big Cohen–Macaulay algebra (witnessed by `B = R`), with concrete witnesses in characteristic `0`
   (`ℚ`, the complete regular local domain `PowerSeries ℚ`), characteristic `2` (`ZMod 2`), and
   mixed characteristic `(0, 2)` (the complete DVR `ℤ_[2]`).
3. **Hypothesis-sharpness counterexamples on `[Nontrivial]` carriers**:
   * **Non-regular Noetherian integral domain** (`Polynomial.cuspSubring K = K[X², X³] ↪ K[X]`):
     Noetherian, module-finite, and injective, yet not integrally closed, not regular, and not
     linearly split, instantiated in characteristic `0` (`ℚ`) and characteristic `2` (`ZMod 2`).
   * **Non-regular finite commutative ring** (`Ring.zModFourParitySubring ↪ ZMod 4 × ZMod 4`):
     non-reduced, hence not regular, module-finite and injective, yet not linearly split.
   * **Non-finite and non-injective extensions of `ℤ`**: `ℤ ↪ ℚ` (regular base, injective, not
     finite, not split) and `ℤ → ZMod 2` (regular base, finite, not injective, not split).
   * **Non-Noetherian local domain** (`Localization.AtPrime (MvPolynomial.homogMaxIdeal ℕ ℚ)`):
     local integral domain that is not Noetherian and admits no balanced big Cohen–Macaulay
     module or algebra.
   * **Non-domain complete Noetherian local ring**
     (`T := TrivSqZeroExt ℤ_[2] (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2])`): `𝔪`-adically complete,
     Noetherian, local, mixed-characteristic `(0, 2)`, not a domain, not balanced big Cohen–Macaulay
     over itself, admitting no injective balanced big Cohen–Macaulay `T`-algebra `B` (yet still
     admitting the non-injective balanced big Cohen–Macaulay `T`-algebra `B = ℤ_[2]`).

## Main declarations

* `IsRegularRing.isLinearlySplit_of_ratAlgebra`,
  `IsRegularLocalRing.isLinearlySplit_of_ratAlgebra`, `Polynomial.isLinearlySplit_rat_of_finite`,
  `IsDiscreteValuationRing.isLinearlySplit_of_finite`,
  `Localization.AtPrime.isLinearlySplit_two_int_of_finite`,
  `PadicInt.isLinearlySplit_two_of_finite`: equal-characteristic-zero and arbitrary-characteristic
  DVR Direct Summand base cases.
* `TauCeti.Ring.IsCohenMacaulay.exists_balancedBigCohenMacaulay_algebra`,
  `IsRegularLocalRing.exists_balancedBigCohenMacaulay_algebra`,
  `Field.exists_balancedBigCohenMacaulay_algebra`, `Rat.exists_balancedBigCohenMacaulay_algebra`,
  `ZMod.exists_balancedBigCohenMacaulay_algebra_two`,
  `PowerSeries.exists_balancedBigCohenMacaulay_algebra_rat`,
  `PadicInt.exists_balancedBigCohenMacaulay_algebra_two`: balanced big Cohen–Macaulay algebra
  base cases across characteristics `0`, `2`, and `(0, 2)`.
* `Polynomial.cuspSubring`, `Polynomial.cuspSubring_def`, `Polynomial.mem_cuspSubring_iff`,
  `Polynomial.nontrivial_cuspSubring`, `Polynomial.isDomain_cuspSubring`,
  `Polynomial.isNoetherianRing_cuspSubring`, `Polynomial.finite_cuspSubring`,
  `Polynomial.not_isLinearlySplit_cuspSubring`, `Polynomial.not_isIntegrallyClosed_cuspSubring`,
  `Polynomial.not_isRegularRing_cuspSubring`,
  `Polynomial.sharpness_not_isRegularRing_cuspSubring_rat`,
  `Polynomial.sharpness_not_isRegularRing_cuspSubring_zmod_two`: Noetherian non-regular integral
  domain sharpness counterexamples (`K[X², X³] ↪ K[X]`).
* `Ring.not_isRegularRing_zModFourParitySubring`,
  `Ring.sharpness_not_isRegularRing_zModFourParitySubring`, `Rat.not_finite_int`,
  `Rat.sharpness_not_finite_int`, `ZMod.sharpness_not_injective_int_two`: finite non-regular,
  non-finite, and non-injective sharpness counterexamples for the Direct Summand Theorem.
* `MvPolynomial.homogMaxIdeal`, `MvPolynomial.homogMaxIdeal_def`,
  `MvPolynomial.mem_homogMaxIdeal_iff`, `MvPolynomial.isMaximal_homogMaxIdeal`,
  `MvPolynomial.not_isNoetherianRing_localization_nat_rat`,
  `MvPolynomial.not_exists_balancedBigCohenMacaulay_module_localization_nat_rat`,
  `MvPolynomial.not_exists_balancedBigCohenMacaulay_localization_nat_rat`: non-Noetherian local
  domain sharpness counterexample for balanced big Cohen–Macaulay module and algebra existence.
* `TrivSqZeroExt.isAdicComplete_padicInt_two`, `TrivSqZeroExt.not_isDomain_padicInt_two`,
  `TrivSqZeroExt.not_isBalancedBigCohenMacaulay_padicInt_two`,
  `TrivSqZeroExt.not_injective_of_isBalancedBigCohenMacaulay_padicInt_two`,
  `TrivSqZeroExt.exists_balancedBigCohenMacaulay_algebra_padicInt_two`: non-domain complete
  Noetherian local ring sharpness counterexample in mixed characteristic `(0, 2)`.
-/

@[expose] public section

open scoped Polynomial Pointwise

universe u v

/-! ### Section 1: Under standard Lean axioms, equal-characteristic-zero and DVR Direct Summand
base cases -/

section DirectSummandBaseCases

/-- **Equal-characteristic-zero Direct Summand Theorem for regular domains.** For every commutative
regular integral domain `R` equipped with a `ℚ`-algebra structure and every module-finite
commutative `R`-algebra `S` with injective structure map `algebraMap R S`, `S` is `R`-linearly
split. -/
theorem IsRegularRing.isLinearlySplit_of_ratAlgebra
    (R : Type u) (S : Type v) [CommRing R] [IsRegularRing R] [IsDomain R] [Algebra ℚ R]
    [CommRing S] [Algebra R S] [Module.Finite R S] (hinj : Function.Injective (algebraMap R S)) :
    Algebra.IsLinearlySplit R S := by
  have : IsIntegrallyClosed R := TauCeti.IsRegularRing.isIntegrallyClosed R
  exact Algebra.isLinearlySplit_of_isIntegrallyClosed_of_ratAlgebra R S hinj

/-- **Equal-characteristic-zero Direct Summand Theorem for regular local rings.** Every regular
local ring `R` equipped with a `ℚ`-algebra structure splits `R`-linearly out of every injective
module-finite commutative `R`-algebra `S`. -/
theorem IsRegularLocalRing.isLinearlySplit_of_ratAlgebra
    (R : Type u) (S : Type v) [CommRing R] [IsRegularLocalRing R] [Algebra ℚ R]
    [CommRing S] [Algebra R S] [Module.Finite R S] (hinj : Function.Injective (algebraMap R S)) :
    Algebra.IsLinearlySplit R S := by
  have : IsRegularRing R := TauCeti.isRegularRing_of_isRegularLocalRing
  have : IsDomain R := TauCeti.IsRegularLocalRing.isDomain
  exact IsRegularRing.isLinearlySplit_of_ratAlgebra R S hinj

/-- Concrete `[Nontrivial]` equal-characteristic-zero 1-dimensional regular Direct Summand base
case: every injective module-finite commutative `ℚ[X]`-algebra `S` is `ℚ[X]`-linearly split. -/
theorem Polynomial.isLinearlySplit_rat_of_finite
    (S : Type v) [CommRing S] [Algebra ℚ[X] S] [Module.Finite ℚ[X] S]
    (hinj : Function.Injective (algebraMap ℚ[X] S)) :
    Algebra.IsLinearlySplit ℚ[X] S :=
  IsRegularRing.isLinearlySplit_of_ratAlgebra ℚ[X] S hinj

/-- **Direct Summand Theorem for discrete valuation rings (all characteristics).** For every
discrete valuation ring `R` (equal characteristic or mixed characteristic `(0, p)`) and every
module-finite commutative `R`-algebra `S` with injective `algebraMap R S`, `S` is `R`-linearly
split. -/
theorem IsDiscreteValuationRing.isLinearlySplit_of_finite
    (R : Type u) (S : Type v) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [Algebra R S] [Module.Finite R S] (hinj : Function.Injective (algebraMap R S)) :
    Algebra.IsLinearlySplit R S := by
  let T : Ideal S :=
    { carrier := {s : S | ∃ r ∈ nonZeroDivisors R, r • s = 0}
      zero_mem' := ⟨1, Submonoid.one_mem _, one_smul R 0⟩
      add_mem' := by
        rintro x y ⟨r₁, hr₁, hx⟩ ⟨r₂, hr₂, hy⟩
        refine ⟨r₁ * r₂, mul_mem hr₁ hr₂, ?_⟩
        rw [smul_add, mul_comm r₁ r₂, mul_smul, hx, smul_zero, zero_add,
          mul_comm r₂ r₁, mul_smul, hy, smul_zero]
      smul_mem' := by
        rintro s x ⟨r, hr, hx⟩
        refine ⟨r, hr, ?_⟩
        change r • (s * x) = 0
        rw [← Algebra.mul_smul_comm, hx, mul_zero] }
  have hinjQ : Function.Injective (algebraMap R (S ⧸ T)) := by
    intro a b hab
    have hsub : algebraMap R S (a - b) ∈ T := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
      change algebraMap R (S ⧸ T) a - algebraMap R (S ⧸ T) b = 0
      exact sub_eq_zero.mpr hab
    obtain ⟨r, hr, hmul⟩ := hsub
    have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
    have hEq : algebraMap R S (r * (a - b)) = algebraMap R S 0 := by
      rw [map_mul, ← Algebra.smul_def, hmul, map_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hinj hEq)).resolve_left hr0)
  have : Nontrivial (S ⧸ T) := hinjQ.nontrivial
  have : Module.Finite R (S ⧸ T) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R T).toLinearMap Ideal.Quotient.mk_surjective
  have : Module.IsTorsionFree R (S ⧸ T) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r q hq ↦ ?_
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [← Ideal.Quotient.mkₐ_eq_mk R T, ← map_smul, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem] at hq
      obtain ⟨r', hr', hrr'⟩ := hq
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact ⟨r' * r, mul_mem hr' (mem_nonZeroDivisors_of_ne_zero hr), by rwa [mul_smul]⟩
  have : Module.Free R (S ⧸ T) := Module.free_of_finite_type_torsion_free'
  have : Algebra.IsLinearlySplit R (S ⧸ T) :=
    IsLocalRing.isLinearlySplit_of_free_of_finite R (S ⧸ T)
  exact Algebra.IsLinearlySplit.of_tower_left R S (S ⧸ T)

/-- Concrete mixed-characteristic `(0, 2)` DVR Direct Summand witness: every injective module-finite
commutative `ℤ_(2)`-algebra `S` is `ℤ_(2)`-linearly split. -/
theorem Localization.AtPrime.isLinearlySplit_two_int_of_finite
    (S : Type v) [CommRing S] [Algebra (Localization.AtPrime (Ideal.span {(2 : ℤ)})) S]
    [Module.Finite (Localization.AtPrime (Ideal.span {(2 : ℤ)})) S]
    (hinj : Function.Injective (algebraMap (Localization.AtPrime (Ideal.span {(2 : ℤ)})) S)) :
    Algebra.IsLinearlySplit (Localization.AtPrime (Ideal.span {(2 : ℤ)})) S := by
  have hne : Ideal.span {(2 : ℤ)} ≠ ⊥ := by
    intro hbot
    have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := hbot ▸ Ideal.mem_span_singleton_self (2 : ℤ)
    exact (by decide : (2 : ℤ) ≠ 0) (Ideal.mem_bot.mp h2)
  have : IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {(2 : ℤ)})) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ hne _
  exact IsDiscreteValuationRing.isLinearlySplit_of_finite
    (Localization.AtPrime (Ideal.span {(2 : ℤ)})) S hinj

/-- Concrete complete mixed-characteristic `(0, 2)` DVR Direct Summand witness: every injective
module-finite commutative `ℤ_[2]`-algebra `S` is `ℤ_[2]`-linearly split. -/
theorem PadicInt.isLinearlySplit_two_of_finite
    (S : Type v) [CommRing S] [Algebra ℤ_[2] S] [Module.Finite ℤ_[2] S]
    (hinj : Function.Injective (algebraMap ℤ_[2] S)) :
    Algebra.IsLinearlySplit ℤ_[2] S :=
  IsDiscreteValuationRing.isLinearlySplit_of_finite ℤ_[2] S hinj

end DirectSummandBaseCases

/-! ### Section 2: Under standard Lean axioms, balanced big Cohen–Macaulay algebra base cases -/

section BalancedBCMAlgebraBaseCases

/-- Every Cohen–Macaulay local ring `R : Type u` unconditionally admits a balanced big
Cohen–Macaulay `R`-algebra, witnessed by `B = R`. -/
theorem TauCeti.Ring.IsCohenMacaulay.exists_balancedBigCohenMacaulay_algebra
    (R : Type u) [CommRing R] [IsLocalRing R] [TauCeti.Ring.IsCohenMacaulay R] :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B),
      Module.IsBalancedBigCohenMacaulay R B :=
  ⟨R, inferInstance, inferInstance, TauCeti.Ring.IsCohenMacaulay.isBalancedBigCohenMacaulay_self⟩

/-- Every regular local ring `R : Type u` unconditionally admits a balanced big Cohen–Macaulay
`R`-algebra, witnessed by `B = R`. -/
theorem IsRegularLocalRing.exists_balancedBigCohenMacaulay_algebra
    (R : Type u) [CommRing R] [IsRegularLocalRing R] :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B),
      Module.IsBalancedBigCohenMacaulay R B :=
  ⟨R, inferInstance, inferInstance, IsRegularLocalRing.isBalancedBigCohenMacaulay_self⟩

/-- Every field `K : Type u` unconditionally admits a balanced big Cohen–Macaulay `K`-algebra,
witnessed by `B = K`. -/
theorem Field.exists_balancedBigCohenMacaulay_algebra (K : Type u) [Field K] :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra K B),
      Module.IsBalancedBigCohenMacaulay K B :=
  ⟨K, inferInstance, inferInstance, Field.isBalancedBigCohenMacaulay K K⟩

/-- Concrete characteristic-`0` witness: `ℚ` unconditionally admits a balanced big Cohen–Macaulay
`ℚ`-algebra. -/
theorem Rat.exists_balancedBigCohenMacaulay_algebra :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℚ B),
      Module.IsBalancedBigCohenMacaulay ℚ B :=
  Field.exists_balancedBigCohenMacaulay_algebra ℚ

/-- Concrete characteristic-`2` witness: `ZMod 2` unconditionally admits a balanced big
Cohen–Macaulay `ZMod 2`-algebra. -/
theorem ZMod.exists_balancedBigCohenMacaulay_algebra_two :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra (ZMod 2) B),
      Module.IsBalancedBigCohenMacaulay (ZMod 2) B :=
  Field.exists_balancedBigCohenMacaulay_algebra (ZMod 2)

/-- Concrete equal-characteristic-`0` complete Noetherian local domain witness: `PowerSeries ℚ`
unconditionally admits a balanced big Cohen–Macaulay algebra. -/
theorem PowerSeries.exists_balancedBigCohenMacaulay_algebra_rat :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra (PowerSeries ℚ) B),
      Module.IsBalancedBigCohenMacaulay (PowerSeries ℚ) B :=
  ⟨PowerSeries ℚ, inferInstance, inferInstance,
    IsDiscreteValuationRing.isBalancedBigCohenMacaulay_self⟩

/-- Concrete mixed-characteristic-`(0, 2)` complete Noetherian local domain witness: the `2`-adic
integers `ℤ_[2]` unconditionally admit a balanced big Cohen–Macaulay algebra. -/
theorem PadicInt.exists_balancedBigCohenMacaulay_algebra_two :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℤ_[2] B),
      Module.IsBalancedBigCohenMacaulay ℤ_[2] B :=
  ⟨ℤ_[2], inferInstance, inferInstance,
    IsDiscreteValuationRing.isBalancedBigCohenMacaulay_self⟩

end BalancedBCMAlgebraBaseCases

/-! ### Section 3: Under standard Lean axioms, hypothesis-sharpness counterexamples -/

section CuspSubringSharpness

/-- The cusp subring `K[X², X³] = {f ∈ K[X] | f.coeff 1 = 0}` inside `K[X]`, a non-normal
(hence non-regular) integral domain over any domain `K`. -/
def Polynomial.cuspSubring (K : Type u) [CommRing K] : Subring K[X] where
  carrier := {f : K[X] | f.coeff 1 = 0}
  mul_mem' {a b} (ha : a.coeff 1 = 0) (hb : b.coeff 1 = 0) := by
    change (a * b).coeff 1 = 0
    rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]
    simp [ha, hb]
  one_mem' := by
    change (1 : K[X]).coeff 1 = 0
    rw [Polynomial.coeff_one]
    simp
  add_mem' {a b} (ha : a.coeff 1 = 0) (hb : b.coeff 1 = 0) := by
    change (a + b).coeff 1 = 0
    rw [Polynomial.coeff_add, ha, hb, add_zero]
  zero_mem' := by
    change (0 : K[X]).coeff 1 = 0
    simp
  neg_mem' {a} (ha : a.coeff 1 = 0) := by
    change (-a).coeff 1 = 0
    rw [Polynomial.coeff_neg, ha, neg_zero]

/-- Carrier set of `Polynomial.cuspSubring K`. -/
lemma Polynomial.cuspSubring_def (K : Type u) [CommRing K] :
    (Polynomial.cuspSubring K : Set K[X]) = {f : K[X] | f.coeff 1 = 0} :=
  rfl

/-- Membership in `Polynomial.cuspSubring K` means the degree-`1` coefficient vanishes. -/
@[simp, grind =]
theorem Polynomial.mem_cuspSubring_iff {K : Type u} [CommRing K] {f : K[X]} :
    f ∈ Polynomial.cuspSubring K ↔ f.coeff 1 = 0 :=
  Iff.rfl

namespace Polynomial

/-- `Polynomial.cuspSubring K` is nontrivial whenever `K` is nontrivial. -/
instance nontrivial_cuspSubring (K : Type u) [CommRing K] [Nontrivial K] :
    Nontrivial (cuspSubring K) :=
  ⟨⟨0, 1, fun h ↦ one_ne_zero (congrArg Subtype.val h).symm⟩⟩

/-- `Polynomial.cuspSubring K` is an integral domain whenever `K` is an integral domain. -/
instance isDomain_cuspSubring (K : Type u) [CommRing K] [IsDomain K] :
    IsDomain (cuspSubring K) :=
  (cuspSubring K).subtype_injective.isDomain (cuspSubring K).subtype

/-- `Polynomial.cuspSubring K` is a Noetherian ring whenever `K` is a Noetherian ring, since it is
finitely generated as a `K`-algebra by `X²` and `X³`. -/
instance isNoetherianRing_cuspSubring (K : Type u) [CommRing K] [IsNoetherianRing K] :
    IsNoetherianRing (cuspSubring K) := by
  classical
  let S : Subalgebra K K[X] :=
    { cuspSubring K with
      algebraMap_mem' := fun c ↦ by
        change (C c).coeff 1 = 0
        rw [coeff_C]
        simp }
  have hgen : Algebra.adjoin K ({X ^ 2, X ^ 3} : Set K[X]) = S := by
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      intro f hf
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl
      · change ((X : K[X]) ^ 2).coeff 1 = 0
        simp [coeff_X_pow]
      · change ((X : K[X]) ^ 3).coeff 1 = 0
        simp [coeff_X_pow]
    · have hpow : ∀ n : ℕ, n ≠ 1 →
          (X : K[X]) ^ n ∈
            Algebra.adjoin K ({X ^ 2, X ^ 3} : Set K[X]) := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro hn
          match n with
          | 0 => simp
          | 1 => exact (hn rfl).elim
          | 2 => exact Algebra.subset_adjoin (by simp)
          | 3 => exact Algebra.subset_adjoin (by simp)
          | k + 4 =>
            have hmul : (X : K[X]) ^ (k + 4) =
                X ^ 2 * X ^ (k + 2) := by ring
            rw [hmul]
            exact mul_mem (Algebra.subset_adjoin (by simp)) (ih (k + 2) (by omega) (by omega))
      intro f hf
      rw [f.as_sum_support_C_mul_X_pow]
      refine sum_mem fun i hi ↦ ?_
      have hi1 : i ≠ 1 := fun h1 ↦ by
        rw [mem_support_iff, h1] at hi
        exact hi hf
      exact mul_mem (Subalgebra.algebraMap_mem _ (f.coeff i)) (hpow i hi1)
  have hfg : S.FG := ⟨{X ^ 2, X ^ 3}, by simpa using hgen⟩
  have : IsNoetherianRing S := isNoetherianRing_of_fg hfg
  let e : S ≃+* cuspSubring K :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact isNoetherianRing_of_ringEquiv S e

end Polynomial

/-- `K[X]` is a finitely generated module over `Polynomial.cuspSubring K`, generated by `{1, X}`. -/
theorem Polynomial.finite_cuspSubring (K : Type u) [CommRing K] :
    Module.Finite (Polynomial.cuspSubring K) K[X] := by
  classical
  refine Module.finite_def.mpr ⟨{(1 : K[X]), Polynomial.X}, ?_⟩
  rw [eq_top_iff]
  intro f _
  let c : Polynomial.cuspSubring K := ⟨Polynomial.C (f.coeff 1), by
    rw [Polynomial.mem_cuspSubring_iff, Polynomial.coeff_C]
    simp⟩
  let g : Polynomial.cuspSubring K := ⟨f - Polynomial.C (f.coeff 1) * Polynomial.X, by
    rw [Polynomial.mem_cuspSubring_iff, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X]
    simp⟩
  have hdecomp : f = g • (1 : K[X]) + c • Polynomial.X := by
    change f = (f - Polynomial.C (f.coeff 1) * Polynomial.X) * 1 +
      Polynomial.C (f.coeff 1) * Polynomial.X
    ring
  rw [hdecomp]
  refine Submodule.add_mem _ (Submodule.smul_mem _ g ?_) (Submodule.smul_mem _ c ?_)
  · exact Submodule.subset_span (by simp)
  · exact Submodule.subset_span (by simp)

private lemma cuspSubring_not_exists_mul_X_sq_eq_X_cube {K : Type u} [CommRing K] [IsDomain K]
    (r : Polynomial.cuspSubring K) (hr : (r : K[X]) * Polynomial.X ^ 2 = Polynomial.X ^ 3) :
    False := by
  have hX2 : (Polynomial.X : K[X]) ^ 2 ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
  have hrX : (r : K[X]) = Polynomial.X := by
    apply mul_right_cancel₀ hX2
    rw [hr, pow_succ']
  have h1 : (Polynomial.X : K[X]).coeff 1 = 0 := by
    rw [← hrX]
    exact Polynomial.mem_cuspSubring_iff.mp r.2
  rw [Polynomial.coeff_X_one] at h1
  exact one_ne_zero h1

/-- Over any integral domain `K`, the module-finite domain inclusion
`Polynomial.cuspSubring K ↪ K[X]` is not linearly split. -/
theorem Polynomial.not_isLinearlySplit_cuspSubring (K : Type u) [CommRing K] [IsDomain K] :
    ¬ Algebra.IsLinearlySplit (Polynomial.cuspSubring K) K[X] := by
  intro hsplit
  let φ := Algebra.IsLinearlySplit.retraction (Polynomial.cuspSubring K) K[X]
  let x2 : Polynomial.cuspSubring K := ⟨Polynomial.X ^ 2, by
    rw [Polynomial.mem_cuspSubring_iff, Polynomial.coeff_X_pow]
    simp⟩
  let x3 : Polynomial.cuspSubring K := ⟨Polynomial.X ^ 3, by
    rw [Polynomial.mem_cuspSubring_iff, Polynomial.coeff_X_pow]
    simp⟩
  have hrel : x2 • (Polynomial.X : K[X]) = algebraMap (Polynomial.cuspSubring K) K[X] x3 := by
    change (Polynomial.X : K[X]) ^ 2 * Polynomial.X = Polynomial.X ^ 3
    ring
  have hret : x2 * φ Polynomial.X = x3 := by
    rw [← smul_eq_mul, ← map_smul, hrel, Algebra.IsLinearlySplit.retraction_algebraMap]
  have hval : (φ Polynomial.X : K[X]) * Polynomial.X ^ 2 = Polynomial.X ^ 3 := by
    have := congrArg Subtype.val hret
    change (Polynomial.X : K[X]) ^ 2 * (φ Polynomial.X : K[X]) = Polynomial.X ^ 3 at this
    rwa [mul_comm] at this
  exact cuspSubring_not_exists_mul_X_sq_eq_X_cube (φ Polynomial.X) hval

/-- Over any integral domain `K`, the cusp subring `Polynomial.cuspSubring K` is not integrally
closed in its fraction field. -/
theorem Polynomial.not_isIntegrallyClosed_cuspSubring (K : Type u) [CommRing K] [IsDomain K] :
    ¬ IsIntegrallyClosed (Polynomial.cuspSubring K) := by
  intro hic
  let R := Polynomial.cuspSubring K
  let x2 : R := ⟨Polynomial.X ^ 2, by
    rw [Polynomial.mem_cuspSubring_iff, Polynomial.coeff_X_pow]
    simp⟩
  let x3 : R := ⟨Polynomial.X ^ 3, by
    rw [Polynomial.mem_cuspSubring_iff, Polynomial.coeff_X_pow]
    simp⟩
  have hx2_ne : x2 ≠ 0 := fun h ↦
    pow_ne_zero 2 (Polynomial.X_ne_zero (R := K)) (congrArg Subtype.val h)
  let z : FractionRing R := algebraMap R (FractionRing R) x3 / algebraMap R (FractionRing R) x2
  have hx2_frac_ne : algebraMap R (FractionRing R) x2 ≠ 0 :=
    (map_ne_zero_iff (algebraMap R (FractionRing R))
      (IsFractionRing.injective R (FractionRing R))).mpr hx2_ne
  have hz_sq : z ^ 2 = algebraMap R (FractionRing R) x2 := by
    have hcube : x3 ^ 2 = x2 ^ 3 := Subtype.ext (by
      change ((Polynomial.X : K[X]) ^ 3) ^ 2 = ((Polynomial.X : K[X]) ^ 2) ^ 3
      ring)
    dsimp only [z]
    rw [div_pow, ← map_pow, hcube, map_pow, pow_succ,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hx2_frac_ne)]
  have hz_int : IsIntegral R z := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C x2, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C x2 (by decide)
    · simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hz_sq]
  obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff (FractionRing R)).mp hic hz_int
  have hmul : r * x2 = x3 := by
    apply IsFractionRing.injective R (FractionRing R)
    rw [map_mul, hr]
    dsimp only [z]
    exact div_mul_cancel₀ _ hx2_frac_ne
  exact cuspSubring_not_exists_mul_X_sq_eq_X_cube r (congrArg Subtype.val hmul)

/-- Over any integral domain `K`, the cusp subring `Polynomial.cuspSubring K` is not a regular
ring. -/
theorem Polynomial.not_isRegularRing_cuspSubring (K : Type u) [CommRing K] [IsDomain K] :
    ¬ IsRegularRing (Polynomial.cuspSubring K) := fun hreg ↦
  Polynomial.not_isIntegrallyClosed_cuspSubring K
    (@TauCeti.IsRegularRing.isIntegrallyClosed (Polynomial.cuspSubring K) _ hreg)

/-- Characteristic-`0` sharpness witness for the regularity hypothesis in the Direct Summand
Theorem: `ℚ[X², X³] ↪ ℚ[X]` is an injective module-finite domain extension over a Noetherian
non-regular integral domain that fails to split linearly. -/
theorem Polynomial.sharpness_not_isRegularRing_cuspSubring_rat :
    IsNoetherianRing (Polynomial.cuspSubring ℚ) ∧
      ¬ IsRegularRing (Polynomial.cuspSubring ℚ) ∧
      Module.Finite (Polynomial.cuspSubring ℚ) ℚ[X] ∧
      Function.Injective (algebraMap (Polynomial.cuspSubring ℚ) ℚ[X]) ∧
      ¬ Algebra.IsLinearlySplit (Polynomial.cuspSubring ℚ) ℚ[X] :=
  ⟨inferInstance, Polynomial.not_isRegularRing_cuspSubring ℚ, Polynomial.finite_cuspSubring ℚ,
    (Polynomial.cuspSubring ℚ).subtype_injective,
    Polynomial.not_isLinearlySplit_cuspSubring ℚ⟩

/-- Characteristic-`2` sharpness witness for the regularity hypothesis in the Direct Summand
Theorem: `(ZMod 2)[X², X³] ↪ (ZMod 2)[X]` is an injective module-finite domain extension over a
Noetherian non-regular integral domain that fails to split linearly. -/
theorem Polynomial.sharpness_not_isRegularRing_cuspSubring_zmod_two :
    IsNoetherianRing (Polynomial.cuspSubring (ZMod 2)) ∧
      ¬ IsRegularRing (Polynomial.cuspSubring (ZMod 2)) ∧
      Module.Finite (Polynomial.cuspSubring (ZMod 2)) (ZMod 2)[X] ∧
      Function.Injective (algebraMap (Polynomial.cuspSubring (ZMod 2)) (ZMod 2)[X]) ∧
      ¬ Algebra.IsLinearlySplit (Polynomial.cuspSubring (ZMod 2)) (ZMod 2)[X] :=
  ⟨inferInstance, Polynomial.not_isRegularRing_cuspSubring (ZMod 2),
    Polynomial.finite_cuspSubring (ZMod 2), (Polynomial.cuspSubring (ZMod 2)).subtype_injective,
    Polynomial.not_isLinearlySplit_cuspSubring (ZMod 2)⟩

end CuspSubringSharpness

section FiniteAndIntSharpness

/-- The finite commutative ring `Ring.zModFourParitySubring` is not reduced (having the nonzero
nilpotent element `(2, 2)`), hence is not a regular ring. -/
theorem Ring.not_isRegularRing_zModFourParitySubring :
    ¬ IsRegularRing Ring.zModFourParitySubring := by
  intro hreg
  have hred : IsReduced Ring.zModFourParitySubring :=
    @TauCeti.IsRegularRing.isReduced Ring.zModFourParitySubring _ hreg
  let a : Ring.zModFourParitySubring := ⟨(2, 2), rfl⟩
  have ha2 : a ^ 2 = 0 := Subtype.ext (by decide)
  have ha0 : a = 0 := hred.eq_zero a ⟨2, ha2⟩
  exact (by decide : (2 : ZMod 4) ≠ 0) (congrArg (fun x ↦ x.1.1) ha0)

/-- Finite-ring sharpness witness for the regularity hypothesis in the Direct Summand Theorem:
`Ring.zModFourParitySubring ↪ ZMod 4 × ZMod 4` is injective and module-finite over a non-regular
finite commutative ring yet not linearly split. -/
theorem Ring.sharpness_not_isRegularRing_zModFourParitySubring :
    ¬ IsRegularRing Ring.zModFourParitySubring ∧
      Module.Finite Ring.zModFourParitySubring (ZMod 4 × ZMod 4) ∧
      Function.Injective (algebraMap Ring.zModFourParitySubring (ZMod 4 × ZMod 4)) ∧
      ¬ Algebra.IsLinearlySplit Ring.zModFourParitySubring (ZMod 4 × ZMod 4) :=
  ⟨Ring.not_isRegularRing_zModFourParitySubring, ⟨⟨Finset.univ, by simp⟩⟩,
    Ring.zModFourParitySubring.subtype_injective,
    Algebra.not_isLinearlySplit_zModFourParitySubring⟩

/-- `ℚ` is not a finitely generated `ℤ`-module. -/
theorem Rat.not_finite_int : ¬ Module.Finite ℤ ℚ := by
  intro hfin
  obtain ⟨s, hs⟩ := Module.finite_def.mp hfin
  let D : ℕ := ∏ q ∈ s, q.den
  have hD_pos : 0 < D := Finset.prod_pos fun q _ ↦ q.den_pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let M : Submodule ℤ ℚ :=
    { carrier := {x : ℚ | ∃ z : ℤ, (D : ℚ) * x = z}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro x y ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
        exact ⟨z₁ + z₂, by rw [mul_add, hz₁, hz₂, Int.cast_add]⟩
      smul_mem' := by
        rintro n x ⟨z, hz⟩
        refine ⟨n * z, ?_⟩
        rw [zsmul_eq_mul, mul_left_comm, hz, Int.cast_mul] }
  have hs_le : Submodule.span ℤ (s : Set ℚ) ≤ M := by
    rw [Submodule.span_le]
    intro q hq
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun x : ℚ ↦ x.den) hq
    refine ⟨(k : ℤ) * q.num, ?_⟩
    dsimp only [D]
    rw [hk, Nat.cast_mul, mul_assoc, mul_comm (k : ℚ), ← mul_assoc, mul_comm (q.den : ℚ) q,
      Rat.mul_den_eq_num, mul_comm, Int.cast_mul, Int.cast_natCast]
  have htop : M = ⊤ := eq_top_iff.mpr (hs ▸ hs_le)
  have hhalf : ((2 * D : ℕ) : ℚ)⁻¹ ∈ M := htop ▸ Submodule.mem_top
  obtain ⟨z, hz⟩ := hhalf
  have h2z : (2 : ℚ) * (z : ℚ) = 1 := by
    rw [← hz]
    push_cast
    field_simp [hD_ne]
  have h2z_int : (2 : ℤ) * z = 1 := by
    exact_mod_cast h2z
  omega

/-- Sharpness witness for the module-finiteness hypothesis in the Direct Summand Theorem: `ℤ` is
regular and `algebraMap ℤ ℚ` is injective, yet `ℚ` is not finite over `ℤ` and not `ℤ`-linearly
split. -/
theorem Rat.sharpness_not_finite_int :
    IsRegularRing ℤ ∧
      Function.Injective (algebraMap ℤ ℚ) ∧
      ¬ Module.Finite ℤ ℚ ∧
      ¬ Algebra.IsLinearlySplit ℤ ℚ :=
  ⟨inferInstance, Int.cast_injective, Rat.not_finite_int, Rat.not_isLinearlySplit_int⟩

/-- Sharpness witness for the injectivity hypothesis in the Direct Summand Theorem: `ℤ` is regular
and `ZMod 2` is module-finite over `ℤ`, yet `algebraMap ℤ (ZMod 2)` is not injective and `ZMod 2`
is not `ℤ`-linearly split. -/
theorem ZMod.sharpness_not_injective_int_two :
    IsRegularRing ℤ ∧
      Module.Finite ℤ (ZMod 2) ∧
      ¬ Function.Injective (algebraMap ℤ (ZMod 2)) ∧
      ¬ Algebra.IsLinearlySplit ℤ (ZMod 2) := by
  have hnotinj : ¬ Function.Injective (algebraMap ℤ (ZMod 2)) := fun hinj ↦ by
    have h20 : algebraMap ℤ (ZMod 2) 2 = algebraMap ℤ (ZMod 2) 0 := by decide
    exact (by decide : (2 : ℤ) ≠ 0) (hinj h20)
  refine ⟨inferInstance, ⟨⟨Finset.univ, by simp⟩⟩, hnotinj, fun hsplit ↦ hnotinj ?_⟩
  exact @Algebra.IsLinearlySplit.algebraMap_injective ℤ (ZMod 2) _ _ _ hsplit

end FiniteAndIntSharpness

section NonNoetherianSharpness

/-- The homogeneous ideal `(X_i)_{i ∈ σ}` in `MvPolynomial σ R`, defined as the kernel of
evaluation at `0`. Over a field `K`, it is a maximal ideal (`MvPolynomial.isMaximal_homogMaxIdeal`).
-/
noncomputable def MvPolynomial.homogMaxIdeal (σ : Type u) (R : Type v) [CommSemiring R] :
    Ideal (MvPolynomial σ R) :=
  RingHom.ker (MvPolynomial.eval (fun _ : σ ↦ (0 : R)))

/-- Defining equation for `MvPolynomial.homogMaxIdeal`. -/
lemma MvPolynomial.homogMaxIdeal_def (σ : Type u) (R : Type v) [CommSemiring R] :
    MvPolynomial.homogMaxIdeal σ R = RingHom.ker (MvPolynomial.eval (fun _ : σ ↦ (0 : R))) :=
  rfl

/-- Membership in `MvPolynomial.homogMaxIdeal σ R` means vanishing at the zero assignment. -/
@[simp, grind =]
theorem MvPolynomial.mem_homogMaxIdeal_iff {σ : Type u} {R : Type v} [CommSemiring R]
    {f : MvPolynomial σ R} :
    f ∈ MvPolynomial.homogMaxIdeal σ R ↔ MvPolynomial.eval (fun _ : σ ↦ (0 : R)) f = 0 :=
  Iff.rfl

namespace MvPolynomial

/-- Over any field `K`, `MvPolynomial.homogMaxIdeal σ K` is a maximal (hence prime) ideal of
`MvPolynomial σ K`. -/
instance isMaximal_homogMaxIdeal (σ : Type u) (K : Type v) [Field K] :
    (homogMaxIdeal σ K).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (eval (fun _ : σ ↦ (0 : K)))
    fun q ↦ ⟨C q, eval_C q⟩

end MvPolynomial

/-- The localization of `ℚ[X₀, X₁, …]` at `MvPolynomial.homogMaxIdeal ℕ ℚ` is a local integral
domain that is not Noetherian. -/
theorem MvPolynomial.not_isNoetherianRing_localization_nat_rat :
    ¬ IsNoetherianRing (Localization.AtPrime (MvPolynomial.homogMaxIdeal ℕ ℚ)) := by
  classical
  set P := MvPolynomial.homogMaxIdeal ℕ ℚ
  set R := Localization.AtPrime P
  intro hnoeth
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (IsLocalRing.maximalIdeal R))
  have hrep : ∀ x ∈ s, ∃ (f : MvPolynomial ℕ ℚ) (u : P.primeCompl),
      x = IsLocalization.mk' R f u ∧ f ∈ P := by
    intro x hx
    obtain ⟨⟨f, u⟩, hxu⟩ := IsLocalization.mk'_surjective P.primeCompl x
    change IsLocalization.mk' R f u = x at hxu
    refine ⟨f, u, hxu.symm, ?_⟩
    have hx_max : x ∈ IsLocalRing.maximalIdeal R := by
      rw [← hs]
      exact Ideal.subset_span hx
    have hf_max : algebraMap (MvPolynomial ℕ ℚ) R f ∈ IsLocalRing.maximalIdeal R := by
      have hmul : algebraMap (MvPolynomial ℕ ℚ) R f = algebraMap (MvPolynomial ℕ ℚ) R u * x := by
        rw [← hxu, IsLocalization.mk'_spec']
      rw [hmul]
      exact Ideal.mul_mem_left _ _ hx_max
    by_contra hf_not
    have hu : IsUnit (algebraMap (MvPolynomial ℕ ℚ) R f) :=
      IsLocalization.map_units R (⟨f, hf_not⟩ : P.primeCompl)
    exact (IsLocalRing.mem_maximalIdeal _).mp hf_max hu
  choose f u hxu hfP using hrep
  let N : ℕ := (s.attach.biUnion fun x ↦ (f x.1 x.2).vars).sup id + 1
  have hN_notMem : ∀ (x : R) (hx : x ∈ s), N ∉ (f x hx).vars := by
    intro x hx hmem
    have hle : N ≤ (s.attach.biUnion fun y ↦ (f y.1 y.2).vars).sup id :=
      Finset.le_sup (f := id)
        (Finset.mem_biUnion.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, hmem⟩)
    omega
  have hXN_mem : algebraMap (MvPolynomial ℕ ℚ) R (MvPolynomial.X N) ∈
      IsLocalRing.maximalIdeal R := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ (by simp [P])
  rw [← hs, Submodule.mem_span_finset] at hXN_mem
  obtain ⟨c, -, hc⟩ := hXN_mem
  have hcrep : ∀ x : R, ∃ (g : MvPolynomial ℕ ℚ) (v : P.primeCompl),
      c x = IsLocalization.mk' R g v := fun x ↦ by
    obtain ⟨⟨g, v⟩, hgv⟩ := IsLocalization.mk'_surjective P.primeCompl (c x)
    change IsLocalization.mk' R g v = c x at hgv
    exact ⟨g, v, hgv.symm⟩
  choose g v hcv using hcrep
  let W : P.primeCompl := ∏ x ∈ s.attach, (u x.1 x.2 * v x.1)
  have hprod_eq : algebraMap (MvPolynomial ℕ ℚ) R ((W : MvPolynomial ℕ ℚ) * MvPolynomial.X N) =
      algebraMap (MvPolynomial ℕ ℚ) R
        (∑ x ∈ s.attach,
          ((∏ y ∈ s.attach.erase x, ((u y.1 y.2 : MvPolynomial ℕ ℚ) * v y.1)) *
            g x.1) * f x.1 x.2) := by
    rw [map_mul, ← hc, ← Finset.sum_attach s (fun x ↦ c x • x), Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hW_split : (W : MvPolynomial ℕ ℚ) =
        (∏ y ∈ s.attach.erase x, ((u y.1 y.2 : MvPolynomial ℕ ℚ) * v y.1)) *
          ((u x.1 x.2 : MvPolynomial ℕ ℚ) * v x.1) := by
      have hsub : (W : MvPolynomial ℕ ℚ) =
          ∏ y ∈ s.attach, ((u y.1 y.2 : MvPolynomial ℕ ℚ) * v y.1) := by
        simp [W]
      rw [hsub, ← Finset.prod_erase_mul s.attach _ (Finset.mem_attach _ x)]
    have h1 : algebraMap (MvPolynomial ℕ ℚ) R (u x.1 x.2) * x.1 =
        algebraMap (MvPolynomial ℕ ℚ) R (f x.1 x.2) := by
      nth_rw 2 [hxu x.1 x.2]
      exact IsLocalization.mk'_spec' R (f x.1 x.2) (u x.1 x.2)
    have h2 : algebraMap (MvPolynomial ℕ ℚ) R (v x.1) * c x.1 =
        algebraMap (MvPolynomial ℕ ℚ) R (g x.1) := by
      rw [hcv x.1]
      exact IsLocalization.mk'_spec' R (g x.1) (v x.1)
    rw [smul_eq_mul, hW_split]
    simp only [map_mul]
    calc
      (algebraMap (MvPolynomial ℕ ℚ) R
          (∏ y ∈ s.attach.erase x, ((u y.1 y.2 : MvPolynomial ℕ ℚ) * v y.1))) *
          (algebraMap (MvPolynomial ℕ ℚ) R (u x.1 x.2) *
            algebraMap (MvPolynomial ℕ ℚ) R (v x.1)) * (c x.1 * x.1)
        = (algebraMap (MvPolynomial ℕ ℚ) R
            (∏ y ∈ s.attach.erase x, ((u y.1 y.2 : MvPolynomial ℕ ℚ) * v y.1))) *
            (algebraMap (MvPolynomial ℕ ℚ) R (v x.1) * c x.1) *
            (algebraMap (MvPolynomial ℕ ℚ) R (u x.1 x.2) * x.1) := by ring
      _ = (algebraMap (MvPolynomial ℕ ℚ) R
            (∏ y ∈ s.attach.erase x, ((u y.1 y.2 : MvPolynomial ℕ ℚ) * v y.1))) *
            algebraMap (MvPolynomial ℕ ℚ) R (g x.1) *
            algebraMap (MvPolynomial ℕ ℚ) R (f x.1 x.2) := by rw [h1, h2]
  have hinj : Function.Injective (algebraMap (MvPolynomial ℕ ℚ) R) :=
    IsLocalization.injective R P.primeCompl_le_nonZeroDivisors
  have hpoly : (W : MvPolynomial ℕ ℚ) * MvPolynomial.X N =
      ∑ x ∈ s.attach,
        ((∏ y ∈ s.attach.erase x, ((u y.1 y.2 : MvPolynomial ℕ ℚ) * v y.1)) *
          g x.1) * f x.1 x.2 :=
    hinj hprod_eq
  have hlhs_ne :
      ((W : MvPolynomial ℕ ℚ) * MvPolynomial.X N).coeff (Finsupp.single N 1) ≠ 0 := by
    have hcoeff :
        ((W : MvPolynomial ℕ ℚ) * MvPolynomial.X N).coeff (Finsupp.single N 1) =
        MvPolynomial.eval (fun _ : ℕ ↦ (0 : ℚ)) (W : MvPolynomial ℕ ℚ) := by
      have h0 : (0 : ℕ →₀ ℕ) + Finsupp.single N 1 = Finsupp.single N 1 := zero_add _
      rw [← h0, MvPolynomial.coeff_mul_X, ← MvPolynomial.constantCoeff_eq,
        ← MvPolynomial.eval_zero']
    rw [hcoeff]
    exact W.2
  have hrhs_eq :
      (∑ x ∈ s.attach,
        ((∏ y ∈ s.attach.erase x, ((u y.1 y.2 : MvPolynomial ℕ ℚ) * v y.1)) *
          g x.1) * f x.1 x.2).coeff (Finsupp.single N 1) = 0 := by
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    have hb_coeff : (f x.1 x.2).coeff ab.2 = 0 := by
      by_cases hN0 : ab.2 N = 0
      · have hb0 : ab.2 = 0 := by
          ext i
          simp only [Finsupp.coe_zero, Pi.zero_apply]
          by_cases hi : i = N
          · subst hi; exact hN0
          · have hsum : ab.1 i + ab.2 i = 0 := by
              have h := DFunLike.congr_fun hab i
              rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hi] at h
              exact h
            omega
        rw [hb0, ← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero']
        exact hfP x.1 x.2
      · by_contra hne
        have hmem_supp : ab.2 ∈ (f x.1 x.2).support := MvPolynomial.mem_support_iff.mpr hne
        have hmem_vars : N ∈ (f x.1 x.2).vars := by
          rw [MvPolynomial.mem_vars_iff_mem_support]
          exact ⟨ab.2, hmem_supp, Finsupp.mem_support_iff.mpr hN0⟩
        exact hN_notMem x.1 x.2 hmem_vars
    rw [hb_coeff, mul_zero]
  exact hlhs_ne (hpoly ▸ hrhs_eq)

/-- Sharpness witness for the Noetherian hypothesis in balanced big Cohen–Macaulay module
existence: the non-Noetherian local domain `Localization.AtPrime (MvPolynomial.homogMaxIdeal ℕ ℚ)`
admits no balanced big Cohen–Macaulay module in any universe `u`. -/
theorem MvPolynomial.not_exists_balancedBigCohenMacaulay_module_localization_nat_rat :
    ¬ ∃ (H : Type u) (_ : AddCommGroup H)
      (_ : Module (Localization.AtPrime (MvPolynomial.homogMaxIdeal ℕ ℚ)) H),
      Module.IsBalancedBigCohenMacaulay
        (Localization.AtPrime (MvPolynomial.homogMaxIdeal ℕ ℚ)) H := by
  rintro ⟨H, _, _, hH⟩
  exact MvPolynomial.not_isNoetherianRing_localization_nat_rat hH.isNoetherianRing

/-- Sharpness witness for the Noetherian hypothesis in balanced big Cohen–Macaulay algebra
existence: the non-Noetherian local domain `Localization.AtPrime (MvPolynomial.homogMaxIdeal ℕ ℚ)`
admits no balanced big Cohen–Macaulay algebra in any universe `u`. -/
theorem MvPolynomial.not_exists_balancedBigCohenMacaulay_localization_nat_rat :
    ¬ ∃ (B : Type u) (_ : CommRing B)
      (_ : Algebra (Localization.AtPrime (MvPolynomial.homogMaxIdeal ℕ ℚ)) B),
      Module.IsBalancedBigCohenMacaulay
        (Localization.AtPrime (MvPolynomial.homogMaxIdeal ℕ ℚ)) B := by
  rintro ⟨B, _, _, hB⟩
  exact MvPolynomial.not_exists_balancedBigCohenMacaulay_module_localization_nat_rat
    ⟨B, inferInstance, inferInstance, hB⟩

end NonNoetherianSharpness

section NonDomainCompleteSharpness

private abbrev PadicTwoTrivSqZero :=
  TrivSqZeroExt ℤ_[2] (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2])

private lemma padicTwoTrivSqZero_finite_residue :
    Module.Finite ℤ_[2] (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2]) :=
  Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℤ_[2] _).toLinearMap
    Ideal.Quotient.mk_surjective

private lemma padicTwo_maximalIdeal_smul_quot {r : ℤ_[2]}
    (hr : r ∈ IsLocalRing.maximalIdeal ℤ_[2])
    (q : ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2]) : r • q = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [← Ideal.Quotient.mkₐ_eq_mk ℤ_[2], ← map_smul, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem, smul_eq_mul]
  exact Ideal.mul_mem_right a _ hr

private lemma padicTwoTrivSqZero_inr_one_ne_zero :
    (TrivSqZeroExt.inr (1 : ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2]) :
      PadicTwoTrivSqZero) ≠ 0 := by
  intro h
  have h1 : (1 : ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2]) = 0 :=
    TrivSqZeroExt.inr_injective (R := ℤ_[2]) (by rw [h, TrivSqZeroExt.inr_zero])
  exact one_ne_zero h1

/-- The mixed-characteristic `(0, 2)` Noetherian local ring
`T := TrivSqZeroExt ℤ_[2] (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2])` is `𝔪_T`-adically complete. -/
theorem TrivSqZeroExt.isAdicComplete_padicInt_two :
    IsAdicComplete
      (IsLocalRing.maximalIdeal
        (TrivSqZeroExt ℤ_[2] (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2])))
      (TrivSqZeroExt ℤ_[2] (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2])) := by
  have : Module.Finite ℤ_[2] (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2]) :=
    padicTwoTrivSqZero_finite_residue
  have : IsAdicComplete (IsLocalRing.maximalIdeal ℤ_[2]) PadicTwoTrivSqZero :=
    IsAdicComplete.of_finite (IsLocalRing.maximalIdeal ℤ_[2]) PadicTwoTrivSqZero
  let I : Ideal PadicTwoTrivSqZero :=
    (IsLocalRing.maximalIdeal ℤ_[2]).map (algebraMap ℤ_[2] PadicTwoTrivSqZero)
  have hI : IsAdicComplete I PadicTwoTrivSqZero :=
    (IsAdicComplete.map_algebraMap_iff (IsLocalRing.maximalIdeal ℤ_[2]) PadicTwoTrivSqZero).mpr
      inferInstance
  have hJI : (IsLocalRing.maximalIdeal PadicTwoTrivSqZero) ^ 2 ≤ I := by
    rw [sq, Ideal.mul_le]
    intro x hx y hy
    have hxf : x.fst ∈ IsLocalRing.maximalIdeal ℤ_[2] :=
      TrivSqZeroExt.mem_maximalIdeal_iff.mp hx
    have hyf : y.fst ∈ IsLocalRing.maximalIdeal ℤ_[2] :=
      TrivSqZeroExt.mem_maximalIdeal_iff.mp hy
    have hxy : x * y = algebraMap ℤ_[2] PadicTwoTrivSqZero (x.fst * y.fst) := by
      rw [TrivSqZeroExt.algebraMap_eq_inl]
      ext
      · simp
      · simp [padicTwo_maximalIdeal_smul_quot hxf y.snd,
          padicTwo_maximalIdeal_smul_quot hyf x.snd]
    rw [hxy]
    exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_right y.fst _ hxf)
  have hIJ : I ^ 1 ≤ IsLocalRing.maximalIdeal PadicTwoTrivSqZero := by
    rw [pow_one, Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.mem_maximalIdeal_iff,
      TrivSqZeroExt.fst_inl]
    exact hr
  exact IsAdicComplete.of_pow_le_of_pow_le (I := I)
    (J := IsLocalRing.maximalIdeal PadicTwoTrivSqZero) hJI hIJ

/-- `TrivSqZeroExt ℤ_[2] (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2])` is not an integral domain, as
`inr 1 ≠ 0` has square zero. -/
theorem TrivSqZeroExt.not_isDomain_padicInt_two :
    ¬ IsDomain (TrivSqZeroExt ℤ_[2] (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2])) := by
  intro hdom
  let z : PadicTwoTrivSqZero := TrivSqZeroExt.inr (1 : ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2])
  have hz_sq : z * z = 0 := TrivSqZeroExt.inr_mul_inr (R := ℤ_[2]) _ _
  exact padicTwoTrivSqZero_inr_one_ne_zero ((mul_eq_zero.mp hz_sq).elim id id)

/-- `TrivSqZeroExt ℤ_[2] (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2])` is not balanced big
Cohen–Macaulay over itself. -/
theorem TrivSqZeroExt.not_isBalancedBigCohenMacaulay_padicInt_two :
    ¬ Module.IsBalancedBigCohenMacaulay
        (TrivSqZeroExt ℤ_[2] (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2]))
        (TrivSqZeroExt ℤ_[2] (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2])) := by
  refine TrivSqZeroExt.not_isBalancedBigCohenMacaulay_self
    (IsLocalRing.depth_quotient_maximalIdeal_eq_zero ℤ_[2]) ?_
  rw [IsDiscreteValuationRing.ringKrullDim_eq_one ℤ_[2]]
  exact one_ne_zero

/-- For the complete non-domain Noetherian local ring
`T := TrivSqZeroExt ℤ_[2] (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2])`, no balanced big
Cohen–Macaulay `T`-algebra `B` can have injective structure homomorphism `algebraMap T B`,
because the system of parameters `[inl 2]` annihilates the nonzero element `inr 1 ∈ T`. -/
theorem TrivSqZeroExt.not_injective_of_isBalancedBigCohenMacaulay_padicInt_two
    (B : Type v) [CommRing B]
    [Algebra (TrivSqZeroExt ℤ_[2] (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2])) B]
    (hB : Module.IsBalancedBigCohenMacaulay
      (TrivSqZeroExt ℤ_[2] (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2])) B) :
    ¬ Function.Injective
      (algebraMap (TrivSqZeroExt ℤ_[2] (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2])) B) := by
  have : Module.Finite ℤ_[2] (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2]) :=
    padicTwoTrivSqZero_finite_residue
  let p2 : PadicTwoTrivSqZero := TrivSqZeroExt.inl (2 : ℤ_[2])
  have h2_mem : (2 : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self (2 : ℤ_[2])
  have hsop : IsLocalRing.IsListSystemOfParameters PadicTwoTrivSqZero [p2] := by
    rw [IsLocalRing.isListSystemOfParameters_iff_ofList]
    refine ⟨inferInstance, ?_, ?_⟩
    · apply le_antisymm
      · refine (IsLocalRing.maximalIdeal.isMaximal
            PadicTwoTrivSqZero).isPrime.isRadical.radical_le_iff.mpr ?_
        rw [Ideal.ofList_singleton, Ideal.span_singleton_le_iff_mem,
          TrivSqZeroExt.mem_maximalIdeal_iff, TrivSqZeroExt.fst_inl]
        exact h2_mem
      · intro x hx
        have hxf : x.fst ∈ IsLocalRing.maximalIdeal ℤ_[2] :=
          TrivSqZeroExt.mem_maximalIdeal_iff.mp hx
        have hxf' : x.fst ∈ Ideal.span {(2 : ℤ_[2])} := by
          simpa [PadicInt.maximalIdeal_eq_span_p] using hxf
        obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hxf'
        refine ⟨2, ?_⟩
        rw [Ideal.ofList_singleton, Ideal.mem_span_singleton]
        refine ⟨TrivSqZeroExt.inl (2 * a ^ 2), ?_⟩
        apply TrivSqZeroExt.ext
        · simp only [sq, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, p2]
          rw [ha]
          ring
        · simp [sq, p2, padicTwo_maximalIdeal_smul_quot hxf x.snd]
    · rw [TrivSqZeroExt.ringKrullDim_eq, IsDiscreteValuationRing.ringKrullDim_eq_one ℤ_[2]]
      simp
  have hreg : RingTheory.Sequence.IsRegular B [p2] :=
    hB.isRegular_of_isListSystemOfParameters hsop
  have hsmul : IsSMulRegular B p2 :=
    (RingTheory.Sequence.isWeaklyRegular_singleton_iff B p2).mp hreg.toIsWeaklyRegular
  let z : PadicTwoTrivSqZero := TrivSqZeroExt.inr (1 : ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2])
  have hp2z : p2 * z = 0 := by
    apply TrivSqZeroExt.ext
    · simp [p2, z]
    · simp [p2, z, padicTwo_maximalIdeal_smul_quot h2_mem]
  intro hinj
  have hmap0 : algebraMap PadicTwoTrivSqZero B z = algebraMap PadicTwoTrivSqZero B 0 := by
    apply hsmul
    dsimp only
    rw [Algebra.smul_def, ← map_mul, hp2z, map_zero, smul_zero]
  exact padicTwoTrivSqZero_inr_one_ne_zero (hinj hmap0)

/-- Although `T := TrivSqZeroExt ℤ_[2] (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2])` admits no
injective balanced big Cohen–Macaulay algebra, it still admits a balanced big Cohen–Macaulay
`T`-algebra, witnessed by `B = ℤ_[2]` via the projection `TrivSqZeroExt.fstHom`. -/
theorem TrivSqZeroExt.exists_balancedBigCohenMacaulay_algebra_padicInt_two :
    ∃ (B : Type) (_ : CommRing B)
      (_ : Algebra (TrivSqZeroExt ℤ_[2] (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2])) B),
      Module.IsBalancedBigCohenMacaulay
        (TrivSqZeroExt ℤ_[2] (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2])) B := by
  have : Module.Finite ℤ_[2] (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2]) :=
    padicTwoTrivSqZero_finite_residue
  let _ : Algebra PadicTwoTrivSqZero ℤ_[2] :=
    (TrivSqZeroExt.fstHom ℤ_[2] ℤ_[2] (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2])).toAlgebra
  refine ⟨ℤ_[2], inferInstance, inferInstance, ?_⟩
  rw [Module.isBalancedBigCohenMacaulay_iff]
  have hsmul_eq : ∀ (t : PadicTwoTrivSqZero) (y : ℤ_[2]), t • y = t.fst * y := fun _ _ ↦ rfl
  have hmax_sub : ∀ {I : Ideal PadicTwoTrivSqZero},
      I ≤ IsLocalRing.maximalIdeal PadicTwoTrivSqZero →
      (I • (⊤ : Submodule PadicTwoTrivSqZero ℤ_[2])) ≠ ⊤ := by
    intro I hI htop
    have hle : ((I • (⊤ : Submodule PadicTwoTrivSqZero ℤ_[2]) :
        Submodule PadicTwoTrivSqZero ℤ_[2]) : Set ℤ_[2]) ⊆
        (IsLocalRing.maximalIdeal ℤ_[2] : Set ℤ_[2]) := by
      intro y hy
      refine Submodule.smul_induction_on hy (fun t ht a _ ↦ ?_) (fun a b ha hb ↦ ?_)
      · rw [hsmul_eq]
        exact Ideal.mul_mem_right a _ (TrivSqZeroExt.mem_maximalIdeal_iff.mp (hI ht))
      · exact Ideal.add_mem _ ha hb
    have h1_mem : (1 : ℤ_[2]) ∈ I • (⊤ : Submodule PadicTwoTrivSqZero ℤ_[2]) := by
      rw [htop]
      trivial
    have h1 : (1 : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := hle h1_mem
    exact (IsLocalRing.maximalIdeal.isMaximal ℤ_[2]).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  refine ⟨inferInstance, hmax_sub le_rfl, fun x hx ↦ ?_⟩
  have hlen : x.length = 1 := by
    have h := hx.length_eq_ringKrullDim
    rw [TrivSqZeroExt.ringKrullDim_eq, IsDiscreteValuationRing.ringKrullDim_eq_one ℤ_[2]] at h
    exact_mod_cast h
  rcases x with _ | ⟨t, _ | ⟨_, _⟩⟩
  · simp at hlen
  · have ht_mem : t ∈ IsLocalRing.maximalIdeal PadicTwoTrivSqZero :=
      hx.mem_maximalIdeal List.mem_cons_self
    have ht_fst_ne : t.fst ≠ 0 := by
      intro h0
      have h2_mem : TrivSqZeroExt.inl (2 : ℤ_[2]) ∈ (Ideal.ofList [t]).radical := by
        rw [hx.radical_ofList_eq_maximalIdeal, TrivSqZeroExt.mem_maximalIdeal_iff,
          TrivSqZeroExt.fst_inl, PadicInt.maximalIdeal_eq_span_p]
        exact Ideal.mem_span_singleton_self (2 : ℤ_[2])
      obtain ⟨n, hn⟩ := h2_mem
      rw [Ideal.ofList_singleton, Ideal.mem_span_singleton] at hn
      obtain ⟨u, hu⟩ := hn
      have hfst := congrArg TrivSqZeroExt.fst hu
      simp only [TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_mul, h0,
        zero_mul] at hfst
      exact pow_ne_zero n (by norm_num : (2 : ℤ_[2]) ≠ 0) hfst
    rw [RingTheory.Sequence.isRegular_iff]
    refine ⟨(RingTheory.Sequence.isWeaklyRegular_singleton_iff ℤ_[2] t).mpr ?_, ?_⟩
    · intro a b hab
      simp only [hsmul_eq] at hab
      exact mul_left_cancel₀ ht_fst_ne hab
    · exact (hmax_sub (by
        rw [Ideal.ofList_singleton, Ideal.span_singleton_le_iff_mem]
        exact ht_mem)).symm
  · simp at hlen

end NonDomainCompleteSharpness
