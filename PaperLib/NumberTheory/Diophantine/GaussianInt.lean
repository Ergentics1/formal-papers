module

public import PaperLib.Computability.EffectiveAlgebra.Polynomial.Splitting
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

import Mathlib.Analysis.Complex.Norm
import Mathlib.Basic.Complex.BigOperators
import Mathlib.NumberTheory.Pell
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Diophantine Infrastructure over the Gaussian Integers

Algebraic, Diophantine, and computability foundations over `GaussianInt` (`ℤ[i]`):
integer subring predicate (`GaussianInt.IsInt`), conjunction over `ℤ[i]`
(`GaussianInt.sq_add_two_mul_sq_eq_zero_iff`, `MvPolynomial.combineEqTwo`,
`MvPolynomial.combineEqList`), Matiyasevich--Sun relation-combining polynomial
(`GaussianInt.combineSquaresDvdPoly`, `MvPolynomial.combineSquaresDvdPoly`), Pell-3 Diophantine
integer test (`GaussianInt.intTestEq`, `GaussianInt.intTestSq`), Matiyasevich--Sun rationality
criterion (`GaussianInt.msDenom`, `GaussianInt.msRatioSum`), one-variable nonzero-divisibility
gadget (`GaussianInt.nonzeroDivGadget`, `Int.exists_dvd_nonzeroDivGadget`), and computable ring /
univariate root decidability (`GaussianInt.instPrimcodable`, `GaussianInt.instIsComputableRing`,
`Polynomial.computablePred_hasRoot_gaussianInt`).

## Main declarations

- `GaussianInt.IsInt`, `GaussianInt.isInt_def`, `GaussianInt.isInt_iff`,
  `GaussianInt.isInt_iff_exists_intCast`, `GaussianInt.isInt_intCast`, `GaussianInt.isInt_natCast`,
  `GaussianInt.isInt_zero`, `GaussianInt.isInt_one`, `GaussianInt.IsInt.add`,
  `GaussianInt.IsInt.neg`, `GaussianInt.IsInt.sub`, `GaussianInt.IsInt.mul`,
  `GaussianInt.IsInt.pow`, `GaussianInt.IsInt.sum`, `GaussianInt.IsInt.prod`,
  `GaussianInt.exists_isInt`, `GaussianInt.exists_not_isInt`.
- `GaussianInt.sq_add_two_mul_sq_eq_zero_iff`, `MvPolynomial.combineEqTwo`,
  `MvPolynomial.combineEqList`, `MvPolynomial.aeval_combineEqList_eq_zero_iff_gaussianInt`.
- `GaussianInt.combineSquaresDvdPoly`, `MvPolynomial.combineSquaresDvdPoly`,
  `GaussianInt.exists_combineSquaresDvdPoly_eq_zero_iff`.
- `GaussianInt.isInt_of_sq_sub_three_mul_sq_eq_one`, `GaussianInt.intTestEq`,
  `GaussianInt.intTestSq`, `GaussianInt.exists_int_intTest_of_isInt`,
  `GaussianInt.isInt_iff_exists_intTest`.
- `GaussianInt.msDenom`, `GaussianInt.msDenom_ne_zero`,
  `GaussianInt.msDenom_isInt_of_forall_isInt`, `GaussianInt.msRatioSum`,
  `GaussianInt.msRatioSum_mem_ratCast_iff`.
- `GaussianInt.nonzeroDivGadget`, `GaussianInt.nonzeroDivGadget_ne_zero`,
  `Int.exists_dvd_nonzeroDivGadget`.
- `GaussianInt.equivIntProd`, `GaussianInt.instPrimcodable`, `GaussianInt.instIsComputableRing`,
  `Polynomial.computablePred_hasRoot_gaussianInt`.
-/

@[expose] public section

open Encodable

namespace GaussianInt

/-! ### Integer subring predicate on `GaussianInt` -/

section IsInt

/-- A Gaussian integer `z` is a rational integer (`GaussianInt.IsInt z`) when `z.im = 0`. -/
def IsInt (z : GaussianInt) : Prop := z.im = 0

/-- Definitional unfolding of `GaussianInt.IsInt`. -/
theorem isInt_def (z : GaussianInt) : z.IsInt = (z.im = 0) := rfl

/-- Characterization of `GaussianInt.IsInt` in terms of imaginary part. -/
@[simp, grind =] theorem isInt_iff {z : GaussianInt} : z.IsInt ↔ z.im = 0 := Iff.rfl

/-- `z.IsInt` holds if and only if `z` is the cast of an integer `n : ℤ`. -/
theorem isInt_iff_exists_intCast {z : GaussianInt} : z.IsInt ↔ ∃ n : ℤ, (n : GaussianInt) = z :=
  ⟨fun hz ↦ ⟨z.re, Zsqrtd.ext rfl (by simpa [isInt_iff] using hz.symm)⟩,
    by rintro ⟨n, rfl⟩; simp⟩

/-- Every rational integer cast `(n : GaussianInt)` satisfies `GaussianInt.IsInt`. -/
@[simp 1100, grind ←] theorem isInt_intCast (n : ℤ) : (n : GaussianInt).IsInt := by simp

/-- Every natural number cast `(n : GaussianInt)` satisfies `GaussianInt.IsInt`. -/
theorem isInt_natCast (n : ℕ) : (n : GaussianInt).IsInt := by simp

/-- `0 : GaussianInt` satisfies `GaussianInt.IsInt`. -/
theorem isInt_zero : (0 : GaussianInt).IsInt := by simp

/-- `1 : GaussianInt` satisfies `GaussianInt.IsInt`. -/
theorem isInt_one : (1 : GaussianInt).IsInt := by simp

/-- If `z.IsInt`, then `(z.re : GaussianInt) = z`. -/
theorem IsInt.intCast_re_eq {z : GaussianInt} (hz : z.IsInt) : (z.re : GaussianInt) = z :=
  Zsqrtd.ext (by simp) (by simpa [isInt_iff] using hz.symm)

/-- Rational integers in `GaussianInt` are closed under addition. -/
theorem IsInt.add {z w : GaussianInt} (hz : z.IsInt) (hw : w.IsInt) : (z + w).IsInt := by
  simp only [isInt_iff, Zsqrtd.im_add] at hz hw ⊢; omega

/-- Rational integers in `GaussianInt` are closed under negation. -/
theorem IsInt.neg {z : GaussianInt} (hz : z.IsInt) : (-z).IsInt := by
  simp only [isInt_iff, Zsqrtd.im_neg] at hz ⊢; omega

/-- Rational integers in `GaussianInt` are closed under subtraction. -/
theorem IsInt.sub {z w : GaussianInt} (hz : z.IsInt) (hw : w.IsInt) : (z - w).IsInt := by
  simp only [isInt_iff, Zsqrtd.im_sub] at hz hw ⊢; omega

/-- Rational integers in `GaussianInt` are closed under multiplication. -/
theorem IsInt.mul {z w : GaussianInt} (hz : z.IsInt) (hw : w.IsInt) : (z * w).IsInt := by
  simp only [isInt_iff, Zsqrtd.im_mul] at hz hw ⊢; simp [hz, hw]

/-- Rational integers in `GaussianInt` are closed under natural-number powers. -/
theorem IsInt.pow {z : GaussianInt} (hz : z.IsInt) (n : ℕ) : (z ^ n).IsInt := by
  induction n with | zero => simp | succ n ih => rw [pow_succ]; exact ih.mul hz

/-- Rational integers in `GaussianInt` are closed under finite sums. -/
theorem IsInt.sum {ι : Type*} (s : Finset ι) (f : ι → GaussianInt)
    (hf : ∀ i ∈ s, (f i).IsInt) : (∑ i ∈ s, f i).IsInt := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Rational integers in `GaussianInt` are closed under finite products. -/
theorem IsInt.prod {ι : Type*} (s : Finset ι) (f : ι → GaussianInt)
    (hf : ∀ i ∈ s, (f i).IsInt) : (∏ i ∈ s, f i).IsInt := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Non-vacuity positive witness for `GaussianInt.IsInt`. -/
theorem exists_isInt : ∃ z : GaussianInt, z.IsInt := ⟨2, by simp⟩

/-- Non-vacuity negative witness for `GaussianInt.IsInt`. -/
theorem exists_not_isInt : ∃ z : GaussianInt, ¬ z.IsInt := ⟨⟨0, 1⟩, by simp⟩

end IsInt

/-! ### Conjunction over `ℤ[i]` (`X = 0 ∧ Y = 0 ↔ X ^ 2 + 2 * Y ^ 2 = 0`) -/

private lemma nat_sq_eq_prime_mul_sq {p : ℕ} (hp : p.Prime) :
    ∀ a b : ℕ, a ^ 2 = p * b ^ 2 → a = 0 ∧ b = 0 := by
  intro a; induction a using Nat.strong_induction_on with | ind a ih =>
  intro b h; rcases eq_or_ne a 0 with rfl | ha
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_eq_mul,
      sq_eq_zero_iff] at h
    exact ⟨rfl, h.resolve_left hp.ne_zero⟩
  · obtain ⟨k, hk⟩ := hp.dvd_of_dvd_pow ⟨b ^ 2, h⟩
    have hlt : b < a := by have := hp.two_le; nlinarith only [h, Nat.pos_of_ne_zero ha, this]
    have hb : b ^ 2 = p * k ^ 2 := Nat.mul_left_cancel hp.pos (by rw [← h, hk]; ring)
    obtain ⟨rfl, rfl⟩ := ih b hlt k hb; rw [mul_zero] at hk; exact ⟨hk, rfl⟩

private lemma int_sq_eq_prime_mul_sq {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (h : a ^ 2 = (p : ℤ) * b ^ 2) : a = 0 ∧ b = 0 := by
  have hnat : a.natAbs ^ 2 = p * b.natAbs ^ 2 := by zify; rw [sq_abs, sq_abs]; exact h
  obtain ⟨ha, hb⟩ := nat_sq_eq_prime_mul_sq hp a.natAbs b.natAbs hnat
  exact ⟨Int.natAbs_eq_zero.mp ha, Int.natAbs_eq_zero.mp hb⟩

/-- **Conjunction over `ℤ[i]`**: for all `X, Y : GaussianInt`,
`X ^ 2 + 2 * Y ^ 2 = 0 ↔ X = 0 ∧ Y = 0`. -/
theorem sq_add_two_mul_sq_eq_zero_iff (X Y : GaussianInt) :
    X ^ 2 + 2 * Y ^ 2 = 0 ↔ X = 0 ∧ Y = 0 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; ring⟩
  have hY0 : Y = 0 := by
    set Z : GaussianInt := X * star Y
    have hZsq : Z ^ 2 = ((-2 * Y.norm ^ 2 : ℤ) : GaussianInt) := by
      have hX2 : X ^ 2 = -(2 * Y ^ 2) := eq_neg_of_add_eq_zero_left h
      have hnorm : Y * star Y = (Y.norm : GaussianInt) := (Zsqrtd.norm_eq_mul_conj Y).symm
      calc Z ^ 2 = X ^ 2 * (star Y) ^ 2 := by dsimp [Z]; ring
        _ = -(2 * (Y * star Y) ^ 2) := by rw [hX2]; ring
        _ = ((-2 * Y.norm ^ 2 : ℤ) : GaussianInt) := by rw [hnorm]; push_cast; ring
    have him := congrArg Zsqrtd.im hZsq; have hre := congrArg Zsqrtd.re hZsq
    simp only [sq, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] at him hre
    have him0 : Z.re = 0 ∨ Z.im = 0 := by
      rcases mul_eq_zero.mp (by linarith only [him] : 2 * Z.re * Z.im = 0) with h1 | h2
      · exact Or.inl (by omega)
      · exact Or.inr h2
    rcases him0 with hZr | hZi
    · have hsq : Z.im ^ 2 = 2 * Y.norm ^ 2 := by rw [hZr] at hre; linarith only [hre]
      exact norm_eq_zero.mp (int_sq_eq_prime_mul_sq Nat.prime_two hsq).2
    · have hle : Z.re ^ 2 = -2 * Y.norm ^ 2 := by rw [hZi] at hre; linarith only [hre]
      exact norm_eq_zero.mp (by nlinarith only [hle, sq_nonneg Z.re] : Y.norm = 0)
  subst hY0; exact ⟨sq_eq_zero_iff.mp (by simpa using h), rfl⟩

end GaussianInt

namespace MvPolynomial

/-- Combine two multivariate integer polynomials `P, Q : MvPolynomial σ ℤ` into
`P ^ 2 + 2 * Q ^ 2` so that simultaneous vanishing over `GaussianInt` is preserved. -/
noncomputable def combineEqTwo {σ : Type*} (P Q : MvPolynomial σ ℤ) : MvPolynomial σ ℤ :=
  P ^ 2 + 2 * Q ^ 2

/-- Definitional unfolding of `MvPolynomial.combineEqTwo`. -/
theorem combineEqTwo_def {σ : Type*} (P Q : MvPolynomial σ ℤ) :
    combineEqTwo P Q = P ^ 2 + 2 * Q ^ 2 := rfl

/-- Evaluation of `MvPolynomial.combineEqTwo P Q` along `aeval x`. -/
@[simp, grind =] theorem aeval_combineEqTwo {σ R : Type*} [CommRing R] (x : σ → R)
    (P Q : MvPolynomial σ ℤ) :
    MvPolynomial.aeval x (combineEqTwo P Q) =
      MvPolynomial.aeval x P ^ 2 + 2 * MvPolynomial.aeval x Q ^ 2 := by simp [combineEqTwo]

/-- Combine a finite list of multivariate integer polynomials into a single integer polynomial
whose vanishing over `GaussianInt` is equivalent to simultaneous vanishing of all entries. -/
noncomputable def combineEqList {σ : Type*} : List (MvPolynomial σ ℤ) → MvPolynomial σ ℤ
  | [] => 0
  | [p] => p
  | p :: ps => combineEqTwo p (combineEqList ps)

/-- Structural recursion unfolding of `MvPolynomial.combineEqList`. -/
theorem combineEqList_def {σ : Type*} (ps : List (MvPolynomial σ ℤ)) :
    combineEqList ps = match ps with
      | [] => 0 | [p] => p | p :: q :: qs => combineEqTwo p (combineEqList (q :: qs)) := by
  rcases ps with _ | ⟨p, _ | ⟨q, qs⟩⟩ <;> rfl

/-- `MvPolynomial.combineEqList` maps the empty list to `0`. -/
@[simp, grind =] theorem combineEqList_nil {σ : Type*} :
    combineEqList ([] : List (MvPolynomial σ ℤ)) = 0 := rfl

/-- `MvPolynomial.combineEqList` maps a singleton list `[p]` to `p`. -/
@[simp, grind =] theorem combineEqList_singleton {σ : Type*} (p : MvPolynomial σ ℤ) :
    combineEqList [p] = p := rfl

/-- `MvPolynomial.combineEqList` reduces `p :: q :: qs` via `MvPolynomial.combineEqTwo`. -/
@[simp, grind =] theorem combineEqList_cons_cons {σ : Type*} (p q : MvPolynomial σ ℤ)
    (qs : List (MvPolynomial σ ℤ)) :
    combineEqList (p :: q :: qs) = combineEqTwo p (combineEqList (q :: qs)) := rfl

/-- Simultaneous vanishing of a list of integer polynomials over `GaussianInt` is equivalent to
vanishing of `MvPolynomial.combineEqList ps` without introducing new variables. -/
theorem aeval_combineEqList_eq_zero_iff_gaussianInt {σ : Type*} (x : σ → GaussianInt)
    (ps : List (MvPolynomial σ ℤ)) :
    MvPolynomial.aeval x (combineEqList ps) = 0 ↔ ∀ p ∈ ps, MvPolynomial.aeval x p = 0 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rcases ps with _ | ⟨q, qs⟩
    · simp
    · rw [combineEqList_cons_cons, aeval_combineEqTwo, GaussianInt.sq_add_two_mul_sq_eq_zero_iff,
        ih]; simp

end MvPolynomial

namespace GaussianInt

/-! ### Relation-combining polynomial (`A₁ ∈ □ ∧ A₂ ∈ □ ∧ S ∣ T`) -/

section CombineSquaresDvd

/-- Matiyasevich--Sun relation-combining polynomial
`(T - M * S) ^ 4 - 2 * (A₁ + A₂) * S ^ 2 * (T - M * S) ^ 2 + (A₁ - A₂) ^ 2 * S ^ 4`. -/
def combineSquaresDvdPoly (A₁ A₂ S T M : GaussianInt) : GaussianInt :=
  (T - M * S) ^ 4 - 2 * (A₁ + A₂) * S ^ 2 * (T - M * S) ^ 2 + (A₁ - A₂) ^ 2 * S ^ 4

/-- Definitional unfolding of `GaussianInt.combineSquaresDvdPoly`. -/
theorem combineSquaresDvdPoly_def (A₁ A₂ S T M : GaussianInt) :
    combineSquaresDvdPoly A₁ A₂ S T M =
      (T - M * S) ^ 4 - 2 * (A₁ + A₂) * S ^ 2 * (T - M * S) ^ 2 + (A₁ - A₂) ^ 2 * S ^ 4 := rfl

/-- Specialization at `S = 0`: `combineSquaresDvdPoly A₁ A₂ 0 T M = T ^ 4`. -/
@[simp, grind =] theorem combineSquaresDvdPoly_zero_third (A₁ A₂ T M : GaussianInt) :
    combineSquaresDvdPoly A₁ A₂ 0 T M = T ^ 4 := by simp [combineSquaresDvdPoly]

private lemma isSquare_of_sq_eq_four_mul_mul_sq {A r a : GaussianInt} (hr : r ≠ 0)
    (h : a ^ 2 = 4 * A * r ^ 2) : IsSquare A := by
  let K := FractionRing GaussianInt; let ι : GaussianInt →+* K := algebraMap GaussianInt K
  have h2r : ι (2 * r) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective GaussianInt K)).mpr (mul_ne_zero (by decide) hr)
  let uK : K := ι a / ι (2 * r)
  have huK : uK ^ 2 = ι A := by
    dsimp [uK]; rw [div_pow, div_eq_iff (pow_ne_zero 2 h2r), ← map_pow, h]
    simp only [map_mul, map_pow, map_ofNat]; ring
  have hp_root : Polynomial.aeval uK (Polynomial.X ^ 2 - Polynomial.C A) = 0 := by
    simp [Algebra.algebraMap_eq_smul_one, huK, ι]
  obtain ⟨u, hu, -⟩ := exists_integer_of_is_root_of_monic
    (Polynomial.monic_X_pow_sub_C A (by decide)) hp_root
  have hu2 : u ^ 2 = A := IsFractionRing.injective GaussianInt K (by rw [map_pow, ← hu, huK])
  exact ⟨u, by simpa [sq] using hu2.symm⟩

/-- **Relation-combining lemma over `ℤ[i]`**: for `A₁ ≠ A₂` and `S ≠ 0`,
`IsSquare A₁ ∧ IsSquare A₂ ∧ S ∣ T ↔
∃ M, combineSquaresDvdPoly A₁ A₂ S T M = 0`. -/
theorem exists_combineSquaresDvdPoly_eq_zero_iff {A₁ A₂ S T : GaussianInt}
    (hA : A₁ ≠ A₂) (hS : S ≠ 0) :
    IsSquare A₁ ∧ IsSquare A₂ ∧ S ∣ T ↔
      ∃ M : GaussianInt, combineSquaresDvdPoly A₁ A₂ S T M = 0 := by
  constructor
  · rintro ⟨⟨α, rfl⟩, ⟨β, rfl⟩, ⟨Q, rfl⟩⟩
    exact ⟨Q - (α + β), by rw [combineSquaresDvdPoly_def]; ring⟩
  · rintro ⟨M, hM⟩; rw [combineSquaresDvdPoly_def] at hM
    let K := FractionRing GaussianInt; let ι : GaussianInt →+* K := algebraMap GaussianInt K
    have hinj : Function.Injective ι := IsFractionRing.injective GaussianInt K
    have hSK : ι S ≠ 0 := (map_ne_zero_iff ι hinj).mpr hS
    let rK : K := ι (T - M * S) / ι S
    have hrK_eq : rK ^ 4 - 2 * ι (A₁ + A₂) * rK ^ 2 + ι (A₁ - A₂) ^ 2 = 0 := by
      have hnum : ι (T - M * S) ^ 4 - 2 * ι (A₁ + A₂) * ι S ^ 2 * ι (T - M * S) ^ 2 +
          ι (A₁ - A₂) ^ 2 * ι S ^ 4 = 0 := by
        simpa [map_sub, map_add, map_mul, map_pow, map_ofNat] using congrArg ι hM
      dsimp [rK]; field_simp [hSK]; linear_combination hnum
    let q : Polynomial GaussianInt := Polynomial.X ^ 2 - Polynomial.C (A₁ + A₂)
    have hq2_deg : (q ^ 2).degree = (4 : ℕ) := by
      rw [Polynomial.degree_pow, Polynomial.degree_X_pow_sub_C (by decide)]; norm_num
    have hP_monic : (q ^ 2 - Polynomial.C (4 * A₁ * A₂)).Monic :=
      ((Polynomial.monic_X_pow_sub_C _ (by decide)).pow 2).sub_of_left
        (hq2_deg ▸ Polynomial.degree_C_le.trans_lt (by decide))
    have hP_root : Polynomial.aeval rK (q ^ 2 - Polynomial.C (4 * A₁ * A₂)) = 0 := by
      simp only [q, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      change (rK ^ 2 - ι (A₁ + A₂)) ^ 2 - ι (4 * A₁ * A₂) = 0
      rw [show (rK ^ 2 - ι (A₁ + A₂)) ^ 2 - ι (4 * A₁ * A₂) =
        rK ^ 4 - 2 * ι (A₁ + A₂) * rK ^ 2 + ι (A₁ - A₂) ^ 2 by
          simp only [map_add, map_sub, map_mul, map_ofNat]; ring]
      exact hrK_eq
    obtain ⟨r, hr, -⟩ := exists_integer_of_is_root_of_monic hP_monic hP_root
    have hmul : r * S = T - M * S :=
      hinj (by rw [map_mul, ← hr]; dsimp [rK]; rw [div_mul_cancel₀ _ hSK])
    have hr_eq : r ^ 4 - 2 * (A₁ + A₂) * r ^ 2 + (A₁ - A₂) ^ 2 = 0 := by
      apply hinj; rw [hr] at hrK_eq
      simpa [map_sub, map_add, map_mul, map_pow, map_ofNat] using hrK_eq
    have hr0 : r ≠ 0 := by
      rintro rfl; exact hA (sub_eq_zero.mp (sq_eq_zero_iff.mp (by simpa using hr_eq)))
    have hsq_id (B₁ B₂ : GaussianInt) (hB : r ^ 4 - 2 * (B₁ + B₂) * r ^ 2 + (B₁ - B₂) ^ 2 = 0) :
        (r ^ 2 + B₁ - B₂) ^ 2 = 4 * B₁ * r ^ 2 := by
      rw [← sub_eq_zero, show (r ^ 2 + B₁ - B₂) ^ 2 - 4 * B₁ * r ^ 2 =
        r ^ 4 - 2 * (B₁ + B₂) * r ^ 2 + (B₁ - B₂) ^ 2 by ring]; exact hB
    exact ⟨isSquare_of_sq_eq_four_mul_mul_sq hr0 (hsq_id A₁ A₂ hr_eq),
      isSquare_of_sq_eq_four_mul_mul_sq hr0 (hsq_id A₂ A₁ (by linear_combination hr_eq)),
      ⟨M + r, by linear_combination -hmul⟩⟩

end CombineSquaresDvd

end GaussianInt

namespace MvPolynomial

/-- The 5-variable integer polynomial representing `GaussianInt.combineSquaresDvdPoly`:
variables `0..4` correspond to `(A₁, A₂, S, T, M)`. -/
noncomputable def combineSquaresDvdPoly : MvPolynomial (Fin 5) ℤ :=
  (X 3 - X 4 * X 2) ^ 4 - 2 * (X 0 + X 1) * X 2 ^ 2 * (X 3 - X 4 * X 2) ^ 2 +
    (X 0 - X 1) ^ 2 * X 2 ^ 4

/-- Definitional unfolding of `MvPolynomial.combineSquaresDvdPoly`. -/
theorem combineSquaresDvdPoly_def :
    combineSquaresDvdPoly =
      (X 3 - X 4 * X 2) ^ 4 - 2 * (X 0 + X 1) * X 2 ^ 2 * (X 3 - X 4 * X 2) ^ 2 +
        (X 0 - X 1) ^ 2 * X 2 ^ 4 := rfl

/-- Evaluation of `MvPolynomial.combineSquaresDvdPoly` along `aeval v`. -/
@[simp, grind =] theorem aeval_combineSquaresDvdPoly {R : Type*} [CommRing R] (v : Fin 5 → R) :
    MvPolynomial.aeval v combineSquaresDvdPoly =
      (v 3 - v 4 * v 2) ^ 4 - 2 * (v 0 + v 1) * v 2 ^ 2 * (v 3 - v 4 * v 2) ^ 2 +
        (v 0 - v 1) ^ 2 * v 2 ^ 4 := by simp [combineSquaresDvdPoly]

end MvPolynomial

namespace GaussianInt

/-! ### Diophantine integer test in `ℤ[i]` -/

section IntTest

/-- **Pell-3 integrality lemma**: every solution `(Z, Y)` in `GaussianInt` to
`Z ^ 2 - 3 * Y ^ 2 = 1` consists of rational integers. -/
theorem isInt_of_sq_sub_three_mul_sq_eq_one {Z Y : GaussianInt} (h : Z ^ 2 - 3 * Y ^ 2 = 1) :
    Z.IsInt ∧ Y.IsInt := by
  rcases Z with ⟨z1, z2⟩; rcases Y with ⟨y1, y2⟩
  have hre : z1 ^ 2 - z2 ^ 2 - 3 * (y1 ^ 2 - y2 ^ 2) = 1 := by
    have := congrArg Zsqrtd.re h
    simp only [sq, Zsqrtd.re_sub, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_one,
      Zsqrtd.re_ofNat, Zsqrtd.im_ofNat] at this; norm_num at this; linarith only [this]
  have him : 2 * z1 * z2 - 6 * y1 * y2 = 0 := by
    have := congrArg Zsqrtd.im h
    simp only [sq, Zsqrtd.im_sub, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.im_one,
      Zsqrtd.re_ofNat, Zsqrtd.im_ofNat] at this; norm_num at this; linarith only [this]
  have hid : (z1 ^ 2 + z2 ^ 2 - 3 * (y1 ^ 2 + y2 ^ 2)) ^ 2 + 12 * (z1 * y2 - z2 * y1) ^ 2 =
      (z1 ^ 2 - z2 ^ 2 - 3 * (y1 ^ 2 - y2 ^ 2)) ^ 2 + (2 * z1 * z2 - 6 * y1 * y2) ^ 2 := by ring
  rw [hre, him] at hid
  have hw0 : z1 * y2 - z2 * y1 = 0 := by
    by_contra hne; have := sq_pos_of_ne_zero hne
    nlinarith only [hid, this, sq_nonneg (z1 ^ 2 + z2 ^ 2 - 3 * (y1 ^ 2 + y2 ^ 2))]
  have hsq1 : (z1 ^ 2 + z2 ^ 2 - 3 * (y1 ^ 2 + y2 ^ 2)) ^ 2 = 1 := by
    rw [hw0] at hid; linarith only [hid]
  rcases sq_eq_one_iff.mp hsq1 with hpos | hneg
  · have hz2y2 := int_sq_eq_prime_mul_sq Nat.prime_three (by linarith only [hre, hpos] :
      z2 ^ 2 = 3 * y2 ^ 2)
    simp [isInt_iff, hz2y2.1, hz2y2.2]
  · have himp : z2 ^ 2 + 1 = 3 * y2 ^ 2 := by linarith only [hre, hneg]
    set q := z2 / 3; set r := z2 % 3
    have hz2_eq : z2 = 3 * q + r := by omega
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rw [hz2_eq] at himp
    rcases hr with hr0 | hr1 | hr2
    · rw [hr0] at himp
      have : 3 * (3 * q ^ 2 - y2 ^ 2) + 1 = 0 := by linear_combination himp
      omega
    · rw [hr1] at himp
      have : 3 * (3 * q ^ 2 + 2 * q - y2 ^ 2) + 2 = 0 := by linear_combination himp
      omega
    · rw [hr2] at himp
      have : 3 * (3 * q ^ 2 + 4 * q + 1 - y2 ^ 2) + 2 = 0 := by linear_combination himp
      omega

/-- First polynomial condition of the Matiyasevich--Sun integer test in `ℤ[i]`. -/
def intTestEq (U V Y : GaussianInt) : GaussianInt :=
  4 * (2 * V * (2 * (2 * U + 1) ^ 2 + 1) - Y) ^ 2 - 3 * Y ^ 2 - 1

/-- Definitional unfolding of `GaussianInt.intTestEq`. -/
theorem intTestEq_def (U V Y : GaussianInt) :
    intTestEq U V Y = 4 * (2 * V * (2 * (2 * U + 1) ^ 2 + 1) - Y) ^ 2 - 3 * Y ^ 2 - 1 := rfl

/-- Second polynomial expression (required to be a square) of the integer test in `ℤ[i]`. -/
def intTestSq (U X Y : GaussianInt) : GaussianInt :=
  3 * Y ^ 2 * (2 * U + 1 - X * Y) ^ 2 + 1

/-- Definitional unfolding of `GaussianInt.intTestSq`. -/
theorem intTestSq_def (U X Y : GaussianInt) :
    intTestSq U X Y = 3 * Y ^ 2 * (2 * U + 1 - X * Y) ^ 2 + 1 := rfl

private lemma pell_pow_mod_sq (a b : ℤ) :
    ∀ k : ℕ, 1 ≤ k →
      let z : ℤ√3 := (⟨a, b⟩ : ℤ√3) ^ k
      b ∣ z.im ∧ b ∣ (z.re - a ^ k) ∧ b ^ 2 ∣ (z.im - (k : ℤ) * a ^ (k - 1) * b)
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    obtain ⟨hd1, hre1, him1⟩ := pell_pow_mod_sq a b (k + 1) (by omega)
    dsimp only at hd1 hre1 him1 ⊢
    rw [pow_succ (⟨a, b⟩ : ℤ√3) (k + 1), Zsqrtd.re_mul, Zsqrtd.im_mul]
    set c := ((⟨a, b⟩ : ℤ√3) ^ (k + 1)).re; set d := ((⟨a, b⟩ : ℤ√3) ^ (k + 1)).im
    refine ⟨dvd_add (dvd_mul_left b c) (dvd_mul_of_dvd_left hd1 a), ?_, ?_⟩
    · rw [show c * a + 3 * d * b - a ^ (k + 2) = (c - a ^ (k + 1)) * a + 3 * d * b by ring]
      exact dvd_add (dvd_mul_of_dvd_left hre1 a) (dvd_mul_left b (3 * d))
    · change b ^ 2 ∣ c * b + d * a - ((k + 2 : ℕ) : ℤ) * a ^ (k + 1) * b
      rw [show c * b + d * a - ((k + 2 : ℕ) : ℤ) * a ^ (k + 1) * b =
        (c - a ^ (k + 1)) * b + (d - ((k + 1 : ℕ) : ℤ) * a ^ k * b) * a by push_cast; ring]
      exact dvd_add (by rw [sq]; exact mul_dvd_mul_right hre1 b) (dvd_mul_of_dvd_left him1 a)

private lemma exists_pell3_mod_period (m : ℤ) (hm : 3 ≤ m) :
    ∃ n : ℕ, 1 ≤ n ∧
      let fund : Pell.Solution₁ 3 := Pell.Solution₁.mk 2 1 (by decide)
      4 * m ∣ (fund ^ n).x + 2 * (fund ^ n).y ∧
        0 < (fund ^ n).y ∧ (fund ^ n).y ≠ 1 ∧ Odd (fund ^ n).y := by
  let fund : Pell.Solution₁ 3 := Pell.Solution₁.mk 2 1 (by decide)
  set M : ℕ := (4 * m).natAbs; have : NeZero M := ⟨by omega⟩
  let f : ℕ → ZMod M × ZMod M := fun k ↦ ((fund ^ k).x, (fund ^ k).y)
  obtain ⟨i, -, j, -, hij, hfij⟩ :=
    Set.infinite_univ.exists_ne_map_eq_of_mapsTo (Set.mapsTo_univ f _) Set.finite_univ
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hfij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  set p : ℕ := j - i; have hp1 : 1 ≤ p := Nat.sub_pos_of_lt hlt
  have hfp : fund ^ p = (fund ^ i)⁻¹ * fund ^ j := by
    rw [← Nat.add_sub_of_le hlt.le, pow_add, inv_mul_cancel_left]
  have hyp_mod : ((fund ^ p).y : ZMod M) = 0 := by
    have hxij : ((fund ^ i).x : ZMod M) = (fund ^ j).x := (Prod.ext_iff.mp hfij).1
    have hyij : ((fund ^ i).y : ZMod M) = (fund ^ j).y := (Prod.ext_iff.mp hfij).2
    rw [hfp, Pell.Solution₁.y_mul, Pell.Solution₁.x_inv, Pell.Solution₁.y_inv]
    push_cast; rw [← hxij, ← hyij]; ring
  have hdvd_yp : 4 * m ∣ (fund ^ p).y := by
    rw [← Int.natAbs_dvd]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp hyp_mod
  have hyp_pos : 0 < (fund ^ p).y := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hp1
    simpa [hk, add_comm] using Pell.Solution₁.y_pow_succ_pos (by decide : 0 < fund.x)
      (by decide : 0 < fund.y) k
  have hp_ne1 : p ≠ 1 := by
    intro hp_eq; have := Int.le_of_dvd hyp_pos hdvd_yp
    rw [hp_eq] at this; change 4 * m ≤ 1 at this; omega
  set n : ℕ := p - 1; have hn1 : 1 ≤ n := by omega
  have hyn_pos : 0 < (fund ^ n).y := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn1
    simpa [hk, add_comm] using Pell.Solution₁.y_pow_succ_pos (by decide : 0 < fund.x)
      (by decide : 0 < fund.y) k
  have hyn_eq : (fund ^ p).y = (fund ^ n).x + 2 * (fund ^ n).y := by
    rw [show p = n + 1 by omega, pow_succ, Pell.Solution₁.y_mul]; simp [fund]; ring
  have hyn_ne1 : (fund ^ n).y ≠ 1 := by
    intro h1; have hprop := (fund ^ n).prop; rw [h1] at hprop
    have hx2 : (fund ^ n).x = 2 := by
      nlinarith only [hprop, Pell.Solution₁.x_pow_pos (by decide : 0 < fund.x) n]
    have := Int.le_of_dvd hyp_pos hdvd_yp; omega
  have hyn_odd : Odd (fund ^ n).y := by
    rcases (hyn_eq ▸ dvd_trans ⟨m, by ring⟩ hdvd_yp :
      (4 : ℤ) ∣ (fund ^ n).x + 2 * (fund ^ n).y) with ⟨t, ht⟩
    have heven_x : Even (fund ^ n).x := ⟨2 * t - (fund ^ n).y, by omega⟩
    rw [← Int.not_even_iff_odd]; rintro ⟨ry, hry⟩; rcases heven_x with ⟨rx, hrx⟩
    have hprop := (fund ^ n).prop
    have : (fund ^ n).x ^ 2 - 3 * (fund ^ n).y ^ 2 = 4 * (rx ^ 2 - 3 * ry ^ 2) := by
      rw [hrx, hry]; ring
    omega
  exact ⟨n, hn1, hyn_eq ▸ hdvd_yp, hyn_pos, hyn_ne1, hyn_odd⟩

/-- Forward witness direction of the integer test with rational-integer witnesses `V, X, Y, W`. -/
theorem exists_int_intTest_of_isInt {U : GaussianInt} (hU : U.IsInt) :
    ∃ V X Y W : ℤ, V ≠ 0 ∧ intTestEq U V Y = 0 ∧ intTestSq U X Y = (W : GaussianInt) ^ 2 := by
  have hUeq : (U.re : GaussianInt) = U := hU.intCast_re_eq
  set u : ℤ := U.re; set m : ℤ := 2 * (2 * u + 1) ^ 2 + 1
  have hm3 : 3 ≤ m := by nlinarith only [sq_pos_of_ne_zero (by omega : 2 * u + 1 ≠ 0)]
  let fund : Pell.Solution₁ 3 := Pell.Solution₁.mk 2 1 (by decide)
  obtain ⟨n, -, hdvd_sum, hY_pos, hY_ne1, hY_odd⟩ := exists_pell3_mod_period m hm3
  set xn : ℤ := (fund ^ n).x; set Y : ℤ := (fund ^ n).y; set V : ℤ := (xn + 2 * Y) / (4 * m)
  have hV_mul : 4 * m * V = xn + 2 * Y := Int.mul_ediv_cancel' hdvd_sum
  have hV_ne : V ≠ 0 := by
    intro hV0; have := Pell.Solution₁.x_pow_pos (by decide : 0 < fund.x) n
    rw [hV0, mul_zero] at hV_mul; omega
  have hE : 4 * (2 * V * m - Y) ^ 2 - 3 * Y ^ 2 - 1 = 0 := by
    have h2 : 2 * (2 * V * m - Y) = xn := by linarith only [hV_mul]
    have hsq : 4 * (2 * V * m - Y) ^ 2 = xn ^ 2 := by rw [← h2]; ring
    linarith only [hsq, (fund ^ n).prop]
  set ℓ : ℕ := ((2 * u + 1) % (2 * Y) + 2 * Y).toNat
  have hℓ_nn : 0 ≤ (2 * u + 1) % (2 * Y) := Int.emod_nonneg (2 * u + 1) (by omega)
  have hℓ_cast : (ℓ : ℤ) = (2 * u + 1) % (2 * Y) + 2 * Y := Int.toNat_of_nonneg (by omega)
  have hℓ_pos : 1 ≤ ℓ := by omega
  have hdiv := Int.emod_add_mul_ediv (2 * u + 1) (2 * Y)
  have hℓ_odd : Odd ℓ := by
    rw [← Int.odd_natCast, hℓ_cast]
    have : (2 * u + 1) % (2 * Y) = (2 * u + 1) - 2 * (Y * ((2 * u + 1) / (2 * Y))) := by
      linarith only [hdiv]
    exact ⟨(2 * u + 1) % (2 * Y) / 2 + Y, by omega⟩
  have hℓ_modY : Y ∣ (ℓ : ℤ) - (2 * u + 1) := by
    rw [hℓ_cast]; simpa [sub_add_eq_add_sub, mul_comm] using dvd_add
      (⟨-((2 * u + 1) / (2 * Y)) * 2, by linarith only [hdiv]⟩ :
        Y ∣ (2 * u + 1) % (2 * Y) - (2 * u + 1)) ⟨2, by ring⟩
  let z : ℤ√3 := ⟨xn, Y⟩
  have hpow_coe : ∀ k : ℕ, (((fund ^ n) ^ k : Pell.Solution₁ 3) : ℤ√3) = z ^ k := fun k ↦ by
    induction k with | zero => rfl | succ k ih => rw [pow_succ, pow_succ, ← ih]; rfl
  obtain ⟨⟨q, hq⟩, -, him_mod⟩ := pell_pow_mod_sq xn Y ℓ hℓ_pos
  obtain ⟨k, hk⟩ := hℓ_odd
  have ha_pow_mod : Y ∣ xn ^ (ℓ - 1) - 1 := by
    rw [show ℓ - 1 = 2 * k by omega, pow_mul]
    simpa using dvd_trans ⟨3 * Y, by linarith only [(fund ^ n).prop]⟩
      (sub_dvd_pow_sub_pow (xn ^ 2) 1 k)
  have him_ℓ : Y ^ 2 ∣ ((z ^ ℓ).im - (ℓ : ℤ) * Y) := by
    rw [show (z ^ ℓ).im - (ℓ : ℤ) * Y =
      ((z ^ ℓ).im - (ℓ : ℤ) * xn ^ (ℓ - 1) * Y) + (ℓ : ℤ) * (xn ^ (ℓ - 1) - 1) * Y by ring]
    exact dvd_add him_mod (by
      rw [sq, show (ℓ : ℤ) * (xn ^ (ℓ - 1) - 1) * Y = (ℓ : ℤ) * ((xn ^ (ℓ - 1) - 1) * Y) by ring]
      exact dvd_mul_of_dvd_right (mul_dvd_mul_right ha_pow_mod Y) _)
  have hY_dvd_qℓ : Y ∣ q - (ℓ : ℤ) :=
    (Int.mul_dvd_mul_iff_left (by omega : Y ≠ 0)).mp <| by
      rw [← sq, mul_sub, ← hq, mul_comm Y (ℓ : ℤ)]; exact him_ℓ
  obtain ⟨X, hX⟩ := dvd_sub_comm.mp (by
    convert dvd_add hℓ_modY hY_dvd_qℓ using 1; ring : Y ∣ q - (2 * u + 1))
  have hW_sq : 3 * Y ^ 2 * (2 * u + 1 - X * Y) ^ 2 + 1 = (z ^ ℓ).re ^ 2 := by
    have hprop := ((fund ^ n) ^ ℓ).prop
    change (((fund ^ n) ^ ℓ : Pell.Solution₁ 3) : ℤ√3).re ^ 2 -
        3 * (((fund ^ n) ^ ℓ : Pell.Solution₁ 3) : ℤ√3).im ^ 2 = 1 at hprop
    rw [hpow_coe ℓ, hq, show q = 2 * u + 1 - X * Y by linarith only [hX]] at hprop
    linarith only [hprop]
  refine ⟨V, X, Y, (z ^ ℓ).re, hV_ne, ?_, ?_⟩
  · rw [← hUeq, intTestEq_def]; exact_mod_cast hE
  · rw [← hUeq, intTestSq_def]; exact_mod_cast hW_sq

/-- **Matiyasevich--Sun Integer Test in `ℤ[i]`**: `U.IsInt` holds if and only if there exist
`V, X, Y : GaussianInt` with `V ≠ 0`, `intTestEq U V Y = 0`, and `IsSquare (intTestSq U X Y)`. -/
theorem isInt_iff_exists_intTest (U : GaussianInt) :
    U.IsInt ↔
      ∃ V X Y : GaussianInt, V ≠ 0 ∧ intTestEq U V Y = 0 ∧ IsSquare (intTestSq U X Y) := by
  constructor
  · intro hU; obtain ⟨V, X, Y, W, hV, hE, hW⟩ := exists_int_intTest_of_isInt hU
    exact ⟨V, X, Y, Int.cast_ne_zero.mpr hV, hE, W, by simpa [sq] using hW⟩
  · rintro ⟨V, X, Y, hV, hE, ⟨W, hW⟩⟩
    set A : GaussianInt := 2 * (2 * U + 1) ^ 2 + 1; set Z : GaussianInt := 2 * (2 * V * A - Y)
    have hZ_eq : Z ^ 2 - 3 * Y ^ 2 = 1 := by
      rw [intTestEq_def] at hE; linear_combination hE
    obtain ⟨hZ_int, hY_int⟩ := isInt_of_sq_sub_three_mul_sq_eq_one hZ_eq
    obtain ⟨_, hP_int⟩ := isInt_of_sq_sub_three_mul_sq_eq_one
      (by rw [intTestSq_def] at hW; linear_combination -hW :
        W ^ 2 - 3 * (Y * (2 * U + 1 - X * Y)) ^ 2 = 1)
    set z : ℤ := Z.re; set y : ℤ := Y.re
    have hZ_cast : (z : GaussianInt) = Z := hZ_int.intCast_re_eq
    have hY_cast : (y : GaussianInt) = Y := hY_int.intCast_re_eq
    have hzy_pell : z ^ 2 - 3 * y ^ 2 = 1 := by
      apply Int.cast_injective (α := GaussianInt); push_cast; rw [hZ_cast, hY_cast]; exact hZ_eq
    have hz_even : Even z := by change Even (2 * (2 * V * A - Y)).re; rw [Zsqrtd.re_mul]; simp
    have hy_ne : y ≠ 0 := by
      intro hy0; rw [hy0] at hzy_pell; obtain ⟨k, hk⟩ := hz_even
      have : 4 * k ^ 2 = 1 := by rw [hk] at hzy_pell; linarith only [hzy_pell]
      omega
    have hy_odd : Odd y := by
      obtain ⟨k, hk⟩ := hz_even; rw [← Int.not_even_iff_odd]; rintro ⟨r, hr⟩
      have : z ^ 2 - 3 * y ^ 2 = 4 * (k ^ 2 - 3 * r ^ 2) := by rw [hk, hr]; ring
      omega
    have hnorm_eq : 16 * V.norm * A.norm = (z + 2 * y) ^ 2 := by
      have h1 := congrArg Zsqrtd.norm (show Z + 2 * Y = 4 * V * A by dsimp [Z]; ring)
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, ← hZ_cast, ← hY_cast,
        show ((z : GaussianInt) + 2 * (y : GaussianInt)).norm = (z + 2 * y) ^ 2 by
          rw [show (z : GaussianInt) + 2 * (y : GaussianInt) = ((z + 2 * y : ℤ) : GaussianInt) by
            push_cast; ring, Zsqrtd.norm_intCast, sq],
        show (4 : GaussianInt).norm = 16 by decide] at h1
      linarith only [h1]
    have hAn_le : A.norm ≤ y ^ 2 := by
      have hy1 : 1 ≤ y ^ 2 := by nlinarith only [sq_pos_of_ne_zero hy_ne]
      have hnb : (z + 2 * y) ^ 2 ≤ 16 * y ^ 2 := by
        nlinarith only [hy1, sq_nonneg (z - 2 * y), hzy_pell]
      nlinarith only [hnorm_eq, hnb, norm_pos.mpr hV, norm_nonneg A]
    have hy_dvd_uim : y ∣ U.im := by
      have him := hP_int; rw [isInt_iff, ← hY_cast] at him
      simp only [Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, zero_mul, add_zero,
        Zsqrtd.im_sub, Zsqrtd.im_add, Zsqrtd.im_one, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat] at him
      norm_num at him
      have h2u : y ∣ 2 * U.im :=
        ⟨X.im, him.elim (fun hy0 ↦ absurd hy0 hy_ne) fun h2 ↦ by linarith only [h2]⟩
      obtain ⟨k, hk⟩ := hy_odd
      exact IsCoprime.dvd_of_dvd_mul_left ⟨-1, k + 1, by rw [hk]; ring⟩ h2u
    rw [isInt_iff]; by_contra huim
    have huim_le : y ^ 2 ≤ U.im ^ 2 := by
      obtain ⟨q, hq⟩ := hy_dvd_uim
      have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact huim hq
      nlinarith only [sq_pos_of_ne_zero hq0,
        show U.im ^ 2 = y ^ 2 * q ^ 2 by rw [hq]; ring, sq_nonneg y]
    set a : ℤ := 2 * U.re + 1; set b : ℤ := 2 * U.im
    have ha1 : 1 ≤ a ^ 2 := by nlinarith only [sq_pos_of_ne_zero (by omega : a ≠ 0)]
    have hAn_id : A.norm = (2 * (a ^ 2 + b ^ 2) - 1) ^ 2 + 8 * a ^ 2 := by
      dsimp [A, a, b]
      simp only [Zsqrtd.norm_def, sq, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul,
        Zsqrtd.re_one, Zsqrtd.im_one, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat]; ring
    have hAn_gt : U.im ^ 2 < A.norm := by
      have hb2 : b ^ 2 = 4 * U.im ^ 2 := by dsimp [b]; ring
      have h8 : 8 * U.im ^ 2 + 1 ≤ 2 * (a ^ 2 + b ^ 2) - 1 := by linarith only [ha1, hb2]
      have hsq_ge : (8 * U.im ^ 2 + 1) ^ 2 ≤ (2 * (a ^ 2 + b ^ 2) - 1) ^ 2 := by
        nlinarith only [h8, sq_nonneg (2 * (a ^ 2 + b ^ 2) - 1 - (8 * U.im ^ 2 + 1))]
      nlinarith only [hAn_id, ha1, hsq_ge, sq_nonneg (U.im ^ 2)]
    linarith only [hAn_le, huim_le, hAn_gt]

end IntTest

/-! ### Matiyasevich--Sun rationality criterion (`[MS20, Theorem 1.2]`) -/

section RationalityCriterion

/-- The Matiyasevich--Sun denominator `2 * ∏ k, (3 * x k + 1)` for `x : Fin n → GaussianInt`. -/
def msDenom {n : ℕ} (x : Fin n → GaussianInt) : GaussianInt := 2 * ∏ k : Fin n, (3 * x k + 1)

/-- Definitional unfolding of `GaussianInt.msDenom`. -/
theorem msDenom_def {n : ℕ} (x : Fin n → GaussianInt) :
    msDenom x = 2 * ∏ k : Fin n, (3 * x k + 1) := rfl

private lemma three_mul_add_one_ne_zero (z : GaussianInt) : 3 * z + 1 ≠ 0 := by
  intro h; have hre := congrArg Zsqrtd.re h
  simp only [Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, Zsqrtd.re_one,
    Zsqrtd.re_zero, zero_mul, mul_zero, add_zero] at hre
  omega

/-- `GaussianInt.msDenom x` is always nonzero. -/
theorem msDenom_ne_zero {n : ℕ} (x : Fin n → GaussianInt) : msDenom x ≠ 0 := by
  rw [msDenom_def]
  exact mul_ne_zero (by decide)
    (Finset.prod_ne_zero_iff.mpr fun k _ ↦ three_mul_add_one_ne_zero (x k))

/-- If every coordinate `x k` is a rational integer, then so is `GaussianInt.msDenom x`. -/
theorem msDenom_isInt_of_forall_isInt {n : ℕ} {x : Fin n → GaussianInt}
    (hx : ∀ k : Fin n, (x k).IsInt) : (msDenom x).IsInt := by
  rw [msDenom_def]
  exact (isInt_intCast 2).mul
    (IsInt.prod Finset.univ _ fun k _ ↦ ((isInt_intCast 3).mul (hx k)).add isInt_one)

/-- The Matiyasevich--Sun rational-test sum `y + ∑ k : Fin n, x k / y ^ (k + 1)` in `ℂ`,
where `y = GaussianInt.msDenom x`. -/
noncomputable def msRatioSum {n : ℕ} (x : Fin n → GaussianInt) : ℂ :=
  (msDenom x : ℂ) + ∑ k : Fin n, (x k : ℂ) / (msDenom x : ℂ) ^ (k.1 + 1)

/-- Definitional unfolding of `GaussianInt.msRatioSum`. -/
theorem msRatioSum_def {n : ℕ} (x : Fin n → GaussianInt) :
    msRatioSum x = (msDenom x : ℂ) + ∑ k : Fin n, (x k : ℂ) / (msDenom x : ℂ) ^ (k.1 + 1) := rfl

private lemma int_one_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    nlinarith only [hf a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma four_mul_norm_le_three_mul_add_one (z : GaussianInt) :
    4 * z.norm ≤ (3 * z + 1).norm := by
  rcases z with ⟨a, b⟩
  simp only [Zsqrtd.norm_def, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul,
    Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, Zsqrtd.re_one, Zsqrtd.im_one]; norm_num
  have ha : 0 ≤ 5 * a ^ 2 + 6 * a + 1 := by
    rcases le_or_gt 0 a with h0 | h0
    · nlinarith only [h0]
    · rcases eq_or_lt_of_le (show a ≤ -1 by omega) with rfl | hlt
      · norm_num
      · nlinarith only [show a + 1 ≤ -1 by omega]
  nlinarith only [ha, sq_nonneg b]

private lemma sixteen_mul_norm_le_norm_msDenom {n : ℕ} (x : Fin n → GaussianInt) (k : Fin n) :
    16 * (x k).norm ≤ (msDenom x).norm := by
  rw [msDenom_def, Zsqrtd.norm_mul, show (2 : GaussianInt).norm = 4 by decide]
  have hprod_ge : (3 * x k + 1).norm ≤ ∏ j : Fin n, (3 * x j + 1).norm := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    exact le_mul_of_one_le_right (norm_nonneg _)
      (int_one_le_prod _ _ fun j _ ↦ norm_pos.mpr (three_mul_add_one_ne_zero (x j)))
  have hnorm_prod : (∏ j : Fin n, (3 * x j + 1)).norm = ∏ j : Fin n, (3 * x j + 1).norm :=
    map_prod (Zsqrtd.normMonoidHom (d := -1)) _ _
  linarith only [four_mul_norm_le_three_mul_add_one (x k), hprod_ge, hnorm_prod]

private lemma four_le_norm_msDenom {n : ℕ} (x : Fin n → GaussianInt) : 4 ≤ (msDenom x).norm := by
  rw [msDenom_def, Zsqrtd.norm_mul, show (2 : GaussianInt).norm = 4 by decide]
  have hprod : 1 ≤ (∏ j : Fin n, (3 * x j + 1)).norm := by
    rw [show (∏ j : Fin n, (3 * x j + 1)).norm = ∏ j : Fin n, (3 * x j + 1).norm from
      map_prod (Zsqrtd.normMonoidHom (d := -1)) _ _]
    exact int_one_le_prod _ _ fun j _ ↦ norm_pos.mpr (three_mul_add_one_ne_zero (x j))
  linarith only [hprod]

private lemma geometric_half_sum_lt_two (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k < 2 := by
  have hval : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ k = 2 - (1 / 2 : ℝ) ^ m := by
    intro m; induction m with
    | zero => simp; norm_num
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  rcases n with _ | n; · simp
  · rw [hval]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    linarith only [hpos]

private lemma norm_msRatioSum_sub_msDenom_lt {n : ℕ} (x : Fin n → GaussianInt) :
    ‖msRatioSum x - (msDenom x : ℂ)‖ < 1 / 2 := by
  set y : GaussianInt := msDenom x
  have hy_norm_real : 4 ≤ ‖(y : ℂ)‖ ^ 2 := by
    have : (y.norm : ℝ) = ‖(y : ℂ)‖ ^ 2 := by rw [intCast_real_norm, Complex.normSq_eq_norm_sq]
    linarith only [this, show (4 : ℝ) ≤ y.norm by exact_mod_cast four_le_norm_msDenom x]
  have hy_ge2 : 2 ≤ ‖(y : ℂ)‖ := by nlinarith only [hy_norm_real, _root_.norm_nonneg (y : ℂ)]
  rw [msRatioSum_def, add_sub_cancel_left]
  have hstep1 : ‖∑ k : Fin n, (x k : ℂ) / (y : ℂ) ^ (k.1 + 1)‖ ≤
      ∑ k : Fin n, ‖(x k : ℂ)‖ / ‖(y : ℂ)‖ ^ (k.1 + 1) :=
    (_root_.norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ by
      rw [Complex.norm_div, Complex.norm_pow])
  have hstep2 : ∑ k : Fin n, ‖(x k : ℂ)‖ / ‖(y : ℂ)‖ ^ (k.1 + 1) ≤
      (1 / 4 : ℝ) * ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (1 / 2 : ℝ) ^ k), Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hxk_sq : 16 * ‖(x k : ℂ)‖ ^ 2 ≤ ‖(y : ℂ)‖ ^ 2 := by
      have h1 : ((16 * (x k).norm : ℤ) : ℝ) ≤ (y.norm : ℝ) := by
        exact_mod_cast sixteen_mul_norm_le_norm_msDenom x k
      push_cast at h1; rwa [intCast_real_norm, intCast_real_norm, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq] at h1
    have hxk_le : ‖(x k : ℂ)‖ ≤ (1 / 4 : ℝ) * ‖(y : ℂ)‖ := by
      nlinarith only [hxk_sq, _root_.norm_nonneg (x k : ℂ), _root_.norm_nonneg (y : ℂ)]
    have hy_pos : (0 : ℝ) < ‖(y : ℂ)‖ := by linarith only [hy_ge2]
    calc ‖(x k : ℂ)‖ / ‖(y : ℂ)‖ ^ (k.1 + 1)
        ≤ ((1 / 4 : ℝ) * ‖(y : ℂ)‖) / (‖(y : ℂ)‖ ^ k.1 * ‖(y : ℂ)‖) := by
          rw [pow_succ]; exact div_le_div_of_nonneg_right hxk_le (by positivity)
      _ = (1 / 4 : ℝ) / ‖(y : ℂ)‖ ^ k.1 := by field_simp [hy_pos.ne']
      _ ≤ (1 / 4 : ℝ) / (2 : ℝ) ^ k.1 := div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_left₀ (by norm_num) hy_ge2 k.1)
      _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k.1 := by rw [one_div, one_div, inv_pow, div_eq_mul_inv]
  linarith only [hstep1, hstep2, geometric_half_sum_lt_two n]

private lemma fin_base_expansion_zero {M : ℤ} (hM : 2 ≤ |M|) :
    ∀ {n : ℕ} (a : Fin n → ℤ), (∀ k, |a k| < |M|) →
      (∑ k : Fin n, a k * M ^ (n - 1 - k.1) = 0) → ∀ k, a k = 0
  | 0, _, _, _, k => Fin.elim0 k
  | n + 1, a, hbd, hsum, k => by
    rw [Fin.sum_univ_castSucc] at hsum
    have hlast_eq : n + 1 - 1 - (Fin.last n).1 = 0 := by simp
    have hsplit : ∑ i : Fin n, a i.castSucc * M ^ (n + 1 - 1 - i.castSucc.1) =
        M * ∑ i : Fin n, a i.castSucc * M ^ (n - 1 - i.1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hexp : n + 1 - 1 - i.castSucc.1 = (n - 1 - i.1) + 1 := by
        simp [Fin.val_castSucc]; omega
      rw [hexp, pow_succ']; ring
    rw [hlast_eq, pow_zero, mul_one, hsplit] at hsum
    have hdvd : M ∣ a (Fin.last n) :=
      ⟨-(∑ i : Fin n, a i.castSucc * M ^ (n - 1 - i.1)), by linarith only [hsum]⟩
    have hlast : a (Fin.last n) = 0 := by
      obtain ⟨q, hq⟩ := hdvd; by_contra hne
      have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hne hq
      have hmul : |M| ≤ |a (Fin.last n)| := by
        rw [hq, abs_mul]; nlinarith only [Int.one_le_abs hq0, abs_nonneg M]
      linarith only [hmul, hbd (Fin.last n)]
    rw [hlast, add_zero] at hsum
    have hM0 : M ≠ 0 := by intro h0; simp [h0] at hM
    exact Fin.lastCases hlast (fin_base_expansion_zero hM (fun i ↦ a i.castSucc)
      (fun i ↦ hbd i.castSucc) ((mul_eq_zero.mp hsum).resolve_left hM0)) k

/-- **Matiyasevich--Sun Rationality Criterion**: for `x : Fin n → GaussianInt`,
`msRatioSum x ∈ Set.range ((↑) : ℚ → ℂ) ↔ ∀ k : Fin n, (x k).IsInt`. -/
theorem msRatioSum_mem_ratCast_iff {n : ℕ} (x : Fin n → GaussianInt) :
    msRatioSum x ∈ Set.range ((↑) : ℚ → ℂ) ↔ ∀ k : Fin n, (x k).IsInt := by
  constructor
  · rintro ⟨q, hq⟩; set y : GaussianInt := msDenom x
    have hy_norm_4 : 4 ≤ y.norm := four_le_norm_msDenom x
    have hy_int : y.IsInt := by
      have hy_im_lt : |(y.im : ℝ)| < 1 / 2 := by
        have him : ((y : ℂ) - (msRatioSum x)).im = (y.im : ℝ) := by
          rw [← hq, Complex.sub_im, Complex.ratCast_im, sub_zero, intCast_im]
        rw [← him]; exact (Complex.abs_im_le_norm _).trans_lt (by
          rw [norm_sub_rev]; exact norm_msRatioSum_sub_msDenom_lt x)
      rw [isInt_iff]; by_contra hy0
      have hy1 : (1 : ℝ) ≤ (y.im : ℝ) ^ 2 := by
        exact_mod_cast (by nlinarith only [sq_pos_of_ne_zero hy0] : (1 : ℤ) ≤ y.im ^ 2)
      nlinarith only [hy1, abs_lt.mp hy_im_lt]
    have hy_cast : (y : ℂ) = (y.re : ℂ) := by
      simpa using congrArg toComplex hy_int.intCast_re_eq.symm
    have him_zero : ∑ k : Fin n, ((x k).im : ℝ) / (y.re : ℝ) ^ (k.1 + 1) = 0 := by
      have h0 := congrArg Complex.im hq
      rw [Complex.ratCast_im, msRatioSum_def, Complex.add_im, hy_cast, Complex.intCast_im,
        zero_add, Complex.im_sum] at h0
      have hsum : ∑ k : Fin n, ((x k : ℂ) / (y.re : ℂ) ^ (k.1 + 1)).im =
          ∑ k : Fin n, ((x k).im : ℝ) / (y.re : ℝ) ^ (k.1 + 1) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [show ((y.re : ℂ) ^ (k.1 + 1)) = (((y.re : ℝ) ^ (k.1 + 1) : ℝ) : ℂ) by push_cast; rfl,
            Complex.div_ofReal_im, intCast_im]
      exact hsum.symm.trans h0.symm
    have hy_norm_eq : y.norm = y.re ^ 2 := by rw [Zsqrtd.norm_def, isInt_iff.mp hy_int]; ring
    have hy_abs2 : 2 ≤ |y.re| := by
      have : (2 : ℤ) ^ 2 ≤ |y.re| ^ 2 := by rw [sq_abs]; linarith only [hy_norm_4, hy_norm_eq]
      nlinarith only [this, abs_nonneg y.re]
    have hyre_ne : (y.re : ℝ) ≠ 0 := by
      intro h0; have h1 : y.re = 0 := by exact_mod_cast h0
      rw [h1] at hy_abs2; simp at hy_abs2
    have hpoly_zero : ∑ k : Fin n, (x k).im * y.re ^ (n - 1 - k.1) = 0 := by
      have hmul := congrArg (· * (y.re : ℝ) ^ n) him_zero; rw [zero_mul, Finset.sum_mul] at hmul
      have hreal_sum : ∑ k : Fin n, ((x k).im : ℝ) * (y.re : ℝ) ^ (n - 1 - k.1) = 0 := by
        rw [← hmul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsplit : n = (k.1 + 1) + (n - 1 - k.1) := by omega
        rw [show (y.re : ℝ) ^ n = (y.re : ℝ) ^ (k.1 + 1) * (y.re : ℝ) ^ (n - 1 - k.1) by
          rw [← pow_add, ← hsplit]]; field_simp [hyre_ne]
      exact_mod_cast hreal_sum
    have hbd : ∀ k : Fin n, |(x k).im| < |y.re| := fun k ↦ by
      have hnorm_xk : (x k).im ^ 2 ≤ (x k).norm := by
        rw [Zsqrtd.norm_def]; nlinarith only [sq_nonneg (x k).re]
      exact sq_lt_sq.mp (by simpa [sq_abs] using (by
        nlinarith only [sixteen_mul_norm_le_norm_msDenom x k, hnorm_xk, hy_norm_eq, hy_norm_4] :
          (x k).im ^ 2 < y.re ^ 2))
    intro k; rw [isInt_iff]
    exact fin_base_expansion_zero hy_abs2 (fun j ↦ (x j).im) hbd hpoly_zero k
  · intro hx; have hy_int := msDenom_isInt_of_forall_isInt hx
    let q : ℚ := (msDenom x).re + ∑ k : Fin n, ((x k).re : ℚ) / ((msDenom x).re : ℚ) ^ (k.1 + 1)
    refine ⟨q, ?_⟩; rw [msRatioSum_def]
    have hyc : (msDenom x : ℂ) = ((msDenom x).re : ℂ) := by
      simpa using congrArg toComplex hy_int.intCast_re_eq.symm
    have hxc : ∀ k : Fin n, (x k : ℂ) = ((x k).re : ℂ) := fun k ↦ by
      simpa using congrArg toComplex (hx k).intCast_re_eq.symm
    simp only [q, hyc, Rat.cast_add, Rat.cast_intCast, Rat.cast_sum, Rat.cast_div, Rat.cast_pow]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hxc k]

end RationalityCriterion

/-! ### One-variable nonzero-divisibility gadget (`zi18.tex`) -/

section NonzeroDivGadget

/-- One-variable nonzero-divisibility gadget `Q(R) = (2 * R + 1) * (3 * R + 1)`. -/
def nonzeroDivGadget (R : GaussianInt) : GaussianInt := (2 * R + 1) * (3 * R + 1)

/-- Definitional unfolding of `GaussianInt.nonzeroDivGadget`. -/
theorem nonzeroDivGadget_def (R : GaussianInt) :
    nonzeroDivGadget R = (2 * R + 1) * (3 * R + 1) := rfl

/-- `GaussianInt.nonzeroDivGadget R` never vanishes on `GaussianInt`. -/
theorem nonzeroDivGadget_ne_zero (R : GaussianInt) : nonzeroDivGadget R ≠ 0 := by
  rw [nonzeroDivGadget_def]
  refine mul_ne_zero (fun h ↦ ?_) (fun h ↦ ?_) <;> have hre := congrArg Zsqrtd.re h <;>
    simp only [Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, Zsqrtd.re_one,
      Zsqrtd.re_zero, zero_mul, mul_zero, add_zero] at hre <;> omega

/-- **One-variable nonzero-divisibility gadget over `ℤ`**: every nonzero `n : ℤ` divides
`(2 * R + 1) * (3 * R + 1)` for some `R : ℤ`. -/
theorem _root_.Int.exists_dvd_nonzeroDivGadget {n : ℤ} (hn : n ≠ 0) :
    ∃ R : ℤ, n ∣ (2 * R + 1) * (3 * R + 1) := by
  set m : ℕ := n.natAbs; have hm0 : m ≠ 0 := Int.natAbs_ne_zero.mpr hn
  set p2 : ℕ := 2 ^ m.factorization 2; set d : ℕ := m / 2 ^ m.factorization 2
  have hp2d : p2 * d = m := Nat.ordProj_mul_ordCompl_eq_self m 2
  have hd_cop : Nat.Coprime 2 d := Nat.coprime_ordCompl Nat.prime_two hm0
  have hp2_cop : Nat.Coprime 3 p2 := Nat.Coprime.pow_right _ (by decide)
  have hcop : Nat.Coprime p2 d := Nat.Coprime.pow_left _ hd_cop
  have : NeZero p2 := ⟨fun h ↦ by rw [h, zero_mul] at hp2d; exact hm0 hp2d.symm⟩
  have : NeZero d := ⟨fun h ↦ by rw [h, mul_zero] at hp2d; exact hm0 hp2d.symm⟩
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime 3 p2).mpr hp2_cop
  obtain ⟨v, hv⟩ := (ZMod.isUnit_iff_coprime 2 d).mpr hd_cop
  let r₁ : ZMod p2 := -(u⁻¹ : (ZMod p2)ˣ); let r₂ : ZMod d := -(v⁻¹ : (ZMod d)ˣ)
  let r : ZMod (p2 * d) := (ZMod.chineseRemainder hcop).symm (r₁, r₂)
  refine ⟨(r.val : ℤ), ?_⟩
  have heq : (ZMod.chineseRemainder hcop) (r.val : ZMod (p2 * d)) = (r₁, r₂) := by
    rw [ZMod.natCast_zmod_val]; exact (ZMod.chineseRemainder hcop).apply_symm_apply (r₁, r₂)
  rw [map_natCast] at heq
  have hr1 : (r.val : ZMod p2) = r₁ := congrArg Prod.fst heq
  have hr2 : (r.val : ZMod d) = r₂ := congrArg Prod.snd heq
  have h3 : (3 : ZMod p2) = (u : ZMod p2) := by exact_mod_cast hu.symm
  have h2 : (2 : ZMod d) = (v : ZMod d) := by exact_mod_cast hv.symm
  have hdvd1 : (p2 : ℤ) ∣ 3 * (r.val : ℤ) + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hr1, h3]; simp [r₁]
  have hdvd2 : (d : ℤ) ∣ 2 * (r.val : ℤ) + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hr2, h2]; simp [r₂]
  have hm_eq : (m : ℤ) = (d : ℤ) * (p2 : ℤ) := by exact_mod_cast (mul_comm p2 d ▸ hp2d.symm)
  exact Int.natAbs_dvd.mp (hm_eq ▸ mul_dvd_mul hdvd2 hdvd1)

end NonzeroDivGadget

/-! ### Computability and univariate root decidability on `GaussianInt` -/

section Computability

/-- Canonical coordinate equivalence `GaussianInt ≃ ℤ × ℤ`. -/
def equivIntProd : GaussianInt ≃ ℤ × ℤ :=
  ⟨fun z ↦ (z.re, z.im), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ Zsqrtd.ext rfl rfl, fun _ ↦ rfl⟩

/-- Definitional unfolding of `GaussianInt.equivIntProd`. -/
theorem equivIntProd_def : equivIntProd =
    ⟨fun z ↦ (z.re, z.im), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ Zsqrtd.ext rfl rfl, fun _ ↦ rfl⟩ := rfl

/-- Forward evaluation of `GaussianInt.equivIntProd`. -/
@[simp, grind =] theorem equivIntProd_apply (z : GaussianInt) :
    equivIntProd z = (z.re, z.im) := rfl

/-- Inverse evaluation of `GaussianInt.equivIntProd`. -/
@[simp, grind =] theorem equivIntProd_symm_apply (p : ℤ × ℤ) :
    equivIntProd.symm p = ⟨p.1, p.2⟩ := rfl

/-- Canonical `Primcodable` encoding on `GaussianInt` transported from `ℤ × ℤ`. -/
instance instPrimcodable : Primcodable GaussianInt := Primcodable.ofEquiv (ℤ × ℤ) equivIntProd

private lemma primrec_re : Primrec (Zsqrtd.re : GaussianInt → ℤ) :=
  (Primrec.fst.comp (Primrec.of_equiv (e := equivIntProd))).of_eq fun _ ↦ rfl

private lemma primrec_im : Primrec (Zsqrtd.im : GaussianInt → ℤ) :=
  (Primrec.snd.comp (Primrec.of_equiv (e := equivIntProd))).of_eq fun _ ↦ rfl

private lemma primrec_mk : Primrec₂ (Zsqrtd.mk : ℤ → ℤ → GaussianInt) :=
  Primrec₂.mk <| (Primrec.of_equiv_symm (e := equivIntProd)).of_eq fun _ ↦ rfl

private lemma primrec_norm : Primrec (Zsqrtd.norm : GaussianInt → ℤ) :=
  (Computability.primrec_int_add.comp (Computability.primrec_int_mul.comp primrec_re primrec_re)
    (Computability.primrec_int_mul.comp primrec_im primrec_im)).of_eq fun z ↦ by
    simp [Zsqrtd.norm_def]

/-- `GaussianInt` is a computable ring under `GaussianInt.instPrimcodable`. -/
instance instIsComputableRing : IsComputableRing GaussianInt := by
  have hre1 : Primrec fun p : GaussianInt × GaussianInt ↦ p.1.re := primrec_re.comp Primrec.fst
  have hre2 : Primrec fun p : GaussianInt × GaussianInt ↦ p.2.re := primrec_re.comp Primrec.snd
  have him1 : Primrec fun p : GaussianInt × GaussianInt ↦ p.1.im := primrec_im.comp Primrec.fst
  have him2 : Primrec fun p : GaussianInt × GaussianInt ↦ p.2.im := primrec_im.comp Primrec.snd
  refine isComputableRing_iff.mpr ⟨?_, ?_, ?_⟩
  · exact (primrec_mk.comp (Computability.primrec_int_add.comp hre1 hre2)
      (Computability.primrec_int_add.comp him1 him2)).to₂.to_comp.of_eq fun ⟨z, w⟩ ↦ by
      ext <;> simp
  · exact (primrec_mk.comp (Computability.primrec_int_neg.comp primrec_re)
      (Computability.primrec_int_neg.comp primrec_im)).to_comp.of_eq fun z ↦ by ext <;> simp
  · exact (primrec_mk.comp (Computability.primrec_int_sub.comp
      (Computability.primrec_int_mul.comp hre1 hre2) (Computability.primrec_int_mul.comp him1 him2))
      (Computability.primrec_int_add.comp (Computability.primrec_int_mul.comp hre1 him2)
        (Computability.primrec_int_mul.comp him1 hre2))).to₂.to_comp.of_eq fun ⟨z, w⟩ ↦ by
      ext <;> simp; ring

private def intCands (b : ℕ) : List ℤ :=
  (List.range (b + 1)).map Int.ofNat ++ (List.range b).map Int.negSucc

private lemma mem_intCands_iff {z : ℤ} {b : ℕ} : z ∈ intCands b ↔ z.natAbs ≤ b := by
  dsimp only [intCands]; rw [List.mem_append, List.mem_map, List.mem_map]
  cases z with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, List.mem_range, Int.natAbs_natCast]
    refine ⟨?_, fun hn ↦ Or.inl ⟨n, by omega, rfl⟩⟩
    rintro (⟨m, hm, hmn⟩ | ⟨_, _, hmn⟩)
    · exact Nat.lt_succ_iff.mp ((by exact_mod_cast hmn : m = n) ▸ hm)
    · cases hmn
  | negSucc n =>
    simp only [List.mem_range, Int.natAbs_negSucc]
    refine ⟨?_, fun hn ↦ Or.inr ⟨n, by omega, rfl⟩⟩
    rintro (⟨_, _, hmn⟩ | ⟨m, _, hmn⟩) <;> [cases hmn; (injection hmn with hmn'; omega)]

private lemma primrec_intCands : Primrec intCands :=
  Primrec.list_append.comp (Primrec.list_map (Primrec.list_range.comp Primrec.succ)
    (Computability.primrec_int_ofNat.comp Primrec.snd).to₂)
    (Primrec.list_map Primrec.list_range (Computability.primrec_int_negSucc.comp Primrec.snd).to₂)

private def gaussCands (b : ℕ) : List GaussianInt :=
  (intCands b).flatMap fun u ↦ (intCands b).map fun v ↦ ⟨u, v⟩

private lemma mem_gaussCands_iff {z : GaussianInt} {b : ℕ} :
    z ∈ gaussCands b ↔ z.re.natAbs ≤ b ∧ z.im.natAbs ≤ b := by
  dsimp only [gaussCands]; rw [List.mem_flatMap]; constructor
  · rintro ⟨u, hu, hv⟩; rw [List.mem_map] at hv; obtain ⟨v, hv, rfl⟩ := hv
    exact ⟨mem_intCands_iff.mp hu, mem_intCands_iff.mp hv⟩
  · rintro ⟨hre, him⟩; exact ⟨z.re, mem_intCands_iff.mpr hre,
      List.mem_map.mpr ⟨z.im, mem_intCands_iff.mpr him, Zsqrtd.ext rfl rfl⟩⟩

private lemma primrec_gaussCands : Primrec gaussCands :=
  Primrec.list_flatMap primrec_intCands (Primrec.list_map (primrec_intCands.comp Primrec.fst)
    (primrec_mk.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

end Computability

end GaussianInt

namespace Polynomial

/-- **Univariate Gaussian-Integer Root Decidability**: `Polynomial.HasRoot : GaussianInt[X] → Prop`
is a computable predicate. -/
theorem computablePred_hasRoot_gaussianInt :
    ComputablePred (Polynomial.HasRoot : Polynomial GaussianInt → Prop) := by
  have hcands : Computable fun f : Polynomial GaussianInt ↦
      GaussianInt.gaussCands (f.eval 0).norm.natAbs :=
    GaussianInt.primrec_gaussCands.to_comp.comp (Computability.primrec_int_natAbs.to_comp.comp
      (GaussianInt.primrec_norm.to_comp.comp (computable₂_eval.comp (Computable.const 0)
        Computable.id)))
  refine (PaperLib.ComputablePred.exists_mem_list hcands ((computable₂_eval.comp Computable.snd
    Computable.fst).computablePred_eq (Computable.const 0))).of_eq fun f ↦ ?_
  rw [hasRoot_iff]; refine ⟨fun ⟨z, _, hz⟩ ↦ ⟨z, hz⟩, fun ⟨z, hz⟩ ↦ ?_⟩
  by_cases hf0 : f.eval 0 = 0
  · exact ⟨0, GaussianInt.mem_gaussCands_iff.mpr ⟨Nat.zero_le _, Nat.zero_le _⟩, hf0⟩
  · have hdvd : z ∣ f.eval z - f.eval 0 := by simpa using sub_dvd_eval_sub z 0 f
    rw [hz, zero_sub, dvd_neg] at hdvd; obtain ⟨q, hq⟩ := hdvd
    have hnorm : (f.eval 0).norm = z.norm * q.norm := by rw [hq, Zsqrtd.norm_mul]
    have hq_ne : q ≠ 0 := by rintro rfl; simp [hf0] at hq
    have hz_le : z.norm ≤ (f.eval 0).norm :=
      by nlinarith only [hnorm, GaussianInt.norm_pos.mpr hq_ne, GaussianInt.norm_nonneg z]
    have hnat_le : z.norm.natAbs ≤ (f.eval 0).norm.natAbs := by
      rw [← GaussianInt.abs_natCast_norm z, ← GaussianInt.abs_natCast_norm (f.eval 0)] at hz_le
      exact_mod_cast hz_le
    rw [GaussianInt.natAbs_norm_eq z] at hnat_le
    exact ⟨z, GaussianInt.mem_gaussCands_iff.mpr
      ⟨((Nat.le_mul_self _).trans (Nat.le_add_right _ _)).trans hnat_le,
        ((Nat.le_mul_self _).trans (Nat.le_add_left _ _)).trans hnat_le⟩, hz⟩

end Polynomial

end
