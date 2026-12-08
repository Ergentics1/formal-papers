module

public import PaperLib.RingTheory.MvPolynomial.Apolarity
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Binary Apolarity, Catalecticants, Structure Theorem, and Generalized Apolarity

Specializes classical Macaulay apolarity (`PaperLib.RingTheory.MvPolynomial.Apolarity`) to
binary forms in `MvPolynomial (Fin 2) R`: non-proportionality and dual linear forms, monomial
coordinates and catalecticant Hankel matrices, the structure theorem of binary apolar ideals, and
the generalized apolarity lemma.

## Main declarations

- `MvPolynomial.AreNonProportional`, `MvPolynomial.areNonProportional_def`,
  `MvPolynomial.areNonProportional_iff`, `MvPolynomial.AreNonProportional.symm`,
  `MvPolynomial.areNonProportional_iff_forall_ne_smul`,
  `MvPolynomial.projectivization_mk_ne_iff_areNonProportional`.
- `MvPolynomial.dualBinaryForm`, `MvPolynomial.dualBinaryForm_def`,
  `MvPolynomial.dualBinaryForm_zero`, `MvPolynomial.dualBinaryForm_smul`,
  `MvPolynomial.eval_dualBinaryForm`, `MvPolynomial.eval_dualBinaryForm_self`,
  `MvPolynomial.isHomogeneous_dualBinaryForm`, `MvPolynomial.dualBinaryForm_eq_zero_iff`,
  `MvPolynomial.diffOp_dualBinaryForm_linearForm_pow_self`,
  `MvPolynomial.isRelPrime_dualBinaryForm`, `MvPolynomial.prime_dualBinaryForm`.
- `MvPolynomial.binaryMonomialEquiv`, `MvPolynomial.binaryMonomialEquiv_apply`,
  `MvPolynomial.binaryMonomialEquiv_symm_apply_coe`, `MvPolynomial.eq_sum_binaryMonomialEquiv`.
- `MvPolynomial.binaryNormalizedCoeff`, `MvPolynomial.eq_sum_choose_mul_binaryNormalizedCoeff`,
  `MvPolynomial.binaryCatalecticant`, `MvPolynomial.catalecticant_apply_coe`,
  `MvPolynomial.mem_ker_catalecticant_iff`, `MvPolynomial.catalecticantMatrix`,
  `MvPolynomial.mem_ker_catalecticant_iff_mulVec_eq_zero`,
  `MvPolynomial.mem_apolarAnnihilator_iff_mulVec_eq_zero`.
- `MvPolynomial.apolarAnnihilator_eq_span_two`, `MvPolynomial.apolarAnnihilator_eq_span_two_le`,
  `MvPolynomial.dvd_of_mem_ideal_span_two_of_lt`,
  `MvPolynomial.dvd_of_mem_apolarAnnihilator_of_lt`.
- `MvPolynomial.mem_apolarAnnihilator_prod_dualBinaryForm_pow_iff`.
-/

@[expose] public section

open scoped Function Matrix

namespace MvPolynomial

/-! ### 1. Non-Proportionality and Dual Binary Linear Forms -/

section NonProportional
variable {R : Type*} [CommRing R]

/-- Two vectors `u, v : Fin 2 → R` are non-proportional if `u 0 * v 1 - u 1 * v 0 ≠ 0`. -/
def AreNonProportional (u v : Fin 2 → R) : Prop := u 0 * v 1 - u 1 * v 0 ≠ 0

theorem areNonProportional_def (u v : Fin 2 → R) :
    AreNonProportional u v = (u 0 * v 1 - u 1 * v 0 ≠ 0) := rfl

@[simp, grind =] theorem areNonProportional_iff {u v : Fin 2 → R} :
    AreNonProportional u v ↔ u 0 * v 1 - u 1 * v 0 ≠ 0 := Iff.rfl

theorem AreNonProportional.symm {u v : Fin 2 → R} (h : AreNonProportional u v) :
    AreNonProportional v u := fun h0 ↦ h (by linear_combination -h0)

theorem areNonProportional_comm {u v : Fin 2 → R} :
    AreNonProportional u v ↔ AreNonProportional v u := ⟨.symm, .symm⟩

theorem not_areNonProportional_self (u : Fin 2 → R) : ¬ AreNonProportional u u := by
  simp [mul_comm]

theorem AreNonProportional.ne {u v : Fin 2 → R} (h : AreNonProportional u v) : u ≠ v := by
  rintro rfl; exact not_areNonProportional_self u h

theorem AreNonProportional.left_ne_zero {u v : Fin 2 → R} (h : AreNonProportional u v) :
    u ≠ 0 := by rintro rfl; simp at h

theorem AreNonProportional.right_ne_zero {u v : Fin 2 → R} (h : AreNonProportional u v) :
    v ≠ 0 := h.symm.left_ne_zero

theorem AreNonProportional.smul_left [IsDomain R] {u v : Fin 2 → R} {c : R} (hc : c ≠ 0)
    (h : AreNonProportional u v) : AreNonProportional (c • u) v := by
  rw [areNonProportional_iff] at h ⊢
  exact (show (c • u) 0 * v 1 - (c • u) 1 * v 0 = c * (u 0 * v 1 - u 1 * v 0) by
    simp [Pi.smul_apply, smul_eq_mul]; ring) ▸ mul_ne_zero hc h

theorem AreNonProportional.smul_right [IsDomain R] {u v : Fin 2 → R} {c : R} (hc : c ≠ 0)
    (h : AreNonProportional u v) : AreNonProportional u (c • v) := (h.symm.smul_left hc).symm

theorem AreNonProportional.det_ne_zero {u v : Fin 2 → R} (h : AreNonProportional u v) :
    Matrix.det (Matrix.of ![u, v]) ≠ 0 := by rw [Matrix.det_fin_two]; exact h

end NonProportional

section NonProportionalField
variable {K : Type*} [Field K]

/-- Over a field, `AreNonProportional u v` (for `u ≠ 0`) holds iff `v` is not a scalar multiple
of `u`. -/
theorem areNonProportional_iff_forall_ne_smul {u v : Fin 2 → K} (hu : u ≠ 0) :
    AreNonProportional u v ↔ ∀ c : K, v ≠ c • u := by
  refine ⟨fun h c hvc ↦ h (by subst hvc; simp [Pi.smul_apply, smul_eq_mul]; ring), fun h hdet ↦ ?_⟩
  by_cases hu0 : u 0 ≠ 0
  · refine h (v 0 / u 0) (funext fun i ↦ ?_); fin_cases i
    · simp [Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hu0]
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      apply mul_left_cancel₀ hu0; rw [← mul_assoc, mul_div_cancel₀ _ hu0]; linear_combination hdet
  · have hu1 : u 1 ≠ 0 := fun h1 ↦ hu (funext fun i ↦ by fin_cases i <;> simp_all)
    refine h (v 1 / u 1) (funext fun i ↦ ?_); fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      apply mul_left_cancel₀ hu1; rw [← mul_assoc, mul_div_cancel₀ _ hu1]; linear_combination -hdet
    · simp [Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hu1]

/-- Over a field, two nonzero vectors are non-proportional iff their projective classes are
distinct. -/
theorem projectivization_mk_ne_iff_areNonProportional {u v : Fin 2 → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    Projectivization.mk K u hu ≠ Projectivization.mk K v hv ↔ AreNonProportional u v := by
  rw [ne_eq, Projectivization.mk_eq_mk_iff', areNonProportional_iff_forall_ne_smul hu]
  refine ⟨fun h c hvc ↦ h ?_, fun h ⟨c, hc⟩ ↦ h c⁻¹ ?_⟩
  · by_cases hc : c = 0
    · exact absurd (funext fun i ↦ by simpa [hc] using congrFun hvc i) hv
    · exact ⟨c⁻¹, by rw [hvc, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
  · have hc0 : c ≠ 0 := fun h0 ↦ hu (funext fun i ↦ by simpa [h0] using (congrFun hc i).symm)
    rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]

theorem exists_areNonProportional {u : Fin 2 → K} (hu : u ≠ 0) :
    ∃ w : Fin 2 → K, AreNonProportional u w := by
  by_cases hu0 : u 0 = 0
  · have hu1 : u 1 ≠ 0 := fun h1 ↦ hu (funext fun i ↦ by fin_cases i <;> simp [hu0, h1])
    exact ⟨![1, 0], by simp [hu0, hu1]⟩
  · exact ⟨![0, 1], by simp [hu0]⟩

end NonProportionalField

section DualBinaryForm
variable {R : Type*} [CommRing R]

/-- The dual binary linear form `C (v 1) * X 0 - C (v 0) * X 1` (`b X - a Y` for `a x + b y`). -/
noncomputable def dualBinaryForm (v : Fin 2 → R) : MvPolynomial (Fin 2) R :=
  C (v 1) * X 0 - C (v 0) * X 1

theorem dualBinaryForm_def (v : Fin 2 → R) :
    dualBinaryForm v = C (v 1) * X 0 - C (v 0) * X 1 := rfl

theorem dualBinaryForm_eq_linearForm (v : Fin 2 → R) :
    dualBinaryForm v = linearForm ![v 1, -v 0] := by
  rw [dualBinaryForm_def, linearForm_def, Fin.sum_univ_two]; simp [sub_eq_add_neg]

@[simp, grind =] theorem dualBinaryForm_zero : dualBinaryForm (0 : Fin 2 → R) = 0 := by
  simp [dualBinaryForm_def]

@[simp, grind =] theorem dualBinaryForm_smul (c : R) (v : Fin 2 → R) :
    dualBinaryForm (c • v) = C c * dualBinaryForm v := by simp [dualBinaryForm_def]; ring

@[simp, grind =] theorem eval_dualBinaryForm (v x : Fin 2 → R) :
    eval x (dualBinaryForm v) = v 1 * x 0 - v 0 * x 1 := by simp [dualBinaryForm_def]

theorem eval_dualBinaryForm_self (v : Fin 2 → R) : eval v (dualBinaryForm v) = 0 := by
  simp [mul_comm]

theorem isHomogeneous_dualBinaryForm (v : Fin 2 → R) : (dualBinaryForm v).IsHomogeneous 1 :=
  (isHomogeneous_C_mul_X (v 1) 0).sub (isHomogeneous_C_mul_X (v 0) 1)

@[simp, grind =] theorem dualBinaryForm_eq_zero_iff {v : Fin 2 → R} :
    dualBinaryForm v = 0 ↔ v = 0 := by
  rw [dualBinaryForm_eq_linearForm, linearForm_eq_zero_iff]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ funext fun i ↦ by fin_cases i <;> simp [h]⟩
  fin_cases i; exacts [neg_eq_zero.mp (congrFun h 1), congrFun h 0]

theorem eval_dualBinaryForm_ne_zero_iff {u v : Fin 2 → R} :
    eval v (dualBinaryForm u) ≠ 0 ↔ AreNonProportional u v := by
  rw [eval_dualBinaryForm, areNonProportional_iff]
  constructor <;> intro h h0 <;> apply h <;> linear_combination -h0

private lemma diffOp_dualBinaryForm_apply (v : Fin 2 → R) (p : MvPolynomial (Fin 2) R) :
    diffOp (dualBinaryForm v) p = C (v 1) * pderiv 0 p - C (v 0) * pderiv 1 p := by
  rw [dualBinaryForm_def, map_sub, map_mul, map_mul, LinearMap.sub_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, diffOp_C, diffOp_X, diffOp_X]; simp [smul_eq_C_mul]

@[simp, grind =] theorem diffOp_dualBinaryForm_linearForm_pow_self (v : Fin 2 → R) (d : ℕ) :
    diffOp (dualBinaryForm v) (linearForm v ^ d) = 0 := by
  rcases d with _ | d
  · rw [pow_zero]
    exact diffOp_eq_zero_of_lt (isHomogeneous_dualBinaryForm v) (isHomogeneous_one _ _) one_pos
  · rw [diffOp_dualBinaryForm_apply, pderiv_linearForm_pow, pderiv_linearForm_pow]; ring

theorem diffOp_dualBinaryForm_mul_linearForm_pow_self (v : Fin 2 → R)
    (g : MvPolynomial (Fin 2) R) (N : ℕ) :
    diffOp (dualBinaryForm v) (g * linearForm v ^ N) =
      diffOp (dualBinaryForm v) g * linearForm v ^ N := by
  rw [diffOp_dualBinaryForm_apply, diffOp_dualBinaryForm_apply, Derivation.leibniz,
    Derivation.leibniz]
  have hpow : C (v 1) * pderiv 0 (linearForm v ^ N) -
      C (v 0) * pderiv 1 (linearForm v ^ N) = 0 := by
    rw [← diffOp_dualBinaryForm_apply, diffOp_dualBinaryForm_linearForm_pow_self]
  linear_combination g * hpow

theorem diffOp_dualBinaryForm_pow_mul_linearForm_pow_self (v : Fin 2 → R) (t : ℕ)
    (g : MvPolynomial (Fin 2) R) (N : ℕ) :
    diffOp (dualBinaryForm v ^ t) (g * linearForm v ^ N) =
      diffOp (dualBinaryForm v ^ t) g * linearForm v ^ N := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', diffOp_mul, mul_apply_eq_comp, mul_apply_eq_comp, ih,
      diffOp_dualBinaryForm_mul_linearForm_pow_self]

end DualBinaryForm

section DualBinaryFormField
variable {K : Type*} [Field K]

private def dualMat (v w : Fin 2 → K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => v 1 | 0, _ => -v 0 | _, 0 => w 1 | _, _ => -w 0

private noncomputable def dualLinearSubstEquiv {v w : Fin 2 → K} (hvw : AreNonProportional v w) :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  let M := dualMat v w
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr <| by
    rw [Matrix.det_fin_two]; simp only [M, dualMat, Matrix.of_apply, Fin.val_zero, Fin.val_one]
    exact fun h0 ↦ hvw (by linear_combination h0)
  AlgEquiv.ofAlgHom (linearSubst M) (linearSubst M⁻¹)
    (AlgHom.ext fun _ ↦ by
      rw [AlgHom.comp_apply, ← linearSubst_mul_apply, Matrix.nonsing_inv_mul _ hM,
        linearSubst_one, AlgHom.id_apply])
    (AlgHom.ext fun _ ↦ by
      rw [AlgHom.comp_apply, ← linearSubst_mul_apply, Matrix.mul_nonsing_inv _ hM,
        linearSubst_one, AlgHom.id_apply])

private lemma dualLinearSubstEquiv_X_zero {v w : Fin 2 → K} (hvw : AreNonProportional v w) :
    dualLinearSubstEquiv hvw (X 0) = dualBinaryForm v := by
  change linearSubst (dualMat v w) (X 0) = _
  rw [linearSubst_X, Fin.sum_univ_two]; simp [dualMat, dualBinaryForm_def, sub_eq_add_neg]

private lemma dualLinearSubstEquiv_X_one {v w : Fin 2 → K} (hvw : AreNonProportional v w) :
    dualLinearSubstEquiv hvw (X 1) = dualBinaryForm w := by
  change linearSubst (dualMat v w) (X 1) = _
  rw [linearSubst_X, Fin.sum_univ_two]; simp [dualMat, dualBinaryForm_def, sub_eq_add_neg]

/-- Over a field, every nonzero dual binary form `dualBinaryForm v` is prime. -/
theorem prime_dualBinaryForm {v : Fin 2 → K} (hv : v ≠ 0) : Prime (dualBinaryForm v) := by
  obtain ⟨w, hvw⟩ := exists_areNonProportional hv
  rw [← dualLinearSubstEquiv_X_zero hvw]
  exact (MulEquiv.prime_iff (dualLinearSubstEquiv hvw).toMulEquiv).mpr prime_X

/-- Non-proportional dual binary forms are relatively prime in `MvPolynomial (Fin 2) K`. -/
theorem isRelPrime_dualBinaryForm {u v : Fin 2 → K} (h : AreNonProportional u v) :
    IsRelPrime (dualBinaryForm u) (dualBinaryForm v) := by
  intro q ⟨r, hr⟩ hqv
  have hp : Prime (dualBinaryForm u) := prime_dualBinaryForm h.left_ne_zero
  rcases hp.dvd_mul.mp (hr ▸ dvd_rfl : dualBinaryForm u ∣ q * r) with hpu | ⟨t, ht⟩
  · have hev := congrArg (eval u) (hpu.trans hqv).choose_spec
    rw [map_mul, eval_dualBinaryForm_self, zero_mul, eval_dualBinaryForm] at hev
    exact absurd hev fun h0 ↦ h (by linear_combination h0)
  · refine isUnit_iff_exists_inv.mpr ⟨t, mul_left_cancel₀ hp.ne_zero ?_⟩
    rw [mul_one]; (conv_rhs => rw [hr, ht]); ring

end DualBinaryFormField

/-! ### 2. Monomial Coordinates and the Catalecticant Map -/

section BinaryMonomialEquiv
variable (R : Type*) [CommSemiring R]

private lemma binaryExp_degree {d j : ℕ} (hj : j ≤ d) :
    (Finsupp.single (0 : Fin 2) (d - j) + Finsupp.single 1 j).degree = d := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  simp [Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  omega

private lemma binaryExp_inj {d : ℕ} {j k : Fin (d + 1)}
    (h : Finsupp.single (0 : Fin 2) (d - j.1) + Finsupp.single 1 j.1 =
      Finsupp.single 0 (d - k.1) + Finsupp.single 1 k.1) : j = k := by
  have h1 := DFunLike.congr_fun h 1
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add] at h1
  exact Fin.ext h1

private lemma C_mul_X_pow_mul_X_pow {S : Type*} [CommSemiring S] (c : S) (a b : ℕ) :
    C c * (X (0 : Fin 2) : MvPolynomial (Fin 2) S) ^ a * X 1 ^ b =
      monomial (Finsupp.single 0 a + Finsupp.single 1 b) c := by
  rw [X, X, monomial_pow, monomial_pow, mul_assoc, monomial_mul_monomial, C_mul_monomial]
  simp only [one_pow, mul_one]; refine congrArg (monomial · c) ?_; ext i; simp [Finsupp.smul_single]

/-- Linear equivalence identifying `homogeneousSubmodule (Fin 2) R d` with `Fin (d + 1) → R`,
ordered from `X 0 ^ d` (`j = 0`) to `X 1 ^ d` (`j = d`). -/
noncomputable def binaryMonomialEquiv (d : ℕ) :
    homogeneousSubmodule (Fin 2) R d ≃ₗ[R] (Fin (d + 1) → R) where
  toFun f j := f.1.coeff (Finsupp.single 0 (d - j.1) + Finsupp.single 1 j.1)
  invFun c := ⟨∑ j : Fin (d + 1), C (c j) * X 0 ^ (d - j.1) * X 1 ^ j.1, by
    rw [mem_homogeneousSubmodule]; refine IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
    rw [C_mul_X_pow_mul_X_pow]
    exact isHomogeneous_monomial (c j) (binaryExp_degree (Nat.le_of_lt_succ j.isLt))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    apply Subtype.ext; ext α; simp_rw [C_mul_X_pow_mul_X_pow, coeff_sum, coeff_monomial]
    by_cases hdeg : α.degree = d
    · have hsum : α 0 + α 1 = d := by
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg; exact hdeg
      let j₀ : Fin (d + 1) := ⟨α 1, by omega⟩
      have hαeq : Finsupp.single (0 : Fin 2) (d - j₀.1) + Finsupp.single 1 j₀.1 = α := by
        ext i; fin_cases i
        · simp [j₀]; omega
        · simp [j₀]
      rw [Finset.sum_eq_single j₀]
      · simp only [hαeq, ↓reduceIte]
      · exact fun j _ hj ↦ ite_eq_right fun heq ↦ hj (binaryExp_inj (heq.trans hαeq.symm))
      · exact fun h ↦ absurd (Finset.mem_univ j₀) h
    · rw [((mem_homogeneousSubmodule d f.1).mp f.2).coeff_eq_zero hdeg]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun heq ↦ by
        rw [← heq] at hdeg; exact hdeg (binaryExp_degree (Nat.le_of_lt_succ j.isLt))
  right_inv c := by
    ext k; simp_rw [coeff_sum, C_mul_X_pow_mul_X_pow, coeff_monomial]
    rw [Finset.sum_eq_single k]
    · simp
    · exact fun j _ hj ↦ ite_eq_right fun heq ↦ absurd (binaryExp_inj heq) hj
    · exact fun h ↦ absurd (Finset.mem_univ k) h

@[simp, grind =] theorem binaryMonomialEquiv_apply (d : ℕ) (f : homogeneousSubmodule (Fin 2) R d)
    (j : Fin (d + 1)) : binaryMonomialEquiv R d f j =
      f.1.coeff (Finsupp.single 0 (d - j.1) + Finsupp.single 1 j.1) := rfl

@[simp, grind =] theorem binaryMonomialEquiv_symm_apply_coe (d : ℕ) (c : Fin (d + 1) → R) :
    ((binaryMonomialEquiv R d).symm c : MvPolynomial (Fin 2) R) =
      ∑ j : Fin (d + 1), C (c j) * X 0 ^ (d - j.1) * X 1 ^ j.1 := rfl

end BinaryMonomialEquiv

theorem eq_sum_binaryMonomialEquiv {R : Type*} [CommSemiring R] {d : ℕ}
    {f : MvPolynomial (Fin 2) R} (hf : f.IsHomogeneous d) :
    f = ∑ j : Fin (d + 1), C (binaryMonomialEquiv R d ⟨f, hf⟩ j) * X 0 ^ (d - j.1) * X 1 ^ j.1 :=
  (congrArg Subtype.val ((binaryMonomialEquiv R d).symm_apply_apply ⟨f, hf⟩)).symm

section Catalecticant
variable {R : Type*} [CommSemiring R]

private lemma diffOp_mem_homogeneousSubmodule {f : MvPolynomial (Fin 2) R} {d : ℕ}
    (hf : f.IsHomogeneous d) {s : ℕ} (φ : homogeneousSubmodule (Fin 2) R s) :
    diffOp φ.1 f ∈ homogeneousSubmodule (Fin 2) R (d - s) := by
  by_cases hsd : s ≤ d
  · exact isHomogeneous_diffOp ((mem_homogeneousSubmodule s _).mp φ.2) hf hsd
  · rw [diffOp_eq_zero_of_lt ((mem_homogeneousSubmodule s _).mp φ.2) hf (by omega)]
    exact Submodule.zero_mem _

/-- The `s`-th catalecticant linear map `φ ↦ diffOp φ.1 f` from degree-`s` binary forms to
degree-`(d - s)` binary forms for a degree-`d` binary form `f`. -/
noncomputable def binaryCatalecticant {f : MvPolynomial (Fin 2) R} {d : ℕ} (hf : f.IsHomogeneous d)
    (s : ℕ) : homogeneousSubmodule (Fin 2) R s →ₗ[R] homogeneousSubmodule (Fin 2) R (d - s) where
  toFun φ := ⟨diffOp φ.1 f, by exact diffOp_mem_homogeneousSubmodule hf φ⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)

@[simp, grind =] theorem catalecticant_apply_coe {f : MvPolynomial (Fin 2) R} {d : ℕ}
    (hf : f.IsHomogeneous d) (s : ℕ) (φ : homogeneousSubmodule (Fin 2) R s) :
    ((binaryCatalecticant hf s φ : homogeneousSubmodule (Fin 2) R (d - s)) :
      MvPolynomial (Fin 2) R) = diffOp φ.1 f := rfl

end Catalecticant

section CatalecticantField
variable {K : Type*} [Field K]

/-- A degree-`s` binary form `φ` lies in `ker (binaryCatalecticant hf s)` iff
`φ.1 ∈ apolarAnnihilator f`. -/
theorem mem_ker_catalecticant_iff {f : MvPolynomial (Fin 2) K} {d : ℕ} (hf : f.IsHomogeneous d)
    (s : ℕ) (φ : homogeneousSubmodule (Fin 2) K s) :
    φ ∈ LinearMap.ker (binaryCatalecticant hf s) ↔ φ.1 ∈ apolarAnnihilator f := by
  rw [LinearMap.mem_ker, mem_apolarAnnihilator_iff, Subtype.ext_iff, catalecticant_apply_coe,
    Submodule.coe_zero]

/-- Binomial-normalized `j`-th coefficient of a degree-`d` binary form `f`. -/
noncomputable def binaryNormalizedCoeff (d : ℕ) (f : MvPolynomial (Fin 2) K) (j : ℕ) : K :=
  f.coeff (Finsupp.single 0 (d - j) + Finsupp.single 1 j) / (d.choose j : K)

theorem binaryNormalizedCoeff_def (d : ℕ) (f : MvPolynomial (Fin 2) K) (j : ℕ) :
    binaryNormalizedCoeff d f j =
      f.coeff (Finsupp.single 0 (d - j) + Finsupp.single 1 j) / (d.choose j : K) := rfl

@[simp, grind =] theorem binaryNormalizedCoeff_of_lt {d j : ℕ} (hdj : d < j)
    (f : MvPolynomial (Fin 2) K) : binaryNormalizedCoeff d f j = 0 := by
  simp [binaryNormalizedCoeff_def, Nat.choose_eq_zero_of_lt hdj]

theorem choose_mul_binaryNormalizedCoeff [CharZero K] {d j : ℕ} (hj : j ≤ d)
    (f : MvPolynomial (Fin 2) K) : (d.choose j : K) * binaryNormalizedCoeff d f j =
      f.coeff (Finsupp.single 0 (d - j) + Finsupp.single 1 j) := by
  rw [binaryNormalizedCoeff_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne')]

/-- Binomial-normalized expansion of a degree-`d` homogeneous binary form in `CharZero`. -/
theorem eq_sum_choose_mul_binaryNormalizedCoeff [CharZero K] {d : ℕ}
    {f : MvPolynomial (Fin 2) K} (hf : f.IsHomogeneous d) : f = ∑ j : Fin (d + 1),
      C ((d.choose j.1 : K) * binaryNormalizedCoeff d f j.1) * X 0 ^ (d - j.1) * X 1 ^ j.1 := by
  conv_lhs => rw [eq_sum_binaryMonomialEquiv hf]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [binaryMonomialEquiv_apply, choose_mul_binaryNormalizedCoeff (Nat.le_of_lt_succ j.isLt)]

/-- The `(d - s + 1) × (s + 1)` Hankel/catalecticant matrix `(a_{i + j})` of `f` in degree `d`. -/
noncomputable def catalecticantMatrix (f : MvPolynomial (Fin 2) K) (d s : ℕ) :
    Matrix (Fin (d - s + 1)) (Fin (s + 1)) K :=
  Matrix.of fun i j ↦ binaryNormalizedCoeff d f (i.1 + j.1)

@[simp, grind =] theorem catalecticantMatrix_apply (f : MvPolynomial (Fin 2) K) (d s : ℕ)
    (i : Fin (d - s + 1)) (j : Fin (s + 1)) :
    catalecticantMatrix f d s i j = binaryNormalizedCoeff d f (i.1 + j.1) := rfl

/-- Coordinate formula expressing `binaryCatalecticant` as a nonzero row-scaling of
`catalecticantMatrix`. -/
theorem binaryMonomialEquiv_catalecticant [CharZero K] {f : MvPolynomial (Fin 2) K} {d s : ℕ}
    (hf : f.IsHomogeneous d) (hsd : s ≤ d) (φ : homogeneousSubmodule (Fin 2) K s)
    (i : Fin (d - s + 1)) : binaryMonomialEquiv K (d - s) (binaryCatalecticant hf s φ) i =
      ((d.factorial : K) / ((d - s - i.1).factorial * i.1.factorial : K)) *
        (catalecticantMatrix f d s *ᵥ binaryMonomialEquiv K s φ) i := by
  classical
  let β : Fin 2 →₀ ℕ := Finsupp.single 0 (d - s - i.1) + Finsupp.single 1 i.1
  let α : Fin (s + 1) → (Fin 2 →₀ ℕ) := fun j ↦ Finsupp.single 0 (s - j.1) + Finsupp.single 1 j.1
  have hφ_eq : φ.1 = ∑ j : Fin (s + 1), monomial (α j) (binaryMonomialEquiv K s φ j) := by
    conv_lhs => rw [eq_sum_binaryMonomialEquiv ((mem_homogeneousSubmodule s _).mp φ.2)]
    exact Finset.sum_congr rfl fun j _ ↦ C_mul_X_pow_mul_X_pow _ _ _
  rw [binaryMonomialEquiv_apply, catalecticant_apply_coe, hφ_eq, map_sum, LinearMap.sum_apply,
    coeff_sum, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hi := Nat.le_of_lt_succ i.isLt; have hj := Nat.le_of_lt_succ j.isLt
  rw [diffOp_monomial, LinearMap.smul_apply, LinearMap.smul_apply, MvPolynomial.coeff_smul,
    ← Nat.cast_smul_eq_nsmul K, smul_eq_mul, MvPolynomial.coeff_smul, smul_eq_mul,
    hasseDeriv_coeff]
  have hβα : β + α j = Finsupp.single 0 (d - (i.1 + j.1)) + Finsupp.single 1 (i.1 + j.1) := by
    ext l; fin_cases l <;> simp [β, α]; omega
  have hmf : multiFactorial (α j) = (s - j.1).factorial * j.1.factorial := by
    rw [multiFactorial_def, Finsupp.prod_fintype _ _ (fun _ ↦ Nat.factorial_zero),
      Fin.prod_univ_two]; simp [α, Finsupp.single_eq_of_ne]
  have hprod : ((α j).prod fun l k ↦ (β l + k).choose k) =
      (d - i.1 - j.1).choose (s - j.1) * (i.1 + j.1).choose j.1 := by
    rw [(α j).prod_fintype (fun l k ↦ (β l + k).choose k) (fun _ ↦ Nat.choose_zero_right _),
      Fin.prod_univ_two]
    simp only [α, β, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
    rw [show d - s - i.1 + (s - j.1) = d - i.1 - j.1 by omega]
  have hidNat : (s - j.1).factorial * j.1.factorial *
      ((d - i.1 - j.1).choose (s - j.1) * (i.1 + j.1).choose j.1) *
      d.choose (i.1 + j.1) * ((d - s - i.1).factorial * i.1.factorial) = d.factorial := by
    have h1 : (d - i.1 - j.1).choose (s - j.1) * (s - j.1).factorial * (d - s - i.1).factorial =
        (d - (i.1 + j.1)).factorial := by
      rw [show d - i.1 - j.1 = d - (i.1 + j.1) by omega,
        show d - s - i.1 = (d - (i.1 + j.1)) - (s - j.1) by omega]
      exact Nat.choose_mul_factorial_mul_factorial (by omega)
    have h2 : (i.1 + j.1).choose j.1 * j.1.factorial * i.1.factorial = (i.1 + j.1).factorial := by
      simpa only [Nat.add_sub_cancel] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left j.1 i.1)
    have h3 := Nat.choose_mul_factorial_mul_factorial (show i.1 + j.1 ≤ d by omega)
    calc _ = d.choose (i.1 + j.1) * ((i.1 + j.1).choose j.1 * j.1.factorial * i.1.factorial) *
          ((d - i.1 - j.1).choose (s - j.1) * (s - j.1).factorial * (d - s - i.1).factorial) := by
          ring
      _ = d.factorial := by rw [h1, h2, h3]
  have hidK : ((s - j.1).factorial : K) * (j.1.factorial : K) *
      (((d - i.1 - j.1).choose (s - j.1) : K) * ((i.1 + j.1).choose j.1 : K)) *
      (d.choose (i.1 + j.1) : K) =
      (d.factorial : K) / ((d - s - i.1).factorial * i.1.factorial : K) := by
    rw [eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))]; exact_mod_cast hidNat
  rw [hmf, hprod, hβα, ← choose_mul_binaryNormalizedCoeff (show i.1 + j.1 ≤ d by omega) f]
  simp only [catalecticantMatrix_apply, Nat.cast_mul]
  rw [show binaryMonomialEquiv K s φ j * (((s - j.1).factorial : K) * (j.1.factorial : K) *
      ((((d - i.1 - j.1).choose (s - j.1) : K) * ((i.1 + j.1).choose j.1 : K)) *
        ((d.choose (i.1 + j.1) : K) * binaryNormalizedCoeff d f (i.1 + j.1)))) =
      (((s - j.1).factorial : K) * (j.1.factorial : K) *
        (((d - i.1 - j.1).choose (s - j.1) : K) * ((i.1 + j.1).choose j.1 : K)) *
        (d.choose (i.1 + j.1) : K)) *
        (binaryNormalizedCoeff d f (i.1 + j.1) * binaryMonomialEquiv K s φ j) by ring, hidK]

/-- For `s ≤ d` in characteristic zero, `φ ∈ ker (binaryCatalecticant hf s)` iff its monomial
coordinate vector lies in the kernel of `catalecticantMatrix f d s`. -/
theorem mem_ker_catalecticant_iff_mulVec_eq_zero [CharZero K] {f : MvPolynomial (Fin 2) K}
    {d s : ℕ} (hf : f.IsHomogeneous d) (hsd : s ≤ d) (φ : homogeneousSubmodule (Fin 2) K s) :
    φ ∈ LinearMap.ker (binaryCatalecticant hf s) ↔
      catalecticantMatrix f d s *ᵥ binaryMonomialEquiv K s φ = 0 := by
  rw [LinearMap.mem_ker, ← (binaryMonomialEquiv K (d - s)).map_eq_zero_iff]
  simp only [funext_iff, Pi.zero_apply]; refine forall_congr' fun i ↦ ?_
  rw [binaryMonomialEquiv_catalecticant hf hsd φ i, mul_eq_zero]
  exact or_iff_right (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))))

/-- Hankel matrix criterion for membership of a degree-`s` binary form (`s ≤ d`) in
`apolarAnnihilator f`. -/
theorem mem_apolarAnnihilator_iff_mulVec_eq_zero [CharZero K] {f : MvPolynomial (Fin 2) K}
    {d s : ℕ} (hf : f.IsHomogeneous d) (hsd : s ≤ d) (φ : homogeneousSubmodule (Fin 2) K s) :
    φ.1 ∈ apolarAnnihilator f ↔ catalecticantMatrix f d s *ᵥ binaryMonomialEquiv K s φ = 0 :=
  (mem_ker_catalecticant_iff hf s φ).symm.trans (mem_ker_catalecticant_iff_mulVec_eq_zero hf hsd φ)

end CatalecticantField

/-! ### 3. Structure Theorem of Binary Apolar Ideals -/

private noncomputable def mulRightHom {S : Type*} [CommRing S] (ψ : MvPolynomial (Fin 2) S)
    {a b c : ℕ} (hψ : ψ.IsHomogeneous b) (hab : a + b = c) :
    homogeneousSubmodule (Fin 2) S a →ₗ[S] homogeneousSubmodule (Fin 2) S c where
  toFun q := ⟨q.1 * ψ, by
    rw [mem_homogeneousSubmodule, ← hab]
    exact ((mem_homogeneousSubmodule a q.1).mp q.2).mul hψ⟩
  map_add' _ _ := Subtype.ext (by simp [add_mul])
  map_smul' _ _ := Subtype.ext (by simp [smul_eq_C_mul]; ring)

section StructureTheorem
variable {K : Type*} [Field K]

/-- Any homogeneous element of `Ideal.span {ψ₁, ψ₂}` of degree `< deg ψ₂` is a multiple of `ψ₁`. -/
theorem dvd_of_mem_ideal_span_two_of_lt {g ψ₁ ψ₂ : MvPolynomial (Fin 2) K} {s d₁ d₂ : ℕ}
    (hg : g ∈ Ideal.span ({ψ₁, ψ₂} : Set (MvPolynomial (Fin 2) K)))
    (hgs : g.IsHomogeneous s) (hψ₁ : ψ₁.IsHomogeneous d₁) (hψ₂ : ψ₂.IsHomogeneous d₂)
    (hsd₂ : s < d₂) : ψ₁ ∣ g := by
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hg
  have hcomp := congrArg (homogeneousComponent s) huv
  rw [homogeneousComponent_eq_self hgs, map_add, hψ₁.homogeneousComponent_mul_right u s,
    hψ₂.homogeneousComponent_mul_right v s, ite_eq_right (show ¬ d₂ ≤ s by omega), add_zero]
    at hcomp
  rw [← hcomp]; split_ifs; exacts [dvd_mul_left ψ₁ _, dvd_zero ψ₁]

/-- Divisibility corollary of the binary apolarity structure theorem: any homogeneous element of
`apolarAnnihilator f` of degree `< d₂` is a multiple of `ψ₁`. -/
theorem dvd_of_mem_apolarAnnihilator_of_lt {f g ψ₁ ψ₂ : MvPolynomial (Fin 2) K} {d₁ d₂ s : ℕ}
    (hspan : apolarAnnihilator f = Ideal.span ({ψ₁, ψ₂} : Set (MvPolynomial (Fin 2) K)))
    (hψ₁ : ψ₁.IsHomogeneous d₁) (hψ₂ : ψ₂.IsHomogeneous d₂)
    (hg : g ∈ apolarAnnihilator f) (hgs : g.IsHomogeneous s) (hsd₂ : s < d₂) : ψ₁ ∣ g :=
  dvd_of_mem_ideal_span_two_of_lt (hspan ▸ hg) hgs hψ₁ hψ₂ hsd₂

private lemma eq_zero_of_pderiv_eq_zero [CharZero K] {F : MvPolynomial (Fin 2) K} {e : ℕ}
    (hF : F.IsHomogeneous e) (he : 1 ≤ e) (h0 : pderiv 0 F = 0) (h1 : pderiv 1 F = 0) : F = 0 := by
  have heuler := hF.sum_X_mul_pderiv
  rw [Fin.sum_univ_two, h0, h1, mul_zero, mul_zero, add_zero, ← Nat.cast_smul_eq_nsmul K] at heuler
  exact (smul_eq_zero.mp heuler.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))

private lemma X_zero_mul_eq_X_one_mul {g h : MvPolynomial (Fin 2) K} {s : ℕ}
    (hg : g.IsHomogeneous s) (hs : 1 ≤ s) (heq : X 0 * g = X 1 * h) :
    ∃ q : MvPolynomial (Fin 2) K, q.IsHomogeneous (s - 1) ∧ g = X 1 * q ∧ h = X 0 * q := by
  obtain ⟨q, hq⟩ := ((X_dvd_mul_iff (R := K)).mp ⟨h, heq⟩).resolve_left (by simp)
  have hq_hom : q.IsHomogeneous (s - 1) := by
    rcases eq_or_ne g 0 with rfl | hg0
    · rw [(mul_eq_zero.mp hq.symm).resolve_left (X_ne_zero (1 : Fin 2))]
      exact isHomogeneous_zero _ _ _
    · have hq0 : q ≠ 0 := fun h0 ↦ hg0 (by rw [hq, h0, mul_zero])
      have hdeg := congrArg totalDegree hq
      rw [hg.totalDegree hg0, totalDegree_mul_of_isDomain (X_ne_zero (1 : Fin 2)) hq0,
        totalDegree_X] at hdeg
      rw [← show q.totalDegree = s - 1 by omega]
      exact IsHomogeneous.of_mul_right (hq ▸ hg) (X_ne_zero (1 : Fin 2))
  exact ⟨q, hq_hom, hq, mul_left_cancel₀ (X_ne_zero (1 : Fin 2)) (by rw [← heq, hq]; ring)⟩

private lemma finrank_range_catalecticant_symm [CharZero K] {f : MvPolynomial (Fin 2) K} {d s : ℕ}
    (hf : f.IsHomogeneous d) (hsd : s ≤ d) :
    Module.finrank K (LinearMap.range (binaryCatalecticant hf s)) =
      Module.finrank K (LinearMap.range (binaryCatalecticant hf (d - s))) := by
  let Φ : homogeneousSubmodule (Fin 2) K (d - s) →ₗ[K]
      Module.Dual K (homogeneousSubmodule (Fin 2) K (d - s)) :=
    { toFun := fun g ↦
        { toFun := fun F ↦ fischerBilin (Fin 2) K g.1 F.1
          map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]; intro g hg; apply Subtype.ext
    refine eq_zero_of_forall_fischerBilin_eq_zero ((mem_homogeneousSubmodule _ g.1).mp g.2)
      fun q hq ↦ ?_
    rw [fischerBilin_comm]; exact LinearMap.congr_fun hg ⟨q, (mem_homogeneousSubmodule _ q).mpr hq⟩
  let Φe := LinearEquiv.ofBijective Φ
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := K)
        (V := homogeneousSubmodule (Fin 2) K (d - s))).symm).mp hinj⟩
  let W := LinearMap.range (binaryCatalecticant hf s)
  have hker : LinearMap.ker (binaryCatalecticant hf (d - s)) =
      W.dualAnnihilator.comap Φe.toLinearMap := by
    ext g; rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator, mem_ker_catalecticant_iff,
      mem_apolarAnnihilator_iff]
    constructor
    · rintro hg _ ⟨p, rfl⟩; change fischerBilin (Fin 2) K g.1 (diffOp p.1 f) = 0
      rw [← constantCoeff_diffOp_eq_fischerBilin, ← mul_apply_eq_comp, ← diffOp_mul, mul_comm,
        diffOp_mul, mul_apply_eq_comp, hg, map_zero, map_zero]
    · intro hW; refine eq_zero_of_forall_fischerBilin_eq_zero
        (isHomogeneous_diffOp ((mem_homogeneousSubmodule _ g.1).mp g.2) hf (by omega))
        fun p hp ↦ ?_
      have hp' := hW _ ⟨⟨p, (mem_homogeneousSubmodule _ p).mpr (by
        simpa only [show d - (d - s) = s by omega] using hp)⟩, rfl⟩
      change fischerBilin (Fin 2) K g.1 (diffOp p f) = 0 at hp'
      rwa [← constantCoeff_diffOp_eq_fischerBilin, ← mul_apply_eq_comp, ← diffOp_mul, mul_comm,
        diffOp_mul, mul_apply_eq_comp, constantCoeff_diffOp_eq_fischerBilin]
  have hfin_ker : Module.finrank K (LinearMap.ker (binaryCatalecticant hf (d - s))) =
      Module.finrank K W.dualAnnihilator := by
    rw [hker, show W.dualAnnihilator.comap Φe.toLinearMap =
      W.dualAnnihilator.map Φe.symm.toLinearMap from by ext x; simp]
    exact (Submodule.equivMapOfInjective Φe.symm.toLinearMap Φe.symm.injective _).finrank_eq.symm
  have h1 := LinearMap.finrank_range_add_finrank_ker (binaryCatalecticant hf (d - s))
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  change Module.finrank K ↥W + Module.finrank K ↥W.dualAnnihilator =
    Module.finrank K ↥(homogeneousSubmodule (Fin 2) K (d - s)) at h2
  have hW_eq : Module.finrank K ↥W =
      Module.finrank K (LinearMap.range (binaryCatalecticant hf s)) := rfl
  omega

private lemma isRelPrime_of_X_pow_mem_span_two {ψ₁ ψ₂ : MvPolynomial (Fin 2) K} {N : ℕ}
    (hX0 : (X 0 : MvPolynomial (Fin 2) K) ^ N ∈ Ideal.span ({ψ₁, ψ₂} : Set _))
    (hX1 : (X 1 : MvPolynomial (Fin 2) K) ^ N ∈ Ideal.span ({ψ₁, ψ₂} : Set _)) :
    IsRelPrime ψ₁ ψ₂ := by
  have hrelX : IsRelPrime (X 0 : MvPolynomial (Fin 2) K) (X 1) := by
    rw [show (X 0 : MvPolynomial (Fin 2) K) = dualBinaryForm ![0, 1] by simp [dualBinaryForm_def],
      show (X 1 : MvPolynomial (Fin 2) K) = dualBinaryForm ![-1, 0] by simp [dualBinaryForm_def]]
    exact isRelPrime_dualBinaryForm (by simp)
  intro u hu₁ hu₂
  have hdvd : ∀ p ∈ Ideal.span ({ψ₁, ψ₂} : Set (MvPolynomial (Fin 2) K)), u ∣ p := fun p hp ↦ by
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hp
    exact dvd_add (dvd_mul_of_dvd_right hu₁ _) (dvd_mul_of_dvd_right hu₂ _)
  exact hrelX.pow (hdvd _ hX0) (hdvd _ hX1)

private noncomputable def mulXHom (i : Fin 2) (s : ℕ) :
    homogeneousSubmodule (Fin 2) K s →ₗ[K] homogeneousSubmodule (Fin 2) K (s + 1) where
  toFun φ := ⟨X i * φ.1, by
    rw [mem_homogeneousSubmodule, add_comm]
    exact (isHomogeneous_X K i).mul ((mem_homogeneousSubmodule s φ.1).mp φ.2)⟩
  map_add' _ _ := Subtype.ext (by simp [mul_add])
  map_smul' _ _ := Subtype.ext (by simp [smul_eq_C_mul, mul_left_comm])

private noncomputable def mulX01Hom (s : ℕ) (hs : 1 ≤ s) :
    homogeneousSubmodule (Fin 2) K (s - 1) →ₗ[K] homogeneousSubmodule (Fin 2) K (s + 1) where
  toFun q := ⟨X 0 * (X 1 * q.1), by
    rw [mem_homogeneousSubmodule, show s + 1 = 1 + (1 + (s - 1)) by omega]
    exact (isHomogeneous_X K 0).mul
      ((isHomogeneous_X K 1).mul ((mem_homogeneousSubmodule _ q.1).mp q.2))⟩
  map_add' _ _ := Subtype.ext (by simp [mul_add])
  map_smul' _ _ := Subtype.ext (by simp [smul_eq_C_mul]; ring)

private lemma binary_apolar_sup_spec [CharZero K] {f : MvPolynomial (Fin 2) K} {d s : ℕ}
    (hf : f.IsHomogeneous d) (hs1 : 1 ≤ s) (hsd : s ≤ d) :
    (LinearMap.ker (binaryCatalecticant hf s)).map (mulXHom 0 s) ⊔
        (LinearMap.ker (binaryCatalecticant hf s)).map (mulXHom 1 s) ≤
      LinearMap.ker (binaryCatalecticant hf (s + 1)) ∧
    Module.finrank K ↥((LinearMap.ker (binaryCatalecticant hf s)).map (mulXHom 0 s) ⊔
        (LinearMap.ker (binaryCatalecticant hf s)).map (mulXHom 1 s)) +
      Module.finrank K (LinearMap.ker (binaryCatalecticant hf (s - 1))) =
      2 * Module.finrank K (LinearMap.ker (binaryCatalecticant hf s)) := by
  have hU_le : (LinearMap.ker (binaryCatalecticant hf s)).map (mulXHom 0 s) ⊔
      (LinearMap.ker (binaryCatalecticant hf s)).map (mulXHom 1 s) ≤
      LinearMap.ker (binaryCatalecticant hf (s + 1)) := sup_le
    (by rintro _ ⟨φ, hφ, rfl⟩; rw [SetLike.mem_coe, mem_ker_catalecticant_iff] at hφ
        rw [mem_ker_catalecticant_iff]; exact Ideal.mul_mem_left _ _ hφ)
    (by rintro _ ⟨φ, hφ, rfl⟩; rw [SetLike.mem_coe, mem_ker_catalecticant_iff] at hφ
        rw [mem_ker_catalecticant_iff]; exact Ideal.mul_mem_left _ _ hφ)
  have hinf_eq : (LinearMap.ker (binaryCatalecticant hf s)).map (mulXHom 0 s) ⊓
        (LinearMap.ker (binaryCatalecticant hf s)).map (mulXHom 1 s) =
      (LinearMap.ker (binaryCatalecticant hf (s - 1))).map (mulX01Hom s hs1) := by
    ext z; constructor
    · rintro ⟨⟨g, hg, rfl⟩, ⟨h', hh', heq⟩⟩
      rw [SetLike.mem_coe, mem_ker_catalecticant_iff] at hg hh'
      obtain ⟨q, hq_hom, hgq, hhq⟩ := X_zero_mul_eq_X_one_mul
        ((mem_homogeneousSubmodule s g.1).mp g.2) hs1 (congrArg Subtype.val heq).symm
      refine ⟨⟨q, hq_hom⟩, (mem_ker_catalecticant_iff hf (s - 1) _).mpr
        (mem_apolarAnnihilator_iff.mpr (eq_zero_of_pderiv_eq_zero
          (isHomogeneous_diffOp hq_hom hf (by omega)) (by omega)
          (by change (pderiv 0).toLinearMap (diffOp q f) = 0
              rw [← diffOp_X, ← mul_apply_eq_comp, ← diffOp_mul, ← hhq]
              exact mem_apolarAnnihilator_iff.mp hh')
          (by change (pderiv 1).toLinearMap (diffOp q f) = 0
              rw [← diffOp_X, ← mul_apply_eq_comp, ← diffOp_mul, ← hgq]
              exact mem_apolarAnnihilator_iff.mp hg))),
        Subtype.ext (by change X 0 * (X 1 * q) = X 0 * g.1; rw [hgq])⟩
    · rintro ⟨q, hq, rfl⟩; rw [SetLike.mem_coe, mem_ker_catalecticant_iff] at hq
      have hq_hom := (mem_homogeneousSubmodule (s - 1) q.1).mp q.2
      have hmul : ∀ i : Fin 2, (X i * q.1).IsHomogeneous s := fun i ↦ by
        have h := (isHomogeneous_X K i).mul hq_hom
        rwa [show 1 + (s - 1) = s by omega] at h
      exact ⟨⟨⟨X 1 * q.1, hmul 1⟩, (mem_ker_catalecticant_iff hf _ _).mpr
          (Ideal.mul_mem_left _ _ hq), rfl⟩,
        ⟨⟨X 0 * q.1, hmul 0⟩, (mem_ker_catalecticant_iff hf _ _).mpr (Ideal.mul_mem_left _ _ hq),
          Subtype.ext (by change X 1 * (X 0 * q.1) = X 0 * (X 1 * q.1); ring)⟩⟩
  have hmulX_inj : ∀ i : Fin 2, Function.Injective (mulXHom (K := K) i s) := fun i _ _ h ↦
    Subtype.ext (mul_left_cancel₀ (X_ne_zero i) (congrArg Subtype.val h))
  have hmulX01_inj : Function.Injective (mulX01Hom (K := K) s hs1) := fun _ _ h ↦ Subtype.ext <|
    mul_left_cancel₀ (X_ne_zero (1 : Fin 2))
      (mul_left_cancel₀ (X_ne_zero (0 : Fin 2)) (congrArg Subtype.val h))
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq
    ((LinearMap.ker (binaryCatalecticant hf s)).map (mulXHom 0 s))
    ((LinearMap.ker (binaryCatalecticant hf s)).map (mulXHom 1 s))
  rw [(Submodule.equivMapOfInjective _ (hmulX_inj 0) _).finrank_eq.symm,
    (Submodule.equivMapOfInjective _ (hmulX_inj 1) _).finrank_eq.symm, hinf_eq,
    (Submodule.equivMapOfInjective _ hmulX01_inj _).finrank_eq.symm, ← two_mul] at hadd
  exact ⟨hU_le, hadd⟩

private lemma binary_apolar_mid_finrank {c h : ℕ → ℕ} {d d₁ d₂ : ℕ}
    (hhc : ∀ s, h s + c s = s + 1) (hh_symm : ∀ s, s ≤ d → h s = h (d - s))
    (hc_lt : ∀ s, s < d₁ → c s = 0) (hcd₁_pos : 1 ≤ c d₁)
    (hconv : ∀ s, 1 ≤ s → s ≤ d → 2 * c s ≤ c (s + 1) + c (s - 1))
    (hd₁_pos : 1 ≤ d₁) (hd₁d₂ : d₁ + d₂ = d + 2) (hd₁_lt : d₁ < d₂) :
    ∀ s, d₁ ≤ s → s ≤ d₂ - 1 → c s = s - d₁ + 1 := by
  have hc_diff_mono : ∀ a b, a ≤ b → b ≤ d → (c (a + 1) : ℤ) - c a ≤ (c (b + 1) : ℤ) - c b := by
    intro a b hab hbd; induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih =>
      have hc := hconv (b + 1) (by omega) hbd; rw [Nat.add_sub_cancel] at hc
      exact (ih (by omega)).trans (by omega)
  have hsum_diff : ∀ k, d₁ - 1 ≤ k →
      (∑ j ∈ Finset.Ico (d₁ - 1) k, ((h (j + 1) : ℤ) - h j)) = (h k : ℤ) - h (d₁ - 1) := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring
  have hdiff_h_le : ∀ j, d₁ - 1 ≤ j → j ≤ d₂ - 2 → (h (j + 1) : ℤ) - h j ≤ 0 := fun j hj1 hj2 ↦ by
    have hmono := hc_diff_mono (d₁ - 1) j hj1 (by omega)
    rw [hc_lt (d₁ - 1) (by omega), show d₁ - 1 + 1 = d₁ by omega] at hmono
    have := hhc j; have := hhc (j + 1); omega
  have htot : (∑ j ∈ Finset.Ico (d₁ - 1) (d₂ - 1), ((h (j + 1) : ℤ) - h j)) = 0 := by
    rw [hsum_diff (d₂ - 1) (by omega), hh_symm (d₁ - 1) (by omega),
      show d - (d₁ - 1) = d₂ - 1 by omega, sub_self]
  have hzero_term : ∀ j ∈ Finset.Ico (d₁ - 1) (d₂ - 1), ((h (j + 1) : ℤ) - h j) = 0 := by
    intro j hj; by_contra hne
    have hsum_lt := Finset.sum_lt_sum (f := fun x ↦ (h (x + 1) : ℤ) - h x) (g := fun _ ↦ (0 : ℤ))
      (fun x hx ↦ hdiff_h_le x (Finset.mem_Ico.mp hx).1
        (by have := (Finset.mem_Ico.mp hx).2; omega))
      ⟨j, hj, lt_of_le_of_ne (hdiff_h_le j (Finset.mem_Ico.mp hj).1
        (by have := (Finset.mem_Ico.mp hj).2; omega)) hne⟩
    simp only [Finset.sum_const_zero] at hsum_lt; omega
  intro s hs1 hs2; induction s, hs1 using Nat.le_induction with
  | base =>
    have h0 := hzero_term (d₁ - 1) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    rw [show d₁ - 1 + 1 = d₁ by omega] at h0
    have := hhc (d₁ - 1); have := hhc d₁; have := hc_lt (d₁ - 1) (by omega); omega
  | succ s hs1 ih =>
    have ih' := ih (by omega); have := hzero_term s (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have := hhc s; have := hhc (s + 1); omega

private lemma binary_apolar_sup_eq_of_gt_deg {f : MvPolynomial (Fin 2) K} {d s : ℕ}
    (hf : f.IsHomogeneous d) (hds : d < s) :
    (LinearMap.ker (binaryCatalecticant hf s)).map (mulXHom 0 s) ⊔
        (LinearMap.ker (binaryCatalecticant hf s)).map (mulXHom 1 s) =
      LinearMap.ker (binaryCatalecticant hf (s + 1)) := by
  have hker_top : ∀ t, d < t → LinearMap.ker (binaryCatalecticant hf t) = ⊤ := fun t ht ↦ by
    rw [Submodule.eq_top_iff']; intro φ; rw [mem_ker_catalecticant_iff, mem_apolarAnnihilator_iff]
    exact diffOp_eq_zero_of_lt ((mem_homogeneousSubmodule t φ.1).mp φ.2) hf ht
  rw [hker_top (s + 1) (by omega), eq_top_iff]; intro φ _
  let b := binaryMonomialEquiv K (s + 1) φ
  let φ₀ : MvPolynomial (Fin 2) K :=
    ∑ j : Fin (s + 1), C (b j.castSucc) * X 0 ^ (s - j.1) * X 1 ^ j.1
  have hφ₀_hom : φ₀.IsHomogeneous s := IsHomogeneous.sum _ _ _ fun j _ ↦ by
    simpa only [zero_add, Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)] using
      ((isHomogeneous_C (Fin 2) (b j.castSucc)).mul (isHomogeneous_X_pow 0 (s - j.1))).mul
        (isHomogeneous_X_pow 1 j.1)
  let φ₁ : MvPolynomial (Fin 2) K := C (b (Fin.last (s + 1))) * X 1 ^ s
  have hφ₁_hom : φ₁.IsHomogeneous s := by
    simpa only [zero_add] using (isHomogeneous_C (Fin 2) _).mul (isHomogeneous_X_pow 1 s)
  have hφ_split : φ.1 = X 0 * φ₀ + X 1 * φ₁ := by
    rw [eq_sum_binaryMonomialEquiv ((mem_homogeneousSubmodule (s + 1) φ.1).mp φ.2),
      Fin.sum_univ_castSucc]; congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.val_castSucc]; rw [show s + 1 - j.1 = (s - j.1) + 1 by omega, pow_succ]; ring
    · simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one, φ₁, pow_succ]; ring
  rw [Submodule.mem_sup]
  exact ⟨mulXHom 0 s ⟨φ₀, hφ₀_hom⟩, ⟨⟨φ₀, hφ₀_hom⟩, by simp [hker_top s hds], rfl⟩,
    mulXHom 1 s ⟨φ₁, hφ₁_hom⟩, ⟨⟨φ₁, hφ₁_hom⟩, by simp [hker_top s hds], rfl⟩,
    Subtype.ext hφ_split.symm⟩

private lemma binary_apolar_step_ge_d2 [CharZero K] {f : MvPolynomial (Fin 2) K} {d d₁ d₂ : ℕ}
    (hf : f.IsHomogeneous d) {ψ₁ ψ₂ : MvPolynomial (Fin 2) K}
    (hc_lt : ∀ s, s < d₁ → Module.finrank K (LinearMap.ker (binaryCatalecticant hf s)) = 0)
    (hc_mid : ∀ s, d₁ ≤ s → s ≤ d₂ - 1 →
      Module.finrank K (LinearMap.ker (binaryCatalecticant hf s)) = s - d₁ + 1)
    (hcd_tail : ∀ s, d₂ - 1 ≤ s → s ≤ d + 1 →
      Module.finrank K (LinearMap.ker (binaryCatalecticant hf s)) = 2 * s - d)
    (hd₁_pos : 1 ≤ d₁) (hd₁_le_d₂ : d₁ ≤ d₂) (hd₁d₂ : d₁ + d₂ = d + 2)
    (hbase : ∀ φ ∈ LinearMap.ker (binaryCatalecticant hf d₂),
      φ.1 ∈ Ideal.span ({ψ₁, ψ₂} : Set (MvPolynomial (Fin 2) K))) :
    ∀ s : ℕ, d₂ ≤ s → ∀ φ ∈ LinearMap.ker (binaryCatalecticant hf s),
      φ.1 ∈ Ideal.span ({ψ₁, ψ₂} : Set (MvPolynomial (Fin 2) K)) := by
  intro s hs; induction s, hs using Nat.le_induction with
  | base => exact hbase
  | succ s hs ih =>
    have hsup_eq : (LinearMap.ker (binaryCatalecticant hf s)).map (mulXHom 0 s) ⊔
        (LinearMap.ker (binaryCatalecticant hf s)).map (mulXHom 1 s) =
        LinearMap.ker (binaryCatalecticant hf (s + 1)) := by
      by_cases hsd : s ≤ d
      · obtain ⟨hU_le, hsum⟩ := binary_apolar_sup_spec hf (by omega) hsd
        refine Submodule.eq_of_le_of_finrank_eq hU_le ?_
        have := hcd_tail (s + 1) (by omega) (by omega); have := hcd_tail s (by omega) (by omega)
        have hc_sm1 : Module.finrank K (LinearMap.ker (binaryCatalecticant hf (s - 1))) =
            if s = d₁ then 0 else 2 * (s - 1) - d := by
          split_ifs with hsd₁
          · rw [hsd₁]; exact hc_lt (d₁ - 1) (by omega)
          · by_cases hs_d₂ : d₂ = s
            · rw [← hs_d₂]; exact (hc_mid (d₂ - 1) (by omega) le_rfl).trans (by omega)
            · exact hcd_tail (s - 1) (by omega) (by omega)
        have hle := Submodule.finrank_mono hU_le; split_ifs at hc_sm1 <;> omega
      · exact binary_apolar_sup_eq_of_gt_deg hf (by omega)
    intro φ hφ; rw [← hsup_eq, Submodule.mem_sup] at hφ
    obtain ⟨_, ⟨ψ₀, hψ₀, rfl⟩, _, ⟨ψ₁', hψ₁', rfl⟩, heq⟩ := hφ
    rw [← congrArg Subtype.val heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (ih ψ₀ hψ₀))
      (Ideal.mul_mem_left _ _ (ih ψ₁' hψ₁'))

private lemma binary_apolar_span_d2 {f : MvPolynomial (Fin 2) K} {d d₁ d₂ : ℕ}
    (hf : f.IsHomogeneous d) {ψ₁ : MvPolynomial (Fin 2) K}
    (hψ₁_hom : ψ₁.IsHomogeneous d₁) (hψ₁_ne : ψ₁ ≠ 0) (hψ₁_apolar : ψ₁ ∈ apolarAnnihilator f)
    (hd₁_le_d₂ : d₁ ≤ d₂)
    (hcd₂ : Module.finrank K (LinearMap.ker (binaryCatalecticant hf d₂)) = d₂ - d₁ + 2) :
    ∃ ψ₂ : MvPolynomial (Fin 2) K, ψ₂.IsHomogeneous d₂ ∧ ψ₂ ∈ apolarAnnihilator f ∧
      ∀ φ ∈ LinearMap.ker (binaryCatalecticant hf d₂),
        φ.1 ∈ Ideal.span ({ψ₁, ψ₂} : Set (MvPolynomial (Fin 2) K)) := by
  let mulΨ₁ := mulRightHom ψ₁ hψ₁_hom (by omega : (d₂ - d₁) + d₁ = d₂)
  have hmul_inj : Function.Injective mulΨ₁ := fun _ _ hab ↦
    Subtype.ext (mul_right_cancel₀ hψ₁_ne (congrArg Subtype.val hab))
  have hle : LinearMap.range mulΨ₁ ≤ LinearMap.ker (binaryCatalecticant hf d₂) := by
    rintro _ ⟨q, rfl⟩; rw [mem_ker_catalecticant_iff]; exact Ideal.mul_mem_left _ _ hψ₁_apolar
  have hfr : Module.finrank K (LinearMap.range mulΨ₁) = d₂ - d₁ + 1 := by
    rw [(LinearEquiv.ofInjective _ hmul_inj).finrank_eq.symm,
      TauCeti.finrank_homogeneousSubmodule_fin_two K]
  have hnot_le : ¬ LinearMap.ker (binaryCatalecticant hf d₂) ≤ LinearMap.range mulΨ₁ := fun hle' ↦
    (by rw [hfr, hcd₂]; omega : Module.finrank K (LinearMap.range mulΨ₁) <
      Module.finrank K (LinearMap.ker (binaryCatalecticant hf d₂))).ne
      (congrArg (fun M : Submodule K _ ↦ Module.finrank K ↥M) (le_antisymm hle hle'))
  rw [IsConcreteLE.not_le_iff_exists] at hnot_le; obtain ⟨φ₂, hφ₂_mem, hφ₂_not⟩ := hnot_le
  refine ⟨φ₂.1, (mem_homogeneousSubmodule d₂ φ₂.1).mp φ₂.2,
    (mem_ker_catalecticant_iff hf d₂ φ₂).mp hφ₂_mem, fun φ hφ ↦ ?_⟩
  let Kker := LinearMap.ker (binaryCatalecticant hf d₂)
  let M₁ := (LinearMap.range mulΨ₁).comap Kker.subtype
  have hv₀_not : (⟨φ₂, hφ₂_mem⟩ : Kker) ∉ M₁ := fun hv ↦ hφ₂_not hv
  have hM₁_fr : Module.finrank K ↥M₁ = d₂ - d₁ + 1 := by
    rw [(Submodule.equivMapOfInjective Kker.subtype Subtype.val_injective M₁).finrank_eq,
      Submodule.map_comap_eq_self (by simpa [Kker] using hle), hfr]
  have hM₂_top : M₁ ⊔ Submodule.span K ({⟨φ₂, hφ₂_mem⟩} : Set Kker) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have hgt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
      (le_sup_left : M₁ ≤ M₁ ⊔ Submodule.span K ({⟨φ₂, hφ₂_mem⟩} : Set Kker)) fun heq ↦
        hv₀_not (heq ▸ Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))))
    have hle_tot := Submodule.finrank_le (M₁ ⊔ Submodule.span K ({⟨φ₂, hφ₂_mem⟩} : Set Kker))
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq M₁
      (Submodule.span K ({⟨φ₂, hφ₂_mem⟩} : Set Kker))
    have hsp : Module.finrank K (Submodule.span K ({⟨φ₂, hφ₂_mem⟩} : Set Kker)) = 1 :=
      finrank_span_singleton fun h0 ↦ hv₀_not (h0 ▸ M₁.zero_mem)
    rw [hM₁_fr, hsp] at hadd; rw [hM₁_fr] at hgt
    have : Module.finrank K ↥Kker = d₂ - d₁ + 2 := hcd₂; omega
  obtain ⟨m₁, ⟨q, hq⟩, m₂, hm₂, hm_eq⟩ :=
    Submodule.mem_sup.mp (hM₂_top ▸ Submodule.mem_top : (⟨φ, hφ⟩ : Kker) ∈ _)
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hm₂
  have hφ_eq : φ.1 = a • φ₂.1 + q.1 * ψ₁ := by
    have h2 : (m₁.1 : homogeneousSubmodule (Fin 2) K d₂).1 = q.1 * ψ₁ :=
      congrArg Subtype.val hq.symm
    simpa only [Submodule.coe_add, SetLike.val_smul, h2, add_comm] using
      congrArg (fun x : Kker ↦ x.1.1) hm_eq.symm
  rw [hφ_eq, smul_eq_C_mul]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))

private lemma binary_apolar_unique_deg_lt [CharZero K] {f : MvPolynomial (Fin 2) K} {d d₁ : ℕ}
    (hf : f.IsHomogeneous d) {ψ₁ : MvPolynomial (Fin 2) K}
    (hψ₁_hom : ψ₁.IsHomogeneous d₁) (hψ₁_apolar : ψ₁ ∈ apolarAnnihilator f)
    (hψ₁_ne : ψ₁ ≠ 0) (hc_lt : ∀ s, s < d₁ →
      Module.finrank K (LinearMap.ker (binaryCatalecticant hf s)) = 0)
    (hker_d₁ : Module.finrank K (LinearMap.ker (binaryCatalecticant hf d₁)) = 1) :
    ∀ d₁' d₂' ψ₁' ψ₂', ψ₁'.IsHomogeneous d₁' → ψ₂'.IsHomogeneous d₂' →
      IsRelPrime ψ₁' ψ₂' → d₁' + d₂' = d + 2 → apolarAnnihilator f = Ideal.span {ψ₁', ψ₂'} →
      d₁' < d₂' → ∃ c : K, c ≠ 0 ∧ ψ₁' = C c * ψ₁ := by
  intro d₁' d₂' ψ₁' ψ₂' hψ₁' hψ₂' hrel' hsum' hspan' hlt'
  have hψ₁'_ne : ψ₁' ≠ 0 := fun h0 ↦ by
    obtain ⟨q, hq⟩ := isUnit_iff_exists_inv.mp (isRelPrime_zero_left.mp (h0 ▸ hrel'))
    have hq0 : q ≠ 0 := fun hq0 ↦ by simp [hq0] at hq
    have h20 : ψ₂' ≠ 0 := fun h2 ↦ by simp [h2] at hq
    have hdeg := congrArg totalDegree hq
    rw [totalDegree_mul_of_isDomain h20 hq0, totalDegree_one, hψ₂'.totalDegree h20] at hdeg; omega
  have hψ₁'_mem : ψ₁' ∈ apolarAnnihilator f := hspan' ▸ Ideal.subset_span (Set.mem_insert _ _)
  have hd₁_le' : d₁ ≤ d₁' := by
    by_contra hlt
    have hker_bot : LinearMap.ker (binaryCatalecticant hf d₁') = ⊥ := by
      rw [← Submodule.finrank_eq_zero]; exact hc_lt d₁' (by omega)
    have hmem : (⟨ψ₁', hψ₁'⟩ : homogeneousSubmodule (Fin 2) K d₁') ∈
        LinearMap.ker (binaryCatalecticant hf d₁') :=
      (mem_ker_catalecticant_iff hf d₁' _).mpr hψ₁'_mem
    rw [hker_bot, Submodule.mem_bot] at hmem; exact hψ₁'_ne (congrArg Subtype.val hmem)
  have hd₁_eq' : d₁' = d₁ := by
    by_contra hne
    obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp (hspan' ▸ hψ₁_apolar)
    have hc := congrArg (homogeneousComponent d₁) huv
    rw [homogeneousComponent_eq_self hψ₁_hom, map_add, hψ₁'.homogeneousComponent_mul_right u d₁,
      hψ₂'.homogeneousComponent_mul_right v d₁, ite_eq_right (show ¬ d₁' ≤ d₁ by omega),
      ite_eq_right (show ¬ d₂' ≤ d₁ by omega), add_zero] at hc
    exact hψ₁_ne hc.symm
  have hspan_top : Submodule.span K
      ({⟨⟨ψ₁, hψ₁_hom⟩, (mem_ker_catalecticant_iff hf d₁ _).mpr hψ₁_apolar⟩} :
        Set (LinearMap.ker (binaryCatalecticant hf d₁))) = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_singleton fun h0 ↦
      hψ₁_ne (congrArg Subtype.val (congrArg Subtype.val h0)), hker_d₁])
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan_top ▸ Submodule.mem_top :
    (⟨⟨ψ₁', hd₁_eq' ▸ hψ₁'⟩, (mem_ker_catalecticant_iff hf d₁ _).mpr hψ₁'_mem⟩ :
      LinearMap.ker (binaryCatalecticant hf d₁)) ∈ _)
  have hψ₁'_eq : ψ₁' = C c * ψ₁ := by
    simpa only [SetLike.val_smul, smul_eq_C_mul] using
      (congrArg (fun x : LinearMap.ker (binaryCatalecticant hf d₁) ↦ x.1.1) hc).symm
  exact ⟨c, fun hc0 ↦ hψ₁'_ne (by rw [hψ₁'_eq, hc0, map_zero, zero_mul]), hψ₁'_eq⟩

/-- Ordered **Structure Theorem of Binary Apolar Ideals**: for any homogeneous binary form `f` of
degree `d` over a characteristic-zero field `K`, `apolarAnnihilator f` is generated by two coprime
homogeneous forms `ψ₁, ψ₂` with `deg ψ₁ ≤ deg ψ₂`, `deg ψ₁ + deg ψ₂ = d + 2`, and `ψ₁` unique up
to nonzero scalar when `deg ψ₁ < deg ψ₂`. -/
theorem apolarAnnihilator_eq_span_two_le [CharZero K] {f : MvPolynomial (Fin 2) K} {d : ℕ}
    (hf : f.IsHomogeneous d) :
    ∃ (d₁ d₂ : ℕ) (ψ₁ ψ₂ : MvPolynomial (Fin 2) K),
      ψ₁.IsHomogeneous d₁ ∧ ψ₂.IsHomogeneous d₂ ∧ IsRelPrime ψ₁ ψ₂ ∧ d₁ ≤ d₂ ∧
      d₁ + d₂ = d + 2 ∧ apolarAnnihilator f = Ideal.span {ψ₁, ψ₂} ∧
      (d₁ < d₂ → ∀ d₁' d₂' ψ₁' ψ₂', ψ₁'.IsHomogeneous d₁' → ψ₂'.IsHomogeneous d₂' →
        IsRelPrime ψ₁' ψ₂' → d₁' + d₂' = d + 2 → apolarAnnihilator f = Ideal.span {ψ₁', ψ₂'} →
        d₁' < d₂' → ∃ c : K, c ≠ 0 ∧ ψ₁' = C c * ψ₁) := by
  classical
  by_cases hf0 : f = 0
  · subst hf0
    refine ⟨0, d + 2, 1, X 0 ^ (d + 2), isHomogeneous_one _ _, isHomogeneous_X_pow 0 (d + 2),
      isUnit_one.isRelPrime_left, by omega, by omega,
      (by rw [apolarAnnihilator_zero, eq_comm, Ideal.eq_top_iff_one]
          exact Ideal.subset_span (Set.mem_insert (1 : MvPolynomial (Fin 2) K) _)),
      fun _ d₁' d₂' ψ₁' ψ₂' hψ₁' hψ₂' _ hsum' hspan' hlt' ↦ ?_⟩
    have h1mem : (1 : MvPolynomial (Fin 2) K) ∈ Ideal.span ({ψ₁', ψ₂'} : Set _) := by
      rw [← hspan', apolarAnnihilator_zero]; exact Submodule.mem_top
    have hd₁' : d₁' = 0 := by
      by_contra h0; obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp h1mem
      have hc := congrArg constantCoeff huv
      rw [map_one, map_add, map_mul, map_mul, hψ₁'.constantCoeff_eq_zero h0,
        hψ₂'.constantCoeff_eq_zero (by omega), mul_zero, mul_zero, add_zero] at hc
      exact one_ne_zero hc.symm
    have hψ₁'_eq := totalDegree_eq_zero_iff_eq_C.mp
      ((totalDegree_zero_iff_isHomogeneous (Fin 2)).mpr (hd₁' ▸ hψ₁'))
    refine ⟨ψ₁'.coeff 0, fun hc0 ↦ ?_, by rw [mul_one]; exact hψ₁'_eq⟩
    rw [hψ₁'_eq, hc0, map_zero, Ideal.mem_span_pair] at h1mem; obtain ⟨u, v, huv⟩ := h1mem
    have hc := congrArg constantCoeff huv
    rw [map_one, map_add, map_mul, map_mul, map_zero, mul_zero, zero_add,
      hψ₂'.constantCoeff_eq_zero (by omega), mul_zero] at hc; exact one_ne_zero hc.symm
  let c : ℕ → ℕ := fun s ↦ Module.finrank K (LinearMap.ker (binaryCatalecticant hf s))
  let h : ℕ → ℕ := fun s ↦ Module.finrank K (LinearMap.range (binaryCatalecticant hf s))
  have hdimS := TauCeti.finrank_homogeneousSubmodule_fin_two K
  have hhc : ∀ s, h s + c s = s + 1 := fun s ↦ by
    rw [← hdimS s]; exact LinearMap.finrank_range_add_finrank_ker (binaryCatalecticant hf s)
  have hc0 : c 0 = 0 := by
    have hker0 : LinearMap.ker (binaryCatalecticant hf 0) = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro φ hφ
      rw [mem_ker_catalecticant_iff, mem_apolarAnnihilator_iff] at hφ
      have ha := totalDegree_eq_zero_iff_eq_C.mp
        ((totalDegree_zero_iff_isHomogeneous (Fin 2)).mpr ((mem_homogeneousSubmodule 0 φ.1).mp φ.2))
      rw [ha, diffOp_C, LinearMap.smul_apply, one_apply_eq_self, smul_eq_zero] at hφ
      exact Subtype.ext (by rw [ha, hφ.resolve_right hf0, map_zero, Submodule.coe_zero])
    dsimp only [c]; rw [hker0, finrank_bot]
  have hc_gt : ∀ s, d < s → c s = s + 1 := fun s hs ↦ by
    have htop : LinearMap.ker (binaryCatalecticant hf s) = ⊤ := by
      rw [Submodule.eq_top_iff']; intro φ; rw [mem_ker_catalecticant_iff, mem_apolarAnnihilator_iff]
      exact diffOp_eq_zero_of_lt ((mem_homogeneousSubmodule s φ.1).mp φ.2) hf hs
    dsimp only [c]; rw [htop, finrank_top, hdimS s]
  have hh_symm : ∀ s, s ≤ d → h s = h (d - s) := fun s hs ↦ finrank_range_catalecticant_symm hf hs
  have hex_c : ∃ s, c s ≠ 0 := ⟨d + 1, by rw [hc_gt (d + 1) (Nat.lt_succ_self d)]; omega⟩
  let d₁ := Nat.find hex_c
  have hd₁_pos : 1 ≤ d₁ := by
    by_contra h0; have hsp : c d₁ ≠ 0 := Nat.find_spec hex_c
    rw [show d₁ = 0 by omega, hc0] at hsp; exact hsp rfl
  have hd₁_le : d₁ ≤ d + 1 :=
    Nat.find_min' hex_c (by rw [hc_gt (d + 1) (Nat.lt_succ_self d)]; omega)
  have hc_lt_d₁ : ∀ s, s < d₁ → c s = 0 := fun s hs ↦ by
    by_contra hne; exact (Nat.find_min hex_c hs) hne
  have hh_lt_d₁ : ∀ s, s < d₁ → h s = s + 1 := fun s hs ↦ by
    have := hc_lt_d₁ s hs; have := hhc s; omega
  have h2d₁ : 2 * d₁ ≤ d + 2 := by
    have hsym := hh_symm (d₁ - 1) (by omega)
    rw [hh_lt_d₁ (d₁ - 1) (by omega), show d₁ - 1 + 1 = d₁ by omega] at hsym
    have := hhc (d - (d₁ - 1)); omega
  let d₂ := d + 2 - d₁
  have hd₁d₂ : d₁ + d₂ = d + 2 := by omega
  have hd₁_le_d₂ : d₁ ≤ d₂ := by omega
  have hcd_tail : ∀ s, d₂ - 1 ≤ s → s ≤ d + 1 → c s = 2 * s - d := fun s hs1 hs2 ↦ by
    by_cases hsd : s ≤ d
    · have hsym := hh_symm s hsd; rw [hh_lt_d₁ (d - s) (by omega)] at hsym; have := hhc s; omega
    · rw [show s = d + 1 by omega, hc_gt (d + 1) (Nat.lt_succ_self d)]; omega
  have hcd₁_pos : 1 ≤ c d₁ := Nat.pos_of_ne_zero (Nat.find_spec hex_c)
  have hc_mid : ∀ s, d₁ ≤ s → s ≤ d₂ - 1 → c s = s - d₁ + 1 := by
    rcases eq_or_lt_of_le hd₁_le_d₂ with _ | h_lt
    · intro s hs1 hs2; exfalso; omega
    · exact binary_apolar_mid_finrank hhc hh_symm hc_lt_d₁ hcd₁_pos (fun s h1 h2 ↦ by
        obtain ⟨hU_le, hsum⟩ := binary_apolar_sup_spec hf h1 h2
        have hle := Submodule.finrank_mono hU_le
        change Module.finrank K ↥((LinearMap.ker (binaryCatalecticant hf s)).map (mulXHom 0 s) ⊔
          (LinearMap.ker (binaryCatalecticant hf s)).map (mulXHom 1 s)) ≤ c (s + 1) at hle
        change Module.finrank K ↥((LinearMap.ker (binaryCatalecticant hf s)).map (mulXHom 0 s) ⊔
          (LinearMap.ker (binaryCatalecticant hf s)).map (mulXHom 1 s)) + c (s - 1) =
            2 * c s at hsum
        omega) hd₁_pos hd₁d₂ h_lt
  have hcd₂ : c d₂ = d₂ - d₁ + 2 := by have := hcd_tail d₂ (by omega) (by omega); omega
  have hker_d₁_ne : LinearMap.ker (binaryCatalecticant hf d₁) ≠ ⊥ := fun hbot ↦ by
    have : c d₁ = 0 := by dsimp only [c]; rw [hbot, finrank_bot]
    omega
  obtain ⟨φ₁, hφ₁_mem, hφ₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_d₁_ne
  let ψ₁ : MvPolynomial (Fin 2) K := φ₁.1
  have hψ₁_hom : ψ₁.IsHomogeneous d₁ := (mem_homogeneousSubmodule d₁ φ₁.1).mp φ₁.2
  have hψ₁_ne : ψ₁ ≠ 0 := fun h0 ↦ hφ₁_ne (Subtype.ext h0)
  have hψ₁_apolar : ψ₁ ∈ apolarAnnihilator f := (mem_ker_catalecticant_iff hf d₁ φ₁).mp hφ₁_mem
  obtain ⟨ψ₂, hψ₂_hom, hψ₂_apolar, hbase_d₂⟩ :=
    binary_apolar_span_d2 hf hψ₁_hom hψ₁_ne hψ₁_apolar hd₁_le_d₂ hcd₂
  have hstep_d₂ :=
    binary_apolar_step_ge_d2 hf hc_lt_d₁ hc_mid hcd_tail hd₁_pos hd₁_le_d₂ hd₁d₂ hbase_d₂
  let mulΨ₁ := fun s (hs : d₁ ≤ s) ↦ mulRightHom ψ₁ hψ₁_hom (by omega : (s - d₁) + d₁ = s)
  have hker_eq_mulΨ₁ : ∀ s (hs1 : d₁ ≤ s), s < d₂ →
      LinearMap.ker (binaryCatalecticant hf s) = LinearMap.range (mulΨ₁ s hs1) := fun s hs1 hs2 ↦ by
    refine (Submodule.eq_of_le_of_finrank_eq (by
      rintro _ ⟨q, rfl⟩; rw [mem_ker_catalecticant_iff]; exact Ideal.mul_mem_left _ _ hψ₁_apolar)
      ?_).symm
    have hinj : Function.Injective (mulΨ₁ s hs1) := fun _ _ hab ↦
      Subtype.ext (mul_right_cancel₀ hψ₁_ne (congrArg Subtype.val hab))
    rw [(LinearEquiv.ofInjective _ hinj).finrank_eq.symm, hdimS (s - d₁)]
    exact (hc_mid s hs1 (by omega)).symm
  have hspan_eq : apolarAnnihilator f = Ideal.span ({ψ₁, ψ₂} : Set (MvPolynomial (Fin 2) K)) := by
    refine le_antisymm ?_
      (Ideal.span_le.mpr (by rintro x (rfl | rfl); exacts [hψ₁_apolar, hψ₂_apolar]))
    intro g hg; rw [← sum_homogeneousComponent g]; refine Ideal.sum_mem _ fun s _ ↦ ?_
    have hgs_hom := homogeneousComponent_isHomogeneous s g
    have hgs_mem := homogeneousComponent_mem_of_mem (isHomogeneous_apolarAnnihilator hf) hg s
    by_cases hsd₁ : s < d₁
    · have hker_bot : LinearMap.ker (binaryCatalecticant hf s) = ⊥ := by
        rw [← Submodule.finrank_eq_zero]; exact hc_lt_d₁ s hsd₁
      have hzero : (⟨homogeneousComponent s g, hgs_hom⟩ : homogeneousSubmodule (Fin 2) K s) = 0 :=
        (Submodule.mem_bot (R := K)).mp (hker_bot ▸ (mem_ker_catalecticant_iff hf s _).mpr hgs_mem)
      rw [show homogeneousComponent s g = 0 from congrArg Subtype.val hzero]; exact Ideal.zero_mem _
    · by_cases hsd₂ : s < d₂
      · have hmem : (⟨homogeneousComponent s g, hgs_hom⟩ : homogeneousSubmodule (Fin 2) K s) ∈
            LinearMap.ker (binaryCatalecticant hf s) :=
          (mem_ker_catalecticant_iff hf s _).mpr hgs_mem
        rw [hker_eq_mulΨ₁ s (by omega) hsd₂] at hmem; obtain ⟨q, hq⟩ := hmem
        have hq' : q.1 * ψ₁ = homogeneousComponent s g := congrArg Subtype.val hq
        rw [← hq']; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
      · exact hstep_d₂ s (by omega) ⟨homogeneousComponent s g, hgs_hom⟩
          ((mem_ker_catalecticant_iff hf s _).mpr hgs_mem)
  have hrel : IsRelPrime ψ₁ ψ₂ := isRelPrime_of_X_pow_mem_span_two (N := d + 1)
    (by rw [← hspan_eq, mem_apolarAnnihilator_iff]
        exact diffOp_eq_zero_of_lt (isHomogeneous_X_pow 0 _) hf (Nat.lt_succ_self d))
    (by rw [← hspan_eq, mem_apolarAnnihilator_iff]
        exact diffOp_eq_zero_of_lt (isHomogeneous_X_pow 1 _) hf (Nat.lt_succ_self d))
  refine ⟨d₁, d₂, ψ₁, ψ₂, hψ₁_hom, hψ₂_hom, hrel, hd₁_le_d₂, hd₁d₂, hspan_eq, fun _ ↦ ?_⟩
  exact binary_apolar_unique_deg_lt hf hψ₁_hom hψ₁_apolar hψ₁_ne hc_lt_d₁
    ((hc_mid d₁ le_rfl (by omega)).trans (by omega))

/-- **Structure Theorem of Binary Apolar Ideals**: for any homogeneous binary form `f` of degree
`d` over a characteristic-zero field `K`, `apolarAnnihilator f` is generated by two coprime
homogeneous forms `ψ₁` and `ψ₂` with `deg ψ₁ + deg ψ₂ = d + 2`, and if `deg ψ₁ < deg ψ₂` then
`ψ₁` is uniquely determined up to a nonzero scalar. -/
theorem apolarAnnihilator_eq_span_two [CharZero K] {f : MvPolynomial (Fin 2) K} {d : ℕ}
    (hf : f.IsHomogeneous d) :
    ∃ (d₁ d₂ : ℕ) (ψ₁ ψ₂ : MvPolynomial (Fin 2) K),
      ψ₁.IsHomogeneous d₁ ∧ ψ₂.IsHomogeneous d₂ ∧ IsRelPrime ψ₁ ψ₂ ∧ d₁ + d₂ = d + 2 ∧
      apolarAnnihilator f = Ideal.span {ψ₁, ψ₂} ∧
      (d₁ < d₂ → ∀ d₁' d₂' ψ₁' ψ₂', ψ₁'.IsHomogeneous d₁' → ψ₂'.IsHomogeneous d₂' →
        IsRelPrime ψ₁' ψ₂' → d₁' + d₂' = d + 2 → apolarAnnihilator f = Ideal.span {ψ₁', ψ₂'} →
        d₁' < d₂' → ∃ c : K, c ≠ 0 ∧ ψ₁' = C c * ψ₁) :=
  let ⟨d₁, d₂, ψ₁, ψ₂, hψ₁, hψ₂, hrel, _, hsum, hspan, huniq⟩ :=
    apolarAnnihilator_eq_span_two_le hf
  ⟨d₁, d₂, ψ₁, ψ₂, hψ₁, hψ₂, hrel, hsum, hspan, huniq⟩

end StructureTheorem

/-! ### 4. Generalized Apolarity Lemma -/

section GeneralizedApolarity
variable {K : Type*} [Field K]

private lemma diffOp_linearForm_pow_dualBinaryForm_pow (v w : Fin 2 → K) (m j k : ℕ) :
    diffOp (linearForm v ^ m) (dualBinaryForm v ^ j * dualBinaryForm w ^ k) =
      if m ≤ k then C ((k.descFactorial m : ℕ) : K) * C ((v 0 * w 1 - v 1 * w 0) ^ m) *
        dualBinaryForm v ^ j * dualBinaryForm w ^ (k - m) else 0 := by
  have hact1 : ∀ q : MvPolynomial (Fin 2) K,
      diffOp (linearForm v) q = C (v 0) * pderiv 0 q + C (v 1) * pderiv 1 q := fun q ↦ by
    rw [linearForm_def, Fin.sum_univ_two, map_add, map_mul, map_mul, LinearMap.add_apply,
      mul_apply_eq_comp, mul_apply_eq_comp, diffOp_C, diffOp_X, diffOp_X]; simp [smul_eq_C_mul]
  have hleib : ∀ a b, diffOp (linearForm v) (a * b) =
      diffOp (linearForm v) a * b + a * diffOp (linearForm v) b := fun a b ↦ by
    rw [hact1, hact1, hact1, Derivation.leibniz, Derivation.leibniz]; ring
  have hkill : diffOp (linearForm v) (dualBinaryForm v) = 0 := by
    rw [hact1, dualBinaryForm_def]; simp; ring
  have hkill_pow : diffOp (linearForm v) (dualBinaryForm v ^ j) = 0 := by
    induction j with
    | zero => simp [hact1]
    | succ j ih => rw [pow_succ, hleib, ih, hkill, mul_zero, zero_mul, add_zero]
  have hcomm : ∀ (p : MvPolynomial (Fin 2) K) (t : ℕ),
      diffOp (linearForm v ^ t) (dualBinaryForm v ^ j * p) =
        dualBinaryForm v ^ j * diffOp (linearForm v ^ t) p := fun p t ↦ by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ', diffOp_mul, mul_apply_eq_comp, mul_apply_eq_comp, ih,
        hleib, hkill_pow, zero_mul, zero_add]
  rw [hcomm (dualBinaryForm w ^ k) m, dualBinaryForm_eq_linearForm w]
  have hhom : (linearForm v ^ m).IsHomogeneous m := by
    simpa only [one_mul] using (isHomogeneous_linearForm v).pow m
  split_ifs with hmk
  · rw [diffOp_linearForm_pow ![w 1, -w 0] hhom hmk, map_pow, eval_linearForm, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show v 0 * w 1 + v 1 * -w 0 = v 0 * w 1 - v 1 * w 0 by ring,
      ← dualBinaryForm_eq_linearForm w]; ring
  · have hpow_hom : (linearForm ![w 1, -w 0] ^ k).IsHomogeneous k := by
      simpa only [one_mul] using (isHomogeneous_linearForm _).pow k
    rw [diffOp_eq_zero_of_lt hhom hpow_hom (by omega), mul_zero]

private lemma dualBinaryForm_pow_dvd_of_diffOp_linearForm_pow_eq_zero [CharZero K]
    {v : Fin 2 → K} (hv : v ≠ 0) {d s : ℕ} (hsd : s ≤ d) {φ : MvPolynomial (Fin 2) K}
    (hφ : φ.IsHomogeneous d) (hkill : diffOp (linearForm v ^ (d - s + 1)) φ = 0) :
    dualBinaryForm v ^ s ∣ φ := by
  rcases eq_or_ne s 0 with rfl | hs0; · simp
  obtain ⟨w, hvw⟩ := exists_areNonProportional hv; let e := dualLinearSubstEquiv hvw
  have heC : ∀ a : K, e (C a) = C a := fun a ↦ by rw [← algebraMap_eq, AlgEquiv.commutes]
  have heC' : ∀ a : K, e.symm (C a) = C a := fun a ↦ by rw [← algebraMap_eq, AlgEquiv.commutes]
  have hX0 : e (X 0) = dualBinaryForm v := dualLinearSubstEquiv_X_zero hvw
  have hX1 : e (X 1) = dualBinaryForm w := dualLinearSubstEquiv_X_one hvw
  have hψ_hom : (e.symm φ).IsHomogeneous d := by
    change (linearSubst _ φ).IsHomogeneous d; exact hφ.linearSubst _
  let c := binaryMonomialEquiv K d ⟨e.symm φ, hψ_hom⟩
  have hφ_exp : φ = ∑ j : Fin (d + 1),
      C (c j) * dualBinaryForm v ^ (d - j.1) * dualBinaryForm w ^ j.1 := by
    rw [show φ = e (e.symm φ) from (e.apply_symm_apply φ).symm]
    conv_lhs => rw [eq_sum_binaryMonomialEquiv hψ_hom]
    simp only [map_sum, map_mul, map_pow, heC, hX0, hX1]; rfl
  let m := d - s + 1
  have hsum_kill : ∑ j : Fin (d + 1) with m ≤ j.1,
      C (c j * (j.1.descFactorial m : K) * (v 0 * w 1 - v 1 * w 0) ^ m) *
        dualBinaryForm v ^ (d - j.1) * dualBinaryForm w ^ (j.1 - m) = 0 := by
    have hk : ∑ j : Fin (d + 1), diffOp (linearForm v ^ m)
        (C (c j) * dualBinaryForm v ^ (d - j.1) * dualBinaryForm w ^ j.1) = 0 := by
      rw [← map_sum, ← hφ_exp]; exact hkill
    have hterm : ∀ j : Fin (d + 1), diffOp (linearForm v ^ m)
        (C (c j) * dualBinaryForm v ^ (d - j.1) * dualBinaryForm w ^ j.1) =
        if m ≤ j.1 then C (c j * (j.1.descFactorial m : K) * (v 0 * w 1 - v 1 * w 0) ^ m) *
          dualBinaryForm v ^ (d - j.1) * dualBinaryForm w ^ (j.1 - m) else 0 := fun j ↦ by
      rw [mul_assoc, ← smul_eq_C_mul, map_smul, diffOp_linearForm_pow_dualBinaryForm_pow]
      split_ifs with hmj
      · simp only [smul_eq_C_mul, map_mul]; ring
      · rw [smul_zero]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_filter] at hk; exact hk
  have hpull := congrArg e.symm hsum_kill
  rw [map_zero, map_sum] at hpull
  simp only [map_mul, map_pow, heC', show e.symm (dualBinaryForm v) = X 0 by
    rw [← hX0, e.symm_apply_apply], show e.symm (dualBinaryForm w) = X 1 by
    rw [← hX1, e.symm_apply_apply]] at hpull
  have hpull' : ∑ x : Fin (d + 1) with m ≤ x.1,
      C (c x * (x.1.descFactorial m : K) * (v 0 * w 1 - v 1 * w 0) ^ m) *
        (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (d - x.1) * X 1 ^ (x.1 - m) = 0 := by
    simpa only [← map_pow, ← map_mul] using hpull
  have hcj_zero : ∀ j : Fin (d + 1), m ≤ j.1 → c j = 0 := fun j hmj ↦ by
    let α : Fin 2 →₀ ℕ := Finsupp.single 0 (d - j.1) + Finsupp.single 1 (j.1 - m)
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff α) hpull'
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_sum] at hcoeff
    simp only [C_mul_X_pow_mul_X_pow, coeff_monomial] at hcoeff
    rw [Finset.sum_eq_single j] at hcoeff
    · rw [ite_eq_left rfl] at hcoeff
      have hdesc : (j.1.descFactorial m : K) ≠ 0 := by
        rw [Nat.cast_ne_zero, Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hcoeff).resolve_right
        (pow_ne_zero m hvw))).resolve_right hdesc
    · exact fun l hl hlj ↦ ite_eq_right fun heq ↦ hlj (Fin.ext (by
        have h1 := DFunLike.congr_fun heq 1
        simp only [α, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add] at h1
        have := (Finset.mem_filter.mp hl).2; omega))
    · exact fun hjmem ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmj⟩) hjmem
  rw [hφ_exp]; refine Finset.dvd_sum fun j _ ↦ ?_
  by_cases hmj : m ≤ j.1
  · rw [hcj_zero j hmj, map_zero, zero_mul, zero_mul]; exact dvd_zero _
  · rw [← Nat.sub_add_cancel (show s ≤ d - j.1 by omega), pow_add]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _

/-- **Generalized Apolarity Lemma**: for a degree-`d` binary form `f` over a characteristic-zero
field `K`, pairwise non-proportional nonzero vectors `v : Fin m → (Fin 2 → K)`, and exponents
`s : Fin m → ℕ` with `1 ≤ s k` and `∑ k, s k ≤ d`, `(∏ k, dualBinaryForm (v k) ^ s k) ∈
apolarAnnihilator f` iff `f = ∑ k, g k * linearForm (v k) ^ (d - s k + 1)` with each `g k`
homogeneous of degree `s k - 1`. -/
theorem mem_apolarAnnihilator_prod_dualBinaryForm_pow_iff [CharZero K] {f : MvPolynomial (Fin 2) K}
    {d : ℕ} (hf : f.IsHomogeneous d) {m : ℕ} (v : Fin m → (Fin 2 → K)) (hv0 : ∀ k, v k ≠ 0)
    (hv : Pairwise (AreNonProportional on v)) (s : Fin m → ℕ) (hs1 : ∀ k, 1 ≤ s k)
    (hsd : ∑ k : Fin m, s k ≤ d) :
    (∏ k : Fin m, dualBinaryForm (v k) ^ s k) ∈ apolarAnnihilator f ↔
      ∃ g : Fin m → MvPolynomial (Fin 2) K, (∀ k, (g k).IsHomogeneous (s k - 1)) ∧
        f = ∑ k : Fin m, g k * linearForm (v k) ^ (d - s k + 1) := by
  classical
  constructor
  · intro hΦ
    let W : Submodule K (homogeneousSubmodule (Fin 2) K d) := Submodule.span K
      { p : homogeneousSubmodule (Fin 2) K d | ∃ (k : Fin m) (g : MvPolynomial (Fin 2) K),
        g.IsHomogeneous (s k - 1) ∧ p.1 = g * linearForm (v k) ^ (d - s k + 1) }
    have hFmem : (⟨f, hf⟩ : homogeneousSubmodule (Fin 2) K d) ∈ W := by
      refine mem_of_forall_diffOp_eq_zero W ⟨f, hf⟩ fun φ hφ hW ↦ ?_
      have hφ_hom : φ.IsHomogeneous d := (mem_homogeneousSubmodule d φ).mp hφ
      have hdvd_k : ∀ k : Fin m, dualBinaryForm (v k) ^ s k ∣ φ := fun k ↦ by
        have hsk1 := hs1 k
        have hsk_le : s k ≤ d :=
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)).trans hsd
        refine dualBinaryForm_pow_dvd_of_diffOp_linearForm_pow_eq_zero (hv0 k) hsk_le hφ_hom ?_
        refine eq_zero_of_forall_fischerBilin_eq_zero (isHomogeneous_diffOp (by
          simpa only [one_mul] using (isHomogeneous_linearForm (v k)).pow (d - s k + 1))
          hφ_hom (by omega)) fun g hg ↦ ?_
        have hg' : g.IsHomogeneous (s k - 1) := by
          simpa only [show d - (d - s k + 1) = s k - 1 by omega] using hg
        have hp_hom : (g * linearForm (v k) ^ (d - s k + 1)).IsHomogeneous d := by
          have h := hg'.mul (by simpa only [one_mul] using
            (isHomogeneous_linearForm (v k)).pow (d - s k + 1))
          rwa [show s k - 1 + (d - s k + 1) = d by omega] at h
        have h0 := hW ⟨_, hp_hom⟩ (Submodule.subset_span ⟨k, g, hg', rfl⟩)
        rw [diffOp_eq_C_fischerBilin hφ_hom hp_hom, C_eq_zero, fischerBilin_comm] at h0
        rwa [show fischerBilin (Fin 2) K (g * linearForm (v k) ^ (d - s k + 1)) φ =
            fischerBilin (Fin 2) K g (diffOp (linearForm (v k) ^ (d - s k + 1)) φ) by
          rw [← constantCoeff_diffOp_eq_fischerBilin, ← constantCoeff_diffOp_eq_fischerBilin]
          change constantCoeff (diffOp (g * linearForm (v k) ^ (d - s k + 1)) φ) = _
          rw [diffOp_mul, mul_apply_eq_comp]] at h0
      obtain ⟨q, rfl⟩ := Fintype.prod_dvd_of_isRelPrime
        (fun _ _ hij ↦ (isRelPrime_dualBinaryForm (hv hij)).pow) hdvd_k
      rw [mul_comm, diffOp_mul, mul_apply_eq_comp, mem_apolarAnnihilator_iff.mp hΦ, map_zero]
    let mapTerm : ∀ k : Fin m,
        homogeneousSubmodule (Fin 2) K (s k - 1) →ₗ[K] homogeneousSubmodule (Fin 2) K d :=
      fun k ↦ mulRightHom (linearForm (v k) ^ (d - s k + 1))
        (by simpa only [one_mul] using (isHomogeneous_linearForm (v k)).pow (d - s k + 1))
        (by have := hs1 k; have := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ k)).trans hsd; omega)
    have hW_sub : W ≤ ⨆ k : Fin m, LinearMap.range (mapTerm k) := by
      rw [Submodule.span_le]; rintro p ⟨k, g, hg, hp⟩
      exact Submodule.mem_iSup_of_mem k ⟨⟨g, (mem_homogeneousSubmodule _ g).mpr hg⟩,
        Subtype.ext hp.symm⟩
    obtain ⟨μ, hμ_mem, hμ_sum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp (hW_sub hFmem)
    choose g hg using fun k ↦ LinearMap.mem_range.mp (hμ_mem k)
    refine ⟨fun k ↦ (g k).1, fun k ↦ (mem_homogeneousSubmodule _ _).mp (g k).2, ?_⟩
    have hsum_val := congrArg Subtype.val hμ_sum
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Submodule.coe_sum] at hsum_val
    exact hsum_val.symm.trans (Finset.sum_congr rfl fun k _ ↦ (congrArg Subtype.val (hg k)).symm)
  · rintro ⟨g, hg, rfl⟩; rw [mem_apolarAnnihilator_iff, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hprod_eq : (∏ j : Fin m, dualBinaryForm (v j) ^ s j) =
        (∏ j ∈ Finset.univ.erase k, dualBinaryForm (v j) ^ s j) * dualBinaryForm (v k) ^ s k :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ dualBinaryForm (v j) ^ s j)
        (Finset.mem_univ k)).symm.trans (mul_comm _ _)
    rw [hprod_eq, diffOp_mul, mul_apply_eq_comp, diffOp_dualBinaryForm_pow_mul_linearForm_pow_self]
    have hpow_hom : (dualBinaryForm (v k) ^ s k).IsHomogeneous (s k) := by
      simpa only [one_mul] using (isHomogeneous_dualBinaryForm (v k)).pow (s k)
    rw [diffOp_eq_zero_of_lt hpow_hom (hg k) (by have := hs1 k; omega), zero_mul, map_zero]

end GeneralizedApolarity

end MvPolynomial
