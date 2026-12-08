module
public import PaperLib.Probability.RandomMatrixUniversality.QuadFormBounds
public import PaperLib.Probability.RandomMatrixUniversality.SelfConsistentResolvent
public import PaperLib.Probability.RandomMatrixUniversality.StochasticDomination
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.Resolvent.LeaveOneOut
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
import TauCeti.Probability.Distributions.Semicircle.ResolventTransform
/-! # Semicircle Stieltjes Estimates, Conditional Schur Concentration, and Weak Local Law
Under standard Lean axioms, deterministic semicircle Stieltjes estimates, leave-one-out Schur
decomposition and
Fubini conditional row concentration, Döblin minorization stability, vertical continuity bootstrap,
and the uniform weak local semicircle law for bounded real symmetric asymptotic Wigner matrices.
-/
public section
noncomputable section
open Complex MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal
namespace ProbabilityTheory
/-! ### Deterministic semicircle Stieltjes transform estimates -/
section SemicircleStieltjes
/-- Natural fluctuation scale `Ψ(N, z) = √(Im m_sc(z) / (N * Im z)) + (N * Im z)⁻¹`. -/
def psiScale (N : ℕ) (z : ℂ) : ℝ :=
  Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) + ((N : ℝ) * z.im)⁻¹
/-- Definitional expansion of `ProbabilityTheory.psiScale`. -/
theorem psiScale_def (N : ℕ) (z : ℂ) : psiScale N z =
    Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) +
      ((N : ℝ) * z.im)⁻¹ := (rfl)
/-- `psiScale N z` is nonnegative for `0 ≤ z.im`. -/
theorem psiScale_nonneg {N : ℕ} {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ psiScale N z := by
  rw [psiScale_def]; positivity
/-- `psiScale N z` is strictly positive for `0 < N` and `0 < z.im`. -/
theorem psiScale_pos {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : 0 < z.im) : 0 < psiScale N z := by
  rw [psiScale_def]
  exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _)
    (inv_pos.mpr (mul_pos (Nat.cast_pos.mpr hN) hz))
/-- `psiScale 0 z = 0`. -/
@[simp] theorem psiScale_zero (z : ℂ) : psiScale 0 z = 0 := by rw [psiScale_def]; simp
/-- Exact quadratic equation `m_sc(z)² + z * m_sc(z) + 1 = 0` for `0 < z.im`. -/
theorem resolventTransform_semicircleReal_sq_add_mul_add_one {z : ℂ} (hz : 0 < z.im) :
    resolventTransform (semicircleReal 0 1) z ^ 2 +
      z * resolventTransform (semicircleReal 0 1) z + 1 = 0 := by
  have h := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
  rw [semicircleResidual_def] at h
  simpa only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero, sq] using h
/-- Exact self-consistent fixed-point identity `m_sc(z) = -(z + m_sc(z))⁻¹` for `0 < z.im`. -/
theorem resolventTransform_semicircleReal_eq_neg_inv_add {z : ℂ} (hz : 0 < z.im) :
    resolventTransform (semicircleReal 0 1) z =
      -(z + resolventTransform (semicircleReal 0 1) z)⁻¹ := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hq : m * (z + m) = -1 := by
    linear_combination resolventTransform_semicircleReal_sq_add_mul_add_one hz
  have hzm : z + m ≠ 0 := right_ne_zero_of_mul (by rw [hq]; norm_num)
  exact mul_right_cancel₀ hzm (by rw [hq, neg_mul, inv_mul_cancel₀ hzm])
/-- Strict positivity of `Im m_sc(z)` in the upper half-plane. -/
theorem im_resolventTransform_semicircleReal_pos {z : ℂ} (hz : 0 < z.im) :
    0 < (resolventTransform (semicircleReal 0 1) z).im :=
  im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
/-- Strict unit-disc bound `‖m_sc(z)‖ < 1` in the upper half-plane. -/
theorem tw_norm_resTrans_sc_lt_one₁ {z : ℂ} (hz : 0 < z.im) :
    ‖resolventTransform (semicircleReal 0 1) z‖ < 1 := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_im : 0 < m.im := im_resolventTransform_semicircleReal_pos hz
  have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero hz
  have hsum : m + m⁻¹ = -z := mul_left_cancel₀ hm_ne (by
    rw [mul_add, mul_inv_cancel₀ hm_ne]
    linear_combination resolventTransform_semicircleReal_sq_add_mul_add_one hz)
  have him := congr_arg Complex.im hsum; simp only [add_im, inv_im, neg_im] at him
  have hns : 0 < Complex.normSq m := Complex.normSq_pos.mpr hm_ne
  have hlt : Complex.normSq m < 1 := (one_lt_inv₀ hns).mp (by
    nlinarith [show m.im * (1 - (Complex.normSq m)⁻¹) = m.im + -m.im / Complex.normSq m by
      rw [div_eq_mul_inv]; ring])
  rw [Complex.normSq_eq_norm_sq] at hlt; nlinarith [norm_nonneg m]
/-- Upper bound `‖m_sc(z)‖⁻¹ ≤ E₀ + η_top + 2` for `|z.re| ≤ E₀` and `0 < z.im ≤ η_top`. -/
theorem norm_resolventTransform_semicircleReal_inv_le {E₀ η_top : ℝ} {z : ℂ} (hre : |z.re| ≤ E₀)
    (hz : 0 < z.im) (him : z.im ≤ η_top) :
    ‖resolventTransform (semicircleReal 0 1) z‖⁻¹ ≤ E₀ + η_top + 2 := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero hz
  have h1 : 1 = ‖m‖ * ‖m + z‖ := by
    have : m * (m + z) = -1 := by
      linear_combination resolventTransform_semicircleReal_sq_add_mul_add_one hz
    simpa [norm_mul] using (congr_arg norm this).symm
  have hmz : ‖m + z‖ ≤ E₀ + η_top + 2 := by
    have hz_le : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos hz] at hz_le
    exact (norm_add_le m z).trans (by linarith [tw_norm_resTrans_sc_lt_one₁ hz])
  rw [inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hm_ne), mul_comm]
  exact h1.le.trans (mul_le_mul_of_nonneg_left hmz (norm_nonneg m))
/-- Uniform lower bound `((E₀ + η_top + 2) * √N)⁻¹ ≤ psiScale N z` for `0 < N`, `|z.re| ≤ E₀`,
`0 < z.im ≤ η_top`. -/
theorem inv_sqrt_le_mul_psiScale {N : ℕ} (hN : 0 < N) {E₀ η_top : ℝ} (hE₀ : 0 ≤ E₀) {z : ℂ}
    (hre : |z.re| ≤ E₀) (hz : 0 < z.im) (him : z.im ≤ η_top) :
    (Real.sqrt (N : ℝ))⁻¹ ≤ (E₀ + η_top + 2) * psiScale N z := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_im : 0 < m.im := im_resolventTransform_semicircleReal_pos hz
  have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero hz
  have hm_lo : (E₀ + η_top + 2)⁻¹ ≤ ‖m‖ := inv_le_of_inv_le₀ (norm_pos_iff.mpr hm_ne)
    (norm_resolventTransform_semicircleReal_inv_le hre hz him)
  have him_eq : m.im - m.im / ‖m‖ ^ 2 = -z.im := by
    have h := congr_arg Complex.im (mul_left_cancel₀ hm_ne (by
      rw [mul_add, mul_inv_cancel₀ hm_ne]
      linear_combination resolventTransform_semicircleReal_sq_add_mul_add_one hz) : m + m⁻¹ = -z)
    simp only [add_im, inv_im, neg_im, Complex.normSq_eq_norm_sq] at h
    linarith [show m.im - m.im / ‖m‖ ^ 2 = m.im + -m.im / ‖m‖ ^ 2 by ring]
  have hratio : ‖m‖ ^ 2 ≤ m.im / z.im := by
    rw [le_div_iff₀ hz]
    have hns_pos : 0 < ‖m‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hm_ne)
    have := congr_arg (· * ‖m‖ ^ 2) him_eq; field_simp [hns_pos.ne'] at this
    nlinarith [sq_nonneg ‖m‖, mul_nonneg hm_im.le (sq_nonneg ‖m‖)]
  have hη : 0 ≤ η_top := hz.le.trans him
  have hsqrt := Real.sqrt_le_sqrt (show ((E₀ + η_top + 2) ^ 2 * (N : ℝ))⁻¹ ≤
      m.im / ((N : ℝ) * z.im) by
    rw [mul_inv, ← inv_pow, ← div_eq_mul_inv, mul_comm (N : ℝ), ← div_div]
    exact div_le_div_of_nonneg_right
      ((pow_le_pow_left₀ (by positivity) hm_lo 2).trans hratio) (Nat.cast_pos.mpr hN).le)
  rw [Real.sqrt_inv, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith), mul_inv] at hsqrt
  rw [psiScale_def]
  have h1 : (Real.sqrt (N : ℝ))⁻¹ ≤ (E₀ + η_top + 2) * Real.sqrt (m.im / ((N : ℝ) * z.im)) := by
    simpa [← mul_assoc, mul_inv_cancel₀ (by linarith : E₀ + η_top + 2 ≠ 0)] using
      mul_le_mul_of_nonneg_left hsqrt (by linarith : 0 ≤ E₀ + η_top + 2)
  nlinarith [inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hz.le)]
/-- Vertical monotonicity: `η ↦ ‖semicircleStabilityDenom 0 1 (E + i η)‖` is nondecreasing. -/
theorem tw_norm_scStabDen_mono_im₁ (E : ℝ) {η₁ η₂ : ℝ} (hη₂ : 0 < η₂) (hη : η₂ ≤ η₁) :
    ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η₂ : ℂ) * I)‖ ≤
      ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η₁ : ℂ) * I)‖ := by
  have hz₂ : 0 < ((E : ℂ) + (η₂ : ℂ) * I).im := by simp [hη₂]
  have hz₁ : 0 < ((E : ℂ) + (η₁ : ℂ) * I).im := by simp [hη₂.trans_le hη]
  rw [norm_semicircleStabilityDenom hz₂, norm_semicircleStabilityDenom hz₁]
  simp only [ofReal_zero, sub_zero, NNReal.coe_one, ofReal_one, mul_one]
  refine Real.sqrt_le_sqrt ?_
  have hsq (y : ℝ) : ‖((E : ℂ) + (y : ℂ) * I) ^ 2 - 4‖ ^ 2 =
      ((E - 2) ^ 2 + y ^ 2) * ((E + 2) ^ 2 + y ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [sq, mul_re, mul_im, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im,
      re_ofNat, im_ofNat]; ring
  have hle : ‖((E : ℂ) + (η₂ : ℂ) * I) ^ 2 - 4‖ ^ 2 ≤ ‖((E : ℂ) + (η₁ : ℂ) * I) ^ 2 - 4‖ ^ 2 := by
    rw [hsq η₂, hsq η₁]
    exact mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
  nlinarith [norm_nonneg (((E : ℂ) + (η₂ : ℂ) * I) ^ 2 - 4),
    norm_nonneg (((E : ℂ) + (η₁ : ℂ) * I) ^ 2 - 4)]
/-- Lipschitz bound `‖m_sc z₁ - m_sc z₂‖ ≤ ‖z₁ - z₂‖ / (z₁.im * z₂.im)` for `0 < z₁.im, z₂.im`. -/
theorem tw_norm_resTrans_sc_sub_le₁ {z₁ z₂ : ℂ} (hz₁ : 0 < z₁.im)
    (hz₂ : 0 < z₂.im) : ‖resolventTransform (semicircleReal 0 1) z₁ -
      resolventTransform (semicircleReal 0 1) z₂‖ ≤ ‖z₁ - z₂‖ / (z₁.im * z₂.im) := by
  simpa [probReal_univ, abs_of_pos hz₁, abs_of_pos hz₂] using
    norm_resolventTransform_sub_le (μ := semicircleReal 0 1) hz₁.ne' hz₂.ne'
end SemicircleStieltjes
/-! ### General-variance Schur decomposition and conditional row concentration -/
section SchurAndRowConcentration
private lemma sum_ne_eq_sum_erase {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (i : α) (f : α → M) : ∑ k : {a // a ≠ i}, f k.1 = ∑ k ∈ Finset.univ.erase i, f k :=
  Finset.sum_nbij (fun k : {a // a ≠ i} ↦ k.1)
    (fun k _ ↦ Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
/-- Local Schur fluctuation `Z_i(z)` for a general variance profile `S`:
`(G i i)⁻¹ = -z - ∑ k, S i k * G k k + goeWignerSchurError A S z i`. -/
def goeWignerSchurError {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (S : Matrix (Fin N) (Fin N) ℝ)
    (z : ℂ) (i : Fin N) : ℂ :=
  let G := (A - z • 1)⁻¹
  let Gi := ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹
  A i i + (S i i : ℂ) * G i i -
    (∑ k : {a // a ≠ i}, (S i k.1 : ℂ) * (Gi k k - G k.1 k.1)) -
    (∑ k : {a // a ≠ i}, (star (A k.1 i) * A k.1 i - (S i k.1 : ℂ)) * Gi k k) -
    offDiagQuadForm Gi (fun k (_ : Unit) ↦ A k.1 i) ()
/-- Definitional expansion of `ProbabilityTheory.goeWignerSchurError`. -/
theorem goeWignerSchurError_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (S : Matrix (Fin N) (Fin N) ℝ)
    (z : ℂ) (i : Fin N) :
    goeWignerSchurError A S z i =
      A i i + (S i i : ℂ) * (A - z • 1)⁻¹ i i -
        (∑ k : {a // a ≠ i}, (S i k.1 : ℂ) *
          (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ k k -
            (A - z • 1)⁻¹ k.1 k.1)) -
        (∑ k : {a // a ≠ i}, (star (A k.1 i) * A k.1 i - (S i k.1 : ℂ)) *
          ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ k k) -
        offDiagQuadForm ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹
          (fun k (_ : Unit) ↦ A k.1 i) () := (rfl)
/-- Exact Schur decomposition with general variance profile `S`: `((A - z • 1)⁻¹ i i)⁻¹ =
  -z - ∑ k, (S i k : ℂ) * (A - z • 1)⁻¹ k k + goeWignerSchurError A S z i`. -/
theorem inv_self_eq_neg_sub_sum_variance_add_goeWignerSchurError {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (S : Matrix (Fin N) (Fin N) ℝ)
    {z : ℂ} (hz : z.im ≠ 0) (i : Fin N) :
    ((A - z • 1)⁻¹ i i)⁻¹ =
      -z - ∑ k : Fin N, (S i k : ℂ) * (A - z • 1)⁻¹ k k + goeWignerSchurError A S z i := by
  set G := (A - z • 1)⁻¹
  set Gi := ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹
  have hloo := hA.inv_inv_sub_smul_one_apply_self hz i
  have hquad : star (fun a : {a // a ≠ i} ↦ A a.1 i) ⬝ᵥ (Gi *ᵥ fun a : {a // a ≠ i} ↦ A a.1 i) =
      (∑ k : {a // a ≠ i}, star (A k.1 i) * Gi k k * A k.1 i) +
        offDiagQuadForm Gi (fun k (_ : Unit) ↦ A k.1 i) () := by
    rw [← randomQuadForm_eq_sum_diag_add_offDiagQuadForm Gi (fun k (_ : Unit) ↦ A k.1 i) (),
      randomQuadForm_def]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
  have hsplit_sum : ∑ k : Fin N, (S i k : ℂ) * G k k =
      (S i i : ℂ) * G i i + ∑ k : {a // a ≠ i}, (S i k.1 : ℂ) * G k.1 k.1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      sum_ne_eq_sum_erase i fun k ↦ (S i k : ℂ) * G k k]
  have hcomb : ∑ k : {a // a ≠ i}, star (A k.1 i) * Gi k k * A k.1 i =
      (∑ k : {a // a ≠ i}, (S i k.1 : ℂ) * G k.1 k.1) +
        (∑ k : {a // a ≠ i}, (S i k.1 : ℂ) * (Gi k k - G k.1 k.1)) +
        (∑ k : {a // a ≠ i}, (star (A k.1 i) * A k.1 i - (S i k.1 : ℂ)) * Gi k k) := by
    simp_rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change (G i i)⁻¹ = A i i - z -
    (star fun a : {a // a ≠ i} ↦ A a.1 i) ⬝ᵥ (Gi *ᵥ fun a : {a // a ≠ i} ↦ A a.1 i) at hloo
  rw [goeWignerSchurError_def]; change (G i i)⁻¹ = -z - (∑ k, (S i k : ℂ) * G k k) + _
  rw [hsplit_sum, hloo, hquad, hcomb]; ring
/-- Unconditional deterministic Ward bound on the Schur minor-difference term:
if `0 ≤ S i k ≤ c₂ / N` for `k ≠ i` and `0 < z.im`, then
`‖∑ k : {a // a ≠ i}, (S i k : ℂ) * (Gi k k - G k k)‖ ≤ c₂ / (N * z.im)`. -/
theorem norm_sum_variance_minor_sub_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (S : Matrix (Fin N) (Fin N) ℝ) {c₂ : ℝ} (hc₂ : 0 ≤ c₂) (i : Fin N)
    (hS_nn : ∀ k : Fin N, k ≠ i → 0 ≤ S i k) (hS_le : ∀ k : Fin N, k ≠ i → S i k ≤ c₂ / N)
    {z : ℂ} (hz : 0 < z.im) :
    ‖∑ k : {a // a ≠ i}, (S i k.1 : ℂ) *
        (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ k k -
          (A - z • 1)⁻¹ k.1 k.1)‖ ≤ c₂ / ((N : ℝ) * z.im) := by
  set G := (A - z • 1)⁻¹
  have hGii_pos : 0 < ‖G i i‖ := norm_pos_iff.mpr (hA.inv_sub_smul_one_apply_self_ne_zero hz.ne' i)
  have hterm (k : {a // a ≠ i}) :
      ‖(S i k.1 : ℂ) * (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ k k -
        G k.1 k.1)‖ ≤ (c₂ / (N : ℝ)) * (‖G k.1 i‖ * ‖G i k.1‖ / ‖G i i‖) := by
    rw [show ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ k k -
        G k.1 k.1 = -(G k.1 i * G i k.1 / G i i) by
          linear_combination -(hA.inv_sub_smul_one_sub_minor_apply_eq hz.ne' i k k),
      norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hS_nn k.1 k.2), norm_div,
      norm_mul]
    exact mul_le_mul_of_nonneg_right (hS_le k.1 k.2) (by positivity)
  have hsum_cs : ∑ k : {a // a ≠ i}, ‖G k.1 i‖ * ‖G i k.1‖ ≤ (G i i).im / z.im := by
    have hcol : ∑ k : {a // a ≠ i}, ‖G k.1 i‖ ^ 2 ≤ (G i i).im / z.im := by
      rw [sum_ne_eq_sum_erase i fun k ↦ ‖G k i‖ ^ 2]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
        sq_nonneg _).trans_eq (hA.sum_norm_inv_sub_smul_one_apply_col_sq hz.ne' i)
    have hrow : ∑ k : {a // a ≠ i}, ‖G i k.1‖ ^ 2 ≤ (G i i).im / z.im := by
      rw [sum_ne_eq_sum_erase i fun k ↦ ‖G i k‖ ^ 2]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
        sq_nonneg _).trans_eq (by
          simpa only [RCLike.im_eq_complex_im] using hA.sum_norm_inv_sub_smul_one_apply_sq hz.ne' i)
    have him_nn : 0 ≤ (G i i).im / z.im :=
      div_nonneg (hA.im_inv_sub_smul_one_apply_self_pos hz i).le hz.le
    have hsq_le : (∑ k : {a // a ≠ i}, ‖G k.1 i‖ * ‖G i k.1‖) ^ 2 ≤ ((G i i).im / z.im) ^ 2 :=
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset {a // a ≠ i})
        (fun k ↦ ‖G k.1 i‖) (fun k ↦ ‖G i k.1‖)).trans
        (by rw [sq]; exact mul_le_mul hcol hrow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) him_nn)
    nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset {a // a ≠ i})) fun k _ ↦
      mul_nonneg (norm_nonneg (G k.1 i)) (norm_nonneg (G i k.1))]
  have him_le : (G i i).im / z.im / ‖G i i‖ ≤ z.im⁻¹ := by
    rw [div_div, div_le_iff₀ (mul_pos hz hGii_pos)]
    simpa [inv_mul_cancel_left₀ hz.ne'] using
      (le_abs_self (G i i).im).trans (Complex.abs_im_le_norm _)
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hterm k)).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_div, show c₂ / ((N : ℝ) * z.im) = (c₂ / (N : ℝ)) * z.im⁻¹ by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]]
  exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hsum_cs hGii_pos.le).trans him_le)
    (by positivity)
/-- **Fubini disintegration for independent random variables:** if `Y` and `X` are independent,
measurable, and `∀ y, Q y → P.real {ω | (y, X ω) ∈ E} ≤ p`, then
`P.real {ω | Q (Y ω) ∧ (Y ω, X ω) ∈ E} ≤ p`. -/
theorem measureReal_indepFun_and_le_of_forall {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → α} {X : Ω → β} (hind : IndepFun Y X P) (hY : Measurable Y) (hX : Measurable X)
    {E : Set (α × β)} (hE : MeasurableSet E) {Q : α → Prop} (hQ : MeasurableSet {y | Q y})
    {p : ℝ} (hp : 0 ≤ p) (hbound : ∀ y, Q y → P.real {ω | (y, X ω) ∈ E} ≤ p) :
    P.real {ω | Q (Y ω) ∧ (Y ω, X ω) ∈ E} ≤ p := by
  let E' : Set (α × β) := (Prod.fst ⁻¹' {y | Q y}) ∩ E
  have hE' : MeasurableSet E' := (hQ.preimage measurable_fst).inter hE
  have hPY : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hPX : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  rw [Measure.real, ← ENNReal.toReal_ofReal hp]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
  rw [show {ω | Q (Y ω) ∧ (Y ω, X ω) ∈ E} = (fun ω ↦ (Y ω, X ω)) ⁻¹' E' by ext; simp [E'],
    ← Measure.map_apply (hY.prodMk hX) hE',
    hind.map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable, Measure.prod_apply hE']
  refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal p) fun y ↦ ?_).trans_eq
    (by simp [measure_univ])
  by_cases hy : Q y
  · rw [show Prod.mk y ⁻¹' E' = Prod.mk y ⁻¹' E by ext; simp [E', hy],
      Measure.map_apply hX (hE.preimage measurable_prodMk_left),
      ← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal (hbound y hy)
  · simp [show Prod.mk y ⁻¹' E' = ∅ by ext; simp [E', hy]]
private lemma measurable_matrix_inv_sub_apply {m : Type*} [Fintype m] [DecidableEq m] (z : ℂ)
    (a b : m) : Measurable (fun M : Matrix m m ℂ ↦ (M - z • 1)⁻¹ a b) := by
  have hsub : Continuous (fun M : Matrix m m ℂ ↦ M - z • 1) := continuous_id.sub continuous_const
  have hadj : Continuous (fun M : Matrix m m ℂ ↦ (M - z • 1).adjugate a b) := by
    simp_rw [Matrix.adjugate_apply]
    refine Continuous.matrix_det (continuous_pi fun r ↦ continuous_pi fun c ↦ ?_)
    by_cases hr : r = b
    · subst hr; simp only [Matrix.updateRow_self]; exact continuous_const
    · simp only [Matrix.updateRow_ne hr]
      exact (continuous_apply c).comp ((continuous_apply r).comp hsub)
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  exact (Continuous.matrix_det hsub).measurable.inv.mul hadj.measurable
/-- For an asymptotic Wigner matrix `H`, the principal minor `H^{(i)}` is independent of the
off-diagonal real `i`-th column `(H_{k, i}.re)_{k ≠ i}`. -/
theorem indepFun_minor_row_of_isAsymptoticWignerMatrix {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (i : Fin N) :
    IndepFun (fun ω ↦ (H ω).submatrix ((↑) : {a // a ≠ i} → Fin N) ((↑) : {a // a ≠ i} → Fin N))
      (fun ω (a : {a // a ≠ i}) ↦ (H ω a.1 i).re) P := by
  rw [isAsymptoticWignerMatrix_def] at hW
  obtain ⟨_, _, _, hherm, hmeas, hindep, _, _, _, _, _⟩ := hW
  let U := {ij : Fin N × Fin N // ij.1 ≤ ij.2}
  let sM : Finset U := Finset.univ.filter fun p ↦ p.1.1 ≠ i ∧ p.1.2 ≠ i
  let sR : Finset U := Finset.univ.filter fun p ↦ (p.1.1 = i ∨ p.1.2 = i) ∧ p.1.1 ≠ p.1.2
  have hdisj : Disjoint sM sR := Finset.disjoint_left.mpr fun p hpM hpR ↦ by
    have h1 := (Finset.mem_filter.mp hpM).2; have h2 := (Finset.mem_filter.mp hpR).2
    rcases h2.1 with h | h <;> [exact h1.1 h; exact h1.2 h]
  let fM : (↥sM → ℂ) → Matrix {a // a ≠ i} {a // a ≠ i} ℂ := fun u a b ↦
    if h : a.1 ≤ b.1 then u ⟨⟨(a.1, b.1), h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2, b.2⟩⟩
    else star (u ⟨⟨(b.1, a.1), le_of_not_ge h⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2, a.2⟩⟩)
  let fR : (↥sR → ℂ) → ({a // a ≠ i} → ℝ) := fun u a ↦
    if h : a.1 ≤ i then
      (u ⟨⟨(a.1, i), h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl, a.2⟩⟩).re
    else (u ⟨⟨(i, a.1), le_of_not_ge h⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl, a.2.symm⟩⟩).re
  have hcomp := (hindep.indepFun_finset₀ sM sR hdisj fun p ↦ (hmeas p.1.1 p.1.2).aemeasurable).comp
    (Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ by
      change Measurable fun u : ↥sM → ℂ ↦ fM u a b; dsimp only [fM]; split_ifs
      · exact measurable_pi_apply _
      · exact Complex.continuous_conj.measurable.comp (measurable_pi_apply _))
    (Measurable.of_eval fun a ↦ by
      change Measurable fun u : ↥sR → ℂ ↦ fR u a; dsimp only [fR]; split_ifs <;>
        exact Complex.continuous_re.measurable.comp (measurable_pi_apply _))
  have h1 : (fM ∘ fun ω (p : ↥sM) ↦ H ω p.1.1.1 p.1.1.2) =
      fun ω ↦ (H ω).submatrix ((↑) : {a // a ≠ i} → Fin N) ((↑) : {a // a ≠ i} → Fin N) := by
    ext ω a b; change fM (fun p : ↥sM ↦ H ω p.1.1.1 p.1.1.2) a b = H ω a.1 b.1
    dsimp only [fM]; split_ifs with h
    · rfl
    · exact (hherm ω).apply a.1 b.1
  have h2 : (fR ∘ fun ω (p : ↥sR) ↦ H ω p.1.1.1 p.1.1.2) =
      fun ω (a : {a // a ≠ i}) ↦ (H ω a.1 i).re := by
    ext ω a; change fR (fun p : ↥sR ↦ H ω p.1.1.1 p.1.1.2) a = (H ω a.1 i).re
    dsimp only [fR]; split_ifs with h
    · rfl
    · simpa only [Complex.star_def, Complex.conj_re] using
        congr_arg Complex.re ((hherm ω).apply a.1 i)
  exact h1 ▸ h2 ▸ hcomp
private lemma iIndepFun_row_of_isAsymptoticWignerMatrix {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (i : Fin N) :
    iIndepFun (fun (a : {a // a ≠ i}) ω ↦ (H ω a.1 i).re) P := by
  rw [isAsymptoticWignerMatrix_def] at hW
  obtain ⟨_, _, _, hherm, _, hindep, _, _, _, _, _⟩ := hW
  let U := {ij : Fin N × Fin N // ij.1 ≤ ij.2}
  let emb : {a // a ≠ i} → U := fun a ↦
    if h : a.1 ≤ i then ⟨(a.1, i), h⟩ else ⟨(i, a.1), le_of_not_ge h⟩
  have hemb : Function.Injective emb := fun a b hab ↦ by
    dsimp only [emb] at hab; split_ifs at hab with ha hb hb
    · exact Subtype.ext (congr_arg (fun p : U ↦ p.1.1) hab)
    · exact absurd (congr_arg (fun p : U ↦ p.1.1) hab) a.2
    · exact absurd (congr_arg (fun p : U ↦ p.1.1) hab).symm b.2
    · exact Subtype.ext (congr_arg (fun p : U ↦ p.1.2) hab)
  have h1 := (hindep.precomp hemb).comp (fun _ ↦ Complex.re)
    (fun _ ↦ Complex.continuous_re.measurable)
  rwa [show (fun (a : {a // a ≠ i}) ↦ Complex.re ∘ fun ω ↦ H ω (emb a).1.1 (emb a).1.2) =
      fun (a : {a // a ≠ i}) ω ↦ (H ω a.1 i).re by
        ext a ω; change (H ω (emb a).1.1 (emb a).1.2).re = (H ω a.1 i).re
        dsimp only [emb]; split_ifs with ha
        · rfl
        · simpa only [Complex.star_def, Complex.conj_re] using
            congr_arg Complex.re ((hherm ω).apply a.1 i)] at h1
private lemma measurableSet_isHermitian {m : Type*} [Countable m] :
    MeasurableSet {M : Matrix m m ℂ | M.IsHermitian} := by
  have heq : {M : Matrix m m ℂ | M.IsHermitian} =
      ⋂ a : m, ⋂ b : m, {M : Matrix m m ℂ | conj (M b a) = M a b} := by
    ext M; simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h a b ↦ ?_, fun h ↦ Matrix.ext fun a b ↦ ?_⟩
    · simpa [Matrix.conjTranspose_apply, Complex.star_def] using congr_fun (congr_fun h a) b
    · simpa [Matrix.conjTranspose_apply, Complex.star_def] using h a b
  rw [heq]; exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
    measurableSet_eq_fun (Complex.continuous_conj.measurable.comp
      ((measurable_pi_apply a).comp (measurable_pi_apply b)))
      ((measurable_pi_apply b).comp (measurable_pi_apply a))
private lemma wigner_row_props {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ B : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hreal : IsRealSymmetricEnsemble H)
    (hbound : ∀ ω (i j : Fin N), ‖H ω i j‖ ≤ B) (i : Fin N) :
    let X : Ω → ({a // a ≠ i} → ℝ) := fun ω a ↦ (H ω a.1 i).re
    (∀ k : {a // a ≠ i}, ∫ ω, X ω k ∂P = 0) ∧
    (∀ k : {a // a ≠ i}, ∀ᵐ ω ∂P, |X ω k| ≤ B) ∧
    (∀ k : {a // a ≠ i}, ∫ ω, (X ω k) ^ 2 ∂P ≤ c₂ / (N : ℝ)) ∧
    (∀ ω (k : {a // a ≠ i}), ((X ω k : ℝ) : ℂ) = H ω k.1 i) ∧
    (∀ k : {a // a ≠ i}, (∫ ω, ‖H ω i k.1‖ ^ 2 ∂P) = ∫ ω, (X ω k) ^ 2 ∂P) := by
  rw [isAsymptoticWignerMatrix_def] at hW; rw [isRealSymmetricEnsemble_def] at hreal
  obtain ⟨_, _, _, hherm, _, hindep, hLp, hmean, _, _, hvar⟩ := hW
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hsq (k : {a // a ≠ i}) (ω : Ω) : ((H ω k.1 i).re) ^ 2 = ‖H ω k.1 i‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hreal ω k.1 i]; ring
  refine ⟨fun k ↦ ?_, fun k ↦ ae_of_all P fun ω ↦ (Complex.abs_re_le_norm _).trans (hbound ω k.1 i),
    fun k ↦ by simpa only [hsq] using hvar k.1 i,
    fun ω k ↦ Complex.ext rfl (by simp [hreal ω k.1 i]),
    fun k ↦ integral_congr_ae (ae_of_all P fun ω ↦ by
      dsimp only; rw [← (hherm ω).apply i k.1, Complex.star_def, Complex.norm_conj, hsq])⟩
  have hre := integral_re ((hLp k.1 i).integrable one_le_two)
  simpa only [RCLike.re_eq_complex_re, hmean k.1 i, Complex.zero_re] using hre
/-- **Conditional row concentration for off-diagonal resolvent entries:**
for real symmetric bounded Wigner `H` (`‖H i j‖ ≤ B`), `j ≠ i`, `0 < z.im`, on the minor event
`∀ k, ‖G^{(i)}_{j, k}‖ ≤ Γ_off` and `(G^{(i)}_{j, j}).im ≤ Γ_im`, the linear form concentrates. -/
theorem measureReal_offDiag_linearForm_ge_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ B Γ_off Γ_im t : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hreal : IsRealSymmetricEnsemble H)
    (hB : 0 ≤ B) (hΓ_off : 0 ≤ Γ_off) (ht : 0 ≤ t)
    (hbound : ∀ ω (i j : Fin N), ‖H ω i j‖ ≤ B) {z : ℂ} (hz : 0 < z.im)
    (i j : Fin N) (hji : j ≠ i) :
    let Gi (ω : Ω) :=
      ((H ω).submatrix ((↑) : {a // a ≠ i} → Fin N) ((↑) : {a // a ≠ i} → Fin N) - z • 1)⁻¹
    P.real {ω | (∀ k : {a // a ≠ i}, ‖Gi ω ⟨j, hji⟩ k‖ ≤ Γ_off) ∧
        (Gi ω ⟨j, hji⟩ ⟨j, hji⟩).im ≤ Γ_im ∧
        t ≤ ‖∑ k : {a // a ≠ i}, Gi ω ⟨j, hji⟩ k * H ω k.1 i‖} ≤
      4 * Real.exp (-t ^ 2 / (4 * (c₂ / (N : ℝ)) * (Γ_im / z.im) + B * Γ_off * t)) := by
  intro Gi; have hW_def := hW; rw [isAsymptoticWignerMatrix_def] at hW_def
  obtain ⟨hc₁, hc₁₂, _, hherm, hmeas, hindep, _, _, _, _, _⟩ := hW_def
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hc₂ : 0 ≤ c₂ := hc₁.le.trans hc₁₂
  obtain ⟨hX_mean, hX_bound, hX_var, hH_ofReal, _⟩ := wigner_row_props hW hreal hbound i
  let M_minor := Matrix {a // a ≠ i} {a // a ≠ i} ℂ; let j' : {a // a ≠ i} := ⟨j, hji⟩
  let Y : Ω → M_minor := fun ω ↦ (H ω).submatrix (↑) (↑)
  let X : Ω → ({a // a ≠ i} → ℝ) := fun ω a ↦ (H ω a.1 i).re
  let Q : M_minor → Prop := fun M ↦ M.IsHermitian ∧
    (∀ k : {a // a ≠ i}, ‖(M - z • 1)⁻¹ j' k‖ ≤ Γ_off) ∧ (((M - z • 1)⁻¹ j' j').im ≤ Γ_im)
  let E : Set (M_minor × ({a // a ≠ i} → ℝ)) :=
    {p | t ≤ ‖∑ k : {a // a ≠ i}, (p.1 - z • 1)⁻¹ j' k * (p.2 k : ℂ)‖}
  have hQ : MeasurableSet {M : M_minor | Q M} := measurableSet_isHermitian.inter
    (((by ext; simp : {M : M_minor | ∀ k, ‖(M - z • 1)⁻¹ j' k‖ ≤ Γ_off} =
        ⋂ k, {M : M_minor | ‖(M - z • 1)⁻¹ j' k‖ ≤ Γ_off}) ▸ MeasurableSet.iInter fun k ↦
        measurableSet_le (measurable_matrix_inv_sub_apply z j' k).norm measurable_const).inter
      (measurableSet_le (Complex.continuous_im.measurable.comp
        (measurable_matrix_inv_sub_apply z j' j')) measurable_const))
  have hE : MeasurableSet E := measurableSet_le measurable_const
    ((Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_matrix_inv_sub_apply z j' k).comp measurable_fst).mul
        (Complex.continuous_ofReal.measurable.comp
          ((measurable_pi_apply k).comp measurable_snd))).norm)
  refine (measureReal_mono fun ω hω ↦ by
    simp only [mem_ofPred_eq] at hω ⊢
    exact ⟨⟨(hherm ω).submatrix _, hω.1, hω.2.1⟩, by
      change t ≤ ‖∑ k : {a // a ≠ i}, (Y ω - z • 1)⁻¹ j' k * (X ω k : ℂ)‖
      simpa only [X, Y, Gi, j', hH_ofReal ω] using hω.2.2⟩).trans
    (measureReal_indepFun_and_le_of_forall (indepFun_minor_row_of_isAsymptoticWignerMatrix hW i)
      (Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ hmeas a.1 b.1)
      (Measurable.of_eval fun a ↦ Complex.continuous_re.measurable.comp (hmeas a.1 i))
      hE hQ (by positivity) fun M ⟨hMh, hMoff, hMim⟩ ↦ ?_)
  refine (measureReal_norm_linearForm_ge_le (iIndepFun_row_of_isAsymptoticWignerMatrix hW i)
    (fun k ↦ (Complex.continuous_re.measurable.comp (hmeas k.1 i)).aemeasurable) hX_mean
    hB (div_nonneg hc₂ (Nat.cast_nonneg N)) hΓ_off hX_bound hX_var
    (fun k ↦ (M - z • 1)⁻¹ j' k) hMoff ht).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hward : ∑ k : {a // a ≠ i}, ‖(M - z • 1)⁻¹ j' k‖ ^ 2 ≤ Γ_im / z.im :=
    (by simpa only [RCLike.im_eq_complex_im] using
      hMh.sum_norm_inv_sub_smul_one_apply_sq hz.ne' j' : _ = _).trans_le
      (div_le_div_of_nonneg_right hMim hz.le)
  rcases ht.eq_or_lt with rfl | ht_pos; · simp
  set D₁ := 4 * (c₂ / (N : ℝ)) * (∑ k : {a // a ≠ i}, ‖(M - z • 1)⁻¹ j' k‖ ^ 2) + B * Γ_off * t
  have hD1_pos : 0 < D₁ := by
    have hpos_c : 0 < c₂ / (N : ℝ) := div_pos (hc₁.trans_le hc₁₂) (Nat.cast_pos.mpr (Fin.pos i))
    have hsum_pos : 0 < ∑ k : {a // a ≠ i}, ‖(M - z • 1)⁻¹ j' k‖ ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr
        (hMh.inv_sub_smul_one_apply_self_ne_zero hz.ne' j')))
        (Finset.single_le_sum (f := fun k : {a // a ≠ i} ↦ ‖(M - z • 1)⁻¹ j' k‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j'))
    dsimp only [D₁]; positivity
  exact Real.exp_le_exp.mpr (by
    rw [neg_div, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg t) hD1_pos (by dsimp only [D₁]; gcongr)))
/-- **Conditional row concentration for diagonal and off-diagonal parts of `goeWignerSchurError`:**
on the minor event where `‖G^{(i)}_{k, k}‖ ≤ Γ_d`, `‖G^{(i)}_{k, l}‖ ≤ Γ_off` (`k ≠ l`),
`(G^{(i)}_{k, k}).im ≤ Γ_row`, and `∑_k (G^{(i)}_{k, k}).im ≤ N * Γ_im`, both parts concentrate. -/
theorem measureReal_schur_quad_parts_gt_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω}
    {c₁ c₂ c₃ B Γ_d Γ_off Γ_row Γ_im t_d r : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hreal : IsRealSymmetricEnsemble H)
    (hB : 0 ≤ B) (hΓ_d : 0 ≤ Γ_d) (hΓ_off : 0 ≤ Γ_off) (hΓ_row : 0 ≤ Γ_row)
    (ht_d : 0 ≤ t_d) (hr : 0 ≤ r) (hbound : ∀ ω (i j : Fin N), ‖H ω i j‖ ≤ B)
    {z : ℂ} (hz : 0 < z.im) (i : Fin N) :
    let S : Matrix (Fin N) (Fin N) ℝ := fun a b ↦ ∫ ω, ‖H ω a b‖ ^ 2 ∂P
    let Gi (ω : Ω) :=
      ((H ω).submatrix ((↑) : {a // a ≠ i} → Fin N) ((↑) : {a // a ≠ i} → Fin N) - z • 1)⁻¹
    let T_off : ℝ := 12 * r * (c₂ / (N : ℝ)) * Real.sqrt ((N : ℝ) * Γ_im / z.im) +
      8 * r ^ ((3 : ℝ) / 2) * B *
        (Real.sqrt c₂ * Γ_off + Real.sqrt ((c₂ / (N : ℝ)) * (2 * Γ_row / z.im))) +
      6 * r ^ 2 * B ^ 2 * Γ_off
    P.real {ω | (∀ k : {a // a ≠ i}, ‖Gi ω k k‖ ≤ Γ_d) ∧
        (∀ k l : {a // a ≠ i}, k ≠ l → ‖Gi ω k l‖ ≤ Γ_off) ∧
        (∀ k : {a // a ≠ i}, (Gi ω k k).im ≤ Γ_row) ∧
        (∑ k : {a // a ≠ i}, (Gi ω k k).im ≤ (N : ℝ) * Γ_im) ∧
        (t_d ≤ ‖∑ k : {a // a ≠ i}, (star (H ω k.1 i) * H ω k.1 i - (S i k.1 : ℂ)) * Gi ω k k‖ ∨
          T_off < ‖offDiagQuadForm (Gi ω) (fun k _ ↦ H ω k.1 i) ()‖)} ≤
      4 * Real.exp (-t_d ^ 2 / (4 * c₂ * B ^ 2 * Γ_d ^ 2 + B ^ 2 * Γ_d * t_d)) +
        4 * ((N : ℝ) + 1) * Real.exp (-r) := by
  intro S Gi T_off; have hW_def := hW; rw [isAsymptoticWignerMatrix_def] at hW_def
  obtain ⟨hc₁, hc₁₂, _, hherm, hmeas, hindep, _, _, _, _, _⟩ := hW_def
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hc₂ : 0 ≤ c₂ := hc₁.le.trans hc₁₂; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos i)
  obtain ⟨hX_mean, hX_bound, hX_var, hH_ofReal, hS_eq⟩ := wigner_row_props hW hreal hbound i
  let M_minor := Matrix {a // a ≠ i} {a // a ≠ i} ℂ
  let Y : Ω → M_minor := fun ω ↦ (H ω).submatrix (↑) (↑)
  let X : Ω → ({a // a ≠ i} → ℝ) := fun ω a ↦ (H ω a.1 i).re
  have hY_meas : Measurable Y := Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ hmeas a.1 b.1
  have hX_meas : Measurable X :=
    Measurable.of_eval fun a ↦ Complex.continuous_re.measurable.comp (hmeas a.1 i)
  have hX_ind := iIndepFun_row_of_isAsymptoticWignerMatrix hW i
  have hcard_le : (Fintype.card {a // a ≠ i} : ℝ) ≤ N := by
    exact_mod_cast (Fintype.card_subtype_le fun a : Fin N ↦ a ≠ i).trans_eq (Fintype.card_fin N)
  let Q : M_minor → Prop := fun M ↦ M.IsHermitian ∧
    (∀ k : {a // a ≠ i}, ‖(M - z • 1)⁻¹ k k‖ ≤ Γ_d) ∧
    (∀ k l : {a // a ≠ i}, k ≠ l → ‖(M - z • 1)⁻¹ k l‖ ≤ Γ_off) ∧
    (∀ k : {a // a ≠ i}, ((M - z • 1)⁻¹ k k).im ≤ Γ_row) ∧
    (∑ k : {a // a ≠ i}, ((M - z • 1)⁻¹ k k).im ≤ (N : ℝ) * Γ_im)
  have hQ : MeasurableSet {M : M_minor | Q M} := measurableSet_isHermitian.inter (
    ((by ext; simp : {M : M_minor | ∀ k : {a // a ≠ i}, ‖(M - z • 1)⁻¹ k k‖ ≤ Γ_d} =
        ⋂ k : {a // a ≠ i}, {M : M_minor | ‖(M - z • 1)⁻¹ k k‖ ≤ Γ_d}) ▸
      MeasurableSet.iInter fun k ↦ measurableSet_le (measurable_matrix_inv_sub_apply z k k).norm
        measurable_const).inter (
    ((by ext; simp : {M : M_minor | ∀ k l : {a // a ≠ i}, k ≠ l → ‖(M - z • 1)⁻¹ k l‖ ≤ Γ_off} =
        ⋂ k, ⋂ l, ⋂ (_ : k ≠ l), {M : M_minor | ‖(M - z • 1)⁻¹ k l‖ ≤ Γ_off}) ▸
      MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun l ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le (measurable_matrix_inv_sub_apply z k l).norm measurable_const).inter (
    ((by ext; simp : {M : M_minor | ∀ k : {a // a ≠ i}, ((M - z • 1)⁻¹ k k).im ≤ Γ_row} =
        ⋂ k : {a // a ≠ i}, {M : M_minor | ((M - z • 1)⁻¹ k k).im ≤ Γ_row}) ▸
      MeasurableSet.iInter fun k ↦ measurableSet_le (Complex.continuous_im.measurable.comp
        (measurable_matrix_inv_sub_apply z k k)) measurable_const).inter
    (measurableSet_le (Finset.measurable_sum Finset.univ fun k _ ↦
      Complex.continuous_im.measurable.comp (measurable_matrix_inv_sub_apply z k k))
      measurable_const))))
  let E₁ : Set (M_minor × ({a // a ≠ i} → ℝ)) :=
    {p | t_d ≤ ‖∑ k : {a // a ≠ i}, (p.1 - z • 1)⁻¹ k k * (((p.2 k) ^ 2 - S i k.1 : ℝ) : ℂ)‖}
  let E₂ : Set (M_minor × ({a // a ≠ i} → ℝ)) :=
    {p | T_off < ‖∑ k : {a // a ≠ i}, ∑ l ∈ Finset.univ.erase k,
      star (p.2 k : ℂ) * (p.1 - z • 1)⁻¹ k l * (p.2 l : ℂ)‖}
  have hE₁ : MeasurableSet E₁ := measurableSet_le measurable_const
    ((Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_matrix_inv_sub_apply z k k).comp measurable_fst).mul
        (Complex.continuous_ofReal.measurable.comp
          ((((measurable_pi_apply k).comp measurable_snd).pow_const 2).sub_const _))).norm)
  have hE₂ : MeasurableSet E₂ := measurableSet_lt measurable_const
    ((Finset.measurable_sum Finset.univ fun k _ ↦
      Finset.measurable_sum (Finset.univ.erase k) fun l _ ↦
        ((Complex.continuous_conj.measurable.comp (Complex.continuous_ofReal.measurable.comp
          ((measurable_pi_apply k).comp measurable_snd))).mul
          ((measurable_matrix_inv_sub_apply z k l).comp measurable_fst)).mul
          (Complex.continuous_ofReal.measurable.comp
            ((measurable_pi_apply l).comp measurable_snd))).norm)
  refine ((measureReal_mono (s₂ := {ω | Q (Y ω) ∧ (Y ω, X ω) ∈ E₁} ∪
      {ω | Q (Y ω) ∧ (Y ω, X ω) ∈ E₂}) fun ω hω ↦ by
    simp only [mem_union, mem_ofPred_eq] at hω ⊢
    have hQω : Q (Y ω) := ⟨(hherm ω).submatrix _, hω.1, hω.2.1, hω.2.2.1, hω.2.2.2.1⟩
    rcases hω.2.2.2.2 with h1 | h2
    · exact Or.inl ⟨hQω, h1.trans_eq (congr_arg norm (Finset.sum_congr rfl fun k _ ↦ by
        rw [← hH_ofReal ω k, Complex.star_def, Complex.conj_ofReal, mul_comm]; push_cast; ring))⟩
    · exact Or.inr ⟨hQω, h2.trans_eq (congr_arg norm (by
        rw [offDiagQuadForm_def]; exact Finset.sum_congr rfl fun k _ ↦
          Finset.sum_congr rfl fun l _ ↦ by rw [← hH_ofReal ω k, ← hH_ofReal ω l]))⟩).trans
    (measureReal_union_le _ _)).trans (add_le_add ?_ ?_)
  · refine measureReal_indepFun_and_le_of_forall
      (indepFun_minor_row_of_isAsymptoticWignerMatrix hW i) hY_meas hX_meas hE₁ hQ
      (by positivity) fun M ⟨_, hMd, _, _, _⟩ ↦ ?_
    rw [show {ω | (M, X ω) ∈ E₁} = {ω | t_d ≤ ‖∑ k : {a // a ≠ i}, (M - z • 1)⁻¹ k k *
      (((X ω k ^ 2 - ∫ ω', X ω' k ^ 2 ∂P : ℝ) : ℂ))‖} by
        ext ω; simp only [E₁, mem_ofPred_eq, S, hS_eq]; rfl]
    refine (measureReal_norm_diagQuadForm_sub_mean_ge_le hX_ind
      (fun k ↦ (Complex.continuous_re.measurable.comp (hmeas k.1 i)).aemeasurable)
      (div_nonneg hc₂ (Nat.cast_nonneg N)) hΓ_d hX_bound hX_var
      (fun k ↦ (M - z • 1)⁻¹ k k) hMd ht_d).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rcases ht_d.eq_or_lt with rfl | ht_pos; · simp
    set D₁ := 4 * (B ^ 2 * (c₂ / (N : ℝ))) * (∑ k : {a // a ≠ i}, ‖(M - z • 1)⁻¹ k k‖ ^ 2) +
      B ^ 2 * Γ_d * t_d
    set D₂ := 4 * c₂ * B ^ 2 * Γ_d ^ 2 + B ^ 2 * Γ_d * t_d
    have hle_D : D₁ ≤ D₂ := by
      have hsum_le : ∑ k : {a // a ≠ i}, ‖(M - z • 1)⁻¹ k k‖ ^ 2 ≤ (N : ℝ) * Γ_d ^ 2 :=
        (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hMd k) 2).trans (by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _))
      have h1 := mul_le_mul_of_nonneg_left hsum_le
        (by positivity : 0 ≤ 4 * (B ^ 2 * (c₂ / (N : ℝ))))
      dsimp only [D₁, D₂]
      linarith [show 4 * (B ^ 2 * (c₂ / (N : ℝ))) * ((N : ℝ) * Γ_d ^ 2) = 4 * c₂ * B ^ 2 * Γ_d ^ 2
        by field_simp [hNpos.ne']]
    rcases (show 0 ≤ D₁ by positivity).eq_or_lt with hD1_zero | hD1_pos
    · have hBG0 : B ^ 2 * Γ_d = 0 := (mul_eq_zero.mp (by
        have h0 : 0 ≤ 4 * (B ^ 2 * (c₂ / (N : ℝ))) * ∑ k, ‖(M - z • 1)⁻¹ k k‖ ^ 2 := by positivity
        linarith [show 0 ≤ B ^ 2 * Γ_d * t_d by positivity] :
          B ^ 2 * Γ_d * t_d = 0)).resolve_right ht_pos.ne'
      simp [← hD1_zero, show D₂ = 0 by
        dsimp only [D₂]; rcases mul_eq_zero.mp hBG0 with h | h <;> simp [h]]
    · exact Real.exp_le_exp.mpr (by
        rw [neg_div, neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg t_d) hD1_pos hle_D))
  · refine measureReal_indepFun_and_le_of_forall
      (indepFun_minor_row_of_isAsymptoticWignerMatrix hW i) hY_meas hX_meas hE₂ hQ
      (by positivity) fun M ⟨hMh, _, hMoff, hMrow, hMim⟩ ↦ ?_
    have hR (k : {a // a ≠ i}) :
        ∑ l ∈ Finset.univ.erase k, (‖(M - z • 1)⁻¹ k l‖ ^ 2 + ‖(M - z • 1)⁻¹ l k‖ ^ 2) ≤
          2 * Γ_row / z.im := by
      have hrow : ∑ l ∈ Finset.univ.erase k, ‖(M - z • 1)⁻¹ k l‖ ^ 2 ≤ Γ_row / z.im :=
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
          sq_nonneg _).trans_eq (by simpa only [RCLike.im_eq_complex_im] using
            hMh.sum_norm_inv_sub_smul_one_apply_sq hz.ne' k)).trans
          (div_le_div_of_nonneg_right (hMrow k) hz.le)
      have hcol : ∑ l ∈ Finset.univ.erase k, ‖(M - z • 1)⁻¹ l k‖ ^ 2 ≤ Γ_row / z.im :=
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
          sq_nonneg _).trans_eq (hMh.sum_norm_inv_sub_smul_one_apply_col_sq hz.ne' k)).trans
          (div_le_div_of_nonneg_right (hMrow k) hz.le)
      rw [Finset.sum_add_distrib, mul_div_assoc]; linarith
    have hoff := measureReal_norm_offDiagQuadForm_gt_le hX_ind
      (fun k ↦ (Complex.continuous_re.measurable.comp (hmeas k.1 i)).aemeasurable) hX_mean
      hB (div_nonneg hc₂ (Nat.cast_nonneg N)) (by positivity : 0 ≤ 2 * Γ_row / z.im) hΓ_off
      hX_bound hX_var (M - z • 1)⁻¹ hR hMoff hr
    have hF2_le : ∑ k : {a // a ≠ i}, ∑ l ∈ Finset.univ.erase k, ‖(M - z • 1)⁻¹ k l‖ ^ 2 ≤
        (N : ℝ) * Γ_im / z.im :=
      ((Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset _ _) fun _ _ _ ↦ sq_nonneg _).trans_eq
        (by rw [hMh.sum_sum_norm_inv_sub_smul_one_apply_sq hz.ne']
            simp [Matrix.trace, Matrix.diag, Complex.im_sum])).trans
        (div_le_div_of_nonneg_right hMim hz.le)
    have hcv_le : (Fintype.card {a // a ≠ i} : ℝ) * (c₂ / (N : ℝ)) ≤ c₂ :=
      (mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans_eq (mul_div_cancel₀ c₂ hNpos.ne')
    have hT_le : 12 * r * (c₂ / (N : ℝ)) * Real.sqrt
          (∑ k : {a // a ≠ i}, ∑ l ∈ Finset.univ.erase k, ‖(M - z • 1)⁻¹ k l‖ ^ 2) +
        8 * r ^ ((3 : ℝ) / 2) * B *
          (Real.sqrt ((Fintype.card {a // a ≠ i} : ℝ) * (c₂ / (N : ℝ))) * Γ_off +
            Real.sqrt ((c₂ / (N : ℝ)) * (2 * Γ_row / z.im))) +
        6 * r ^ 2 * B ^ 2 * Γ_off ≤ T_off := by dsimp only [T_off]; gcongr
    exact ((measureReal_mono fun ω hω ↦ by
      simp only [E₂, mem_ofPred_eq] at hω ⊢; rw [offDiagQuadForm_def]
      exact lt_of_le_of_lt hT_le hω).trans hoff).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
        (Real.exp_pos _).le)
end SchurAndRowConcentration
/-! ### Deterministic stability, Döblin minorization, and vertical continuity bootstrap -/
section DeterministicBootstrap
private lemma norm_avg_fin_le {N : ℕ} (hN : 0 < N) (f : Fin N → ℂ) {M : ℝ}
    (hf : ∀ i : Fin N, ‖f i‖ ≤ M) : ‖((N : ℂ)⁻¹) * ∑ i : Fin N, f i‖ ≤ M := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hf i))
    (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hNpos.ne']
private lemma resolvent_lipschitz_transfer {N : ℕ} (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {η_min δ B_ent B_avg : ℝ} (hη : 0 < η_min) (hδ : 0 ≤ δ)
    {z₁ z₂ : ℂ} (h1 : η_min ≤ z₁.im) (h2 : η_min ≤ z₂.im) (hdiff : ‖z₂ - z₁‖ ≤ δ)
    (hent : ∀ i j : Fin N, ‖(A - z₁ • 1)⁻¹ i j -
      (if i = j then resolventTransform (semicircleReal 0 1) z₁ else 0)‖ ≤ B_ent)
    (havg : ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z₁ • 1)⁻¹ i i) -
      resolventTransform (semicircleReal 0 1) z₁‖ ≤ B_avg) :
    (∀ i j : Fin N, ‖(A - z₂ • 1)⁻¹ i j -
      (if i = j then resolventTransform (semicircleReal 0 1) z₂ else 0)‖ ≤
      B_ent + 2 * δ / η_min ^ 2) ∧
    ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z₂ • 1)⁻¹ i i) -
      resolventTransform (semicircleReal 0 1) z₂‖ ≤ B_avg + 2 * δ / η_min ^ 2 := by
  have hz₁ : 0 < z₁.im := hη.trans_le h1; have hz₂ : 0 < z₂.im := hη.trans_le h2
  have hG_lip (i j : Fin N) : ‖(A - z₂ • 1)⁻¹ i j - (A - z₁ • 1)⁻¹ i j‖ ≤ δ / η_min ^ 2 := by
    have ha := Matrix.norm_apply_le_l2_opNorm ((A - z₂ • 1)⁻¹ - (A - z₁ • 1)⁻¹) i j
    have hb := hA.norm_inv_sub_smul_one_sub_inv_sub_smul_one_le_parameter
      (z := z₂) (w := z₁) (by simpa using hz₂.ne') (by simpa using hz₁.ne')
    simp only [Matrix.sub_apply, RCLike.im_eq_complex_im, abs_of_pos hz₂, abs_of_pos hz₁] at ha hb
    refine (ha.trans hb).trans ((mul_le_mul (mul_le_mul (inv_anti₀ hη h2) hdiff (norm_nonneg _)
      (by positivity)) (inv_anti₀ hη h1) (by positivity) (by positivity)).trans_eq ?_)
    field_simp [hη.ne']
  have hm_lip : ‖resolventTransform (semicircleReal 0 1) z₂ -
      resolventTransform (semicircleReal 0 1) z₁‖ ≤ δ / η_min ^ 2 :=
    (tw_norm_resTrans_sc_sub_le₁ hz₂ hz₁).trans (by
      rw [div_le_div_iff₀ (mul_pos hz₂ hz₁) (sq_pos_of_pos hη)]
      exact mul_le_mul hdiff (by rw [sq]; exact mul_le_mul h2 h1 hη.le hz₂.le) (sq_nonneg _) hδ)
  have htri {x₁ x₂ y₁ y₂ : ℂ} {B : ℝ} (hxy : ‖x₂ - x₁‖ ≤ δ / η_min ^ 2)
      (h1 : ‖x₁ - y₁‖ ≤ B) (hy : ‖y₂ - y₁‖ ≤ δ / η_min ^ 2) :
      ‖x₂ - y₂‖ ≤ B + 2 * δ / η_min ^ 2 := by
    rw [show x₂ - y₂ = ((x₂ - x₁) + (x₁ - y₁)) - (y₂ - y₁) by ring]
    exact ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add hxy h1)) hy)).trans
      (by linarith [show 2 * δ / η_min ^ 2 = δ / η_min ^ 2 + δ / η_min ^ 2 by ring])
  refine ⟨fun i j ↦ ?_, htri (by
      rw [← mul_sub, ← Finset.sum_sub_distrib]; exact norm_avg_fin_le hN _ fun i ↦ hG_lip i i)
    havg hm_lip⟩
  have hij := hent i j; split_ifs at hij ⊢
  · exact htri (hG_lip i j) hij hm_lip
  · exact htri (hG_lip i j) hij (by simp only [sub_self, norm_zero]; positivity)
/-- Exact Schur off-diagonal resolvent identity: for Hermitian `A`, `z.im ≠ 0`, and `j ≠ i`,
`G j i = -G i i * ∑_{k ≠ i} G^{(i)}_{j, k} * A_{k, i}`. -/
theorem inv_sub_smul_one_apply_offDiag_eq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (i j : Fin N) (hji : j ≠ i) :
    (A - z • 1)⁻¹ j i =
      -(A - z • 1)⁻¹ i i * ∑ k : {a // a ≠ i},
        ((A.submatrix ((↑) : {a // a ≠ i} → Fin N) ((↑) : {a // a ≠ i} → Fin N) - z • 1)⁻¹
          ⟨j, hji⟩ k) * A k.1 i := by
  set G := (A - z • 1)⁻¹
  set B : Matrix {a // a ≠ i} {a // a ≠ i} ℂ := A.submatrix (↑) (↑) - z • 1
  have hB_unit : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp
    ((hA.submatrix _).isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hmul : (A - z • 1) * G = 1 := Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det (A - z • 1)).mp
      (hA.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz)))
  have hvec : B *ᵥ (fun k : {a // a ≠ i} ↦ G k.1 i) =
      -(G i i) • (fun k : {a // a ≠ i} ↦ A k.1 i) := by
    ext k; have hent := congr_fun (congr_fun hmul k.1) i
    simp only [Matrix.mul_apply, Matrix.one_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h k.2] at hent
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← sum_ne_eq_sum_erase i] at hent
    have hbij : ∑ l : {a // a ≠ i}, (A - z • 1) k.1 l.1 * G l.1 i =
        ∑ l : {a // a ≠ i}, B k l * G l.1 i := Finset.sum_congr rfl fun l _ ↦ by
      simp only [B, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Subtype.ext_iff]
    rw [hbij, show (A - z • 1) k.1 i = A k.1 i by
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h k.2, smul_zero, sub_zero]] at hent
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]; linear_combination hent
  have hinv := congr_arg (B⁻¹ *ᵥ ·) hvec
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB_unit, Matrix.one_mulVec,
    Matrix.mulVec_smul] at hinv
  simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, neg_mul] using
    congr_fun hinv ⟨j, hji⟩
/-- **Quadratic stability dichotomy for `semicircleResidual 0 1 z u`:** if `‖residual‖ ≤ R` and
either `‖u - m_sc‖ ≤ ‖D‖ / 2` or `‖D‖ ≤ 4 √R`, then `‖u - m_sc‖ ≤ 5 √R`, and whenever
`4 √R < ‖D‖` one has the sharper bound `‖u - m_sc‖ ≤ 2 R / ‖D‖`. -/
theorem norm_sub_resolventTransform_semicircleReal_dichotomy {z u : ℂ} (hz : 0 < z.im) {R : ℝ}
    (hR : 0 ≤ R) (hres : ‖semicircleResidual 0 1 z u‖ ≤ R)
    (hbranch : ‖u - resolventTransform (semicircleReal 0 1) z‖ ≤
        ‖semicircleStabilityDenom 0 1 z‖ / 2 ∨
      ‖semicircleStabilityDenom 0 1 z‖ ≤ 4 * Real.sqrt R) :
    ‖u - resolventTransform (semicircleReal 0 1) z‖ ≤ 5 * Real.sqrt R ∧
      (4 * Real.sqrt R < ‖semicircleStabilityDenom 0 1 z‖ →
        ‖u - resolventTransform (semicircleReal 0 1) z‖ ≤
          2 * R / ‖semicircleStabilityDenom 0 1 z‖) := by
  set m := resolventTransform (semicircleReal 0 1) z; set D := semicircleStabilityDenom 0 1 z
  have hD_pos : 0 < ‖D‖ := norm_semicircleStabilityDenom_pos hz
  rcases lt_or_ge (4 * Real.sqrt R) ‖D‖ with hbig | hsmall
  · have h2 : ‖u - m‖ ≤ 2 * R / ‖D‖ :=
      (norm_sub_resolventTransform_semicircleReal_le_two_mul_div (a := 0) (v := 1) hz
        (by simpa using hbranch.resolve_right (not_le_of_gt hbig))).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hres zero_le_two) hD_pos.le)
    refine ⟨h2.trans ?_, fun _ ↦ h2⟩
    rcases hR.eq_or_lt with rfl | hRpos; · simp
    · rw [div_le_iff₀ hD_pos]; nlinarith [Real.mul_self_sqrt hR, Real.sqrt_pos.mpr hRpos]
  · refine ⟨?_, fun h ↦ absurd h (not_lt_of_ge hsmall)⟩
    have hmin := (min_norm_sub_semicircleReal_roots_le_sqrt (a := 0) (v := 1)
      zero_lt_one hz u).trans (by simpa using Real.sqrt_le_sqrt hres)
    rcases le_total ‖u - m‖ ‖u - semicircleUnstableRoot 0 1 z‖ with hle | hle
    · rw [min_eq_left hle] at hmin; linarith [Real.sqrt_nonneg R]
    · rw [min_eq_right hle] at hmin
      have hdiff : m - semicircleUnstableRoot 0 1 z = D := by
        have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero hz
        dsimp only [D]; rw [semicircleUnstableRoot_def, semicircleStabilityDenom_def]
        apply mul_left_cancel₀ hm_ne
        have h1 : m * ((1 : ℝ≥0) * m)⁻¹ = 1 := by simp [mul_inv_cancel₀ hm_ne]
        rw [mul_sub, h1]; simp only [NNReal.coe_one, ofReal_one, ofReal_zero, sub_zero]
        linear_combination -resolventTransform_semicircleReal_sq_add_mul_add_one hz
      calc ‖u - m‖ = ‖(u - semicircleUnstableRoot 0 1 z) - (m - semicircleUnstableRoot 0 1 z)‖ := by
            congr 1; ring
        _ ≤ ‖u - semicircleUnstableRoot 0 1 z‖ + ‖D‖ := by rw [hdiff]; exact norm_sub_le _ _
        _ ≤ 5 * Real.sqrt R := by linarith
/-- **Generalized Wigner Döblin-minorization stability:** under `|∑_k S i k - 1| ≤ c₃ / N`,
`c₁ / N ≤ S i k` (`k ≠ i`), `0 ≤ S i k`, `α = min c₁ (1/2)`, `(c₃ + 2 α) / N ≤ α / 2`,
`Λ_d ≤ α / 48`, and `‖goeWignerSchurError A S z i‖ ≤ Δ`, both `‖G_{ii} - m_N‖` and
`‖semicircleResidual 0 1 z m_N‖` are explicitly controlled. -/
theorem norm_diag_sub_avg_and_residual_le_of_schur {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {S : Matrix (Fin N) (Fin N) ℝ}
    (hS_sym : ∀ i j, S i j = S j i) {c₁ c₃ Λ_d Δ : ℝ} (hc₁ : 0 < c₁) (hc₃ : 0 ≤ c₃)
    (hS_row : ∀ i, |∑ j, S i j - 1| ≤ c₃ / (N : ℝ))
    (hS_lo : ∀ i j, i ≠ j → c₁ / (N : ℝ) ≤ S i j) (hS_nn : ∀ i j, 0 ≤ S i j)
    {z : ℂ} (hz : 0 < z.im) (hN_alpha : (c₃ + 2 * min c₁ (1 / 2)) / (N : ℝ) ≤ min c₁ (1 / 2) / 2)
    (hΛ : 0 ≤ Λ_d) (hΛ_small : Λ_d ≤ min c₁ (1 / 2) / 48)
    (hΛ_bd : ∀ i, ‖(A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤ Λ_d)
    (hZ : ∀ i, ‖goeWignerSchurError A S z i‖ ≤ Δ) :
    let α := min c₁ (1 / 2)
    let u := ((N : ℂ)⁻¹) * ∑ i : Fin N, (A - z • 1)⁻¹ i i
    let W_bd := (16 / α) * (Δ + 2 * c₃ / (N : ℝ))
    (∀ i : Fin N, ‖(A - z • 1)⁻¹ i i - u‖ ≤ W_bd) ∧
      ‖semicircleResidual 0 1 z u‖ ≤
        ‖resolventTransform (semicircleReal 0 1) z‖⁻¹ *
          (2 * (Δ + c₃ / (N : ℝ)) + 4 * (c₃ / (N : ℝ)) * Λ_d + W_bd ^ 2) := by
  intro α u W_bd
  have hα_pos : 0 < α := lt_min hc₁ (by norm_num); have hα_le_c₁ : α ≤ c₁ := min_le_left _ _
  have hα_half : α ≤ 1 / 2 := min_le_right _ _; have hΛ1 : Λ_d ≤ 1 := hΛ_small.trans (by linarith)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_lt : ‖m‖ < 1 := tw_norm_resTrans_sc_lt_one₁ hz
  have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero hz
  have hm2 : ‖m‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg m]
  set G := (A - z • 1)⁻¹; let v : Fin N → ℂ := fun i ↦ G i i - m; let v_avg : ℂ := u - m
  let w : Fin N → ℂ := fun i ↦ v i - v_avg
  let δ : Fin N → ℂ := fun i ↦ (1 - ∑ k : Fin N, (S i k : ℂ)) * m + goeWignerSchurError A S z i
  let Sv : Fin N → ℂ := fun i ↦ ∑ k : Fin N, (S i k : ℂ) * v k
  let Tw : Fin N → ℂ := fun i ↦ ∑ k : Fin N, ((S i k - α / (N : ℝ) : ℝ) : ℂ) * w k
  have hv_avg_eq : v_avg = (N : ℂ)⁻¹ * ∑ i : Fin N, v i := by
    simp only [v_avg, u, v, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hNne]; rfl
  have hw_sum : ∑ i : Fin N, w i = 0 := by
    simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hv_avg_eq, mul_inv_cancel_left₀ hNne, sub_self]
  have hv_avg_le : ‖v_avg‖ ≤ Λ_d := hv_avg_eq ▸ norm_avg_fin_le hN v hΛ_bd
  have hS_row_c (i : Fin N) : ‖∑ k : Fin N, (S i k : ℂ) - 1‖ ≤ c₃ / (N : ℝ) := by
    rw [show ∑ k : Fin N, (S i k : ℂ) - 1 = (((∑ k : Fin N, S i k) - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]; exact hS_row i
  have hδ_le (i : Fin N) : ‖δ i‖ ≤ Δ + c₃ / (N : ℝ) := (norm_add_le _ _).trans (by
    have h1 : ‖(1 - ∑ k : Fin N, (S i k : ℂ)) * m‖ ≤ c₃ / (N : ℝ) := by
      rw [norm_mul, norm_sub_rev]
      exact (mul_le_mul_of_nonneg_left hm_lt.le (norm_nonneg _)).trans
        ((mul_one _).le.trans (hS_row_c i))
    linarith [hZ i])
  have hT_row (i : Fin N) : ∑ k : Fin N, |S i k - α / (N : ℝ)| ≤ 1 - α / 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have herase : ∑ k ∈ Finset.univ.erase i, |S i k - α / (N : ℝ)| =
        (∑ k : Fin N, S i k) - S i i - ((N : ℝ) - 1) * (α / (N : ℝ)) := by
      rw [Finset.sum_congr rfl fun k hk ↦ abs_of_nonneg (by
          linarith [hS_lo i k (Finset.mem_erase.mp hk).1.symm,
            div_le_div_of_nonneg_right hα_le_c₁ hNpos.le]),
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
      linarith [Finset.add_sum_erase Finset.univ (fun k ↦ S i k) (Finset.mem_univ i)]
    have hdiag : |S i i - α / (N : ℝ)| ≤ S i i + α / (N : ℝ) :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg (hS_nn i i), abs_of_nonneg (by positivity)])
    have hN1 : ((N : ℝ) - 1) * (α / (N : ℝ)) = α - α / (N : ℝ) := by field_simp [hNpos.ne']
    have hsplit : (c₃ + 2 * α) / (N : ℝ) = c₃ / (N : ℝ) + 2 * (α / (N : ℝ)) := by ring
    linarith [(abs_le.mp (hS_row i)).2]
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  set W := Finset.univ.sup' hne fun i : Fin N ↦ ‖w i‖
  have hw_le (i : Fin N) : ‖w i‖ ≤ W := Finset.le_sup' (fun j : Fin N ↦ ‖w j‖) (Finset.mem_univ i)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun i : Fin N ↦ ‖w i‖)
  change W = ‖w i₀‖ at hi₀
  have hW_nn : 0 ≤ W := (norm_nonneg (w i₀)).trans hi₀.symm.le
  have hW_le_2Λ : W ≤ 2 * Λ_d :=
    hi₀.symm ▸ (norm_sub_le (v i₀) v_avg).trans (by linarith [hΛ_bd i₀])
  have hTw_le (i : Fin N) : ‖Tw i‖ ≤ (1 - α / 2) * W := by
    have h1 (k : Fin N) : ‖((S i k - α / (N : ℝ) : ℝ) : ℂ) * w k‖ ≤
        |S i k - α / (N : ℝ)| * W := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hw_le k) (abs_nonneg _)
    exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ h1 k)).trans
      (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hT_row i) hW_nn)
  have hSv_eq (i : Fin N) : Sv i = v_avg + (∑ k : Fin N, (S i k : ℂ) - 1) * v_avg + Tw i := by
    have h1 : Sv i = (∑ k : Fin N, (S i k : ℂ)) * v_avg + ∑ k : Fin N, (S i k : ℂ) * w k := by
      simp only [Sv, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [w]; ring
    have h2 : Tw i = ∑ k : Fin N, (S i k : ℂ) * w k := by
      simp only [Tw, ofReal_sub, ofReal_div, ofReal_natCast, sub_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hw_sum, mul_zero, sub_zero]
    rw [h1, h2]; ring
  have hpt (i : Fin N) : v i - m ^ 2 * Sv i = -m ^ 2 * δ i + m * v i * (Sv i - δ i) := by
    have hschur := inv_self_eq_neg_sub_sum_variance_add_goeWignerSchurError hA S hz.ne' i
    have hsumG : ∑ k : Fin N, (S i k : ℂ) * G k k = (∑ k : Fin N, (S i k : ℂ)) * m + Sv i := by
      simp only [Sv, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [v]; ring
    have hlin : (-z - ∑ k : Fin N, (S i k : ℂ) * G k k + goeWignerSchurError A S z i) *
        (G i i * m) = m :=
      hschur ▸ by rw [← mul_assoc,
        inv_mul_cancel₀ (hA.inv_sub_smul_one_apply_self_ne_zero hz.ne' i), one_mul]
    rw [hsumG, show G i i = m + v i by dsimp only [v]; ring] at hlin
    dsimp only [δ] at hlin ⊢
    linear_combination hlin + (m + v i) * resolventTransform_semicircleReal_sq_add_mul_add_one hz
  let q : Fin N → ℂ := fun j ↦ v j * Sv j - v_avg ^ 2
  have hq_exp (j : Fin N) : q j = w j * v_avg + v_avg * Tw j +
      v j * (∑ k : Fin N, (S j k : ℂ) - 1) * v_avg + w j * Tw j := by
    dsimp only [q]; rw [hSv_eq j]; nth_rw 1 [show v j = v_avg + w j by dsimp only [w]; ring]; ring
  have hq_pt (j : Fin N) : ‖q j‖ ≤ 4 * Λ_d * W + (c₃ / (N : ℝ)) * Λ_d := by
    have hTwj : ‖Tw j‖ ≤ W := (hTw_le j).trans (by nlinarith)
    rw [hq_exp j]
    have ht1 : ‖w j * v_avg‖ ≤ W * Λ_d := by
      rw [norm_mul]; exact mul_le_mul (hw_le j) hv_avg_le (norm_nonneg _) hW_nn
    have ht2 : ‖v_avg * Tw j‖ ≤ Λ_d * W := by
      rw [norm_mul]; exact mul_le_mul hv_avg_le hTwj (norm_nonneg _) hΛ
    have ht3 : ‖v j * (∑ k, (S j k : ℂ) - 1) * v_avg‖ ≤ Λ_d * (c₃ / (N : ℝ)) * Λ_d := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (hΛ_bd j) (hS_row_c j) (norm_nonneg _) hΛ) hv_avg_le
        (norm_nonneg _) (by positivity)
    have ht4 : ‖w j * Tw j‖ ≤ W * W := by
      rw [norm_mul]; exact mul_le_mul (hw_le j) hTwj (norm_nonneg _) hW_nn
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans (by
        nlinarith [mul_le_mul_of_nonneg_left hΛ1 (by positivity : 0 ≤ (c₃ / (N : ℝ)) * Λ_d)])
  let E_avg : ℂ := (N : ℂ)⁻¹ * ∑ j : Fin N,
    (m ^ 2 * (∑ k : Fin N, (S j k : ℂ) - 1) * v j - m ^ 2 * δ j - m * v j * δ j + m * q j)
  have havg_id : (1 - m ^ 2) * v_avg - m * v_avg ^ 2 = E_avg := by
    have hsum_Sv : ∑ i : Fin N, Sv i = ∑ k : Fin N, (∑ i : Fin N, (S k i : ℂ)) * v k := by
      simp only [Sv]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hS_sym i k]
    have hsum_pt := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin N)) = _) fun i _ ↦ hpt i
    have hN_avg : (N : ℂ) * v_avg = ∑ i : Fin N, v i := by rw [hv_avg_eq, mul_inv_cancel_left₀ hNne]
    have hlhs : ∑ i : Fin N, (v i - m ^ 2 * Sv i) = (N : ℂ) * ((1 - m ^ 2) * v_avg) -
        ∑ j : Fin N, m ^ 2 * (∑ k : Fin N, (S j k : ℂ) - 1) * v j := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_Sv, ← hN_avg,
        show ∑ j : Fin N, m ^ 2 * (∑ k : Fin N, (S j k : ℂ) - 1) * v j =
          m ^ 2 * ∑ j : Fin N, (∑ k : Fin N, (S j k : ℂ)) * v j - m ^ 2 * ∑ j : Fin N, v j by
          simp only [mul_sub, sub_mul, mul_one, Finset.sum_sub_distrib,
            ← Finset.mul_sum, mul_assoc], ← hN_avg]; ring
    have hrhs : ∑ j : Fin N, (-m ^ 2 * δ j + m * v j * (Sv j - δ j)) =
        (N : ℂ) * (m * v_avg ^ 2) + ∑ j : Fin N, (-m ^ 2 * δ j - m * v j * δ j + m * q j) := by
      rw [show (N : ℂ) * (m * v_avg ^ 2) = ∑ _j : Fin N, m * v_avg ^ 2 by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul],
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [q]; ring
    rw [hlhs, hrhs] at hsum_pt
    have hcomb : (N : ℂ) * ((1 - m ^ 2) * v_avg - m * v_avg ^ 2) =
        ∑ j : Fin N, (m ^ 2 * (∑ k : Fin N, (S j k : ℂ) - 1) * v j -
          m ^ 2 * δ j - m * v j * δ j + m * q j) := by
      rw [show ∑ j : Fin N, (m ^ 2 * (∑ k : Fin N, (S j k : ℂ) - 1) * v j -
          m ^ 2 * δ j - m * v j * δ j + m * q j) =
        (∑ j : Fin N, m ^ 2 * (∑ k : Fin N, (S j k : ℂ) - 1) * v j) +
        (∑ j : Fin N, (-m ^ 2 * δ j - m * v j * δ j + m * q j)) by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      linear_combination hsum_pt
    dsimp only [E_avg]; rw [← hcomb, inv_mul_cancel_left₀ hNne]
  have havg_q : ‖(N : ℂ)⁻¹ * ∑ j : Fin N, q j‖ ≤ W ^ 2 + 3 * (c₃ / (N : ℝ)) * Λ_d := by
    have hTw_sum : ∑ j : Fin N, Tw j = ∑ k : Fin N, (∑ j : Fin N, (S k j : ℂ) - 1) * w k := by
      simp only [Tw]; rw [Finset.sum_comm]
      have hstep : ∑ k : Fin N, ∑ j : Fin N, ((S j k - α / (N : ℝ) : ℝ) : ℂ) * w k =
          ∑ k : Fin N, (∑ j : Fin N, (S k j : ℂ) - 1) * w k + (1 - (α : ℂ)) * ∑ k : Fin N, w k := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.sum_mul]
        have hcol : ∑ j : Fin N, ((S j k - α / (N : ℝ) : ℝ) : ℂ) =
            ∑ j : Fin N, (S k j : ℂ) - (α : ℂ) := by
          simp only [ofReal_sub, ofReal_div, ofReal_natCast, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_cancel₀ _ hNne]
          exact congr_arg (· - (α : ℂ)) (Finset.sum_congr rfl fun j _ ↦ by rw [hS_sym j k])
        rw [hcol]; ring
      rw [hstep, hw_sum, mul_zero, add_zero]
    rw [show (N : ℂ)⁻¹ * ∑ j : Fin N, q j =
      (N : ℂ)⁻¹ * ∑ j : Fin N, (v_avg * ((∑ k : Fin N, (S j k : ℂ) - 1) * w j) +
        v j * (∑ k : Fin N, (S j k : ℂ) - 1) * v_avg + w j * Tw j) by
        congr 1; simp only [hq_exp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          hw_sum, zero_mul, zero_add, hTw_sum]]
    refine norm_avg_fin_le hN _ fun j ↦ ?_
    have hTwj : ‖Tw j‖ ≤ W := (hTw_le j).trans (by nlinarith)
    have ht1 : ‖v_avg * ((∑ k, (S j k : ℂ) - 1) * w j)‖ ≤ Λ_d * ((c₃ / (N : ℝ)) * (2 * Λ_d)) := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul hv_avg_le (mul_le_mul (hS_row_c j) ((hw_le j).trans hW_le_2Λ)
        (norm_nonneg _) (by positivity)) (by positivity) hΛ
    have ht2 : ‖v j * (∑ k, (S j k : ℂ) - 1) * v_avg‖ ≤ Λ_d * (c₃ / (N : ℝ)) * Λ_d := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (hΛ_bd j) (hS_row_c j) (norm_nonneg _) hΛ) hv_avg_le
        (norm_nonneg _) (by positivity)
    have ht3 : ‖w j * Tw j‖ ≤ W ^ 2 := by
      rw [norm_mul, sq]; exact mul_le_mul (hw_le j) hTwj (norm_nonneg _) hW_nn
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by
      nlinarith [mul_le_mul_of_nonneg_left hΛ1 (by positivity : 0 ≤ (c₃ / (N : ℝ)) * Λ_d)])
  have hlin_bd (j : Fin N) (u' : ℂ) (hu' : ‖u'‖ ≤ Λ_d) :
      ‖m ^ 2 * (∑ k : Fin N, (S j k : ℂ) - 1) * u' - m ^ 2 * δ j - m * v j * δ j‖ ≤
        (c₃ / (N : ℝ)) * Λ_d + 2 * (Δ + c₃ / (N : ℝ)) := by
    have ht1 : ‖m ^ 2 * (∑ k : Fin N, (S j k : ℂ) - 1) * u'‖ ≤ (c₃ / (N : ℝ)) * Λ_d := by
      rw [norm_mul, norm_mul, norm_pow]
      exact (mul_le_mul (mul_le_mul hm2 (hS_row_c j) (norm_nonneg _) zero_le_one) hu'
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have ht2 : ‖m ^ 2 * δ j‖ ≤ Δ + c₃ / (N : ℝ) := by
      rw [norm_mul, norm_pow]
      exact (mul_le_mul hm2 (hδ_le j) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have ht3 : ‖m * v j * δ j‖ ≤ Δ + c₃ / (N : ℝ) := by
      rw [norm_mul, norm_mul]
      have hmv : ‖m‖ * ‖v j‖ ≤ 1 :=
        (mul_le_mul hm_lt.le ((hΛ_bd j).trans hΛ1) (norm_nonneg _) zero_le_one).trans_eq (mul_one _)
      exact (mul_le_mul hmv (hδ_le j) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (norm_sub_le _ _).trans (by
      linarith [norm_sub_le (m ^ 2 * (∑ k, (S j k : ℂ) - 1) * u') (m ^ 2 * δ j)])
  have hE_avg_le : ‖E_avg‖ ≤ 2 * (Δ + c₃ / (N : ℝ)) + 4 * (c₃ / (N : ℝ)) * Λ_d + W ^ 2 := by
    rw [show E_avg = (N : ℂ)⁻¹ * ∑ j : Fin N,
      (m ^ 2 * (∑ k : Fin N, (S j k : ℂ) - 1) * v j - m ^ 2 * δ j - m * v j * δ j) +
      m * ((N : ℂ)⁻¹ * ∑ j : Fin N, q j) by
        dsimp only [E_avg]; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring]
    have h1 := norm_avg_fin_le hN _ fun j ↦ hlin_bd j (v j) (hΛ_bd j)
    have h2 : ‖m * ((N : ℂ)⁻¹ * ∑ j : Fin N, q j)‖ ≤ W ^ 2 + 3 * (c₃ / (N : ℝ)) * Λ_d := by
      rw [norm_mul]
      exact (mul_le_mul hm_lt.le havg_q (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (norm_add_le _ _).trans (by linarith)
  have hW_bound : W ≤ W_bd := by
    have hwi₀ : w i₀ - m ^ 2 * Tw i₀ =
        -E_avg + (m ^ 2 * (∑ k : Fin N, (S i₀ k : ℂ) - 1) * v_avg -
          m ^ 2 * δ i₀ - m * v i₀ * δ i₀) + m * q i₀ := by
      have h1 := hpt i₀; rw [← havg_id]; dsimp only [q]; rw [hSv_eq i₀] at h1 ⊢
      nth_rw 1 [show v i₀ = v_avg + w i₀ by dsimp only [w]; ring] at h1; linear_combination h1
    have hlhs : (α / 2) * W ≤ ‖w i₀ - m ^ 2 * Tw i₀‖ := by
      have hrev := norm_sub_norm_le (w i₀) (m ^ 2 * Tw i₀)
      have hm2T : ‖m ^ 2 * Tw i₀‖ ≤ (1 - α / 2) * W := by
        rw [norm_mul, norm_pow]
        exact (mul_le_mul hm2 (hTw_le i₀) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      linarith [hi₀]
    have hrhs : ‖w i₀ - m ^ 2 * Tw i₀‖ ≤ 4 * (Δ + 2 * c₃ / (N : ℝ)) + (α / 4) * W := by
      rw [hwi₀]
      have ht4 : ‖m * q i₀‖ ≤ 4 * Λ_d * W + (c₃ / (N : ℝ)) * Λ_d := by
        rw [norm_mul]
        exact (mul_le_mul hm_lt.le (hq_pt i₀) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (norm_neg E_avg ▸ hE_avg_le) (hlin_bd i₀ v_avg hv_avg_le))) ht4)).trans (by
          have hW2 : W ^ 2 ≤ 2 * Λ_d * W := sq W ▸ mul_le_mul_of_nonneg_right hW_le_2Λ hW_nn
          have h6ΛW : 6 * Λ_d * W ≤ (α / 4) * W := mul_le_mul_of_nonneg_right (by linarith) hW_nn
          linarith [show 6 * (c₃ / (N : ℝ)) * Λ_d ≤ 4 * (c₃ / (N : ℝ)) by
              nlinarith [div_nonneg hc₃ hNpos.le],
            show 2 * c₃ / (N : ℝ) = 2 * (c₃ / (N : ℝ)) by ring])
    dsimp only [W_bd]; rw [div_mul_eq_mul_div, le_div_iff₀ hα_pos]; linarith
  refine ⟨fun i ↦ (show G i i - u = w i by dsimp only [w, v, v_avg]; ring) ▸
      (hw_le i).trans hW_bound, ?_⟩
  have hres_eq : -m * semicircleResidual 0 1 z u = E_avg := by
    rw [← havg_id, semicircleResidual_eq_sub_mul hz u, semicircleStabilityDenom_def]
    push_cast; dsimp only [v_avg]
    linear_combination -v_avg * resolventTransform_semicircleReal_sq_add_mul_add_one hz
  rw [← div_eq_inv_mul, le_div_iff₀ (norm_pos_iff.mpr hm_ne), mul_comm,
    show ‖m‖ * ‖semicircleResidual 0 1 z u‖ = ‖E_avg‖ by rw [← hres_eq, norm_mul, norm_neg]]
  exact hE_avg_le.trans (by gcongr)
/-- **Deterministic vertical continuity bootstrap along a decreasing imaginary-part grid:**
given a decreasing grid `η : ℕ → ℝ` from `η 0 = η_top` down to `η k ≥ η_min` with step `≤ h`
and a conditional Schur-and-off-diagonal implication at every grid point `k ≤ K`, induction
proves the target entrywise and averaged bounds unconditionally at every `k ≤ K`. -/
theorem weak_local_law_vertical_bootstrap {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {S : Matrix (Fin N) (Fin N) ℝ}
    (hS_sym : ∀ i j, S i j = S j i) {c₁ c₃ E₀ η_min η_top h Λ_max Δ Δ_off : ℝ}
    (hc₁ : 0 < c₁) (hc₃ : 0 ≤ c₃) (hS_row : ∀ i, |∑ j, S i j - 1| ≤ c₃ / (N : ℝ))
    (hS_lo : ∀ i j, i ≠ j → c₁ / (N : ℝ) ≤ S i j) (hS_nn : ∀ i j, 0 ≤ S i j)
    (hE₀ : 0 ≤ E₀) (hη_min : 0 < η_min) (hη_le : η_min ≤ η_top) (hh : 0 ≤ h)
    (hN_alpha : (c₃ + 2 * min c₁ (1 / 2)) / (N : ℝ) ≤ min c₁ (1 / 2) / 2)
    (hΛ : 0 ≤ Λ_max) (hΛ_small : Λ_max ≤ min c₁ (1 / 2) / 48) (hΔ : 0 ≤ Δ)
    (htop_Λ : 2 / η_top ≤ Λ_max) (htop_D : 2 / η_top ≤ η_top / 2)
    (hstep_Λ : 2 * h / η_min ^ 2 ≤ Λ_max / 2) (hstep_D : 2 * h / η_min ^ 2 ≤ η_min / 4)
    {E : ℝ} (hE : |E| ≤ E₀) {η : ℕ → ℝ} {K : ℕ} (hη0 : η 0 = η_top)
    (hη_range : ∀ k ≤ K, η_min ≤ η k ∧ η k ≤ η_top)
    (hη_dec : ∀ k < K, η (k + 1) ≤ η k ∧ η k - η (k + 1) ≤ h)
    (hclose : let α := min c₁ (1 / 2)
      let W_bd := (16 / α) * (Δ + 2 * c₃ / (N : ℝ))
      let R := (E₀ + η_top + 2) *
        (2 * (Δ + c₃ / (N : ℝ)) + 4 * (c₃ / (N : ℝ)) * Λ_max + W_bd ^ 2)
      max (5 * Real.sqrt R + W_bd) Δ_off ≤ Λ_max / 2)
    (hgood : ∀ k ≤ K, let z : ℂ := ⟨E, η k⟩
      (∀ i j : Fin N, ‖(A - z • 1)⁻¹ i j -
        (if i = j then resolventTransform (semicircleReal 0 1) z else 0)‖ ≤ Λ_max) →
      (∀ i : Fin N, ‖goeWignerSchurError A S z i‖ ≤ Δ) ∧
        (∀ i j : Fin N, i ≠ j → ‖(A - z • 1)⁻¹ i j‖ ≤ Δ_off)) :
    let α := min c₁ (1 / 2)
    let W_bd := (16 / α) * (Δ + 2 * c₃ / (N : ℝ))
    let R := (E₀ + η_top + 2) *
      (2 * (Δ + c₃ / (N : ℝ)) + 4 * (c₃ / (N : ℝ)) * Λ_max + W_bd ^ 2)
    ∀ k ≤ K, let z : ℂ := ⟨E, η k⟩
      (∀ i j : Fin N, ‖(A - z • 1)⁻¹ i j -
        (if i = j then resolventTransform (semicircleReal 0 1) z else 0)‖ ≤
        max (5 * Real.sqrt R + W_bd) Δ_off) ∧
      ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i) -
        resolventTransform (semicircleReal 0 1) z‖ ≤ 5 * Real.sqrt R := by
  intro α W_bd R
  have hα_pos : 0 < α := lt_min hc₁ (by norm_num); have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hη_pos : 0 < η_top := hη_min.trans_le hη_le; have hW_nn : 0 ≤ W_bd := by positivity
  have hR_nn : 0 ≤ R := mul_nonneg (by linarith) (by positivity)
  have hD_im {z : ℂ} (hz : 0 < z.im) : z.im ≤ ‖semicircleStabilityDenom 0 1 z‖ :=
    (by rw [semicircleStabilityDenom_def]; simp
        linarith [im_resolventTransform_semicircleReal_pos hz] :
      z.im ≤ (semicircleStabilityDenom 0 1 z).im).trans ((le_abs_self _).trans (abs_im_le_norm _))
  let Inv (k : ℕ) : Prop := let z : ℂ := ⟨E, η k⟩
    (∀ i j : Fin N, ‖(A - z • 1)⁻¹ i j -
      (if i = j then resolventTransform (semicircleReal 0 1) z else 0)‖ ≤
      max (5 * Real.sqrt R + W_bd) Δ_off) ∧
    ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i) -
      resolventTransform (semicircleReal 0 1) z‖ ≤ 5 * Real.sqrt R ∧
    (4 * Real.sqrt R < ‖semicircleStabilityDenom 0 1 z‖ →
      ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i) -
        resolventTransform (semicircleReal 0 1) z‖ ≤ 2 * R / ‖semicircleStabilityDenom 0 1 z‖)
  have hstep_pt (k : ℕ) (hk : k ≤ K)
      (hΛk : ∀ i j : Fin N, ‖(A - (⟨E, η k⟩ : ℂ) • 1)⁻¹ i j -
        (if i = j then resolventTransform (semicircleReal 0 1) ⟨E, η k⟩ else 0)‖ ≤ Λ_max)
      (hbr : ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (A - (⟨E, η k⟩ : ℂ) • 1)⁻¹ i i) -
          resolventTransform (semicircleReal 0 1) ⟨E, η k⟩‖ ≤
          ‖semicircleStabilityDenom 0 1 ⟨E, η k⟩‖ / 2 ∨
        ‖semicircleStabilityDenom 0 1 ⟨E, η k⟩‖ ≤ 4 * Real.sqrt R) : Inv k := by
    set z : ℂ := ⟨E, η k⟩; have hzk : 0 < z.im := hη_min.trans_le (hη_range k hk).1
    obtain ⟨hZ, hoff⟩ := hgood k hk hΛk
    obtain ⟨hw_bd, hres_bd⟩ := norm_diag_sub_avg_and_residual_le_of_schur hN hA hS_sym hc₁ hc₃
      hS_row hS_lo hS_nn hzk hN_alpha hΛ hΛ_small (fun i ↦ by simpa using hΛk i i) hZ
    obtain ⟨hu5, huD⟩ := norm_sub_resolventTransform_semicircleReal_dichotomy hzk hR_nn
      (hres_bd.trans (mul_le_mul_of_nonneg_right
        (norm_resolventTransform_semicircleReal_inv_le hE hzk (hη_range k hk).2) (by positivity)))
      hbr
    refine ⟨fun i j ↦ ?_, hu5, huD⟩
    by_cases hij : i = j
    · subst hij; simp only [ite_true]
      exact ((show (A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z =
        ((A - z • 1)⁻¹ i i - (N : ℂ)⁻¹ * ∑ l : Fin N, (A - z • 1)⁻¹ l l) +
        ((N : ℂ)⁻¹ * ∑ l : Fin N, (A - z • 1)⁻¹ l l -
          resolventTransform (semicircleReal 0 1) z) by ring) ▸
        (norm_add_le _ _).trans (add_le_add (hw_bd i) hu5)).trans
        (by rw [add_comm]; exact le_max_left _ _)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, sub_zero]
      exact (hoff i j hij).trans (le_max_right _ _)
  have hind : ∀ k ≤ K, Inv k := by
    intro k; induction k with
    | zero =>
      intro hk0; set z₀ : ℂ := ⟨E, η 0⟩
      have hG0 (i j : Fin N) : ‖(A - z₀ • 1)⁻¹ i j‖ ≤ η_top⁻¹ := by
        simpa [z₀, hη0, abs_of_pos hη_pos] using
          (Matrix.norm_apply_le_l2_opNorm (A - z₀ • 1)⁻¹ i j).trans
            (hA.l2_opNorm_inv_sub_smul_one_le (z := z₀) (by simp [z₀, hη0, hη_pos.ne']))
      have hm0 : ‖resolventTransform (semicircleReal 0 1) z₀‖ ≤ η_top⁻¹ := by
        simpa [z₀, hη0, abs_of_pos hη_pos] using
          norm_resolventTransform_le (μ := semicircleReal 0 1) (z := z₀)
            (by simp [z₀, hη0, hη_pos.ne'])
      have hΛ0 (i j : Fin N) : ‖(A - z₀ • 1)⁻¹ i j -
          (if i = j then resolventTransform (semicircleReal 0 1) z₀ else 0)‖ ≤ Λ_max := by
        split_ifs
        · exact (norm_sub_le _ _).trans (by
            have := add_le_add (hG0 i j) hm0; rw [← two_mul, ← div_eq_mul_inv] at this; linarith)
        · rw [sub_zero]; exact (hG0 i j).trans (by
            have : η_top⁻¹ ≤ 2 / η_top := by rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr hη_pos]
            linarith)
      have hD0 : η_top ≤ ‖semicircleStabilityDenom 0 1 z₀‖ :=
        (by simp [z₀, hη0] : η_top = z₀.im) ▸ hD_im (by simp [z₀, hη0, hη_pos])
      have hu0 : ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z₀ • 1)⁻¹ i i) -
          resolventTransform (semicircleReal 0 1) z₀‖ ≤ 2 / η_top :=
        (norm_sub_le _ _).trans (by
          have := add_le_add (norm_avg_fin_le hN (fun i ↦ (A - z₀ • 1)⁻¹ i i) fun i ↦ hG0 i i) hm0
          rw [← two_mul, ← div_eq_mul_inv] at this; exact this)
      exact hstep_pt 0 hk0 hΛ0 (Or.inl (hu0.trans (htop_D.trans (by linarith))))
    | succ k ih =>
      intro hk1; obtain ⟨hΛk, hu5k, hDk⟩ := ih (Nat.le_of_succ_le hk1)
      set z₁ : ℂ := ⟨E, η k⟩; set z₂ : ℂ := ⟨E, η (k + 1)⟩
      have hz₂ : 0 < z₂.im := hη_min.trans_le (hη_range (k + 1) hk1).1
      have hdiff_z : ‖z₂ - z₁‖ ≤ h := (Complex.norm_le_abs_re_add_abs_im (z₂ - z₁)).trans (by
        simp only [sub_re, sub_im, z₁, z₂, sub_self, abs_zero, zero_add,
          abs_of_nonpos (sub_nonpos.mpr (hη_dec k hk1).1), neg_sub]; exact (hη_dec k hk1).2)
      have hΛ2 (i j : Fin N) : ‖(A - z₂ • 1)⁻¹ i j -
          (if i = j then resolventTransform (semicircleReal 0 1) z₂ else 0)‖ ≤ Λ_max :=
        ((resolvent_lipschitz_transfer hN hA hη_min hh (hη_range k (Nat.le_of_succ_le hk1)).1
          (hη_range (k + 1) hk1).1 hdiff_z (fun a b ↦ (hΛk a b).trans hclose) hu5k).1 i j).trans
          (by linarith)
      refine hstep_pt (k + 1) hk1 hΛ2 ?_
      rcases le_or_gt ‖semicircleStabilityDenom 0 1 z₂‖ (4 * Real.sqrt R) with hsm | hbg
      · exact Or.inr hsm
      · left
        have hD_mono : ‖semicircleStabilityDenom 0 1 z₂‖ ≤ ‖semicircleStabilityDenom 0 1 z₁‖ := by
          rw [show z₂ = (E : ℂ) + (η (k + 1) : ℂ) * I from
            Complex.ext (by simp [z₂]) (by simp [z₂])]
          rw [show z₁ = (E : ℂ) + (η k : ℂ) * I from Complex.ext (by simp [z₁]) (by simp [z₁])]
          exact tw_norm_scStabDen_mono_im₁ E hz₂ (hη_dec k hk1).1
        have hu1 := (hDk (hbg.trans_le hD_mono)).trans
          (div_le_div_of_nonneg_left (by positivity)
            (norm_semicircleStabilityDenom_pos hz₂) hD_mono)
        have h2R_le : 2 * R / ‖semicircleStabilityDenom 0 1 z₂‖ ≤
            ‖semicircleStabilityDenom 0 1 z₂‖ / 8 := by
          rw [div_le_div_iff₀ (norm_semicircleStabilityDenom_pos hz₂) (by norm_num)]
          have hsq := pow_le_pow_left₀ (by positivity) hbg.le 2
          rw [mul_pow, Real.sq_sqrt hR_nn] at hsq; nlinarith
        have hD2_ge : η_min ≤ ‖semicircleStabilityDenom 0 1 z₂‖ :=
          (hη_range (k + 1) hk1).1.trans (hD_im hz₂)
        exact ((resolvent_lipschitz_transfer hN hA hη_min hh
          (hη_range k (Nat.le_of_succ_le hk1)).1 (hη_range (k + 1) hk1).1 hdiff_z hΛk hu1).2).trans
          (by linarith)
  exact fun k hk ↦ ⟨(hind k hk).1, (hind k hk).2.1⟩
end DeterministicBootstrap
/-! ### Uniform Weak Local Semicircle Law for bounded real symmetric Wigner matrices -/
section BoundedWeakLocalLaw
/-- Explicit Schur-fluctuation threshold `Δ(N, c₂, B, η, r)` for the bounded weak local law. -/
def weakLocalSchurThreshold (N : ℕ) (c₂ B η r : ℝ) : ℝ :=
  B + 2 * (c₂ / (N : ℝ)) + c₂ / ((N : ℝ) * η) + r * (B * Real.sqrt c₂ + B ^ 2) +
    (12 * r * (c₂ / (N : ℝ)) * Real.sqrt (3 * (N : ℝ) / η) +
      8 * r ^ ((3 : ℝ) / 2) * B *
        (3 * Real.sqrt c₂ + Real.sqrt ((c₂ / (N : ℝ)) * (6 / η))) + 18 * r ^ 2 * B ^ 2)
/-- Definitional expansion of `ProbabilityTheory.weakLocalSchurThreshold`. -/
theorem weakLocalSchurThreshold_def (N : ℕ) (c₂ B η r : ℝ) :
    weakLocalSchurThreshold N c₂ B η r =
      B + 2 * (c₂ / (N : ℝ)) + c₂ / ((N : ℝ) * η) + r * (B * Real.sqrt c₂ + B ^ 2) +
        (12 * r * (c₂ / (N : ℝ)) * Real.sqrt (3 * (N : ℝ) / η) +
          8 * r ^ ((3 : ℝ) / 2) * B *
            (3 * Real.sqrt c₂ + Real.sqrt ((c₂ / (N : ℝ)) * (6 / η))) + 18 * r ^ 2 * B ^ 2) := (rfl)
private lemma weakLocalSchurThreshold_nonneg {N : ℕ} {c₂ B η r : ℝ} (hc₂ : 0 ≤ c₂) (hB : 0 ≤ B)
    (hη : 0 ≤ η) (hr : 0 ≤ r) : 0 ≤ weakLocalSchurThreshold N c₂ B η r := by
  rw [weakLocalSchurThreshold_def]; positivity
private lemma weakLocalSchurThreshold_anti_im {N : ℕ} {c₂ B η₁ η₂ r : ℝ} (hc₂ : 0 ≤ c₂)
    (hB : 0 ≤ B) (hη₁ : 0 < η₁) (hη : η₁ ≤ η₂) (hr : 0 ≤ r) :
    weakLocalSchurThreshold N c₂ B η₂ r ≤ weakLocalSchurThreshold N c₂ B η₁ r := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [weakLocalSchurThreshold_def]
  · rw [weakLocalSchurThreshold_def, weakLocalSchurThreshold_def]; gcongr
private lemma exp_bernstein_le_exp_div_forty {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hr : 1 ≤ r) :
    Real.exp (-(r * (a + b)) ^ 2 / (36 * a ^ 2 + 3 * b * (r * (a + b)))) ≤ Real.exp (-r / 40) := by
  refine Real.exp_le_exp.mpr ?_; rw [neg_div, neg_div]; refine neg_le_neg ?_
  set u := a + b; have hu : 0 < u := by positivity
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 40) (by positivity)]
  have ha2 : a ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ ha (le_add_of_nonneg_right hb.le) 2
  have hbu : b * u ≤ u ^ 2 := sq u ▸ mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) hu.le
  nlinarith [sq_nonneg u, mul_le_mul_of_nonneg_right hr (sq_nonneg u),
    show (r * (a + b)) ^ 2 = r ^ 2 * u ^ 2 by dsimp only [u]; ring,
    show 3 * b * (r * (a + b)) = 3 * r * (b * u) by dsimp only [u]; ring]
private theorem measureReal_weak_local_law_point_bad_le_aux {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 0 < N) {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ B Λ_max r : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hreal : IsRealSymmetricEnsemble H) (hB : 0 ≤ B)
    (hbound : ∀ ω (i j : Fin N), ‖H ω i j‖ ≤ B) (hΛ_half : Λ_max ≤ 1 / 2) (hr : 1 ≤ r)
    {z : ℂ} (hz : 0 < z.im)
    (hΛ_m : z.im ≤ 1 → Λ_max ≤ ‖resolventTransform (semicircleReal 0 1) z‖ / 2) :
    let S : Matrix (Fin N) (Fin N) ℝ := fun a b ↦ ∫ ω, ‖H ω a b‖ ^ 2 ∂P
    let Δ_off : ℝ := 2 * r * (Real.sqrt (c₂ / ((N : ℝ) * z.im)) + B)
    P.real {ω | (∀ i j : Fin N, ‖(H ω - z • 1)⁻¹ i j -
          (if i = j then resolventTransform (semicircleReal 0 1) z else 0)‖ ≤ Λ_max) ∧
        ((∃ i : Fin N, weakLocalSchurThreshold N c₂ B z.im r < ‖goeWignerSchurError (H ω) S z i‖) ∨
          (∃ i j : Fin N, i ≠ j ∧ Δ_off < ‖(H ω - z • 1)⁻¹ i j‖))} ≤
      16 * (N : ℝ) ^ 2 * Real.exp (-r / 40) := by
  intro S Δ_off; have hW_def := hW; rw [isAsymptoticWignerMatrix_def] at hW_def
  obtain ⟨hc₁, hc₁₂, _, hherm, _, hindep, _, _, _, _, hvar⟩ := hW_def
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₁₂; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; have hr0 : 0 ≤ r := by linarith
  rcases hB.eq_or_lt with rfl | hB_pos
  · have hH0 (ω : Ω) (a b : Fin N) : H ω a b = 0 := norm_le_zero_iff.mp (hbound ω a b)
    have hS0 (a b : Fin N) : S a b = 0 := by simp [S, hH0]
    have hΔs := weakLocalSchurThreshold_nonneg (N := N) hc₂_pos.le le_rfl hz.le hr0
    refine (measureReal_mono (s₂ := ∅) fun ω hω ↦ ?_).trans (by rw [measureReal_empty]; positivity)
    simp only [mem_ofPred_eq] at hω; rcases hω.2 with ⟨i, hi⟩ | ⟨i, j, hij, h⟩
    · rw [show goeWignerSchurError (H ω) S z i = 0 by
        rw [goeWignerSchurError_def, offDiagQuadForm_def]; simp [hH0, hS0], norm_zero] at hi
      linarith
    · rw [inv_sub_smul_one_apply_offDiag_eq (hherm ω) hz.ne' j i hij] at h
      simp [hH0] at h; linarith [show 0 ≤ Δ_off by positivity]
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_lt : ‖m‖ < 1 := tw_norm_resTrans_sc_lt_one₁ hz
  set t_d : ℝ := r * (B * Real.sqrt c₂ + B ^ 2)
  set t_off : ℝ := r * (Real.sqrt (c₂ / ((N : ℝ) * z.im)) + B)
  set T_off : ℝ := 12 * r * (c₂ / (N : ℝ)) * Real.sqrt ((N : ℝ) * 3 / z.im) +
    8 * r ^ ((3 : ℝ) / 2) * B *
      (Real.sqrt c₂ * 3 + Real.sqrt ((c₂ / (N : ℝ)) * (2 * 3 / z.im))) + 6 * r ^ 2 * B ^ 2 * 3
  let Gi (i : Fin N) (ω : Ω) :=
    ((H ω).submatrix ((↑) : {a // a ≠ i} → Fin N) ((↑) : {a // a ≠ i} → Fin N) - z • 1)⁻¹
  have hminor (ω : Ω) (hΛ : ∀ a b : Fin N, ‖(H ω - z • 1)⁻¹ a b -
        (if a = b then m else 0)‖ ≤ Λ_max) (i : Fin N) :
      (∀ a b : Fin N, ‖(H ω - z • 1)⁻¹ a b‖ ≤ 3 / 2) ∧ (∀ k l : {a // a ≠ i}, ‖Gi i ω k l‖ ≤ 3) ∧
      (∀ k : {a // a ≠ i}, (Gi i ω k k).im ≤ 3) ∧
      (∑ k : {a // a ≠ i}, (Gi i ω k k).im ≤ (N : ℝ) * 3) := by
    set G := (H ω - z • 1)⁻¹
    have hG_bd (a b : Fin N) : ‖G a b‖ ≤ 3 / 2 := by
      have h := hΛ a b; by_cases hab : a = b
      · subst hab; simp only [↓reduceIte] at h; linarith [norm_sub_norm_le (G a a) m]
      · simp only [hab, ↓reduceIte, sub_zero] at h; linarith
    have hGi_bd (k l : {a // a ≠ i}) : ‖Gi i ω k l‖ ≤ 3 := by
      rcases le_or_gt z.im 1 with hzm | hzm
      · have hGii_lo : ‖m‖ / 2 ≤ ‖G i i‖ := by
          have h := hΛ i i; simp only [↓reduceIte] at h; rw [norm_sub_rev] at h
          linarith [norm_sub_norm_le m (G i i), hΛ_m hzm]
        have heq : Gi i ω k l = G k.1 l.1 - G k.1 i * G i l.1 / G i i := by
          linear_combination -((hherm ω).inv_sub_smul_one_sub_minor_apply_eq hz.ne' i k l)
        have hfrac : ‖G k.1 i * G i l.1 / G i i‖ ≤ 1 / 2 := by
          rw [norm_div, norm_mul,
            div_le_iff₀ (norm_pos_iff.mpr ((hherm ω).inv_sub_smul_one_apply_self_ne_zero hz.ne' i))]
          linarith [mul_le_mul ((by simpa [k.2] using hΛ k.1 i : ‖G k.1 i‖ ≤ Λ_max).trans
            (hΛ_m hzm)) ((by simpa [l.2.symm] using hΛ i l.1 : ‖G i l.1‖ ≤ Λ_max).trans hΛ_half)
            (norm_nonneg _) (by positivity)]
        rw [heq]; exact (norm_sub_le _ _).trans (by linarith [hG_bd k.1 l.1])
      · have h1 : ‖Gi i ω k l‖ ≤ z.im⁻¹ := by
          simpa [Gi, abs_of_pos hz] using (Matrix.norm_apply_le_l2_opNorm (Gi i ω) k l).trans
            (((hherm ω).submatrix _).l2_opNorm_inv_sub_smul_one_le (z := z) hz.ne')
        linarith [inv_le_one_of_one_le₀ hzm.le]
    have him_bd (k : {a // a ≠ i}) : (Gi i ω k k).im ≤ 3 :=
      ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hGi_bd k k)
    have hcard : (Fintype.card {a // a ≠ i} : ℝ) ≤ N := by
      exact_mod_cast (Fintype.card_subtype_le fun a : Fin N ↦ a ≠ i).trans_eq (Fintype.card_fin N)
    exact ⟨hG_bd, hGi_bd, him_bd, (Finset.sum_le_sum fun k _ ↦ him_bd k).trans (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith)⟩
  let BS (i : Fin N) : Set Ω :=
    {ω | (∀ k : {a // a ≠ i}, ‖Gi i ω k k‖ ≤ 3) ∧ (∀ k l : {a // a ≠ i}, k ≠ l → ‖Gi i ω k l‖ ≤ 3) ∧
      (∀ k : {a // a ≠ i}, (Gi i ω k k).im ≤ 3) ∧
      (∑ k : {a // a ≠ i}, (Gi i ω k k).im ≤ (N : ℝ) * 3) ∧
      (t_d ≤ ‖∑ k : {a // a ≠ i}, (star (H ω k.1 i) * H ω k.1 i - (S i k.1 : ℂ)) * Gi i ω k k‖ ∨
        T_off < ‖offDiagQuadForm (Gi i ω) (fun k _ ↦ H ω k.1 i) ()‖)}
  let BO (p : Σ j : Fin N, {a // a ≠ j}) : Set Ω :=
    {ω | (∀ k : {a // a ≠ p.1}, ‖Gi p.1 ω p.2 k‖ ≤ 3) ∧ (Gi p.1 ω p.2 p.2).im ≤ 3 ∧
      t_off ≤ ‖∑ k : {a // a ≠ p.1}, Gi p.1 ω p.2 k * H ω k.1 p.1‖}
  have hsub : {ω | (∀ i j : Fin N, ‖(H ω - z • 1)⁻¹ i j - (if i = j then m else 0)‖ ≤ Λ_max) ∧
      ((∃ i : Fin N, weakLocalSchurThreshold N c₂ B z.im r < ‖goeWignerSchurError (H ω) S z i‖) ∨
        (∃ i j : Fin N, i ≠ j ∧ Δ_off < ‖(H ω - z • 1)⁻¹ i j‖))} ⊆
      (⋃ i : Fin N, BS i) ∪ (⋃ p : Σ j : Fin N, {a // a ≠ j}, BO p) := by
    intro ω ⟨hΛ, hbad⟩; simp only [mem_union, mem_iUnion]
    rcases hbad with ⟨i, hi⟩ | ⟨i, j, hij, h⟩
    · left; refine ⟨i, ?_⟩
      obtain ⟨hG_bd, hGi_bd, him_bd, hsum_bd⟩ := hminor ω hΛ i
      refine ⟨fun k ↦ hGi_bd k k, fun k l _ ↦ hGi_bd k l, him_bd, hsum_bd, ?_⟩
      by_contra hnot; push Not at hnot
      have hS_nn (a b : Fin N) : 0 ≤ S a b := integral_nonneg fun _ ↦ sq_nonneg _
      have hS_ii : ‖(S i i : ℂ) * (H ω - z • 1)⁻¹ i i‖ ≤ 2 * (c₂ / (N : ℝ)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS_nn i i)]
        linarith [mul_le_mul (hvar i i) (hG_bd i i) (norm_nonneg _)
          (div_nonneg hc₂_pos.le hNpos.le), div_nonneg hc₂_pos.le hNpos.le]
      have hward := norm_sum_variance_minor_sub_le (hherm ω) S hc₂_pos.le i
        (fun k _ ↦ hS_nn i k) (fun k _ ↦ hvar i k) hz
      have htri : ‖goeWignerSchurError (H ω) S z i‖ ≤ B + 2 * (c₂ / (N : ℝ)) +
          c₂ / ((N : ℝ) * z.im) + t_d + T_off := by
        rw [goeWignerSchurError_def]
        exact ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)).trans
          (by linarith [hbound ω i i, hS_ii, hward, hnot.1, hnot.2])
      have hT_eq : B + 2 * (c₂ / (N : ℝ)) + c₂ / ((N : ℝ) * z.im) + t_d + T_off =
          weakLocalSchurThreshold N c₂ B z.im r := by
        rw [weakLocalSchurThreshold_def]; dsimp only [t_d, T_off]
        rw [show (N : ℝ) * 3 = 3 * (N : ℝ) by ring,
          show Real.sqrt c₂ * 3 = 3 * Real.sqrt c₂ by ring, show (2 : ℝ) * 3 = 6 by norm_num]; ring
      linarith
    · right; refine ⟨⟨j, ⟨i, hij⟩⟩, ?_⟩
      obtain ⟨hG_bd, hGi_bd, him_bd, _⟩ := hminor ω hΛ j
      refine ⟨fun k ↦ hGi_bd ⟨i, hij⟩ k, him_bd ⟨i, hij⟩, ?_⟩
      have hnorm : ‖(H ω - z • 1)⁻¹ i j‖ ≤
          2 * ‖∑ k : {a // a ≠ j}, Gi j ω ⟨i, hij⟩ k * H ω k.1 j‖ := by
        rw [inv_sub_smul_one_apply_offDiag_eq (hherm ω) hz.ne' j i hij, norm_mul, norm_neg]
        exact mul_le_mul_of_nonneg_right ((hG_bd j j).trans (by norm_num)) (norm_nonneg _)
      linarith [show Δ_off = 2 * t_off by dsimp only [Δ_off, t_off]; ring]
  have hBS (i : Fin N) : P.real (BS i) ≤ 12 * (N : ℝ) * Real.exp (-r / 40) := by
    have h3 : (0 : ℝ) ≤ 3 := by norm_num
    have h1 := measureReal_schur_quad_parts_gt_le (Γ_im := 3) hW hreal hB h3 h3 h3
      (by positivity : 0 ≤ t_d) hr0 hbound hz i
    have hexp1 := exp_bernstein_le_exp_div_forty (a := B * Real.sqrt c₂) (b := B ^ 2)
      (by positivity) (by positivity) hr
    rw [show 36 * (B * Real.sqrt c₂) ^ 2 + 3 * B ^ 2 * (r * (B * Real.sqrt c₂ + B ^ 2)) =
      4 * c₂ * B ^ 2 * 3 ^ 2 + B ^ 2 * 3 * t_d by
        rw [mul_pow, Real.sq_sqrt hc₂_pos.le]; dsimp only [t_d]; ring] at hexp1
    exact h1.trans (by nlinarith [Real.exp_pos (-r / 40),
      Real.exp_le_exp.mpr (by linarith : -r ≤ -r / 40)])
  have hBO (p : Σ j : Fin N, {a // a ≠ j}) : P.real (BO p) ≤ 4 * Real.exp (-r / 40) :=
    (measureReal_offDiag_linearForm_ge_le hW hreal hB (by norm_num : (0 : ℝ) ≤ 3)
      (by positivity : 0 ≤ t_off) hbound hz p.1 p.2.1 p.2.2).trans
      (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (by
        rw [neg_div, neg_div]
        refine neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_)
        rw [Real.sq_sqrt (by positivity)]; dsimp only [t_off]
        linarith [show 4 * (c₂ / (N : ℝ)) * (3 / z.im) = 12 * (c₂ / ((N : ℝ) * z.im)) by ring,
          show 0 ≤ c₂ / ((N : ℝ) * z.im) by positivity])).trans
        (exp_bernstein_le_exp_div_forty (a := Real.sqrt (c₂ / ((N : ℝ) * z.im))) (b := B)
          (Real.sqrt_nonneg _) hB_pos hr)) (by norm_num))
  refine ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans ?_
  have hsum1 : P.real (⋃ i : Fin N, BS i) ≤ 12 * (N : ℝ) ^ 2 * Real.exp (-r / 40) :=
    (measureReal_iUnion_fintype_le BS).trans ((Finset.sum_le_sum fun i _ ↦ hBS i).trans (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring_nf; rfl))
  have hsum2 : P.real (⋃ p : Σ j : Fin N, {a // a ≠ j}, BO p) ≤
      4 * (N : ℝ) ^ 2 * Real.exp (-r / 40) := by
    refine (measureReal_iUnion_fintype_le BO).trans ((Finset.sum_le_sum fun p _ ↦ hBO p).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (Σ j : Fin N, {a // a ≠ j}) : ℝ) ≤ (N : ℝ) ^ 2 := by
      exact_mod_cast (Fintype.card_sigma.trans_le ((Finset.sum_le_sum fun j _ ↦
        (Fintype.card_subtype_le fun a : Fin N ↦ a ≠ j).trans_eq (Fintype.card_fin N)).trans_eq
        (by simp [smul_eq_mul, sq])))
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
  linarith
/-- **Single-point conditional probabilistic estimate for bounded real symmetric Wigner matrices:**
at any `z` (`|z.re| ≤ E₀`, `0 < z.im ≤ η_top`), if `Λ_max ≤ min (1/2) ((E₀ + η_top + 2)⁻¹ / 2)`
and `1 ≤ r`, then the event where `∀ i j, ‖G_{ij} - δ_{ij} m_sc‖ ≤ Λ_max` holds while either some
`‖goeWignerSchurError H S z i‖ > weakLocalSchurThreshold N c₂ B z.im r` or some off-diagonal
`‖G_{ij}‖ > 2 * r * (√(c₂ / (N * z.im)) + B)` has probability `≤ 16 * N ^ 2 * exp (-r / 40)`. -/
theorem measureReal_weak_local_law_point_bad_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 0 < N) {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω}
    {c₁ c₂ c₃ B E₀ η_top Λ_max r : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hreal : IsRealSymmetricEnsemble H) (hB : 0 ≤ B)
    (hbound : ∀ ω (i j : Fin N), ‖H ω i j‖ ≤ B)
    (hΛ_le : Λ_max ≤ min (1 / 2) ((E₀ + η_top + 2)⁻¹ / 2)) (hr : 1 ≤ r)
    {z : ℂ} (hre : |z.re| ≤ E₀) (hz : 0 < z.im) (him : z.im ≤ η_top) :
    let S : Matrix (Fin N) (Fin N) ℝ := fun a b ↦ ∫ ω, ‖H ω a b‖ ^ 2 ∂P
    let Δ_off : ℝ := 2 * r * (Real.sqrt (c₂ / ((N : ℝ) * z.im)) + B)
    P.real {ω | (∀ i j : Fin N, ‖(H ω - z • 1)⁻¹ i j -
          (if i = j then resolventTransform (semicircleReal 0 1) z else 0)‖ ≤ Λ_max) ∧
        ((∃ i : Fin N, weakLocalSchurThreshold N c₂ B z.im r < ‖goeWignerSchurError (H ω) S z i‖) ∨
          (∃ i j : Fin N, i ≠ j ∧ Δ_off < ‖(H ω - z • 1)⁻¹ i j‖))} ≤
      16 * (N : ℝ) ^ 2 * Real.exp (-r / 40) :=
  measureReal_weak_local_law_point_bad_le_aux hN hW hreal hB hbound (hΛ_le.trans (min_le_left _ _))
    hr hz fun _ ↦ (hΛ_le.trans (min_le_right _ _)).trans (div_le_div_of_nonneg_right
      (inv_le_of_inv_le₀ (norm_pos_iff.mpr (resolventTransform_semicircleReal_ne_zero hz))
        (norm_resolventTransform_semicircleReal_inv_le hre hz him)) zero_le_two)
/-- **Uniform Weak Local Semicircle Law for bounded real symmetric asymptotic Wigner matrices:**
on the spectral box `|z.re| ≤ E₀`, `η_min ≤ z.im ≤ η_top` (`10 ≤ η_top`, `0 < η_min ≤ η_top`),
for `r ≥ 1` and step `0 < h` satisfying the explicit threshold conditions below, the probability
that any `z` in the box violates the entrywise or averaged weak local semicircle law is bounded by
`16 * N ^ 2 * (⌈2 E₀ / h⌉₊ + 1) * (⌈(η_top - η_min) / h⌉₊ + 1) * exp (-r / 40)`. -/
theorem weak_local_semicircle_law_bounded {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ B E₀ η_min η_top h r : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hreal : IsRealSymmetricEnsemble H) (hB : 0 ≤ B)
    (hbound : ∀ ω (i j : Fin N), ‖H ω i j‖ ≤ B) (hE₀ : 0 ≤ E₀) (hη_min : 0 < η_min)
    (hη_le : η_min ≤ η_top) (hη_top10 : 10 ≤ η_top) (hh : 0 < h) (hr : 1 ≤ r)
    (hN_alpha : (c₃ + 2 * min c₁ (1 / 2)) / (N : ℝ) ≤ min c₁ (1 / 2) / 2)
    (htop_Λ : 2 / η_top ≤ min (min c₁ (1 / 2) / 48) ((E₀ + 3)⁻¹ / 2))
    (hstep_Λ : 2 * h / η_min ^ 2 ≤ min (min c₁ (1 / 2) / 48) ((E₀ + 3)⁻¹ / 2) / 2)
    (hstep_D : 2 * h / η_min ^ 2 ≤ η_min / 4)
    (hclose : let α := min c₁ (1 / 2)
      let Λ_max := min (α / 48) ((E₀ + 3)⁻¹ / 2)
      let Δ := weakLocalSchurThreshold N c₂ B η_min r
      let Δ_off := 2 * r * (Real.sqrt (c₂ / ((N : ℝ) * η_min)) + B)
      let W_bd := (16 / α) * (Δ + 2 * c₃ / (N : ℝ))
      let R := (E₀ + η_top + 2) *
        (2 * (Δ + c₃ / (N : ℝ)) + 4 * (c₃ / (N : ℝ)) * Λ_max + W_bd ^ 2)
      max (5 * Real.sqrt R + W_bd) Δ_off ≤ Λ_max / 2) :
    let α := min c₁ (1 / 2)
    let Λ_max := min (α / 48) ((E₀ + 3)⁻¹ / 2)
    let Δ := weakLocalSchurThreshold N c₂ B η_min r
    let Δ_off := 2 * r * (Real.sqrt (c₂ / ((N : ℝ) * η_min)) + B)
    let W_bd := (16 / α) * (Δ + 2 * c₃ / (N : ℝ))
    let R := (E₀ + η_top + 2) *
      (2 * (Δ + c₃ / (N : ℝ)) + 4 * (c₃ / (N : ℝ)) * Λ_max + W_bd ^ 2)
    let M_E := Nat.ceil (2 * E₀ / h)
    let M_η := Nat.ceil ((η_top - η_min) / h)
    P.real {ω | ¬ ∀ z : ℂ, |z.re| ≤ E₀ → η_min ≤ z.im → z.im ≤ η_top →
      (∀ i j : Fin N, ‖(H ω - z • 1)⁻¹ i j -
        (if i = j then resolventTransform (semicircleReal 0 1) z else 0)‖ ≤
        max (5 * Real.sqrt R + W_bd) Δ_off + 4 * h / η_min ^ 2) ∧
      ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i) -
        resolventTransform (semicircleReal 0 1) z‖ ≤ 5 * Real.sqrt R + 4 * h / η_min ^ 2} ≤
      16 * (N : ℝ) ^ 2 * ((M_E : ℝ) + 1) * ((M_η : ℝ) + 1) * Real.exp (-r / 40) := by
  intro α Λ_max Δ Δ_off W_bd R M_E M_η
  have hW_def := hW; rw [isAsymptoticWignerMatrix_def] at hW_def
  obtain ⟨hc₁, hc₁₂, hc₃, hherm, _, hindep, _, _, hrow, hlo, _⟩ := hW_def
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hc₂ : 0 ≤ c₂ := hc₁.le.trans hc₁₂; have hα_pos : 0 < α := lt_min hc₁ (by norm_num)
  have hΛ_nn : 0 ≤ Λ_max := le_min (by positivity) (by positivity)
  have hΛ_small : Λ_max ≤ α / 48 := min_le_left _ _
  have hΛ_half : Λ_max ≤ 1 / 2 := hΛ_small.trans (by linarith [min_le_right c₁ (1 / 2)])
  let S : Matrix (Fin N) (Fin N) ℝ := fun a b ↦ ∫ ω, ‖H ω a b‖ ^ 2 ∂P
  have hS_sym (i j : Fin N) : S i j = S j i := integral_congr_ae (ae_of_all P fun ω ↦ by
    dsimp only; rw [← (hherm ω).apply i j, Complex.star_def, Complex.norm_conj])
  have hS_nn (i j : Fin N) : 0 ≤ S i j := integral_nonneg fun _ ↦ sq_nonneg _
  let Eg : Fin (M_E + 1) → ℝ := fun a ↦ min E₀ (-E₀ + (a.1 : ℝ) * h)
  let ηg : ℕ → ℝ := fun k ↦ max η_min (η_top - (k : ℝ) * h)
  have hEg_bd (a : Fin (M_E + 1)) : |Eg a| ≤ E₀ :=
    abs_le.mpr ⟨le_min (by linarith) (by nlinarith [Nat.cast_nonneg (α := ℝ) a.1]), min_le_left _ _⟩
  have hηg_range (k : ℕ) : η_min ≤ ηg k ∧ ηg k ≤ η_top :=
    ⟨le_max_left _ _, max_le hη_le (by nlinarith [Nat.cast_nonneg (α := ℝ) k])⟩
  have hηg_dec (k : ℕ) : ηg (k + 1) ≤ ηg k ∧ ηg k - ηg (k + 1) ≤ h := by
    have hstep : η_top - ((k + 1 : ℕ) : ℝ) * h = (η_top - (k : ℝ) * h) - h := by push_cast; ring
    refine ⟨max_le (le_max_left _ _) ((by linarith : _ ≤ _).trans (le_max_right _ _)), ?_⟩
    rcases le_total η_min (η_top - (k : ℝ) * h) with h1 | h1
    · rw [show ηg k = η_top - (k : ℝ) * h from max_eq_right h1]
      linarith [le_max_right η_min (η_top - ((k + 1 : ℕ) : ℝ) * h)]
    · rw [show ηg k = η_min from max_eq_left h1]
      linarith [le_max_left η_min (η_top - ((k + 1 : ℕ) : ℝ) * h)]
  have hgrid {L x : ℝ} (hx0 : 0 ≤ x) (hxL : x ≤ L) :
      ∃ k : Fin (Nat.ceil (L / h) + 1), |x - min L ((k.1 : ℝ) * h)| ≤ h := by
    let M := Nat.ceil (L / h); let k := min M ⌊x / h⌋₊
    refine ⟨⟨k, Nat.lt_succ_of_le (min_le_left _ _)⟩, ?_⟩
    by_cases hk : ⌊x / h⌋₊ ≤ M
    · have h3 := (le_div_iff₀ hh).mp (min_eq_right hk ▸ Nat.floor_le (div_nonneg hx0 hh.le))
      have h4 := (div_lt_iff₀ hh).mp (min_eq_right hk ▸ Nat.lt_floor_add_one (x / h))
      rw [min_eq_right (h3.trans hxL), abs_of_nonneg (by linarith)]; linarith
    · have hM : L / h ≤ (M : ℝ) := Nat.le_ceil _
      have h1 : (M : ℝ) ≤ x / h :=
        le_trans (by exact_mod_cast (le_of_not_ge hk)) (Nat.floor_le (div_nonneg hx0 hh.le))
      have hEq : x = L :=
        le_antisymm hxL (by linarith [(div_le_div_iff_of_pos_right hh).mp (hM.trans h1)])
      have hge : L ≤ ((⟨k, Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (M + 1)).1 : ℝ) * h := by
        simpa [k, min_eq_left (le_of_not_ge hk)] using (div_le_iff₀ hh).mp hM
      rw [min_eq_left hge, hEq, sub_self, abs_zero]; exact hh.le
  let Bad (p : Fin (M_E + 1) × Fin (M_η + 1)) : Set Ω :=
    let z : ℂ := ⟨Eg p.1, ηg p.2.1⟩
    let Δ_oz : ℝ := 2 * r * (Real.sqrt (c₂ / ((N : ℝ) * z.im)) + B)
    {ω | (∀ i j : Fin N, ‖(H ω - z • 1)⁻¹ i j -
          (if i = j then resolventTransform (semicircleReal 0 1) z else 0)‖ ≤ Λ_max) ∧
        ((∃ i : Fin N, weakLocalSchurThreshold N c₂ B z.im r < ‖goeWignerSchurError (H ω) S z i‖) ∨
          (∃ i j : Fin N, i ≠ j ∧ Δ_oz < ‖(H ω - z • 1)⁻¹ i j‖))}
  have hsub : {ω | ¬ ∀ z : ℂ, |z.re| ≤ E₀ → η_min ≤ z.im → z.im ≤ η_top →
      (∀ i j : Fin N, ‖(H ω - z • 1)⁻¹ i j -
        (if i = j then resolventTransform (semicircleReal 0 1) z else 0)‖ ≤
        max (5 * Real.sqrt R + W_bd) Δ_off + 4 * h / η_min ^ 2) ∧
      ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i) -
        resolventTransform (semicircleReal 0 1) z‖ ≤ 5 * Real.sqrt R + 4 * h / η_min ^ 2} ⊆
      ⋃ p, Bad p := by
    intro ω hω; by_contra hnot; simp only [mem_iUnion, not_exists] at hnot
    apply hω; intro z hre hz_lo hz_hi
    obtain ⟨a, ha⟩ := hgrid (L := 2 * E₀) (x := z.re + E₀)
      (by linarith [(abs_le.mp hre).1]) (by linarith [(abs_le.mp hre).2])
    obtain ⟨b, hb⟩ := hgrid (L := η_top - η_min) (x := η_top - z.im) (by linarith) (by linarith)
    have ha' : |z.re - Eg a| ≤ h := by
      rwa [show z.re - Eg a = z.re + E₀ - min (2 * E₀) ((a.1 : ℝ) * h) by
        dsimp only [Eg]; rcases le_total (2 * E₀) ((a.1 : ℝ) * h) with h1 | h1 <;>
          [rw [min_eq_left h1, min_eq_left (by linarith)];
           rw [min_eq_right h1, min_eq_right (by linarith)]] <;> ring]
    have hb' : |z.im - ηg b.1| ≤ h := by
      rw [show z.im - ηg b.1 = -(η_top - z.im - min (η_top - η_min) ((b.1 : ℝ) * h)) by
        dsimp only [ηg]; rcases le_total (η_top - η_min) ((b.1 : ℝ) * h) with h1 | h1 <;>
          [rw [min_eq_left h1, max_eq_left (by linarith)];
           rw [min_eq_right h1, max_eq_right (by linarith)]] <;> ring, abs_neg]; exact hb
    have hboot := weak_local_law_vertical_bootstrap hN (hherm ω) hS_sym hc₁ hc₃ hrow hlo hS_nn
      hE₀ hη_min hη_le hh.le hN_alpha hΛ_nn hΛ_small
      (weakLocalSchurThreshold_nonneg hc₂ hB hη_min.le (by linarith)) htop_Λ
      (by rw [div_le_div_iff₀ (by linarith) zero_lt_two]; nlinarith) hstep_Λ hstep_D (hEg_bd a)
      (by simp [ηg, hη_le]) (fun k _ ↦ hηg_range k) (fun k _ ↦ hηg_dec k) hclose
      (fun k hk hΛk ↦ by
        have hok := hnot (a, ⟨k, Nat.lt_succ_of_le hk⟩)
        simp only [Bad, mem_ofPred_eq, not_and, not_or, not_exists, not_lt] at hok
        obtain ⟨h1, h2⟩ := hok hΛk; have hk_lo := (hηg_range k).1
        exact ⟨fun i ↦ (h1 i).trans (weakLocalSchurThreshold_anti_im (N := N) hc₂ hB hη_min hk_lo
          (by linarith)), fun i j hij ↦ (h2 i j hij).trans (by gcongr)⟩)
      b.1 (Nat.le_of_lt_succ b.2)
    have hdiff : ‖z - (⟨Eg a, ηg b.1⟩ : ℂ)‖ ≤ 2 * h :=
      (Complex.norm_le_abs_re_add_abs_im _).trans (by simp only [sub_re, sub_im]; linarith)
    simpa only [show 2 * (2 * h) / η_min ^ 2 = 4 * h / η_min ^ 2 by ring] using
      resolvent_lipschitz_transfer hN (hherm ω) hη_min (by positivity : 0 ≤ 2 * h)
        (hηg_range b.1).1 hz_lo hdiff hboot.1 hboot.2
  exact (((measureReal_mono hsub).trans (measureReal_iUnion_fintype_le Bad)).trans
    (Finset.sum_le_sum fun (p : Fin (M_E + 1) × Fin (M_η + 1)) _ ↦
      measureReal_weak_local_law_point_bad_le_aux hN hW hreal hB hbound hΛ_half hr
        (z := ⟨Eg p.1, ηg p.2.1⟩) (hη_min.trans_le (hηg_range p.2.1).1) fun hzm ↦
          (min_le_right _ _).trans (by
            have hz' : 0 < (⟨Eg p.1, ηg p.2.1⟩ : ℂ).im := hη_min.trans_le (hηg_range p.2.1).1
            have hinv := norm_resolventTransform_semicircleReal_inv_le (hEg_bd p.1) hz' hzm
            linarith [inv_le_of_inv_le₀ (norm_pos_iff.mpr
              (resolventTransform_semicircleReal_ne_zero hz')) (by linarith : _ ≤ E₀ + 3)]))).trans
    (by simp [Finset.sum_const, nsmul_eq_mul]; ring_nf; rfl)
end BoundedWeakLocalLaw
end ProbabilityTheory
end
