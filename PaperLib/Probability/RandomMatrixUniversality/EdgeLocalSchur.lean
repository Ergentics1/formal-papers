module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeLocalLdi

/-!
# Block Schur Complement Algebra and Residual Bounds for Edge Ensembles

This file develops the stability, Schur complement, and single-point large deviation ingredients
for truncated block-sparse ensembles satisfying `EdgeEnsembleHyp` (from `EdgeStability.lean`),
using the conditional LDI tail bounds from `EdgeLocalLdi.lean`.

## Main results

- `norm_scStabDenom_mono_im`, `quadratic_stability_step`: monotonicity of the semicircle stability
  denominator in `z.im` and an elementary quadratic stability step.
- `res_offblock_eq_neg_mul`, `minorBdd_of_entrywise_close`: off-block resolvent identity and
  uniform minor resolvent bounds from entrywise proximity to `blockResolvent`.
- `RowL2Bdd`, `prob_compl_rowL2Bdd_le`, `PointGoodLdi`, `prob_compl_pointGoodLdi_le`:
  measurability and tail probability bounds for the off-block row `ℓ²` event and the single-point
  LDI event.
- `block_schur_residual_le`: combined deterministic and LDI bound on the block Schur complement
  residual and off-block resolvent entries.
-/

open MeasureTheory ProbabilityTheory Matrix Complex TauCeti.Probability
open scoped BigOperators NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

public section

/-! ### Section 1: Monotonicity of Stability Denominator, Quadratic Stability, and Schur Algebra -/

/-- The semicircle stability denominator norm `‖2 m_sc(z) + z‖` is nondecreasing in `z.im`
for every fixed real part `E`. -/
theorem norm_scStabDenom_mono_im {E η₁ η₂ : ℝ} (h₁ : 0 < η₁) (h12 : η₁ ≤ η₂) :
    ‖semicircleStabilityDenom 0 1 ⟨E, η₁⟩‖ ≤ ‖semicircleStabilityDenom 0 1 ⟨E, η₂⟩‖ := by
  have h₂ : 0 < η₂ := h₁.trans_le h12
  rw [norm_semicircleStabilityDenom (a := 0) (v := 1) h₁,
    norm_semicircleStabilityDenom (a := 0) (v := 1) h₂]
  simp only [ofReal_zero, sub_zero, NNReal.coe_one, ofReal_one, mul_one]
  refine Real.sqrt_le_sqrt ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_)
  have hsq (η : ℝ) : ‖(⟨E, η⟩ : ℂ) ^ 2 - 4‖ ^ 2 = (E ^ 2 + η ^ 2 - 4) ^ 2 + 16 * η ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [sq, sub_re, sub_im, mul_re, mul_im, re_ofNat, im_ofNat, sub_zero]; ring
  rw [hsq η₁, hsq η₂]
  have hdiff : ((E ^ 2 + η₂ ^ 2 - 4) ^ 2 + 16 * η₂ ^ 2) -
      ((E ^ 2 + η₁ ^ 2 - 4) ^ 2 + 16 * η₁ ^ 2) =
      (η₂ ^ 2 - η₁ ^ 2) * (2 * E ^ 2 + η₂ ^ 2 + η₁ ^ 2 + 8) := by ring
  nlinarith [sq_nonneg E, sq_nonneg η₁, sq_nonneg η₂,
    show 0 ≤ η₂ ^ 2 - η₁ ^ 2 by nlinarith]

/-- Elementary quadratic stability step: if `‖w * (w + a)‖ ≤ (1 / 100) * ‖w‖ ^ 2 + B` (`0 ≤ B`),
then:
1. if `‖a‖ ≤ 8 * √B`, then `‖w‖ ≤ 12 * √B` unconditionally;
2. if `8 * √B < ‖a‖` and `‖w‖ ≤ ‖a‖ / 2`, then `‖w‖ ≤ 2 * √B`. -/
theorem quadratic_stability_step {a w : ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hq : ‖w * (w + a)‖ ≤ (1 / 100) * ‖w‖ ^ 2 + B) :
    (‖a‖ ≤ 8 * Real.sqrt B → ‖w‖ ≤ 12 * Real.sqrt B) ∧
      (8 * Real.sqrt B < ‖a‖ → ‖w‖ ≤ ‖a‖ / 2 → ‖w‖ ≤ 2 * Real.sqrt B) := by
  rw [norm_mul] at hq
  constructor
  · intro ha
    by_contra hgt; push Not at hgt
    have hwa : (1 / 3) * ‖w‖ ≤ ‖w + a‖ := by
      have htri : ‖w‖ - ‖a‖ ≤ ‖w + a‖ := by
        have := norm_sub_le (w + a) a; simpa [add_sub_cancel_right] using this
      linarith
    have h1 : (1 / 3) * ‖w‖ ^ 2 ≤ ‖w‖ * ‖w + a‖ := by
      nlinarith [norm_nonneg w]
    have h2 : (1 / 4) * ‖w‖ ^ 2 ≤ B := by linarith
    have h3 : (12 * Real.sqrt B) ^ 2 < ‖w‖ ^ 2 :=
      pow_lt_pow_left₀ hgt (by positivity) two_ne_zero
    rw [mul_pow, Real.sq_sqrt hB] at h3; linarith
  · intro ha hw
    have hwa : ‖a‖ / 2 ≤ ‖w + a‖ := by
      have htri : ‖a‖ - ‖w‖ ≤ ‖w + a‖ := by
        have := norm_sub_le (w + a) w; simpa [add_sub_cancel_left] using this
      linarith
    have h1 : (‖a‖ / 2) * ‖w‖ ≤ (1 / 100) * ‖w‖ ^ 2 + B :=
      (mul_le_mul_of_nonneg_right hwa (norm_nonneg w)).trans (by linarith)
    have h2 : (1 / 100) * ‖w‖ ^ 2 ≤ (1 / 200) * ‖a‖ * ‖w‖ := by
      nlinarith [norm_nonneg w]
    have h3 : (99 / 200) * ‖a‖ * ‖w‖ ≤ B := by linarith
    rcases eq_or_lt_of_le hB with rfl | hBpos
    · rw [Real.sqrt_zero, mul_zero] at ha ⊢
      nlinarith [norm_nonneg w]
    · have hspos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hBpos
      have hBsq : B = Real.sqrt B * Real.sqrt B := (Real.mul_self_sqrt hB).symm
      nlinarith [norm_nonneg w]

/-- Off-block resolvent formula for any Hermitian matrix `A` (`z.im ≠ 0`) and `C : Finset n`:
`(A - z • 1)⁻¹_{C, Cᶜ} = - (A - z • 1)⁻¹_{C, C} * A_{C, Cᶜ} * (A_{Cᶜ, Cᶜ} - z • 1)⁻¹`. -/
theorem res_offblock_eq_neg_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (C : Finset n)
    {a j : n} (ha : a ∈ C) (hj : j ∉ C) :
    (A - z • 1)⁻¹ a j = - ∑ b : {b // b ∈ C}, (A - z • 1)⁻¹ a b.1 *
      ∑ k : {k // k ∉ C}, A b.1 k.1 *
        (A.submatrix (Subtype.val : {k // k ∉ C} → n)
          (Subtype.val : {k // k ∉ C} → n) - z • 1)⁻¹ k ⟨j, hj⟩ := by
  let R := (A - z • 1)⁻¹
  let R11 : Matrix {b // b ∈ C} {b // b ∈ C} ℂ := R.submatrix Subtype.val Subtype.val
  let R12 : Matrix {b // b ∈ C} {k // k ∉ C} ℂ := R.submatrix Subtype.val Subtype.val
  let A12 : Matrix {b // b ∈ C} {k // k ∉ C} ℂ := A.submatrix Subtype.val Subtype.val
  let A22 : Matrix {k // k ∉ C} {k // k ∉ C} ℂ := A.submatrix Subtype.val Subtype.val - z • 1
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp
    (hA.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hu22 := (Matrix.isUnit_iff_isUnit_det _).mp
    ((hA.submatrix (Subtype.val : {k // k ∉ C} → n)).isUnit_sub_smul_one_of_im_ne_zero
      (by simpa using hz))
  have hmul := Matrix.nonsing_inv_mul (A - z • 1) hu
  have hblk : R11 * A12 + R12 * A22 = 0 := by
    ext x y
    have h := congrFun (congrFun hmul x.1) y.1
    have hne : x.1 ≠ y.1 := fun heq ↦ y.2 (heq ▸ x.2)
    rw [Matrix.mul_apply, Matrix.one_apply_ne hne, ← Finset.sum_add_sum_compl C,
      ← Finset.sum_coe_sort C, ← Finset.sum_coe_sort Cᶜ] at h
    have h1 : ∑ b : {b // b ∈ C}, R x.1 b.1 * (A - z • 1) b.1 y.1 = (R11 * A12) x y := by
      rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun b _ ↦ by
        simp [R11, A12, show b.1 ≠ y.1 from fun heq ↦ y.2 (heq ▸ b.2)]
    have h2 : ∑ k : {k // k ∈ Cᶜ}, R x.1 k.1 * (A - z • 1) k.1 y.1 = (R12 * A22) x y := by
      rw [Matrix.mul_apply]
      refine Finset.sum_bij (fun k _ ↦ ⟨k.1, Finset.mem_compl.mp k.2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ Subtype.ext (Subtype.mk.inj heq))
        (fun l _ ↦ ⟨⟨l.1, Finset.mem_compl.mpr l.2⟩, Finset.mem_univ _, rfl⟩) fun k _ ↦ by
        simp only [R12, A22, Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply,
          Matrix.one_apply, smul_eq_mul, Subtype.ext_iff]
    rw [h1, h2] at h; exact h
  have hR12 : R12 = -(R11 * (A12 * A22⁻¹)) := by
    have h1 := congrArg (· * A22⁻¹) hblk
    rw [Matrix.add_mul, Matrix.mul_assoc R12 A22, Matrix.mul_nonsing_inv _ hu22,
      Matrix.mul_one, Matrix.zero_mul, Matrix.mul_assoc] at h1
    exact eq_neg_of_add_eq_zero_right h1
  have hentry := congrFun (congrFun hR12 ⟨a, ha⟩) ⟨j, hj⟩
  simpa only [R12, R11, A12, A22, R, Matrix.neg_apply, Matrix.mul_apply, Matrix.submatrix_apply]
    using hentry

/-- Operator norm bound for a small matrix in terms of its max entry norm and cardinality:
`‖A‖ ≤ (Fintype.card n : ℝ) * M` whenever `∀ a b, ‖A a b‖ ≤ M`. -/
private lemma l2_opNorm_le_card_mul_max {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) {M : ℝ} (hM : 0 ≤ M) (hA : ∀ a b, ‖A a b‖ ≤ M) :
    ‖A‖ ≤ (Fintype.card n : ℝ) * M := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A).opNorm_le_bound (by positivity) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hrow (a : n) : ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A x).ofLp a‖ ^ 2 ≤
      (Fintype.card n : ℝ) * M ^ 2 * ∑ b : n, ‖x.ofLp b‖ ^ 2 := by
    have htri : ‖(A *ᵥ x.ofLp) a‖ ≤ ∑ b : n, M * ‖x.ofLp b‖ := by
      rw [Matrix.mulVec, dotProduct]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hA a b) (norm_nonneg _))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
      (fun _ ↦ M) (fun b ↦ ‖x.ofLp b‖)
    calc ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A x).ofLp a‖ ^ 2
        = ‖(A *ᵥ x.ofLp) a‖ ^ 2 := by simp [Matrix.ofLp_toEuclideanCLM]
      _ ≤ (∑ b : n, M * ‖x.ofLp b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ _b : n, M ^ 2) * ∑ b : n, ‖x.ofLp b‖ ^ 2 := hcs
      _ = (Fintype.card n : ℝ) * M ^ 2 * ∑ b : n, ‖x.ofLp b‖ ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
  calc ∑ a : n, ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A x).ofLp a‖ ^ 2
      ≤ ∑ _a : n, ((Fintype.card n : ℝ) * M ^ 2 * ∑ b : n, ‖x.ofLp b‖ ^ 2) :=
        Finset.sum_le_sum fun a _ ↦ hrow a
    _ = (Fintype.card n : ℝ) ^ 2 * M ^ 2 * ∑ b : n, ‖x.ofLp b‖ ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Operator norm bound for a principal submatrix: `‖A.submatrix Subtype.val Subtype.val‖ ≤ ‖A‖`. -/
private lemma l2_opNorm_submatrix_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (C : Finset n) :
    ‖A.submatrix (Subtype.val : {a // a ∈ C} → n) (Subtype.val : {a // a ∈ C} → n)‖ ≤ ‖A‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (Matrix.toEuclideanCLM (n := {a // a ∈ C}) (𝕜 := ℂ) _).opNorm_le_bound (norm_nonneg _)
    fun x ↦ ?_
  let y : EuclideanSpace ℂ n := WithLp.toLp 2 (fun k ↦ if hk : k ∈ C then x.ofLp ⟨k, hk⟩ else 0)
  have hy_norm : ‖y‖ = ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_subset (Finset.subset_univ C) (fun k _ hk ↦ by simp [y, hk]),
      ← Finset.sum_coe_sort C]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [y, a.2]
  have hsub_sq : ‖(Matrix.toEuclideanCLM (n := {a // a ∈ C}) (𝕜 := ℂ)
      (A.submatrix Subtype.val Subtype.val)) x‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc ∑ a : {a // a ∈ C},
          ‖(Matrix.toEuclideanCLM (n := {a // a ∈ C}) (𝕜 := ℂ)
            (A.submatrix Subtype.val Subtype.val) x).ofLp a‖ ^ 2
        = ∑ a : {a // a ∈ C}, ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A y).ofLp a.1‖ ^ 2 :=
          Finset.sum_congr rfl fun a _ ↦ by
            congr 2
            simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
              Matrix.submatrix_apply]
            rw [← Finset.sum_subset (Finset.subset_univ C) (fun k _ hk ↦ by simp [y, hk]),
              ← Finset.sum_coe_sort C]
            exact Finset.sum_congr rfl fun b _ ↦ by simp [y, b.2]
      _ = ∑ k ∈ C, ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A y).ofLp k‖ ^ 2 :=
          Finset.sum_coe_sort C (fun k ↦ ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A y).ofLp k‖ ^ 2)
      _ ≤ ∑ k : n, ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A y).ofLp k‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C) fun _ _ _ ↦ sq_nonneg _
  calc ‖Matrix.toEuclideanCLM (n := {a // a ∈ C}) (𝕜 := ℂ)
        (A.submatrix Subtype.val Subtype.val) x‖
      ≤ ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A y‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsub_sq
    _ ≤ ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A‖ * ‖y‖ :=
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A).le_opNorm y
    _ = ‖A‖ * ‖x‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, hy_norm]

/-- Neumann inverse bound: if `A, B` are invertible and `‖A⁻¹‖ * ‖B - A‖ ≤ 1 / 2`, then
`‖B⁻¹‖ ≤ 2 * ‖A⁻¹‖`. -/
private lemma l2_opNorm_inv_le_two_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : IsUnit A) (hB : IsUnit B) (hsmall : ‖A⁻¹‖ * ‖B - A‖ ≤ 1 / 2) :
    ‖B⁻¹‖ ≤ 2 * ‖A⁻¹‖ := by
  have huA := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have huB := (Matrix.isUnit_iff_isUnit_det _).mp hB
  have hres : B⁻¹ = A⁻¹ - A⁻¹ * (B - A) * B⁻¹ := by
    have hmul : A⁻¹ * (B - A) * B⁻¹ = A⁻¹ - B⁻¹ := by
      calc A⁻¹ * (B - A) * B⁻¹ = (A⁻¹ * B - A⁻¹ * A) * B⁻¹ := by rw [Matrix.mul_sub]
        _ = A⁻¹ * B * B⁻¹ - A⁻¹ * A * B⁻¹ := Matrix.sub_mul _ _ _
        _ = A⁻¹ * (B * B⁻¹) - (A⁻¹ * A) * B⁻¹ := by rw [Matrix.mul_assoc]
        _ = A⁻¹ - B⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ huB, Matrix.mul_one, Matrix.nonsing_inv_mul _ huA,
              Matrix.one_mul]
    rw [hmul, sub_sub_cancel]
  have hsub : ‖B⁻¹‖ ≤ ‖A⁻¹‖ + ‖A⁻¹ * (B - A) * B⁻¹‖ := by
    conv_lhs => rw [hres]
    exact norm_sub_le A⁻¹ (A⁻¹ * (B - A) * B⁻¹)
  have hm1 : ‖A⁻¹ * (B - A) * B⁻¹‖ ≤ ‖A⁻¹ * (B - A)‖ * ‖B⁻¹‖ := Matrix.l2_opNorm_mul _ _
  have hm2 : ‖A⁻¹ * (B - A)‖ ≤ ‖A⁻¹‖ * ‖B - A‖ := Matrix.l2_opNorm_mul _ _
  have hm3 : ‖A⁻¹ * (B - A)‖ * ‖B⁻¹‖ ≤ (‖A⁻¹‖ * ‖B - A‖) * ‖B⁻¹‖ :=
    mul_le_mul_of_nonneg_right hm2 (norm_nonneg _)
  nlinarith [norm_nonneg B⁻¹]

private lemma twoStepAdj_of_mem_comp {N : ℕ} {T : Finset (Fin N × Fin N)} {i a : Fin N}
    (ha : a ∈ comp T i) : twoStepAdj T i a := by
  rw [comp_def, Finset.mem_filter] at ha; exact ha.2

private lemma continuous_hermOfCoord_apply {N : ℕ} (a b : Fin N) :
    Continuous (fun g : Fin N × Fin N → ℝ ↦ hermOfCoord g a b) := by
  have heq : (fun g : Fin N × Fin N → ℝ ↦ hermOfCoord g a b) =
      if a < b then fun g ↦ (g (a, b) : ℂ) + Complex.I * (g (b, a) : ℂ)
      else if a = b then fun g ↦ (g (a, a) : ℂ)
      else fun g ↦ (g (b, a) : ℂ) - Complex.I * (g (a, b) : ℂ) := by
    funext g; rw [hermOfCoord_def]; split_ifs <;>
      apply Complex.ext <;> simp
  rw [heq]; split_ifs
  · exact (Complex.continuous_ofReal.comp (continuous_apply _)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply _)))
  · exact Complex.continuous_ofReal.comp (continuous_apply _)
  · exact (Complex.continuous_ofReal.comp (continuous_apply _)).sub
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply _)))

/-- From the weighted entrywise proximity `∀ i j, z.re * ‖G i j - M i j‖ ≤ 1 / 50` (with
`‖E.blockTotal g‖ ≤ 1 / 8`, `3 / 2 ≤ z.re`, `0 < z.im ≤ 2`), we uniformly deduce for every
component `C = comp E.T i`:
1. `‖G_{C, C}‖ ≤ 4 / z.re`,
2. `‖(G_{C, C})⁻¹‖ ≤ 10 * z.re`,
3. `g ∈ MinorBdd E z C (4 / z.re) (4 / z.re)`. -/
theorem minorBdd_of_entrywise_close {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {g : Fin N × Fin N → ℝ}
    (hB_op : ‖E.blockTotal g‖ ≤ 1 / 8) {z : ℂ} (hre : 3 / 2 ≤ z.re) (hz : 0 < z.im)
    (hz2 : z.im ≤ 2)
    (hclose : ∀ a b : Fin N,
      z.re * ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤ 1 / 50) (i : Fin N) :
    let C := comp E.T i
    let GC := (E.res g z).submatrix (Subtype.val : {a // a ∈ C} → Fin N)
      (Subtype.val : {a // a ∈ C} → Fin N)
    ‖GC‖ ≤ 4 / z.re ∧ ‖GC⁻¹‖ ≤ 10 * z.re ∧ g ∈ MinorBdd E z C (4 / z.re) (4 / z.re) := by
  intro C GC
  have hzre_pos : 0 < z.re := by linarith
  have hcard : (Fintype.card {a // a ∈ C} : ℝ) ≤ 3 := by
    have h1 : Fintype.card {a // a ∈ C} = C.card := Fintype.card_coe C
    rw [h1]; exact_mod_cast card_comp_le_three_of_goodGraph E.hT i
  set M := blockResolvent (E.blockTotal g) z
  let MC : Matrix {a // a ∈ C} {a // a ∈ C} ℂ := M.submatrix Subtype.val Subtype.val
  have heq_rel := equivalence_twoStepAdj_of_goodGraph E.hT
  have hM_op : ‖M‖ ≤ 3 / z.re :=
    l2_opNorm_blockResolvent_le_div_re (E.isHermitian_blockTotal g) hB_op hre hz
  have hMC_op : ‖MC‖ ≤ 3 / z.re := (l2_opNorm_submatrix_le M C).trans hM_op
  have hdiff_pt (a b : Fin N) : ‖E.res g z a b - M a b‖ ≤ 1 / (50 * z.re) := by
    have h1 := hclose a b
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 50 * z.re)]; linarith
  have hdiff_op : ‖GC - MC‖ ≤ 3 / (50 * z.re) := by
    refine (l2_opNorm_le_card_mul_max (GC - MC) (by positivity) fun a b ↦ hdiff_pt a.1 b.1).trans ?_
    calc (Fintype.card {a // a ∈ C} : ℝ) * (1 / (50 * z.re))
        ≤ 3 * (1 / (50 * z.re)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 3 / (50 * z.re) := by ring
  have hGC_op : ‖GC‖ ≤ 4 / z.re := by
    have h1 : GC = MC + (GC - MC) := (add_sub_cancel _ _).symm
    rw [h1]
    refine (norm_add_le _ _).trans ((add_le_add hMC_op hdiff_op).trans ?_)
    have : 3 / z.re + 3 / (50 * z.re) = (153 / 50) / z.re := by
      field_simp [hzre_pos.ne']; ring
    rw [this]; exact div_le_div_of_nonneg_right (by norm_num) hzre_pos.le
  have hB_blk : ∀ a ∈ C, ∀ b ∉ C, E.blockTotal g a b = 0 := fun a ha b hb ↦
    E.blockTotal_eq_zero_of_not_twoStepAdj g fun hab ↦ hb (by
      change b ∈ comp E.T i; rw [comp_def, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, heq_rel.trans (twoStepAdj_of_mem_comp ha) hab⟩)
  have hMC_eq : MC = blockResolvent ((E.blockTotal g).submatrix
      (Subtype.val : {a // a ∈ C} → Fin N) Subtype.val) z :=
    blockResolvent_submatrix_eq (E.isHermitian_blockTotal g) C hB_blk hz
  have huMC : IsUnit MC := by
    rw [hMC_eq, blockResolvent_def]
    exact Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_sub_blockResolvent_shift
      ((E.isHermitian_blockTotal g).submatrix _) hz)
  have huGC : IsUnit GC := by
    dsimp only [GC]; rw [E.res_def]
    exact isUnit_submatrix_inv_sub_smul_one (E.isHermitian_mat g) hz.ne' C
  have hMC_inv_eq : MC⁻¹ = (E.blockTotal g).submatrix
      (Subtype.val : {a // a ∈ C} → Fin N) Subtype.val -
      (z + resolventTransform (semicircleReal 0 1) z) • 1 := by
    rw [hMC_eq, blockResolvent_def]
    exact Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_sub_blockResolvent_shift ((E.isHermitian_blockTotal g).submatrix _) hz))
  have hMC_inv_op : ‖MC⁻¹‖ ≤ 5 * z.re := by
    rw [hMC_inv_eq]
    have hBsub : ‖(E.blockTotal g).submatrix (Subtype.val : {a // a ∈ C} → Fin N) Subtype.val‖ ≤
        1 / 8 := (l2_opNorm_submatrix_le _ C).trans hB_op
    have hzm : ‖z + resolventTransform (semicircleReal 0 1) z‖ ≤ z.re + 3 := by
      have hz_le : ‖z‖ ≤ z.re + z.im := by
        have h1 := Complex.norm_le_abs_re_add_abs_im z
        rwa [abs_of_pos hzre_pos, abs_of_pos hz] at h1
      have hm1 : ‖resolventTransform (semicircleReal 0 1) z‖ ≤ 1 :=
        (edge_norm_resolventTransform_semicircleReal_lt_one hz).le
      exact (norm_add_le _ _).trans (by linarith)
    have h1_op : ‖(1 : Matrix {a // a ∈ C} {a // a ∈ C} ℂ)‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM]
      refine (Matrix.toEuclideanCLM (n := {a // a ∈ C}) (𝕜 := ℂ) 1).opNorm_le_bound zero_le_one
        fun x ↦ by
          rw [one_mul]; refine le_of_eq (congrArg norm (by ext a; simp))
    calc ‖(E.blockTotal g).submatrix (Subtype.val : {a // a ∈ C} → Fin N) Subtype.val -
          (z + resolventTransform (semicircleReal 0 1) z) • 1‖
        ≤ ‖(E.blockTotal g).submatrix (Subtype.val : {a // a ∈ C} → Fin N) Subtype.val‖ +
          ‖(z + resolventTransform (semicircleReal 0 1) z) •
            (1 : Matrix {a // a ∈ C} {a // a ∈ C} ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 / 8 + (z.re + 3) * 1 := by
          rw [norm_smul]
          exact add_le_add hBsub (mul_le_mul hzm h1_op (norm_nonneg _) (by linarith))
      _ ≤ 5 * z.re := by linarith
  have hGC_inv_op : ‖GC⁻¹‖ ≤ 10 * z.re := by
    have hsmall : ‖MC⁻¹‖ * ‖GC - MC‖ ≤ 1 / 2 := by
      calc ‖MC⁻¹‖ * ‖GC - MC‖ ≤ (5 * z.re) * (3 / (50 * z.re)) :=
            mul_le_mul hMC_inv_op hdiff_op (norm_nonneg _) (by positivity)
        _ = 3 / 10 := by field_simp [hzre_pos.ne']; ring
        _ ≤ 1 / 2 := by norm_num
    exact (l2_opNorm_inv_le_two_mul huMC huGC hsmall).trans (by linarith)
  have hM_off (a : {a // a ∈ C}) (k : {k // k ∉ C}) :
      M a.1 k.1 = 0 ∧ M k.1 a.1 = 0 := by
    have hna : ¬ twoStepAdj E.T a.1 k.1 := fun h ↦ k.2 (by
      change k.1 ∈ comp E.T i; rw [comp_def, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, heq_rel.trans (twoStepAdj_of_mem_comp a.2) h⟩)
    exact ⟨blockResolvent_apply_eq_zero_of_not_rel heq_rel (E.isHermitian_blockTotal g)
        (fun x y hxy ↦ E.blockTotal_eq_zero_of_not_twoStepAdj g hxy) hz hna,
      blockResolvent_apply_eq_zero_of_not_rel heq_rel (E.isHermitian_blockTotal g)
        (fun x y hxy ↦ E.blockTotal_eq_zero_of_not_twoStepAdj g hxy) hz fun h ↦
          hna (heq_rel.symm h)⟩
  have hmin_diff (k l : {k // k ∉ C}) :
      ‖((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N) Subtype.val - z • 1)⁻¹ k l -
        E.res g z k.1 l.1‖ ≤ 90 / (2500 * z.re) := by
    have hsub := congrFun (congrFun (submatrix_inv_sub_smul_one_sub_minor
      (E.isHermitian_mat g) hz.ne' C) k) l
    rw [norm_sub_rev]
    have heq : E.res g z k.1 l.1 -
        ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N) Subtype.val - z • 1)⁻¹ k l =
        ∑ a : {a // a ∈ C}, ∑ b : {b // b ∈ C},
          E.res g z k.1 a.1 * GC⁻¹ a b * E.res g z b.1 l.1 := by
      rw [Finset.sum_comm]
      simpa only [GC, E.res_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.submatrix_apply,
        Finset.sum_mul] using hsub
    rw [heq]
    have hpt (a b : {a // a ∈ C}) :
        ‖E.res g z k.1 a.1 * GC⁻¹ a b * E.res g z b.1 l.1‖ ≤
          (1 / (50 * z.re)) * (10 * z.re) * (1 / (50 * z.re)) := by
      rw [norm_mul, norm_mul]
      have hka : ‖E.res g z k.1 a.1‖ ≤ 1 / (50 * z.re) := by
        simpa [(hM_off a k).2] using hdiff_pt k.1 a.1
      have hbl : ‖E.res g z b.1 l.1‖ ≤ 1 / (50 * z.re) := by
        simpa [(hM_off b l).1] using hdiff_pt b.1 l.1
      have hinv : ‖GC⁻¹ a b‖ ≤ 10 * z.re :=
        (Matrix.norm_apply_le_l2_opNorm GC⁻¹ a b).trans hGC_inv_op
      exact mul_le_mul (mul_le_mul hka hinv (norm_nonneg _) (by positivity)) hbl (norm_nonneg _)
        (by positivity)
    calc ‖∑ a : {a // a ∈ C}, ∑ b : {b // b ∈ C},
            E.res g z k.1 a.1 * GC⁻¹ a b * E.res g z b.1 l.1‖
        ≤ ∑ a : {a // a ∈ C}, ∑ b : {b // b ∈ C},
            ‖E.res g z k.1 a.1 * GC⁻¹ a b * E.res g z b.1 l.1‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
      _ ≤ ∑ _a : {a // a ∈ C}, ∑ _b : {b // b ∈ C},
            ((1 / (50 * z.re)) * (10 * z.re) * (1 / (50 * z.re))) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hpt a b
      _ = (Fintype.card {a // a ∈ C} : ℝ) ^ 2 *
            ((1 / (50 * z.re)) * (10 * z.re) * (1 / (50 * z.re))) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 3 ^ 2 * ((1 / (50 * z.re)) * (10 * z.re) * (1 / (50 * z.re))) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) (by positivity)
      _ = 90 / (2500 * z.re) := by field_simp [hzre_pos.ne']; ring
  have hR_bdd (k l : {k // k ∉ C}) :
      ‖((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N) Subtype.val - z • 1)⁻¹ k l‖ ≤
        4 / z.re := by
    have hG_kl : ‖E.res g z k.1 l.1‖ ≤ 3 / z.re + 1 / (50 * z.re) := by
      have hM_kl : ‖M k.1 l.1‖ ≤ 3 / z.re := (Matrix.norm_apply_le_l2_opNorm M k.1 l.1).trans hM_op
      have h1 : E.res g z k.1 l.1 = M k.1 l.1 + (E.res g z k.1 l.1 - M k.1 l.1) :=
        (add_sub_cancel _ _).symm
      rw [h1]; exact (norm_add_le _ _).trans (add_le_add hM_kl (hdiff_pt k.1 l.1))
    have h1 : ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N) Subtype.val - z • 1)⁻¹ k l =
        E.res g z k.1 l.1 +
          (((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N) Subtype.val - z • 1)⁻¹ k l -
            E.res g z k.1 l.1) := (add_sub_cancel _ _).symm
    rw [h1]
    refine (norm_add_le _ _).trans ((add_le_add hG_kl (hmin_diff k l)).trans ?_)
    have : 3 / z.re + 1 / (50 * z.re) + 90 / (2500 * z.re) = (7640 / 2500) / z.re := by
      field_simp [hzre_pos.ne']; ring
    rw [this]; exact div_le_div_of_nonneg_right (by norm_num) hzre_pos.le
  refine ⟨hGC_op, hGC_inv_op, (mem_minorBdd_iff E z C _ _ g).mpr ⟨fun k ↦ ?_, hR_bdd⟩⟩
  exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (hR_bdd k k))

/-! ### Section 2: Row-Sum Event, Single-Point LDI Event, and Schur Residual Bound -/

/-- The `z`-independent event that every off-block row of `hermOfCoord g` has `ℓ²` norm squared
bounded by `2 * C_v + 1`. -/
def RowL2Bdd {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) : Set (Fin N × Fin N → ℝ) :=
  {g | ∀ (i : Fin N) (a : {a // a ∈ comp E.T i}),
    ∑ k : {k // k ∉ comp E.T i}, ‖hermOfCoord g a.1 k.1‖ ^ 2 ≤ 2 * C_v + 1}

/-- Measurability of `RowL2Bdd E`. -/
theorem measurableSet_rowL2Bdd {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) : MeasurableSet (RowL2Bdd E) := by
  have heq : RowL2Bdd E = ⋂ (i : Fin N) (a : {a // a ∈ comp E.T i}),
      {g | ∑ k : {k // k ∉ comp E.T i}, ‖hermOfCoord g a.1 k.1‖ ^ 2 ≤ 2 * C_v + 1} := by
    ext g; simp [RowL2Bdd]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun a ↦
    measurableSet_le (Finset.measurable_sum _ fun k _ ↦
      ((continuous_norm.comp (continuous_hermOfCoord_apply a.1 k.1)).pow 2).measurable)
      measurable_const

/-- Tail probability bound for `(RowL2Bdd E)ᶜ`. -/
theorem prob_compl_rowL2Bdd_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {m : ℕ} (hm : 1 ≤ m) :
    (Measure.pi E.ν).real (RowL2Bdd E)ᶜ ≤
      3 * (N : ℝ) *
        (8 * (m : ℝ) * (2 * Real.sqrt C_4 / Real.sqrt N +
          18 * (N : ℝ) ^ (-2 * stage2OffExp ε))) ^ (2 * m) := by
  let _ := E.hν_prob
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  let bad (i : Fin N) (a : {a // a ∈ comp E.T i}) : Set (Fin N × Fin N → ℝ) :=
    {g | 2 * C_v + 1 < ∑ k : {k // k ∉ comp E.T i}, ‖hermOfCoord g a.1 k.1‖ ^ 2}
  have hsub : (RowL2Bdd E)ᶜ ⊆ ⋃ (i : Fin N) (a : {a // a ∈ comp E.T i}), bad i a := by
    intro g hg; simp only [Set.mem_compl_iff, RowL2Bdd, Set.mem_ofPred_eq, not_forall, not_le] at hg
    obtain ⟨i, a, ha⟩ := hg
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨a, ha⟩⟩
  have hpair (i : Fin N) (a : {a // a ∈ comp E.T i}) :
      (Measure.pi E.ν).real (bad i a) ≤
        (8 * (m : ℝ) * (2 * Real.sqrt C_4 / Real.sqrt N +
          18 * (N : ℝ) ^ (-2 * stage2OffExp ε))) ^ (2 * m) := by
    let C := comp E.T i
    have hC_v := E.hC_v
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N × Fin N ↦ ℝ) (· ∈ rowCutCoords C)
    set P₁ := Measure.pi (fun p : {p // p ∈ rowCutCoords C} ↦ E.ν p.1)
    have hbad_meas : MeasurableSet (bad i a) :=
      measurableSet_lt measurable_const (Finset.measurable_sum _ fun k _ ↦
        ((continuous_norm.comp (continuous_hermOfCoord_apply a.1 k.1)).pow 2).measurable)
    set b_row : ℝ := (8 * (m : ℝ) * (2 * Real.sqrt C_4 / Real.sqrt N +
      18 * (N : ℝ) ^ (-2 * stage2OffExp ε))) ^ (2 * m)
    have h1 := prob_inter_le_of_fiber (ν := E.ν) (S := rowCutCoords C) (Φ := Set.univ)
      (Bad := bad i a) (δ := b_row) MeasurableSet.univ hbad_meas (fun _ _ _ ↦ Iff.rfl)
      (by positivity) fun g₂ _ ↦ ?_
    · simpa only [Set.univ_inter] using h1
    let μk (k : {k // k ∉ C}) : ℝ := (∫ x, x ^ 2 ∂(E.ν (a.1, k.1))) + ∫ x, x ^ 2 ∂(E.ν (k.1, a.1))
    let Y (k : {k // k ∉ C}) (g₁ : {p // p ∈ rowCutCoords C} → ℝ) : ℂ :=
      ((‖hermOfCoord (e.symm (g₁, g₂)) a.1 k.1‖ ^ 2 - μk k : ℝ) : ℂ)
    have hmom (k : {k // k ∉ C}) := hermOfCoord_cut_moments E g₂ a.2 k.2
    have hμ_sum : ∑ k : {k // k ∉ C}, μk k ≤ 2 * C_v := by
      have hcard : (Fintype.card {k // k ∉ C} : ℝ) ≤ N := by
        have hle : Fintype.card {k // k ∉ C} ≤ Fintype.card (Fin N) := Fintype.card_subtype_le _
        rw [Fintype.card_fin] at hle; exact_mod_cast hle
      calc ∑ k : {k // k ∉ C}, μk k
          ≤ ∑ _k : {k // k ∉ C}, (2 * C_v / N) := Finset.sum_le_sum fun k _ ↦ by
            dsimp only [μk]; rw [← (hmom k).2.2.2.1]; exact (hmom k).2.2.2.2.1
        _ = (Fintype.card {k // k ∉ C} : ℝ) * (2 * C_v / N) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (2 * C_v / N) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 2 * C_v := by field_simp [hNpos.ne']
    have hsub_fiber : {g₁ | e.symm (g₁, g₂) ∈ bad i a} ⊆
        {g₁ | (1 : ℝ) < ‖∑ k : {k // k ∉ C}, (1 : ℂ) * Y k g₁‖} := by
      intro g₁ hg₁
      simp only [Set.mem_ofPred_eq, bad] at hg₁ ⊢
      have hsum : ∑ k : {k // k ∉ C}, (1 : ℂ) * Y k g₁ =
          (((∑ k : {k // k ∉ C}, ‖hermOfCoord (e.symm (g₁, g₂)) a.1 k.1‖ ^ 2) -
            ∑ k : {k // k ∉ C}, μk k : ℝ) : ℂ) := by
        simp only [one_mul, Y, ← Complex.ofReal_sum, Finset.sum_sub_distrib]
      rw [hsum, Complex.norm_real, Real.norm_eq_abs]
      exact (show (1 : ℝ) < _ by linarith).trans_le (le_abs_self _)
    have hindep_Y : iIndepFun Y P₁ :=
      ((iIndepFun_hermOfCoord_cut E C g₂).precomp
        (g := fun k : {k // k ∉ C} ↦ (a, k)) fun _ _ h ↦ (Prod.mk.inj h).2).comp
        (fun k w ↦ ((‖w‖ ^ 2 - μk k : ℝ) : ℂ)) fun _ ↦
        Complex.continuous_ofReal.measurable.comp ((continuous_norm.pow 2).measurable.sub
          measurable_const)
    have hY_meas (k : {k // k ∉ C}) : Measurable (Y k) :=
      Complex.continuous_ofReal.measurable.comp (((hmom k).1.norm.pow_const 2).sub measurable_const)
    have hint_sq (k : {k // k ∉ C}) :
        Integrable (fun g₁ ↦ ‖hermOfCoord (e.symm (g₁, g₂)) a.1 k.1‖ ^ 2) P₁ :=
      Integrable.of_bound ((hmom k).1.norm.pow_const 2).aestronglyMeasurable
        ((3 * (N : ℝ) ^ (-stage2OffExp ε)) ^ 2)
        ((hmom k).2.2.1.mono fun _ h ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) h 2)
    have hint_4 (k : {k // k ∉ C}) :
        Integrable (fun g₁ ↦ ‖hermOfCoord (e.symm (g₁, g₂)) a.1 k.1‖ ^ 4) P₁ :=
      Integrable.of_bound ((hmom k).1.norm.pow_const 4).aestronglyMeasurable
        ((3 * (N : ℝ) ^ (-stage2OffExp ε)) ^ 4)
        ((hmom k).2.2.1.mono fun _ h ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact pow_le_pow_left₀ (norm_nonneg _) h 4)
    have hmu_eq (k : {k // k ∉ C}) :
        ∫ g₁, ‖hermOfCoord (e.symm (g₁, g₂)) a.1 k.1‖ ^ 2 ∂P₁ = μk k := (hmom k).2.2.2.1
    have hY_zero (k : {k // k ∉ C}) : ∫ g₁, Y k g₁ ∂P₁ = 0 := by
      have hsubI : Integrable (fun g₁ ↦ ‖hermOfCoord (e.symm (g₁, g₂)) a.1 k.1‖ ^ 2 - μk k) P₁ :=
        (hint_sq k).sub (integrable_const _)
      have hr := Complex.ofRealCLM.integral_comp_comm hsubI
      change ∫ g₁, Complex.ofRealCLM (‖hermOfCoord (e.symm (g₁, g₂)) a.1 k.1‖ ^ 2 - μk k) ∂P₁ = 0
      rw [hr, integral_sub (hint_sq k) (integrable_const _), integral_const, probReal_univ,
        one_smul, hmu_eq k, sub_self, map_zero]
    have hμk_le (k : {k // k ∉ C}) : 0 ≤ μk k ∧ μk k ≤ 9 * (N : ℝ) ^ (-2 * stage2OffExp ε) := by
      refine ⟨add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
        (integral_nonneg fun _ ↦ sq_nonneg _), ?_⟩
      rw [← hmu_eq k]
      calc ∫ g₁, ‖hermOfCoord (e.symm (g₁, g₂)) a.1 k.1‖ ^ 2 ∂P₁
          ≤ ∫ _g₁, (3 * (N : ℝ) ^ (-stage2OffExp ε)) ^ 2 ∂P₁ :=
            integral_mono_ae (hint_sq k) (integrable_const _)
              ((hmom k).2.2.1.mono fun _ h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2)
        _ = 9 * (N : ℝ) ^ (-2 * stage2OffExp ε) := by
            rw [integral_const, probReal_univ, one_smul, mul_pow,
              ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]; norm_num; ring_nf
    have hY_bdd (k : {k // k ∉ C}) :
        ∀ᵐ g₁ ∂P₁, ‖Y k g₁‖ ≤ 18 * (N : ℝ) ^ (-2 * stage2OffExp ε) := by
      filter_upwards [(hmom k).2.2.1] with g₁ h1
      dsimp only [Y]; rw [Complex.norm_real, Real.norm_eq_abs]
      have hsq : ‖hermOfCoord (e.symm (g₁, g₂)) a.1 k.1‖ ^ 2 ≤
          9 * (N : ℝ) ^ (-2 * stage2OffExp ε) := by
        refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq ?_
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]; norm_num; ring_nf
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hμk_le k).1]; linarith [(hμk_le k).2])
    have hY_var (k : {k // k ∉ C}) : ∫ g₁, ‖Y k g₁‖ ^ 2 ∂P₁ ≤ (2 * Real.sqrt C_4 / N) ^ 2 := by
      have hexp : ∀ g₁, ‖Y k g₁‖ ^ 2 = ‖hermOfCoord (e.symm (g₁, g₂)) a.1 k.1‖ ^ 4 -
          2 * μk k * ‖hermOfCoord (e.symm (g₁, g₂)) a.1 k.1‖ ^ 2 + μk k ^ 2 := fun g₁ ↦ by
        dsimp only [Y]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
      simp_rw [hexp]
      have hsubI : Integrable (fun g₁ ↦ ‖hermOfCoord (e.symm (g₁, g₂)) a.1 k.1‖ ^ 4 -
          2 * μk k * ‖hermOfCoord (e.symm (g₁, g₂)) a.1 k.1‖ ^ 2) P₁ :=
        (hint_4 k).sub ((hint_sq k).const_mul _)
      rw [integral_add hsubI (integrable_const _),
        integral_sub (hint_4 k) ((hint_sq k).const_mul _), integral_const_mul, hmu_eq k,
        integral_const, probReal_univ, one_smul]
      have h4 : ∫ g₁, ‖hermOfCoord (e.symm (g₁, g₂)) a.1 k.1‖ ^ 4 ∂P₁ ≤ 4 * C_4 / (N : ℝ) ^ 2 :=
        (hmom k).2.2.2.2.2.2
      have hsq : (2 * Real.sqrt C_4 / N) ^ 2 = 4 * C_4 / (N : ℝ) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt E.hC_4.le]; ring
      rw [hsq]; nlinarith [sq_nonneg (μk k)]
    have hprob := (measureReal_mono hsub_fiber).trans
      (prob_linear_gt_le hindep_Y hY_meas hY_zero (by positivity) hY_bdd
        (by positivity) hY_var zero_le_one (fun _ ↦ by simp) hm zero_lt_one)
    have hsum1 : ∑ _k : {k // k ∉ C}, ‖(1 : ℂ)‖ ^ 2 ≤ (N : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hinner : (2 * Real.sqrt C_4 / N) * Real.sqrt (∑ _k : {k // k ∉ C}, ‖(1 : ℂ)‖ ^ 2) ≤
        2 * Real.sqrt C_4 / Real.sqrt N := by
      calc (2 * Real.sqrt C_4 / N) * Real.sqrt (∑ _k : {k // k ∉ C}, ‖(1 : ℂ)‖ ^ 2)
          ≤ (2 * Real.sqrt C_4 / N) * Real.sqrt N :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum1) (by positivity)
        _ = 2 * Real.sqrt C_4 / Real.sqrt N := by
            have hsne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
            field_simp [hNpos.ne', hsne]; rw [Real.sq_sqrt hNpos.le]
    refine hprob.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    simp only [mul_one, div_one]
    exact mul_le_mul_of_nonneg_left (add_le_add hinner le_rfl) (by positivity)
  have hsum_le : (Measure.pi E.ν).real (RowL2Bdd E)ᶜ ≤
      ∑ i : Fin N, ∑ a : {a // a ∈ comp E.T i}, (Measure.pi E.ν).real (bad i a) :=
    (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans
      (Finset.sum_le_sum fun i _ ↦ measureReal_iUnion_fintype_le _))
  refine hsum_le.trans ?_
  calc ∑ i : Fin N, ∑ a : {a // a ∈ comp E.T i}, (Measure.pi E.ν).real (bad i a)
      ≤ ∑ i : Fin N, ∑ _a : {a // a ∈ comp E.T i},
          (8 * (m : ℝ) * (2 * Real.sqrt C_4 / Real.sqrt N +
            18 * (N : ℝ) ^ (-2 * stage2OffExp ε))) ^ (2 * m) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun a _ ↦ hpair i a
    _ = (∑ i : Fin N, ((comp E.T i).card : ℝ)) * _ := by
        simp [Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
    _ ≤ (3 * (N : ℝ)) * _ := mul_le_mul_of_nonneg_right (by
        calc ∑ i : Fin N, ((comp E.T i).card : ℝ) ≤ ∑ _i : Fin N, (3 : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ by exact_mod_cast card_comp_le_three_of_goodGraph E.hT i
          _ = 3 * (N : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring) (by positivity)

/-- Single-point good LDI event at spectral parameter `z` with thresholds `(τ_L, τ_Q, τ_D)` on
`MinorBdd E z (comp E.T i) (4 / z.re) (4 / z.re)`. -/
def PointGoodLdi {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (z : ℂ) (τ_L τ_Q τ_D : ℝ) :
    Set (Fin N × Fin N → ℝ) :=
  {g | ∀ (i : Fin N), let C := comp E.T i
    g ∈ MinorBdd E z C (4 / z.re) (4 / z.re) →
      (∀ (a : {a // a ∈ C}) (j : {j // j ∉ C}),
        ‖∑ k : {k // k ∉ C}, hermOfCoord g a.1 k.1 *
          ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
            (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k j‖ ≤ τ_L) ∧
      (∀ (a b : {a // a ∈ C}),
        ‖∑ k : {k // k ∉ C}, ∑ l : {l // l ∉ C},
          (if a.1 = b.1 ∧ k = l then (0 : ℂ) else
            ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
              (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k l) *
          hermOfCoord g a.1 k.1 * star (hermOfCoord g b.1 l.1)‖ ≤ τ_Q) ∧
      (∀ (a : {a // a ∈ C}),
        ‖∑ k : {k // k ∉ C}, ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
          (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k k *
          ((‖hermOfCoord g a.1 k.1‖ ^ 2 -
            ((∫ x, x ^ 2 ∂(E.ν (a.1, k.1))) + ∫ x, x ^ 2 ∂(E.ν (k.1, a.1))) : ℝ) : ℂ)‖ ≤ τ_D)}

/-- Measurability of `PointGoodLdi E z τ_L τ_Q τ_D`. -/
theorem measurableSet_pointGoodLdi {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {z : ℂ} (hz : z.im ≠ 0)
    (τ_L τ_Q τ_D : ℝ) : MeasurableSet (PointGoodLdi E z τ_L τ_Q τ_D) := by
  have heq : PointGoodLdi E z τ_L τ_Q τ_D = ⋂ i : Fin N,
      let C := comp E.T i
      (MinorBdd E z C (4 / z.re) (4 / z.re))ᶜ ∪
        ((⋂ (a : {a // a ∈ C}) (j : {j // j ∉ C}),
            {g | ‖∑ k : {k // k ∉ C}, hermOfCoord g a.1 k.1 *
              ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
                (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k j‖ ≤ τ_L}) ∩
          (⋂ (a : {a // a ∈ C}) (b : {b // b ∈ C}),
            {g | ‖∑ k : {k // k ∉ C}, ∑ l : {l // l ∉ C},
              (if a.1 = b.1 ∧ k = l then (0 : ℂ) else
                ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
                  (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k l) *
              hermOfCoord g a.1 k.1 * star (hermOfCoord g b.1 l.1)‖ ≤ τ_Q}) ∩
          (⋂ (a : {a // a ∈ C}),
            {g | ‖∑ k : {k // k ∉ C}, ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
              (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k k *
              ((‖hermOfCoord g a.1 k.1‖ ^ 2 -
                ((∫ x, x ^ 2 ∂(E.ν (a.1, k.1))) +
                  ∫ x, x ^ 2 ∂(E.ν (k.1, a.1))) : ℝ) : ℂ)‖ ≤ τ_D})) := by
    ext g; simp only [PointGoodLdi, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union,
      Set.mem_compl_iff, Set.mem_inter_iff]
    exact forall_congr' fun i ↦ by tauto
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ (measurableSet_minorBdd E hz _ _ _).compl.union
    (((MeasurableSet.iInter fun (a : {a // a ∈ comp E.T i}) ↦
      MeasurableSet.iInter fun (j : {j // j ∉ comp E.T i}) ↦
        measurableSet_le (continuous_norm.measurable.comp (Finset.measurable_sum _ fun k _ ↦
          (continuous_hermOfCoord_apply a.1 k.1).measurable.mul
            (continuous_minorResolvent_apply E hz _ k j).measurable)) measurable_const).inter
      (MeasurableSet.iInter fun (a : {a // a ∈ comp E.T i}) ↦
        MeasurableSet.iInter fun (b : {b // b ∈ comp E.T i}) ↦
          measurableSet_le (continuous_norm.measurable.comp
            (Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun l _ ↦
              have hB : Measurable (fun g : Fin N × Fin N → ℝ ↦
                  if a.1 = b.1 ∧ k = l then (0 : ℂ) else
                    ((E.mat g).submatrix (Subtype.val : {k // k ∉ comp E.T i} → Fin N)
                      (Subtype.val : {k // k ∉ comp E.T i} → Fin N) - z • 1)⁻¹ k l) := by
                by_cases hcond : a.1 = b.1 ∧ k = l
                · simp only [hcond]; exact measurable_const
                · simp only [hcond, ite_false]
                  exact (continuous_minorResolvent_apply E hz _ k l).measurable
              (hB.mul (continuous_hermOfCoord_apply a.1 k.1).measurable).mul
                (continuous_star.measurable.comp
                  (continuous_hermOfCoord_apply b.1 l.1).measurable)))
            measurable_const)).inter
      (MeasurableSet.iInter fun (a : {a // a ∈ comp E.T i}) ↦
        measurableSet_le (continuous_norm.measurable.comp
          (Finset.measurable_sum _ fun k _ ↦
            (continuous_minorResolvent_apply E hz _ k k).measurable.mul
              (Complex.continuous_ofReal.measurable.comp
                (((continuous_norm.comp
                    (continuous_hermOfCoord_apply a.1 k.1)).pow 2).measurable.sub
                  measurable_const)))) measurable_const))

/-- Tail probability bound for `(PointGoodLdi E z τ_L τ_Q τ_D)ᶜ` via union bound over the three
conditional LDI families from `EdgeLocalLdi.lean`. -/
theorem prob_compl_pointGoodLdi_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {z : ℂ} (hre : 0 < z.re) (hz : 0 < z.im)
    {τ_L τ_Q τ_D : ℝ} (hL : 0 < τ_L) (hQ : 0 < τ_Q) (hD : 0 < τ_D)
    {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (Measure.pi E.ν).real (PointGoodLdi E z τ_L τ_Q τ_D)ᶜ ≤
      3 * (N : ℝ) ^ 2 *
        (8 * (m : ℝ) * (Real.sqrt (2 * C_v * (4 / z.re) / (N * z.im)) +
          3 * (N : ℝ) ^ (-stage2OffExp ε) * (4 / z.re)) / τ_L) ^ (2 * m) +
      9 * (N : ℝ) *
        (quadLdiConst r * quadLdiScale (Real.sqrt (2 * C_v / N)) (3 * (N : ℝ) ^ (-stage2OffExp ε))
          (Real.sqrt ((N : ℝ) * (4 / z.re) / z.im)) (Real.sqrt ((4 / z.re) / z.im))
          (Real.sqrt ((4 / z.re) / z.im)) (4 / z.re) / τ_Q) ^ (2 ^ r) +
      3 * (N : ℝ) *
        (8 * (m : ℝ) * (2 * Real.sqrt C_4 * (4 / z.re) / Real.sqrt N +
          18 * (N : ℝ) ^ (-2 * stage2OffExp ε) * (4 / z.re)) / τ_D) ^ (2 * m) := by
  let _ := E.hν_prob
  have h4re : 0 ≤ 4 / z.re := by positivity
  let badL (i : Fin N) (a : {a // a ∈ comp E.T i}) (j : {j // j ∉ comp E.T i}) :=
    MinorBdd E z (comp E.T i) (4 / z.re) (4 / z.re) ∩
      {g | τ_L < ‖∑ k : {k // k ∉ comp E.T i}, hermOfCoord g a.1 k.1 *
        ((E.mat g).submatrix (Subtype.val : {k // k ∉ comp E.T i} → Fin N)
          (Subtype.val : {k // k ∉ comp E.T i} → Fin N) - z • 1)⁻¹ k j‖}
  let badQ (i : Fin N) (a b : {a // a ∈ comp E.T i}) :=
    MinorBdd E z (comp E.T i) (4 / z.re) (4 / z.re) ∩
      {g | τ_Q < ‖∑ k : {k // k ∉ comp E.T i}, ∑ l : {l // l ∉ comp E.T i},
        (if a.1 = b.1 ∧ k = l then (0 : ℂ) else
          ((E.mat g).submatrix (Subtype.val : {k // k ∉ comp E.T i} → Fin N)
            (Subtype.val : {k // k ∉ comp E.T i} → Fin N) - z • 1)⁻¹ k l) *
        hermOfCoord g a.1 k.1 * star (hermOfCoord g b.1 l.1)‖}
  let badD (i : Fin N) (a : {a // a ∈ comp E.T i}) :=
    MinorBdd E z (comp E.T i) (4 / z.re) (4 / z.re) ∩
      {g | τ_D < ‖∑ k : {k // k ∉ comp E.T i},
        ((E.mat g).submatrix (Subtype.val : {k // k ∉ comp E.T i} → Fin N)
          (Subtype.val : {k // k ∉ comp E.T i} → Fin N) - z • 1)⁻¹ k k *
        ((‖hermOfCoord g a.1 k.1‖ ^ 2 -
          ((∫ x, x ^ 2 ∂(E.ν (a.1, k.1))) + ∫ x, x ^ 2 ∂(E.ν (k.1, a.1))) : ℝ) : ℂ)‖}
  have hsub : (PointGoodLdi E z τ_L τ_Q τ_D)ᶜ ⊆
      (⋃ (i : Fin N) (a : {a // a ∈ comp E.T i}) (j : {j // j ∉ comp E.T i}), badL i a j) ∪
      (⋃ (i : Fin N) (a : {a // a ∈ comp E.T i}) (b : {b // b ∈ comp E.T i}), badQ i a b) ∪
      (⋃ (i : Fin N) (a : {a // a ∈ comp E.T i}), badD i a) := by
    intro g hg
    simp only [Set.mem_compl_iff, PointGoodLdi, Set.mem_ofPred_eq, not_forall] at hg
    obtain ⟨i, hmin, hnot⟩ := hg
    by_cases h1 : ∀ (a : {a // a ∈ comp E.T i}) (j : {j // j ∉ comp E.T i}),
        ‖∑ k : {k // k ∉ comp E.T i}, hermOfCoord g a.1 k.1 *
          ((E.mat g).submatrix (Subtype.val : {k // k ∉ comp E.T i} → Fin N)
            (Subtype.val : {k // k ∉ comp E.T i} → Fin N) - z • 1)⁻¹ k j‖ ≤ τ_L
    · by_cases h2 : ∀ (a b : {a // a ∈ comp E.T i}),
          ‖∑ k : {k // k ∉ comp E.T i}, ∑ l : {l // l ∉ comp E.T i},
            (if a.1 = b.1 ∧ k = l then (0 : ℂ) else
              ((E.mat g).submatrix (Subtype.val : {k // k ∉ comp E.T i} → Fin N)
                (Subtype.val : {k // k ∉ comp E.T i} → Fin N) - z • 1)⁻¹ k l) *
            hermOfCoord g a.1 k.1 * star (hermOfCoord g b.1 l.1)‖ ≤ τ_Q
      · have h3 : ¬ ∀ (a : {a // a ∈ comp E.T i}),
            ‖∑ k : {k // k ∉ comp E.T i},
              ((E.mat g).submatrix (Subtype.val : {k // k ∉ comp E.T i} → Fin N)
                (Subtype.val : {k // k ∉ comp E.T i} → Fin N) - z • 1)⁻¹ k k *
              ((‖hermOfCoord g a.1 k.1‖ ^ 2 -
                ((∫ x, x ^ 2 ∂(E.ν (a.1, k.1))) +
                  ∫ x, x ^ 2 ∂(E.ν (k.1, a.1))) : ℝ) : ℂ)‖ ≤ τ_D :=
          fun h3 ↦ hnot ⟨h1, h2, h3⟩
        push Not at h3; obtain ⟨a, ha⟩ := h3
        exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨a, hmin, ha⟩⟩)
      · push Not at h2; obtain ⟨a, b, hab⟩ := h2
        exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨a,
          Set.mem_iUnion.mpr ⟨b, hmin, hab⟩⟩⟩))
    · push Not at h1; obtain ⟨a, j, haj⟩ := h1
      exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨a,
        Set.mem_iUnion.mpr ⟨j, hmin, haj⟩⟩⟩))
  have hcardC (i : Fin N) : ((comp E.T i).card : ℝ) ≤ 3 := by
    exact_mod_cast card_comp_le_three_of_goodGraph E.hT i
  have hcardCc (i : Fin N) : (Fintype.card {j // j ∉ comp E.T i} : ℝ) ≤ N := by
    have hle : Fintype.card {j // j ∉ comp E.T i} ≤ Fintype.card (Fin N) :=
      Fintype.card_subtype_le _
    rw [Fintype.card_fin] at hle; exact_mod_cast hle
  have hL_sum : (Measure.pi E.ν).real
      (⋃ (i : Fin N) (a : {a // a ∈ comp E.T i}) (j : {j // j ∉ comp E.T i}), badL i a j) ≤
      3 * (N : ℝ) ^ 2 *
        (8 * (m : ℝ) * (Real.sqrt (2 * C_v * (4 / z.re) / (N * z.im)) +
          3 * (N : ℝ) ^ (-stage2OffExp ε) * (4 / z.re)) / τ_L) ^ (2 * m) := by
    set pL : ℝ := (8 * (m : ℝ) * (Real.sqrt (2 * C_v * (4 / z.re) / (N * z.im)) +
      3 * (N : ℝ) ^ (-stage2OffExp ε) * (4 / z.re)) / τ_L) ^ (2 * m)
    refine ((measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ ↦
      (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun a _ ↦
        (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun j _ ↦
          prob_offdiag_linear_bad_le E hz a.2 j.2 h4re hL hm)))).trans ?_
    have hrew : ∑ i : Fin N, ∑ _a : {a // a ∈ comp E.T i}, ∑ _j : {j // j ∉ comp E.T i}, pL =
        (∑ i : Fin N, ((comp E.T i).card : ℝ) * (Fintype.card {j // j ∉ comp E.T i} : ℝ)) * pL := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        ← mul_assoc, ← Finset.sum_mul]
    rw [hrew]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc ∑ i : Fin N, ((comp E.T i).card : ℝ) * (Fintype.card {j // j ∉ comp E.T i} : ℝ)
        ≤ ∑ _i : Fin N, (3 * (N : ℝ)) := Finset.sum_le_sum fun i _ ↦
          mul_le_mul (hcardC i) (hcardCc i) (Nat.cast_nonneg _) (by norm_num)
      _ = 3 * (N : ℝ) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hQ_sum : (Measure.pi E.ν).real
      (⋃ (i : Fin N) (a : {a // a ∈ comp E.T i}) (b : {b // b ∈ comp E.T i}), badQ i a b) ≤
      9 * (N : ℝ) *
        (quadLdiConst r * quadLdiScale (Real.sqrt (2 * C_v / N)) (3 * (N : ℝ) ^ (-stage2OffExp ε))
          (Real.sqrt ((N : ℝ) * (4 / z.re) / z.im)) (Real.sqrt ((4 / z.re) / z.im))
          (Real.sqrt ((4 / z.re) / z.im)) (4 / z.re) / τ_Q) ^ (2 ^ r) := by
    set pQ : ℝ := (quadLdiConst r * quadLdiScale (Real.sqrt (2 * C_v / N))
      (3 * (N : ℝ) ^ (-stage2OffExp ε)) (Real.sqrt ((N : ℝ) * (4 / z.re) / z.im))
      (Real.sqrt ((4 / z.re) / z.im)) (Real.sqrt ((4 / z.re) / z.im)) (4 / z.re) / τ_Q) ^ (2 ^ r)
    refine ((measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ ↦
      (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun a _ ↦
        (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun b _ ↦
          prob_block_offdiag_quad_bad_le E hz a.2 b.2 h4re h4re hQ hr)))).trans ?_
    have hrew : ∑ i : Fin N, ∑ _a : {a // a ∈ comp E.T i}, ∑ _b : {b // b ∈ comp E.T i}, pQ =
        (∑ i : Fin N, ((comp E.T i).card : ℝ) * ((comp E.T i).card : ℝ)) * pQ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        ← mul_assoc, ← Finset.sum_mul]
    rw [hrew]
    have hnn : 0 ≤ pQ := pow_nonneg (div_nonneg (mul_nonneg (quadLdiConst_pos r).le
      (quadLdiScale_nonneg (Real.sqrt_nonneg _) (by positivity) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) h4re)) hQ.le) _
    refine mul_le_mul_of_nonneg_right ?_ hnn
    calc ∑ i : Fin N, ((comp E.T i).card : ℝ) * ((comp E.T i).card : ℝ)
        ≤ ∑ _i : Fin N, (3 * 3 : ℝ) := Finset.sum_le_sum fun i _ ↦
          mul_le_mul (hcardC i) (hcardC i) (Nat.cast_nonneg _) (by norm_num)
      _ = 9 * (N : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hD_sum : (Measure.pi E.ν).real
      (⋃ (i : Fin N) (a : {a // a ∈ comp E.T i}), badD i a) ≤
      3 * (N : ℝ) *
        (8 * (m : ℝ) * (2 * Real.sqrt C_4 * (4 / z.re) / Real.sqrt N +
          18 * (N : ℝ) ^ (-2 * stage2OffExp ε) * (4 / z.re)) / τ_D) ^ (2 * m) := by
    set pD : ℝ := (8 * (m : ℝ) * (2 * Real.sqrt C_4 * (4 / z.re) / Real.sqrt N +
      18 * (N : ℝ) ^ (-2 * stage2OffExp ε) * (4 / z.re)) / τ_D) ^ (2 * m)
    refine ((measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ ↦
      (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun a _ ↦
        prob_block_diag_quad_bad_le E hz a.2 h4re hD hm))).trans ?_
    have hrew : ∑ i : Fin N, ∑ _a : {a // a ∈ comp E.T i}, pD =
        (∑ i : Fin N, ((comp E.T i).card : ℝ)) * pD := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        ← Finset.sum_mul]
    rw [hrew]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc ∑ i : Fin N, ((comp E.T i).card : ℝ) ≤ ∑ _i : Fin N, (3 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ hcardC i
      _ = 3 * (N : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add hL_sum hQ_sum)) hD_sum))

/-- Combined deterministic + LDI residual bound for the block Schur complement difference
`((G_{C, C})⁻¹ - (M_{C, C})⁻¹) a b + δ_{ab} ∑_k E.s a k * (G k k - M k k)` on `C = comp E.T i`. -/
theorem block_schur_residual_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {g : Fin N × Fin N → ℝ}
    (hg_supp : g ∈ supportEvent E) (hg_row : g ∈ RowL2Bdd E)
    (hB_op : ‖E.blockTotal g‖ ≤ 1 / 8) {z : ℂ} (hre : 3 / 2 ≤ z.re) (hz : 0 < z.im)
    (hz2 : z.im ≤ 2) {τ_L τ_Q τ_D : ℝ} (hD_nn : 0 ≤ τ_D)
    (hg_ldi : g ∈ PointGoodLdi E z τ_L τ_Q τ_D)
    (hclose : ∀ a b : Fin N,
      z.re * ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤ 1 / 50)
    (i : Fin N) :
    let C := comp E.T i
    let GC := (E.res g z).submatrix (Subtype.val : {a // a ∈ C} → Fin N)
      (Subtype.val : {a // a ∈ C} → Fin N)
    let MC := (blockResolvent (E.blockTotal g) z).submatrix
      (Subtype.val : {a // a ∈ C} → Fin N) (Subtype.val : {a // a ∈ C} → Fin N)
    let ε_R : ℝ :=
      (C_M + Real.sqrt C_M) / N + 2 * (N : ℝ) ^ (-stage2DiagExp ε) +
      c₃ / N + c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) *
        (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) +
      12 * c₂ / (N * z.re) + 360 * c₂ / (N * z.im) +
      8 * C_v * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) / z.re +
      τ_D + τ_Q +
      2 * Real.sqrt (2 * C_v + 1) * Real.sqrt (C_M * (4 / z.re) / (N * z.im)) +
      (C_M / N) * Real.sqrt ((4 / z.re) / (N * z.im))
    (∀ a b : {a // a ∈ C},
      ‖(GC⁻¹ - MC⁻¹) a b +
        (if a = b then ∑ k : Fin N, (E.s a.1 k : ℂ) *
          (E.res g z k k - blockResolvent (E.blockTotal g) z k k) else 0)‖ ≤ ε_R) ∧
    (∀ (a : {a // a ∈ C}) (j : {j // j ∉ C}),
      ‖E.res g z a.1 j.1‖ ≤
        (12 / z.re) * (τ_L + Real.sqrt (C_M * (4 / z.re) / ((N : ℝ) ^ 2 * z.im)))) := by
  intro C GC MC ε_R
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hzre_pos : 0 < z.re := by linarith
  have hc₂ : 0 ≤ c₂ := le_trans E.hc₁.le E.hc₁₂
  have hC_M := E.hC_M; have hC_v := E.hC_v; have hC_B := E.hC_B; have hc₃ := E.hc₃
  have heq_rel := equivalence_twoStepAdj_of_goodGraph E.hT
  obtain ⟨hGC_op, hGC_inv_op, hmin⟩ := minorBdd_of_entrywise_close E hB_op hre hz hz2 hclose i
  obtain ⟨hR_im, hR_bdd⟩ := (mem_minorBdd_iff E z C _ _ g).mp hmin
  obtain ⟨hL_bd, hQ_bd, hD_bd⟩ := hg_ldi i hmin
  let R := ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
    (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹
  have hRherm := (E.isHermitian_mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
  have hM2_row (a : {a // a ∈ C}) :
      ∑ k : {k // k ∉ C}, ‖E.M₂ a.1 k.1‖ ^ 2 ≤ C_M / (N : ℝ) ^ 2 := by
    have hsub : ∑ k : {k // k ∉ C}, ‖E.M₂ a.1 k.1‖ ^ 2 = ∑ k ∈ Cᶜ, ‖E.M₂ a.1 k‖ ^ 2 := by
      rw [← Finset.sum_coe_sort Cᶜ]
      refine Finset.sum_bij (fun k _ ↦ ⟨k.1, Finset.mem_compl.mpr k.2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun y _ ↦ ⟨⟨y.1, Finset.mem_compl.mp y.2⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl
    rw [hsub]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_erase.mpr
      ⟨fun hka ↦ Finset.mem_compl.mp hk (hka ▸ a.2), Finset.mem_univ k⟩)
      (fun _ _ _ ↦ sq_nonneg _)).trans (E.hM₂_row a.1)
  have hM2_col (b : {b // b ∈ C}) :
      ∑ k : {k // k ∉ C}, ‖E.M₂ k.1 b.1‖ ^ 2 ≤ C_M / (N : ℝ) ^ 2 := by
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).le.trans (hM2_row b)
    have hs := congrFun (congrFun E.hM₂_herm.eq b.1) k.1
    rw [Matrix.conjTranspose_apply] at hs; rw [← hs, norm_star]
  have hM2_entry (a b : Fin N) : ‖E.M₂ a b‖ ≤ (C_M + Real.sqrt C_M) / N := by
    by_cases hab : a = b
    · subst hab
      exact (E.hM₂_diag a).trans (div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg C_M])
        hNpos.le)
    · have hsq : ‖E.M₂ a b‖ ^ 2 ≤ C_M / (N : ℝ) ^ 2 :=
        (Finset.single_le_sum (f := fun k ↦ ‖E.M₂ a k‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩)).trans (E.hM₂_row a)
      have hrt : ‖E.M₂ a b‖ ≤ Real.sqrt C_M / N :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hsq.trans_eq (by
          rw [div_pow, Real.sq_sqrt hC_M.le]))
      exact hrt.trans (div_le_div_of_nonneg_right (by linarith) hNpos.le)
  have hB_off (a : {a // a ∈ C}) (k : {k // k ∉ C}) : E.B a.1 k.1 = 0 ∧ E.B k.1 a.1 = 0 := by
    have hna : ¬ twoStepAdj E.T a.1 k.1 := fun h ↦ k.2 (by
      change k.1 ∈ comp E.T i; rw [comp_def, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, heq_rel.trans (twoStepAdj_of_mem_comp a.2) h⟩)
    exact ⟨E.b_eq_zero_of_not_twoStepAdj hna,
      E.b_eq_zero_of_not_twoStepAdj fun h ↦ hna (heq_rel.symm h)⟩
  have hH_off (a : {a // a ∈ C}) (k : {k // k ∉ C}) :
      E.mat g a.1 k.1 = hermOfCoord g a.1 k.1 + E.M₂ a.1 k.1 := by
    rw [E.mat_def]; simp [Matrix.add_apply, (hB_off a k).1]
  have hH_off_symm (k : {k // k ∉ C}) (b : {b // b ∈ C}) :
      E.mat g k.1 b.1 = star (hermOfCoord g b.1 k.1) + E.M₂ k.1 b.1 := by
    rw [E.mat_def]; simp only [Matrix.add_apply, (hB_off b k).2, zero_add]
    have hs := congrFun (congrFun (isHermitian_hermOfCoord g).eq b.1) k.1
    rw [Matrix.conjTranspose_apply] at hs; rw [← hs, star_star]
  have hcardC : (Fintype.card {a // a ∈ C} : ℝ) ≤ 3 := by
    rw [Fintype.card_coe]; exact_mod_cast card_comp_le_three_of_goodGraph E.hT i
  have hcardCc : (Fintype.card {k // k ∉ C} : ℝ) ≤ N := by
    have hle : Fintype.card {k // k ∉ C} ≤ Fintype.card (Fin N) := Fintype.card_subtype_le _
    rw [Fintype.card_fin] at hle; exact_mod_cast hle
  constructor
  · intro a b
    have hschur := congrFun (congrFun (block_schur_inv_eq (E.isHermitian_mat g) hz.ne' C) a) b
    have hB_blk : ∀ x ∈ C, ∀ y ∉ C, E.blockTotal g x y = 0 := fun x hx y hy ↦
      E.blockTotal_eq_zero_of_not_twoStepAdj g fun hxy ↦ hy (by
        change y ∈ comp E.T i; rw [comp_def, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, heq_rel.trans (twoStepAdj_of_mem_comp hx) hxy⟩)
    have hMC_inv : MC⁻¹ = (E.blockTotal g).submatrix (Subtype.val : {a // a ∈ C} → Fin N)
        Subtype.val - (z + resolventTransform (semicircleReal 0 1) z) • 1 := by
      have hMC_eq : MC = blockResolvent ((E.blockTotal g).submatrix
          (Subtype.val : {a // a ∈ C} → Fin N) Subtype.val) z :=
        blockResolvent_submatrix_eq (E.isHermitian_blockTotal g) C hB_blk hz
      rw [hMC_eq, blockResolvent_def]
      exact Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (isUnit_sub_blockResolvent_shift ((E.isHermitian_blockTotal g).submatrix _) hz))
    have hMC_inv_ab := congrFun (congrFun hMC_inv a) b
    let H12 := (E.mat g).submatrix (Subtype.val : {a // a ∈ C} → Fin N)
      (Subtype.val : {k // k ∉ C} → Fin N)
    let H21 := (E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
      (Subtype.val : {a // a ∈ C} → Fin N)
    have hGC_inv_ab : GC⁻¹ a b = E.mat g a.1 b.1 - (if a = b then z else 0) -
        (H12 * R * H21) a b := by
      simpa only [GC, E.res_def, H12, H21, R, Matrix.sub_apply, Matrix.submatrix_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] using hschur
    have hMC_ab : MC⁻¹ a b = E.blockTotal g a.1 b.1 -
        (if a = b then z + resolventTransform (semicircleReal 0 1) z else 0) := by
      simpa only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero] using hMC_inv_ab
    have hquad_exp : (H12 * R * H21) a b =
        (∑ k : {k // k ∉ C}, ∑ l : {l // l ∉ C},
          R k l * hermOfCoord g a.1 k.1 * star (hermOfCoord g b.1 l.1)) +
        (∑ k : {k // k ∉ C}, hermOfCoord g a.1 k.1 * ∑ l : {l // l ∉ C}, R k l * E.M₂ l.1 b.1) +
        (∑ l : {l // l ∉ C}, star (hermOfCoord g b.1 l.1) *
          ∑ k : {k // k ∉ C}, E.M₂ a.1 k.1 * R k l) +
        (∑ k : {k // k ∉ C}, E.M₂ a.1 k.1 * ∑ l : {l // l ∉ C}, R k l * E.M₂ l.1 b.1) := by
      have h1 : (H12 * R * H21) a b =
          ∑ k : {k // k ∉ C}, ∑ l : {l // l ∉ C},
            H12 a k * R k l * H21 l b := by
        rw [Matrix.mul_assoc, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [h1]
      have hexp (k l : {k // k ∉ C}) :
          H12 a k * R k l * H21 l b =
          (R k l * hermOfCoord g a.1 k.1 * star (hermOfCoord g b.1 l.1)) +
          (hermOfCoord g a.1 k.1 * (R k l * E.M₂ l.1 b.1)) +
          (star (hermOfCoord g b.1 l.1) * (E.M₂ a.1 k.1 * R k l)) +
          (E.M₂ a.1 k.1 * (R k l * E.M₂ l.1 b.1)) := by
        simp only [H12, H21, Matrix.submatrix_apply, hH_off a k, hH_off_symm l b]; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1; congr 1
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ ↦ by rw [← Finset.mul_sum]
    have hdiag_split : ∑ k : {k // k ∉ C}, ∑ l : {l // l ∉ C},
          R k l * hermOfCoord g a.1 k.1 * star (hermOfCoord g b.1 l.1) =
        (∑ k : {k // k ∉ C}, ∑ l : {l // l ∉ C},
          (if a.1 = b.1 ∧ k = l then (0 : ℂ) else R k l) *
            hermOfCoord g a.1 k.1 * star (hermOfCoord g b.1 l.1)) +
        (if a = b then ∑ k : {k // k ∉ C}, R k k * ((‖hermOfCoord g a.1 k.1‖ ^ 2 : ℝ) : ℂ)
          else 0) := by
      by_cases hab : a = b
      · subst hab
        have hstep (k : {k // k ∉ C}) :
            ∑ l : {l // l ∉ C}, R k l * hermOfCoord g a.1 k.1 * star (hermOfCoord g a.1 l.1) =
            (∑ l : {l // l ∉ C}, (if a.1 = a.1 ∧ k = l then (0 : ℂ) else R k l) *
              hermOfCoord g a.1 k.1 * star (hermOfCoord g a.1 l.1)) +
            R k k * ((‖hermOfCoord g a.1 k.1‖ ^ 2 : ℝ) : ℂ) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          have hrest : ∑ l ∈ Finset.univ.erase k,
              (if a.1 = a.1 ∧ k = l then (0 : ℂ) else R k l) *
                hermOfCoord g a.1 k.1 * star (hermOfCoord g a.1 l.1) =
              ∑ l ∈ Finset.univ.erase k,
                R k l * hermOfCoord g a.1 k.1 * star (hermOfCoord g a.1 l.1) :=
            Finset.sum_congr rfl fun l hl ↦ by
              rw [ite_eq_right fun h ↦ (Finset.ne_of_mem_erase hl).symm h.2]
          rw [hrest, ite_eq_left ⟨rfl, rfl⟩, zero_mul, zero_mul, zero_add, add_comm]
          congr 1; rw [mul_assoc, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
        simp_rw [hstep, Finset.sum_add_distrib, ite_true]
      · rw [ite_eq_right hab, add_zero]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
          rw [ite_eq_right fun h ↦ hab (Subtype.ext h.1)]
    let μk (k : {k // k ∉ C}) : ℝ :=
      (∫ x, x ^ 2 ∂(E.ν (a.1, k.1))) + ∫ x, x ^ 2 ∂(E.ν (k.1, a.1))
    have hT1 : ‖E.mat g a.1 b.1 - E.blockTotal g a.1 b.1‖ ≤
        (C_M + Real.sqrt C_M) / N + 2 * (N : ℝ) ^ (-stage2DiagExp ε) := by
      have hadj : twoStepAdj E.T a.1 b.1 :=
        heq_rel.trans (heq_rel.symm (twoStepAdj_of_mem_comp a.2)) (twoStepAdj_of_mem_comp b.2)
      rw [E.mat_def, E.blockTotal_def]; simp only [Matrix.add_apply]
      by_cases hbv : a.1 ∈ blockVerts E.T ∧ b.1 ∈ blockVerts E.T
      · rw [ite_eq_left ⟨hbv.1, hbv.2, hadj⟩,
          show hermOfCoord g a.1 b.1 + (E.B a.1 b.1 + E.M₂ a.1 b.1) -
            (E.B a.1 b.1 + hermOfCoord g a.1 b.1) = E.M₂ a.1 b.1 by ring]
        exact (hM2_entry a.1 b.1).trans (le_add_of_nonneg_right (by positivity))
      · have hab_eq : a.1 = b.1 := by
          by_contra hne
          apply hbv; constructor
          · by_contra ha_not
            have hcomp := comp_eq_singleton_of_notMem_blockVerts ha_not
            have hb_mem : b.1 ∈ comp E.T a.1 := by
              rw [comp_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
            rw [hcomp, Finset.mem_singleton] at hb_mem; exact hne hb_mem.symm
          · by_contra hb_not
            have hcomp := comp_eq_singleton_of_notMem_blockVerts hb_not
            have ha_mem : a.1 ∈ comp E.T b.1 := by
              rw [comp_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq_rel.symm hadj⟩
            rw [hcomp, Finset.mem_singleton] at ha_mem; exact hne ha_mem
        rw [ite_eq_right fun h ↦ hbv ⟨h.1, h.2.1⟩,
          show hermOfCoord g a.1 b.1 + (E.B a.1 b.1 + E.M₂ a.1 b.1) - (E.B a.1 b.1 + 0) =
            E.M₂ a.1 b.1 + hermOfCoord g a.1 b.1 by ring, hab_eq]
        exact (norm_add_le _ _).trans (add_le_add (hM2_entry b.1 b.1)
          (norm_hermOfCoord_diag_le_of_support hg_supp b.1))
    have hT2 : ‖resolventTransform (semicircleReal 0 1) z -
        ∑ k : Fin N, (E.s a.1 k : ℂ) * blockResolvent (E.blockTotal g) z k k‖ ≤
        c₃ / N + c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) *
          (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) := by
      rw [norm_sub_rev]
      refine (norm_sum_s_mul_blockResolvent_sub_le E (E.isHermitian_blockTotal g)
        (hB_op.trans (by norm_num)) (sum_norm_blockTotal_diag_le hg_supp)
        (sum_norm_blockTotal_sq_le hg_supp) hz a.1).trans_eq ?_; ring
    have hT3 : ‖∑ k : {k // k ∈ C}, (E.s a.1 k.1 : ℂ) * E.res g z k.1 k.1‖ ≤
        12 * c₂ / (N * z.re) := by
      have hG_diag (k : {k // k ∈ C}) : ‖E.res g z k.1 k.1‖ ≤ 4 / z.re :=
        (Matrix.norm_apply_le_l2_opNorm GC k k).trans hGC_op
      calc ‖∑ k : {k // k ∈ C}, (E.s a.1 k.1 : ℂ) * E.res g z k.1 k.1‖
          ≤ ∑ k : {k // k ∈ C}, ‖(E.s a.1 k.1 : ℂ) * E.res g z k.1 k.1‖ := norm_sum_le _ _
        _ ≤ ∑ _k : {k // k ∈ C}, ((c₂ / N) * (4 / z.re)) := Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (E.hs_nonneg _ _)]
            exact mul_le_mul (E.hs_le a.1 k.1) (hG_diag k) (norm_nonneg _) (by positivity)
        _ = (Fintype.card {k // k ∈ C} : ℝ) * ((c₂ / N) * (4 / z.re)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 3 * ((c₂ / N) * (4 / z.re)) := mul_le_mul_of_nonneg_right hcardC (by positivity)
        _ = 12 * c₂ / (N * z.re) := by ring
    have hT4 : ‖∑ k : {k // k ∉ C}, (E.s a.1 k.1 : ℂ) * (E.res g z k.1 k.1 - R k k)‖ ≤
        360 * c₂ / (N * z.im) := by
      have hsub_kk (k : {k // k ∉ C}) : E.res g z k.1 k.1 - R k k =
          ∑ c : {c // c ∈ C}, ∑ d : {d // d ∈ C},
            E.res g z k.1 c.1 * GC⁻¹ c d * E.res g z d.1 k.1 := by
        have h := congrFun (congrFun (submatrix_inv_sub_smul_one_sub_minor
          (E.isHermitian_mat g) hz.ne' C) k) k
        rw [Finset.sum_comm]
        simpa only [GC, R, E.res_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.submatrix_apply,
          Finset.sum_mul] using h
      have hG_im (c : {c // c ∈ C}) : (E.res g z c.1 c.1).im ≤ 4 / z.re :=
        (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans
          ((Matrix.norm_apply_le_l2_opNorm GC c c).trans hGC_op))
      have hcd_sum (c d : {c // c ∈ C}) :
          ∑ k : {k // k ∉ C}, ‖E.res g z k.1 c.1‖ * ‖E.res g z d.1 k.1‖ ≤
            (4 / z.re) / z.im := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset {k // k ∉ C})
          (fun k ↦ ‖E.res g z k.1 c.1‖) (fun k ↦ ‖E.res g z d.1 k.1‖)
        have hcol : ∑ k : {k // k ∉ C}, ‖E.res g z k.1 c.1‖ ^ 2 ≤ (4 / z.re) / z.im := by
          have hsub : ∑ k : {k // k ∉ C}, ‖E.res g z k.1 c.1‖ ^ 2 ≤
              ∑ k : Fin N, ‖E.res g z k c.1‖ ^ 2 := by
            rw [show ∑ k : {k // k ∉ C}, ‖E.res g z k.1 c.1‖ ^ 2 =
              ∑ k ∈ Cᶜ, ‖E.res g z k c.1‖ ^ 2 from by
              rw [← Finset.sum_coe_sort Cᶜ]
              exact Finset.sum_bij (fun k _ ↦ ⟨k.1, Finset.mem_compl.mpr k.2⟩)
                (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
                (fun y _ ↦ ⟨⟨y.1, Finset.mem_compl.mp y.2⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ ↦ sq_nonneg _
          refine hsub.trans ?_
          rw [E.res_def, sum_norm_inv_sub_smul_one_col_sq (E.isHermitian_mat g) hz.ne' c.1]
          exact div_le_div_of_nonneg_right (by simpa [E.res_def] using hG_im c) hz.le
        have hrow : ∑ k : {k // k ∉ C}, ‖E.res g z d.1 k.1‖ ^ 2 ≤ (4 / z.re) / z.im := by
          have hsub : ∑ k : {k // k ∉ C}, ‖E.res g z d.1 k.1‖ ^ 2 ≤
              ∑ k : Fin N, ‖E.res g z d.1 k‖ ^ 2 := by
            rw [show ∑ k : {k // k ∉ C}, ‖E.res g z d.1 k.1‖ ^ 2 =
              ∑ k ∈ Cᶜ, ‖E.res g z d.1 k‖ ^ 2 from by
              rw [← Finset.sum_coe_sort Cᶜ]
              exact Finset.sum_bij (fun k _ ↦ ⟨k.1, Finset.mem_compl.mpr k.2⟩)
                (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
                (fun y _ ↦ ⟨⟨y.1, Finset.mem_compl.mp y.2⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ ↦ sq_nonneg _
          refine hsub.trans ?_
          rw [E.res_def, sum_norm_inv_sub_smul_one_row_sq (E.isHermitian_mat g) hz.ne' d.1]
          exact div_le_div_of_nonneg_right (by simpa [E.res_def] using hG_im d) hz.le
        refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).mp ?_
        calc (∑ k : {k // k ∉ C}, ‖E.res g z k.1 c.1‖ * ‖E.res g z d.1 k.1‖) ^ 2
            ≤ (∑ k : {k // k ∉ C}, ‖E.res g z k.1 c.1‖ ^ 2) *
                (∑ k : {k // k ∉ C}, ‖E.res g z d.1 k.1‖ ^ 2) := hcs
          _ ≤ ((4 / z.re) / z.im) * ((4 / z.re) / z.im) :=
              mul_le_mul hcol hrow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
          _ = ((4 / z.re) / z.im) ^ 2 := by ring
      have hnorm_sum : ∑ k : {k // k ∉ C}, ‖E.res g z k.1 k.1 - R k k‖ ≤ 360 / z.im := by
        calc ∑ k : {k // k ∉ C}, ‖E.res g z k.1 k.1 - R k k‖
            ≤ ∑ k : {k // k ∉ C}, ∑ c : {c // c ∈ C}, ∑ d : {d // d ∈ C},
                (10 * z.re) * (‖E.res g z k.1 c.1‖ * ‖E.res g z d.1 k.1‖) :=
              Finset.sum_le_sum fun k _ ↦ by
                rw [hsub_kk k]
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_))
                rw [norm_mul, norm_mul, mul_comm ‖E.res g z k.1 c.1‖, mul_assoc]
                exact mul_le_mul_of_nonneg_right
                  ((Matrix.norm_apply_le_l2_opNorm GC⁻¹ c d).trans hGC_inv_op) (by positivity)
          _ = ∑ c : {c // c ∈ C}, ∑ d : {d // d ∈ C},
                (10 * z.re) * ∑ k : {k // k ∉ C}, ‖E.res g z k.1 c.1‖ * ‖E.res g z d.1 k.1‖ := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ ↦ ?_
              rw [← Finset.mul_sum]
          _ ≤ ∑ _c : {c // c ∈ C}, ∑ _d : {d // d ∈ C}, ((10 * z.re) * ((4 / z.re) / z.im)) :=
              Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun d _ ↦
                mul_le_mul_of_nonneg_left (hcd_sum c d) (by positivity)
          _ = (Fintype.card {c // c ∈ C} : ℝ) ^ 2 * ((10 * z.re) * ((4 / z.re) / z.im)) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ 3 ^ 2 * ((10 * z.re) * ((4 / z.re) / z.im)) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardC 2)
                (by positivity)
          _ = 360 / z.im := by field_simp [hzre_pos.ne', hz.ne']; ring
      calc ‖∑ k : {k // k ∉ C}, (E.s a.1 k.1 : ℂ) * (E.res g z k.1 k.1 - R k k)‖
          ≤ ∑ k : {k // k ∉ C}, (c₂ / N) * ‖E.res g z k.1 k.1 - R k k‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (E.hs_nonneg _ _)]
              exact mul_le_mul_of_nonneg_right (E.hs_le a.1 k.1) (norm_nonneg _))
        _ = (c₂ / N) * ∑ k : {k // k ∉ C}, ‖E.res g z k.1 k.1 - R k k‖ := by
            rw [← Finset.mul_sum]
        _ ≤ (c₂ / N) * (360 / z.im) := mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
        _ = 360 * c₂ / (N * z.im) := by ring
    have hT5 : ‖∑ k : {k // k ∉ C}, ((E.s a.1 k.1 - μk k : ℝ) : ℂ) * R k k‖ ≤
        8 * C_v * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) / z.re := by
      have hmatch (k : {k // k ∉ C}) :
          |E.s a.1 k.1 - μk k| ≤ 2 * C_v * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4) := by
        rw [abs_sub_comm]
        have hmom := hermOfCoord_cut_moments E (fun _ ↦ 0) a.2 k.2
        simpa only [μk, hmom.2.2.2.1] using hmom.2.2.2.2.2.1
      calc ‖∑ k : {k // k ∉ C}, ((E.s a.1 k.1 - μk k : ℝ) : ℂ) * R k k‖
          ≤ ∑ k : {k // k ∉ C},
              ((2 * C_v * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4)) * (4 / z.re)) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul (hmatch k) (hR_bdd k k) (norm_nonneg _) (by positivity))
        _ = (Fintype.card {k // k ∉ C} : ℝ) *
              ((2 * C_v * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4)) * (4 / z.re)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * ((2 * C_v * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4)) * (4 / z.re)) :=
            mul_le_mul_of_nonneg_right hcardCc (by positivity)
        _ = 8 * C_v * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) / z.re := by
            have hpow : (N : ℝ) * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4) =
                (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) := by
              rw [mul_comm, ← Real.rpow_add_one hNpos.ne']; congr 1; ring
            calc (N : ℝ) * ((2 * C_v * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4)) * (4 / z.re))
                = 8 * C_v * ((N : ℝ) * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4)) / z.re := by ring
              _ = 8 * C_v * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) / z.re := by rw [hpow]
    have hT6 : ‖∑ k : {k // k ∉ C}, hermOfCoord g a.1 k.1 *
        ∑ l : {l // l ∉ C}, R k l * E.M₂ l.1 b.1‖ ≤
        Real.sqrt (2 * C_v + 1) * Real.sqrt (C_M * (4 / z.re) / (N * z.im)) := by
      have hw_l2 : ∑ k : {k // k ∉ C}, ‖∑ l : {l // l ∉ C}, R k l * E.M₂ l.1 b.1‖ ^ 2 ≤
          C_M * (4 / z.re) / (N * z.im) := by
        have h1 := sum_norm_res_mulVec_sq_le hRherm hz (hM2_col b) (by positivity) hR_im
        calc ∑ k : {k // k ∉ C}, ‖∑ l : {l // l ∉ C}, R k l * E.M₂ l.1 b.1‖ ^ 2
            ≤ (Fintype.card {k // k ∉ C} : ℝ) * (C_M / (N : ℝ) ^ 2) * ((4 / z.re) / z.im) := by
              simpa [R, Matrix.mulVec, dotProduct] using h1
          _ ≤ (N : ℝ) * (C_M / (N : ℝ) ^ 2) * ((4 / z.re) / z.im) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcardCc (by positivity))
                (by positivity)
          _ = C_M * (4 / z.re) / (N * z.im) := by field_simp [hNpos.ne', hzre_pos.ne', hz.ne']
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset {k // k ∉ C})
        (fun k ↦ ‖hermOfCoord g a.1 k.1‖) (fun k ↦ ‖∑ l : {l // l ∉ C}, R k l * E.M₂ l.1 b.1‖)
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity)]
      calc ‖∑ k : {k // k ∉ C}, hermOfCoord g a.1 k.1 *
              ∑ l : {l // l ∉ C}, R k l * E.M₂ l.1 b.1‖ ^ 2
          ≤ (∑ k : {k // k ∉ C}, ‖hermOfCoord g a.1 k.1‖ *
              ‖∑ l : {l // l ∉ C}, R k l * E.M₂ l.1 b.1‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
              (Finset.sum_le_sum fun k _ ↦ by rw [norm_mul])) 2
        _ ≤ (∑ k : {k // k ∉ C}, ‖hermOfCoord g a.1 k.1‖ ^ 2) *
              ∑ k : {k // k ∉ C}, ‖∑ l : {l // l ∉ C}, R k l * E.M₂ l.1 b.1‖ ^ 2 := hcs
        _ ≤ (2 * C_v + 1) * (C_M * (4 / z.re) / (N * z.im)) :=
            mul_le_mul (hg_row i a) hw_l2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by linarith)
    have hT7 : ‖∑ l : {l // l ∉ C}, star (hermOfCoord g b.1 l.1) *
        ∑ k : {k // k ∉ C}, E.M₂ a.1 k.1 * R k l‖ ≤
        Real.sqrt (2 * C_v + 1) * Real.sqrt (C_M * (4 / z.re) / (N * z.im)) := by
      have hw_pt (l : {l // l ∉ C}) :
          ‖∑ k : {k // k ∉ C}, E.M₂ a.1 k.1 * R k l‖ ^ 2 ≤
            (C_M / (N : ℝ) ^ 2) * ((4 / z.re) / z.im) := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset {k // k ∉ C})
          (fun k ↦ ‖E.M₂ a.1 k.1‖) (fun k ↦ ‖R k l‖)
        have hcol : ∑ k : {k // k ∉ C}, ‖R k l‖ ^ 2 ≤ (4 / z.re) / z.im := by
          dsimp only [R]; rw [sum_norm_inv_sub_smul_one_col_sq hRherm hz.ne' l]
          exact div_le_div_of_nonneg_right (hR_im l) hz.le
        calc ‖∑ k : {k // k ∉ C}, E.M₂ a.1 k.1 * R k l‖ ^ 2
            ≤ (∑ k : {k // k ∉ C}, ‖E.M₂ a.1 k.1‖ * ‖R k l‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
                (Finset.sum_le_sum fun k _ ↦ by rw [norm_mul])) 2
          _ ≤ (∑ k : {k // k ∉ C}, ‖E.M₂ a.1 k.1‖ ^ 2) * ∑ k : {k // k ∉ C}, ‖R k l‖ ^ 2 := hcs
          _ ≤ (C_M / (N : ℝ) ^ 2) * ((4 / z.re) / z.im) :=
              mul_le_mul (hM2_row a) hcol (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      have hw_l2 : ∑ l : {l // l ∉ C}, ‖∑ k : {k // k ∉ C}, E.M₂ a.1 k.1 * R k l‖ ^ 2 ≤
          C_M * (4 / z.re) / (N * z.im) := by
        calc ∑ l : {l // l ∉ C}, ‖∑ k : {k // k ∉ C}, E.M₂ a.1 k.1 * R k l‖ ^ 2
            ≤ ∑ _l : {l // l ∉ C}, ((C_M / (N : ℝ) ^ 2) * ((4 / z.re) / z.im)) :=
              Finset.sum_le_sum fun l _ ↦ hw_pt l
          _ = (Fintype.card {l // l ∉ C} : ℝ) * ((C_M / (N : ℝ) ^ 2) * ((4 / z.re) / z.im)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (N : ℝ) * ((C_M / (N : ℝ) ^ 2) * ((4 / z.re) / z.im)) :=
              mul_le_mul_of_nonneg_right hcardCc (by positivity)
          _ = C_M * (4 / z.re) / (N * z.im) := by field_simp [hNpos.ne', hzre_pos.ne', hz.ne']
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset {l // l ∉ C})
        (fun l ↦ ‖hermOfCoord g b.1 l.1‖) (fun l ↦ ‖∑ k : {k // k ∉ C}, E.M₂ a.1 k.1 * R k l‖)
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity)]
      calc ‖∑ l : {l // l ∉ C}, star (hermOfCoord g b.1 l.1) *
              ∑ k : {k // k ∉ C}, E.M₂ a.1 k.1 * R k l‖ ^ 2
          ≤ (∑ l : {l // l ∉ C}, ‖hermOfCoord g b.1 l.1‖ *
              ‖∑ k : {k // k ∉ C}, E.M₂ a.1 k.1 * R k l‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
              (Finset.sum_le_sum fun l _ ↦ by rw [norm_mul, norm_star])) 2
        _ ≤ (∑ l : {l // l ∉ C}, ‖hermOfCoord g b.1 l.1‖ ^ 2) *
              ∑ l : {l // l ∉ C}, ‖∑ k : {k // k ∉ C}, E.M₂ a.1 k.1 * R k l‖ ^ 2 := hcs
        _ ≤ (2 * C_v + 1) * (C_M * (4 / z.re) / (N * z.im)) :=
            mul_le_mul (hg_row i b) hw_l2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by linarith)
    have hT8 : ‖∑ k : {k // k ∉ C}, E.M₂ a.1 k.1 * ∑ l : {l // l ∉ C}, R k l * E.M₂ l.1 b.1‖ ≤
        (C_M / N) * Real.sqrt ((4 / z.re) / (N * z.im)) := by
      have h1 := norm_star_dotProduct_res_mulVec_le hRherm hz (by positivity)
        (hM2_col a) (hM2_col b) (by positivity) hR_im
      have heq : ∑ k : {k // k ∉ C}, E.M₂ a.1 k.1 * ∑ l : {l // l ∉ C}, R k l * E.M₂ l.1 b.1 =
          star (fun k : {k // k ∉ C} ↦ E.M₂ k.1 a.1) ⬝ᵥ
            (R *ᵥ (fun l : {l // l ∉ C} ↦ E.M₂ l.1 b.1)) := by
        rw [dotProduct]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hs := congrFun (congrFun E.hM₂_herm.eq a.1) k.1
        rw [Matrix.conjTranspose_apply] at hs
        simp only [Pi.star_apply, hs, Matrix.mulVec, dotProduct]
      rw [heq]
      refine h1.trans ?_
      calc (C_M / (N : ℝ) ^ 2) * Real.sqrt ((Fintype.card {k // k ∉ C} : ℝ) * ((4 / z.re) / z.im))
          ≤ (C_M / (N : ℝ) ^ 2) * Real.sqrt ((N : ℝ) * ((4 / z.re) / z.im)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hcardCc
              (by positivity))) (by positivity)
        _ = (C_M / N) * Real.sqrt ((4 / z.re) / (N * z.im)) := by
            have hsqN : Real.sqrt (N : ℝ) ^ 2 = N := Real.sq_sqrt hNpos.le
            have hrt : Real.sqrt ((N : ℝ) * ((4 / z.re) / z.im)) / N =
                Real.sqrt ((4 / z.re) / (N * z.im)) := by
              refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
              rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
              field_simp [hNpos.ne', hzre_pos.ne', hz.ne']
            calc (C_M / (N : ℝ) ^ 2) * Real.sqrt ((N : ℝ) * ((4 / z.re) / z.im))
                = (C_M / N) * (Real.sqrt ((N : ℝ) * ((4 / z.re) / z.im)) / N) := by ring
              _ = (C_M / N) * Real.sqrt ((4 / z.re) / (N * z.im)) := by rw [hrt]
    have hdiag_id : (if a = b then
        resolventTransform (semicircleReal 0 1) z +
          (∑ k : Fin N, (E.s a.1 k : ℂ) * (E.res g z k k - blockResolvent (E.blockTotal g) z k k)) -
          ∑ k : {k // k ∉ C}, R k k * ((‖hermOfCoord g a.1 k.1‖ ^ 2 : ℝ) : ℂ) else 0) =
        if a = b then
          (resolventTransform (semicircleReal 0 1) z -
            ∑ k : Fin N, (E.s a.1 k : ℂ) * blockResolvent (E.blockTotal g) z k k) +
          (∑ k : {k // k ∈ C}, (E.s a.1 k.1 : ℂ) * E.res g z k.1 k.1) +
          (∑ k : {k // k ∉ C}, (E.s a.1 k.1 : ℂ) * (E.res g z k.1 k.1 - R k k)) +
          (∑ k : {k // k ∉ C}, ((E.s a.1 k.1 - μk k : ℝ) : ℂ) * R k k) -
          (∑ k : {k // k ∉ C}, R k k * ((‖hermOfCoord g a.1 k.1‖ ^ 2 - μk k : ℝ) : ℂ))
        else 0 := by
      split_ifs with hab
      · have hsplit_s : ∑ k : Fin N, (E.s a.1 k : ℂ) * E.res g z k k =
            (∑ k : {k // k ∈ C}, (E.s a.1 k.1 : ℂ) * E.res g z k.1 k.1) +
              ∑ k : {k // k ∉ C}, (E.s a.1 k.1 : ℂ) * E.res g z k.1 k.1 := by
          rw [← Finset.sum_add_sum_compl C, ← Finset.sum_coe_sort C, ← Finset.sum_coe_sort Cᶜ]
          congr 1
          exact Finset.sum_bij (fun k _ ↦ ⟨k.1, Finset.mem_compl.mp k.2⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
            (fun y _ ↦ ⟨⟨y.1, Finset.mem_compl.mpr y.2⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl
        have hsub_s : ∑ k : Fin N, (E.s a.1 k : ℂ) *
            (E.res g z k k - blockResolvent (E.blockTotal g) z k k) =
            (∑ k : Fin N, (E.s a.1 k : ℂ) * E.res g z k k) -
              ∑ k : Fin N, (E.s a.1 k : ℂ) * blockResolvent (E.blockTotal g) z k k := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [hsub_s, hsplit_s]
        have hcomb : (∑ k : {k // k ∉ C}, (E.s a.1 k.1 : ℂ) * (E.res g z k.1 k.1 - R k k)) +
            (∑ k : {k // k ∉ C}, ((E.s a.1 k.1 - μk k : ℝ) : ℂ) * R k k) -
            (∑ k : {k // k ∉ C}, R k k * ((‖hermOfCoord g a.1 k.1‖ ^ 2 - μk k : ℝ) : ℂ)) =
            (∑ k : {k // k ∉ C}, (E.s a.1 k.1 : ℂ) * E.res g z k.1 k.1) -
              ∑ k : {k // k ∉ C}, R k k * ((‖hermOfCoord g a.1 k.1‖ ^ 2 : ℝ) : ℂ) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
        linear_combination -hcomb
      · rfl
    have htotal : (GC⁻¹ - MC⁻¹) a b +
        (if a = b then ∑ k : Fin N, (E.s a.1 k : ℂ) *
          (E.res g z k k - blockResolvent (E.blockTotal g) z k k) else 0) =
        (E.mat g a.1 b.1 - E.blockTotal g a.1 b.1) +
        (if a = b then
          (resolventTransform (semicircleReal 0 1) z -
            ∑ k : Fin N, (E.s a.1 k : ℂ) * blockResolvent (E.blockTotal g) z k k) +
          (∑ k : {k // k ∈ C}, (E.s a.1 k.1 : ℂ) * E.res g z k.1 k.1) +
          (∑ k : {k // k ∉ C}, (E.s a.1 k.1 : ℂ) * (E.res g z k.1 k.1 - R k k)) +
          (∑ k : {k // k ∉ C}, ((E.s a.1 k.1 - μk k : ℝ) : ℂ) * R k k) -
          (∑ k : {k // k ∉ C}, R k k * ((‖hermOfCoord g a.1 k.1‖ ^ 2 - μk k : ℝ) : ℂ))
        else 0) -
        (∑ k : {k // k ∉ C}, ∑ l : {l // l ∉ C},
          (if a.1 = b.1 ∧ k = l then (0 : ℂ) else R k l) *
            hermOfCoord g a.1 k.1 * star (hermOfCoord g b.1 l.1)) -
        (∑ k : {k // k ∉ C}, hermOfCoord g a.1 k.1 * ∑ l : {l // l ∉ C}, R k l * E.M₂ l.1 b.1) -
        (∑ l : {l // l ∉ C}, star (hermOfCoord g b.1 l.1) *
          ∑ k : {k // k ∉ C}, E.M₂ a.1 k.1 * R k l) -
        (∑ k : {k // k ∉ C}, E.M₂ a.1 k.1 * ∑ l : {l // l ∉ C}, R k l * E.M₂ l.1 b.1) := by
      rw [Matrix.sub_apply, hGC_inv_ab, hMC_ab, hquad_exp, hdiag_split, ← hdiag_id]
      split_ifs <;> ring
    have hdiag_norm : ‖if a = b then
          (resolventTransform (semicircleReal 0 1) z -
            ∑ k : Fin N, (E.s a.1 k : ℂ) * blockResolvent (E.blockTotal g) z k k) +
          (∑ k : {k // k ∈ C}, (E.s a.1 k.1 : ℂ) * E.res g z k.1 k.1) +
          (∑ k : {k // k ∉ C}, (E.s a.1 k.1 : ℂ) * (E.res g z k.1 k.1 - R k k)) +
          (∑ k : {k // k ∉ C}, ((E.s a.1 k.1 - μk k : ℝ) : ℂ) * R k k) -
          (∑ k : {k // k ∉ C}, R k k * ((‖hermOfCoord g a.1 k.1‖ ^ 2 - μk k : ℝ) : ℂ))
        else 0‖ ≤
        (c₃ / N + c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) *
          (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24)) +
        12 * c₂ / (N * z.re) + 360 * c₂ / (N * z.im) +
        8 * C_v * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) / z.re + τ_D := by
      split_ifs
      · refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hT2 hT3))
            hT4)) hT5)) (hD_bd a))
      · rw [norm_zero]; positivity
    rw [htotal]
    have htri := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add hT1 hdiag_norm)) (hQ_bd a b))) hT6)) hT7)) hT8)
    refine htri.trans_eq ?_; dsimp only [ε_R]; ring
  · intro a j
    have hoff := res_offblock_eq_neg_mul (E.isHermitian_mat g) hz.ne' C a.2 j.2
    rw [E.res_def, hoff, norm_neg]
    have hM2_lin (c : {c // c ∈ C}) :
        ‖∑ k : {k // k ∉ C}, E.M₂ c.1 k.1 * R k j‖ ≤
          Real.sqrt (C_M * (4 / z.re) / ((N : ℝ) ^ 2 * z.im)) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset {k // k ∉ C})
        (fun k ↦ ‖E.M₂ c.1 k.1‖) (fun k ↦ ‖R k j‖)
      have hcol : ∑ k : {k // k ∉ C}, ‖R k j‖ ^ 2 ≤ (4 / z.re) / z.im := by
        dsimp only [R]
        rw [sum_norm_inv_sub_smul_one_col_sq hRherm hz.ne' j]
        exact div_le_div_of_nonneg_right (hR_im j) hz.le
      refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
      rw [Real.sq_sqrt (by positivity)]
      calc ‖∑ k : {k // k ∉ C}, E.M₂ c.1 k.1 * R k j‖ ^ 2
          ≤ (∑ k : {k // k ∉ C}, ‖E.M₂ c.1 k.1‖ * ‖R k j‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
              (Finset.sum_le_sum fun k _ ↦ by rw [norm_mul])) 2
        _ ≤ (∑ k : {k // k ∉ C}, ‖E.M₂ c.1 k.1‖ ^ 2) * ∑ k : {k // k ∉ C}, ‖R k j‖ ^ 2 := hcs
        _ ≤ (C_M / (N : ℝ) ^ 2) * ((4 / z.re) / z.im) :=
            mul_le_mul (hM2_row c) hcol (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ = C_M * (4 / z.re) / ((N : ℝ) ^ 2 * z.im) := by ring
    have hinner (c : {c // c ∈ C}) :
        ‖∑ k : {k // k ∉ C}, E.mat g c.1 k.1 * R k j‖ ≤
          τ_L + Real.sqrt (C_M * (4 / z.re) / ((N : ℝ) ^ 2 * z.im)) := by
      have hsplit : ∑ k : {k // k ∉ C}, E.mat g c.1 k.1 * R k j =
          (∑ k : {k // k ∉ C}, hermOfCoord g c.1 k.1 * R k j) +
            ∑ k : {k // k ∉ C}, E.M₂ c.1 k.1 * R k j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hH_off c k, add_mul]
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add (hL_bd c j) (hM2_lin c))
    calc ‖∑ b : {b // b ∈ C}, (E.mat g - z • 1)⁻¹ a.1 b.1 *
            ∑ k : {k // k ∉ C}, E.mat g b.1 k.1 * R k j‖
        ≤ ∑ b : {b // b ∈ C}, ‖(E.mat g - z • 1)⁻¹ a.1 b.1‖ *
            ‖∑ k : {k // k ∉ C}, E.mat g b.1 k.1 * R k j‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ by rw [norm_mul])
      _ ≤ ∑ _b : {b // b ∈ C}, ((4 / z.re) *
            (τ_L + Real.sqrt (C_M * (4 / z.re) / ((N : ℝ) ^ 2 * z.im)))) :=
          Finset.sum_le_sum fun b _ ↦
            mul_le_mul (by
              simpa only [GC, E.res_def, Matrix.submatrix_apply] using
                (Matrix.norm_apply_le_l2_opNorm GC a b).trans hGC_op) (hinner b)
              (norm_nonneg _) (by positivity)
      _ = (Fintype.card {b // b ∈ C} : ℝ) *
            ((4 / z.re) * (τ_L + Real.sqrt (C_M * (4 / z.re) / ((N : ℝ) ^ 2 * z.im)))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * ((4 / z.re) * (τ_L + Real.sqrt (C_M * (4 / z.re) / ((N : ℝ) ^ 2 * z.im)))) :=
          have hL_nn : 0 ≤ τ_L := (norm_nonneg _).trans (hL_bd a j)
          mul_le_mul_of_nonneg_right hcardC (by positivity)
      _ = (12 / z.re) * (τ_L + Real.sqrt (C_M * (4 / z.re) / ((N : ℝ) ^ 2 * z.im))) := by ring

end

end ProbabilityTheory
