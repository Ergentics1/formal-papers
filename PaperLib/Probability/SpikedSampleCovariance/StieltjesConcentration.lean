module

public import PaperLib.Probability.SpikedSampleCovariance.ResolventAlgebra

import PaperLib.Probability.RandomMatrix.SpectralConcentration
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Column Independence and McDiarmid Concentration for Stieltjes Transforms

This module provides the measurability, column-independence, operator-norm, and McDiarmid
bounded-differences concentration infrastructure for the Silverstein proof of the anisotropic
Marchenko–Pastur bulk law:

1. **Analytic and operator-norm helpers**: `L¹`/`L²` and Cauchy–Schwarz bounds, quadratic
   triangle inequalities, trace-vs-operator-norm bounds, and complexified square-root identities.
2. **Measurability and column independence**: entrywise/resolvent measurability, `L⁴` membership
   of complexified entries, mutual independence of columns of `IsStandardizedFourthMomentMatrix`,
   and independence of leave-one-column-out sums `anisoColSumErase` from the omitted column.
3. **McDiarmid concentration and Borel–Cantelli**: bounded-differences exponential tail bounds
   `measureReal_norm_stieltjesOfCols_sub_mean_ge_le` and
   `measureReal_norm_resolventTransform_anisotropicSampleCovariance_sub_mean_ge_le` for the
   empirical Stieltjes transform, `O(n⁻¹)` variance bounds for the weighted resolvent trace
   `weightedTraceOfCols`, and almost-sure fluctuation vanishing
   `ae_tendsto_resolventTransform_anisotropicSampleCovariance_sub_mean`.
-/

public section

open Complex Filter Function MeasureTheory Matrix Set Topology
open scoped ComplexOrder ENNReal MatrixOrder

namespace ProbabilityTheory

/-! ### Analytic, `L²`, operator-norm, and measurability helpers -/

section Helpers

/-- On a probability space, the `L¹` norm is bounded by the `L²` norm. -/
theorem integral_norm_le_sqrt_integral_norm_sq {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] {f : Ω → E}
    (hf : MemLp f 2 P) :
    ∫ ω, ‖f ω‖ ∂P ≤ Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P) := by
  have hvar := variance_nonneg (fun ω ↦ ‖f ω‖) P
  rw [variance_eq_sub hf.norm] at hvar
  exact Real.le_sqrt_of_sq_le (by simpa only [Pi.pow_apply, sub_nonneg] using hvar)

/-- Complex `L²` Cauchy–Schwarz inequality in integral form. -/
theorem integral_norm_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℂ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, ‖f ω * g ω‖ ∂P ≤ Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P) * Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂P) := by
  have h := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all P fun ω ↦ norm_nonneg (f ω)) (ae_of_all P fun ω ↦ norm_nonneg (g ω))
    (by simpa using hf.norm) (by simpa using hg.norm)
  simpa only [norm_mul, Real.rpow_two, Real.sqrt_eq_rpow, one_div] using h

private lemma exp_neg_le_two_div_sq {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 2 / x ^ 2 := by
  have hsum := Real.sum_le_exp_of_nonneg hx.le 3
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  have hsq : x ^ 2 / 2 ≤ Real.exp x := by linarith
  rw [Real.exp_neg]
  calc
    (Real.exp x)⁻¹ ≤ (x ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hsq
    _ = 2 / x ^ 2 := by field_simp

/-- Three-term squared norm triangle inequality. -/
theorem norm_add_add_sq_le {a b c : ℂ} :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have htri : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
  have h1 : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

/-- Two-term squared norm triangle inequality. -/
theorem norm_add_sq_le {a b : ℂ} : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- Trace norm bound `‖M.trace‖ ≤ p * ‖toEuclideanCLM M‖`. -/
theorem norm_trace_le_card_mul_toEuclideanCLM {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ) :
    ‖M.trace‖ ≤ (p : ℝ) * ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) M‖ := by
  have hdiag (i : Fin p) : ‖M i i‖ ≤ ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) M‖ := by
    let ei : EuclideanSpace ℂ (Fin p) := EuclideanSpace.single i 1
    have hei : ‖ei‖ = 1 := by simp [ei]
    have hval : (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) M ei i = M i i := by
      change (M *ᵥ ei.ofLp) i = M i i
      simp [ei, mulVec, dotProduct]
    calc
      ‖M i i‖ = ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) M ei i‖ := by rw [hval]
      _ ≤ ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) M ei‖ := PiLp.norm_apply_le _ i
      _ ≤ ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) M‖ * ‖ei‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ = ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) M‖ := by rw [hei, mul_one]
  calc
    ‖M.trace‖ = ‖∑ i : Fin p, M i i‖ := rfl
    _ ≤ ∑ i : Fin p, ‖M i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin p, ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) M‖ :=
      Finset.sum_le_sum fun i _ ↦ hdiag i
    _ = (p : ℝ) * ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) M‖ := by simp

/-- Submultiplicativity of `‖toEuclideanCLM ·‖` for square complex matrices. -/
theorem norm_toEuclideanCLM_mul_le {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℂ) :
    ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) (A * B)‖ ≤
      ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) A‖ *
        ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) B‖ := by
  open scoped Matrix.Norms.L2Operator in
  have h (M : Matrix (Fin p) (Fin p) ℂ) :
      ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) M‖ = ‖M‖ := by
    rw [Matrix.l2_opNorm_def]; rfl
  rw [h, h, h]
  exact norm_mul_le A B

/-- Resolvent operator-norm bound `‖toEuclideanCLM (S - z • 1)⁻¹‖ ≤ z.im⁻¹`. -/
theorem norm_toEuclideanCLM_inv_sub_smul_one_le {p : ℕ} {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) (S - z • 1)⁻¹‖ ≤ z.im⁻¹ := by
  open scoped Matrix.Norms.L2Operator in
  have h : ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) (S - z • 1)⁻¹‖ =
      ‖(S - z • 1)⁻¹‖ := by
    rw [Matrix.l2_opNorm_def]; rfl
  rw [h, ← abs_of_pos hz]
  exact hS.l2_opNorm_inv_sub_smul_one_le hz.ne'

/-- Complexification of `CFC.sqrt A` for real PSD `A` is Hermitian and squares to `A_ℂ`. -/
theorem sqrt_map_ofReal_props {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) :
    let B := (CFC.sqrt A).map Complex.ofReal
    B.IsHermitian ∧ B * B = A.map Complex.ofReal := by
  have hsqrt_herm : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian
  refine ⟨hsqrt_herm.map_ofReal, ?_⟩
  ext i j
  have hsq := congrFun (congrFun (CFC.sqrt_mul_sqrt_self A hA.nonneg) i) j
  simp only [Matrix.mul_apply, Matrix.map_apply] at hsq ⊢
  rw [← hsq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by simp

open scoped Matrix.Norms.L2Operator in
/-- Squared Euclidean operator norm of `(CFC.sqrt A).map Complex.ofReal` is bounded by `C`. -/
theorem norm_toEuclideanCLM_sqrt_map_ofReal_sq_le {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) {C : ℝ} (hAC : ‖A‖ ≤ C) :
    ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) ((CFC.sqrt A).map Complex.ofReal)‖ ^ 2 ≤ C := by
  set B := (CFC.sqrt A).map Complex.ofReal
  obtain ⟨hBh, hBB⟩ := sqrt_map_ofReal_props hA
  have hl2 : ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) B‖ = ‖B‖ := by
    rw [Matrix.l2_opNorm_def]; rfl
  rw [hl2, sq, ← CStarRing.norm_star_mul_self, star_eq_conjTranspose, hBh.eq, hBB]
  exact (Matrix.l2_opNorm_map_ofReal_le A).trans hAC

open scoped Matrix.Norms.L2Operator in
/-- Euclidean operator norm of `A.map Complex.ofReal` is bounded by `C` when `‖A‖ ≤ C`. -/
theorem norm_toEuclideanCLM_map_ofReal_le {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    {C : ℝ} (hAC : ‖A‖ ≤ C) :
    ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) (A.map Complex.ofReal)‖ ≤ C := by
  have hl2 : ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) (A.map Complex.ofReal)‖ =
      ‖A.map Complex.ofReal‖ := by
    rw [Matrix.l2_opNorm_def]; rfl
  rw [hl2]
  exact (Matrix.l2_opNorm_map_ofReal_le A).trans hAC

/-- Left multiplication by a fixed complex matrix is measurable. -/
theorem measurable_matrix_mul_const_left {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) :
    Measurable (fun M : Matrix (Fin p) (Fin p) ℂ ↦ A * M) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul Matrix.measurable_apply

/-- Right multiplication by a fixed complex matrix is measurable. -/
theorem measurable_matrix_mul_const_right {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) :
    Measurable (fun M : Matrix (Fin p) (Fin p) ℂ ↦ M * A) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun k _ ↦ Matrix.measurable_apply.mul measurable_const

private lemma measurable_matrix_trace {p : ℕ} :
    Measurable (fun M : Matrix (Fin p) (Fin p) ℂ ↦ M.trace) :=
  Finset.measurable_sum Finset.univ fun _ _ ↦ Matrix.measurable_apply

private lemma measurable_resolvent_shift {p : ℕ} (z : ℂ) :
    Measurable (fun M : Matrix (Fin p) (Fin p) ℂ ↦ (M - z • 1)⁻¹) :=
  TauCeti.measurable_matrix_inv.comp <| Measurable.of_eval_matrix _ fun _ _ ↦ by
    simp only [Matrix.sub_apply]; exact Matrix.measurable_apply.sub measurable_const

/-- `anisoColSum` is measurable in the column tuple. -/
theorem measurable_anisoColSum {p n : ℕ} (B : Matrix (Fin p) (Fin p) ℂ) :
    Measurable (fun cols : Fin n → Fin p → ℝ ↦ anisoColSum B n cols) := by
  refine Measurable.of_eval_matrix _ fun a b ↦ ?_
  have heval : (fun cols : Fin n → Fin p → ℝ ↦ anisoColSum B n cols a b) =
      fun cols ↦ ∑ j : Fin n, (Complex.ofReal (n : ℝ)⁻¹) *
        ((∑ k : Fin p, B a k * (cols j k : ℂ)) * star (∑ k : Fin p, B b k * (cols j k : ℂ))) := by
    funext cols
    rw [anisoColSum_def, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.smul_apply, Matrix.vecMulVec_apply, mulVec, dotProduct]
  rw [heval]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul ?_
  have hlin (r : Fin p) : Measurable (fun cols : Fin n → Fin p → ℝ ↦
      ∑ k : Fin p, B r k * (cols j k : ℂ)) :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul <| Complex.continuous_ofReal.measurable.comp <|
        (measurable_pi_apply k).comp (measurable_pi_apply j)
  exact (hlin a).mul (continuous_star.measurable.comp (hlin b))

/-- `anisoColSumErase` is measurable in the column tuple. -/
theorem measurable_anisoColSumErase {p n : ℕ} (B : Matrix (Fin p) (Fin p) ℂ) (j : Fin n) :
    Measurable (fun cols : Fin n → Fin p → ℝ ↦ anisoColSumErase B n cols j) := by
  refine Measurable.of_eval_matrix _ fun a b ↦ ?_
  have heval : (fun cols : Fin n → Fin p → ℝ ↦ anisoColSumErase B n cols j a b) =
      fun cols ↦ ∑ l ∈ Finset.univ.erase j, (Complex.ofReal (n : ℝ)⁻¹) *
        ((∑ k : Fin p, B a k * (cols l k : ℂ)) * star (∑ k : Fin p, B b k * (cols l k : ℂ))) := by
    funext cols
    rw [anisoColSumErase_def, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [Matrix.smul_apply, Matrix.vecMulVec_apply, mulVec, dotProduct]
  rw [heval]
  refine Finset.measurable_sum _ fun l _ ↦ measurable_const.mul ?_
  have hlin (r : Fin p) : Measurable (fun cols : Fin n → Fin p → ℝ ↦
      ∑ k : Fin p, B r k * (cols l k : ℂ)) :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul <| Complex.continuous_ofReal.measurable.comp <|
        (measurable_pi_apply k).comp (measurable_pi_apply l)
  exact (hlin a).mul (continuous_star.measurable.comp (hlin b))

/-- Each complexified entry of a standardized fourth-moment matrix lies in `L⁴(P)`. -/
theorem memLp_four_ofReal_entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n : ℕ} {Z : Ω → Matrix (Fin p) (Fin n) ℝ} {M₄ : ℝ}
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) (i : Fin p) (j : Fin n) :
    MemLp (fun ω ↦ (Z ω i j : ℂ)) 4 P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ (Z ω i j : ℂ)) P :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hZ.integrable_entry i j).aestronglyMeasurable
  rw [memLp_iff, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hmeas,
    eLpNorm'_eq_lintegral_eNorm]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
  have hfin : ∫⁻ ω, ‖(Z ω i j) ^ 4‖ₑ ∂P < ∞ :=
    (hZ.integrable_pow_four_entry i j).hasFiniteIntegral
  convert hfin using 1
  refine lintegral_congr fun ω ↦ ?_
  rw [ENNReal.toReal_ofNat, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
    eNorm_pow]
  congr 1
  simp [eNorm_eq_nnNorm, Complex.nnNorm_real]

/-- Columns of a standardized fourth-moment matrix are mutually independent. -/
theorem iIndepFun_columns {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} {Z : Ω → Matrix (Fin p) (Fin n) ℝ} {M₄ : ℝ}
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) :
    iIndepFun (fun (j : Fin n) ω (i : Fin p) ↦ Z ω i j) P := by
  let S : Fin n → Finset (Fin p × Fin n) := fun j ↦ Finset.univ.image fun i : Fin p ↦ (i, j)
  have hdisj : Pairwise (Disjoint on S) := by
    intro j₁ j₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨i₁, -, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨i₂, -, h⟩
    exact hne (Prod.mk.inj h).2.symm
  have hblk := hZ.iIndepFun.finsets_comp (fun ij ↦ hZ.aemeasurable_entry ij.1 ij.2) S hdisj
  let Φ (j : Fin n) : ((k : S j) → ℝ) → (Fin p → ℝ) :=
    fun u i ↦ u ⟨(i, j), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hΦ (j : Fin n) : Measurable (Φ j) := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
  simpa only [Function.comp_def, Φ] using hblk.comp Φ hΦ

/-- Entries within a fixed complexified column are mutually independent. -/
theorem iIndepFun_column_complex {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n : ℕ} {Z : Ω → Matrix (Fin p) (Fin n) ℝ} {M₄ : ℝ}
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) (j : Fin n) :
    iIndepFun (fun (i : Fin p) ω ↦ (Z ω i j : ℂ)) P := by
  have hreal : iIndepFun (fun (i : Fin p) ω ↦ Z ω i j) P :=
    hZ.iIndepFun.precomp (g := fun i : Fin p ↦ (i, j)) fun _ _ h ↦ (Prod.mk.inj h).1
  exact hreal.comp (fun _ ↦ Complex.ofReal) (fun _ ↦ Complex.continuous_ofReal.measurable)

/-- The leave-one-column-out matrix `anisoColSumErase B n cols j` is independent of column `j`. -/
theorem indepFun_anisoColSumErase_column {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} {Z : Ω → Matrix (Fin p) (Fin n) ℝ} {M₄ : ℝ}
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) (B : Matrix (Fin p) (Fin p) ℂ) (j : Fin n) :
    IndepFun (fun ω ↦ anisoColSumErase B n (fun l i ↦ Z ω i l) j)
      (fun ω (i : Fin p) ↦ (Z ω i j : ℂ)) P := by
  have hcol := iIndepFun_columns hZ
  have hcol_meas : ∀ l : Fin n, AEMeasurable (fun ω (i : Fin p) ↦ Z ω i l) P :=
    fun l ↦ aemeasurable_pi_iff.2 fun i ↦ hZ.aemeasurable_entry i l
  have hpair := hcol.indepFun_finset₀ (Finset.univ.erase j) {j}
    (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase j _)) hcol_meas
  let extend : ((l : Finset.univ.erase j) → Fin p → ℝ) → (Fin n → Fin p → ℝ) :=
    fun u l ↦ if h : l ∈ Finset.univ.erase j then u ⟨l, h⟩ else 0
  have hext_meas : Measurable extend := by
    refine measurable_pi_iff.2 fun l ↦ ?_
    by_cases h : l ∈ Finset.univ.erase j
    · simp only [extend, h, ↓reduceDIte]
      exact measurable_pi_apply (⟨l, h⟩ : Finset.univ.erase j)
    · simp only [extend, h, ↓reduceDIte]; exact measurable_const
  let Ψ₁ : ((l : Finset.univ.erase j) → Fin p → ℝ) → Matrix (Fin p) (Fin p) ℂ :=
    fun u ↦ anisoColSumErase B n (extend u) j
  have hΨ₁ : Measurable Ψ₁ := (measurable_anisoColSumErase B j).comp hext_meas
  let Ψ₂ : ((l : ({j} : Finset (Fin n))) → Fin p → ℝ) → (Fin p → ℂ) :=
    fun v i ↦ (v ⟨j, Finset.mem_singleton_self j⟩ i : ℂ)
  have hΨ₂ : Measurable Ψ₂ := measurable_pi_iff.2 fun i ↦
    Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply i).comp (measurable_pi_apply _))
  have hcomp := hpair.comp hΨ₁ hΨ₂
  have hleft : (fun ω ↦ Ψ₁ (fun l : Finset.univ.erase j ↦ fun i ↦ Z ω i l.1)) =
      fun ω ↦ anisoColSumErase B n (fun l i ↦ Z ω i l) j := by
    funext ω
    simp only [Ψ₁, anisoColSumErase_def]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    simp [extend, Finset.ne_of_mem_erase hl]
  simpa only [Function.comp_def, hleft, Ψ₂] using hcomp

/-- Column tuple of a standardized fourth-moment matrix is a.e.-measurable. -/
theorem aemeasurable_cols {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n : ℕ} {Z : Ω → Matrix (Fin p) (Fin n) ℝ} {M₄ : ℝ}
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) :
    AEMeasurable (fun ω (j : Fin n) (i : Fin p) ↦ Z ω i j) P :=
  aemeasurable_pi_iff.2 fun j ↦ aemeasurable_pi_iff.2 fun i ↦ hZ.aemeasurable_entry i j

end Helpers

/-! ### McDiarmid concentration and almost-sure Stieltjes fluctuation vanishing -/

section Concentration

/-- Normalized resolvent trace of `anisoColSum B n cols` as a function of the column tuple. -/
noncomputable def stieltjesOfCols {p n : ℕ} (B : Matrix (Fin p) (Fin p) ℂ) (z : ℂ)
    (cols : Fin n → Fin p → ℝ) : ℂ :=
  ((p : ℂ)⁻¹) * (anisoColSum B n cols - z • 1)⁻¹.trace

/-- Definitional formula for `stieltjesOfCols`. -/
theorem stieltjesOfCols_def {p n : ℕ} (B : Matrix (Fin p) (Fin p) ℂ) (z : ℂ)
    (cols : Fin n → Fin p → ℝ) :
    stieltjesOfCols B z cols = ((p : ℂ)⁻¹) * (anisoColSum B n cols - z • 1)⁻¹.trace := by rfl

/-- Weighted resolvent trace `n⁻¹ tr (A_ℂ R)` as a function of the column tuple. -/
noncomputable def weightedTraceOfCols {p n : ℕ} (B Aℂ : Matrix (Fin p) (Fin p) ℂ) (z : ℂ)
    (cols : Fin n → Fin p → ℝ) : ℂ :=
  (Complex.ofReal (n : ℝ)⁻¹) * (Aℂ * (anisoColSum B n cols - z • 1)⁻¹).trace

/-- Definitional formula for `weightedTraceOfCols`. -/
theorem weightedTraceOfCols_def {p n : ℕ} (B Aℂ : Matrix (Fin p) (Fin p) ℂ) (z : ℂ)
    (cols : Fin n → Fin p → ℝ) :
    weightedTraceOfCols B Aℂ z cols =
      (Complex.ofReal (n : ℝ)⁻¹) * (Aℂ * (anisoColSum B n cols - z • 1)⁻¹).trace := by rfl

/-- Identification of the empirical resolvent transform of `anisotropicSampleCovariance A Z`
with `stieltjesOfCols`. -/
theorem resolventTransform_anisotropicSampleCovariance_eq_stieltjesOfCols
    {p n : ℕ} [Nonempty (Fin p)] (A : Matrix (Fin p) (Fin p) ℝ) (Z : Matrix (Fin p) (Fin n) ℝ)
    {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform
        ((Matrix.anisotropicSampleCovariance A Z).spectralMeasure
          (Matrix.isHermitian_anisotropicSampleCovariance A Z) : Measure ℝ) z =
      stieltjesOfCols ((CFC.sqrt A).map Complex.ofReal) z (fun j i ↦ Z i j) := by
  have hS := Matrix.isHermitian_anisotropicSampleCovariance A Z
  have hmap := Matrix.anisotropicSampleCovariance_map_ofReal_eq_anisoColSum A Z
  have hspec : ((Matrix.anisotropicSampleCovariance A Z).map Complex.ofReal).spectralMeasure
      hS.map_ofReal = (Matrix.anisotropicSampleCovariance A Z).spectralMeasure hS :=
    Matrix.spectralMeasure_map_ofReal _ hS.map_ofReal
  rw [← hspec]
  have hres := Matrix.resolventTransform_spectralMeasure _ hS.map_ofReal
    (hS.map_ofReal.notMem_spectrum_of_im_ne_zero hz)
  rw [hres, Fintype.card_fin, hmap, stieltjesOfCols_def]

/-- `stieltjesOfCols` is measurable in the column tuple. -/
theorem measurable_stieltjesOfCols {p n : ℕ} (B : Matrix (Fin p) (Fin p) ℂ) (z : ℂ) :
    Measurable (stieltjesOfCols (n := n) B z) := by
  have h : stieltjesOfCols (n := n) B z =
      fun cols ↦ ((p : ℂ)⁻¹) * (anisoColSum B n cols - z • 1)⁻¹.trace :=
    funext fun cols ↦ stieltjesOfCols_def B z cols
  rw [h]
  exact measurable_const.mul <| measurable_matrix_trace.comp <|
    (measurable_resolvent_shift z).comp (measurable_anisoColSum B)

/-- `weightedTraceOfCols` is measurable in the column tuple. -/
theorem measurable_weightedTraceOfCols {p n : ℕ} (B Aℂ : Matrix (Fin p) (Fin p) ℂ) (z : ℂ) :
    Measurable (weightedTraceOfCols (n := n) B Aℂ z) := by
  have h : weightedTraceOfCols (n := n) B Aℂ z =
      fun cols ↦ (Complex.ofReal (n : ℝ)⁻¹) * (Aℂ * (anisoColSum B n cols - z • 1)⁻¹).trace :=
    funext fun cols ↦ weightedTraceOfCols_def B Aℂ z cols
  rw [h]
  exact measurable_const.mul <| measurable_matrix_trace.comp <|
    (measurable_matrix_mul_const_left Aℂ).comp <|
      (measurable_resolvent_shift z).comp (measurable_anisoColSum B)

/-- Uniform pointwise bound `‖stieltjesOfCols B z cols‖ ≤ z.im⁻¹`. -/
theorem norm_stieltjesOfCols_le {p n : ℕ} (B : Matrix (Fin p) (Fin p) ℂ) {z : ℂ}
    (hz : 0 < z.im) (cols : Fin n → Fin p → ℝ) :
    ‖stieltjesOfCols B z cols‖ ≤ z.im⁻¹ := by
  by_cases hp : p = 0
  · subst hp; rw [stieltjesOfCols_def]; simp [hz.le]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  have hS := (posSemidef_anisoColSum B n cols).isHermitian
  rw [stieltjesOfCols_def, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (p : ℝ)⁻¹ * ‖(anisoColSum B n cols - z • 1)⁻¹.trace‖
        ≤ (p : ℝ)⁻¹ * ((p : ℝ) * ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ))
            (anisoColSum B n cols - z • 1)⁻¹‖) :=
          mul_le_mul_of_nonneg_left (norm_trace_le_card_mul_toEuclideanCLM _) (by positivity)
    _ ≤ (p : ℝ)⁻¹ * ((p : ℝ) * z.im⁻¹) := by
          gcongr; exact norm_toEuclideanCLM_inv_sub_smul_one_le hS hz
    _ = z.im⁻¹ := by field_simp [hp_pos.ne']

private lemma norm_stieltjesOfCols_sub_le {p n : ℕ} (B : Matrix (Fin p) (Fin p) ℂ) {z : ℂ}
    (hz : 0 < z.im) {cols cols' : Fin n → Fin p → ℝ} {j : Fin n}
    (hagree : ∀ l, l ≠ j → cols l = cols' l) :
    ‖stieltjesOfCols B z cols - stieltjesOfCols B z cols'‖ ≤ 2 / ((p : ℝ) * z.im) := by
  by_cases hp : p = 0
  · subst hp; rw [stieltjesOfCols_def, stieltjesOfCols_def]; simp
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  have hS₁ := (posSemidef_anisoColSum B n cols).isHermitian
  have hS₂ := (posSemidef_anisoColSum B n cols').isHermitian
  rw [stieltjesOfCols_def, stieltjesOfCols_def, ← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
  have htr := hS₁.norm_trace_inv_sub_smul_one_sub_le_rank hS₂ hz.ne'
  rw [abs_of_pos hz] at htr
  have hrank : ((anisoColSum B n cols - anisoColSum B n cols').rank : ℝ) ≤ 2 := by
    simpa using Nat.cast_le (α := ℝ).mpr (rank_anisoColSum_sub_le_two B n hagree)
  calc
    (p : ℝ)⁻¹ * ‖(anisoColSum B n cols - z • 1)⁻¹.trace -
          (anisoColSum B n cols' - z • 1)⁻¹.trace‖
        ≤ (p : ℝ)⁻¹ * (2 / z.im) :=
          mul_le_mul_of_nonneg_left (htr.trans (div_le_div_of_nonneg_right hrank hz.le))
            (by positivity)
    _ = 2 / ((p : ℝ) * z.im) := by field_simp [hp_pos.ne', hz.ne']

/-- Uniform pointwise bound `‖weightedTraceOfCols B Aℂ z cols‖ ≤ (p / n) * (C / z.im)`. -/
theorem norm_weightedTraceOfCols_le {p n : ℕ} (B Aℂ : Matrix (Fin p) (Fin p) ℂ) {z : ℂ}
    (hz : 0 < z.im) {C : ℝ} (hC : 0 ≤ C)
    (hAℂ : ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) Aℂ‖ ≤ C)
    (cols : Fin n → Fin p → ℝ) :
    ‖weightedTraceOfCols B Aℂ z cols‖ ≤ ((p : ℝ) / (n : ℝ)) * (C / z.im) := by
  by_cases hn : n = 0
  · subst hn; rw [weightedTraceOfCols_def]; simp
  have hS := (posSemidef_anisoColSum B n cols).isHermitian
  rw [weightedTraceOfCols_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hop : ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ))
      (Aℂ * (anisoColSum B n cols - z • 1)⁻¹)‖ ≤ C / z.im := by
    rw [div_eq_mul_inv]
    exact (norm_toEuclideanCLM_mul_le _ _).trans <|
      mul_le_mul hAℂ (norm_toEuclideanCLM_inv_sub_smul_one_le hS hz) (norm_nonneg _) hC
  calc
    (n : ℝ)⁻¹ * ‖(Aℂ * (anisoColSum B n cols - z • 1)⁻¹).trace‖
        ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (C / z.im)) :=
          mul_le_mul_of_nonneg_left
            ((norm_trace_le_card_mul_toEuclideanCLM _).trans
              (mul_le_mul_of_nonneg_left hop (Nat.cast_nonneg p)))
            (by positivity)
    _ = ((p : ℝ) / (n : ℝ)) * (C / z.im) := by ring

private lemma norm_weightedTraceOfCols_sub_le {p n : ℕ} (B Aℂ : Matrix (Fin p) (Fin p) ℂ) {z : ℂ}
    (hz : 0 < z.im) {C : ℝ}
    (hAℂ : ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) Aℂ‖ ≤ C)
    {cols cols' : Fin n → Fin p → ℝ} {j : Fin n}
    (hagree : ∀ l, l ≠ j → cols l = cols' l) :
    ‖weightedTraceOfCols B Aℂ z cols - weightedTraceOfCols B Aℂ z cols'‖ ≤
      2 * C / ((n : ℝ) * z.im) := by
  by_cases hn : n = 0
  · subst hn; rw [weightedTraceOfCols_def, weightedTraceOfCols_def]; simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hS₁ := (posSemidef_anisoColSum B n cols).isHermitian
  have hS₂ := (posSemidef_anisoColSum B n cols').isHermitian
  rw [weightedTraceOfCols_def, weightedTraceOfCols_def, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have htr := norm_trace_mul_inv_sub_smul_one_sub_le Aℂ hS₁ hS₂ hz.ne'
  rw [abs_of_pos hz] at htr
  have hrank : ((anisoColSum B n cols - anisoColSum B n cols').rank : ℝ) ≤ 2 := by
    simpa using Nat.cast_le (α := ℝ).mpr (rank_anisoColSum_sub_le_two B n hagree)
  calc
    (n : ℝ)⁻¹ * ‖(Aℂ * (anisoColSum B n cols - z • 1)⁻¹).trace -
          (Aℂ * (anisoColSum B n cols' - z • 1)⁻¹).trace‖
        ≤ (n : ℝ)⁻¹ * (2 * (C / z.im)) :=
          mul_le_mul_of_nonneg_left
            (htr.trans (mul_le_mul hrank (div_le_div_of_nonneg_right hAℂ hz.le)
              (div_nonneg (norm_nonneg _) hz.le) zero_le_two))
            (by positivity)
    _ = 2 * C / ((n : ℝ) * z.im) := by field_simp [hn_pos.ne', hz.ne']

private lemma integral_norm_sub_mean_sq_eq_var_re_add_var_im {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℂ} (hf : MemLp f 2 P) :
    ∫ ω, ‖f ω - ∫ ω', f ω' ∂P‖ ^ 2 ∂P =
      Var[fun ω ↦ (f ω).re; P] + Var[fun ω ↦ (f ω).im; P] := by
  have hint : Integrable f P := hf.integrable one_le_two
  have hre_int : (∫ ω', f ω' ∂P).re = ∫ ω', (f ω').re ∂P := by
    simpa using (Complex.reCLM.integral_comp_comm hint).symm
  have him_int : (∫ ω', f ω' ∂P).im = ∫ ω', (f ω').im ∂P := by
    simpa using (Complex.imCLM.integral_comp_comm hint).symm
  have hre_mem : MemLp (fun ω ↦ (f ω).re) 2 P := Complex.reCLM.comp_memLp' hf
  have him_mem : MemLp (fun ω ↦ (f ω).im) 2 P := Complex.imCLM.comp_memLp' hf
  have hre_sq : Integrable (fun ω ↦ ((f ω).re - ∫ ω', (f ω').re ∂P) ^ 2) P := by
    have hsub := hre_mem.sub (memLp_const (∫ ω', (f ω').re ∂P))
    simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).1 hsub
  have him_sq : Integrable (fun ω ↦ ((f ω).im - ∫ ω', (f ω').im ∂P) ^ 2) P := by
    have hsub := him_mem.sub (memLp_const (∫ ω', (f ω').im ∂P))
    simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).1 hsub
  rw [variance_eq_integral hre_mem.aestronglyMeasurable.aemeasurable,
    variance_eq_integral him_mem.aestronglyMeasurable.aemeasurable, ← integral_add hre_sq him_sq]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    hre_int, him_int, sq, sq]

/-- Finite-sample McDiarmid exponential tail bound for the empirical Stieltjes transform
`stieltjesOfCols` of a standardized fourth-moment matrix: changing one column shifts the normalized
resolvent trace by at most `2 / (p * z.im)`, yielding the tail bound
`4 * exp (-(p ^ 2 * z.im ^ 2 * ε ^ 2) / (4 * n))`. -/
theorem measureReal_norm_stieltjesOfCols_sub_mean_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ} (hp : 0 < p) (hn : 0 < n)
    (B : Matrix (Fin p) (Fin p) ℂ) {Z : Ω → Matrix (Fin p) (Fin n) ℝ} {M₄ : ℝ}
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) {z : ℂ} (hz : 0 < z.im) {ε : ℝ} (hε : 0 ≤ ε) :
    let m : Ω → ℂ := fun ω ↦ stieltjesOfCols B z (fun j i ↦ Z ω i j)
    P.real {ω | ε ≤ ‖m ω - ∫ ω', m ω' ∂P‖} ≤
      4 * Real.exp (-(p : ℝ) ^ 2 * z.im ^ 2 * ε ^ 2 / (4 * (n : ℝ))) := by
  intro m
  have hcol := iIndepFun_columns hZ
  have hcol_meas : ∀ j : Fin n, AEMeasurable (fun ω (i : Fin p) ↦ Z ω i j) P :=
    fun j ↦ aemeasurable_pi_iff.2 fun i ↦ hZ.aemeasurable_entry i j
  have hm_meas : AEStronglyMeasurable m P :=
    ((measurable_stieltjesOfCols B z).comp_aemeasurable (aemeasurable_cols hZ)).aestronglyMeasurable
  have hm_int : Integrable m P :=
    (integrable_const z.im⁻¹).mono' hm_meas (.of_forall fun ω ↦ norm_stieltjesOfCols_le B hz _)
  have hre_int : (∫ ω', m ω' ∂P).re = ∫ ω', (m ω').re ∂P := by
    simpa using (Complex.reCLM.integral_comp_comm hm_int).symm
  have him_int : (∫ ω', m ω' ∂P).im = ∫ ω', (m ω').im ∂P := by
    simpa using (Complex.imCLM.integral_comp_comm hm_int).symm
  let δ : ℝ := ε / Real.sqrt 2
  have hδ : 0 ≤ δ := div_nonneg hε (Real.sqrt_nonneg 2)
  have hincl : {ω | ε ≤ ‖m ω - ∫ ω', m ω' ∂P‖} ⊆
      {ω | δ ≤ |(m ω).re - ∫ ω', (m ω').re ∂P|} ∪
        {ω | δ ≤ |(m ω).im - ∫ ω', (m ω').im ∂P|} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    by_contra! hlt
    have hsq (x : ℝ) (hx : |x| < δ) : x ^ 2 < δ ^ 2 := by
      rw [← sq_abs]; exact sq_lt_sq.2 (by rwa [abs_abs, abs_of_nonneg hδ])
    have hδ_sq : δ ^ 2 + δ ^ 2 = ε ^ 2 := by
      dsimp only [δ]; rw [div_pow, Real.sq_sqrt (by positivity)]; ring
    have hnorm_sq : ‖m ω - ∫ ω', m ω' ∂P‖ ^ 2 =
        ((m ω).re - ∫ ω', (m ω').re ∂P) ^ 2 + ((m ω).im - ∫ ω', (m ω').im ∂P) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        hre_int, him_int, sq, sq]
    linarith [hsq _ hlt.1, hsq _ hlt.2, sq_le_sq' (by linarith) hω]
  let c : Fin n → NNReal := fun _ ↦ (2 / ((p : ℝ) * z.im)).toNNReal
  have hc_coe (j : Fin n) : (c j : ℝ) = 2 / ((p : ℝ) * z.im) :=
    Real.coe_toNNReal _ (by positivity)
  have hre_bd : ∀ (j : Fin n) (x x' : Fin n → Fin p → ℝ), (∀ l, l ≠ j → x l = x' l) →
      |(stieltjesOfCols B z x).re - (stieltjesOfCols B z x').re| ≤ c j := fun j x x' h ↦ by
    rw [← Complex.sub_re, hc_coe j]
    exact (Complex.abs_re_le_norm _).trans (norm_stieltjesOfCols_sub_le B hz h)
  have him_bd : ∀ (j : Fin n) (x x' : Fin n → Fin p → ℝ), (∀ l, l ≠ j → x l = x' l) →
      |(stieltjesOfCols B z x).im - (stieltjesOfCols B z x').im| ≤ c j := fun j x x' h ↦ by
    rw [← Complex.sub_im, hc_coe j]
    exact (Complex.abs_im_le_norm _).trans (norm_stieltjesOfCols_sub_le B hz h)
  have hre := hcol.measureReal_abs_sub_integral_ge_le_of_bounded_differences hcol_meas
    (Complex.re ∘ stieltjesOfCols B z)
    (Complex.continuous_re.measurable.comp (measurable_stieltjesOfCols B z)) c hre_bd hδ
  have him := hcol.measureReal_abs_sub_integral_ge_le_of_bounded_differences hcol_meas
    (Complex.im ∘ stieltjesOfCols B z)
    (Complex.continuous_im.measurable.comp (measurable_stieltjesOfCols B z)) c him_bd hδ
  have hexp : -2 * δ ^ 2 / (∑ j : Fin n, (c j : ℝ) ^ 2) =
      -(p : ℝ) ^ 2 * z.im ^ 2 * ε ^ 2 / (4 * (n : ℝ)) := by
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [hc_coe, δ]
    rw [div_pow, Real.sq_sqrt (by positivity), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hp0, hn0, hz.ne']
    ring
  rw [hexp] at hre him
  change P.real {ω | δ ≤ |(m ω).re - ∫ ω', (m ω').re ∂P|} ≤ _ at hre
  change P.real {ω | δ ≤ |(m ω).im - ∫ ω', (m ω').im ∂P|} ≤ _ at him
  exact ((measureReal_mono hincl).trans (measureReal_union_le _ _)).trans (by linarith)

/-- Finite-sample McDiarmid exponential tail bound for the empirical resolvent transform of
`Matrix.anisotropicSampleCovariance A (Z ω)`. -/
theorem measureReal_norm_resolventTransform_anisotropicSampleCovariance_sub_mean_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ} [Nonempty (Fin p)] (hn : 0 < n)
    (A : Matrix (Fin p) (Fin p) ℝ) {Z : Ω → Matrix (Fin p) (Fin n) ℝ} {M₄ : ℝ}
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) {z : ℂ} (hz : 0 < z.im) {ε : ℝ} (hε : 0 ≤ ε) :
    let m : Ω → ℂ := fun ω ↦
      resolventTransform ((Matrix.anisotropicSampleCovariance A (Z ω)).spectralMeasure
        (Matrix.isHermitian_anisotropicSampleCovariance A (Z ω)) : Measure ℝ) z
    P.real {ω | ε ≤ ‖m ω - ∫ ω', m ω' ∂P‖} ≤
      4 * Real.exp (-(p : ℝ) ^ 2 * z.im ^ 2 * ε ^ 2 / (4 * (n : ℝ))) := by
  intro m
  have hm : m = fun ω ↦ stieltjesOfCols ((CFC.sqrt A).map Complex.ofReal) z (fun j i ↦ Z ω i j) :=
    funext fun ω ↦ resolventTransform_anisotropicSampleCovariance_eq_stieltjesOfCols A (Z ω) hz.ne'
  rw [hm]
  exact measureReal_norm_stieltjesOfCols_sub_mean_ge_le (Fin.pos_iff_nonempty.mpr ‹_›) hn
    ((CFC.sqrt A).map Complex.ofReal) hZ hz hε

/-- Efron–Stein / McDiarmid `L²` concentration bound for the weighted resolvent trace
`n⁻¹ tr (A_ℂ R)`. -/
theorem integral_norm_weightedTraceOfCols_sub_mean_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ} (hn : 0 < n)
    (B Aℂ : Matrix (Fin p) (Fin p) ℂ) {Z : Ω → Matrix (Fin p) (Fin n) ℝ} {M₄ C : ℝ}
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) {z : ℂ} (hz : 0 < z.im) (hC : 0 ≤ C)
    (hAℂ : ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) Aℂ‖ ≤ C) :
    let g : Ω → ℂ := fun ω ↦ weightedTraceOfCols B Aℂ z (fun j i ↦ Z ω i j)
    ∫ ω, ‖g ω - ∫ ω', g ω' ∂P‖ ^ 2 ∂P ≤ 2 * C ^ 2 / ((n : ℝ) * z.im ^ 2) := by
  intro g
  have hcol := iIndepFun_columns hZ
  have hcol_meas : ∀ j : Fin n, AEMeasurable (fun ω (i : Fin p) ↦ Z ω i j) P :=
    fun j ↦ aemeasurable_pi_iff.2 fun i ↦ hZ.aemeasurable_entry i j
  have hg_meas : AEStronglyMeasurable g P :=
    ((measurable_weightedTraceOfCols B Aℂ z).comp_aemeasurable
      (aemeasurable_cols hZ)).aestronglyMeasurable
  have hg_mem : MemLp g 2 P :=
    MemLp.of_bound hg_meas (((p : ℝ) / (n : ℝ)) * (C / z.im))
      (.of_forall fun ω ↦ norm_weightedTraceOfCols_le B Aℂ hz hC hAℂ _)
  let c : Fin n → ℝ := fun _ ↦ 2 * C / ((n : ℝ) * z.im)
  have hre_bd : ∀ (j : Fin n) (x x' : Fin n → Fin p → ℝ), (∀ l, l ≠ j → x l = x' l) →
      |(weightedTraceOfCols B Aℂ z x).re - (weightedTraceOfCols B Aℂ z x').re| ≤ c j :=
    fun j x x' h ↦ by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans (norm_weightedTraceOfCols_sub_le B Aℂ hz hAℂ h)
  have him_bd : ∀ (j : Fin n) (x x' : Fin n → Fin p → ℝ), (∀ l, l ≠ j → x l = x' l) →
      |(weightedTraceOfCols B Aℂ z x).im - (weightedTraceOfCols B Aℂ z x').im| ≤ c j :=
    fun j x x' h ↦ by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (norm_weightedTraceOfCols_sub_le B Aℂ hz hAℂ h)
  have hre := hcol.variance_le_of_bounded_differences hcol_meas
    (Complex.continuous_re.measurable.comp (measurable_weightedTraceOfCols B Aℂ z)) c hre_bd
  have him := hcol.variance_le_of_bounded_differences hcol_meas
    (Complex.continuous_im.measurable.comp (measurable_weightedTraceOfCols B Aℂ z)) c him_bd
  have hsum : ∑ j : Fin n, (c j / 2) ^ 2 = C ^ 2 / ((n : ℝ) * z.im ^ 2) := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    dsimp only [c]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn0, hz.ne']
  rw [integral_norm_sub_mean_sq_eq_var_re_add_var_im hg_mem]
  rw [hsum] at hre him
  change Var[fun ω ↦ (g ω).re; P] ≤ _ at hre
  change Var[fun ω ↦ (g ω).im; P] ≤ _ at him
  exact (add_le_add hre him).trans_eq (by ring)

/-- **Almost-sure Stieltjes fluctuation vanishing** for anisotropic sample covariance matrices
under a Marchenko–Pastur schedule with `∑_k (n k)⁻² < ∞`. -/
theorem ae_tendsto_resolventTransform_anisotropicSampleCovariance_sub_mean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hsum : Summable (fun k : ℕ ↦ ((n k : ℝ) ^ 2)⁻¹))
    (A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ)
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄)
    {z : ℂ} (hz : 0 < z.im) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦
        resolventTransform ((Matrix.anisotropicSampleCovariance (A k) (Z k ω)).spectralMeasure
            (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k ω)) : Measure ℝ) z -
          ∫ ω', resolventTransform
            ((Matrix.anisotropicSampleCovariance (A k) (Z k ω')).spectralMeasure
              (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k ω')) : Measure ℝ) z ∂P)
      atTop (𝓝 0) := by
  let m (k : ℕ) (ω : Ω) : ℂ :=
    stieltjesOfCols ((CFC.sqrt (A k)).map Complex.ofReal) z (fun j i ↦ Z k ω i j)
  have hm_eq (k : ℕ) (ω : Ω) :
      resolventTransform ((Matrix.anisotropicSampleCovariance (A k) (Z k ω)).spectralMeasure
          (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k ω)) : Measure ℝ) z =
        m k ω :=
    resolventTransform_anisotropicSampleCovariance_eq_stieltjesOfCols (A k) (Z k ω) hz.ne'
  simp_rw [hm_eq]
  let Δ (k : ℕ) (ω : Ω) : ℝ := ‖m k ω - ∫ ω', m k ω' ∂P‖
  have hbc (r : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, Δ k ω < (r + 1 : ℝ)⁻¹ := by
    let ε : ℝ := (r + 1 : ℝ)⁻¹
    have hε : 0 < ε := by positivity
    let α : ℝ := c ^ 2 * z.im ^ 2 * ε ^ 2 / 16
    have hα : 0 < α := by have := hS.aspectRatio_pos; positivity
    have hev_ratio : ∀ᶠ k in atTop, c / 2 ≤ (p k : ℝ) / (n k : ℝ) :=
      hS.tendsto_aspectRatio.eventually (Ici_mem_nhds (half_lt_self hS.aspectRatio_pos))
    have hsum_real : Summable (fun k ↦ P.real {ω | ε ≤ Δ k ω}) := by
      refine Summable.of_norm_bounded_eventually (g := fun k ↦ (8 / α ^ 2) * ((n k : ℝ) ^ 2)⁻¹)
        (hsum.mul_left _) ?_
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [hev_ratio] with k hk
      rw [Real.norm_of_nonneg measureReal_nonneg]
      have htail := measureReal_norm_stieltjesOfCols_sub_mean_ge_le
        (hS.featureDim_pos k) (hS.sampleSize_pos k) ((CFC.sqrt (A k)).map Complex.ofReal)
        (hZ k) hz hε.le
      have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hS.sampleSize_pos k)
      have hexp_ge : α * (n k : ℝ) ≤ (p k : ℝ) ^ 2 * z.im ^ 2 * ε ^ 2 / (4 * (n k : ℝ)) := by
        have hsq : (c / 2) ^ 2 ≤ ((p k : ℝ) / (n k : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by linarith [hS.aspectRatio_pos]) hk 2
        have h1 : (c / 2) ^ 2 * (n k : ℝ) ≤ (p k : ℝ) ^ 2 / (n k : ℝ) := by
          have := mul_le_mul_of_nonneg_right hsq hn_pos.le
          have h2 : ((p k : ℝ) / (n k : ℝ)) ^ 2 * (n k : ℝ) = (p k : ℝ) ^ 2 / (n k : ℝ) := by
            field_simp [hn_pos.ne']
          linarith
        have h3 : (c / 2) ^ 2 * (n k : ℝ) * (z.im ^ 2 * ε ^ 2 / 4) ≤
            ((p k : ℝ) ^ 2 / (n k : ℝ)) * (z.im ^ 2 * ε ^ 2 / 4) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        have hL : (c / 2) ^ 2 * (n k : ℝ) * (z.im ^ 2 * ε ^ 2 / 4) = α * (n k : ℝ) := by
          dsimp only [α]; ring
        have hR : ((p k : ℝ) ^ 2 / (n k : ℝ)) * (z.im ^ 2 * ε ^ 2 / 4) =
            (p k : ℝ) ^ 2 * z.im ^ 2 * ε ^ 2 / (4 * (n k : ℝ)) := by ring
        linarith
      calc
        P.real {ω | ε ≤ Δ k ω}
            ≤ 4 * Real.exp (-(p k : ℝ) ^ 2 * z.im ^ 2 * ε ^ 2 / (4 * (n k : ℝ))) := htail
        _ ≤ 4 * Real.exp (-(α * (n k : ℝ))) := by
              gcongr
              rw [show -(p k : ℝ) ^ 2 * z.im ^ 2 * ε ^ 2 / (4 * (n k : ℝ)) =
                -((p k : ℝ) ^ 2 * z.im ^ 2 * ε ^ 2 / (4 * (n k : ℝ))) by ring]
              linarith
        _ ≤ 4 * (2 / (α * (n k : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left (exp_neg_le_two_div_sq (mul_pos hα hn_pos)) (by norm_num)
        _ = (8 / α ^ 2) * ((n k : ℝ) ^ 2)⁻¹ := by field_simp [hα.ne', hn_pos.ne']; ring
    have htsum : (∑' k, P {ω | ε ≤ Δ k ω}) ≠ ∞ := by
      have heq : (fun k ↦ P {ω | ε ≤ Δ k ω}) = fun k ↦ ENNReal.ofReal (P.real {ω | ε ≤ Δ k ω}) :=
        funext fun k ↦ (ofReal_measureReal (s := {ω | ε ≤ Δ k ω})).symm
      rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_real]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem htsum] with _ hω using
      hω.mono fun _ hk ↦ lt_of_not_ge hk
  filter_upwards [ae_all_iff.2 hbc] with ω hω
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine Metric.tendsto_nhds.2 fun δ hδ ↦ ?_
  obtain ⟨r, hr⟩ := exists_nat_gt δ⁻¹
  have hr_lt : (r + 1 : ℝ)⁻¹ < δ := (inv_lt_comm₀ hδ (by positivity)).1 (hr.trans (by linarith))
  filter_upwards [hω r] with k hk
  simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _), Δ] using hk.trans hr_lt

end Concentration

end ProbabilityTheory
