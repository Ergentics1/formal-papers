module

public import PaperLib.Statistics.HighDimensional.SparseRegression
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.Probability.Distributions.Hypoexponential.Basic

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative
import TauCeti.Probability.Distributions.Hypoexponential.Transforms

/-!
# Hypoexponential Rate Matrices, Gelfand Operator-Norm Decay, and QBD Contraction

Real matrix $\ell^\infty$ and $\ell^1$ operator norms, Gelfand spectral radius decay, nonnegative
Neumann-series contraction, and the Sherman–Morrison rate matrix $\mathbf{R}(\lambda, \mu)$ and
drift resolvent $W(\lambda, \mu)$ of a $J$-phase hypoexponential single-server queue.

## Main declarations

* `Matrix.vecL1Norm`, `Matrix.linftyOpNorm`, `Matrix.l1OpNorm`, `Matrix.realSpectralRadius`,
  `Matrix.tendsto_linftyOpNorm_pow_one_div_realSpectralRadius`,
  `Matrix.tendsto_l1OpNorm_pow_one_div_realSpectralRadius`,
  `Matrix.exists_l1OpNorm_pow_le_of_realSpectralRadius_lt`,
  `Matrix.realSpectralRadius_lt_one_of_one_sub_mul_eq_one_of_nonneg`,
  `Matrix.hasSum_pow_of_one_sub_mul_eq_one_of_nonneg`.
* `ProbabilityTheory.hypoQueueUtilization`, `ProbabilityTheory.IsHypoQueueUnderloaded`,
  `ProbabilityTheory.hypoPhaseMatrix`, `ProbabilityTheory.hypoPhaseInv`,
  `ProbabilityTheory.hypoRetentionProb`, `ProbabilityTheory.hypoRateMatrix`,
  `ProbabilityTheory.hypoDriftResolvent`.
-/
@[expose] public section

section MatrixOperatorNormGelfand
open Filter Finset Topology
open scoped NNReal ENNReal Matrix.Norms.Operator

namespace Matrix

open PaperLib.Matrix

section VecAndOpNorms
variable {ι l m n : Type*} [Fintype ι] [Fintype l] [Fintype m] [Fintype n]

/-- Definitional evaluation of `Matrix.vecL1Norm`. -/
@[grind =] lemma vecL1Norm_apply (v : ι → ℝ) : vecL1Norm v = ∑ i : ι, |v i| :=
  vecL1Norm_def v

/-- For an entrywise nonnegative vector $v$, `Matrix.vecL1Norm` equals $\sum_i v_i$. -/
theorem vecL1Norm_eq_sum_of_nonneg {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    vecL1Norm v = ∑ i : ι, v i := by
  rw [vecL1Norm_def]; exact sum_congr rfl fun i _ ↦ abs_of_nonneg (hv i)

/-- On a nonempty finite index type, a strictly positive vector has positive `Matrix.vecL1Norm`. -/
theorem vecL1Norm_pos_of_pos [Nonempty ι] {v : ι → ℝ} (hv : ∀ i, 0 < v i) : 0 < vecL1Norm v := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; rw [vecL1Norm_def]
  exact lt_of_lt_of_le (abs_pos.mpr (hv i₀).ne')
    (single_le_sum (fun i _ ↦ abs_nonneg (v i)) (mem_univ i₀))

/-- `Matrix.vecL1Norm` agrees with the canonical $L^1$ norm on `PiLp 1`. -/
theorem vecL1Norm_eq_piLp_norm (v : ι → ℝ) : vecL1Norm v = ‖WithLp.toLp 1 v‖ := by
  rw [PiLp.norm_eq_of_L1, vecL1Norm_def]; simp only [Real.norm_eq_abs]

/-- Induced $\ell^\infty$ operator (maximum absolute row-sum) norm of a finite real matrix. -/
noncomputable def linftyOpNorm (M : Matrix m n ℝ) : ℝ :=
  @Norm.norm _ Matrix.linftyOpNormedAddCommGroup.toNorm M

/-- Row-sum supremum characterization of `Matrix.linftyOpNorm`. -/
lemma linftyOpNorm_def (M : Matrix m n ℝ) :
    M.linftyOpNorm = ↑(Finset.univ.sup fun i : m ↦ ∑ j : n, ‖M i j‖₊) := by
  exact Matrix.linfty_opNorm_def M

/-- Induced $\ell^1$ operator (maximum absolute column-sum) norm $\|M\|_1 = \|M^\top\|_\infty$. -/
noncomputable def l1OpNorm (M : Matrix m n ℝ) : ℝ := Mᵀ.linftyOpNorm

/-- Definitional equation for `Matrix.l1OpNorm`. -/
lemma l1OpNorm_def (M : Matrix m n ℝ) : M.l1OpNorm = Mᵀ.linftyOpNorm := rfl

/-- Column-sum supremum characterization of `Matrix.l1OpNorm`. -/
lemma l1OpNorm_eq_sup_sum (M : Matrix m n ℝ) :
    M.l1OpNorm = ↑(Finset.univ.sup fun j : n ↦ ∑ i : m, ‖M i j‖₊) := Mᵀ.linftyOpNorm_def

/-- Transposing a matrix converts `Matrix.linftyOpNorm` to `Matrix.l1OpNorm`. -/
@[simp, grind =] lemma linftyOpNorm_transpose (M : Matrix m n ℝ) : Mᵀ.linftyOpNorm = M.l1OpNorm :=
  rfl

/-- Transposing a matrix converts `Matrix.l1OpNorm` to `Matrix.linftyOpNorm`. -/
@[simp, grind =] lemma l1OpNorm_transpose (M : Matrix m n ℝ) : Mᵀ.l1OpNorm = M.linftyOpNorm := by
  rw [l1OpNorm_def, transpose_transpose]

/-- Nonnegativity of `Matrix.linftyOpNorm`. -/
@[simp] lemma linftyOpNorm_nonneg (M : Matrix m n ℝ) : 0 ≤ M.linftyOpNorm := by
  exact norm_nonneg M

/-- Nonnegativity of `Matrix.l1OpNorm`. -/
@[simp] lemma l1OpNorm_nonneg (M : Matrix m n ℝ) : 0 ≤ M.l1OpNorm := Mᵀ.linftyOpNorm_nonneg

private lemma abs_apply_le_l1OpNorm (M : Matrix m n ℝ) (i : m) (j : n) : |M i j| ≤ M.l1OpNorm := by
  exact (Real.norm_eq_abs (Mᵀ j i)).symm.trans_le (Matrix.norm_apply_le_linfty_opNorm Mᵀ j i)

private lemma sum_abs_col_le_l1OpNorm (M : Matrix m n ℝ) (j : n) :
    (∑ i : m, |M i j|) ≤ M.l1OpNorm := by
  rw [l1OpNorm_def, linftyOpNorm_def]; have hs : (∑ i : m, |M i j|) = ↑(∑ i : m, ‖Mᵀ j i‖₊) := by
    simp only [transpose_apply, NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs]
  rw [hs]
  exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun c : n ↦ ∑ i, ‖Mᵀ c i‖₊) (mem_univ j))

/-- Submultiplicativity $\|A B\|_\infty \le \|A\|_\infty \|B\|_\infty$ of `Matrix.linftyOpNorm`. -/
theorem linftyOpNorm_mul_le (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    (A * B).linftyOpNorm ≤ A.linftyOpNorm * B.linftyOpNorm := by
  exact Matrix.linfty_opNorm_mul A B

/-- Submultiplicativity $\|A B\|_1 \le \|A\|_1 \|B\|_1$ of `Matrix.l1OpNorm`. -/
theorem l1OpNorm_mul_le (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    (A * B).l1OpNorm ≤ A.l1OpNorm * B.l1OpNorm := by
  rw [l1OpNorm_def, transpose_mul, mul_comm]; exact Bᵀ.linftyOpNorm_mul_le Aᵀ

/-- Matrix-vector $\ell^1$ operator bound $\|M v\|_1 \le \|M\|_1 \|v\|_1$. -/
theorem vecL1Norm_mulVec_le (M : Matrix m n ℝ) (v : n → ℝ) :
    vecL1Norm (M *ᵥ v) ≤ M.l1OpNorm * vecL1Norm v := by
  calc vecL1Norm (M *ᵥ v)
      = ∑ i : m, |∑ j : n, M i j * v j| := by simp only [vecL1Norm_apply, mulVec, dotProduct]
    _ ≤ ∑ i : m, ∑ j : n, |M i j| * |v j| := sum_le_sum fun i _ ↦
        (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun j _ ↦ abs_mul (M i j) (v j))
    _ = ∑ j : n, (∑ i : m, |M i j|) * |v j| := by
        rw [sum_comm]; exact sum_congr rfl fun j _ ↦ (sum_mul univ _ (|v j|)).symm
    _ ≤ ∑ j : n, M.l1OpNorm * |v j| :=
        sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (M.sum_abs_col_le_l1OpNorm j) (abs_nonneg _)
    _ = M.l1OpNorm * vecL1Norm v := by rw [← mul_sum, vecL1Norm_def]
end VecAndOpNorms

section SpectralRadiusAndNeumann
variable {n : Type*} [Fintype n]

/-- Real-valued spectral radius $\mathrm{sp}(A) \ge 0$ of a finite real square matrix $A$. -/
noncomputable def realSpectralRadius (A : Matrix n n ℝ) : ℝ :=
  (spectralRadius ℂ (A.map Complex.ofRealHom : Matrix n n ℂ)).toReal

/-- Definitional equation for `Matrix.realSpectralRadius`. -/
lemma realSpectralRadius_def (A : Matrix n n ℝ) :
    A.realSpectralRadius = (spectralRadius ℂ (A.map Complex.ofRealHom : Matrix n n ℂ)).toReal := rfl

/-- Nonnegativity of `Matrix.realSpectralRadius`. -/
lemma realSpectralRadius_nonneg (A : Matrix n n ℝ) : 0 ≤ A.realSpectralRadius :=
  ENNReal.toReal_nonneg

/-- Coercing `Matrix.realSpectralRadius` to `ℝ≥0∞` recovers the complex `spectralRadius`. -/
theorem ofReal_realSpectralRadius_eq (A : Matrix n n ℝ) : ENNReal.ofReal A.realSpectralRadius =
      spectralRadius ℂ (A.map Complex.ofRealHom : Matrix n n ℂ) := by
  classical
  have hle : spectralRadius ℂ (A.map Complex.ofRealHom : Matrix n n ℂ) ≤
      ((‖(A.map Complex.ofRealHom : Matrix n n ℂ)‖₊ * ‖(1 : Matrix n n ℂ)‖₊ : ℝ≥0) : ℝ≥0∞) := by
    rw [spectralRadius_eq_of_unital]
    exact iSup₂_le fun z hz ↦ by exact_mod_cast spectrum.norm_le_norm_mul_of_mem hz
  exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.coe_ne_top hle)

/-- Transpose invariance $\mathrm{sp}(A^\top) = \mathrm{sp}(A)$ of `Matrix.realSpectralRadius`. -/
@[simp, grind =] theorem realSpectralRadius_transpose (A : Matrix n n ℝ) :
    Aᵀ.realSpectralRadius = A.realSpectralRadius := by
  rw [realSpectralRadius_def, realSpectralRadius_def]
  change (spectralRadius ℂ (A.map Complex.ofRealHom : Matrix n n ℂ)ᵀ).toReal = _
  rw [spectralRadius_transpose]

section Decidable
variable [DecidableEq n]

/-- **Gelfand's spectral radius formula** for `Matrix.linftyOpNorm`. -/
theorem tendsto_linftyOpNorm_pow_one_div_realSpectralRadius (A : Matrix n n ℝ) :
    Tendsto (fun k : ℕ ↦ ((A ^ k).linftyOpNorm) ^ (1 / (k : ℝ)))
      atTop (𝓝 A.realSpectralRadius) := by
  have hgelf := spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius
    (A.map Complex.ofRealHom : Matrix n n ℂ)
  rw [← A.ofReal_realSpectralRadius_eq] at hgelf
  have hreal := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hgelf
  rw [ENNReal.toReal_ofReal A.realSpectralRadius_nonneg] at hreal; refine hreal.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k _
  have hmap : (A.map Complex.ofRealHom : Matrix n n ℂ) ^ k = (A ^ k).map Complex.ofRealHom :=
    ((RingHom.mapMatrix (m := n) Complex.ofRealHom).map_pow A k).symm
  have hnn : ((‖((A ^ k).map Complex.ofRealHom : Matrix n n ℂ)‖₊ : ℝ≥0) : ℝ) =
      (A ^ k).linftyOpNorm := by
    rw [Matrix.linfty_opNNNorm_def, linftyOpNorm_def]
    simp only [map_apply, Complex.ofRealHom_eq_coe, Complex.nnNorm_real]
  dsimp only [Function.comp_apply]; rw [hmap, ← ENNReal.toReal_rpow, ENNReal.coe_toReal, hnn]

/-- **Gelfand's spectral radius formula** for `Matrix.l1OpNorm`. -/
theorem tendsto_l1OpNorm_pow_one_div_realSpectralRadius (A : Matrix n n ℝ) :
    Tendsto (fun k : ℕ ↦ ((A ^ k).l1OpNorm) ^ (1 / (k : ℝ))) atTop (𝓝 A.realSpectralRadius) := by
  have h := tendsto_linftyOpNorm_pow_one_div_realSpectralRadius Aᵀ
  rw [A.realSpectralRadius_transpose] at h
  exact h.congr fun k ↦ by rw [← Matrix.transpose_pow, Matrix.linftyOpNorm_transpose]

/-- For every $p > \mathrm{sp}(A)$, there exists $N \ge 1$ with $\|A^k\|_1 \le p^k$ ($k \ge N$). -/
theorem exists_l1OpNorm_pow_le_of_realSpectralRadius_lt (A : Matrix n n ℝ) {p : ℝ}
    (hp : A.realSpectralRadius < p) : ∃ N : ℕ, 1 ≤ N ∧ ∀ k ≥ N, (A ^ k).l1OpNorm ≤ p ^ k := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp <|
    (tendsto_l1OpNorm_pow_one_div_realSpectralRadius A).eventually (gt_mem_nhds hp)
  refine ⟨max N₀ 1, le_max_right N₀ 1, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr ((le_max_right N₀ 1).trans hk)
  have hnn : 0 ≤ (A ^ k).l1OpNorm := (A ^ k).l1OpNorm_nonneg
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn _)
    (hN₀ k ((le_max_left N₀ 1).trans hk)).le hk_pos.le
  rwa [← Real.rpow_mul hnn, one_div_mul_cancel hk_pos.ne', Real.rpow_one,
    Real.rpow_natCast] at hrpow

/-- **Nonnegative Resolvent Spectral Contraction**: if $A, U \ge 0$ and $(1 - A) U = 1$, then
$\mathrm{sp}(A) < 1$. -/
theorem realSpectralRadius_lt_one_of_one_sub_mul_eq_one_of_nonneg {A U : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAU : (1 - A) * U = 1) (hU : ∀ i j, 0 ≤ U i j) :
    A.realSpectralRadius < 1 := by
  rcases isEmpty_or_nonempty n with _ | _
  · rw [realSpectralRadius_def, spectrum.SpectralRadius.of_subsingleton, ENNReal.toReal_zero]
    exact zero_lt_one
  · obtain ⟨r, hr0, hρ, v, hv0, hv_ne, hAv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA
    have hr_eq : A.realSpectralRadius = r := by
      rw [realSpectralRadius_def]; change (spectralRadius ℂ (A.map Complex.ofReal)).toReal = r
      rw [hρ, ENNReal.toReal_ofReal hr0]
    rw [hr_eq]; have hv_eq : v = (1 - r) • (U *ᵥ v) := by
      calc v = (U * (1 - A)) *ᵥ v := by rw [mul_eq_one_comm.mp hAU, one_mulVec]
        _ = U *ᵥ ((1 - r) • v) := by
            rw [← mulVec_mulVec, sub_mulVec, one_mulVec, hAv, sub_smul, one_smul]
        _ = (1 - r) • (U *ᵥ v) := mulVec_smul U (1 - r) v
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne; have hvi₀ : 0 < v i₀ := (hv0 i₀).lt_of_ne' hi₀
    have hUv_nn : 0 ≤ (U *ᵥ v) i₀ := sum_nonneg fun j _ ↦ mul_nonneg (hU i₀ j) (hv0 j)
    have hi₀_eq : v i₀ = (1 - r) * (U *ᵥ v) i₀ := by
      simpa only [Pi.smul_apply, smul_eq_mul] using congr_fun hv_eq i₀
    by_contra hge; push Not at hge
    linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hge) hUv_nn]

/-- **Matrix Neumann Series**: if $\mathrm{sp}(A) < 1$ and $(1 - A) U = 1$, then $\sum_{k=0}^\infty
A^k = U$. -/
theorem hasSum_pow_of_realSpectralRadius_lt_one {A U : Matrix n n ℝ}
    (hr : A.realSpectralRadius < 1) (hAU : (1 - A) * U = 1) : HasSum (fun k : ℕ ↦ A ^ k) U := by
  let p : ℝ := (1 + A.realSpectralRadius) / 2
  have hp0 : 0 ≤ p := by dsimp only [p]; linarith [A.realSpectralRadius_nonneg]
  have hp1 : p < 1 := by dsimp only [p]; linarith
  obtain ⟨N₀, _, hN₀⟩ := A.exists_l1OpNorm_pow_le_of_realSpectralRadius_lt
    (p := p) (by dsimp only [p]; linarith)
  have htel : ∀ N : ℕ, (1 - A) * ∑ k ∈ range N, A ^ k = 1 - A ^ N := fun N ↦ by
    induction N with
    | zero => simp only [range_zero, sum_empty, mul_zero, pow_zero, sub_self]
    | succ N ih => rw [sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']; abel
  have hpart : ∀ N : ℕ, ∑ k ∈ range N, A ^ k = U - U * A ^ N := fun N ↦ by
    calc ∑ k ∈ range N, A ^ k = (U * (1 - A)) * ∑ k ∈ range N, A ^ k := by
            rw [mul_eq_one_comm.mp hAU, one_mul]
      _ = U * (1 - A ^ N) := by rw [Matrix.mul_assoc, htel N]
      _ = U - U * A ^ N := by rw [mul_sub, mul_one]
  have hpow0 : ∀ i j : n, Tendsto (fun k : ℕ ↦ (A ^ k) i j) atTop (𝓝 0) := fun i j ↦ by
    refine squeeze_zero_norm' ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one hp0 hp1)
    filter_upwards [eventually_ge_atTop N₀] with k hk
    rw [Real.norm_eq_abs]; exact ((A ^ k).abs_apply_le_l1OpNorm i j).trans (hN₀ k hk)
  refine Pi.hasSum.mpr fun i ↦ Pi.hasSum.mpr fun j ↦ ?_
  have hsum_ij : Summable (fun k : ℕ ↦ (A ^ k) i j) := by
    refine Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one hp0 hp1) ?_
    filter_upwards [eventually_ge_atTop N₀] with k hk
    rw [Real.norm_eq_abs]; exact ((A ^ k).abs_apply_le_l1OpNorm i j).trans (hN₀ k hk)
  rw [hsum_ij.hasSum_iff_tendsto_nat]
  have hUAN : Tendsto (fun N : ℕ ↦ (U * A ^ N) i j) atTop (𝓝 0) := by
    simp only [Matrix.mul_apply]; exact Finset.cons_induction tendsto_const_nhds (fun m s _ ih ↦ by
      simp only [sum_cons]
      simpa only [mul_zero, add_zero] using ((hpow0 m j).const_mul _).add ih) univ
  refine (show Tendsto (fun N ↦ U i j - (U * A ^ N) i j) atTop (𝓝 (U i j)) by
    simpa only [sub_zero] using tendsto_const_nhds.sub hUAN).congr fun N ↦ ?_
  simpa only [Matrix.sub_apply, Matrix.sum_apply] using (congr_fun (congr_fun (hpart N) i) j).symm

/-- **Nonnegative Matrix Neumann Series**: if $A, U \ge 0$ and $(1 - A) U = 1$, then
$\sum_{k=0}^\infty A^k = U$. -/
theorem hasSum_pow_of_one_sub_mul_eq_one_of_nonneg {A U : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAU : (1 - A) * U = 1) (hU : ∀ i j, 0 ≤ U i j) :
    HasSum (fun k : ℕ ↦ A ^ k) U :=
  hasSum_pow_of_realSpectralRadius_lt_one
    (realSpectralRadius_lt_one_of_one_sub_mul_eq_one_of_nonneg hA hAU hU) hAU
end Decidable
end SpectralRadiusAndNeumann
end Matrix
end MatrixOperatorNormGelfand

section HypoexponentialRateMatrix
open Finset Matrix MeasureTheory

namespace ProbabilityTheory
private lemma sum_erase_eq_single {α : Type*} [Fintype α] [DecidableEq α] {a b : α} (hab : b ≠ a)
    (f : α → ℝ) (h : ∀ c, c ≠ a → c ≠ b → f c = 0) : ∑ x ∈ univ.erase a, f x = f b :=
  sum_eq_single b (fun c hc hcb ↦ h c (ne_of_mem_erase hc) hcb)
    fun ha ↦ (ha (mem_erase.mpr ⟨hab, mem_univ b⟩)).elim

section GeneralPhases
variable {J : ℕ}

/-- Traffic utilization $\rho(\lambda, \mu) = \lambda \sum_{j : \mathrm{Fin}\,J} \mu_j^{-1}$. -/
noncomputable def hypoQueueUtilization (lam : ℝ) (μ : Fin J → ℝ) : ℝ := lam * ∑ j : Fin J, (μ j)⁻¹

/-- Definitional evaluation of `ProbabilityTheory.hypoQueueUtilization`. -/
@[simp, grind =] lemma hypoQueueUtilization_apply (lam : ℝ) (μ : Fin J → ℝ) :
    hypoQueueUtilization lam μ = lam * ∑ j : Fin J, (μ j)⁻¹ := rfl

/-- For $\mu_j > 0$, `ProbabilityTheory.hypoQueueUtilization` equals $\lambda$ times the mean of
`TauCeti.Probability.hypoexponentialMeasure`. -/
theorem hypoQueueUtilization_eq_mul_integral (lam : ℝ) {μ : Fin J → ℝ} (hμ : ∀ j, 0 < μ j) :
    hypoQueueUtilization lam μ = lam * ∫ x, x ∂(TauCeti.Probability.hypoexponentialMeasure μ) := by
  rw [TauCeti.Probability.integral_id_hypoexponentialMeasure hμ, hypoQueueUtilization_apply]

/-- Stability condition $\lambda > 0$, $\forall j,\, \mu_j > 0$, and $\rho(\lambda, \mu) < 1$. -/
def IsHypoQueueUnderloaded (lam : ℝ) (μ : Fin J → ℝ) : Prop :=
  0 < lam ∧ (∀ j : Fin J, 0 < μ j) ∧ hypoQueueUtilization lam μ < 1

/-- Definitional characterization of `ProbabilityTheory.IsHypoQueueUnderloaded`. -/
@[simp, grind =] lemma isHypoQueueUnderloaded_iff {lam : ℝ} {μ : Fin J → ℝ} :
    IsHypoQueueUnderloaded lam μ ↔
      0 < lam ∧ (∀ j : Fin J, 0 < μ j) ∧ hypoQueueUtilization lam μ < 1 := Iff.rfl

/-- Strict positivity of the arrival rate $\lambda$ under `IsHypoQueueUnderloaded`. -/
lemma IsHypoQueueUnderloaded.lam_pos {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) : 0 < lam := h.1

/-- Strict positivity of each phase service rate $\mu_j$ under `IsHypoQueueUnderloaded`. -/
lemma IsHypoQueueUnderloaded.mu_pos {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) (j : Fin J) : 0 < μ j := h.2.1 j

/-- Traffic utilization bound $\rho(\lambda, \mu) < 1$ under `IsHypoQueueUnderloaded`. -/
lemma IsHypoQueueUnderloaded.utilization_lt_one {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) : hypoQueueUtilization lam μ < 1 := h.2.2

/-- Strict positivity of traffic utilization $\rho(\lambda, \mu) > 0$ for $J \ne 0$ under
`IsHypoQueueUnderloaded`. -/
lemma IsHypoQueueUnderloaded.utilization_pos [NeZero J] {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) : 0 < hypoQueueUtilization lam μ :=
  mul_pos h.lam_pos (sum_pos (fun j _ ↦ inv_pos.mpr (h.mu_pos j)) univ_nonempty)

/-- Strict positivity of the slack $1 - \rho(\lambda, \mu) > 0$ under `IsHypoQueueUnderloaded`. -/
lemma IsHypoQueueUnderloaded.one_sub_utilization_pos {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) : 0 < 1 - hypoQueueUtilization lam μ :=
  sub_pos.mpr h.utilization_lt_one

/-- Lower-bidiagonal phase matrix $B(\lambda, \mu)$ with diagonal $\lambda + \mu_j$ and subdiagonal
$-\mu_i$ at $i + 1 = j$. -/
def hypoPhaseMatrix (lam : ℝ) (μ : Fin J → ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun j i ↦ if i = j then lam + μ j else if i.val + 1 = j.val then -μ i else 0

/-- Definitional equation for `ProbabilityTheory.hypoPhaseMatrix`. -/
lemma hypoPhaseMatrix_def (lam : ℝ) (μ : Fin J → ℝ) : hypoPhaseMatrix lam μ =
    Matrix.of fun j i ↦ if i = j then lam + μ j else if i.val + 1 = j.val then -μ i else 0 := rfl

/-- Entrywise evaluation of `ProbabilityTheory.hypoPhaseMatrix`. -/
@[simp, grind =] lemma hypoPhaseMatrix_apply (lam : ℝ) (μ : Fin J → ℝ) (j i : Fin J) :
    hypoPhaseMatrix lam μ j i =
      if i = j then lam + μ j else if i.val + 1 = j.val then -μ i else 0 := rfl

/-- Explicit lower-triangular inverse candidate $B^{-1}(\lambda, \mu)$ of `hypoPhaseMatrix`. -/
noncomputable def hypoPhaseInv (lam : ℝ) (μ : Fin J → ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun j i ↦ if i ≤ j then (μ j)⁻¹ * ∏ k ∈ Icc i j, (μ k / (lam + μ k)) else 0

/-- Definitional equation for `ProbabilityTheory.hypoPhaseInv`. -/
lemma hypoPhaseInv_def (lam : ℝ) (μ : Fin J → ℝ) : hypoPhaseInv lam μ =
    Matrix.of fun j i ↦ if i ≤ j then (μ j)⁻¹ * ∏ k ∈ Icc i j, (μ k / (lam + μ k)) else 0 := rfl

/-- Entrywise evaluation of `ProbabilityTheory.hypoPhaseInv`. -/
@[simp, grind =] lemma hypoPhaseInv_apply (lam : ℝ) (μ : Fin J → ℝ) (j i : Fin J) :
    hypoPhaseInv lam μ j i =
      if i ≤ j then (μ j)⁻¹ * ∏ k ∈ Icc i j, (μ k / (lam + μ k)) else 0 := rfl

/-- Full-service retention probability $\alpha(\lambda, \mu)$ of completing all $J$ phases. -/
noncomputable def hypoRetentionProb (lam : ℝ) (μ : Fin J → ℝ) : ℝ :=
  ∏ k : Fin J, (μ k / (lam + μ k))

/-- Definitional evaluation of `ProbabilityTheory.hypoRetentionProb`. -/
@[simp, grind =] lemma hypoRetentionProb_apply (lam : ℝ) (μ : Fin J → ℝ) :
    hypoRetentionProb lam μ = ∏ k : Fin J, (μ k / (lam + μ k)) := rfl

/-- Sherman–Morrison drift resolvent $W(\lambda, \mu) = (B(0, \mu) - \lambda E_0)^{-1}$. -/
noncomputable def hypoDriftResolvent (lam : ℝ) (μ : Fin J → ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun j i ↦ (μ j)⁻¹ *
    ((if i ≤ j then 1 else 0) + lam / (1 - hypoQueueUtilization lam μ) * ∑ m ∈ Ici i, (μ m)⁻¹)

/-- Definitional equation for `ProbabilityTheory.hypoDriftResolvent`. -/
lemma hypoDriftResolvent_def (lam : ℝ) (μ : Fin J → ℝ) : hypoDriftResolvent lam μ =
    Matrix.of fun j i ↦ (μ j)⁻¹ * ((if i ≤ j then 1 else 0) +
      lam / (1 - hypoQueueUtilization lam μ) * ∑ m ∈ Ici i, (μ m)⁻¹) := rfl

/-- Entrywise evaluation of `ProbabilityTheory.hypoDriftResolvent`. -/
@[simp, grind =] lemma hypoDriftResolvent_apply (lam : ℝ) (μ : Fin J → ℝ) (j i : Fin J) :
    hypoDriftResolvent lam μ j i = (μ j)⁻¹ * ((if i ≤ j then 1 else 0) +
      lam / (1 - hypoQueueUtilization lam μ) * ∑ m ∈ Ici i, (μ m)⁻¹) := rfl

/-- Intra-level continuous-time QBD phase block $A_1 = -B(\lambda, \mu)^\top$. -/
def hypoQBDIntra (lam : ℝ) (μ : Fin J → ℝ) : Matrix (Fin J) (Fin J) ℝ := -(hypoPhaseMatrix lam μ)ᵀ

/-- Definitional equation for `ProbabilityTheory.hypoQBDIntra`. -/
lemma hypoQBDIntra_def (lam : ℝ) (μ : Fin J → ℝ) : hypoQBDIntra lam μ = -(hypoPhaseMatrix lam μ)ᵀ :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.hypoQBDIntra`. -/
@[simp, grind =] lemma hypoQBDIntra_apply (lam : ℝ) (μ : Fin J → ℝ) (j i : Fin J) :
    hypoQBDIntra lam μ j i = -hypoPhaseMatrix lam μ i j := rfl

/-- Coordinate action $(B(\lambda, \mu) v)_j = (\lambda + \mu_j) v_j - \mu_{j - 1} v_{j - 1}$ of
`ProbabilityTheory.hypoPhaseMatrix`. -/
lemma hypoPhaseMatrix_mulVec (lam : ℝ) (μ : Fin J → ℝ) (v : Fin J → ℝ) (j : Fin J) :
    (hypoPhaseMatrix lam μ *ᵥ v) j = (lam + μ j) * v j -
      if hj : 0 < j.val then μ ⟨j.val - 1, by omega⟩ * v ⟨j.val - 1, by omega⟩ else 0 := by
  rw [mulVec, dotProduct]; by_cases hj : 0 < j.val
  · let jp : Fin J := ⟨j.val - 1, by omega⟩
    have hne : jp ≠ j := fun h ↦ by have hv := congr_arg Fin.val h; dsimp only [jp] at hv; omega
    rw [dite_eq_left hj, ← add_sum_erase _ _ (mem_univ j),
      sum_erase_eq_single hne _ fun k hkj hkp ↦ by simp only [hypoPhaseMatrix_apply, hkj,
      ↓reduceIte, show k.val + 1 ≠ j.val from fun hs ↦ hkp (Fin.ext (by dsimp [jp]; omega)),
      zero_mul]]
    simp only [hypoPhaseMatrix_apply, ↓reduceIte, hne,
      show jp.val + 1 = j.val by dsimp [jp]; omega, neg_mul]; ring
  · rw [dite_eq_right hj, Fintype.sum_eq_single j fun k hk ↦ by
      simp only [hypoPhaseMatrix_apply, hk, ↓reduceIte, show k.val + 1 ≠ j.val by omega, zero_mul]]
    simp only [hypoPhaseMatrix_apply, ↓reduceIte, sub_zero]

/-- Right inverse identity $B(\lambda, \mu) B^{-1}(\lambda, \mu) = I_J$ for $\lambda \ge 0$ and
$\mu_j > 0$. -/
theorem hypoPhaseMatrix_mul_hypoPhaseInv {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 ≤ lam) (hμ : ∀ j, 0 < μ j) : hypoPhaseMatrix lam μ * hypoPhaseInv lam μ = 1 := by
  ext j i; rw [mul_apply', ← mulVec, hypoPhaseMatrix_mulVec]
  have hden : 0 < lam + μ j := by linarith [hμ j]
  by_cases hj : 0 < j.val
  · rw [dite_eq_left hj]
    rcases lt_trichotomy i j with hij | rfl | hij
    · have hIcc : Icc i j = insert j (Icc i ⟨j.val - 1, by omega⟩) := by
        ext k; simp only [mem_insert, mem_Icc, ← Fin.val_fin_le, Fin.ext_iff]; omega
      have hj_not : j ∉ Icc i ⟨j.val - 1, by omega⟩ := by
        simp only [mem_Icc, ← Fin.val_fin_le]; omega
      rw [hypoPhaseInv_apply, ite_eq_left hij.le, hypoPhaseInv_apply,
        ite_eq_left (Fin.le_def.mpr (Nat.le_sub_one_of_lt hij)), hIcc, prod_insert hj_not,
        one_apply_ne hij.ne']
      have := (hμ j).ne'; have := (hμ ⟨j.val - 1, by omega⟩).ne'; have := hden.ne'; field_simp; ring
    · rw [hypoPhaseInv_apply, ite_eq_left le_rfl, hypoPhaseInv_apply,
        ite_eq_right (by rw [Fin.le_def]; dsimp only; omega), Icc_self, prod_singleton,
        one_apply_eq]
      have := (hμ i).ne'; have := hden.ne'; field_simp; ring
    · rw [hypoPhaseInv_apply, ite_eq_right (not_le.mpr hij), hypoPhaseInv_apply,
        ite_eq_right (by rw [Fin.le_def]; dsimp only; have : j.val < i.val := hij; omega),
        one_apply_ne hij.ne]; ring
  · rw [dite_eq_right hj, sub_zero]
    by_cases hij : i = j
    · subst hij; rw [hypoPhaseInv_apply, ite_eq_left le_rfl, Icc_self, prod_singleton, one_apply_eq]
      have := (hμ i).ne'; have := hden.ne'; field_simp
    · rw [hypoPhaseInv_apply, ite_eq_right (by
        rw [Fin.le_def, show j.val = 0 by omega, Nat.le_zero]
        exact fun hi0 ↦ hij (Fin.ext (by omega))), one_apply_ne (Ne.symm hij), mul_zero]

/-- Entrywise nonnegativity of `ProbabilityTheory.hypoPhaseInv` for $\lambda \ge 0$ and
$\mu_j > 0$. -/
lemma hypoPhaseInv_nonneg {lam : ℝ} {μ : Fin J → ℝ} (hlam : 0 ≤ lam) (hμ : ∀ j, 0 < μ j)
    (j i : Fin J) : 0 ≤ hypoPhaseInv lam μ j i := by
  rw [hypoPhaseInv_apply]; split_ifs
  · exact mul_nonneg (inv_nonneg.mpr (hμ j).le)
      (prod_nonneg fun k _ ↦ div_nonneg (hμ k).le (by linarith [hμ k]))
  · exact le_rfl

/-- Strict positivity of lower-triangular entries ($i \le j$) of `ProbabilityTheory.hypoPhaseInv`
for $\lambda \ge 0$ and $\mu_j > 0$. -/
lemma hypoPhaseInv_pos_of_le {lam : ℝ} {μ : Fin J → ℝ} (hlam : 0 ≤ lam) (hμ : ∀ j, 0 < μ j)
    {j i : Fin J} (hij : i ≤ j) : 0 < hypoPhaseInv lam μ j i := by
  rw [hypoPhaseInv_apply, ite_eq_left hij]
  exact mul_pos (inv_pos.mpr (hμ j)) (prod_pos fun k _ ↦ div_pos (hμ k) (by linarith [hμ k]))

/-- Full-service retention probability $\alpha(\lambda, \mu) > 0$ for $\lambda \ge 0, \mu_j > 0$. -/
theorem hypoRetentionProb_pos {lam : ℝ} {μ : Fin J → ℝ} (hlam : 0 ≤ lam) (hμ : ∀ j, 0 < μ j) :
    0 < hypoRetentionProb lam μ := prod_pos fun k _ ↦ div_pos (hμ k) (by linarith [hμ k])

/-- Strict entrywise positivity $W(\lambda, \mu)_{j,i} > 0$ under stability. -/
theorem hypoDriftResolvent_pos {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) (j i : Fin J) : 0 < hypoDriftResolvent lam μ j i := by
  rw [hypoDriftResolvent_apply]; refine mul_pos (inv_pos.mpr (h.mu_pos j))
    (add_pos_of_nonneg_of_pos (by split_ifs <;> norm_num) ?_)
  exact mul_pos (div_pos h.lam_pos h.one_sub_utilization_pos)
    (lt_of_lt_of_le (inv_pos.mpr (h.mu_pos i))
      (single_le_sum (fun m _ ↦ inv_nonneg.mpr (h.mu_pos m).le) (mem_Ici.mpr le_rfl)))
end GeneralPhases

/-- Upward continuous-time QBD arrival block $A_0 = \lambda I_J$. -/
def hypoQBDUpward (J : ℕ) (lam : ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  lam • (1 : Matrix (Fin J) (Fin J) ℝ)

/-- Definitional equation for `ProbabilityTheory.hypoQBDUpward`. -/
lemma hypoQBDUpward_def (J : ℕ) (lam : ℝ) :
    hypoQBDUpward J lam = lam • (1 : Matrix (Fin J) (Fin J) ℝ) := rfl

/-- Entrywise evaluation of `ProbabilityTheory.hypoQBDUpward`. -/
@[simp, grind =] lemma hypoQBDUpward_apply (J : ℕ) (lam : ℝ) (j i : Fin J) :
    hypoQBDUpward J lam j i = if j = i then lam else 0 := by
  simp only [hypoQBDUpward_def, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]

/-- Rank-one matrix $E_0 = e_0 \mathbf{1}^\top$ supported on row $0$. -/
def hypoRankOneRowZero (J : ℕ) [NeZero J] : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun j _ ↦ if j = 0 then 1 else 0

/-- Definitional equation for `ProbabilityTheory.hypoRankOneRowZero`. -/
lemma hypoRankOneRowZero_def (J : ℕ) [NeZero J] :
    hypoRankOneRowZero J = Matrix.of fun j _ ↦ if j = 0 then 1 else 0 := rfl

/-- Entrywise evaluation of `ProbabilityTheory.hypoRankOneRowZero`. -/
@[simp, grind =] lemma hypoRankOneRowZero_apply (J : ℕ) [NeZero J] (j i : Fin J) :
    hypoRankOneRowZero J j i = if j = 0 then 1 else 0 := rfl

/-- Downward continuous-time QBD service-completion block $A_2 = \mu_{J-1} e_{J-1} e_0^\top$. -/
def hypoQBDDownward (J : ℕ) [NeZero J] (μ : Fin J → ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun i j ↦ if i.val + 1 = J ∧ j = 0 then μ i else 0

/-- Definitional equation for `ProbabilityTheory.hypoQBDDownward`. -/
lemma hypoQBDDownward_def (J : ℕ) [NeZero J] (μ : Fin J → ℝ) :
    hypoQBDDownward J μ = Matrix.of fun i j ↦ if i.val + 1 = J ∧ j = 0 then μ i else 0 := rfl

/-- Entrywise evaluation of `ProbabilityTheory.hypoQBDDownward`. -/
@[simp, grind =] lemma hypoQBDDownward_apply (J : ℕ) [NeZero J] (μ : Fin J → ℝ) (i j : Fin J) :
    hypoQBDDownward J μ i j = if i.val + 1 = J ∧ j = 0 then μ i else 0 := rfl

section NonemptyPhases
variable {J : ℕ} [NeZero J]

/-- Closed-form Sherman–Morrison rate matrix $\mathbf{R}(\lambda, \mu)$. -/
noncomputable def hypoRateMatrix (lam : ℝ) (μ : Fin J → ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun j i ↦ lam * (hypoPhaseInv lam μ j i +
    lam / hypoRetentionProb lam μ * hypoPhaseInv lam μ j 0 * ∑ m : Fin J, hypoPhaseInv lam μ m i)

/-- Definitional equation for `ProbabilityTheory.hypoRateMatrix`. -/
lemma hypoRateMatrix_def (lam : ℝ) (μ : Fin J → ℝ) : hypoRateMatrix lam μ =
    Matrix.of fun j i ↦ lam * (hypoPhaseInv lam μ j i +
      lam / hypoRetentionProb lam μ * hypoPhaseInv lam μ j 0 *
        ∑ m : Fin J, hypoPhaseInv lam μ m i) := rfl

/-- Entrywise evaluation of `ProbabilityTheory.hypoRateMatrix`. -/
@[simp, grind =] lemma hypoRateMatrix_apply (lam : ℝ) (μ : Fin J → ℝ) (j i : Fin J) :
    hypoRateMatrix lam μ j i = lam * (hypoPhaseInv lam μ j i +
      lam / hypoRetentionProb lam μ * hypoPhaseInv lam μ j 0 *
        ∑ m : Fin J, hypoPhaseInv lam μ m i) := rfl

/-- Telescoping survival identity $1 - \lambda \sum_j B^{-1}(\lambda, \mu)_{j,0} = \alpha(\lambda,
\mu)$ for $\lambda \ge 0$ and $\mu_j > 0$. -/
theorem one_sub_lam_mul_sum_hypoPhaseInv_zero {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 ≤ lam) (hμ : ∀ j, 0 < μ j) :
    1 - lam * ∑ j : Fin J, hypoPhaseInv lam μ j 0 = hypoRetentionProb lam μ := by
  let s (m : ℕ) := univ.filter fun j : Fin J ↦ j.val < m
  suffices h : ∀ m ≤ J, 1 - lam * ∑ j ∈ s m, hypoPhaseInv lam μ j 0 =
      ∏ k ∈ s m, (μ k / (lam + μ k)) by
    simpa only [s, filter_true_of_mem fun (j : Fin J) _ ↦ j.isLt, hypoRetentionProb_apply]
      using h J le_rfl
  intro m hm; induction m with
  | zero => simp only [s, not_lt_zero, filter_false, sum_empty, mul_zero, sub_zero, prod_empty]
  | succ m ih =>
    let jm : Fin J := ⟨m, hm⟩; have hs : s (m + 1) = insert jm (s m) := by
      ext k; simp only [s, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, jm]; omega
    have hnot : jm ∉ s m := by
      simp only [s, mem_filter, mem_univ, true_and, jm, lt_irrefl, not_false_eq_true]
    have hIcc : Icc (0 : Fin J) jm = insert jm (s m) := by
      ext k; simp only [s, mem_Icc, ← Fin.val_fin_le, zero_le, true_and, mem_insert, mem_filter,
        mem_univ, Fin.ext_iff, jm]; omega
    rw [hs, sum_insert hnot, prod_insert hnot, mul_add, show 1 - (lam * hypoPhaseInv lam μ jm 0 +
      lam * ∑ j ∈ s m, hypoPhaseInv lam μ j 0) = (1 - lam * ∑ j ∈ s m, hypoPhaseInv lam μ j 0) -
      lam * hypoPhaseInv lam μ jm 0 by ring, ih (Nat.le_of_succ_le hm), hypoPhaseInv_apply,
      ite_eq_left (Fin.zero_le jm), hIcc, prod_insert hnot]
    have hden : 0 < lam + μ jm := by linarith [hμ jm]
    have := hden.ne'; have := (hμ jm).ne'; field_simp; ring

private lemma shermanMorrison_hypoPhaseMatrix {lam₀ lam α : ℝ} {μ : Fin J → ℝ}
    (hlam₀ : 0 ≤ lam₀) (hμ : ∀ j, 0 < μ j)
    (hα_ne : α ≠ 0) (hα : 1 - lam * ∑ x : Fin J, hypoPhaseInv lam₀ μ x 0 = α) :
    (hypoPhaseMatrix lam₀ μ - lam • hypoRankOneRowZero J) * Matrix.of (fun j i ↦
      hypoPhaseInv lam₀ μ j i + lam / α * hypoPhaseInv lam₀ μ j 0 * ∑ m, hypoPhaseInv lam₀ μ m i) =
      1 := by
  let B := hypoPhaseMatrix lam₀ μ; let L := hypoPhaseInv lam₀ μ; let E := hypoRankOneRowZero J
  have hBL := hypoPhaseMatrix_mul_hypoPhaseInv hlam₀ hμ; ext j i; rw [Matrix.mul_apply]
  have hBu : ∑ k, B j k * L k 0 = (1 : Matrix (Fin J) (Fin J) ℝ) j 0 :=
    congr_fun (congr_fun hBL j) 0
  have hBLi : ∑ k, B j k * L k i = (1 : Matrix (Fin J) (Fin J) ℝ) j i :=
    congr_fun (congr_fun hBL j) i
  have hexp : ∀ k, (B - lam • E) j k * (L k i + lam / α * L k 0 * ∑ m, L m i) = B j k * L k i +
      (lam / α * ∑ m, L m i) * (B j k * L k 0) - lam * (E j k * L k i) -
      (lam * (lam / α) * ∑ m, L m i) * (E j k * L k 0) := fun k ↦ by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  dsimp only [of_apply]
  simp_rw [show (hypoPhaseMatrix lam₀ μ - lam • hypoRankOneRowZero J) = B - lam • E from rfl,
    show hypoPhaseInv lam₀ μ = L from rfl, hexp, sum_sub_distrib, sum_add_distrib, ← mul_sum, hBLi,
    hBu]
  by_cases hj : j = 0
  · subst hj; simp only [E, hypoRankOneRowZero_apply, ↓reduceIte, one_mul, one_apply_eq]
    have hc : lam / α * (1 - lam * ∑ x, L x 0) = lam := by rw [hα, div_mul_cancel₀ _ hα_ne]
    linear_combination (∑ m, L m i) * hc
  · simp only [E, hypoRankOneRowZero_apply, hj, ↓reduceIte, zero_mul, sum_const_zero, mul_zero,
      one_apply_ne hj, add_zero, sub_zero]

/-- Left Sherman–Morrison identity $(B(\lambda, \mu) - \lambda E_0) \mathbf{R}(\lambda, \mu) =
\lambda I_J$ for $\lambda > 0$ and $\mu_j > 0$. -/
theorem hypoPhaseMatrix_sub_mul_hypoRateMatrix {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 < lam) (hμ : ∀ j, 0 < μ j) :
    (hypoPhaseMatrix lam μ - lam • hypoRankOneRowZero J) * hypoRateMatrix lam μ =
      lam • (1 : Matrix (Fin J) (Fin J) ℝ) := by
  have hR : hypoRateMatrix lam μ = lam • Matrix.of (fun j i ↦ hypoPhaseInv lam μ j i +
      lam / hypoRetentionProb lam μ * hypoPhaseInv lam μ j 0 *
        ∑ m : Fin J, hypoPhaseInv lam μ m i) := by ext j i; rfl
  rw [hR, mul_smul_comm, shermanMorrison_hypoPhaseMatrix hlam.le hμ
    (hypoRetentionProb_pos hlam.le hμ).ne' (one_sub_lam_mul_sum_hypoPhaseInv_zero hlam.le hμ)]

/-- Right Sherman–Morrison identity $\mathbf{R}(\lambda, \mu) (B(\lambda, \mu) - \lambda E_0) =
\lambda I_J$ for $\lambda > 0$ and $\mu_j > 0$. -/
theorem hypoRateMatrix_mul_hypoPhaseMatrix_sub {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 < lam) (hμ : ∀ j, 0 < μ j) :
    hypoRateMatrix lam μ * (hypoPhaseMatrix lam μ - lam • hypoRankOneRowZero J) =
      lam • (1 : Matrix (Fin J) (Fin J) ℝ) := by
  have h1 : (hypoPhaseMatrix lam μ - lam • hypoRankOneRowZero J) *
      (lam⁻¹ • hypoRateMatrix lam μ) = 1 := by
    rw [mul_smul_comm, hypoPhaseMatrix_sub_mul_hypoRateMatrix hlam hμ, smul_smul,
      inv_mul_cancel₀ hlam.ne', one_smul]
  calc hypoRateMatrix lam μ * (hypoPhaseMatrix lam μ - lam • hypoRankOneRowZero J)
      = lam • ((lam⁻¹ • hypoRateMatrix lam μ) *
          (hypoPhaseMatrix lam μ - lam • hypoRankOneRowZero J)) := by
          rw [smul_mul_assoc, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
    _ = lam • 1 := by rw [mul_eq_one_comm.mp h1]

/-- Column-sum identity
$\mathbf{1}^\top (B(\lambda, \mu) - \lambda E_0) = \mu_{J-1} e_{J-1}^\top$. -/
lemma ones_vecMul_hypoPhaseMatrix_sub (lam : ℝ) (μ : Fin J → ℝ) (i : Fin J) :
    ((fun _ : Fin J ↦ (1 : ℝ)) ᵥ* (hypoPhaseMatrix lam μ - lam • hypoRankOneRowZero J)) i =
      if i.val + 1 = J then μ i else 0 := by
  rw [vecMul, dotProduct]
  simp only [one_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; rw [sum_sub_distrib]
  rw [Fintype.sum_eq_single (f := fun j ↦ lam * hypoRankOneRowZero J j i) (0 : Fin J) fun j hj ↦ by
    simp only [hypoRankOneRowZero_apply, hj, ↓reduceIte, mul_zero]]
  simp only [hypoRankOneRowZero_apply, ↓reduceIte, mul_one]; by_cases hi : i.val + 1 = J
  · rw [ite_eq_left hi, Fintype.sum_eq_single i fun j hj ↦ by
      simp only [hypoPhaseMatrix_apply, hj.symm, ↓reduceIte, show i.val + 1 ≠ j.val by omega]]
    simp only [hypoPhaseMatrix_apply, ↓reduceIte]; ring
  · let isucc : Fin J := ⟨i.val + 1, Nat.lt_of_le_of_ne (Nat.succ_le_of_lt i.isLt) hi⟩
    have hne : isucc ≠ i := fun h ↦ by have hv := congr_arg Fin.val h; dsimp [isucc] at hv; omega
    rw [ite_eq_right hi, ← add_sum_erase _ _ (mem_univ i),
      sum_erase_eq_single hne _ fun j hji hjs ↦ by simp only [hypoPhaseMatrix_apply, hji.symm,
      ↓reduceIte, show i.val + 1 ≠ j.val from fun hs ↦ hjs (Fin.ext hs.symm)]]
    simp only [hypoPhaseMatrix_apply, ↓reduceIte, hne.symm, show i.val + 1 = isucc.val from rfl]
    ring

/-- Last-row identity $\mu_{J-1} \mathbf{R}(\lambda, \mu)_{J-1, i} = \lambda$ for $\lambda > 0$ and
$\mu_j > 0$. -/
theorem mu_last_mul_hypoRateMatrix_last {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 < lam) (hμ : ∀ j, 0 < μ j) (i : Fin J) :
    μ ⟨J - 1, Nat.sub_lt (NeZero.pos J) zero_lt_one⟩ *
      hypoRateMatrix lam μ ⟨J - 1, Nat.sub_lt (NeZero.pos J) zero_lt_one⟩ i = lam := by
  let jlast : Fin J := ⟨J - 1, Nat.sub_lt (NeZero.pos J) zero_lt_one⟩
  have h1 := congr_fun (congr_arg (fun M ↦ (fun _ : Fin J ↦ (1 : ℝ)) ᵥ* M)
    (hypoPhaseMatrix_sub_mul_hypoRateMatrix hlam hμ)) i
  rw [← vecMul_vecMul] at h1; have hleft : (fun _ : Fin J ↦ (1 : ℝ)) ᵥ*
      (hypoPhaseMatrix lam μ - lam • hypoRankOneRowZero J) =
      fun k : Fin J ↦ if k = jlast then μ jlast else 0 := by
    ext k; rw [ones_vecMul_hypoPhaseMatrix_sub]; have hk : k.val + 1 = J ↔ k = jlast := by
      simp only [Fin.ext_iff, jlast]; have := NeZero.pos J; have := k.isLt; omega
    by_cases h : k = jlast
    · subst h; simp only [hk.mpr rfl, ↓reduceIte]
    · simp only [mt hk.mp h, h, ↓reduceIte]
  have hrhs : ((fun _ : Fin J ↦ (1 : ℝ)) ᵥ* (lam • (1 : Matrix (Fin J) (Fin J) ℝ))) i = lam := by
    rw [vecMul, dotProduct, Fintype.sum_eq_single i fun k hk ↦ by simp only [one_mul,
      Matrix.smul_apply, one_apply_ne hk, smul_zero]]
    simp only [one_mul, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
  rw [hleft, hrhs] at h1
  simpa only [vecMul, dotProduct, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte,
    jlast] using h1

/-- Vector-form last-phase flux conservation identity
$\mu_{J-1} (\mathbf{R}(\lambda, \mu) v)_{J-1} = \lambda \sum_i v_i$ for $\lambda, \mu_j > 0$. -/
lemma mu_last_mul_hypoRateMatrix_mulVec {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 < lam) (hμ : ∀ j, 0 < μ j) (v : Fin J → ℝ) :
    μ ⟨J - 1, Nat.sub_lt (NeZero.pos J) zero_lt_one⟩ *
      ((hypoRateMatrix lam μ *ᵥ v) ⟨J - 1, Nat.sub_lt (NeZero.pos J) zero_lt_one⟩) =
      lam * ∑ i : Fin J, v i := by
  simp only [mulVec, dotProduct, mul_sum]
  exact sum_congr rfl fun i _ ↦ by rw [← mul_assoc, mu_last_mul_hypoRateMatrix_last hlam hμ i]

/-- Strict entrywise positivity $\mathbf{R}(\lambda, \mu)_{j,i} > 0$ for $\lambda, \mu_j > 0$. -/
theorem hypoRateMatrix_pos {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 < lam) (hμ : ∀ j, 0 < μ j) (j i : Fin J) : 0 < hypoRateMatrix lam μ j i := by
  rw [hypoRateMatrix_apply]
  refine mul_pos hlam (add_pos_of_nonneg_of_pos (hypoPhaseInv_nonneg hlam.le hμ j i) ?_)
  exact mul_pos (mul_pos (div_pos hlam (hypoRetentionProb_pos hlam.le hμ))
      (hypoPhaseInv_pos_of_le hlam.le hμ (Fin.zero_le j)))
    (lt_of_lt_of_le (hypoPhaseInv_pos_of_le hlam.le hμ le_rfl)
      (single_le_sum (fun m _ ↦ hypoPhaseInv_nonneg hlam.le hμ m i) (mem_univ i)))

/-- **Neuts' Continuous-Time QBD Matrix Quadratic Equation** $A_0 + \mathbf{R}^\top A_1 +
(\mathbf{R}^\top)^2 A_2 = 0$ for $\lambda > 0$ and $\mu_j > 0$. -/
theorem qbd_quadratic_hypoRateMatrix {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 < lam) (hμ : ∀ j, 0 < μ j) :
    hypoQBDUpward J lam + (hypoRateMatrix lam μ)ᵀ * hypoQBDIntra lam μ +
      ((hypoRateMatrix lam μ)ᵀ) ^ 2 * hypoQBDDownward J μ = 0 := by
  rw [← transpose_inj]
  simp only [transpose_add, transpose_mul, transpose_transpose, transpose_zero, sq,
    hypoQBDUpward_def, hypoQBDIntra_def, transpose_smul, transpose_one, transpose_neg]
  let jlast : Fin J := ⟨J - 1, Nat.sub_lt (NeZero.pos J) zero_lt_one⟩
  have hdown : (hypoQBDDownward J μ)ᵀ * hypoRateMatrix lam μ = lam • hypoRankOneRowZero J := by
    ext j i; rw [Matrix.mul_apply]; by_cases hj : j = 0
    · subst hj
      rw [Fintype.sum_eq_single jlast fun k hk ↦ by simp only [transpose_apply,
        hypoQBDDownward_apply,
        show k.val + 1 ≠ J from fun h ↦ hk (Fin.ext (by dsimp [jlast]; omega)), false_and,
        ↓reduceIte, zero_mul]]
      have hlast : jlast.val + 1 = J := Nat.sub_add_cancel (NeZero.pos J)
      simp only [transpose_apply, hypoQBDDownward_apply, hlast, and_self, ↓reduceIte,
        Matrix.smul_apply, hypoRankOneRowZero_apply, smul_eq_mul, mul_one]
      exact mu_last_mul_hypoRateMatrix_last hlam hμ i
    · simp only [transpose_apply, hypoQBDDownward_apply, hj, and_false, ↓reduceIte, zero_mul,
        sum_const_zero, Matrix.smul_apply, hypoRankOneRowZero_apply, smul_zero]
  rw [← Matrix.mul_assoc, hdown, neg_mul]
  have hsub := hypoPhaseMatrix_sub_mul_hypoRateMatrix hlam hμ
  rw [sub_mul] at hsub; rw [← hsub]; abel

private lemma hypoPhaseMatrix_zero_sub_mul_hypoDriftResolvent {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) :
    (hypoPhaseMatrix 0 μ - lam • hypoRankOneRowZero J) * hypoDriftResolvent lam μ = 1 := by
  have hG : ∀ k i : Fin J, hypoPhaseInv 0 μ k i = if i ≤ k then (μ k)⁻¹ else 0 := fun k i ↦ by
    rw [hypoPhaseInv_apply]; split_ifs
    · rw [prod_eq_one fun m _ ↦ by rw [zero_add, div_self (h.mu_pos m).ne'], mul_one]
    · rfl
  have hsum : ∀ i, ∑ m, hypoPhaseInv 0 μ m i = ∑ m ∈ Ici i, (μ m)⁻¹ := fun i ↦ by
    simp_rw [hG]; rw [← sum_filter]; refine sum_congr (by ext m; simp) fun _ _ ↦ rfl
  have hα : 1 - lam * ∑ x, hypoPhaseInv 0 μ x 0 = 1 - hypoQueueUtilization lam μ := by
    rw [hypoQueueUtilization_apply, hsum 0]; congr 2; exact sum_congr (by ext m; simp) fun _ _ ↦ rfl
  have hW : hypoDriftResolvent lam μ = Matrix.of fun j i ↦ hypoPhaseInv 0 μ j i +
      lam / (1 - hypoQueueUtilization lam μ) * hypoPhaseInv 0 μ j 0 *
        ∑ m, hypoPhaseInv 0 μ m i := by
    ext j i; rw [hypoDriftResolvent_apply, of_apply, hG j i, hG j 0, ite_eq_left (Fin.zero_le j),
      hsum i]; split_ifs <;> ring
  rw [hW]; exact shermanMorrison_hypoPhaseMatrix le_rfl h.mu_pos h.one_sub_utilization_pos.ne' hα

/-- Multiplicative inverse identity $(I_J - \mathbf{R}) (I_J + \lambda W) = I_J$ under stability. -/
theorem one_sub_hypoRateMatrix_mul_one_add_hypoDriftResolvent {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) :
    (1 - hypoRateMatrix lam μ) * (1 + lam • hypoDriftResolvent lam μ) = 1 := by
  set M := hypoPhaseMatrix lam μ - lam • hypoRankOneRowZero J
  set M₀ := hypoPhaseMatrix 0 μ - lam • hypoRankOneRowZero J
  have hdiff : M - M₀ = lam • (1 : Matrix (Fin J) (Fin J) ℝ) := by
    ext j i; simp only [M, M₀, sub_sub_sub_cancel_right, Matrix.sub_apply, hypoPhaseMatrix_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, zero_add, Matrix.smul_apply, one_apply_eq, smul_eq_mul]
      ring
    · simp only [hij, ↓reduceIte, sub_self, Matrix.smul_apply, one_apply_ne (Ne.symm hij),
        smul_zero]
  have hBD : M₀ * (1 + lam • hypoDriftResolvent lam μ) = M := by
    rw [mul_add, mul_one, mul_smul_comm, hypoPhaseMatrix_zero_sub_mul_hypoDriftResolvent h, ← hdiff]
    abel
  have hS : (lam⁻¹ • hypoRateMatrix lam μ) * M₀ = 1 - hypoRateMatrix lam μ := by
    rw [show M₀ = M - lam • 1 by rw [← hdiff]; abel, mul_sub, smul_mul_assoc,
      hypoRateMatrix_mul_hypoPhaseMatrix_sub h.lam_pos h.mu_pos, smul_smul,
      inv_mul_cancel₀ h.lam_pos.ne', one_smul, mul_smul_comm, mul_one, smul_smul,
      mul_inv_cancel₀ h.lam_pos.ne', one_smul]
  rw [← hS, Matrix.mul_assoc, hBD, smul_mul_assoc,
    hypoRateMatrix_mul_hypoPhaseMatrix_sub h.lam_pos h.mu_pos, smul_smul,
    inv_mul_cancel₀ h.lam_pos.ne', one_smul]

/-- Closed-form matrix inverse $(I_J - \mathbf{R})^{-1} = I_J + \lambda W$ under stability. -/
theorem inv_one_sub_hypoRateMatrix {lam : ℝ} {μ : Fin J → ℝ} (h : IsHypoQueueUnderloaded lam μ) :
    (1 - hypoRateMatrix lam μ)⁻¹ = 1 + lam • hypoDriftResolvent lam μ :=
  Matrix.inv_eq_right_inv (one_sub_hypoRateMatrix_mul_one_add_hypoDriftResolvent h)

/-- Strict spectral contraction $\mathrm{sp}(\mathbf{R}(\lambda, \mu)) < 1$ under stability. -/
theorem realSpectralRadius_hypoRateMatrix_lt_one {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) : (hypoRateMatrix lam μ).realSpectralRadius < 1 := by
  refine Matrix.realSpectralRadius_lt_one_of_one_sub_mul_eq_one_of_nonneg
    (fun j i ↦ (hypoRateMatrix_pos h.lam_pos h.mu_pos j i).le)
    (one_sub_hypoRateMatrix_mul_one_add_hypoDriftResolvent h) fun j i ↦ ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 : 0 ≤ (1 : Matrix (Fin J) (Fin J) ℝ) j i := by
    by_cases hji : j = i
    · subst hji; simp only [one_apply_eq, zero_le_one]
    · simp only [one_apply_ne hji, le_rfl]
  linarith [mul_pos h.lam_pos (hypoDriftResolvent_pos h j i)]

/-- Neumann-series evaluation $\sum_{n=0}^\infty \mathbf{R}(\lambda, \mu)^n = I_J + \lambda W$
under stability. -/
theorem hasSum_hypoRateMatrix_pow {lam : ℝ} {μ : Fin J → ℝ} (h : IsHypoQueueUnderloaded lam μ) :
    HasSum (fun n : ℕ ↦ hypoRateMatrix lam μ ^ n) (1 + lam • hypoDriftResolvent lam μ) :=
  Matrix.hasSum_pow_of_realSpectralRadius_lt_one (realSpectralRadius_hypoRateMatrix_lt_one h)
    (one_sub_hypoRateMatrix_mul_one_add_hypoDriftResolvent h)
end NonemptyPhases

/-- Concrete two-phase underloaded benchmark $\lambda = \frac{1}{4}$, $\mu = (1, 1)$. -/
theorem isHypoQueueUnderloaded_two_quarter_one :
    IsHypoQueueUnderloaded (1 / 4) (fun _ : Fin 2 ↦ (1 : ℝ)) := by
  rw [isHypoQueueUnderloaded_iff, hypoQueueUtilization_apply, Fin.sum_univ_two]
  exact ⟨by norm_num, fun _ ↦ zero_lt_one, by norm_num⟩

/-- Non-vacuity witness for `ProbabilityTheory.IsHypoQueueUnderloaded` on `Fin 2`. -/
theorem exists_nontrivial_isHypoQueueUnderloaded :
    ∃ (lam : ℝ) (μ : Fin 2 → ℝ), IsHypoQueueUnderloaded lam μ :=
  ⟨1 / 4, fun _ ↦ 1, isHypoQueueUnderloaded_two_quarter_one⟩

/-- Non-tautology witness for `ProbabilityTheory.IsHypoQueueUnderloaded` on `Fin 2`. -/
theorem exists_nontrivial_not_isHypoQueueUnderloaded : ∃ (lam : ℝ) (μ : Fin 2 → ℝ),
      0 < lam ∧ (∀ j : Fin 2, 0 < μ j) ∧ ¬ IsHypoQueueUnderloaded lam μ := by
  refine ⟨1, fun _ ↦ 1, zero_lt_one, fun _ ↦ zero_lt_one, ?_⟩
  rw [isHypoQueueUnderloaded_iff, hypoQueueUtilization_apply, Fin.sum_univ_two]; norm_num

/-- Single-phase $J = 1$ specialization $\mathbf{R}(\lambda, \mu)_{0,0} = \lambda / \mu_0$. -/
theorem hypoRateMatrix_fin_one_apply {lam : ℝ} {μ : Fin 1 → ℝ}
    (hlam : 0 < lam) (hμ0 : 0 < μ 0) : hypoRateMatrix (J := 1) lam μ 0 0 = lam / μ 0 := by
  have hrow := mu_last_mul_hypoRateMatrix_last (J := 1) hlam (fun j ↦ by fin_cases j; exact hμ0) 0
  have h0 : (⟨1 - 1, Nat.sub_lt zero_lt_one zero_lt_one⟩ : Fin 1) = 0 := rfl
  rw [h0] at hrow; exact eq_div_of_mul_eq hμ0.ne' (by linarith)

/-- Exact entry $\mathbf{R}(\frac{1}{4}, (1, 1))_{0,0} = \frac{5}{16}$ at $J = 2$. -/
theorem hypoRateMatrix_two_quarter_one_zero_zero :
    hypoRateMatrix (J := 2) (1 / 4) (fun _ : Fin 2 ↦ (1 : ℝ)) 0 0 = 5 / 16 := by
  have hI00 : Icc (0 : Fin 2) 0 = {0} := by ext i; fin_cases i <;> simp
  have hI01 : Icc (0 : Fin 2) 1 = univ := by ext i; fin_cases i <;> simp
  rw [hypoRateMatrix_apply, hypoRetentionProb_apply, Fin.prod_univ_two, Fin.sum_univ_two,
    hypoPhaseInv_apply, hypoPhaseInv_apply]
  simp only [Fin.isValue, Fin.zero_le, ↓reduceIte, hI00, hI01, prod_singleton, Fin.prod_univ_two]
  norm_num

/-- Exact entry $\mathbf{R}(\frac{1}{4}, (1, 1))_{1,0} = \frac{1}{4}$ at $J = 2$. -/
theorem hypoRateMatrix_two_quarter_one_one_zero :
    hypoRateMatrix (J := 2) (1 / 4) (fun _ : Fin 2 ↦ (1 : ℝ)) 1 0 = 1 / 4 := by
  have h := isHypoQueueUnderloaded_two_quarter_one
  have hrow := mu_last_mul_hypoRateMatrix_last (J := 2) h.lam_pos h.mu_pos 0
  have h1 : (⟨2 - 1, Nat.sub_lt (by omega) zero_lt_one⟩ : Fin 2) = 1 := rfl
  rwa [h1, one_mul] at hrow
end ProbabilityTheory
end HypoexponentialRateMatrix

