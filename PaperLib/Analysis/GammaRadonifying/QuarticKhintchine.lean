/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.GammaRadonifying.Basic
public import PaperLib.Analysis.GammaRadonifying.EvenKhintchine
public import PaperLib.Analysis.GammaRadonifying.GaussianKahane
public import PaperLib.Analysis.GammaRadonifying.GaussianWick
public import PaperLib.Analysis.GammaRadonifying.SchattenSquareFunction
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Convex.Integral

/-!
# Quartic, Bessel, and Even-Integer Noncommutative Khintchine Inequalities

This module establishes the quartic, first-chaos Bessel, and even-integer Gaussian
noncommutative Khintchine inequalities for Schatten classes `S^p(K)` (`2 ≤ p < ∞`), including:

1. **Quartic noncommutative Khintchine and integral square functions**: the exact quartic Wick
   identity `TauCeti.complexGaussianFourthMoment_eq_colSquare_add_rowSquare`, the two-sided
   quartic Khintchine equivalence `TauCeti.nck_quartic_bounds`, and the integral `S^4`
   square-function equivalence `TauCeti.gammaNorm_eq_integralSquare_quartic` on `γ(L², S^4)`.
2. **First-chaos Bessel bounds and universal `p ≥ 2` lower bound**: Loewner Bessel bounds
   `TauCeti.firstChaos_colSquare_le_L2` and `TauCeti.firstChaos_rowSquare_le_L2` for first Wiener
   chaos coefficients, yielding `max ‖colSquare x‖_{S^p} ‖rowSquare x‖_{S^p} ≤
   complexGaussianSecondMoment x` (`TauCeti.nck_ge_two_lower`) for all `2 ≤ p < ∞`.
3. **Full two-sided even-integer `2m` noncommutative Khintchine inequality**:
   `TauCeti.nck_even_bounds`, combining `TauCeti.nck_ge_two_lower`, `TauCeti.nck_even_upper` (from
   `PaperLib.Analysis.GammaRadonifying.EvenKhintchine`), and `L^2`–`L^{2m}` monotonicity on
   `stdGaussian`.

## Main declarations

* `TauCeti.complexGaussianFourthMoment_eq_colSquare_add_rowSquare`: exact quartic circular
  complex Gaussian Wick identity
  `𝔼 ‖∑ j, γ_j x_j‖_{S^4}^4 = ‖colSquare x‖_{S^4}^4 + ‖rowSquare x‖_{S^4}^4`.
* `TauCeti.nck_quartic_bounds`: two-sided quartic noncommutative Khintchine equivalence
  `complexGaussianSecondMoment x ≍ max ‖colSquare x‖_{S^4} ‖rowSquare x‖_{S^4}`.
* `TauCeti.integralColSquare_sum_orthonormal`, `TauCeti.integralRowSquare_sum_orthonormal`,
  `TauCeti.gammaNorm_eq_integralSquare_quartic`: integral square-function identities and
  equivalence between the `γ(L²(μ), S^4(K))` norm and
  `max ‖integralColSquare G μ‖_{S^4} ‖integralRowSquare G μ‖_{S^4}` on finite orthonormal sums.
* `TauCeti.firstChaos_colSquare_le_L2`, `TauCeti.firstChaos_rowSquare_le_L2`,
  `TauCeti.nck_ge_two_lower`: Bessel first-chaos bounds and the universal `p ≥ 2` lower bound.
* `TauCeti.nck_even_bounds`: full two-sided even-integer `2m` noncommutative Khintchine
  inequalities for both the `(2 * m)`-th Gaussian moment and `complexGaussianSecondMoment x` with
  constant `√m`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace TauCeti

private lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 := by
  refine ⟨?_⟩
  have h4 : (4 : ℝ≥0∞) = (4 : ℝ≥0) := rfl
  have h2 : (2 : ℝ≥0∞) = (2 : ℝ≥0) := rfl
  rw [h4, h2, ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
    ← ENNReal.coe_add]
  congr 1; norm_num

/-! ### Section 1: Quartic Noncommutative Khintchine and Integral Square Functions -/

section QuarticNCK

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma gauge_lt_top_of_isSchatten {p : ℝ} {hp : 1 ≤ p} {A : K →L[ℂ] K}
    (hA : IsSchatten p hp A) : (OperatorIdealFamily.schatten ℂ p hp).gauge A < ∞ := by
  rwa [← OperatorIdealFamily.operatorGauge_apply, ← OperatorGauge.mem_finiteSubmodule]

private lemma adjoint_mem_schatten {p : ℝ} {hp : 1 ≤ p} {A : K →L[ℂ] K}
    (hA : IsSchatten p hp A) : IsSchatten p hp (adjoint A) := by
  refine OperatorGauge.mem_finiteSubmodule.2 ?_
  rw [OperatorIdealFamily.operatorGauge_apply, gauge_schatten_adjoint]
  exact gauge_lt_top_of_isSchatten hA

/-- **Exact quartic circular complex Gaussian Wick identity.**
For any complex Hilbert space `K` and finite family `x : ι → SchattenEnd ℂ K 4`,
`𝔼 ‖∑ j, γ_j x_j‖_{S^4}^4 = ‖colSquare x‖_{S^4}^4 + ‖rowSquare x‖_{S^4}^4`. -/
theorem complexGaussianFourthMoment_eq_colSquare_add_rowSquare {ι : Type*} [Fintype ι]
    (x : ι → SchattenEnd ℂ K 4 (by norm_num)) :
    ∫ g : EuclideanSpace ℝ (ι × Fin 2), ‖∑ i : ι, circGauss g i • x i‖ ^ 4
        ∂stdGaussian (EuclideanSpace ℝ (ι × Fin 2)) =
      ((OperatorIdealFamily.schatten ℂ 4 (by norm_num)).gauge
          (colSquare fun i ↦ (x i).toContinuousLinearMap)).toReal ^ 4 +
      ((OperatorIdealFamily.schatten ℂ 4 (by norm_num)).gauge
          (rowSquare fun i ↦ (x i).toContinuousLinearMap)).toReal ^ 4 := by
  classical
  set μ := stdGaussian (EuclideanSpace ℝ (ι × Fin 2))
  let A : ι → K →L[ℂ] K := fun i ↦ (x i).toContinuousLinearMap
  have hA (i : ι) : IsSchatten 4 (by norm_num) (A i) := (x i).mem_finiteSubmodule
  have hA2 (i j : ι) : ((adjoint (A i)).comp (A j)).IsHilbertSchmidt := by
    simpa [adjoint_adjoint] using
      comp_adjoint_isHilbertSchmidt_of_mem_schatten_four (adjoint_mem_schatten (hA i))
        (adjoint_mem_schatten (hA j))
  have hA4_tc (i j k l : ι) :
      ((((adjoint (A i)).comp (A j)).comp (adjoint (A k))).comp (A l)) ∈
        ((OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule := by
    rw [comp_assoc]
    exact (hA2 i j).comp_mem_traceClass (hA2 k l)
  have hpt (g : EuclideanSpace ℝ (ι × Fin 2)) :
      ((‖∑ i : ι, circGauss g i • x i‖ ^ 4 : ℝ) : ℂ) =
        ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
          (conj (circGauss g i) * circGauss g j * conj (circGauss g k) * circGauss g l) *
            ((((adjoint (A i)).comp (A j)).comp (adjoint (A k))).comp (A l)).operatorTrace := by
    set S : SchattenEnd ℂ K 4 (by norm_num) := ∑ i : ι, circGauss g i • x i
    have hS_op : S.toContinuousLinearMap = ∑ i : ι, circGauss g i • A i := by
      let L := OperatorGauge.Carrier.toContinuousLinearMapL
        ((OperatorIdealFamily.schatten ℂ 4 (by norm_num)).operatorGauge K K)
      have hL : L S = ∑ i : ι, circGauss g i • L (x i) := by
        simp only [S, map_sum, map_smul]
      simpa only [L, OperatorGauge.Carrier.toContinuousLinearMapL_apply, A] using hL
    have hnorm4 : ((‖S‖ ^ 4 : ℝ) : ℂ) =
        ((((adjoint S.toContinuousLinearMap).comp S.toContinuousLinearMap).comp
          ((adjoint S.toContinuousLinearMap).comp S.toContinuousLinearMap))).operatorTrace := by
      rw [SchattenSpace.norm_def, norm_schatten_four_pow_four_eq_hilbertSchmidtNorm_sq,
        Complex.ofReal_pow,
        show (((adjoint S.toContinuousLinearMap).comp S.toContinuousLinearMap).hilbertSchmidtNorm :
            ℂ) ^ 2 =
          PaperLib.ContinuousLinearMap.hilbertSchmidtInner
            ((adjoint S.toContinuousLinearMap).comp S.toContinuousLinearMap)
            ((adjoint S.toContinuousLinearMap).comp S.toContinuousLinearMap) from
          (PaperLib.ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm _).symm,
        ← operatorTrace_adjoint_comp, adjoint_comp, adjoint_adjoint]
    rw [hnorm4, hS_op]
    have hSS :
        (adjoint (∑ i : ι, circGauss g i • A i)).comp (∑ j : ι, circGauss g j • A j) =
          ∑ i : ι, ∑ j : ι,
            (conj (circGauss g i) * circGauss g j) • ((adjoint (A i)).comp (A j)) := by
      rw [map_sum]; ext v
      simp only [comp_apply, sum_apply, smul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_smulₛₗ, smul_apply, smul_smul, mul_comm]
    have h4 :
        ((adjoint (∑ i : ι, circGauss g i • A i)).comp (∑ j : ι, circGauss g j • A j)).comp
            ((adjoint (∑ k : ι, circGauss g k • A k)).comp (∑ l : ι, circGauss g l • A l)) =
          ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
            (conj (circGauss g i) * circGauss g j * conj (circGauss g k) * circGauss g l) •
              ((((adjoint (A i)).comp (A j)).comp (adjoint (A k))).comp (A l)) := by
      rw [hSS]; ext v
      simp only [comp_apply, sum_apply, smul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_smul, map_smul, smul_smul]; ring_nf
    rw [h4, operatorTrace_finset_sum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [operatorTrace_finset_sum]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [operatorTrace_finset_sum]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [operatorTrace_finset_sum]
          · exact Finset.sum_congr rfl fun l _ ↦ by
              rw [ContinuousLinearMap.operatorTrace_smul]
          · intro l _; exact hasSummableDiagonalTrace_of_mem_traceClass
              (Submodule.smul_mem _ _ (hA4_tc i j k l)) _
        · intro k _; exact HasSummableDiagonalTrace.finset_sum fun l _ ↦
            hasSummableDiagonalTrace_of_mem_traceClass
              (Submodule.smul_mem _ _ (hA4_tc i j k l)) _
      · intro j _; exact HasSummableDiagonalTrace.finset_sum fun k _ ↦
          HasSummableDiagonalTrace.finset_sum fun l _ ↦
            hasSummableDiagonalTrace_of_mem_traceClass
              (Submodule.smul_mem _ _ (hA4_tc i j k l)) _
    · intro i _; exact HasSummableDiagonalTrace.finset_sum fun j _ ↦
        HasSummableDiagonalTrace.finset_sum fun k _ ↦
          HasSummableDiagonalTrace.finset_sum fun l _ ↦
            hasSummableDiagonalTrace_of_mem_traceClass
              (Submodule.smul_mem _ _ (hA4_tc i j k l)) _
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  have hint_term (i j k l : ι) : Integrable (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦
      (conj (circGauss g i) * circGauss g j * conj (circGauss g k) * circGauss g l) *
        ((((adjoint (A i)).comp (A j)).comp (adjoint (A k))).comp (A l)).operatorTrace) μ := by
    have hmc (r : ι) :
        MemLp (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ conj (circGauss g r)) 4 μ :=
      Complex.conjCLE.toContinuousLinearMap.comp_memLp' (memLp_circGauss r 4 (by simp))
    have hm (r : ι) : MemLp (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ circGauss g r) 4 μ :=
      memLp_circGauss r 4 (by simp)
    have h12 : MemLp (fun g ↦ conj (circGauss g i) * circGauss g j) 2 μ :=
      (hmc i).mul (hm j)
    have h34 : MemLp (fun g ↦ conj (circGauss g k) * circGauss g l) 2 μ :=
      (hmc k).mul (hm l)
    have h1234 : Integrable (fun g ↦
        conj (circGauss g i) * circGauss g j * conj (circGauss g k) * circGauss g l) μ :=
      (h12.integrable_mul h34).congr (.of_forall fun g ↦ by simp [mul_assoc])
    exact h1234.mul_const _
  have hC : ((∫ g, ‖∑ i : ι, circGauss g i • x i‖ ^ 4 ∂μ : ℝ) : ℂ) =
      ((((OperatorIdealFamily.schatten ℂ 4 (by norm_num)).gauge (colSquare A)).toReal ^ 4 +
        ((OperatorIdealFamily.schatten ℂ 4 (by norm_num)).gauge (rowSquare A)).toReal ^ 4 :
          ℝ) : ℂ) := by
    rw [show ((∫ g, ‖∑ i : ι, circGauss g i • x i‖ ^ 4 ∂μ : ℝ) : ℂ) =
        ∫ g, ((‖∑ i : ι, circGauss g i • x i‖ ^ 4 : ℝ) : ℂ) ∂μ
        from integral_ofReal.symm]
    simp_rw [hpt]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint_term i j k l]
    have hsum_int : (∑ i : ι, ∫ g, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        (conj (circGauss g i) * circGauss g j * conj (circGauss g k) * circGauss g l) *
          ((((adjoint (A i)).comp (A j)).comp (adjoint (A k))).comp (A l)).operatorTrace ∂μ) =
        ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
          ((if i = j then (1 : ℂ) else 0) * (if k = l then 1 else 0) +
           (if i = l then (1 : ℂ) else 0) * (if j = k then 1 else 0)) *
            ((((adjoint (A i)).comp (A j)).comp (adjoint (A k))).comp (A l)).operatorTrace := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
        integrable_finsetSum _ fun l _ ↦ hint_term i j k l]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint_term i j k l]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_finsetSum _ fun l _ ↦ hint_term i j k l]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_mul_const, integral_circGauss_wick_four]
    rw [hsum_int]
    simp_rw [add_mul, Finset.sum_add_distrib]
    have hcol : (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        (if i = j then (1 : ℂ) else 0) * (if k = l then 1 else 0) *
          ((((adjoint (A i)).comp (A j)).comp (adjoint (A k))).comp (A l)).operatorTrace) =
        ((((OperatorIdealFamily.schatten ℂ 4 (by norm_num)).gauge (colSquare A)).toReal ^ 4 :
          ℝ) : ℂ) := by
      have h1 := (norm_colSquare_schatten_four_pow_four hA).1.trans
        (norm_colSquare_schatten_four_pow_four hA).2
      rw [h1, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (by simp), Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hlk.symm]) (by simp)]
      simp only [↓reduceIte, one_mul, comp_assoc]
      exact (hilbertSchmidtNorm_comp_adjoint_sq_eq_operatorTrace (hA i) (hA k)).symm
    have hrow : (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        (if i = l then (1 : ℂ) else 0) * (if j = k then 1 else 0) *
          ((((adjoint (A i)).comp (A j)).comp (adjoint (A k))).comp (A l)).operatorTrace) =
        ((((OperatorIdealFamily.schatten ℂ 4 (by norm_num)).gauge (rowSquare A)).toReal ^ 4 :
          ℝ) : ℂ) := by
      have h1 := (norm_rowSquare_schatten_four_pow_four hA).1.trans
        (norm_rowSquare_schatten_four_pow_four hA).2
      rw [h1, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj.symm]) (by simp),
        Finset.sum_eq_single i (fun l _ hli ↦ by simp [hli.symm]) (by simp)]
      simp only [↓reduceIte, one_mul]
      have hcyc : ((((adjoint (A i)).comp (A j)).comp (adjoint (A j))).comp (A i)).operatorTrace =
          (((A i).comp (adjoint (A i))).comp ((A j).comp (adjoint (A j)))).operatorTrace := by
        have h43 : (1 : ℝ) ≤ 4 / 3 := by norm_num
        have h3 := OperatorIdealFamily.comp_mem_finiteSubmodule_schatten (p := 2) (q := 4)
          (r := 4 / 3) one_le_two (by norm_num) h43 (by norm_num)
          ((mem_schatten_two_iff_isHilbertSchmidt _).2 (hA2 i j)) (adjoint_mem_schatten (hA j))
        rw [operatorTrace_comp_comm_of_holder (p := 4 / 3) (q := 4) h43 (by norm_num) (by norm_num)
          h3 (hA i)]
        simp only [comp_assoc]
      rw [hcyc]
      have hadj := hilbertSchmidtNorm_comp_adjoint_sq_eq_operatorTrace
        (adjoint_mem_schatten (hA i)) (adjoint_mem_schatten (hA j))
      simpa [adjoint_adjoint] using hadj.symm
    rw [hcol, hrow, Complex.ofReal_add]
  exact_mod_cast hC

/-- **Quartic noncommutative Khintchine inequality.**
With explicit universal constants independent of `K` and `ι`,
`gaussianKahaneConst 2⁻¹ * max ‖C(x)‖_4 ‖R(x)‖_4 ≤ complexGaussianSecondMoment x ≤
  2^(1/4) * max ‖C(x)‖_4 ‖R(x)‖_4`. -/
theorem nck_quartic_bounds {ι : Type*} [Fintype ι]
    (x : ι → SchattenEnd ℂ K 4 (by norm_num)) :
    (gaussianKahaneConst 2)⁻¹ *
        max ((OperatorIdealFamily.schatten ℂ 4 (by norm_num)).gauge
              (colSquare fun i ↦ (x i).toContinuousLinearMap)).toReal
            ((OperatorIdealFamily.schatten ℂ 4 (by norm_num)).gauge
              (rowSquare fun i ↦ (x i).toContinuousLinearMap)).toReal ≤
      complexGaussianSecondMoment x ∧
    complexGaussianSecondMoment x ≤
      (2 : ℝ) ^ (1 / (4 : ℝ)) *
        max ((OperatorIdealFamily.schatten ℂ 4 (by norm_num)).gauge
              (colSquare fun i ↦ (x i).toContinuousLinearMap)).toReal
            ((OperatorIdealFamily.schatten ℂ 4 (by norm_num)).gauge
              (rowSquare fun i ↦ (x i).toContinuousLinearMap)).toReal := by
  set c := ((OperatorIdealFamily.schatten ℂ 4 (by norm_num)).gauge
    (colSquare fun i ↦ (x i).toContinuousLinearMap)).toReal
  set r := ((OperatorIdealFamily.schatten ℂ 4 (by norm_num)).gauge
    (rowSquare fun i ↦ (x i).toContinuousLinearMap)).toReal
  set M := max c r
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hr : 0 ≤ r := ENNReal.toReal_nonneg
  have hM : 0 ≤ M := le_max_of_le_left hc
  have hkah := complexGaussian_kahane_even x (m := 2) (by norm_num)
  have hwick := complexGaussianFourthMoment_eq_colSquare_add_rowSquare x
  have h4eq : (2 : ℕ) * 2 = 4 := rfl
  have h4R : (2 : ℝ) * (2 : ℕ) = 4 := by norm_num
  rw [h4eq, h4R, hwick] at hkah
  have hlo : M ≤ (c ^ 4 + r ^ 4) ^ (1 / (4 : ℝ)) := by
    have hpow : M ^ 4 ≤ c ^ 4 + r ^ 4 := by
      dsimp only [M]
      rcases le_total c r with h | h
      · rw [max_eq_right h]; linarith [pow_nonneg hc 4]
      · rw [max_eq_left h]; linarith [pow_nonneg hr 4]
    have h1 := rpow_le_rpow (pow_nonneg hM 4) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← rpow_natCast M 4, ← rpow_mul hM, show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num,
      rpow_one] at h1
  have hhi : (c ^ 4 + r ^ 4) ^ (1 / (4 : ℝ)) ≤ (2 : ℝ) ^ (1 / (4 : ℝ)) * M := by
    have hpow : c ^ 4 + r ^ 4 ≤ 2 * M ^ 4 := by
      have h1 : c ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ hc (le_max_left c r) 4
      have h2 : r ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ hr (le_max_right c r) 4
      linarith
    have h1 := rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [mul_rpow (by norm_num) (pow_nonneg hM 4), ← rpow_natCast M 4, ← rpow_mul hM,
      show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, rpow_one] at h1
  have hKpos : 0 < gaussianKahaneConst 2 := gaussianKahaneConst_pos (by norm_num)
  refine ⟨?_, hkah.1.trans hhi⟩
  rw [inv_mul_le_iff₀ hKpos]
  exact hlo.trans hkah.2

/-- **Integral column square function of an `L²(μ)`-orthonormal operator expansion:**
for `(h_i)` orthonormal in `Lp ℂ 2 μ` and `G(ξ) = ∑ i, h_i(ξ) • A_i`,
`integralColSquare G μ = colSquare A`. -/
theorem integralColSquare_sum_orthonormal {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {h : ι → Lp ℂ 2 μ} (hh : Orthonormal ℂ h) (A : ι → K →L[ℂ] K) :
    integralColSquare (fun ξ ↦ ∑ i : ι, (h i : α → ℂ) ξ • A i) μ = colSquare A := by
  classical
  rw [integralColSquare_def, colSquare_def]
  congr 1
  have hpt (ξ : α) :
      (adjoint (∑ i : ι, (h i : α → ℂ) ξ • A i)).comp
          (∑ j : ι, (h j : α → ℂ) ξ • A j) =
        ∑ i : ι, ∑ j : ι,
          (conj ((h i : α → ℂ) ξ) * (h j : α → ℂ) ξ) •
            ((adjoint (A i)).comp (A j)) := by
    rw [map_sum]; ext v
    simp only [comp_apply, sum_apply, smul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smulₛₗ, smul_apply, smul_smul, mul_comm]
  simp_rw [hpt]
  have hint_sc (i j : ι) :
      Integrable (fun ξ ↦ conj ((h i : α → ℂ) ξ) * (h j : α → ℂ) ξ) μ := by
    simpa only [RCLike.inner_apply'] using L2.integrable_inner (𝕜 := ℂ) (h i) (h j)
  have hint_op (i j : ι) : Integrable (fun ξ ↦
      (conj ((h i : α → ℂ) ξ) * (h j : α → ℂ) ξ) • ((adjoint (A i)).comp (A j))) μ :=
    (hint_sc i j).smul_const _
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_op i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint_op i j]
  have heval (j : ι) :
      ∫ ξ, conj ((h i : α → ℂ) ξ) * (h j : α → ℂ) ξ ∂μ =
        if i = j then 1 else 0 := by
    have hin :
        ⟪h i, h j⟫_ℂ = ∫ ξ, conj ((h i : α → ℂ) ξ) * (h j : α → ℂ) ξ ∂μ := by
      simpa only [RCLike.inner_apply'] using L2.inner_def (𝕜 := ℂ) (h i) (h j)
    rw [← hin, orthonormal_iff_ite.1 hh i j]
  simp_rw [integral_smul_const, heval]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (by simp)]
  simp

/-- **Integral row square function of an `L²(μ)`-orthonormal operator expansion:**
for `(h_i)` orthonormal in `Lp ℂ 2 μ` and `G(ξ) = ∑ i, h_i(ξ) • A_i`,
`integralRowSquare G μ = rowSquare A`. -/
theorem integralRowSquare_sum_orthonormal {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {h : ι → Lp ℂ 2 μ} (hh : Orthonormal ℂ h) (A : ι → K →L[ℂ] K) :
    integralRowSquare (fun ξ ↦ ∑ i : ι, (h i : α → ℂ) ξ • A i) μ = rowSquare A := by
  classical
  rw [integralRowSquare_def, rowSquare_def]
  congr 1
  have hpt (ξ : α) :
      (∑ i : ι, (h i : α → ℂ) ξ • A i).comp
          (adjoint (∑ j : ι, (h j : α → ℂ) ξ • A j)) =
        ∑ i : ι, ∑ j : ι,
          (conj ((h j : α → ℂ) ξ) * (h i : α → ℂ) ξ) •
            ((A i).comp (adjoint (A j))) := by
    rw [map_sum]; ext v
    simp only [comp_apply, sum_apply, smul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smulₛₗ, smul_apply, map_smul, smul_smul, mul_comm]
  simp_rw [hpt]
  have hint_sc (i j : ι) :
      Integrable (fun ξ ↦ conj ((h j : α → ℂ) ξ) * (h i : α → ℂ) ξ) μ := by
    simpa only [RCLike.inner_apply'] using L2.integrable_inner (𝕜 := ℂ) (h j) (h i)
  have hint_op (i j : ι) : Integrable (fun ξ ↦
      (conj ((h j : α → ℂ) ξ) * (h i : α → ℂ) ξ) • ((A i).comp (adjoint (A j)))) μ :=
    (hint_sc i j).smul_const _
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_op i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint_op i j]
  have heval (j : ι) :
      ∫ ξ, conj ((h j : α → ℂ) ξ) * (h i : α → ℂ) ξ ∂μ =
        if j = i then 1 else 0 := by
    have hin :
        ⟪h j, h i⟫_ℂ = ∫ ξ, conj ((h j : α → ℂ) ξ) * (h i : α → ℂ) ξ ∂μ := by
      simpa only [RCLike.inner_apply'] using L2.inner_def (𝕜 := ℂ) (h j) (h i)
    rw [← hin, orthonormal_iff_ite.1 hh j i]
  simp_rw [integral_smul_const, heval]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji]) (by simp)]
  simp

/-- **Integral `S^4` square-function equivalence.**
For an orthonormal family `(h_i)` in `L²(μ)` and coefficients `x_i ∈ S^4(K)`, let
`G(ξ) = ∑ i, h_i(ξ) • x_i`. Then the `γ(L²(μ), S^4(K))` norm of `∑ i, rankOne (h_i) (x_i)`
is two-sided equivalent to `max ‖integralColSquare G μ‖_{S^4} ‖integralRowSquare G μ‖_{S^4}`
with universal constants independent of `(α, μ)`, `K`, and `ι`. -/
theorem gammaNorm_eq_integralSquare_quartic {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {h : ι → Lp ℂ 2 μ} (hh : Orthonormal ℂ h)
    (x : ι → SchattenEnd ℂ K 4 (by norm_num)) :
    let G : α → K →L[ℂ] K :=
      fun ξ ↦ ∑ i : ι, (h i : α → ℂ) ξ • (x i).toContinuousLinearMap
    let T : GammaRadonifying (Lp ℂ 2 μ) (SchattenEnd ℂ K 4 (by norm_num)) :=
      ∑ i : ι, GammaRadonifying.rankOne (h i) (x i)
    (gaussianKahaneConst 2)⁻¹ *
        max ((OperatorIdealFamily.schatten ℂ 4 (by norm_num)).gauge
              (integralColSquare G μ)).toReal
            ((OperatorIdealFamily.schatten ℂ 4 (by norm_num)).gauge
              (integralRowSquare G μ)).toReal ≤ ‖T‖ ∧
    ‖T‖ ≤ (2 : ℝ) ^ (1 / (4 : ℝ)) *
        max ((OperatorIdealFamily.schatten ℂ 4 (by norm_num)).gauge
              (integralColSquare G μ)).toReal
            ((OperatorIdealFamily.schatten ℂ 4 (by norm_num)).gauge
              (integralRowSquare G μ)).toReal := by
  intro G T
  have hT : ‖T‖ = complexGaussianSecondMoment x :=
    GammaRadonifying.norm_sum_rankOne_orthonormal hh x
  rw [hT, integralColSquare_sum_orthonormal hh, integralRowSquare_sum_orthonormal hh]
  exact nck_quartic_bounds x

end QuarticNCK

/-! ### Section 2: First-Chaos Bessel Bounds, `p ≥ 2` Lower Bound, and Even-Integer NCK -/

section LoewnerAndEvenNCK

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma gauge_schatten_congr {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (h : p = q)
    (A : K →L[ℂ] K) :
    (OperatorIdealFamily.schatten ℂ p hp).gauge A =
      (OperatorIdealFamily.schatten ℂ q hq).gauge A := by
  subst h; rfl

/-- **Bessel Loewner bound for first Wiener chaos coefficients:**
for any `f ∈ L²(stdGaussian; S^p(K))` (`p ≥ 2`), setting `x_i = 𝔼[conj(γ_i) f]`, we have
`0 ≤ ∑ i, x_i† x_i ≤ 𝔼[f† f]` in Loewner order, hence `‖colSquare x‖_{S^p} ≤ ‖f‖_{L²(S^p)}`. -/
theorem firstChaos_colSquare_le_L2 {ι : Type*} [Fintype ι] {p : ℝ} (hp : 2 ≤ p)
    {f : EuclideanSpace ℝ (ι × Fin 2) → SchattenEnd ℂ K p (by linarith)}
    (hf : MemLp f 2 (stdGaussian (EuclideanSpace ℝ (ι × Fin 2)))) :
    let μ := stdGaussian (EuclideanSpace ℝ (ι × Fin 2))
    let x : ι → SchattenEnd ℂ K p (by linarith) :=
      fun i ↦ ∫ g, conj (circGauss g i) • f g ∂μ
    ((OperatorIdealFamily.schatten ℂ p (by linarith)).gauge
      (colSquare fun i ↦ (x i).toContinuousLinearMap)).toReal ≤
      (∫ g, ‖f g‖ ^ 2 ∂μ) ^ (1 / (2 : ℝ)) := by
  classical
  intro μ x
  have hp1 : 1 ≤ p := by linarith
  have hp2 : 1 ≤ p / 2 := by linarith
  have h2p2 : 2 * (p / 2) = p := by ring
  let gram : SchattenEnd ℂ K p hp1 → SchattenEnd ℂ K (p / 2) hp2 := fun A ↦
    ⟨(adjoint A.toContinuousLinearMap).comp A.toContinuousLinearMap, by
      rw [OperatorGauge.mem_finiteSubmodule, OperatorIdealFamily.operatorGauge_apply,
        gauge_schatten_adjoint_comp_self (p / 2) hp2,
        gauge_schatten_congr (by linarith) hp1 h2p2]
      exact ENNReal.pow_lt_top (gauge_lt_top_of_isSchatten A.mem_finiteSubmodule)⟩
  have hgram_norm (A : SchattenEnd ℂ K p hp1) : ‖gram A‖ = ‖A‖ ^ 2 := by
    rw [SchattenSpace.norm_def, SchattenSpace.norm_def]
    change ((OperatorIdealFamily.schatten ℂ (p / 2) hp2).gauge
      ((adjoint A.toContinuousLinearMap).comp A.toContinuousLinearMap)).toReal = _
    rw [gauge_schatten_adjoint_comp_self (p / 2) hp2,
      gauge_schatten_congr (by linarith) hp1 h2p2, ENNReal.toReal_pow]
  have hgram_cont : Continuous gram := by
    refine Metric.continuous_iff.2 fun A ε hε ↦ ?_
    set M : ℝ := 2 * ‖A‖ + 2
    refine ⟨min 1 (ε / M), lt_min one_pos (div_pos hε (by positivity)), fun B hBA ↦ ?_⟩
    have h1 : ‖B - A‖ < min 1 (ε / M) := by simpa [dist_eq_norm] using hBA
    have hB : ‖B‖ ≤ ‖A‖ + 1 := by
      have := norm_add_le (B - A) A; rw [sub_add_cancel] at this
      linarith [h1.le.trans (min_le_left _ _)]
    have hdiff : (gram B - gram A).toContinuousLinearMap =
        (adjoint (B - A).toContinuousLinearMap).comp B.toContinuousLinearMap +
        (adjoint A.toContinuousLinearMap).comp (B - A).toContinuousLinearMap := by
      ext v; simp [gram, OperatorGauge.Carrier.toContinuousLinearMap_sub, map_sub]
    have hholder (U V : SchattenEnd ℂ K p hp1) :
        ((OperatorIdealFamily.schatten ℂ (p / 2) hp2).gauge
          ((adjoint U.toContinuousLinearMap).comp V.toContinuousLinearMap)).toReal ≤ ‖U‖ * ‖V‖ := by
      have h := OperatorIdealFamily.gauge_schatten_comp_le (𝕜 := ℂ) hp1 hp1 hp2
        (by field_simp [show p ≠ 0 by linarith]; ring)
        (adjoint U.toContinuousLinearMap) V.toContinuousLinearMap
      rw [gauge_schatten_adjoint] at h
      have hU := gauge_lt_top_of_isSchatten U.mem_finiteSubmodule
      have hV := gauge_lt_top_of_isSchatten V.mem_finiteSubmodule
      rw [SchattenSpace.norm_def, SchattenSpace.norm_def, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hU.ne hV.ne) h
    rw [dist_eq_norm, SchattenSpace.norm_def, hdiff]
    have htri := (OperatorIdealFamily.schatten ℂ (p / 2) hp2).gauge_add_le
      ((adjoint (B - A).toContinuousLinearMap).comp B.toContinuousLinearMap)
      ((adjoint A.toContinuousLinearMap).comp (B - A).toContinuousLinearMap)
    have hfin1 : (OperatorIdealFamily.schatten ℂ (p / 2) hp2).gauge
        ((adjoint (B - A).toContinuousLinearMap).comp B.toContinuousLinearMap) ≠ ∞ :=
      (gauge_lt_top_of_isSchatten
        (OperatorIdealFamily.comp_mem_finiteSubmodule_schatten hp1 hp1 hp2
          (by field_simp [show p ≠ 0 by linarith]; ring)
          (adjoint_mem_schatten (B - A).mem_finiteSubmodule) B.mem_finiteSubmodule)).ne
    have hfin2 : (OperatorIdealFamily.schatten ℂ (p / 2) hp2).gauge
        ((adjoint A.toContinuousLinearMap).comp (B - A).toContinuousLinearMap) ≠ ∞ :=
      (gauge_lt_top_of_isSchatten
        (OperatorIdealFamily.comp_mem_finiteSubmodule_schatten hp1 hp1 hp2
          (by field_simp [show p ≠ 0 by linarith]; ring)
          (adjoint_mem_schatten A.mem_finiteSubmodule) (B - A).mem_finiteSubmodule)).ne
    calc ((OperatorIdealFamily.schatten ℂ (p / 2) hp2).gauge _).toReal
        ≤ ((OperatorIdealFamily.schatten ℂ (p / 2) hp2).gauge
            ((adjoint (B - A).toContinuousLinearMap).comp B.toContinuousLinearMap)).toReal +
          ((OperatorIdealFamily.schatten ℂ (p / 2) hp2).gauge
            ((adjoint A.toContinuousLinearMap).comp (B - A).toContinuousLinearMap)).toReal := by
          rw [← ENNReal.toReal_add hfin1 hfin2]
          exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin1, hfin2⟩) htri
      _ ≤ ‖B - A‖ * ‖B‖ + ‖A‖ * ‖B - A‖ := add_le_add (hholder _ _) (hholder _ _)
      _ ≤ (‖A‖ + 1 + ‖A‖) * ‖B - A‖ := by nlinarith [norm_nonneg (B - A)]
      _ < M * (ε / M) := by
          have hlt := lt_of_lt_of_le h1 (min_le_right _ _)
          have hMpos : 0 < M := by positivity
          have : ‖A‖ + 1 + ‖A‖ ≤ M := by dsimp [M]; linarith
          calc (‖A‖ + 1 + ‖A‖) * ‖B - A‖ ≤ M * ‖B - A‖ :=
                mul_le_mul_of_nonneg_right this (norm_nonneg _)
            _ < M * (ε / M) := mul_lt_mul_of_pos_left hlt hMpos
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hgram_int : Integrable (fun g ↦ gram (f g)) μ := by
    have hnorm2 : Integrable (fun g ↦ ‖f g‖ ^ 2) μ := hf.integrable_norm_pow two_ne_zero
    exact hnorm2.mono' (hgram_cont.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (Eventually.of_forall fun g ↦ by rw [hgram_norm])
  set B_op : K →L[ℂ] K := (∫ g, gram (f g) ∂μ).toContinuousLinearMap
  let ι_p2 : SchattenEnd ℂ K (p / 2) hp2 →L[ℂ] (K →L[ℂ] K) :=
    OperatorGauge.Carrier.toContinuousLinearMapL _
  let ι_p : SchattenEnd ℂ K p hp1 →L[ℂ] (K →L[ℂ] K) :=
    OperatorGauge.Carrier.toContinuousLinearMapL _
  have hB_eq : B_op = ∫ g, (adjoint (f g).toContinuousLinearMap).comp
      (f g).toContinuousLinearMap ∂μ := by
    simpa [B_op, ι_p2, gram] using (ι_p2.integral_comp_comm hgram_int).symm
  have hloewner :
      (∑ i, (adjoint (x i).toContinuousLinearMap).comp (x i).toContinuousLinearMap) ≤ B_op := by
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff]
    have hgi : Integrable (fun g ↦ (adjoint (f g).toContinuousLinearMap).comp
        (f g).toContinuousLinearMap) μ := by
      simpa [ι_p2, gram] using ι_p2.integrable_comp hgram_int
    have hsymm : ∀ u v : K, ⟪(B_op - ∑ i, (adjoint (x i).toContinuousLinearMap).comp
        (x i).toContinuousLinearMap) u, v⟫_ℂ =
        ⟪u, (B_op - ∑ i, (adjoint (x i).toContinuousLinearMap).comp
          (x i).toContinuousLinearMap) v⟫_ℂ := by
      have hB_pos : 0 ≤ B_op := by
        rw [hB_eq]
        set Iop : K →L[ℂ] K := ∫ g, (adjoint (f g).toContinuousLinearMap).comp
          (f g).toContinuousLinearMap ∂μ
        let L (u v : K) : (K →L[ℂ] K) →L[ℂ] ℂ := (innerSL ℂ v).comp (apply ℂ K u)
        rw [nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
        refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
        · have hconj : conj (L u v Iop) = L v u Iop := by
            rw [← (L u v).integral_comp_comm hgi, ← (L v u).integral_comp_comm hgi]
            change Complex.conjCLE.toContinuousLinearMap (∫ g, L u v _ ∂μ) = _
            rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
              ((L u v).integrable_comp hgi)]
            exact integral_congr_ae (.of_forall fun g ↦ by
              simp [L, inner_conj_symm, adjoint_inner_right])
          change ⟪Iop u, v⟫_ℂ = ⟪u, Iop v⟫_ℂ
          rw [← inner_conj_symm]; simpa [L] using hconj
        · have hrew : ∀ g, L u u ((adjoint (f g).toContinuousLinearMap).comp
              (f g).toContinuousLinearMap) = ((‖(f g).toContinuousLinearMap u‖ ^ 2 : ℝ) : ℂ) :=
            fun g ↦ by simp [L, adjoint_inner_right, inner_self_eq_norm_sq_to_K]
          have hC : ⟪Iop u, u⟫_ℂ =
              ((∫ g, ‖(f g).toContinuousLinearMap u‖ ^ 2 ∂μ : ℝ) : ℂ) := by
            rw [← inner_conj_symm, show ⟪u, Iop u⟫_ℂ = L u u Iop from rfl,
              ← (L u u).integral_comp_comm hgi]
            simp_rw [hrew]
            rw [show (∫ g, ((‖(f g).toContinuousLinearMap u‖ ^ 2 : ℝ) : ℂ) ∂μ) =
              ((∫ g, ‖(f g).toContinuousLinearMap u‖ ^ 2 ∂μ : ℝ) : ℂ) from integral_ofReal,
              Complex.conj_ofReal]
          rw [hC, Complex.zero_le_real]; exact integral_nonneg fun _ ↦ sq_nonneg _
      have hS_pos : (∑ i, (adjoint (x i).toContinuousLinearMap).comp
          (x i).toContinuousLinearMap).IsPositive :=
        nonneg_iff_isPositive.1 (Finset.sum_nonneg fun _ _ ↦
          nonneg_iff_isPositive.2 (isPositive_adjoint_comp_self _))
      intro u v
      simp only [sub_apply, inner_sub_left, inner_sub_right]
      have hBs : ⟪B_op u, v⟫_ℂ = ⟪u, B_op v⟫_ℂ := (nonneg_iff_isPositive.1 hB_pos).isSymmetric u v
      have hSs : ⟪(∑ i, (adjoint (x i).toContinuousLinearMap).comp
          (x i).toContinuousLinearMap) u, v⟫_ℂ =
          ⟪u, (∑ i, (adjoint (x i).toContinuousLinearMap).comp
            (x i).toContinuousLinearMap) v⟫_ℂ := hS_pos.isSymmetric u v
      rw [hBs, hSs]
    refine ⟨hsymm, fun u ↦ ?_⟩
    have h221 : ENNReal.HolderTriple 2 2 1 := ⟨by rw [ENNReal.inv_two_add_inv_two, inv_one]⟩
    let ev : SchattenEnd ℂ K p hp1 →L[ℂ] K := (apply ℂ K u).comp ι_p
    have hfv_mem : MemLp (fun g ↦ (f g).toContinuousLinearMap u) 2 μ := by
      have h := ev.comp_memLp' hf
      simpa only [Function.comp_def, ev, comp_apply, apply_apply, ι_p,
        OperatorGauge.Carrier.toContinuousLinearMapL_apply] using h
    have hBu : ⟪B_op u, u⟫_ℂ = ((∫ g, ‖(f g).toContinuousLinearMap u‖ ^ 2 ∂μ : ℝ) : ℂ) := by
      rw [hB_eq]
      set Iop : K →L[ℂ] K := ∫ g, (adjoint (f g).toContinuousLinearMap).comp
        (f g).toContinuousLinearMap ∂μ
      let L : (K →L[ℂ] K) →L[ℂ] ℂ := (innerSL ℂ u).comp (apply ℂ K u)
      have hrew : ∀ g, L ((adjoint (f g).toContinuousLinearMap).comp
          (f g).toContinuousLinearMap) = ((‖(f g).toContinuousLinearMap u‖ ^ 2 : ℝ) : ℂ) :=
        fun g ↦ by simp [L, adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      rw [← inner_conj_symm, show ⟪u, Iop u⟫_ℂ = L Iop from rfl,
        ← L.integral_comp_comm hgi]
      simp_rw [hrew]
      rw [show (∫ g, ((‖(f g).toContinuousLinearMap u‖ ^ 2 : ℝ) : ℂ) ∂μ) =
        ((∫ g, ‖(f g).toContinuousLinearMap u‖ ^ 2 ∂μ : ℝ) : ℂ) from integral_ofReal,
        Complex.conj_ofReal]
    have hxu (i : ι) : (x i).toContinuousLinearMap u =
        ∫ g, conj (circGauss g i) • (f g).toContinuousLinearMap u ∂μ := by
      have hmc : MemLp (fun g ↦ conj (circGauss g i)) 2 μ :=
        Complex.conjCLE.toContinuousLinearMap.comp_memLp' (memLp_circGauss i 2 (by simp))
      have hfi : Integrable (fun g ↦ conj (circGauss g i) • f g) μ :=
        memLp_one_iff_integrable.1 (hmc.smul hf (hpqr := h221))
      have hc := (ev.integral_comp_comm hfi).symm
      simpa only [x, ev, comp_apply, apply_apply, ι_p,
        OperatorGauge.Carrier.toContinuousLinearMapL_apply, map_smul] using hc
    have hSu : ⟪(∑ i, (adjoint (x i).toContinuousLinearMap).comp
        (x i).toContinuousLinearMap) u, u⟫_ℂ =
        ((∑ i, ‖(x i).toContinuousLinearMap u‖ ^ 2 : ℝ) : ℂ) := by
      simp only [FunLike.coe_sum, Finset.sum_apply, sum_inner, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [comp_apply, adjoint_inner_left, inner_self_eq_norm_sq_to_K]; norm_cast
    have hbessel : ∑ i, ‖(x i).toContinuousLinearMap u‖ ^ 2 ≤
        ∫ g, ‖(f g).toContinuousLinearMap u‖ ^ 2 ∂μ := by
      set v_i : ι → K := fun i ↦ (x i).toContinuousLinearMap u
      have hsq_nn : 0 ≤ ∫ g, ‖(f g).toContinuousLinearMap u - ∑ i, circGauss g i • v_i i‖ ^ 2 ∂μ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hexp (g : EuclideanSpace ℝ (ι × Fin 2)) :
          ‖(f g).toContinuousLinearMap u - ∑ i, circGauss g i • v_i i‖ ^ 2 =
            ‖(f g).toContinuousLinearMap u‖ ^ 2
              - 2 * (∑ i, ⟪circGauss g i • v_i i, (f g).toContinuousLinearMap u⟫_ℂ).re
              + ∑ i, ∑ j, (conj (circGauss g i) * circGauss g j * ⟪v_i i, v_i j⟫_ℂ).re := by
        rw [norm_sub_sq (𝕜 := ℂ),
          show RCLike.re ⟪(f g).toContinuousLinearMap u, ∑ i, circGauss g i • v_i i⟫_ℂ =
            (∑ i, ⟪circGauss g i • v_i i, (f g).toContinuousLinearMap u⟫_ℂ).re by
            rw [← inner_conj_symm, RCLike.re_eq_complex_re, Complex.conj_re, sum_inner],
          show ‖∑ i, circGauss g i • v_i i‖ ^ 2 =
            (⟪∑ i, circGauss g i • v_i i, ∑ j, circGauss g j • v_i j⟫_ℂ).re from by
            simpa [RCLike.re_eq_complex_re] using (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm,
          sum_inner]
        have h2 : (∑ i, ⟪circGauss g i • v_i i, ∑ j, circGauss g j • v_i j⟫_ℂ).re =
            ∑ i, ∑ j, (conj (circGauss g i) * circGauss g j * ⟪v_i i, v_i j⟫_ℂ).re := by
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [inner_smul_left, inner_smul_right]; ring_nf
        rw [h2]
      have hint_fv : Integrable (fun g ↦ ‖(f g).toContinuousLinearMap u‖ ^ 2) μ :=
        hfv_mem.integrable_norm_pow two_ne_zero
      have hint_cross (i : ι) : Integrable (fun g ↦
          ⟪circGauss g i • v_i i, (f g).toContinuousLinearMap u⟫_ℂ) μ := by
        have hmc : MemLp (fun g ↦ conj (circGauss g i)) 2 μ :=
          Complex.conjCLE.toContinuousLinearMap.comp_memLp' (memLp_circGauss i 2 (by simp))
        have hfi : Integrable (fun g ↦ conj (circGauss g i) • (f g).toContinuousLinearMap u) μ :=
          memLp_one_iff_integrable.1 (hmc.smul hfv_mem (hpqr := h221))
        exact ((innerSL ℂ (v_i i)).integrable_comp hfi).congr (.of_forall fun g ↦ by
          simp [inner_smul_left])
      have hint_cross_re : Integrable (fun g ↦
          2 * (∑ i, ⟪circGauss g i • v_i i, (f g).toContinuousLinearMap u⟫_ℂ).re) μ :=
        (Complex.reCLM.integrable_comp
          (integrable_finsetSum Finset.univ fun i _ ↦ hint_cross i)).const_mul 2
      have hint_diag (i j : ι) : Integrable (fun g ↦
          (conj (circGauss g i) * circGauss g j * ⟪v_i i, v_i j⟫_ℂ).re) μ := by
        have hmc : MemLp (fun g ↦ conj (circGauss g i)) 2 μ :=
          Complex.conjCLE.toContinuousLinearMap.comp_memLp' (memLp_circGauss i 2 (by simp))
        exact Complex.reCLM.integrable_comp
          ((hmc.integrable_mul (memLp_circGauss j 2 (by simp))).mul_const _)
      have hI_cross :
          ∫ g, 2 * (∑ i, ⟪circGauss g i • v_i i, (f g).toContinuousLinearMap u⟫_ℂ).re ∂μ =
            2 * ∑ i, ‖v_i i‖ ^ 2 := by
        rw [integral_const_mul]; congr 1
        have h1 := Complex.reCLM.integral_comp_comm
          (integrable_finsetSum Finset.univ fun i _ ↦ hint_cross i)
        change ∫ g,
          Complex.reCLM (∑ i, ⟪circGauss g i • v_i i, (f g).toContinuousLinearMap u⟫_ℂ) ∂μ = _
        rw [h1, integral_finsetSum _ fun i _ ↦ hint_cross i, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hmc : MemLp (fun g ↦ conj (circGauss g i)) 2 μ :=
          Complex.conjCLE.toContinuousLinearMap.comp_memLp' (memLp_circGauss i 2 (by simp))
        have hfi : Integrable (fun g ↦ conj (circGauss g i) • (f g).toContinuousLinearMap u) μ :=
          memLp_one_iff_integrable.1 (hmc.smul hfv_mem (hpqr := h221))
        have hval : ∫ g, ⟪circGauss g i • v_i i, (f g).toContinuousLinearMap u⟫_ℂ ∂μ =
            ⟪v_i i, v_i i⟫_ℂ := by
          have hrew : ∀ g, ⟪circGauss g i • v_i i, (f g).toContinuousLinearMap u⟫_ℂ =
              innerSL ℂ (v_i i) (conj (circGauss g i) • (f g).toContinuousLinearMap u) :=
            fun g ↦ by simp [inner_smul_left]
          simp_rw [hrew]; rw [(innerSL ℂ (v_i i)).integral_comp_comm hfi, ← hxu i]; rfl
        change (∫ g, ⟪circGauss g i • v_i i, (f g).toContinuousLinearMap u⟫_ℂ ∂μ).re = _
        rw [hval, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
          ← Complex.ofReal_pow, Complex.ofReal_re]
      have hI_diag :
          ∫ g, (∑ i, ∑ j, (conj (circGauss g i) * circGauss g j * ⟪v_i i, v_i j⟫_ℂ).re) ∂μ =
            ∑ i, ‖v_i i‖ ^ 2 := by
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_diag i j]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum _ fun j _ ↦ hint_diag i j]
        have hterm (j : ι) :
            ∫ g, (conj (circGauss g i) * circGauss g j * ⟪v_i i, v_i j⟫_ℂ).re ∂μ =
              if i = j then ‖v_i i‖ ^ 2 else 0 := by
          have hmc : MemLp (fun g ↦ conj (circGauss g i)) 2 μ :=
            Complex.conjCLE.toContinuousLinearMap.comp_memLp' (memLp_circGauss i 2 (by simp))
          have hprod : Integrable (fun g ↦
              conj (circGauss g i) * circGauss g j * ⟪v_i i, v_i j⟫_ℂ) μ :=
            (hmc.integrable_mul (memLp_circGauss j 2 (by simp))).mul_const _
          change ∫ g, Complex.reCLM (conj (circGauss g i) * circGauss g j * ⟪v_i i, v_i j⟫_ℂ) ∂μ = _
          rw [Complex.reCLM.integral_comp_comm hprod, integral_mul_const,
            integral_conj_circGauss_mul]
          by_cases hij : i = j
          · subst hij; simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
          · simp [hij]
        simp_rw [hterm]
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (by simp)]
        simp
      have hint_D : Integrable (fun g ↦
          ∑ i, ∑ j, (conj (circGauss g i) * circGauss g j * ⟪v_i i, v_i j⟫_ℂ).re) μ :=
        integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_diag i j
      have hint_L : Integrable (fun g ↦
          ‖(f g).toContinuousLinearMap u‖ ^ 2 -
            2 * (∑ i, ⟪circGauss g i • v_i i, (f g).toContinuousLinearMap u⟫_ℂ).re) μ :=
        hint_fv.sub hint_cross_re
      simp_rw [hexp] at hsq_nn
      rw [integral_add hint_L hint_D, integral_sub hint_fv hint_cross_re,
        hI_cross, hI_diag] at hsq_nn
      linarith
    simp only [sub_apply, inner_sub_left, hBu, hSu, ← Complex.ofReal_sub, Complex.zero_le_real,
      sub_nonneg]
    exact hbessel
  have hS_nn : 0 ≤ ∑ i, (adjoint (x i).toContinuousLinearMap).comp (x i).toContinuousLinearMap :=
    Finset.sum_nonneg fun _ _ ↦ nonneg_iff_isPositive.2 (isPositive_adjoint_comp_self _)
  have hmono := gauge_schatten_mono_of_nonneg hp2 hS_nn hloewner
  have hB_fin : (OperatorIdealFamily.schatten ℂ (p / 2) hp2).gauge B_op ≠ ∞ :=
    (gauge_lt_top_of_isSchatten (∫ g, gram (f g) ∂μ).mem_finiteSubmodule).ne
  have hC_sq : ((OperatorIdealFamily.schatten ℂ p hp1).gauge
      (colSquare fun i ↦ (x i).toContinuousLinearMap)).toReal ^ 2 ≤
      ∫ g, ‖f g‖ ^ 2 ∂μ := by
    rw [← ENNReal.toReal_pow, gauge_schatten_colSquare_sq hp]
    calc ((OperatorIdealFamily.schatten ℂ (p / 2) hp2).gauge
            (∑ i, (adjoint (x i).toContinuousLinearMap).comp (x i).toContinuousLinearMap)).toReal
        ≤ ((OperatorIdealFamily.schatten ℂ (p / 2) hp2).gauge B_op).toReal :=
          ENNReal.toReal_mono hB_fin hmono
      _ = ‖∫ g, gram (f g) ∂μ‖ := (SchattenSpace.norm_def _).symm
      _ ≤ ∫ g, ‖gram (f g)‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ g, ‖f g‖ ^ 2 ∂μ := by simp_rw [hgram_norm]
  have hroot := rpow_le_rpow (sq_nonneg _) hC_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rwa [← rpow_natCast _ 2, ← rpow_mul ENNReal.toReal_nonneg,
    show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, rpow_one] at hroot

/-- **Symmetric row version of `firstChaos_colSquare_le_L2`.** -/
theorem firstChaos_rowSquare_le_L2 {ι : Type*} [Fintype ι] {p : ℝ} (hp : 2 ≤ p)
    {f : EuclideanSpace ℝ (ι × Fin 2) → SchattenEnd ℂ K p (by linarith)}
    (hf : MemLp f 2 (stdGaussian (EuclideanSpace ℝ (ι × Fin 2)))) :
    let μ := stdGaussian (EuclideanSpace ℝ (ι × Fin 2))
    let x : ι → SchattenEnd ℂ K p (by linarith) :=
      fun i ↦ ∫ g, conj (circGauss g i) • f g ∂μ
    ((OperatorIdealFamily.schatten ℂ p (by linarith)).gauge
      (rowSquare fun i ↦ (x i).toContinuousLinearMap)).toReal ≤
      (∫ g, ‖f g‖ ^ 2 ∂μ) ^ (1 / (2 : ℝ)) := by
  intro μ x
  let flip : EuclideanSpace ℝ (ι × Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι × Fin 2) :=
    { toFun g := WithLp.toLp 2 fun q : ι × Fin 2 ↦ if q.2 = 0 then g q else -g q
      invFun g := WithLp.toLp 2 fun q : ι × Fin 2 ↦ if q.2 = 0 then g q else -g q
      left_inv g := by
        ext q
        change (if q.2 = 0 then (if q.2 = 0 then g q else -g q)
          else -(if q.2 = 0 then g q else -g q)) = g q
        split_ifs <;> simp
      right_inv g := by
        ext q
        change (if q.2 = 0 then (if q.2 = 0 then g q else -g q)
          else -(if q.2 = 0 then g q else -g q)) = g q
        split_ifs <;> simp
      map_add' g₁ g₂ := by
        ext q
        change (if q.2 = 0 then g₁ q + g₂ q else -(g₁ q + g₂ q)) =
          (if q.2 = 0 then g₁ q else -g₁ q) + (if q.2 = 0 then g₂ q else -g₂ q)
        split_ifs <;> ring
      map_smul' c g := by
        ext q
        change (if q.2 = 0 then c * g q else -(c * g q)) =
          c * (if q.2 = 0 then g q else -g q)
        split_ifs <;> ring
      norm_map' g := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        change ‖if q.2 = 0 then g q else -g q‖ ^ 2 = ‖g q‖ ^ 2
        split_ifs <;> simp }
  have hflip_map : μ.map flip = μ := stdGaussian_map flip
  have hflip_circ (g : EuclideanSpace ℝ (ι × Fin 2)) (i : ι) :
      circGauss (flip g) i = conj (circGauss g i) := by
    simp only [circGauss_def, flip, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_neg]
    ring
  let adjMap : SchattenEnd ℂ K p (by linarith) →ₗᵢ[ℝ] SchattenEnd ℂ K p (by linarith) :=
    { toFun A := A.adjoint
      map_add' A B := by ext v; simp [OperatorGauge.Carrier.toContinuousLinearMap_add]
      map_smul' c A := by
        ext v
        rw [SchattenSpace.toContinuousLinearMap_adjoint, RingHom.id_apply,
          show (c • A).toContinuousLinearMap = (c : ℂ) • A.toContinuousLinearMap from rfl,
          show (c • A.adjoint).toContinuousLinearMap =
            (c : ℂ) • A.adjoint.toContinuousLinearMap from rfl,
          SchattenSpace.toContinuousLinearMap_adjoint, map_smulₛₗ, Complex.conj_ofReal]
      norm_map' A := SchattenSpace.norm_adjoint A }
  let f' : EuclideanSpace ℝ (ι × Fin 2) → SchattenEnd ℂ K p (by linarith) :=
    fun g ↦ adjMap (f (flip g))
  have hf'_mem : MemLp f' 2 μ := by
    have hcomp : MemLp (f ∘ flip) 2 μ := by
      have hm : MemLp f 2 (μ.map flip) := hflip_map.symm ▸ hf
      exact hm.comp_of_map flip.continuous.aemeasurable
    exact adjMap.toContinuousLinearMap.comp_memLp' hcomp
  have hx'_eq (i : ι) : (∫ g, conj (circGauss g i) • f' g ∂μ) = (x i).adjoint := by
    have h221 : ENNReal.HolderTriple 2 2 1 := ⟨by rw [ENNReal.inv_two_add_inv_two, inv_one]⟩
    have hmc : MemLp (fun g ↦ conj (circGauss g i)) 2 μ :=
      Complex.conjCLE.toContinuousLinearMap.comp_memLp' (memLp_circGauss i 2 (by simp))
    have hfi : Integrable (fun g ↦ conj (circGauss g i) • f g) μ :=
      memLp_one_iff_integrable.1 (hmc.smul hf (hpqr := h221))
    have hcomm : (x i).adjoint = ∫ g, adjMap (conj (circGauss g i) • f g) ∂μ :=
      (adjMap.toContinuousLinearMap.integral_comp_comm hfi).symm
    rw [hcomm]
    have hmeas :
        AEStronglyMeasurable (fun g ↦ adjMap (conj (circGauss g i) • f g)) (μ.map flip) := by
      rw [hflip_map]; exact (adjMap.toContinuousLinearMap.integrable_comp hfi).aestronglyMeasurable
    conv_rhs => rw [← hflip_map, integral_map flip.continuous.aemeasurable hmeas]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    ext v
    rw [OperatorGauge.Carrier.toContinuousLinearMap_smul]
    change (conj (circGauss g i) • (f (flip g)).adjoint.toContinuousLinearMap) v =
      (conj (circGauss (flip g) i) • f (flip g)).adjoint.toContinuousLinearMap v
    rw [SchattenSpace.toContinuousLinearMap_adjoint, SchattenSpace.toContinuousLinearMap_adjoint,
      OperatorGauge.Carrier.toContinuousLinearMap_smul, map_smulₛₗ, hflip_circ,
      Complex.conj_conj]
  have hnorm_eq : ∫ g, ‖f' g‖ ^ 2 ∂μ = ∫ g, ‖f g‖ ^ 2 ∂μ := by
    have hmeas : AEStronglyMeasurable (fun g ↦ ‖f g‖ ^ 2) (μ.map flip) := by
      rw [hflip_map]; exact (hf.integrable_norm_pow two_ne_zero).aestronglyMeasurable
    conv_rhs => rw [← hflip_map, integral_map flip.continuous.aemeasurable hmeas]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    simp [f', adjMap.norm_map]
  have hcol := firstChaos_colSquare_le_L2 hp hf'_mem
  change ((OperatorIdealFamily.schatten ℂ p _).gauge
    (colSquare fun i ↦ (∫ g, conj (circGauss g i) • f' g ∂μ).toContinuousLinearMap)).toReal ≤
    (∫ g, ‖f' g‖ ^ 2 ∂μ) ^ (1 / (2 : ℝ)) at hcol
  simp_rw [hx'_eq, SchattenSpace.toContinuousLinearMap_adjoint] at hcol
  rwa [rowSquare_eq_colSquare_adjoint, ← hnorm_eq]

/-- **Universal `p ≥ 2` row/column lower bound:**
for every `2 ≤ p < ∞` and finite family `x : ι → SchattenEnd ℂ K p`,
`max ‖colSquare x‖_{S^p} ‖rowSquare x‖_{S^p} ≤ complexGaussianSecondMoment x`. -/
theorem nck_ge_two_lower {ι : Type*} [Fintype ι] {p : ℝ} (hp : 2 ≤ p)
    (x : ι → SchattenEnd ℂ K p (by linarith)) :
    max ((OperatorIdealFamily.schatten ℂ p (by linarith)).gauge
          (colSquare fun i ↦ (x i).toContinuousLinearMap)).toReal
        ((OperatorIdealFamily.schatten ℂ p (by linarith)).gauge
          (rowSquare fun i ↦ (x i).toContinuousLinearMap)).toReal ≤
      complexGaussianSecondMoment x := by
  classical
  set μ := stdGaussian (EuclideanSpace ℝ (ι × Fin 2))
  let f : EuclideanSpace ℝ (ι × Fin 2) → SchattenEnd ℂ K p (by linarith) :=
    fun g ↦ ∑ i, circGauss g i • x i
  have hf_mem : MemLp f 2 μ :=
    memLp_finsetSum Finset.univ fun i _ ↦
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (x i)).comp_memLp' (memLp_circGauss i 2 (by simp))
  have hfx (i : ι) : (∫ g, conj (circGauss g i) • f g ∂μ) = x i := by
    have hint (j : ι) : Integrable (fun g ↦ (conj (circGauss g i) * circGauss g j) • x j) μ :=
      ((Complex.conjCLE.toContinuousLinearMap.comp_memLp'
        (memLp_circGauss i 2 (by simp))).integrable_mul
        (memLp_circGauss j 2 (by simp))).smul_const (x j)
    have hrew (g : EuclideanSpace ℝ (ι × Fin 2)) :
        conj (circGauss g i) • f g = ∑ j, (conj (circGauss g i) * circGauss g j) • x j := by
      simp only [f, Finset.smul_sum, smul_smul]
    simp_rw [hrew]
    rw [integral_finsetSum _ fun j _ ↦ hint j]
    rw [Finset.sum_eq_single i]
    · rw [integral_smul_const, integral_conj_circGauss_mul]; simp
    · intro j _ hji; rw [integral_smul_const, integral_conj_circGauss_mul]; simp [hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hL2 : (∫ g, ‖f g‖ ^ 2 ∂μ) ^ (1 / (2 : ℝ)) = complexGaussianSecondMoment x := by
    rw [← Real.sqrt_eq_rpow]
    have hsq := complexGaussianSecondMoment_sq x
    simp_rw [← circGauss_def] at hsq
    rw [← hsq, Real.sqrt_sq (complexGaussianSecondMoment_nonneg x)]
  refine max_le ?_ ?_
  · have h := firstChaos_colSquare_le_L2 hp hf_mem
    change ((OperatorIdealFamily.schatten ℂ p _).gauge
      (colSquare fun i ↦ (∫ g, conj (circGauss g i) • f g ∂μ).toContinuousLinearMap)).toReal ≤
      (∫ g, ‖f g‖ ^ 2 ∂μ) ^ (1 / (2 : ℝ)) at h
    simpa only [hfx, hL2] using h
  · have h := firstChaos_rowSquare_le_L2 hp hf_mem
    change ((OperatorIdealFamily.schatten ℂ p _).gauge
      (rowSquare fun i ↦ (∫ g, conj (circGauss g i) • f g ∂μ).toContinuousLinearMap)).toReal ≤
      (∫ g, ‖f g‖ ^ 2 ∂μ) ^ (1 / (2 : ℝ)) at h
    simpa only [hfx, hL2] using h

/-- **Two-sided even-integer noncommutative Khintchine inequalities.**
For every integer `m ≥ 1` and finite family `x : ι → SchattenEnd ℂ K (2 * (m : ℝ))`, both the
`(2 * m)`-th circular complex Gaussian moment and `complexGaussianSecondMoment x` are bounded
below by `max ‖colSquare x‖_{S^{2m}} ‖rowSquare x‖_{S^{2m}}` and bounded above by `√m` times the
same maximum. -/
theorem nck_even_bounds {ι : Type*} [Fintype ι] (m : ℕ) (hm : 1 ≤ m)
    (x : ι → SchattenEnd ℂ K (2 * (m : ℝ)) (by
      have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith)) :
    let hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    let h2m : (1 : ℝ) ≤ 2 * (m : ℝ) := by linarith
    let M : ℝ :=
      max ((OperatorIdealFamily.schatten ℂ (2 * (m : ℝ)) h2m).gauge
            (colSquare fun i ↦ (x i).toContinuousLinearMap)).toReal
          ((OperatorIdealFamily.schatten ℂ (2 * (m : ℝ)) h2m).gauge
            (rowSquare fun i ↦ (x i).toContinuousLinearMap)).toReal
    (M ≤ (∫ g : EuclideanSpace ℝ (ι × Fin 2), ‖∑ i : ι, circGauss g i • x i‖ ^ (2 * m)
            ∂stdGaussian (EuclideanSpace ℝ (ι × Fin 2))) ^ (1 / (2 * (m : ℝ))) ∧
      (∫ g : EuclideanSpace ℝ (ι × Fin 2), ‖∑ i : ι, circGauss g i • x i‖ ^ (2 * m)
            ∂stdGaussian (EuclideanSpace ℝ (ι × Fin 2))) ^ (1 / (2 * (m : ℝ))) ≤
        √(m : ℝ) * M) ∧
    (M ≤ complexGaussianSecondMoment x ∧
      complexGaussianSecondMoment x ≤ √(m : ℝ) * M) := by
  intro hmR h2m M
  have h2m_ge2 : (2 : ℝ) ≤ 2 * (m : ℝ) := by linarith
  have hlow : M ≤ complexGaussianSecondMoment x := nck_ge_two_lower h2m_ge2 x
  have hmono : complexGaussianSecondMoment x ≤
      (∫ g : EuclideanSpace ℝ (ι × Fin 2), ‖∑ i : ι, circGauss g i • x i‖ ^ (2 * m)
        ∂stdGaussian (EuclideanSpace ℝ (ι × Fin 2))) ^ (1 / (2 * (m : ℝ))) :=
    (complexGaussian_kahane_even x hm).1
  have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; rfl
  have hm2 : (1 : ℝ) ≤ (2 * m : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * m)
  have hup : (∫ g : EuclideanSpace ℝ (ι × Fin 2), ‖∑ i : ι, circGauss g i • x i‖ ^ (2 * m)
        ∂stdGaussian (EuclideanSpace ℝ (ι × Fin 2))) ^ (1 / (2 * (m : ℝ))) ≤
      √(m : ℝ) * M := by
    let y : ι → SchattenEnd ℂ K (2 * m : ℕ) hm2 := fun i ↦
      ⟨(x i).toContinuousLinearMap, by
        rw [OperatorGauge.mem_finiteSubmodule, OperatorIdealFamily.operatorGauge_apply,
          gauge_schatten_congr hm2 h2m hcast]
        exact gauge_lt_top_of_isSchatten (x i).mem_finiteSubmodule⟩
    have hupper := nck_even_upper m hm y
    dsimp only at hupper
    have hnorm_eq (g : EuclideanSpace ℝ (ι × Fin 2)) :
        ‖∑ i : ι, circGauss g i • y i‖ = ‖∑ i : ι, circGauss g i • x i‖ := by
      let L₁ := OperatorGauge.Carrier.toContinuousLinearMapL
        ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).operatorGauge K K)
      let L₂ := OperatorGauge.Carrier.toContinuousLinearMapL
        ((OperatorIdealFamily.schatten ℂ (2 * (m : ℝ)) h2m).operatorGauge K K)
      have hclm₁ : (∑ i : ι, circGauss g i • y i).toContinuousLinearMap =
          ∑ i : ι, circGauss g i • (x i).toContinuousLinearMap := by
        have h := map_sum L₁ (fun i ↦ circGauss g i • y i) Finset.univ
        simpa only [L₁, OperatorGauge.Carrier.toContinuousLinearMapL_apply,
          OperatorGauge.Carrier.toContinuousLinearMap_smul, y] using h
      have hclm₂ : (∑ i : ι, circGauss g i • x i).toContinuousLinearMap =
          ∑ i : ι, circGauss g i • (x i).toContinuousLinearMap := by
        have h := map_sum L₂ (fun i ↦ circGauss g i • x i) Finset.univ
        simpa only [L₂, OperatorGauge.Carrier.toContinuousLinearMapL_apply,
          OperatorGauge.Carrier.toContinuousLinearMap_smul] using h
      rw [SchattenSpace.norm_def, SchattenSpace.norm_def, hclm₁, hclm₂,
        gauge_schatten_congr hm2 h2m hcast]
    simp_rw [hnorm_eq, hcast] at hupper
    simpa only [M, y, gauge_schatten_congr hm2 h2m hcast] using hupper
  exact ⟨⟨hlow.trans hmono, hup⟩, ⟨hlow, hmono.trans hup⟩⟩

end LoewnerAndEvenNCK

end TauCeti
