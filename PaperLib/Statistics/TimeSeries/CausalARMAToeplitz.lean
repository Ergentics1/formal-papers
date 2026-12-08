/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Toeplitz.Basic
public import PaperLib.Statistics.TimeSeries.CausalARMA

import TauCeti.Probability.Moments.Covariance

/-!
# Positive Definiteness of Autocovariance and Autocorrelation Toeplitz Matrices

This module proves, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
strict positive definiteness of finite-dimensional Toeplitz autocovariance and lag-0 normalized
autocorrelation matrices for causal linear processes, causal $\mathrm{AR}(p)$ processes, and
first-differenced causal $\mathrm{AR}(p)$ processes driven by weak white noise with strictly
positive innovation variance $\sigma^2 > 0$.

## Main results

- `ProbabilityTheory.posDef_toeplitz_autocovariance_causalLinearProcess`,
  `ProbabilityTheory.posDef_toeplitz_autocorrelation_causalLinearProcess`: strict positive
  definiteness of the $n \times n$ autocovariance and autocorrelation Toeplitz matrices of a
  causal linear process with $\psi_0 \neq 0$ and $\sigma^2 > 0$.
- `ProbabilityTheory.IsCausalARPoly.posDef_toeplitz_autocovariance`,
  `ProbabilityTheory.IsCausalARPoly.posDef_toeplitz_sub_lag_one_autocovariance`,
  `ProbabilityTheory.IsCausalARPoly.autocovariance_sub_lag_one_zero_pos`,
  `ProbabilityTheory.IsCausalARPoly.posDef_toeplitz_sub_lag_one_autocorrelation`: strict
  positivity of $\gamma_d(0)$ and positive definiteness of the Toeplitz autocovariance and
  autocorrelation matrices for causal $\mathrm{AR}(p)$ processes and their first differences.
- `ProbabilityTheory.exists_nontrivial_causalAR1_witness`: positive witness on `ℤ → Bool` showing
  the $2 \times 2$ autocovariance Toeplitz matrix of a causal $\mathrm{AR}(1)$ process is
  positive definite.

## References

* P. J. Brockwell and R. A. Davis, *Time Series: Theory and Methods*, 2nd ed., Springer,
  New York, 1991, `doi:10.1007/978-1-4419-0320-4`.
* U. Grenander and G. Szegő, *Toeplitz Forms and Their Applications*, University of California
  Press, Berkeley, 1958, `doi:10.1525/9780520355408`.

## Tags

time series, Toeplitz matrix, positive definiteness, autocovariance, ARMA
-/

public section

open MeasureTheory Filter
open scoped ProbabilityTheory Topology ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Causal Filter Extension and Toeplitz Quadratic Form -/

section ToeplitzPosDef

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma summable_abs_mul_shift (ψ : ℕ → ℝ) (hψ : Summable (fun k : ℕ ↦ |ψ k|)) (m : ℕ) :
    Summable (fun k : ℕ ↦ |ψ k * ψ (k + m)|) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
    (hψ.mul_right (∑' j : ℕ, |ψ j|))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hψ.le_tsum (k + m) (fun _ _ ↦ abs_nonneg _)) (abs_nonneg _)

private def causalFilterExt (ψ : ℕ → ℝ) (z : ℤ) : ℝ :=
  if 0 ≤ z then ψ z.toNat else 0

private lemma causalFilterExt_of_nonneg (ψ : ℕ → ℝ) {z : ℤ} (hz : 0 ≤ z) :
    causalFilterExt ψ z = ψ z.toNat := by
  simp [causalFilterExt, hz]

private lemma causalFilterExt_of_lt_zero (ψ : ℕ → ℝ) {z : ℤ} (hz : z < 0) :
    causalFilterExt ψ z = 0 := by
  simp [causalFilterExt, not_le.mpr hz]

private lemma tsum_causalFilterExt_mul_shift_of_le (ψ : ℕ → ℝ)
    (hψ : Summable (fun k : ℕ ↦ |ψ k|)) {i j : ℕ} (hij : i ≤ j) :
    ∑' m : ℤ, causalFilterExt ψ (m - (i : ℤ)) * causalFilterExt ψ (m - (j : ℤ)) =
      ∑' k : ℕ, ψ k * ψ (k + (j - i)) := by
  have hshift :
      (∑' m : ℤ, causalFilterExt ψ (m - (i : ℤ)) * causalFilterExt ψ (m - (j : ℤ))) =
        ∑' r : ℤ, causalFilterExt ψ (r + ((j - i : ℕ) : ℤ)) * causalFilterExt ψ r := by
    rw [← Equiv.tsum_eq (Equiv.addRight (j : ℤ))]
    refine tsum_congr fun r ↦ ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [show r + (j : ℤ) - (i : ℤ) = r + ((j - i : ℕ) : ℤ) by omega]
  rw [hshift]
  have hnat_eq : (fun n : ℕ ↦
      causalFilterExt ψ ((n : ℤ) + ((j - i : ℕ) : ℤ)) * causalFilterExt ψ (n : ℤ)) =
      fun n : ℕ ↦ ψ n * ψ (n + (j - i)) := by
    ext n
    rw [causalFilterExt_of_nonneg ψ (by omega), causalFilterExt_of_nonneg ψ (by omega),
      show ((n : ℤ) + ((j - i : ℕ) : ℤ)).toNat = n + (j - i) by omega, Int.toNat_natCast,
      mul_comm]
  have hneg_eq : (fun n : ℕ ↦
      causalFilterExt ψ (-((n : ℤ) + 1) + ((j - i : ℕ) : ℤ)) *
        causalFilterExt ψ (-((n : ℤ) + 1))) = fun _ ↦ 0 := by
    ext n
    rw [causalFilterExt_of_lt_zero ψ (by omega : (-((n : ℤ) + 1)) < 0), mul_zero]
  have hsum_nat : Summable (fun n : ℕ ↦
      causalFilterExt ψ ((n : ℤ) + ((j - i : ℕ) : ℤ)) * causalFilterExt ψ (n : ℤ)) := by
    rw [hnat_eq]
    exact (summable_abs_mul_shift ψ hψ (j - i)).of_abs
  have hsum_neg : Summable (fun n : ℕ ↦
      causalFilterExt ψ (-((n : ℤ) + 1) + ((j - i : ℕ) : ℤ)) *
        causalFilterExt ψ (-((n : ℤ) + 1))) := by
    rw [hneg_eq]
    exact summable_zero
  rw [tsum_of_nat_of_neg_add_one
      (f := fun r : ℤ ↦ causalFilterExt ψ (r + ((j - i : ℕ) : ℤ)) * causalFilterExt ψ r)
      hsum_nat hsum_neg,
    hnat_eq, hneg_eq, tsum_zero, add_zero]

private lemma tsum_causalFilterExt_mul_shift (ψ : ℕ → ℝ) (hψ : Summable (fun k : ℕ ↦ |ψ k|))
    (i j : ℕ) :
    ∑' m : ℤ, causalFilterExt ψ (m - (i : ℤ)) * causalFilterExt ψ (m - (j : ℤ)) =
      ∑' k : ℕ, ψ k * ψ (k + ((i : ℤ) - (j : ℤ)).natAbs) := by
  rcases le_total i j with hij | hji
  · rw [show ((i : ℤ) - (j : ℤ)).natAbs = j - i by omega]
    exact tsum_causalFilterExt_mul_shift_of_le ψ hψ hij
  · rw [show ((i : ℤ) - (j : ℤ)).natAbs = i - j by omega]
    simpa only [mul_comm] using tsum_causalFilterExt_mul_shift_of_le ψ hψ hji

private lemma summable_causalFilterExt_mul_shift (ψ : ℕ → ℝ) (hψ : Summable (fun k : ℕ ↦ |ψ k|))
    (i j : ℕ) :
    Summable (fun m : ℤ ↦ causalFilterExt ψ (m - (i : ℤ)) * causalFilterExt ψ (m - (j : ℤ))) := by
  have h1 : Summable (fun r : ℤ ↦
      causalFilterExt ψ (r + ((i : ℤ) - (j : ℤ))) * causalFilterExt ψ r) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (∑' r : ℕ, |ψ r|) * |ψ n|)
        (hψ.mul_left _) fun n ↦ ?_
      rw [causalFilterExt_of_nonneg ψ (Nat.cast_nonneg n), Int.toNat_natCast]
      by_cases hle : (j : ℤ) ≤ (n : ℤ) + (i : ℤ)
      · rw [causalFilterExt_of_nonneg ψ (by omega), Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (hψ.le_tsum _ fun _ _ ↦ abs_nonneg _) (abs_nonneg _)
      · rw [causalFilterExt_of_lt_zero ψ (by omega), zero_mul, Real.norm_eq_abs, abs_zero]
        exact mul_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _) (abs_nonneg _)
    · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      have hn0 : 0 < n := Nat.pos_of_ne_zero (Finset.notMem_singleton.mp hn)
      rw [causalFilterExt_of_lt_zero ψ (by omega : (-((n : ℤ)) < 0)), mul_zero]
  have hcomp : Summable (fun m : ℤ ↦
      causalFilterExt ψ ((m - (i : ℤ)) + ((i : ℤ) - (j : ℤ))) *
        causalFilterExt ψ (m - (i : ℤ))) :=
    h1.comp_injective (Equiv.subRight (i : ℤ)).injective
  refine hcomp.congr fun m ↦ ?_
  have hsub : m - (i : ℤ) + ((i : ℤ) - (j : ℤ)) = m - (j : ℤ) := by ring
  rw [hsub, mul_comm]

private lemma posDef_toeplitz_normalized {γ : ℤ → ℝ} (n : ℕ)
    (hpos : (Matrix.toeplitzOfInt n γ).PosDef) (hg0 : 0 < γ 0) :
    (Matrix.toeplitzOfInt n fun h : ℤ ↦ γ h / γ 0).PosDef := by
  have hmat :
      Matrix.toeplitzOfInt n (fun h : ℤ ↦ γ h / γ 0) = (γ 0)⁻¹ • Matrix.toeplitzOfInt n γ := by
    ext i j
    simp [div_eq_inv_mul, mul_comm]
  rw [hmat]
  exact hpos.smul (inv_pos.mpr hg0)

/-- Strict positive definiteness of the $n \times n$ lag-autocovariance Toeplitz matrix of any
causal linear process driven by weak white noise with strictly positive innovation variance
$\sigma^2 > 0$ and $\psi_0 \neq 0$. -/
theorem posDef_toeplitz_autocovariance_causalLinearProcess {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ : IsWhiteNoise Z σSq μ) (hσ : 0 < σSq) {ψ : ℕ → ℝ}
    (hψ : Summable (fun k : ℕ ↦ |ψ k|)) (hψ0 : ψ 0 ≠ 0) (n : ℕ) :
    (Matrix.toeplitzOfInt n (autocovariance (causalLinearProcess ψ Z) μ)).PosDef := by
  let X := causalLinearProcess ψ Z
  have hX : IsWeaklyStationary X μ := hZ.isWeaklyStationary_causalLinearProcess hψ
  refine ⟨?_, fun v hv ↦ ?_⟩
  -- Step 1: Symmetry of the autocovariance Toeplitz matrix.
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.toeplitzOfInt_apply]
    exact hX.autocovariance_sub_comm j i
  -- Step 2: Rewrite the quadratic form as `σSq * ∑' m, (∑ i, v i * causalFilterExt ψ (m - i)) ^ 2`.
  · have hquad_fintype :
        (v.sum fun i xi ↦ v.sum fun j xj ↦
          star xi * Matrix.toeplitzOfInt n (autocovariance X μ) i j * xj) =
        ∑ i : Fin n, ∑ j : Fin n, v i * (autocovariance X μ ((i : ℤ) - (j : ℤ)) * v j) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [star_trivial, Matrix.toeplitzOfInt_apply]
      ring
    have hentry : ∀ i j : Fin n,
        v i * (autocovariance X μ ((i : ℤ) - (j : ℤ)) * v j) =
          σSq * ∑' m : ℤ,
            (v i * causalFilterExt ψ (m - (i.1 : ℤ))) *
              (v j * causalFilterExt ψ (m - (j.1 : ℤ))) := by
      intro i j
      rw [hZ.autocovariance_causalLinearProcess_eq hψ,
        ← tsum_causalFilterExt_mul_shift ψ hψ i.1 j.1]
      have hpull :
          (v i * v j) *
            ∑' m : ℤ, causalFilterExt ψ (m - (i.1 : ℤ)) * causalFilterExt ψ (m - (j.1 : ℤ)) =
          ∑' m : ℤ,
            (v i * causalFilterExt ψ (m - (i.1 : ℤ))) *
              (v j * causalFilterExt ψ (m - (j.1 : ℤ))) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun m ↦ by ring
      calc
        v i * ((σSq * ∑' m : ℤ,
            causalFilterExt ψ (m - (i.1 : ℤ)) * causalFilterExt ψ (m - (j.1 : ℤ))) * v j)
            = σSq * ((v i * v j) *
                ∑' m : ℤ,
                  causalFilterExt ψ (m - (i.1 : ℤ)) * causalFilterExt ψ (m - (j.1 : ℤ))) := by
              ring
        _ = σSq * ∑' m : ℤ,
              (v i * causalFilterExt ψ (m - (i.1 : ℤ))) *
                (v j * causalFilterExt ψ (m - (j.1 : ℤ))) := by rw [hpull]
    have hsumm : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ j ∈ (Finset.univ : Finset (Fin n)),
        Summable (fun m : ℤ ↦
          (v i * causalFilterExt ψ (m - (i.1 : ℤ))) *
            (v j * causalFilterExt ψ (m - (j.1 : ℤ)))) := fun i _ j _ ↦
      ((summable_causalFilterExt_mul_shift ψ hψ i.1 j.1).mul_left (v i * v j)).congr
        fun m ↦ by ring
    have hquad :
        (v.sum fun i xi ↦ v.sum fun j xj ↦
          star xi * Matrix.toeplitzOfInt n (autocovariance X μ) i j * xj) =
        σSq * ∑' m : ℤ, (∑ i : Fin n, v i * causalFilterExt ψ (m - (i.1 : ℤ))) ^ 2 := by
      rw [hquad_fintype]
      simp_rw [hentry, ← Finset.mul_sum]
      congr 1
      have hinner_sum : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          Summable (fun m : ℤ ↦ ∑ j : Fin n,
            (v i * causalFilterExt ψ (m - (i.1 : ℤ))) *
              (v j * causalFilterExt ψ (m - (j.1 : ℤ)))) := fun i hi ↦
        summable_sum fun j hj ↦ hsumm i hi j hj
      have hswap_j : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          (∑ j : Fin n, ∑' m : ℤ,
            (v i * causalFilterExt ψ (m - (i.1 : ℤ))) *
              (v j * causalFilterExt ψ (m - (j.1 : ℤ)))) =
          ∑' m : ℤ, ∑ j : Fin n,
            (v i * causalFilterExt ψ (m - (i.1 : ℤ))) *
              (v j * causalFilterExt ψ (m - (j.1 : ℤ))) := fun i hi ↦
        (Summable.tsum_finsetSum fun j hj ↦ hsumm i hi j hj).symm
      rw [Finset.sum_congr rfl hswap_j, ← Summable.tsum_finsetSum hinner_sum]
      refine tsum_congr fun m ↦ ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    -- Step 3: Isolate the minimum nonzero index `i₀` so the `m = i₀` term is strictly positive.
    rw [hquad]
    have hsupp : v.support.Nonempty := Finsupp.support_nonempty_iff.mpr hv
    let i₀ : Fin n := v.support.min' hsupp
    have hvi₀ : v i₀ ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hsupp)
    have hi₀_min : ∀ i : Fin n, v i ≠ 0 → i₀ ≤ i := fun i hvi ↦
      Finset.min'_le _ i (Finsupp.mem_support_iff.mpr hvi)
    have hterm_pos :
        0 < (∑ i : Fin n, v i * causalFilterExt ψ ((i₀.1 : ℤ) - (i.1 : ℤ))) ^ 2 := by
      have hsum_eq :
          ∑ i : Fin n, v i * causalFilterExt ψ ((i₀.1 : ℤ) - (i.1 : ℤ)) = v i₀ * ψ 0 := by
        rw [Finset.sum_eq_single i₀]
        · rw [sub_self, causalFilterExt_of_nonneg ψ le_rfl, Int.toNat_zero]
        · intro i _ hne
          by_cases hvi : v i = 0
          · simp [hvi]
          · have hlt : i₀ < i := lt_of_le_of_ne (hi₀_min i hvi) hne.symm
            rw [causalFilterExt_of_lt_zero ψ (by omega), mul_zero]
        · intro hnot
          exact absurd (Finset.mem_univ i₀) hnot
      rw [hsum_eq]
      exact sq_pos_of_ne_zero (mul_ne_zero hvi₀ hψ0)
    have hsum_sq :
        Summable (fun m : ℤ ↦ (∑ i : Fin n, v i * causalFilterExt ψ (m - (i.1 : ℤ))) ^ 2) := by
      have heq : (fun m : ℤ ↦ (∑ i : Fin n, v i * causalFilterExt ψ (m - (i.1 : ℤ))) ^ 2) =
          fun m : ℤ ↦ ∑ i : Fin n, ∑ j : Fin n,
            (v i * causalFilterExt ψ (m - (i.1 : ℤ))) *
              (v j * causalFilterExt ψ (m - (j.1 : ℤ))) := by
        ext m
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
      rw [heq]
      exact summable_sum fun i hi ↦ summable_sum fun j hj ↦ hsumm i hi j hj
    exact mul_pos hσ (lt_of_lt_of_le hterm_pos
      (hsum_sq.le_tsum (i₀.1 : ℤ) fun _ _ ↦ sq_nonneg _))

/-- Strict positive definiteness of the lag-$0$ normalized autocorrelation Toeplitz matrix of any
causal linear process with $\sigma^2 > 0$ and $\psi_0 \neq 0$. -/
theorem posDef_toeplitz_autocorrelation_causalLinearProcess {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ : IsWhiteNoise Z σSq μ) (hσ : 0 < σSq) {ψ : ℕ → ℝ}
    (hψ : Summable (fun k : ℕ ↦ |ψ k|)) (hψ0 : ψ 0 ≠ 0) (n : ℕ) :
    (Matrix.toeplitzOfInt n
      (fun h : ℤ ↦
        autocovariance (causalLinearProcess ψ Z) μ h /
          autocovariance (causalLinearProcess ψ Z) μ 0)).PosDef := by
  let X := causalLinearProcess ψ Z
  have hg0 : 0 < autocovariance X μ 0 := by
    rw [hZ.autocovariance_causalLinearProcess_eq hψ 0, Int.natAbs_zero]
    have hsq : Summable (fun k : ℕ ↦ ψ k * ψ (k + 0)) := (summable_abs_mul_shift ψ hψ 0).of_abs
    exact mul_pos hσ (lt_of_lt_of_le (by simpa using mul_self_pos.mpr hψ0)
      (hsq.le_tsum 0 fun _ _ ↦ by simpa using mul_self_nonneg _))
  exact posDef_toeplitz_normalized n
    (posDef_toeplitz_autocovariance_causalLinearProcess hZ hσ hψ hψ0 n) hg0

/-- Strict positive definiteness of the $n \times n$ lag-autocovariance Toeplitz matrix of a
causal $\mathrm{AR}(p)$ process with $\sigma^2 > 0$. -/
theorem IsCausalARPoly.posDef_toeplitz_autocovariance {p : ℕ} {ϕ : Fin p → ℝ}
    (hϕ : IsCausalARPoly (arCharPoly ϕ)) {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ : IsWhiteNoise Z σSq μ) (hσ : 0 < σSq) (n : ℕ) :
    (Matrix.toeplitzOfInt n
      (autocovariance (causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z) μ)).PosDef := by
  have hψ0 : armaTransferCoeff (arCharPoly ϕ) 1 0 ≠ 0 := by
    rw [armaTransferCoeff_zero (coeff_arCharPoly_zero ϕ) 1, AddMonoidAlgebra.coeff_one_zero]
    exact one_ne_zero
  exact posDef_toeplitz_autocovariance_causalLinearProcess hZ hσ
    (hϕ.summable_abs_armaTransferCoeff 1) hψ0 n

private lemma IsCausalARPoly.sub_lag_one_autocovariance_eq_causalLinearProcess {p : ℕ}
    {ϕ : Fin p → ℝ} (hϕ : IsCausalARPoly (arCharPoly ϕ)) {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ : IsWhiteNoise Z σSq μ) :
    let ε := causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z
    let ψ := armaTransferCoeff (arCharPoly ϕ) 1
    let ψd : ℕ → ℝ := fun k ↦ if k = 0 then ψ 0 else ψ k - ψ (k - 1)
    Summable (fun k : ℕ ↦ |ψd k|) ∧ ψd 0 ≠ 0 ∧
      autocovariance (fun t ω ↦ ε t ω - ε (t - 1) ω) μ =
        autocovariance (causalLinearProcess ψd Z) μ := by
  intro ε ψ ψd
  have hψ : Summable (fun k : ℕ ↦ |ψ k|) := hϕ.summable_abs_armaTransferCoeff 1
  have hψd : Summable (fun k : ℕ ↦ |ψd k|) := by
    have hshift : Summable (fun k : ℕ ↦ |ψ (k - 1)|) :=
      (summable_nat_add_iff 1).mp (by simpa using hψ)
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) (hψ.add hshift)
    rcases k with _ | k
    · simp [ψd]
    · simp only [ψd, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact le_trans (abs_sub _ _) (by linarith [abs_nonneg (ψ (k + 1)), abs_nonneg (ψ k)])
  have hψd0 : ψd 0 ≠ 0 := by
    simp only [ψd, ↓reduceIte, ψ]
    rw [armaTransferCoeff_zero (coeff_arCharPoly_zero ϕ) 1, AddMonoidAlgebra.coeff_one_zero]
    exact one_ne_zero
  have hae_eq : ∀ t : ℤ, (fun ω ↦ ε t ω - ε (t - 1) ω) =ᵐ[μ] causalLinearProcess ψd Z t := by
    intro t
    filter_upwards [hZ.ae_summable_mul_lag hψ t, hZ.ae_summable_mul_lag hψ (t - 1),
      hZ.ae_summable_mul_lag hψd t] with ω ht ht1 htd
    dsimp only [ε, causalLinearProcess_apply]
    rw [ht.tsum_eq_zero_add, htd.tsum_eq_zero_add]
    have htail_eq :
        (∑' k : ℕ, ψ (k + 1) * Z (t - ((k + 1 : ℕ) : ℤ)) ω) -
          ∑' j : ℕ, ψ j * Z (t - 1 - (j : ℤ)) ω =
        ∑' k : ℕ, ψd (k + 1) * Z (t - ((k + 1 : ℕ) : ℤ)) ω := by
      have hs1 : Summable (fun k : ℕ ↦ ψ (k + 1) * Z (t - ((k + 1 : ℕ) : ℤ)) ω) :=
        (summable_nat_add_iff 1).mpr ht
      have hs2 : Summable (fun k : ℕ ↦ ψ k * Z (t - ((k + 1 : ℕ) : ℤ)) ω) :=
        ht1.congr fun k ↦ by congr 2; push_cast; ring
      have hrew :
          ∑' j : ℕ, ψ j * Z (t - 1 - (j : ℤ)) ω =
            ∑' k : ℕ, ψ k * Z (t - ((k + 1 : ℕ) : ℤ)) ω :=
        tsum_congr fun k ↦ by congr 2; push_cast; ring
      rw [hrew, ← hs1.tsum_sub hs2]
      refine tsum_congr fun k ↦ ?_
      simp only [ψd, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      ring
    simp only [ψd, ↓reduceIte, Nat.cast_zero, sub_zero]
    linarith
  refine ⟨hψd, hψd0, ?_⟩
  ext h
  rw [autocovariance_apply, autocovariance_apply,
    TauCeti.covariance_congr_ae (hae_eq h) EventuallyEq.rfl,
    TauCeti.covariance_congr_ae EventuallyEq.rfl (hae_eq 0)]

/-- Strict positive definiteness of the $n \times n$ lag-autocovariance Toeplitz matrix of the
first difference $d_t = \varepsilon_t - \varepsilon_{t-1}$ of a causal $\mathrm{AR}(p)$ process
with $\sigma^2 > 0$. -/
theorem IsCausalARPoly.posDef_toeplitz_sub_lag_one_autocovariance {p : ℕ} {ϕ : Fin p → ℝ}
    (hϕ : IsCausalARPoly (arCharPoly ϕ)) {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ : IsWhiteNoise Z σSq μ) (hσ : 0 < σSq) (n : ℕ) :
    let ε := causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z
    (Matrix.toeplitzOfInt n (autocovariance (fun t ω ↦ ε t ω - ε (t - 1) ω) μ)).PosDef := by
  intro ε
  obtain ⟨hψd, hψd0, hcov_eq⟩ := hϕ.sub_lag_one_autocovariance_eq_causalLinearProcess hZ
  rw [hcov_eq]
  exact posDef_toeplitz_autocovariance_causalLinearProcess hZ hσ hψd hψd0 n

/-- Strict positivity $\gamma_d(0) > 0$ of the lag-$0$ autocovariance of the first difference
$d_t = \varepsilon_t - \varepsilon_{t-1}$ of a causal $\mathrm{AR}(p)$ process with
$\sigma^2 > 0$. -/
theorem IsCausalARPoly.autocovariance_sub_lag_one_zero_pos {p : ℕ} {ϕ : Fin p → ℝ}
    (hϕ : IsCausalARPoly (arCharPoly ϕ)) {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ : IsWhiteNoise Z σSq μ) (hσ : 0 < σSq) :
    let ε := causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z
    0 < autocovariance (fun t ω ↦ ε t ω - ε (t - 1) ω) μ 0 := by
  intro _ε
  have hpos := hϕ.posDef_toeplitz_sub_lag_one_autocovariance hZ hσ 1
  have hv : (Finsupp.single (0 : Fin 1) (1 : ℝ)) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hq := hpos.2 hv
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)] at hq
  simp only [star_one, one_mul, mul_one, Matrix.toeplitzOfInt_apply, sub_self] at hq
  exact hq

/-- Strict positive definiteness of the $n \times n$ lag-$0$ normalized autocorrelation Toeplitz
matrix of the first difference $d_t = \varepsilon_t - \varepsilon_{t-1}$ of a causal
$\mathrm{AR}(p)$ process with $\sigma^2 > 0$. -/
theorem IsCausalARPoly.posDef_toeplitz_sub_lag_one_autocorrelation {p : ℕ} {ϕ : Fin p → ℝ}
    (hϕ : IsCausalARPoly (arCharPoly ϕ)) {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ : IsWhiteNoise Z σSq μ) (hσ : 0 < σSq) (n : ℕ) :
    let ε := causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z
    let d := fun t ω ↦ ε t ω - ε (t - 1) ω
    (Matrix.toeplitzOfInt n (fun h : ℤ ↦ autocovariance d μ h / autocovariance d μ 0)).PosDef := by
  intro ε d
  exact posDef_toeplitz_normalized n (hϕ.posDef_toeplitz_sub_lag_one_autocovariance hZ hσ n)
    (hϕ.autocovariance_sub_lag_one_zero_pos hZ hσ)

end ToeplitzPosDef

/-! ### 2. Nontrivial Causal AR(1) Toeplitz Witness -/

section Witnesses

/-- Positive witness on a nontrivial probability space: the causal $\mathrm{AR}(1)$ process with
$\phi_0 = 1/2$ driven by `rademacherCoordProcess` on `ℤ → Bool` has a causal characteristic
polynomial, strictly positive innovation variance $\sigma^2 = 1$, and positive definite $2 \times 2$
autocovariance Toeplitz matrix. -/
theorem exists_nontrivial_causalAR1_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (Z : ℤ → Ω → ℝ)
      (ϕ : Fin 1 → ℝ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ μ ∧ IsWhiteNoise Z 1 μ ∧
        IsCausalARPoly (arCharPoly ϕ) ∧
        (Matrix.toeplitzOfInt 2
          (autocovariance
            (causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z) μ)).PosDef := by
  let ϕ : Fin 1 → ℝ := ![1 / 2]
  have hchar : arCharPoly ϕ = 1 - Polynomial.C (1 / 2 : ℝ) * Polynomial.X := by
    rw [arCharPoly_def, Fin.sum_univ_one]
    simp [ϕ]
  have hcausal : IsCausalARPoly (arCharPoly ϕ) := by
    rw [hchar]
    exact isCausalARPoly_one_sub_C_mul_X (by norm_num)
  refine ⟨ℤ → Bool, inferInstance, Measure.infinitePi (Function.const ℤ fairCoinMeasure),
    rademacherCoordProcess, ϕ, inferInstance, inferInstance,
    isWhiteNoise_rademacherCoordProcess, hcausal, ?_⟩
  exact hcausal.posDef_toeplitz_autocovariance isWhiteNoise_rademacherCoordProcess zero_lt_one 2

end Witnesses

end ProbabilityTheory
