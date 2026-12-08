module

public import PaperLib.Analysis.Asymptotics.FactoriallyDivergent.Algebra
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Composition, Inversion, Poincaré Conversion, and Concrete Witnesses

This module proves uniform power bounds for factorially divergent power series with vanishing
constant coefficient, closure and the chain rule under analytic post-composition (`subst`), closure
and derivation formula under multiplicative inversion (`Ring.inverse` and `Inv.inv`), conversion
from factorial expansions to all-orders Poincaré expansions in $n^{-k}$, and concrete membership
and non-membership witnesses (`factorialSeries`, `doubleFactorialSeries`, `factorialSqSeries`).

## Main declarations

- `PowerSeries.IsFactoriallyDivergent.exists_abs_coeff_pow_le`: uniform power bound
  $|[x^n] w^s| \le D_0^s \alpha^n \Gamma(n - s + \gamma)$ for $1 \le s \le n$.
- `PowerSeries.IsFactoriallyDivergent.subst`, `PowerSeries.asymptoticDeriv_subst`: closure and
  chain rule $\mathcal{A}^\alpha_\beta(F \circ w) = (F' \circ w)\,\mathcal{A}^\alpha_\beta w$.
- `PowerSeries.IsFactoriallyDivergent.ringInverse`, `PowerSeries.asymptoticDeriv_ringInverse`,
  `PowerSeries.IsFactoriallyDivergent.inv`, `PowerSeries.asymptoticDeriv_inv`: closure and
  derivation rule for multiplicative inversion.
- `PowerSeries.hasAllOrdersPoincareExpansion_div_factorialScale`: $n^{-k}$ Poincaré expansion of
  $f_n / \Gamma^\alpha_\beta(n)$.
- `PowerSeries.factorialSeries`, `PowerSeries.doubleFactorialSeries`,
  `PowerSeries.factorialSqSeries` and their membership / non-membership theorems.
-/

@[expose] public section

open Filter Finset
open scoped Topology BigOperators Nat

namespace PowerSeries

/-! ### Uniform Power Bounds and Analytic Post-Composition -/

private lemma gamma_conv_sum_le {γ : ℝ} (hγ : 2 ≤ γ) (N : ℕ) :
    ∑ j ∈ range (N + 1), Real.Gamma ((j : ℝ) + γ) * Real.Gamma (((N - j : ℕ) : ℝ) + γ) ≤
      (2 * Real.Gamma γ + Real.Gamma (1 + γ)) * Real.Gamma ((N : ℝ) + γ) := by
  have hγ_pos : 0 < γ := by linarith
  have hgγ : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ_pos
  have hg1γ : 0 < Real.Gamma (1 + γ) := Real.Gamma_pos_of_pos (by linarith)
  rcases N with _ | _ | N'
  · simp only [Nat.cast_zero, zero_add, Nat.sub_zero, range_one, sum_singleton]
    nlinarith [hgγ, hg1γ]
  · simp only [Nat.cast_one, sum_range_succ, range_one, sum_singleton, Nat.sub_zero, Nat.sub_self,
      Nat.cast_zero, zero_add]
    nlinarith [hgγ, hg1γ]
  · let N := N' + 2; have hN_ge : 2 ≤ N := by omega
    have hN_cast : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
    have hN1_pos : 0 < (N : ℝ) - 1 + γ := by linarith
    have h2 : ((N : ℝ) - 1) * Real.Gamma ((N : ℝ) - 1 + γ) ≤ Real.Gamma ((N : ℝ) + γ) := by
      have hN1_step : Real.Gamma ((N : ℝ) + γ) =
          ((N : ℝ) - 1 + γ) * Real.Gamma ((N : ℝ) - 1 + γ) := by
        rw [show (N : ℝ) + γ = ((N : ℝ) - 1 + γ) + 1 by ring, Real.Gamma_add_one hN1_pos.ne']
      rw [hN1_step]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.Gamma_pos_of_pos hN1_pos).le
    change ∑ j ∈ range (N + 1), Real.Gamma ((j : ℝ) + γ) * Real.Gamma (((N - j : ℕ) : ℝ) + γ) ≤
      (2 * Real.Gamma γ + Real.Gamma (1 + γ)) * Real.Gamma ((N : ℝ) + γ)
    rw [sum_range_succ, sum_range_succ', Nat.sub_zero, Nat.sub_self, Nat.cast_zero, zero_add]
    have hmid : ∑ j ∈ range (N - 1), Real.Gamma (((j + 1 : ℕ) : ℝ) + γ) *
          Real.Gamma (((N - (j + 1) : ℕ) : ℝ) + γ) ≤
        ((N : ℝ) - 1) * (Real.Gamma (1 + γ) * Real.Gamma ((N : ℝ) - 1 + γ)) := by
      calc ∑ j ∈ range (N - 1), Real.Gamma (((j + 1 : ℕ) : ℝ) + γ) *
              Real.Gamma (((N - (j + 1) : ℕ) : ℝ) + γ)
          ≤ ∑ _j ∈ range (N - 1), Real.Gamma (1 + γ) * Real.Gamma ((N : ℝ) - 1 + γ) := by
            refine sum_le_sum fun j hj ↦ ?_
            have hjlt := mem_range.mp hj
            rw [show ((N - (j + 1) : ℕ) : ℝ) + γ = (1 + γ) + ((N : ℝ) - 1 + γ) -
              (((j + 1 : ℕ) : ℝ) + γ) by rw [Nat.cast_sub (by omega : j + 1 ≤ N)]; push_cast; ring]
            refine Asymptotics.gamma_mul_gamma_le_of_le (by linarith) ?_ ?_
            · push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
            · have : ((j + 1 : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
              rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at this; linarith
        _ = ((N : ℝ) - 1) * (Real.Gamma (1 + γ) * Real.Gamma ((N : ℝ) - 1 + γ)) := by
            rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    have hmul2 : Real.Gamma (1 + γ) * (((N : ℝ) - 1) * Real.Gamma ((N : ℝ) - 1 + γ)) ≤
        Real.Gamma (1 + γ) * Real.Gamma ((N : ℝ) + γ) := mul_le_mul_of_nonneg_left h2 hg1γ.le
    have hsum_top : ∑ k ∈ range (N' + 1), Real.Gamma (((k + 1 : ℕ) : ℝ) + γ) *
          Real.Gamma (((N - (k + 1) : ℕ) : ℝ) + γ) ≤
        Real.Gamma (1 + γ) * Real.Gamma ((N : ℝ) + γ) := by
      have hlen : N' + 1 = N - 1 := rfl
      rw [hlen]
      exact hmid.trans (by rw [mul_left_comm]; exact hmul2)
    calc ∑ k ∈ range (N' + 1), Real.Gamma (((k + 1 : ℕ) : ℝ) + γ) *
            Real.Gamma (((N - (k + 1) : ℕ) : ℝ) + γ) +
          Real.Gamma γ * Real.Gamma ((N : ℝ) + γ) +
          Real.Gamma ((N : ℝ) + γ) * Real.Gamma γ
        ≤ Real.Gamma (1 + γ) * Real.Gamma ((N : ℝ) + γ) +
            Real.Gamma γ * Real.Gamma ((N : ℝ) + γ) +
            Real.Gamma ((N : ℝ) + γ) * Real.Gamma γ :=
          add_le_add (add_le_add hsum_top le_rfl) le_rfl
      _ = (2 * Real.Gamma γ + Real.Gamma (1 + γ)) * Real.Gamma ((N : ℝ) + γ) := by ring

private lemma exists_abs_coeff_pow_le_two_le {α β : ℝ} {w : PowerSeries ℝ}
    (hw : IsFactoriallyDivergent α β w) (hw0 : constantCoeff w = 0) :
    ∃ D₀ > 0, ∃ γ ≥ 2, ∀ s n : ℕ, 1 ≤ s → s ≤ n →
      |coeff n (w ^ s)| ≤ D₀ ^ s * α ^ n * Real.Gamma ((n : ℝ) - (s : ℝ) + γ) := by
  have hα := hw.alpha_pos
  let γ : ℝ := max 2 (β + 2); have hγ2 : 2 ≤ γ := le_max_left 2 (β + 2)
  have hγβ : β + 2 ≤ γ := le_max_right 2 (β + 2); have hγ_pos : 0 < γ := by linarith
  have hw_bigO : (fun n : ℕ ↦ coeff n w) =O[atTop]
      (fun n : ℕ ↦ Asymptotics.factorialScale α (γ - 1) n) := by
    obtain ⟨c, _, hc⟩ := hw
    have h0 : (fun n : ℕ ↦ coeff n w) =O[atTop] (fun n : ℕ ↦ Asymptotics.factorialScale α β n) := by
      simpa using Asymptotics.hasPoincareExpansion_zero.mp
        (Asymptotics.hasAllOrdersPoincareExpansion_iff.mp hc 0)
    refine h0.trans (Asymptotics.isBigO_iff.mpr ⟨α ^ (β - (γ - 1)),
      (eventually_ge_atTop ⌈2 - β⌉₊).mono fun n hn ↦ ?_⟩)
    have hn2 : 2 ≤ (n : ℝ) + β := by
      linarith [Nat.le_ceil (2 - β), (Nat.cast_le.mpr hn : (⌈2 - β⌉₊ : ℝ) ≤ n)]
    rw [Real.norm_of_nonneg (Asymptotics.factorialScale_pos hα (by linarith)).le,
      Real.norm_of_nonneg (Asymptotics.factorialScale_pos hα (by linarith)).le]
    simp only [Asymptotics.factorialScale_apply]
    have hpow : α ^ (β - (γ - 1)) * α ^ ((n : ℝ) + (γ - 1)) = α ^ ((n : ℝ) + β) := by
      rw [← Real.rpow_add hα]; congr 1; ring
    calc α ^ ((n : ℝ) + β) * Real.Gamma ((n : ℝ) + β)
        ≤ α ^ ((n : ℝ) + β) * Real.Gamma ((n : ℝ) + (γ - 1)) := by
          gcongr; exact Asymptotics.gamma_mono_of_two_le hn2 (by linarith)
      _ = α ^ (β - (γ - 1)) * (α ^ ((n : ℝ) + (γ - 1)) * Real.Gamma ((n : ℝ) + (γ - 1))) := by
          rw [← hpow]; ring
  obtain ⟨Cw, hCw, hwb⟩ := exists_abs_le_of_isBigO_atTop 1
    (fun m hm ↦ Asymptotics.factorialScale_pos hα (by
      have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm; linarith)) hw_bigO
  let C₁ : ℝ := Cw * α ^ (γ - 1); have hC₁ : 0 < C₁ := mul_pos hCw (Real.rpow_pos_of_pos hα _)
  have hw1 : ∀ k ≥ 1, |coeff k w| ≤ C₁ * α ^ k * Real.Gamma ((k : ℝ) - 1 + γ) := fun k hk ↦ by
    have h := hwb k hk; simp only [Asymptotics.factorialScale_apply] at h
    rw [show (k : ℝ) + (γ - 1) = (γ - 1) + (k : ℝ) by ring, Real.rpow_add hα, Real.rpow_natCast]
      at h
    rw [show (k : ℝ) - 1 + γ = (γ - 1) + (k : ℝ) by ring]
    refine h.trans_eq ?_; dsimp [C₁]; ring
  let Kγ : ℝ := 2 * Real.Gamma γ + Real.Gamma (1 + γ)
  have hKγ : 0 < Kγ := add_pos (mul_pos zero_lt_two (Real.Gamma_pos_of_pos hγ_pos))
    (Real.Gamma_pos_of_pos (by linarith))
  let D₀ : ℝ := max C₁ 1 * max Kγ 1
  have hD₀_pos : 0 < D₀ := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  refine ⟨D₀, hD₀_pos, γ, hγ2, fun s n hs1 hsn ↦ ?_⟩
  induction s generalizing n with
  | zero => omega
  | succ s ih =>
    rcases s with _ | s
    · rw [pow_one, Nat.cast_one]
      refine (hw1 n (hs1.trans hsn)).trans ?_
      have hC1_le : C₁ ≤ D₀ := (le_mul_of_one_le_right (le_trans zero_le_one (le_max_right C₁ 1))
        (le_max_right Kγ 1)).trans' (le_max_left C₁ 1)
      have hgn : 0 ≤ α ^ n * Real.Gamma ((n : ℝ) - 1 + γ) :=
        mul_nonneg (pow_nonneg hα.le n) (Real.Gamma_pos_of_pos (by
          have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (hs1.trans hsn); linarith)).le
      calc C₁ * α ^ n * Real.Gamma ((n : ℝ) - 1 + γ)
          = C₁ * (α ^ n * Real.Gamma ((n : ℝ) - 1 + γ)) := by ring
        _ ≤ D₀ * (α ^ n * Real.Gamma ((n : ℝ) - 1 + γ)) := mul_le_mul_of_nonneg_right hC1_le hgn
        _ = D₀ ^ (0 + 1) * α ^ n * Real.Gamma ((n : ℝ) - 1 + γ) := by rw [pow_one]; ring
    · have hcoeff_lt : ∀ m < s + 1, coeff m (w ^ (s + 1)) = 0 := fun m hm ↦ coeff_of_lt_order m <|
        lt_of_lt_of_le (Nat.cast_lt.mpr hm) (by
          simpa using le_order_pow_of_constantCoeff_eq_zero (s + 1) hw0)
      have hpow_mul : coeff n (w ^ (s + 2)) =
          ∑ m ∈ Ico (s + 1) n, coeff m (w ^ (s + 1)) * coeff (n - m) w := by
        rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun m j ↦ coeff m (w ^ (s + 1)) * coeff j w),
          ← sum_range_add_sum_Ico _ (by omega : s + 1 ≤ n + 1),
          sum_eq_zero fun m hm ↦ by rw [hcoeff_lt m (mem_range.mp hm), zero_mul],
          zero_add, Finset.sum_Ico_succ_top (by omega : s + 1 ≤ n), Nat.sub_self,
          coeff_zero_eq_constantCoeff, hw0, mul_zero, add_zero]
      let N : ℕ := n - (s + 2); have hn_eq : n = s + 2 + N := by omega
      have hbound_sum : |coeff n (w ^ (s + 2))| ≤ D₀ ^ (s + 1) * C₁ * α ^ n *
          ∑ j ∈ range (N + 1), Real.Gamma ((j : ℝ) + γ) * Real.Gamma (((N - j : ℕ) : ℝ) + γ) := by
        rw [hpow_mul]
        calc |∑ m ∈ Ico (s + 1) n, coeff m (w ^ (s + 1)) * coeff (n - m) w|
            ≤ ∑ m ∈ Ico (s + 1) n, |coeff m (w ^ (s + 1)) * coeff (n - m) w| :=
              abs_sum_le_sum_abs _ _
          _ ≤ ∑ m ∈ Ico (s + 1) n,
                (D₀ ^ (s + 1) * α ^ m * Real.Gamma ((m : ℝ) - ((s + 1 : ℕ) : ℝ) + γ)) *
                  (C₁ * α ^ (n - m) * Real.Gamma (((n - m : ℕ) : ℝ) - 1 + γ)) := by
              refine sum_le_sum fun m hm ↦ ?_
              have hm1 := (mem_Ico.mp hm).1; have hm2 := (mem_Ico.mp hm).2; rw [abs_mul]
              have hm_arg : 0 < (m : ℝ) - ((s + 1 : ℕ) : ℝ) + γ := by
                have : ((s + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm1; linarith
              exact mul_le_mul (ih m (Nat.succ_pos s) hm1) (hw1 (n - m) (by omega)) (abs_nonneg _)
                (mul_nonneg (mul_nonneg (pow_nonneg hD₀_pos.le _) (pow_nonneg hα.le _))
                  (Real.Gamma_pos_of_pos hm_arg).le)
          _ = D₀ ^ (s + 1) * C₁ * α ^ n * ∑ m ∈ Ico (s + 1) n,
                Real.Gamma ((m : ℝ) - ((s + 1 : ℕ) : ℝ) + γ) *
                  Real.Gamma (((n - m : ℕ) : ℝ) - 1 + γ) := by
              rw [mul_sum]; refine sum_congr rfl fun m hm ↦ ?_
              have hm2 := (mem_Ico.mp hm).2
              have hpow : α ^ m * α ^ (n - m) = α ^ n := by
                rw [← pow_add, Nat.add_sub_cancel' hm2.le]
              calc (D₀ ^ (s + 1) * α ^ m * Real.Gamma ((m : ℝ) - ((s + 1 : ℕ) : ℝ) + γ)) *
                      (C₁ * α ^ (n - m) * Real.Gamma (((n - m : ℕ) : ℝ) - 1 + γ))
                  = D₀ ^ (s + 1) * C₁ * (α ^ m * α ^ (n - m)) *
                      (Real.Gamma ((m : ℝ) - ((s + 1 : ℕ) : ℝ) + γ) *
                        Real.Gamma (((n - m : ℕ) : ℝ) - 1 + γ)) := by ring
                _ = D₀ ^ (s + 1) * C₁ * α ^ n * (Real.Gamma ((m : ℝ) - ((s + 1 : ℕ) : ℝ) + γ) *
                      Real.Gamma (((n - m : ℕ) : ℝ) - 1 + γ)) := by rw [hpow]
          _ = D₀ ^ (s + 1) * C₁ * α ^ n *
                ∑ j ∈ range (N + 1), Real.Gamma ((j : ℝ) + γ) *
                  Real.Gamma (((N - j : ℕ) : ℝ) + γ) := by
              congr 1
              refine sum_bij (fun m _ ↦ m - (s + 1)) ?_ ?_ ?_ ?_
              · intro m hm; exact mem_range.mpr (by have h := mem_Ico.mp hm; omega)
              · intro m₁ hm₁ m₂ hm₂ heq
                have h1 := (mem_Ico.mp hm₁).1; have h2 := (mem_Ico.mp hm₂).1; omega
              · intro j hj; exact ⟨j + (s + 1),
                  mem_Ico.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩, by omega⟩
              · intro m hm
                have h1 := (mem_Ico.mp hm).1; have h2 := (mem_Ico.mp hm).2
                have hsub0 : (m : ℝ) - ((s + 1 : ℕ) : ℝ) + γ = ((m - (s + 1) : ℕ) : ℝ) + γ := by
                  rw [Nat.cast_sub h1]
                have hsub1 : ((n - m : ℕ) : ℝ) - 1 + γ = (((N - (m - (s + 1)) : ℕ) : ℝ) + γ) := by
                  rw [Nat.cast_sub (by omega : m - (s + 1) ≤ N), Nat.cast_sub h1,
                    Nat.cast_sub h2.le, hn_eq]; push_cast; ring
                rw [hsub0, hsub1]
      have hC1Kγ : C₁ * Kγ ≤ D₀ := mul_le_mul (le_max_left C₁ 1) (le_max_left Kγ 1) hKγ.le
        (le_trans zero_le_one (le_max_right C₁ 1))
      have hN_pos : 0 < α ^ n * Real.Gamma ((N : ℝ) + γ) :=
        mul_pos (pow_pos hα n) (Real.Gamma_pos_of_pos (by positivity))
      have h_eq_pow : D₀ ^ (s + 1) * D₀ = D₀ ^ (s + 2) := (pow_succ D₀ (s + 1)).symm
      have h_eq_gam : Real.Gamma ((N : ℝ) + γ) =
          Real.Gamma ((n : ℝ) - ((s + 2 : ℕ) : ℝ) + γ) :=
        congrArg Real.Gamma (by dsimp [N]; rw [Nat.cast_sub hsn])
      calc |coeff n (w ^ (s + 2))|
          ≤ D₀ ^ (s + 1) * C₁ * α ^ n * (Kγ * Real.Gamma ((N : ℝ) + γ)) :=
            hbound_sum.trans (mul_le_mul_of_nonneg_left (gamma_conv_sum_le hγ2 N) (by positivity))
        _ = D₀ ^ (s + 1) * (C₁ * Kγ) * (α ^ n * Real.Gamma ((N : ℝ) + γ)) := by ring
        _ ≤ D₀ ^ (s + 1) * D₀ * (α ^ n * Real.Gamma ((N : ℝ) + γ)) := by gcongr
        _ = (D₀ ^ (s + 1) * D₀) * α ^ n * Real.Gamma ((N : ℝ) + γ) := by ring
        _ = D₀ ^ (s + 2) * α ^ n * Real.Gamma ((n : ℝ) - ((s + 2 : ℕ) : ℝ) + γ) := by
            rw [h_eq_pow, h_eq_gam]

/-- Uniform power growth bound: if $w \in \mathbb{R}^\alpha_\beta\llbracket x \rrbracket$ has
$w_0 = 0$, then $|[x^n] w^s| \le D_0^s \alpha^n \Gamma(n - s + \gamma)$ for all $1 \le s \le n$. -/
theorem IsFactoriallyDivergent.exists_abs_coeff_pow_le {α β : ℝ} {w : PowerSeries ℝ}
    (hw : IsFactoriallyDivergent α β w) (hw0 : constantCoeff w = 0) :
    ∃ D₀ > 0, ∃ γ > 0, ∀ s n : ℕ, 1 ≤ s → s ≤ n →
      |coeff n (w ^ s)| ≤ D₀ ^ s * α ^ n * Real.Gamma ((n : ℝ) - (s : ℝ) + γ) :=
  let ⟨D₀, hD₀, γ, hγ2, hb⟩ := exists_abs_coeff_pow_le_two_le hw hw0
  ⟨D₀, hD₀, γ, by linarith, hb⟩

private lemma rpow_mul_gamma_conv_le {A γ : ℝ} (hA : 1 ≤ A) (hγ : 0 < γ) (N m : ℕ) (hm : m ≤ N) :
    A ^ (N - m) * Real.Gamma ((m : ℝ) + γ) ≤ A ^ N * Real.Gamma γ + Real.Gamma ((N : ℝ) + γ) := by
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
  · simp only [Nat.sub_zero, Nat.cast_zero, zero_add]
    exact le_add_of_nonneg_right (Real.Gamma_pos_of_pos (by positivity)).le
  · rcases eq_or_lt_of_le hm with rfl | hmN
    · simp only [Nat.sub_self, pow_zero, one_mul]
      exact le_add_of_nonneg_left (mul_nonneg (pow_nonneg (by linarith) _)
        (Real.Gamma_pos_of_pos hγ).le)
    · have hN0 : 0 < N := hm_pos.trans hmN
      let t : ℝ := ((N : ℝ) - (m : ℝ)) / (N : ℝ); let s : ℝ := (m : ℝ) / (N : ℝ)
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
      have ht : 0 ≤ t :=
        div_nonneg (by have : (m : ℝ) ≤ N := Nat.cast_le.mpr hm; linarith) hN_pos.le
      have hs : 0 ≤ s := div_nonneg (Nat.cast_nonneg m) hN_pos.le
      have hts : t + s = 1 := by dsimp [t, s]; field_simp [hN_pos.ne']; ring
      have hc := Real.convexOn_log_Gamma.2 hγ (by linarith : 0 < (N : ℝ) + γ) ht hs hts
      simp only [Function.comp_apply, smul_eq_mul] at hc
      rw [show t * γ + s * ((N : ℝ) + γ) = (m : ℝ) + γ by
        dsimp [t, s]; field_simp [hN_pos.ne']; ring] at hc
      have hlog : Real.log (A ^ (N - m) * Real.Gamma ((m : ℝ) + γ)) ≤
          t * Real.log (A ^ N * Real.Gamma γ) + s * Real.log (Real.Gamma ((N : ℝ) + γ)) := by
        rw [Real.log_mul (pow_pos (by linarith) _).ne' (Real.Gamma_pos_of_pos (by positivity)).ne',
          Real.log_mul (pow_pos (by linarith) _).ne' (Real.Gamma_pos_of_pos hγ).ne',
          Real.log_pow, Real.log_pow, Nat.cast_sub hm]
        have htA : ((N : ℝ) - (m : ℝ)) * Real.log A = t * ((N : ℝ) * Real.log A) := by
          dsimp [t]; field_simp [hN_pos.ne']
        nlinarith
      have hmax : t * Real.log (A ^ N * Real.Gamma γ) + s * Real.log (Real.Gamma ((N : ℝ) + γ)) ≤
          Real.log (A ^ N * Real.Gamma γ + Real.Gamma ((N : ℝ) + γ)) := by
        have hg_pos : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
        have hgN_pos : 0 < Real.Gamma ((N : ℝ) + γ) := Real.Gamma_pos_of_pos (by positivity)
        have hAN_pos : 0 < A ^ N := pow_pos (by linarith) N
        have hle1 : Real.log (A ^ N * Real.Gamma γ) ≤
            Real.log (A ^ N * Real.Gamma γ + Real.Gamma ((N : ℝ) + γ)) :=
          Real.log_le_log (mul_pos hAN_pos hg_pos) (by linarith)
        have hle2 : Real.log (Real.Gamma ((N : ℝ) + γ)) ≤
            Real.log (A ^ N * Real.Gamma γ + Real.Gamma ((N : ℝ) + γ)) :=
          Real.log_le_log hgN_pos (by linarith [mul_pos hAN_pos hg_pos])
        have h1 : t * Real.log (A ^ N * Real.Gamma γ) ≤
            t * Real.log (A ^ N * Real.Gamma γ + Real.Gamma ((N : ℝ) + γ)) :=
          mul_le_mul_of_nonneg_left hle1 ht
        have h2 : s * Real.log (Real.Gamma ((N : ℝ) + γ)) ≤
            s * Real.log (A ^ N * Real.Gamma γ + Real.Gamma ((N : ℝ) + γ)) :=
          mul_le_mul_of_nonneg_left hle2 hs
        calc t * Real.log (A ^ N * Real.Gamma γ) + s * Real.log (Real.Gamma ((N : ℝ) + γ))
            ≤ (t + s) * Real.log (A ^ N * Real.Gamma γ + Real.Gamma ((N : ℝ) + γ)) := by linarith
          _ = Real.log (A ^ N * Real.Gamma γ + Real.Gamma ((N : ℝ) + γ)) := by rw [hts, one_mul]
      exact (Real.log_le_log_iff (mul_pos (pow_pos (by linarith) _)
        (Real.Gamma_pos_of_pos (by positivity))) (add_pos (mul_pos (pow_pos (by linarith) _)
          (Real.Gamma_pos_of_pos hγ)) (Real.Gamma_pos_of_pos (by positivity)))).mp
        (hlog.trans hmax)

private lemma hasFactorialExpansion_subst {α β : ℝ} {F w : PowerSeries ℝ}
    (hF : ∃ M B : ℝ, 0 < B ∧ ∀ s : ℕ, |coeff s F| ≤ M * B ^ s)
    (hw : IsFactoriallyDivergent α β w) (hw0 : constantCoeff w = 0) :
    HasFactorialExpansion α β (F.subst w)
      (fun k ↦ coeff k ((derivative F).subst w * asymptoticDeriv α β w)) := by
  obtain ⟨M₀, B, hB, hFb⟩ := hF
  obtain ⟨D₀, hD₀, γ, hγ2, hpow_b⟩ := exists_abs_coeff_pow_le_two_le hw hw0
  have hγ : 0 < γ := by linarith
  have hα := hw.alpha_pos; have hsubst : HasSubst w := HasSubst.of_constantCoeff_zero' hw0
  refine ⟨hα, Asymptotics.hasAllOrdersPoincareExpansion_iff.mpr fun R ↦ ?_⟩
  let S : ℕ := R + ⌈|γ - β|⌉₊ + 2
  let P_S : PowerSeries ℝ := ∑ s ∈ range S, C (coeff s F) * w ^ s
  let T_S : ℕ → ℝ := fun n ↦ ∑ s ∈ Ico S (n + 1), coeff s F * coeff n (w ^ s)
  have hP_exp : HasFactorialExpansion α β P_S (fun k ↦ coeff k (asymptoticDeriv α β P_S)) :=
    hasFactorialExpansion_asymptoticDeriv <|
      Subalgebra.sum_mem (factoriallyDivergentSubalgebra α β hα) fun s _ ↦
        Subalgebra.mul_mem (factoriallyDivergentSubalgebra α β hα)
          (isFactoriallyDivergent_C hα β _) (hw.pow s)
  have hP_deriv : asymptoticDeriv α β P_S =
      (∑ s ∈ range S, C ((s : ℝ) * coeff s F) * w ^ (s - 1)) * asymptoticDeriv α β w := by
    have hlin : ∀ m : ℕ, asymptoticDeriv α β (∑ s ∈ range m, C (coeff s F) * w ^ s) =
        (∑ s ∈ range m, C ((s : ℝ) * coeff s F) * w ^ (s - 1)) * asymptoticDeriv α β w := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        have hmem1 : IsFactoriallyDivergent α β (∑ s ∈ range m, C (coeff s F) * w ^ s) :=
          Subalgebra.sum_mem (factoriallyDivergentSubalgebra α β hα) fun s _ ↦
            (isFactoriallyDivergent_C hα β _).mul (hw.pow s)
        have hmem2 : IsFactoriallyDivergent α β (C (coeff m F) * w ^ m) :=
          (isFactoriallyDivergent_C hα β _).mul (hw.pow m)
        rw [sum_range_succ, asymptoticDeriv_add hmem1 hmem2, ih,
          asymptoticDeriv_mul (isFactoriallyDivergent_C hα β _) (hw.pow m), asymptoticDeriv_C,
          zero_mul, zero_add, asymptoticDeriv_pow hw m, sum_range_succ, add_mul]
        congr 1; ext k; simp [Algebra.smul_def, mul_assoc]; ring
    exact hlin S
  have hP_coeff_eq : ∀ k < R, coeff k (asymptoticDeriv α β P_S) =
      coeff k ((derivative F).subst w * asymptoticDeriv α β w) := by
    intro k hk; rw [hP_deriv, coeff_mul, coeff_mul]
    refine sum_congr rfl fun ij hij ↦ ?_
    have hij_k : ij.1 < R := by
      have : ij.1 + ij.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      omega
    congr 1
    have hcoeff_lt : ∀ s ≥ S, coeff ij.1 (w ^ (s - 1)) = 0 := fun s hs ↦
      coeff_of_lt_order ij.1 <| by
      have h1 : ((s - 1 : ℕ) : ℕ∞) ≤ (w ^ (s - 1)).order := by
        simpa using le_order_pow_of_constantCoeff_eq_zero (s - 1) hw0
      have hij_s : ij.1 < s - 1 := by omega
      exact lt_of_lt_of_le (Nat.cast_lt.mpr hij_s) h1
    have hder_eq : coeff ij.1 ((derivative F).subst w) =
        finsum (fun j : ℕ ↦ coeff j (derivative F) * coeff ij.1 (w ^ j)) := by
      simpa [smul_eq_mul] using coeff_subst' hsubst (derivative F) ij.1
    rw [hder_eq, finsum_eq_sum_of_support_subset _ (s := range (S - 1)) fun j hj ↦ by
      rw [mem_coe, mem_range]; by_contra hge; push Not at hge; apply hj
      have h0 : coeff ij.1 (w ^ j) = 0 := by simpa using hcoeff_lt (j + 1) (by omega)
      change coeff j (derivative F) * coeff ij.1 (w ^ j) = 0
      rw [h0, mul_zero]]
    have hsum1 : coeff ij.1 (∑ s ∈ range S, C ((s : ℝ) * coeff s F) * w ^ (s - 1)) =
        ∑ k ∈ range (S - 1), coeff ij.1 (C (((k + 1 : ℕ) : ℝ) * coeff (k + 1) F) * w ^ k) := by
      have hSeq : S = (S - 1) + 1 := by omega
      rw [map_sum, hSeq, sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, map_zero, add_zero, Nat.add_sub_cancel]
    rw [hsum1]
    exact (sum_congr rfl fun j _ ↦ by
      rw [coeff_C_mul, coeff_derivative]; push_cast; ring).symm
  have hT_bigO : T_S =O[atTop]
      (fun n : ℕ ↦ Asymptotics.factorialScale α β ((n : ℝ) - (R : ℝ))) := by
    let A₁ : ℝ := max (B * D₀) 1; have hA₁ : 1 ≤ A₁ := le_max_right _ _
    have hT_bound : ∀ n ≥ S, |T_S n| ≤
        (max M₀ 0 * (B * D₀) ^ S) *
          (((n : ℝ) + 1) * (A₁ * α) ^ n * Real.Gamma γ +
            ((n : ℝ) + 1) * α ^ n * Real.Gamma (((n - S : ℕ) : ℝ) + γ)) := by
      intro n hn; let N : ℕ := n - S; have hn_eq : n = S + N := (Nat.add_sub_of_le hn).symm
      calc |T_S n| ≤ ∑ s ∈ Ico S (n + 1), |coeff s F * coeff n (w ^ s)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ s ∈ Ico S (n + 1),
              (max M₀ 0 * B ^ s) * (D₀ ^ s * α ^ n * Real.Gamma ((n : ℝ) - (s : ℝ) + γ)) := by
            refine sum_le_sum fun s hs ↦ ?_
            have hsS := (mem_Ico.mp hs).1; have hsn : s ≤ n := Nat.le_of_lt_succ (mem_Ico.mp hs).2
            rw [abs_mul]
            exact mul_le_mul ((hFb s).trans (mul_le_mul_of_nonneg_right (le_max_left M₀ 0)
              (pow_nonneg hB.le s))) (hpow_b s n (by omega) hsn) (abs_nonneg _)
              (mul_nonneg (le_max_right M₀ 0) (pow_nonneg hB.le s))
        _ ≤ ∑ _s ∈ Ico S (n + 1), (max M₀ 0 * (B * D₀) ^ S) *
              (A₁ ^ N * α ^ n * Real.Gamma γ + α ^ n * Real.Gamma ((N : ℝ) + γ)) := by
            refine sum_le_sum fun s hs ↦ ?_
            have hsS := (mem_Ico.mp hs).1; have hsn : s ≤ n := Nat.le_of_lt_succ (mem_Ico.mp hs).2
            let m : ℕ := n - s; have hmN : m ≤ N := by dsimp [m, N]; omega
            have hN_m : N - m = s - S := by dsimp [m, N]; omega
            have hBD : (B * D₀) ^ s = (B * D₀) ^ S * (B * D₀) ^ (N - m) := by
              rw [hN_m, ← pow_add, Nat.add_sub_of_le hsS]
            have hA_le : (B * D₀) ^ (N - m) ≤ A₁ ^ (N - m) :=
              pow_le_pow_left₀ (mul_nonneg hB.le hD₀.le) (le_max_left _ _) _
            have hconv := rpow_mul_gamma_conv_le hA₁ hγ N m hmN
            have hsub_eq : (n : ℝ) - (s : ℝ) + γ = (m : ℝ) + γ := by rw [Nat.cast_sub hsn]
            calc (max M₀ 0 * B ^ s) * (D₀ ^ s * α ^ n * Real.Gamma ((n : ℝ) - (s : ℝ) + γ))
                = (max M₀ 0 * ((B * D₀) ^ s)) * (α ^ n * Real.Gamma ((m : ℝ) + γ)) := by
                  rw [hsub_eq, mul_pow]; ring
              _ = (max M₀ 0 * (B * D₀) ^ S) *
                    (α ^ n * ((B * D₀) ^ (N - m) * Real.Gamma ((m : ℝ) + γ))) := by
                  rw [hBD]; ring
              _ ≤ (max M₀ 0 * (B * D₀) ^ S) *
                    (α ^ n * (A₁ ^ (N - m) * Real.Gamma ((m : ℝ) + γ))) := by gcongr
              _ ≤ (max M₀ 0 * (B * D₀) ^ S) *
                    (α ^ n * (A₁ ^ N * Real.Gamma γ + Real.Gamma ((N : ℝ) + γ))) := by gcongr
              _ = (max M₀ 0 * (B * D₀) ^ S) *
                    (A₁ ^ N * α ^ n * Real.Gamma γ + α ^ n * Real.Gamma ((N : ℝ) + γ)) := by ring
        _ = ((Ico S (n + 1)).card : ℝ) * ((max M₀ 0 * (B * D₀) ^ S) *
              (A₁ ^ N * α ^ n * Real.Gamma γ + α ^ n * Real.Gamma ((N : ℝ) + γ))) := by simp
        _ ≤ ((n : ℝ) + 1) * ((max M₀ 0 * (B * D₀) ^ S) *
              (A₁ ^ n * α ^ n * Real.Gamma γ + α ^ n * Real.Gamma ((N : ℝ) + γ))) := by
            have hcard : ((Ico S (n + 1)).card : ℝ) ≤ (n : ℝ) + 1 := by
              rw [Nat.card_Ico]; exact_mod_cast (by omega : n + 1 - S ≤ n + 1)
            have hAN : A₁ ^ N ≤ A₁ ^ n := pow_le_pow_right₀ hA₁ (Nat.sub_le n S)
            gcongr
        _ = (max M₀ 0 * (B * D₀) ^ S) *
              (((n : ℝ) + 1) * (A₁ * α) ^ n * Real.Gamma γ +
                ((n : ℝ) + 1) * α ^ n * Real.Gamma (((n - S : ℕ) : ℝ) + γ)) := by
            rw [mul_pow]; ring
    have hgeom : (fun n : ℕ ↦ ((n : ℝ) + 1) * (A₁ * α) ^ n * Real.Gamma γ) =O[atTop]
        (fun n : ℕ ↦ Asymptotics.factorialScale α β ((n : ℝ) - (R : ℝ))) := by
      have hn_pow : (fun n : ℕ ↦ ((n : ℝ) + 1) * (A₁ * α) ^ n * Real.Gamma γ) =O[atTop]
          (fun n : ℕ ↦ (2 * A₁ * α) ^ n) :=
        Asymptotics.isBigO_iff.mpr ⟨Real.Gamma γ, Eventually.of_forall fun n ↦ by
          rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
          have h2 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n :=
            by exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
          calc ((n : ℝ) + 1) * (A₁ * α) ^ n * Real.Gamma γ
              ≤ (2 : ℝ) ^ n * (A₁ * α) ^ n * Real.Gamma γ := by gcongr
            _ = Real.Gamma γ * (2 * A₁ * α) ^ n := by
                rw [mul_pow, mul_pow]; ring⟩
      exact hn_pow.trans ((Asymptotics.geom_isLittleO_factorialScale hα
        (by positivity : 0 < 2 * A₁ * α) (β - (R : ℝ))).isBigO.congr_right
          fun n ↦ Asymptotics.factorialScale_sub_nat_eq α β n R)
    have hgam : (fun n : ℕ ↦ ((n : ℝ) + 1) * α ^ n * Real.Gamma (((n - S : ℕ) : ℝ) + γ)) =O[atTop]
        (fun n : ℕ ↦ Asymptotics.factorialScale α β ((n : ℝ) - (R : ℝ))) := by
      rw [Asymptotics.isBigO_iff]; refine ⟨2 * α ^ (R - β), ?_⟩
      filter_upwards [eventually_ge_atTop (max S (max (⌈2 * (|β| + (R : ℝ) + 2)⌉₊ + 1)
        (⌈(R : ℝ) + 2 - β⌉₊)))] with n hn
      have hnS : S ≤ n := le_of_max_le_left hn
      have hn1 : 2 * (|β| + (R : ℝ) + 2) ≤ (n : ℝ) := (Nat.le_ceil _).trans
        (Nat.cast_le.mpr (Nat.le_of_succ_le (le_of_max_le_left (le_of_max_le_right hn))))
      have hn2 : (R : ℝ) + 2 - β ≤ (n : ℝ) := (Nat.le_ceil _).trans
        (Nat.cast_le.mpr (le_of_max_le_right (le_of_max_le_right hn)))
      have hz_m1 : 0 < (n : ℝ) - (R : ℝ) - 1 + β := by linarith [neg_abs_le β]
      have hpos_r := Asymptotics.factorialScale_pos hα (by linarith : 0 < (n : ℝ) - (R : ℝ) + β)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hpos_r.le]
      have harg_le : ((n - S : ℕ) : ℝ) + γ ≤ (n : ℝ) - (R : ℝ) - 1 + β := by
        rw [Nat.cast_sub hnS]
        have h1 : γ - β ≤ (⌈|γ - β|⌉₊ : ℝ) := (le_abs_self _).trans (Nat.le_ceil _)
        dsimp [S]; push_cast; linarith
      have hg_mono : Real.Gamma (((n - S : ℕ) : ℝ) + γ) ≤
          Real.Gamma ((n : ℝ) - (R : ℝ) - 1 + β) :=
        Asymptotics.gamma_mono_of_two_le
          (by linarith [(Nat.cast_nonneg (n - S) : (0 : ℝ) ≤ (n - S : ℕ))]) harg_le
      have hn_two : (n : ℝ) + 1 ≤ 2 * ((n : ℝ) - (R : ℝ) - 1 + β) := by linarith [neg_abs_le β]
      have hg_step : ((n : ℝ) - (R : ℝ) - 1 + β) * Real.Gamma ((n : ℝ) - (R : ℝ) - 1 + β) =
          Real.Gamma ((n : ℝ) - (R : ℝ) + β) := by
        rw [show (n : ℝ) - (R : ℝ) + β = ((n : ℝ) - (R : ℝ) - 1 + β) + 1 by ring,
          Real.Gamma_add_one hz_m1.ne']
      have hpow_eq : α ^ (R - β) * α ^ ((n : ℝ) - (R : ℝ) + β) = α ^ n := by
        rw [← Real.rpow_add hα, show (R : ℝ) - β + ((n : ℝ) - (R : ℝ) + β) = (n : ℝ) by ring,
          Real.rpow_natCast]
      calc ((n : ℝ) + 1) * α ^ n * Real.Gamma (((n - S : ℕ) : ℝ) + γ)
          ≤ (2 * ((n : ℝ) - (R : ℝ) - 1 + β)) * α ^ n * Real.Gamma ((n : ℝ) - (R : ℝ) - 1 + β) := by
            gcongr
        _ = 2 * α ^ n * Real.Gamma ((n : ℝ) - (R : ℝ) + β) := by rw [← hg_step]; ring
        _ = 2 * α ^ (R - β) * Asymptotics.factorialScale α β ((n : ℝ) - (R : ℝ)) := by
            rw [Asymptotics.factorialScale_apply, ← hpow_eq]; ring
    obtain ⟨C₁, hC₁⟩ := Asymptotics.isBigO_iff.mp (hgeom.add hgam)
    refine Asymptotics.isBigO_iff.mpr ⟨(max M₀ 0 * (B * D₀) ^ S) * max C₁ 0, ?_⟩
    filter_upwards [eventually_ge_atTop (max S (⌈(R : ℝ) - β⌉₊ + 1)), hC₁] with n hn hC1
    have hnS : S ≤ n := le_of_max_le_left hn
    have hlt_R : (R : ℝ) - β < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil _)
      (Nat.cast_lt.mpr (Nat.lt_of_succ_le (le_of_max_le_right hn)))
    have hpos_rhs : 0 < Asymptotics.factorialScale α β ((n : ℝ) - (R : ℝ)) :=
      Asymptotics.factorialScale_pos hα (by linarith)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos_rhs] at hC1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos_rhs]
    have hpos_sum : 0 ≤ ((n : ℝ) + 1) * (A₁ * α) ^ n * Real.Gamma γ +
        ((n : ℝ) + 1) * α ^ n * Real.Gamma (((n - S : ℕ) : ℝ) + γ) := by
      have hg_arg : 0 < ((n - S : ℕ) : ℝ) + γ := by
        have : (0 : ℝ) ≤ ((n - S : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hA_nonneg : 0 ≤ A₁ * α := by positivity
      have h1 : 0 ≤ ((n : ℝ) + 1) * (A₁ * α) ^ n * Real.Gamma γ :=
        mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hA_nonneg _))
          (Real.Gamma_pos_of_pos hγ).le
      have h2 : 0 ≤ ((n : ℝ) + 1) * α ^ n * Real.Gamma (((n - S : ℕ) : ℝ) + γ) :=
        mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hα.le _))
          (Real.Gamma_pos_of_pos hg_arg).le
      exact add_nonneg h1 h2
    have hC1' : ((n : ℝ) + 1) * (A₁ * α) ^ n * Real.Gamma γ +
          ((n : ℝ) + 1) * α ^ n * Real.Gamma (((n - S : ℕ) : ℝ) + γ) ≤
        max C₁ 0 * Asymptotics.factorialScale α β ((n : ℝ) - (R : ℝ)) := by
      rw [← abs_of_nonneg hpos_sum]
      exact hC1.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hpos_rhs.le)
    calc |T_S n| ≤ (max M₀ 0 * (B * D₀) ^ S) *
          (((n : ℝ) + 1) * (A₁ * α) ^ n * Real.Gamma γ +
            ((n : ℝ) + 1) * α ^ n * Real.Gamma (((n - S : ℕ) : ℝ) + γ)) := hT_bound n hnS
      _ ≤ (max M₀ 0 * (B * D₀) ^ S) *
            (max C₁ 0 * Asymptotics.factorialScale α β ((n : ℝ) - (R : ℝ))) :=
          mul_le_mul_of_nonneg_left hC1' (by positivity)
      _ = (max M₀ 0 * (B * D₀) ^ S) * max C₁ 0 *
            Asymptotics.factorialScale α β ((n : ℝ) - (R : ℝ)) := by ring
  have hP_sub : (fun n : ℕ ↦ coeff n (F.subst w) - T_S n) =ᶠ[atTop] (fun n ↦ coeff n P_S) := by
    filter_upwards [eventually_ge_atTop S] with n hn
    have hsubst_n : coeff n (F.subst w) = finsum (fun s : ℕ ↦ coeff s F * coeff n (w ^ s)) := by
      simpa [smul_eq_mul] using coeff_subst' hsubst F n
    have hfin : finsum (fun s : ℕ ↦ coeff s F * coeff n (w ^ s)) =
        ∑ s ∈ range (n + 1), coeff s F * coeff n (w ^ s) := by
      refine finsum_eq_sum_of_support_subset _ fun s hs ↦ ?_
      rw [mem_coe, mem_range]; by_contra hge; push Not at hge; apply hs
      have h0 : coeff n (w ^ s) = 0 := coeff_of_lt_order n <| by
        have h1 : ((s : ℕ) : ℕ∞) ≤ (w ^ s).order := by
          simpa using le_order_pow_of_constantCoeff_eq_zero s hw0
        have hns : n < s := by omega
        exact lt_of_lt_of_le (Nat.cast_lt.mpr hns) h1
      change coeff s F * coeff n (w ^ s) = 0
      rw [h0, mul_zero]
    rw [hsubst_n, hfin, ← sum_range_add_sum_Ico _ (by omega : S ≤ n + 1)]
    dsimp [T_S, P_S]; rw [map_sum]
    rw [sum_congr rfl fun s _ ↦ coeff_C_mul n (w ^ s) (coeff s F)]; ring
  rw [Asymptotics.hasPoincareExpansion_iff]
  have hPR : (fun n : ℕ ↦ coeff n P_S - ∑ k ∈ range R,
        Asymptotics.factorialScale α β ((n : ℝ) - (k : ℝ)) •
          coeff k ((derivative F).subst w * asymptoticDeriv α β w)) =O[atTop]
      (fun n : ℕ ↦ Asymptotics.factorialScale α β ((n : ℝ) - (R : ℝ))) :=
    (Asymptotics.hasPoincareExpansion_iff.mp
      (Asymptotics.hasAllOrdersPoincareExpansion_iff.mp hP_exp.2 R)).congr_left fun n ↦
        congrArg (coeff n P_S - ·) (sum_congr rfl fun k hk ↦ by
          rw [hP_coeff_eq k (mem_range.mp hk)])
  refine (hPR.add hT_bigO).congr' (hP_sub.mono fun n hn ↦ ?_) EventuallyEq.rfl
  dsimp only
  have hn' : coeff n (F.subst w) - T_S n = coeff n P_S := hn
  rw [← hn']; ring

/-- Analytic post-composition: if $F$ has geometrically bounded coefficients and $w \in
\mathbb{R}^\alpha_\beta\llbracket x \rrbracket$ has $w_0 = 0$, then $F \circ w \in
\mathbb{R}^\alpha_\beta\llbracket x \rrbracket$. -/
theorem IsFactoriallyDivergent.subst {α β : ℝ} {F w : PowerSeries ℝ}
    (hF : ∃ M B : ℝ, 0 < B ∧ ∀ s : ℕ, |coeff s F| ≤ M * B ^ s)
    (hw : IsFactoriallyDivergent α β w) (hw0 : constantCoeff w = 0) :
    IsFactoriallyDivergent α β (F.subst w) := ⟨_, hasFactorialExpansion_subst hF hw hw0⟩

/-- Analytic post-composition chain rule:
$\mathcal{A}^\alpha_\beta(F \circ w) = (F' \circ w) \, \mathcal{A}^\alpha_\beta w$. -/
theorem asymptoticDeriv_subst {α β : ℝ} {F w : PowerSeries ℝ}
    (hF : ∃ M B : ℝ, 0 < B ∧ ∀ s : ℕ, |coeff s F| ≤ M * B ^ s)
    (hw : IsFactoriallyDivergent α β w) (hw0 : constantCoeff w = 0) :
    asymptoticDeriv α β (F.subst w) = (derivative F).subst w * asymptoticDeriv α β w := by
  rw [(hasFactorialExpansion_subst hF hw hw0).asymptoticDeriv_eq]; ext k; simp

/-! ### Multiplicative Inversion and Reciprocal-$n$ Poincaré Bridge -/

/-- Multiplicative inverse closure: if $f \in \mathbb{R}^\alpha_\beta\llbracket x \rrbracket$ and
$[x^0] f \ne 0$, then `Ring.inverse f` belongs to $\mathbb{R}^\alpha_\beta\llbracket x
\rrbracket$. -/
theorem IsFactoriallyDivergent.ringInverse {α β : ℝ} {f : PowerSeries ℝ}
    (hf : IsFactoriallyDivergent α β f) (hf0 : constantCoeff f ≠ 0) :
    IsFactoriallyDivergent α β (Ring.inverse f) := by
  let a : ℝ := constantCoeff f; let w : PowerSeries ℝ := 1 - C a⁻¹ * f
  have hw : IsFactoriallyDivergent α β w :=
    (isFactoriallyDivergent_one hf.alpha_pos β).sub
      ((isFactoriallyDivergent_C hf.alpha_pos β a⁻¹).mul hf)
  have hw0 : constantCoeff w = 0 := by simp [w, a, inv_mul_cancel₀ hf0]
  let G : PowerSeries ℝ := mk (fun _ ↦ a⁻¹)
  have hG : ∃ M B : ℝ, 0 < B ∧ ∀ s : ℕ, |coeff s G| ≤ M * B ^ s :=
    ⟨|a⁻¹|, 1, zero_lt_one, fun s ↦ by simp [G]⟩
  have hsubst : HasSubst w := HasSubst.of_constantCoeff_zero' hw0
  have hG_eq : G * (1 - X) = C a⁻¹ := by
    ext n; cases n with
    | zero => simp [G]
    | succ n => simp [G, mul_sub]
  have hsubst_mul : G.subst w * (1 - w) = C a⁻¹ := by
    have h1 := congrArg (PowerSeries.subst w) hG_eq
    rw [subst_mul hsubst, subst_sub hsubst, show PowerSeries.subst w (1 : PowerSeries ℝ) = 1 from by
      simpa using subst_C (a := w) (1 : ℝ), subst_X hsubst,
      show PowerSeries.subst w (C a⁻¹) = C a⁻¹ from subst_C (a := w) a⁻¹] at h1
    exact h1
  have h1w : 1 - w = C a⁻¹ * f := by dsimp [w]; ring
  have hf_mul : f * G.subst w = 1 := by
    have h2 : C a * (G.subst w * (C a⁻¹ * f)) = C a * C a⁻¹ := by rw [← h1w, hsubst_mul]
    rw [← map_mul, mul_inv_cancel₀ hf0, map_one] at h2
    calc f * G.subst w = (C a * C a⁻¹) * (f * G.subst w) := by
          rw [← map_mul, mul_inv_cancel₀ hf0, map_one, one_mul]
      _ = C a * (G.subst w * (C a⁻¹ * f)) := by ring
      _ = 1 := h2
  have hu : IsUnit f := isUnit_iff_constantCoeff.mpr (Ne.isUnit hf0)
  have hinv_eq : G.subst w = Ring.inverse f := by
    calc G.subst w = Ring.inverse f * f * G.subst w := by rw [Ring.inverse_mul_cancel f hu, one_mul]
      _ = Ring.inverse f * (f * G.subst w) := by rw [mul_assoc]
      _ = Ring.inverse f := by rw [hf_mul, mul_one]
  rw [← hinv_eq]; exact IsFactoriallyDivergent.subst hG hw hw0

/-- Multiplicative inverse derivation rule
$\mathcal{A}^\alpha_\beta(f^{-1}) = -(f^{-1})^2 \mathcal{A}^\alpha_\beta f$. -/
theorem asymptoticDeriv_ringInverse {α β : ℝ} {f : PowerSeries ℝ}
    (hf : IsFactoriallyDivergent α β f) (hf0 : constantCoeff f ≠ 0) :
    asymptoticDeriv α β (Ring.inverse f) = -(Ring.inverse f) ^ 2 * asymptoticDeriv α β f := by
  have hu : IsUnit f := isUnit_iff_constantCoeff.mpr (Ne.isUnit hf0)
  have hinv := hf.ringInverse hf0
  have hderiv : asymptoticDeriv α β (f * Ring.inverse f) = 0 := by
    rw [Ring.mul_inverse_cancel f hu, asymptoticDeriv_one]
  rw [asymptoticDeriv_mul hf hinv] at hderiv
  have h1 := congrArg (Ring.inverse f * ·) hderiv
  simp only [mul_add, mul_zero] at h1
  rw [mul_left_comm (Ring.inverse f) (asymptoticDeriv α β f), ← mul_assoc (Ring.inverse f) f,
    Ring.inverse_mul_cancel f hu, one_mul, ← neg_eq_iff_add_eq_zero] at h1
  calc asymptoticDeriv α β (Ring.inverse f)
      = -(asymptoticDeriv α β f * (Ring.inverse f * Ring.inverse f)) := h1.symm
    _ = -(Ring.inverse f) ^ 2 * asymptoticDeriv α β f := by rw [sq]; ring

theorem IsFactoriallyDivergent.inv {α β : ℝ} {f : PowerSeries ℝ}
    (hf : IsFactoriallyDivergent α β f) (hf0 : constantCoeff f ≠ 0) :
    IsFactoriallyDivergent α β f⁻¹ := by
  have hu : IsUnit f := isUnit_iff_constantCoeff.mpr (Ne.isUnit hf0)
  have hinv : Ring.inverse f = f⁻¹ := by
    have hmul : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel f hf0
    calc Ring.inverse f = Ring.inverse f * (f * f⁻¹) := by rw [hmul, mul_one]
      _ = (Ring.inverse f * f) * f⁻¹ := (mul_assoc _ _ _).symm
      _ = f⁻¹ := by rw [Ring.inverse_mul_cancel f hu, one_mul]
  simpa [hinv] using hf.ringInverse hf0

theorem asymptoticDeriv_inv {α β : ℝ} {f : PowerSeries ℝ}
    (hf : IsFactoriallyDivergent α β f) (hf0 : constantCoeff f ≠ 0) :
    asymptoticDeriv α β f⁻¹ = -f⁻¹ ^ 2 * asymptoticDeriv α β f := by
  have hu : IsUnit f := isUnit_iff_constantCoeff.mpr (Ne.isUnit hf0)
  have hinv : Ring.inverse f = f⁻¹ := by
    have hmul : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel f hf0
    calc Ring.inverse f = Ring.inverse f * (f * f⁻¹) := by rw [hmul, mul_one]
      _ = (Ring.inverse f * f) * f⁻¹ := (mul_assoc _ _ _).symm
      _ = f⁻¹ := by rw [Ring.inverse_mul_cancel f hu, one_mul]
  simpa [hinv] using asymptoticDeriv_ringInverse hf hf0

private lemma hasAllOrdersPoincareExpansion_inv_one_add_const_div {r : ℝ} :
    Asymptotics.HasAllOrdersPoincareExpansion atTop (fun k (n : ℕ) ↦ ((n : ℝ) ^ k)⁻¹)
      (fun n : ℕ ↦ (1 + r * (n : ℝ)⁻¹)⁻¹) (fun m ↦ (-r) ^ m) := by
  intro N
  rw [Asymptotics.hasPoincareExpansion_iff, Asymptotics.isBigO_iff]
  refine ⟨2 * |r| ^ N, (eventually_ge_atTop (max 1 ⌈2 * |r| + 1⌉₊)).mono fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (le_of_max_le_left hn)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hnr : 2 * |r| ≤ (n : ℝ) := by
    linarith [Nat.le_ceil (2 * |r| + 1),
      (Nat.cast_le.mpr (le_of_max_le_right hn) : (⌈2 * |r| + 1⌉₊ : ℝ) ≤ n)]
  have hq_abs : |r * (n : ℝ)⁻¹| ≤ 1 / 2 := by
    rw [abs_mul, abs_inv, abs_of_pos hn0, mul_inv_le_iff₀ hn0]; linarith
  have h1q : 1 / 2 ≤ |1 + r * (n : ℝ)⁻¹| := by
    have h := abs_sub_abs_le_abs_sub (1 : ℝ) (-(r * (n : ℝ)⁻¹))
    rw [abs_one, sub_neg_eq_add, abs_neg] at h; linarith
  have h1q_ne : (1 : ℝ) + r * (n : ℝ)⁻¹ ≠ 0 := abs_pos.mp (by linarith)
  have hsum : ∑ k ∈ range N, ((n : ℝ) ^ k)⁻¹ • (-r) ^ k =
      ∑ k ∈ range N, (-r * (n : ℝ)⁻¹) ^ k :=
    sum_congr rfl fun k _ ↦ by rw [smul_eq_mul, mul_pow, inv_pow, mul_comm]
  have hgeom : (1 + r * (n : ℝ)⁻¹)⁻¹ - ∑ k ∈ range N, (-r * (n : ℝ)⁻¹) ^ k =
      (1 + r * (n : ℝ)⁻¹)⁻¹ * (-r * (n : ℝ)⁻¹) ^ N := by
    apply mul_right_cancel₀ h1q_ne
    have hfac : 1 + r * (n : ℝ)⁻¹ = 1 - (-r * (n : ℝ)⁻¹) := by ring
    calc ((1 + r * (n : ℝ)⁻¹)⁻¹ - ∑ k ∈ range N, (-r * (n : ℝ)⁻¹) ^ k) * (1 + r * (n : ℝ)⁻¹)
        = 1 - (∑ k ∈ range N, (-r * (n : ℝ)⁻¹) ^ k) * (1 - (-r * (n : ℝ)⁻¹)) := by
          rw [sub_mul, inv_mul_cancel₀ h1q_ne, hfac]
      _ = (-r * (n : ℝ)⁻¹) ^ N * ((1 + r * (n : ℝ)⁻¹)⁻¹ * (1 + r * (n : ℝ)⁻¹)) := by
          rw [geom_sum_mul_neg, inv_mul_cancel₀ h1q_ne]; ring
      _ = (1 + r * (n : ℝ)⁻¹)⁻¹ * (-r * (n : ℝ)⁻¹) ^ N * (1 + r * (n : ℝ)⁻¹) := by ring
  rw [hsum, hgeom, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_mul, abs_neg,
    abs_of_pos (inv_pos.mpr hn0), abs_of_pos (inv_pos.mpr (pow_pos hn0 N)), mul_pow, inv_pow,
    ← mul_assoc]
  have h1q_inv : |(1 + r * (n : ℝ)⁻¹)⁻¹| ≤ 2 := by
    rw [abs_inv]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1q).trans_eq (by norm_num)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1q_inv (by positivity))
    (by positivity)

private lemma poincare_scale_ratio_expansion {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ∀ k : ℕ, ∃ b : ℕ → ℝ, b k = α⁻¹ ^ k ∧ (∀ m < k, b m = 0) ∧
      Asymptotics.HasAllOrdersPoincareExpansion atTop (fun m (n : ℕ) ↦ ((n : ℝ) ^ m)⁻¹)
        (fun n : ℕ ↦ Asymptotics.factorialScale α β ((n : ℝ) - (k : ℝ)) /
          Asymptotics.factorialScale α β n) b := by
  intro k; induction k with
  | zero =>
    refine ⟨fun m ↦ if m = 0 then 1 else 0, by simp, fun m hm ↦ by omega, fun N ↦ ?_⟩
    rcases N with _ | N
    · rw [Asymptotics.hasPoincareExpansion_zero]
      have hon : (fun _ : ℕ ↦ (1 : ℝ)) =O[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 0)⁻¹) := by
        simpa using Asymptotics.isBigO_refl (fun _ : ℕ ↦ (1 : ℝ)) atTop
      refine hon.congr' ?_ EventuallyEq.rfl
      filter_upwards [Asymptotics.eventually_factorialScale_pos hα β 0] with n hn
      have hn_ne : Asymptotics.factorialScale α β n ≠ 0 := by simpa using hn.ne'
      simp [div_self hn_ne]
    · rw [Asymptotics.hasPoincareExpansion_iff]
      refine (Asymptotics.isBigO_zero _ atTop).congr' ?_ EventuallyEq.rfl
      filter_upwards [Asymptotics.eventually_factorialScale_pos hα β 0] with n hn
      have hn_ne : Asymptotics.factorialScale α β n ≠ 0 := by simpa using hn.ne'
      simp only [Nat.cast_zero, sub_zero]
      rw [sum_range_succ', ite_eq_left rfl, sum_eq_zero fun j _ ↦ by simp, zero_add, smul_eq_mul,
        pow_zero, inv_one, one_mul, div_self hn_ne, sub_self]
  | succ k ih =>
    obtain ⟨b, hbk, hb0, hb_exp⟩ := ih
    have hpsi : (fun n : ℕ ↦ (n : ℝ)⁻¹) =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
      (Asymptotics.isAsymptoticScale_inv_pow_atTop.isLittleO 0).comp_tendsto
          tendsto_natCast_atTop_atTop
        |>.congr' (Eventually.of_forall fun _ ↦ by simp) (Eventually.of_forall fun _ ↦ by simp)
    have hb_exp' : Asymptotics.HasAllOrdersPoincareExpansion atTop
        (fun m (n : ℕ) ↦ ((n : ℝ)⁻¹) ^ m)
        (fun n : ℕ ↦ Asymptotics.factorialScale α β ((n : ℝ) - (k : ℝ)) /
          Asymptotics.factorialScale α β n) b := by
      intro N; simpa [inv_pow] using hb_exp N
    let r : ℝ := β - (k + 1 : ℕ)
    have hinv_exp := hasAllOrdersPoincareExpansion_inv_one_add_const_div (r := r)
    let g_fac (n : ℕ) : ℝ := α⁻¹ * (n : ℝ)⁻¹ * (1 + r * (n : ℝ)⁻¹)⁻¹
    have hg_exp : Asymptotics.HasAllOrdersPoincareExpansion atTop (fun m (n : ℕ) ↦ ((n : ℝ)⁻¹) ^ m)
        g_fac (fun m ↦ match m with | 0 => 0 | j + 1 => α⁻¹ * (-r) ^ j) := by
      intro N
      rcases N with _ | M
      · rw [Asymptotics.hasPoincareExpansion_zero]
        have h0' : (fun n : ℕ ↦ α⁻¹ * (n : ℝ)⁻¹ * (1 + r * (n : ℝ)⁻¹)⁻¹) =O[atTop]
            (fun _ : ℕ ↦ (1 : ℝ)) :=
          ((hpsi.isBigO.const_mul_left α⁻¹).mul
            (Asymptotics.hasPoincareExpansion_zero.mp (hinv_exp 0))).congr'
            (Eventually.of_forall fun n ↦ by simp [mul_assoc])
            (Eventually.of_forall fun _ ↦ by simp)
        simpa [g_fac] using h0'
      · rw [Asymptotics.hasPoincareExpansion_iff]
        have hM := Asymptotics.hasPoincareExpansion_iff.mp (hinv_exp M)
        refine ((hM.const_mul_left α⁻¹).mul (Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ)⁻¹)
          atTop)).congr' ?_ ?_
        · filter_upwards [eventually_ge_atTop 1] with n _
          dsimp only [g_fac]
          rw [sum_range_succ', pow_zero, smul_zero, add_zero]
          have hsum_eq : α⁻¹ * (∑ j ∈ range M, ((n : ℝ) ^ j)⁻¹ • (-r) ^ j) * (n : ℝ)⁻¹ =
              ∑ j ∈ range M, ((n : ℝ)⁻¹) ^ (j + 1) • (α⁻¹ * (-r) ^ j) := by
            rw [mul_sum, sum_mul]
            refine sum_congr rfl fun j _ ↦ ?_
            rw [smul_eq_mul, smul_eq_mul, pow_succ, inv_pow]; ring
          have hmain : α⁻¹ * ((1 + r * (n : ℝ)⁻¹)⁻¹ -
                ∑ j ∈ range M, ((n : ℝ) ^ j)⁻¹ • (-r) ^ j) * (n : ℝ)⁻¹ =
              α⁻¹ * (n : ℝ)⁻¹ * (1 + r * (n : ℝ)⁻¹)⁻¹ -
                ∑ j ∈ range M, ((n : ℝ)⁻¹) ^ (j + 1) • (α⁻¹ * (-r) ^ j) := by
            rw [mul_sub, sub_mul, hsum_eq, mul_right_comm]
          exact hmain
        · filter_upwards [eventually_ge_atTop 1] with n _
          change ((n : ℝ) ^ M)⁻¹ * (n : ℝ)⁻¹ = (n : ℝ)⁻¹ ^ (M + 1)
          rw [pow_succ, ← inv_pow]
    have hmul_exp := hb_exp'.mul_pow hpsi hg_exp
    let c_new : ℕ → ℝ := fun m ↦ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m,
      b ij.1 * (match ij.2 with | 0 => 0 | j + 1 => α⁻¹ * (-r) ^ j)
    refine ⟨c_new, ?_, ?_, ?_⟩
    · dsimp [c_new]
      rw [Finset.sum_eq_single (k, 1)]
      · simp [hbk, pow_succ]
      · rintro ⟨i, j⟩ hij hne
        have hij_s : i + j = k + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        rcases j with _ | j
        · simp
        · by_cases hi : i < k
          · simp [hb0 i hi]
          · have : i = k ∧ j = 0 := by omega
            exact absurd (Prod.ext this.1 (by rw [this.2])) hne
      · intro hmem
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl :
          (k, 1) ∈ Finset.HasAntidiagonal.antidiagonal (k + 1)) hmem
    · intro m hm
      dsimp [c_new]
      refine sum_eq_zero fun ⟨i, j⟩ hij ↦ ?_
      have hij_s : i + j = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      rcases j with _ | j
      · simp
      · rw [hb0 i (by omega), zero_mul]
    · have hcongr : (fun x : ℕ ↦ Asymptotics.factorialScale α β ((x : ℝ) - (k : ℝ)) /
            Asymptotics.factorialScale α β x * g_fac x) =ᶠ[atTop]
          (fun n : ℕ ↦ Asymptotics.factorialScale α β ((n : ℝ) - ((k + 1 : ℕ) : ℝ)) /
            Asymptotics.factorialScale α β n) := by
        filter_upwards [eventually_gt_atTop (max 0 ⌈(k + 1 : ℝ) - β⌉₊),
          Asymptotics.eventually_factorialScale_pos hα β 0] with n hn1 hn0
        have hlt : ((k + 1 : ℕ) : ℝ) - β < (n : ℝ) := by
          push_cast
          exact lt_of_le_of_lt (Nat.le_ceil _)
            (Nat.cast_lt.mpr (lt_of_le_of_lt (le_max_right _ _) hn1))
        have hn_pos : (0 : ℝ) < (n : ℝ) := by
          exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hn1 : 0 < n)
        have hz : 0 < (n : ℝ) - ((k + 1 : ℕ) : ℝ) + β := by linarith
        have hstep : Asymptotics.factorialScale α β ((n : ℝ) - (k : ℝ)) =
            α * ((n : ℝ) - ((k + 1 : ℕ) : ℝ) + β) *
              Asymptotics.factorialScale α β ((n : ℝ) - ((k + 1 : ℕ) : ℝ)) := by
          rw [show (n : ℝ) - (k : ℝ) = ((n : ℝ) - ((k + 1 : ℕ) : ℝ)) + 1 by push_cast; ring,
            Asymptotics.factorialScale_add_one hα hz]
        have hfac : α * ((n : ℝ) - ((k + 1 : ℕ) : ℝ) + β) = α * (n : ℝ) * (1 + r * (n : ℝ)⁻¹) := by
          dsimp [r]; field_simp [hn_pos.ne']; ring
        have h1r_ne : 1 + r * (n : ℝ)⁻¹ ≠ 0 := by
          rw [show 1 + r * (n : ℝ)⁻¹ = ((n : ℝ) - ((k + 1 : ℕ) : ℝ) + β) / (n : ℝ) by
            dsimp [r]; field_simp [hn_pos.ne']; ring]
          exact div_ne_zero hz.ne' hn_pos.ne'
        have hnr_ne : (n : ℝ) + r ≠ 0 := by
          dsimp [r]; rw [Nat.cast_add, Nat.cast_one] at hz; linarith
        dsimp only [g_fac]; rw [hstep, hfac]
        field_simp [hα.ne', hn_pos.ne', h1r_ne, hnr_ne,
          (by simpa using hn0.ne' : Asymptotics.factorialScale α β n ≠ 0)]
      intro N
      simpa [inv_pow] using (hmul_exp.congr_left hcongr) N

/-- Reciprocal-$n$ Poincaré expansion bridge: if `HasFactorialExpansion α β f c`, then there
exists $d : \mathbb{N} \to \mathbb{R}$ with $d_0 = c_0$ such that
$n \mapsto f_n / \Gamma^\alpha_\beta(n)$ has an all-orders Poincaré expansion along $(n^k)^{-1}$. -/
theorem hasAllOrdersPoincareExpansion_div_factorialScale {α β : ℝ} {f : PowerSeries ℝ}
    {c : ℕ → ℝ} (hc : HasFactorialExpansion α β f c) :
    ∃ d : ℕ → ℝ, d 0 = c 0 ∧
      Asymptotics.HasAllOrdersPoincareExpansion atTop (fun k (n : ℕ) ↦ ((n : ℝ) ^ k)⁻¹)
        (fun n : ℕ ↦ coeff n f / Asymptotics.factorialScale α β n) d := by
  have hα := hc.1
  choose b hb_k hb_0 hb_exp using poincare_scale_ratio_expansion hα β
  let d : ℕ → ℝ := fun m ↦ ∑ k ∈ range (m + 1), c k * b k m
  refine ⟨d, ?_, fun N ↦ ?_⟩
  · simp [d, hb_k 0]
  · rw [Asymptotics.hasPoincareExpansion_iff]
    have hrem : (fun n : ℕ ↦ (coeff n f - ∑ k ∈ range N,
          Asymptotics.factorialScale α β ((n : ℝ) - (k : ℝ)) * c k) /
          Asymptotics.factorialScale α β n) =O[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ N)⁻¹) := by
      have hN := Asymptotics.hasPoincareExpansion_iff.mp
        (Asymptotics.hasAllOrdersPoincareExpansion_iff.mp hc.2 N)
      have hratio : (fun n : ℕ ↦ Asymptotics.factorialScale α β ((n : ℝ) - (N : ℝ)) /
            Asymptotics.factorialScale α β n) =O[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ N)⁻¹) := by
        have h0 := Asymptotics.hasPoincareExpansion_zero.mp (hb_exp N 0)
        rcases N with _ | N'
        · simpa using h0
        · have hN1 := Asymptotics.hasPoincareExpansion_iff.mp (hb_exp (N' + 1) (N' + 1))
          have hsum0 : ∀ n : ℕ, ∑ m ∈ range (N' + 1), ((n : ℝ) ^ m)⁻¹ • b (N' + 1) m = 0 :=
            fun n ↦ sum_eq_zero fun m hm ↦ by rw [hb_0 (N' + 1) m (mem_range.mp hm), smul_zero]
          exact hN1.congr_left fun n ↦ by rw [hsum0 n, sub_zero]
      obtain ⟨C₁, hC₁⟩ := Asymptotics.isBigO_iff.mp hN
      obtain ⟨C₂, hC₂⟩ := Asymptotics.isBigO_iff.mp hratio
      rw [Asymptotics.isBigO_iff]; refine ⟨max C₁ 0 * max C₂ 0, ?_⟩
      filter_upwards [hC₁, hC₂, Asymptotics.eventually_factorialScale_pos hα β 0]
        with n hn1 hn2 hn0
      have hfs_pos : 0 < Asymptotics.factorialScale α β n := by simpa using hn0
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hn1 hn2 ⊢
      have h1 : |coeff n f - ∑ k ∈ range N,
            Asymptotics.factorialScale α β ((n : ℝ) - (k : ℝ)) * c k| ≤
          max C₁ 0 * |Asymptotics.factorialScale α β ((n : ℝ) - (N : ℝ))| :=
        hn1.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (abs_nonneg _))
      have h2 : |Asymptotics.factorialScale α β ((n : ℝ) - (N : ℝ)) /
            Asymptotics.factorialScale α β n| ≤ max C₂ 0 * |((n : ℝ) ^ N)⁻¹| :=
        hn2.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (abs_nonneg _))
      calc |(coeff n f - ∑ k ∈ range N, Asymptotics.factorialScale α β ((n : ℝ) - (k : ℝ)) * c k) /
              Asymptotics.factorialScale α β n|
          = |coeff n f - ∑ k ∈ range N, Asymptotics.factorialScale α β ((n : ℝ) - (k : ℝ)) * c k| /
              Asymptotics.factorialScale α β n := by rw [abs_div, abs_of_pos hfs_pos]
        _ ≤ (max C₁ 0 * |Asymptotics.factorialScale α β ((n : ℝ) - (N : ℝ))|) /
              Asymptotics.factorialScale α β n := div_le_div_of_nonneg_right h1 hfs_pos.le
        _ = max C₁ 0 * |Asymptotics.factorialScale α β ((n : ℝ) - (N : ℝ)) /
              Asymptotics.factorialScale α β n| := by
            rw [abs_div, abs_of_pos hfs_pos, mul_div_assoc]
        _ ≤ max C₁ 0 * (max C₂ 0 * |((n : ℝ) ^ N)⁻¹|) :=
            mul_le_mul_of_nonneg_left h2 (le_max_right C₁ 0)
        _ = max C₁ 0 * max C₂ 0 * |((n : ℝ) ^ N)⁻¹| := by ring
    have hterms : (fun n : ℕ ↦ ∑ k ∈ range N, c k *
          (Asymptotics.factorialScale α β ((n : ℝ) - (k : ℝ)) / Asymptotics.factorialScale α β n -
            ∑ m ∈ range N, ((n : ℝ) ^ m)⁻¹ * b k m)) =O[atTop]
        (fun n : ℕ ↦ ((n : ℝ) ^ N)⁻¹) :=
      Asymptotics.IsBigO.fun_sum fun k _ ↦
        ((Asymptotics.hasPoincareExpansion_iff.mp (hb_exp k N)).const_mul_left (c k)).congr_left
          fun n ↦ by simp only [smul_eq_mul]
    refine (hrem.add hterms).congr_left fun n ↦ ?_
    have hd_sum : ∑ m ∈ range N, ((n : ℝ) ^ m)⁻¹ • d m =
        ∑ k ∈ range N, c k * ∑ m ∈ range N, ((n : ℝ) ^ m)⁻¹ * b k m := by
      have h1 : ∀ m ∈ range N, ((n : ℝ) ^ m)⁻¹ • d m =
          ∑ k ∈ range N, (if k ≤ m then c k * (((n : ℝ) ^ m)⁻¹ * b k m) else 0) := by
        intro m hm
        have hmN : m < N := mem_range.mp hm
        rw [smul_eq_mul]; dsimp [d]; rw [mul_sum, ← sum_filter]
        rw [show (range N).filter (fun k ↦ k ≤ m) = range (m + 1) by
          ext k; simp only [mem_filter, mem_range]; omega]
        refine sum_congr rfl fun k _ ↦ by ring
      rw [sum_congr rfl h1, sum_comm]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun m _ ↦ ?_
      by_cases hkm : k ≤ m
      · rw [ite_eq_left hkm]
      · rw [ite_eq_right hkm, hb_0 k m (lt_of_not_ge hkm), mul_zero, mul_zero]
    have hmul_sum : ∑ k ∈ range N, c k *
          (Asymptotics.factorialScale α β ((n : ℝ) - (k : ℝ)) / Asymptotics.factorialScale α β n -
            ∑ m ∈ range N, ((n : ℝ) ^ m)⁻¹ * b k m) =
        (∑ k ∈ range N, Asymptotics.factorialScale α β ((n : ℝ) - (k : ℝ)) * c k /
            Asymptotics.factorialScale α β n) -
          ∑ k ∈ range N, c k * ∑ m ∈ range N, ((n : ℝ) ^ m)⁻¹ * b k m := by
      simp only [mul_sub, sum_sub_distrib]
      congr 1; exact sum_congr rfl fun k _ ↦ by ring
    change ((coeff n f - ∑ k ∈ range N, Asymptotics.factorialScale α β ((n : ℝ) - (k : ℝ)) * c k) /
          Asymptotics.factorialScale α β n) +
        ∑ k ∈ range N, c k *
          (Asymptotics.factorialScale α β ((n : ℝ) - (k : ℝ)) / Asymptotics.factorialScale α β n -
            ∑ m ∈ range N, ((n : ℝ) ^ m)⁻¹ * b k m) =
      coeff n f / Asymptotics.factorialScale α β n - ∑ m ∈ range N, ((n : ℝ) ^ m)⁻¹ • d m
    rw [hd_sum, hmul_sum, sub_div, ← sum_div]; ring

/-! ### Concrete Witnesses -/

/-- The shifted factorial series $f_{\mathrm{fac}}(x) = \sum_{n \ge 1} (n - 1)! \, x^n$. -/
noncomputable def factorialSeries : PowerSeries ℝ :=
  mk fun n ↦ if n = 0 then 0 else ((n - 1).factorial : ℝ)

lemma factorialSeries_def :
    factorialSeries = mk (fun n ↦ if n = 0 then 0 else ((n - 1).factorial : ℝ)) := rfl

@[simp, grind =]
lemma coeff_factorialSeries (n : ℕ) :
    coeff n factorialSeries = if n = 0 then 0 else ((n - 1).factorial : ℝ) := coeff_mk n _

private lemma hasFactorialExpansion_factorialSeries :
    HasFactorialExpansion 1 0 factorialSeries (fun k ↦ if k = 0 then 1 else 0) := by
  refine ⟨zero_lt_one, Asymptotics.hasAllOrdersPoincareExpansion_iff.mpr fun R ↦ ?_⟩
  rcases R with _ | R
  · rw [Asymptotics.hasPoincareExpansion_zero]
    refine (Asymptotics.isBigO_refl (fun n : ℕ ↦ Asymptotics.factorialScale 1 0 ((n : ℝ) - (0 : ℕ)))
      atTop).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Asymptotics.factorialScale_apply, coeff_factorialSeries, ite_eq_right (Nat.succ_ne_zero m),
      show m.succ - 1 = m by omega, Nat.cast_zero, sub_zero, add_zero, Real.one_rpow, one_mul,
      Nat.cast_succ, Real.Gamma_nat_eq_factorial]
  · rw [Asymptotics.hasPoincareExpansion_iff]
    refine (Asymptotics.isBigO_zero _ atTop).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change 0 = coeff m.succ factorialSeries - ∑ k ∈ range (R + 1),
      Asymptotics.factorialScale 1 0 ((m.succ : ℝ) - (k : ℝ)) • (if k = 0 then (1 : ℝ) else 0)
    rw [coeff_factorialSeries, ite_eq_right (Nat.succ_ne_zero m), show m.succ - 1 = m by omega,
      sum_range_succ', ite_eq_left rfl, sum_eq_zero fun j _ ↦ by simp, zero_add, smul_eq_mul,
      mul_one, Nat.cast_zero, sub_zero, Asymptotics.factorialScale_apply, Real.one_rpow, one_mul,
      add_zero, Nat.cast_succ, Real.Gamma_nat_eq_factorial, sub_self]

theorem isFactoriallyDivergent_factorialSeries : IsFactoriallyDivergent 1 0 factorialSeries :=
  ⟨_, hasFactorialExpansion_factorialSeries⟩

theorem asymptoticDeriv_factorialSeries : asymptoticDeriv 1 0 factorialSeries = 1 := by
  rw [hasFactorialExpansion_factorialSeries.asymptoticDeriv_eq]
  ext k; rcases k with _ | k <;> simp

/-- The double-factorial chord-diagram series $1 + \sum_{n \ge 1} (2n - 1)!! \, x^n$. -/
noncomputable def doubleFactorialSeries : PowerSeries ℝ :=
  mk fun n ↦ ((2 * n - 1 : ℕ)‼ : ℝ)

lemma doubleFactorialSeries_def :
    doubleFactorialSeries = mk (fun n ↦ ((2 * n - 1 : ℕ)‼ : ℝ)) := rfl

@[simp, grind =]
lemma coeff_doubleFactorialSeries (n : ℕ) :
    coeff n doubleFactorialSeries = ((2 * n - 1 : ℕ)‼ : ℝ) := coeff_mk n _

private lemma hasFactorialExpansion_doubleFactorialSeries :
    HasFactorialExpansion 2 (1 / 2) doubleFactorialSeries
      (fun k ↦ if k = 0 then (Real.sqrt (2 * Real.pi))⁻¹ else 0) := by
  refine ⟨by norm_num, Asymptotics.hasAllOrdersPoincareExpansion_iff.mpr fun R ↦ ?_⟩
  have hid : ∀ n : ℕ, ((2 * n - 1 : ℕ)‼ : ℝ) =
      Asymptotics.factorialScale 2 (1 / 2) n * (Real.sqrt (2 * Real.pi))⁻¹ := fun n ↦ by
    rw [Asymptotics.factorialScale_apply, Real.Gamma_nat_add_half n]
    have hpow : (2 : ℝ) ^ ((n : ℝ) + 1 / 2) = (2 : ℝ) ^ n * Real.sqrt 2 := by
      rw [Real.rpow_add two_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
    rw [hpow, Real.sqrt_mul two_pos.le, mul_inv]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  rcases R with _ | R
  · rw [Asymptotics.hasPoincareExpansion_zero]
    refine ((Asymptotics.isBigO_refl (fun n : ℕ ↦ Asymptotics.factorialScale 2 (1 / 2)
        ((n : ℝ) - (0 : ℕ))) atTop).const_mul_left (Real.sqrt (2 * Real.pi))⁻¹).congr'
      (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [coeff_doubleFactorialSeries, hid n, Nat.cast_zero, sub_zero, mul_comm]
  · rw [Asymptotics.hasPoincareExpansion_iff]
    refine (Asymptotics.isBigO_zero _ atTop).congr'
      (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [coeff_doubleFactorialSeries, sum_range_succ', ite_eq_left rfl,
      sum_eq_zero fun j _ ↦ by simp, zero_add, smul_eq_mul, Nat.cast_zero, sub_zero, ← hid n,
      sub_self]

theorem isFactoriallyDivergent_doubleFactorialSeries :
    IsFactoriallyDivergent 2 (1 / 2) doubleFactorialSeries :=
  ⟨_, hasFactorialExpansion_doubleFactorialSeries⟩

theorem asymptoticDeriv_doubleFactorialSeries :
    asymptoticDeriv 2 (1 / 2) doubleFactorialSeries = C (1 / Real.sqrt (2 * Real.pi)) := by
  rw [hasFactorialExpansion_doubleFactorialSeries.asymptoticDeriv_eq]
  ext k; rcases k with _ | k <;> simp [one_div]

theorem isFactoriallyDivergent_ringInverse_doubleFactorialSeries :
    IsFactoriallyDivergent 2 (1 / 2) (Ring.inverse doubleFactorialSeries) :=
  isFactoriallyDivergent_doubleFactorialSeries.ringInverse (by
    rw [← coeff_zero_eq_constantCoeff, coeff_doubleFactorialSeries]; simp)

/-- Non-membership witness series $f_{\mathrm{sq}}(x) = \sum_{n \ge 0} (n!)^2 x^n$. -/
noncomputable def factorialSqSeries : PowerSeries ℝ :=
  mk fun n ↦ ((n.factorial : ℝ) ^ 2)

lemma factorialSqSeries_def : factorialSqSeries = mk (fun n ↦ ((n.factorial : ℝ) ^ 2)) := rfl

@[simp, grind =]
lemma coeff_factorialSqSeries (n : ℕ) :
    coeff n factorialSqSeries = (n.factorial : ℝ) ^ 2 := coeff_mk n _

/-- Non-membership witness: $\sum_{n \ge 0} (n!)^2 x^n \notin \mathbb{R}^\alpha_\beta\llbracket x
\rrbracket$ for any $\alpha, \beta \in \mathbb{R}$. -/
theorem not_isFactoriallyDivergent_factorialSqSeries (α β : ℝ) :
    ¬ IsFactoriallyDivergent α β factorialSqSeries := by
  rintro ⟨c, hα, hc⟩
  have h0 : (fun n : ℕ ↦ ((n.factorial : ℝ) ^ 2)) =O[atTop]
      (fun n : ℕ ↦ Asymptotics.factorialScale α β n) := by
    simpa using Asymptotics.hasPoincareExpansion_zero.mp
      (Asymptotics.hasAllOrdersPoincareExpansion_iff.mp hc 0)
  obtain ⟨C, hC_ev⟩ := Asymptotics.isBigO_iff.mp h0
  let m : ℕ := ⌈max β 2⌉₊
  have hmβ : β ≤ (m : ℝ) := (le_max_left β 2).trans (Nat.le_ceil _)
  let K : ℝ := max C 1 * α ^ β * (2 : ℝ) ^ m * (m.factorial : ℝ)
  have hK : 0 < K := mul_pos (mul_pos (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right C 1))
    (Real.rpow_pos_of_pos hα β)) (by positivity)) (Nat.cast_pos.mpr m.factorial_pos)
  have hlim : Tendsto (fun n : ℕ ↦ (2 * α) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) :=
    (Real.summable_pow_div_factorial (2 * α)).tendsto_atTop_zero
  obtain ⟨n, hn1, hn2⟩ := (hC_ev.and ((eventually_ge_atTop ⌈2 - β⌉₊).and
    (hlim.eventually (gt_mem_nhds (inv_pos.mpr hK))))).exists
  have hnβ : 2 ≤ (n : ℝ) + β := by
    linarith [Nat.le_ceil (2 - β), (Nat.cast_le.mpr hn2.1 : (⌈2 - β⌉₊ : ℝ) ≤ n)]
  have hpos_fs : 0 < Asymptotics.factorialScale α β n :=
    Asymptotics.factorialScale_pos hα (by linarith)
  have hbound : (n.factorial : ℝ) ^ 2 ≤ C * Asymptotics.factorialScale α β n := by
    have h := hn1; rwa [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hpos_fs.le] at h
  have hg_le : Real.Gamma ((n : ℝ) + β) ≤ ((n + m).factorial : ℝ) := by
    have hg : Real.Gamma ((n : ℝ) + β) ≤ Real.Gamma (((n + m + 1 : ℕ) : ℝ)) :=
      Asymptotics.gamma_mono_of_two_le hnβ (by push_cast; linarith)
    have hgam : Real.Gamma (((n + m + 1 : ℕ) : ℝ)) = ((n + m).factorial : ℝ) := by
      simpa using Real.Gamma_nat_eq_factorial (n + m)
    exact hg.trans_eq hgam
  have hfac_le : ((n + m).factorial : ℝ) ≤
      (2 : ℝ) ^ (n + m) * (n.factorial : ℝ) * (m.factorial : ℝ) := by
    have hch : (n + m).choose m ≤ 2 ^ (n + m) :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (mem_range.mpr (Nat.le_add_left m n |>.trans_lt (Nat.lt_succ_self _)))).trans_eq
        (Nat.sum_range_choose (n + m))
    have hmul : (n + m).factorial = (n + m).choose m * n.factorial * m.factorial := by
      rw [← Nat.add_choose_mul_factorial_mul_factorial n m]
    exact_mod_cast hmul ▸ Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hch)
  have hfs_le : Asymptotics.factorialScale α β n ≤
      α ^ β * (2 : ℝ) ^ m * (m.factorial : ℝ) * (n.factorial : ℝ) * (2 * α) ^ n := by
    rw [Asymptotics.factorialScale_apply, Real.rpow_add hα, Real.rpow_natCast]
    calc α ^ n * α ^ β * Real.Gamma ((n : ℝ) + β)
        = α ^ β * α ^ n * Real.Gamma ((n : ℝ) + β) := by ring
      _ ≤ α ^ β * α ^ n * ((2 : ℝ) ^ (n + m) * (n.factorial : ℝ) * (m.factorial : ℝ)) := by
          gcongr; exact hg_le.trans hfac_le
      _ = α ^ β * (2 : ℝ) ^ m * (m.factorial : ℝ) * (n.factorial : ℝ) * (2 * α) ^ n := by
          rw [pow_add, mul_pow]; ring
  have hsq : (n.factorial : ℝ) * (n.factorial : ℝ) ≤ (K * (2 * α) ^ n) * (n.factorial : ℝ) := by
    calc (n.factorial : ℝ) * (n.factorial : ℝ) = (n.factorial : ℝ) ^ 2 := (sq _).symm
      _ ≤ C * Asymptotics.factorialScale α β n := hbound
      _ ≤ max C 1 * Asymptotics.factorialScale α β n :=
          mul_le_mul_of_nonneg_right (le_max_left C 1) hpos_fs.le
      _ ≤ max C 1 * (α ^ β * (2 : ℝ) ^ m * (m.factorial : ℝ) * (n.factorial : ℝ) * (2 * α) ^ n) :=
          mul_le_mul_of_nonneg_left hfs_le (le_trans zero_le_one (le_max_right C 1))
      _ = (K * (2 * α) ^ n) * (n.factorial : ℝ) := by dsimp [K]; ring
  have hn_le : (n.factorial : ℝ) ≤ K * (2 * α) ^ n :=
    le_of_mul_le_mul_right hsq (Nat.cast_pos.mpr n.factorial_pos)
  have hdiv : (2 * α) ^ n / (n.factorial : ℝ) ≥ K⁻¹ :=
    (le_div_iff₀ (Nat.cast_pos.mpr n.factorial_pos)).mpr (by
      calc K⁻¹ * (n.factorial : ℝ) ≤ K⁻¹ * (K * (2 * α) ^ n) :=
            mul_le_mul_of_nonneg_left hn_le (inv_pos.mpr hK).le
        _ = (2 * α) ^ n := inv_mul_cancel_left₀ hK.ne' _)
  linarith [hn2.2]

end PowerSeries
