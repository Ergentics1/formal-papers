/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

import Mathlib.Analysis.Convex.Jensen

/-!
# Log-Convexity, Weighted Jensen Bounds, and Hölder Estimates for Euler's Gamma Function

This module derives finite-ensemble weighted Jensen bounds and conjugate Hölder inequalities for
Euler's real Gamma function `Real.Gamma` from Bohr–Mollerup log-convexity
(`Real.convexOn_log_Gamma`), specializing them to the fractional shift estimate
`Gamma (x / q + 1) ≤ Gamma (x + 1) ^ (1 / q)` (`1 ≤ q`, `-1 < x`) and the factorial bound
`Gamma ((n : ℝ) / q + 1) ≤ (n!) ^ (1 / q)` needed for infinite-order differential operator
continuity estimates on exponential-type spaces.

## Main declarations

* `Real.Gamma_convex_sum_le`: finite weighted Jensen inequality
  `Gamma (∑ i ∈ t, w i * x i) ≤ ∏ i ∈ t, Gamma (x i) ^ w i` for nonnegative weights summing to `1`
  and positive points `x i > 0`.
* `Real.Gamma_convex_mul_le`: two-point log-convexity inequality
  `Gamma (θ * s₁ + (1 - θ) * s₂) ≤ Gamma s₁ ^ θ * Gamma s₂ ^ (1 - θ)` for all `θ ∈ [0, 1]` and
  `s₁, s₂ > 0`.
* `Real.Gamma_holder_le`: conjugate Hölder bound
  `Gamma (s / p + t / q) ≤ Gamma s ^ (1 / p) * Gamma t ^ (1 / q)` for `Real.HolderConjugate p q`
  and `s, t > 0`.
* `Real.Gamma_div_add_one_le`, `Real.Gamma_natCast_div_add_one_le`,
  `Real.Gamma_natCast_div_two_add_one_le`: scaled shift bound
  `Gamma (x / q + 1) ≤ Gamma (x + 1) ^ (1 / q)` for `1 ≤ q` and `-1 < x`, together with its
  natural-factorial and square-root (`q = 2`) specializations.
* `Real.Gamma_div_add_one_eq_of_eq_one_or_zero`, `Real.Gamma_one_div_two_add_one_lt`,
  `Real.not_Gamma_natCast_div_add_one_le_of_lt_one`: boundary exactness (`q = 1` or `x = 0`),
  interior strict inequality (`n = 1, q = 2`), and sharpness counterexample (`n = 1, q = 1 / 2`).
-/

public section

open Finset Set

namespace Real

section JensenAndHolder

/-- **Finite weighted Jensen inequality for Euler's Gamma function**: for nonnegative weights `w`
summing to `1` over `t` and positive arguments `x i > 0`,
`Gamma (∑ i ∈ t, w i * x i) ≤ ∏ i ∈ t, Gamma (x i) ^ w i`. -/
theorem Gamma_convex_sum_le {ι : Type*} {t : Finset ι} {w x : ι → ℝ}
    (hw : ∀ i ∈ t, 0 ≤ w i) (hw1 : ∑ i ∈ t, w i = 1) (hx : ∀ i ∈ t, 0 < x i) :
    Gamma (∑ i ∈ t, w i * x i) ≤ ∏ i ∈ t, Gamma (x i) ^ w i := by
  have hsum_ne : ∑ i ∈ t, w i ≠ 0 := by rw [hw1]; exact one_ne_zero
  obtain ⟨i₀, hi₀, hwi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  have hwi₀_pos : 0 < w i₀ := lt_of_le_of_ne (hw i₀ hi₀) hwi₀.symm
  have hterm_pos : 0 < w i₀ * x i₀ := mul_pos hwi₀_pos (hx i₀ hi₀)
  have hweighted_pos : 0 < ∑ i ∈ t, w i * x i :=
    hterm_pos.trans_le <| Finset.single_le_sum (fun i hi ↦ mul_nonneg (hw i hi) (hx i hi).le) hi₀
  have hprod_pos : 0 < ∏ i ∈ t, Gamma (x i) ^ w i :=
    Finset.prod_pos fun i hi ↦ rpow_pos_of_pos (Gamma_pos_of_pos (hx i hi)) _
  have hconv := convexOn_log_Gamma.map_sum_le hw hw1 fun i hi ↦ mem_Ioi.mpr (hx i hi)
  simp only [Function.comp_def, smul_eq_mul] at hconv
  have hlog_prod :
      log (∏ i ∈ t, Gamma (x i) ^ w i) = ∑ i ∈ t, w i * log (Gamma (x i)) := by
    rw [log_prod fun i hi ↦ (rpow_pos_of_pos (Gamma_pos_of_pos (hx i hi)) _).ne']
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact log_rpow (Gamma_pos_of_pos (hx i hi)) (w i)
  rw [← hlog_prod, log_le_log_iff (Gamma_pos_of_pos hweighted_pos) hprod_pos] at hconv
  exact hconv

/-- **Two-point log-convexity of Euler's Gamma function** across closed weights `θ ∈ [0, 1]`:
for all `s₁, s₂ > 0`, `Gamma (θ * s₁ + (1 - θ) * s₂) ≤ Gamma s₁ ^ θ * Gamma s₂ ^ (1 - θ)`. -/
theorem Gamma_convex_mul_le {θ s₁ s₂ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    Gamma (θ * s₁ + (1 - θ) * s₂) ≤ Gamma s₁ ^ θ * Gamma s₂ ^ (1 - θ) := by
  let w : Fin 2 → ℝ := ![θ, 1 - θ]
  let x : Fin 2 → ℝ := ![s₁, s₂]
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w i := by
    intro i _
    fin_cases i
    · simpa [w] using hθ0
    · simpa [w] using sub_nonneg.mpr hθ1
  have hw1 : ∑ i : Fin 2, w i = 1 := by simp [w, Fin.sum_univ_two]
  have hx : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < x i := by
    intro i _
    fin_cases i <;> simpa [x]
  have h := Gamma_convex_sum_le hw hw1 hx
  simpa [w, x, Fin.sum_univ_two, Fin.prod_univ_two] using h

/-- **Conjugate Hölder inequality for Euler's Gamma function**: for conjugate exponents
`p.HolderConjugate q` (`1 / p + 1 / q = 1`, `1 < p, q`) and positive `s, t > 0`,
`Gamma (s / p + t / q) ≤ Gamma s ^ (1 / p) * Gamma t ^ (1 / q)`. -/
theorem Gamma_holder_le {p q s t : ℝ} (hpq : p.HolderConjugate q) (hs : 0 < s) (ht : 0 < t) :
    Gamma (s / p + t / q) ≤ Gamma s ^ (1 / p) * Gamma t ^ (1 / q) := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hinv_add : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
  have hq_inv_pos : 0 < 1 / q := div_pos zero_lt_one hq_pos
  have hθ1 : 1 / p ≤ 1 := by linarith
  have h_one_sub : 1 - 1 / p = 1 / q := by linarith
  have hconv := Gamma_convex_mul_le (div_nonneg zero_le_one hp_pos.le) hθ1 hs ht
  rw [h_one_sub] at hconv
  simpa only [div_eq_mul_inv, one_mul, mul_comm s p⁻¹, mul_comm t q⁻¹] using hconv

end JensenAndHolder

section ScaledShift

/-- **Scaled Gamma Hölder estimate**: for `q ≥ 1` and `x > -1`,
`Gamma (x / q + 1) ≤ Gamma (x + 1) ^ (1 / q)`. -/
theorem Gamma_div_add_one_le {x q : ℝ} (hx : -1 < x) (hq : 1 ≤ q) :
    Gamma (x / q + 1) ≤ Gamma (x + 1) ^ (1 / q) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hθ0 : 0 ≤ 1 / q := div_nonneg zero_le_one hq_pos.le
  have hθ1 : 1 / q ≤ 1 := (div_le_one hq_pos).mpr hq
  have hx1 : 0 < x + 1 := by linarith
  have hconv := Gamma_convex_mul_le hθ0 hθ1 hx1 zero_lt_one
  have harg : (1 / q) * (x + 1) + (1 - 1 / q) * 1 = x / q + 1 := by ring
  rw [harg, Gamma_one, one_rpow, mul_one] at hconv
  exact hconv

/-- **Factorial specialization of the scaled Gamma Hölder estimate**: for every `n : ℕ` and
`q ≥ 1`, `Gamma ((n : ℝ) / q + 1) ≤ (n.factorial : ℝ) ^ (1 / q)`. -/
theorem Gamma_natCast_div_add_one_le (n : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    Gamma ((n : ℝ) / q + 1) ≤ (n.factorial : ℝ) ^ (1 / q) := by
  have h := Gamma_div_add_one_le (x := (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n]) hq
  rwa [Gamma_nat_eq_factorial] at h

/-- **Square-root (`q = 2`) factorial Gamma estimate**: for every `n : ℕ`,
`Gamma ((n : ℝ) / 2 + 1) ≤ √(n.factorial : ℝ)`. -/
theorem Gamma_natCast_div_two_add_one_le (n : ℕ) :
    Gamma ((n : ℝ) / 2 + 1) ≤ √(n.factorial : ℝ) := by
  have h := Gamma_natCast_div_add_one_le n (q := 2) (by norm_num)
  rwa [← Real.sqrt_eq_rpow] at h

end ScaledShift

section Witnesses

/-- **Boundary exactness** for `Gamma_div_add_one_le`: equality holds at the endpoint `q = 1`
(for any `x : ℝ`) and at the origin `x = 0` (for any `q ≥ 1`). -/
theorem Gamma_div_add_one_eq_of_eq_one_or_zero {x q : ℝ}
    (hxq : q = 1 ∨ (1 ≤ q ∧ x = 0)) :
    Gamma (x / q + 1) = Gamma (x + 1) ^ (1 / q) := by
  rcases hxq with rfl | ⟨_, rfl⟩
  · simp [rpow_one]
  · simp [Gamma_one]

/-- **Interior strictness witness**: at `n = 1` and `q = 2`, strict inequality holds in
`Gamma_natCast_div_two_add_one_le`, namely `Gamma ((1 : ℝ) / 2 + 1) < √((1 : ℕ).factorial : ℝ)`. -/
theorem Gamma_one_div_two_add_one_lt :
    Gamma ((1 : ℝ) / 2 + 1) < √((1 : ℕ).factorial : ℝ) := by
  have harg : (1 : ℝ) / 2 + 1 = 3 / 2 := by norm_num
  rw [harg, Nat.factorial_one, Nat.cast_one, Real.sqrt_one]
  exact Gamma_three_div_two_lt_one

/-- **Sharpness witness**: the hypothesis `1 ≤ q` in `Gamma_natCast_div_add_one_le` cannot be
relaxed to `0 < q`, as shown at `n = 1` and `q = 1 / 2`. -/
theorem not_Gamma_natCast_div_add_one_le_of_lt_one :
    ¬ (Gamma ((1 : ℝ) / (1 / 2) + 1) ≤ ((1 : ℕ).factorial : ℝ) ^ (1 / (1 / 2 : ℝ))) := by
  have harg : (1 : ℝ) / (1 / 2) + 1 = (2 : ℕ) + 1 := by norm_num
  have hexp : (1 : ℝ) / (1 / 2) = 2 := by norm_num
  rw [harg, hexp, Gamma_nat_eq_factorial, Nat.factorial_one, Nat.factorial_two]
  norm_num

end Witnesses

end Real
