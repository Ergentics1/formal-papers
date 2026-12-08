/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import PaperLib.Analysis.Asymptotics.RegularVariation

import Mathlib.Algebra.BigOperators.Ring.Finset
import PaperLib.Analysis.Asymptotics.Karamata

/-!
# Discrete Karamata Partial-Sum Asymptotics

Building on `PaperLib.Analysis.Asymptotics.Karamata`, this module establishes direct discrete
Karamata partial-sum asymptotic equivalences for sequences asymptotic to a regularly varying
profile `(c / Γ(ρ)) k^(ρ - 1) L(k)` with `ρ > 0`, `c > 0`, and `L` measurable and slowly
varying at `+∞`. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

- `Asymptotics.isEquivalent_sum_Icc_of_isEquivalent_rpow_mul_slowlyVarying`: if `ρ > 0`, `c > 0`,
  `L` is measurable and slowly varying at `+∞`, and `a k ~ (c / Γ(ρ)) k^(ρ - 1) L(k)` as
  `k → ∞`, then `∑ j ∈ Finset.Icc 1 k, a j ~ (c / Γ(1 + ρ)) k^ρ L(k)`.
- `Asymptotics.isEquivalent_sum_range_of_isEquivalent_rpow_mul_slowlyVarying`: the same
  asymptotic equivalence for partial sums `∑ j ∈ Finset.range (k + 1), a j` starting at `j = 0`.
- `Asymptotics.isEquivalent_sum_Icc_rpow_mul_log`: concrete instantiation for `L(x) = log x`.

## References

- N. H. Bingham, C. M. Goldie, and J. L. Teugels, *Regular Variation*, Encyclopedia of
  Mathematics and its Applications **27**, Cambridge University Press, 1987,
  doi:10.1017/cbo9780511721434.
- E. Seneta, *Regularly Varying Functions*, Lecture Notes in Mathematics **508**,
  Springer-Verlag, Berlin, 1976, doi:10.1007/bfb0079658.
- R. Bojanic and E. Seneta, *A unified theory of regularly varying sequences*, Math. Z. **134**
  (1973), 91–106, doi:10.1007/bf01214468.

## Tags

Karamata summation, slowly varying function, partial sums, regular variation
-/

public section

open Filter
open scoped Topology Asymptotics

namespace Asymptotics

private lemma tendsto_rpow_mul_slowlyVarying_nat_atTop {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ ρ * L k) atTop atTop :=
  (hL.tendsto_rpow_mul_atTop hmeas hρ).comp tendsto_natCast_atTop_atTop

private lemma tendsto_sum_Icc_rpow_mul_slowlyVarying_atTop {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.Icc 1 k, (j : ℝ) ^ (ρ - 1) * L j) atTop atTop := by
  have h_eq := hL.isEquivalent_sum_Icc_rpow_mul hmeas (β := ρ - 1) (by linarith)
  have h_rhs :
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (ρ - 1 + 1) * L k / (ρ - 1 + 1)) atTop atTop := by
    simpa [sub_add_cancel] using
      (tendsto_rpow_mul_slowlyVarying_nat_atTop hL hmeas hρ).atTop_div_const hρ
  exact h_eq.symm.tendsto_atTop h_rhs

private lemma eventually_rpow_mul_slowlyVarying_pos {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    {ρ : ℝ} : ∀ᶠ k : ℕ in atTop, 0 < (k : ℝ) ^ (ρ - 1) * L k := by
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually hL.1] with
    k hk hLk
  exact mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _) hLk

private lemma sum_Icc_split_of_le {K k : ℕ} (h1K : 1 ≤ K) (hKk : K ≤ k + 1) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 k, f j = ∑ j ∈ Finset.Ico 1 K, f j + ∑ j ∈ Finset.Ico K (k + 1), f j := by
  rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one,
    ← Finset.sum_Ico_consecutive f h1K hKk]

private lemma isEquivalent_sum_Icc_of_isEquivalent_mul {a b : ℕ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hb_pos : ∀ᶠ k : ℕ in atTop, 0 < b k)
    (hB_top : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.Icc 1 k, b j) atTop atTop)
    (ha : a ~[atTop] fun k : ℕ ↦ γ * b k) :
    (fun k : ℕ ↦ ∑ j ∈ Finset.Icc 1 k, a j) ~[atTop]
      (fun k : ℕ ↦ γ * ∑ j ∈ Finset.Icc 1 k, b j) := by
  rw [IsEquivalent, isLittleO_iff]
  intro ε hε
  -- Step 1: pick cutoff `K` above which `b j > 0` and `|a j / (γ b j) - 1| < ε / 3`.
  let η : ℝ := ε / 3
  have hη : 0 < η := div_pos hε three_pos
  have ha_div : Tendsto (fun k : ℕ ↦ a k / (γ * b k)) atTop (𝓝 1) := by
    refine (isEquivalent_iff_tendsto_one ?_).mp ha
    filter_upwards [hb_pos] with k hk using (mul_pos hγ hk).ne'
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp <|
    ((ha_div.eventually (Metric.ball_mem_nhds 1 hη)).and (eventually_gt_atTop 0)).and hb_pos
  let K : ℕ := max 1 K₀
  let C₀ : ℝ := |∑ j ∈ Finset.Ico 1 K, (a j - γ * b j)|
  let C₁ : ℝ := |∑ j ∈ Finset.Ico 1 K, b j|
  -- Step 2: restrict to `k > K` with `B k := ∑_{j=1}^k b j` dominating both `C₀ / (γ η)` and `C₁`.
  filter_upwards [eventually_gt_atTop K,
    hB_top.eventually_ge_atTop (max 1 (max (C₀ / (γ * η)) C₁))] with k hk hBk
  have hBk_pos : 0 < ∑ j ∈ Finset.Icc 1 k, b j :=
    zero_lt_one.trans_le ((le_max_left 1 _).trans hBk)
  have hC₀_le : C₀ ≤ η * (γ * ∑ j ∈ Finset.Icc 1 k, b j) := by
    have h1 : C₀ / (γ * η) ≤ ∑ j ∈ Finset.Icc 1 k, b j :=
      (le_max_left _ _).trans ((le_max_right 1 _).trans hBk)
    have h2 := (div_le_iff₀ (mul_pos hγ hη)).mp h1
    linarith
  have hC₁_le : C₁ ≤ ∑ j ∈ Finset.Icc 1 k, b j :=
    (le_max_right _ _).trans ((le_max_right 1 _).trans hBk)
  have h1K : 1 ≤ K := le_max_left 1 K₀
  have hKk : K ≤ k + 1 := by omega
  -- Step 3: split at `K` and bound head and tail by `η γ B k` and `2 η γ B k`.
  have h_split : (∑ j ∈ Finset.Icc 1 k, a j) - γ * ∑ j ∈ Finset.Icc 1 k, b j =
      (∑ j ∈ Finset.Ico 1 K, (a j - γ * b j)) +
        ∑ j ∈ Finset.Ico K (k + 1), (a j - γ * b j) := by
    rw [sum_Icc_split_of_le h1K hKk a, sum_Icc_split_of_le h1K hKk b, mul_add,
      Finset.mul_sum, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    ring
  have h_tail_b : ∑ j ∈ Finset.Ico K (k + 1), b j ≤ 2 * ∑ j ∈ Finset.Icc 1 k, b j := by
    have h2 := sum_Icc_split_of_le h1K hKk b
    have h_neg : -C₁ ≤ ∑ j ∈ Finset.Ico 1 K, b j := neg_abs_le _
    linarith
  have h_tail : |∑ j ∈ Finset.Ico K (k + 1), (a j - γ * b j)| ≤
      2 * η * (γ * ∑ j ∈ Finset.Icc 1 k, b j) := by
    calc |∑ j ∈ Finset.Ico K (k + 1), (a j - γ * b j)|
        ≤ ∑ j ∈ Finset.Ico K (k + 1), |a j - γ * b j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Ico K (k + 1), η * (γ * b j) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjK : K ≤ j := (Finset.mem_Ico.mp hj).1
          obtain ⟨⟨hdist, _⟩, hbj⟩ := hK₀ j ((le_max_right 1 K₀).trans hjK)
          have hgbj : 0 < γ * b j := mul_pos hγ hbj
          rw [Real.dist_eq, abs_lt] at hdist
          have h1 : |a j / (γ * b j) - 1| ≤ η := abs_le.mpr ⟨hdist.1.le, hdist.2.le⟩
          have h2 : a j - γ * b j = (a j / (γ * b j) - 1) * (γ * b j) := by
            field_simp [hgbj.ne']
          rw [h2, abs_mul, abs_of_pos hgbj]
          exact mul_le_mul_of_nonneg_right h1 hgbj.le
      _ = η * (γ * ∑ j ∈ Finset.Ico K (k + 1), b j) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ η * (γ * (2 * ∑ j ∈ Finset.Icc 1 k, b j)) := by gcongr
      _ = 2 * η * (γ * ∑ j ∈ Finset.Icc 1 k, b j) := by ring
  dsimp only [Pi.sub_apply]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mul_pos hγ hBk_pos), h_split]
  calc |(∑ j ∈ Finset.Ico 1 K, (a j - γ * b j)) +
          ∑ j ∈ Finset.Ico K (k + 1), (a j - γ * b j)|
      ≤ C₀ + |∑ j ∈ Finset.Ico K (k + 1), (a j - γ * b j)| := abs_add_le _ _
    _ ≤ η * (γ * ∑ j ∈ Finset.Icc 1 k, b j) +
          2 * η * (γ * ∑ j ∈ Finset.Icc 1 k, b j) := add_le_add hC₀_le h_tail
    _ = 3 * η * (γ * ∑ j ∈ Finset.Icc 1 k, b j) := by ring
    _ ≤ ε * (γ * ∑ j ∈ Finset.Icc 1 k, b j) := by dsimp [η]; linarith

/-- Discrete Karamata partial-sum asymptotic equivalence over `Finset.Icc 1 k`: if `ρ > 0`,
`c > 0`, `L` is measurable and slowly varying at `+∞`, and
`a k ~ (c / Γ(ρ)) k^(ρ - 1) L(k)` as `k → ∞`, then
`∑ j ∈ Finset.Icc 1 k, a j ~ (c / Γ(1 + ρ)) k^ρ L(k)` as `k → ∞`. -/
theorem isEquivalent_sum_Icc_of_isEquivalent_rpow_mul_slowlyVarying {L : ℝ → ℝ}
    (hL : IsSlowlyVarying L) (hmeas : Measurable L) {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    {a : ℕ → ℝ}
    (ha : a ~[atTop] fun k : ℕ ↦ c / Real.Gamma ρ * ((k : ℝ) ^ (ρ - 1) * L k)) :
    (fun k : ℕ ↦ ∑ j ∈ Finset.Icc 1 k, a j) ~[atTop]
      (fun k : ℕ ↦ c / Real.Gamma (1 + ρ) * ((k : ℝ) ^ ρ * L k)) := by
  -- Step 1: compare partial sums of `a` with `γ * ∑ j ∈ Icc 1 k, j^(ρ - 1) L(j)`.
  let b : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (ρ - 1) * L k
  let γ : ℝ := c / Real.Gamma ρ
  have hγ : 0 < γ := div_pos hc (Real.Gamma_pos_of_pos hρ)
  have h_sum_a : (fun k : ℕ ↦ ∑ j ∈ Finset.Icc 1 k, a j) ~[atTop]
      (fun k : ℕ ↦ γ * ∑ j ∈ Finset.Icc 1 k, b j) :=
    isEquivalent_sum_Icc_of_isEquivalent_mul hγ (eventually_rpow_mul_slowlyVarying_pos hL)
      (tendsto_sum_Icc_rpow_mul_slowlyVarying_atTop hL hmeas hρ) ha
  -- Step 2: apply discrete Karamata summation to `b` and rewrite `Γ(1 + ρ) = ρ * Γ(ρ)`.
  have h_sum_b := hL.isEquivalent_sum_Icc_rpow_mul hmeas (β := ρ - 1) (by linarith)
  have h_gamma_id : ∀ k : ℕ, γ * ((k : ℝ) ^ (ρ - 1 + 1) * L k / (ρ - 1 + 1)) =
      c / Real.Gamma (1 + ρ) * ((k : ℝ) ^ ρ * L k) := by
    intro k
    rw [add_comm 1 ρ, Real.Gamma_add_one hρ.ne', sub_add_cancel]
    dsimp [γ]
    field_simp [hρ.ne', (Real.Gamma_pos_of_pos hρ).ne']
  have h_γ_refl : (fun _ : ℕ ↦ γ) ~[atTop] (fun _ : ℕ ↦ γ) := IsEquivalent.refl
  exact h_sum_a.trans ((h_γ_refl.mul h_sum_b).congr_right (Filter.Eventually.of_forall h_gamma_id))

/-- Discrete Karamata partial-sum asymptotic equivalence over `Finset.range (k + 1)`
(`j = 0, ..., k`). -/
theorem isEquivalent_sum_range_of_isEquivalent_rpow_mul_slowlyVarying {L : ℝ → ℝ}
    (hL : IsSlowlyVarying L) (hmeas : Measurable L) {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    {a : ℕ → ℝ}
    (ha : a ~[atTop] fun k : ℕ ↦ c / Real.Gamma ρ * ((k : ℝ) ^ (ρ - 1) * L k)) :
    (fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1), a j) ~[atTop]
      (fun k : ℕ ↦ c / Real.Gamma (1 + ρ) * ((k : ℝ) ^ ρ * L k)) := by
  have hIcc := isEquivalent_sum_Icc_of_isEquivalent_rpow_mul_slowlyVarying hL hmeas hρ hc ha
  have h_rhs_top : Tendsto (fun k : ℕ ↦ c / Real.Gamma (1 + ρ) * ((k : ℝ) ^ ρ * L k))
      atTop atTop :=
    (tendsto_rpow_mul_slowlyVarying_nat_atTop hL hmeas hρ).const_mul_atTop
      (div_pos hc (Real.Gamma_pos_of_pos (by linarith)))
  have h_norm_top : Tendsto (fun k : ℕ ↦ ‖∑ j ∈ Finset.Icc 1 k, a j‖) atTop atTop :=
    tendsto_norm_atTop_atTop.comp (hIcc.symm.tendsto_atTop h_rhs_top)
  have h_eq : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), a j = a 0 + ∑ j ∈ Finset.Icc 1 k, a j := by
    intro k
    rw [Finset.sum_range_eq_add_Ico a (Nat.succ_pos k), Nat.succ_eq_add_one,
      ← Order.succ_eq_add_one, Finset.Ico_succ_right_eq_Icc]
  have h_shift : (fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1), a j) ~[atTop]
      (fun k : ℕ ↦ ∑ j ∈ Finset.Icc 1 k, a j) :=
    ((IsEquivalent.refl (u := fun k : ℕ ↦ ∑ j ∈ Finset.Icc 1 k, a j)
      (l := atTop)).add_const_of_norm_tendsto_atTop h_norm_top (c := a 0)).congr_left
      (Eventually.of_forall fun k ↦ by dsimp only; linarith [h_eq k])
  exact h_shift.trans hIcc

/-- Concrete instantiation of discrete Karamata summation for `L(x) = Real.log x`. -/
theorem isEquivalent_sum_Icc_rpow_mul_log {β : ℝ} (hβ : -1 < β) :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ β * Real.log k) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (β + 1) * Real.log n / (β + 1)) :=
  isSlowlyVarying_log.isEquivalent_sum_Icc_rpow_mul Real.measurable_log hβ

end Asymptotics
