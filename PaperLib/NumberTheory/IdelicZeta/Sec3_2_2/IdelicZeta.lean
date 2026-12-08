/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_2_2.IdelicMellin

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Global Idelic Zeta Functions: Convergence and Meromorphic Continuation

This module proves the analytic theory of global idelic zeta functions (Section 3.2.2) built on
`IdelicMellin`:

1. **Theorem 3.2.2.1 (1), (1a) & Remark 3.2.2.2**:
   - Absolute convergence of $L(f, c) = \int_{C_K} \Phi_K(f)(x) c(x)\,\mathrm{d}\mu(x)$ on
     $\Omega(C_K)_{>1}$ (`integrable_idelicZetaIntegrand_of_one_lt`).
   - Uniform convergence on compact subsets of $\{s : \mathrm{Re}(s) > 1\}$ for any growing
     sequence $a_n \ge 1$ with $a_n \to \infty$
     (`tendstoUniformlyOn_idelicZetaTruncated_of_one_lt`).
   - Holomorphicity on $\Omega(C_K)_{> 1}$ (`differentiableOn_idelicZetaIntegral_of_one_lt`).
   - Agreement with the meromorphic continuation `globalIdelicZeta` on $\Omega(C_K)_{> 1}$
     (`globalIdelicZeta_eq_idelicZetaIntegral_of_one_lt`), holomorphicity on the trivial component
     off $\{0, 1\}$ (`differentiableAt_globalIdelicZeta_one`), and exact simple-pole residues
     $-\mu_1(C_K^1) f(0)$ at $c = 1$ (`globalIdelicZeta_residue_zero`) and
     $+\mu_1(C_K^1) \hat{f}(0)$ at $c = |\cdot|_K$ (`globalIdelicZeta_residue_one`).
2. **Theorem 3.2.2.1 (2), (2a), (2b)**:
   - When $f(0) = \hat{f}(0) = 0$: absolute convergence on ALL of $\Omega(C_K)$
     (`integrable_idelicZetaIntegrand_of_vanish`), uniform convergence on every compact subset of
     $\mathbb{C}$ (`tendstoUniformlyOn_idelicZetaTruncated_of_vanish`), exact equality with
     `globalIdelicZeta` everywhere (`globalIdelicZeta_eq_idelicZetaIntegral_of_vanish`), and
     entirety of `globalIdelicZeta` on every component
     (`differentiable_globalIdelicZeta_of_vanish`).
   - For every nontrivial character $\omega \neq 1$: with no vanishing assumptions on $f$, the
     truncated shell integrals over $C_K[1/a_n, a_n]$ converge uniformly on every compact subset of
     $\mathbb{C}$ to `globalIdelicZeta` (`tendstoUniformlyOn_idelicZetaTruncated_of_ne_one`), and
     `globalIdelicZeta` is entire on $\Omega(C_K)(\omega)$
     (`differentiable_globalIdelicZeta_of_ne_one`).
3. **Theorem 3.2.2.1 (3), (3a), (3b) & Identity (3.2.2.5)**:
   - Absolute convergence, uniform convergence on compact subsets, and holomorphicity/entirety of
     $\int_0^\infty \Phi_{K,\omega}(f)(\tau(t)) t^s \frac{\mathrm{d}t}{t}$:
     * on $\mathrm{Re}(s) > 1$ for any `f`, `ω` (`integrable_isotypicMellin_of_one_lt`,
       `tendstoUniformlyOn_isotypicMellinTruncated_of_one_lt`,
       `differentiableOn_isotypicMellinIntegral_of_one_lt`);
     * on all of $\mathbb{C}$ when $f(0) = \hat{f}(0) = 0$
       (`integrable_isotypicMellin_of_vanish`,
        `tendstoUniformlyOn_isotypicMellinTruncated_of_vanish`,
        `differentiable_isotypicMellinIntegral_of_vanish`);
     * on all of $\mathbb{C}$ when $\omega \neq 1$ without vanishing assumptions on `f`
       (`integrable_isotypicMellin_of_ne_one`,
        `tendstoUniformlyOn_isotypicMellinTruncated_of_ne_one`,
        `differentiable_isotypicMellinIntegral_of_ne_one`).
   - Identity (3.2.2.5) equating `isotypicMellinIntegral`, `idelicZetaIntegral`, and
     `globalIdelicZeta` (`idelicZetaIntegral_eq_isotypicMellinIntegral`,
     `isotypicMellinIntegral_eq_globalIdelicZeta_of_one_lt`,
     `isotypicMellinIntegral_eq_globalIdelicZeta_of_ne_one`,
     `isotypicMellinIntegral_eq_globalIdelicZeta_of_vanish`).
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory Measure NumberField Set
  TauCeti TauCeti.GlobalNumberFields Topology
open PaperLib.DirichletEta
open scoped BigOperators ENNReal NNReal NumberField Real SchwartzMap

namespace NumberField.IdelicZeta

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. General Tail-Decay and Uniform-Convergence Machinery on `(0, ∞)` -/

/-- `(0, ∞)` agrees almost everywhere with `Set.univ` under `TauCeti.multHaar`. -/
private theorem multHaar_Ioi_ae_eq_univ :
    (Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[TauCeti.multHaar] Set.univ :=
  Filter.Eventually.mono TauCeti.ae_pos_multHaar fun t ht ↦ by simp [ht]

/-- `(0, 1)` agrees almost everywhere with `(0, 1]` under `TauCeti.multHaar`. -/
private theorem multHaar_Ioo_ae_eq_Ioc :
    (Set.Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[TauCeti.multHaar] Set.Ioc (0 : ℝ) 1 := by
  have h1null : TauCeti.multHaar ({(1 : ℝ)} : Set ℝ) = 0 := by
    rw [← Set.Icc_self, TauCeti.multHaar_Icc zero_lt_one le_rfl, sub_self, ENNReal.ofReal_zero]
  have hae : ∀ᵐ t : ℝ ∂TauCeti.multHaar, t ≠ 1 := by
    rw [ae_iff]; simpa using h1null
  refine Filter.Eventually.mono hae fun t ht ↦ ?_
  simp [Set.mem_Ioo, Set.mem_Ioc, le_iff_lt_or_eq, ht]

/-- Piecewise real power `if t ≤ 1 then C₁ * t ^ a else C₂ * t ^ b` is integrable on
`TauCeti.multHaar` whenever `0 < a` and `b < 0`. -/
private theorem integrable_piecewise_rpow_multHaar {C₁ C₂ a b : ℝ} (ha : 0 < a) (hb : b < 0) :
    Integrable (fun t : ℝ ↦ if t ≤ 1 then C₁ * t ^ a else C₂ * t ^ b) TauCeti.multHaar := by
  let g : ℝ → ℝ := fun t ↦ if t ≤ 1 then C₁ * t ^ a else C₂ * t ^ b
  have h1 : IntegrableOn g (Set.Ioc (0 : ℝ) 1) TauCeti.multHaar :=
    IntegrableOn.congr_fun ((integrableOn_multHaar_Ioc_zero_one_rpow ha).const_mul C₁)
      (fun t ht ↦ by simp [g, ht.2]) measurableSet_Ioc
  have h2 : IntegrableOn g (Set.Ioi (1 : ℝ)) TauCeti.multHaar :=
    IntegrableOn.congr_fun
      (IntegrableOn.mono_set ((integrableOn_multHaar_Ici_one_rpow hb).const_mul C₂)
        Set.Ioi_subset_Ici_self)
      (fun t ht ↦ by simp [g, not_le.mpr ht]) measurableSet_Ioi
  have hunion : IntegrableOn g (Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1) TauCeti.multHaar := h1.union h2
  have hIoi : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext t; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro (⟨ht, _⟩ | h1)
      · exact ht
      · exact zero_lt_one.trans h1
    · intro ht
      rcases le_or_gt t 1 with h | h
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr h
  rw [hIoi] at hunion
  rwa [← integrableOn_univ, ← integrableOn_congr_set_ae multHaar_Ioi_ae_eq_univ]

/-- General integrability criterion for a continuous Mellin integrand `g t * t ^ s` with rapid
decay `O(t^{-N})` at `∞` and power bound `O(t^α)` on `(0, 1]` whenever `α + s.re > 0`. -/
private theorem integrable_mellin_of_decay {g : ℝ → ℂ}
    (hg_cont : ContinuousOn g (Set.Ioi (0 : ℝ)))
    {α : ℝ} {s : ℂ} (hαs : 0 < α + s.re)
    (h_lo : ∃ C₁ ≥ 0, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖g t‖ ≤ C₁ * t ^ α)
    (h_hi : ∀ N : ℕ, ∃ C₂ ≥ 0, ∀ t ∈ Set.Ici (1 : ℝ), ‖g t‖ ≤ C₂ * t ^ (-(N : ℤ))) :
    Integrable (fun t : ℝ ↦ g t * (t : ℂ) ^ s) TauCeti.multHaar := by
  obtain ⟨C₁, hC₁, hlo⟩ := h_lo
  set N : ℕ := Nat.floor (max 0 s.re) + 2
  obtain ⟨C₂, hC₂, hhi⟩ := h_hi N
  have hN_gt : s.re - (N : ℝ) < 0 := by
    have h1 : max 0 s.re < (Nat.floor (max 0 s.re) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : s.re ≤ max 0 s.re := le_max_right _ _
    have hN : (N : ℝ) = (Nat.floor (max 0 s.re) : ℝ) + 2 := by push_cast [N]; ring
    linarith
  have hsub_lo : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦ ht.1
  have hsub_hi : Set.Ici (1 : ℝ) ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦ zero_lt_one.trans_le ht
  have hint_lo : IntegrableOn (fun t : ℝ ↦ g t * (t : ℂ) ^ s) (Set.Ioc (0 : ℝ) 1)
      TauCeti.multHaar := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ g t * (t : ℂ) ^ s)
        (TauCeti.multHaar.restrict (Set.Ioc (0 : ℝ) 1)) := by
      refine ((hg_cont.mono hsub_lo).mul ?_).aestronglyMeasurable measurableSet_Ioc
      intro t ht
      exact (Complex.continuousAt_ofReal_cpow_const t s
        (Or.inr (ne_of_gt (hsub_lo ht)))).continuousWithinAt
    refine ((integrableOn_multHaar_Ioc_zero_one_rpow hαs).const_mul C₁).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
    calc ‖g t‖ * t ^ s.re ≤ (C₁ * t ^ α) * t ^ s.re :=
          mul_le_mul_of_nonneg_right (hlo t ht) (Real.rpow_nonneg ht.1.le _)
      _ = C₁ * t ^ (α + s.re) := by rw [mul_assoc, ← Real.rpow_add ht.1]
  have hint_hi : IntegrableOn (fun t : ℝ ↦ g t * (t : ℂ) ^ s) (Set.Ici (1 : ℝ))
      TauCeti.multHaar := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ g t * (t : ℂ) ^ s)
        (TauCeti.multHaar.restrict (Set.Ici (1 : ℝ))) := by
      refine ((hg_cont.mono hsub_hi).mul ?_).aestronglyMeasurable measurableSet_Ici
      intro t ht
      exact (Complex.continuousAt_ofReal_cpow_const t s
        (Or.inr (ne_of_gt (hsub_hi ht)))).continuousWithinAt
    refine ((integrableOn_multHaar_Ici_one_rpow hN_gt).const_mul C₂).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    calc ‖g t‖ * t ^ s.re ≤ (C₂ * t ^ (-(N : ℤ))) * t ^ s.re :=
          mul_le_mul_of_nonneg_right (hhi t ht) (Real.rpow_nonneg ht_pos.le _)
      _ = C₂ * t ^ (s.re - (N : ℝ)) := by
          rw [← Real.rpow_intCast, mul_assoc, ← Real.rpow_add ht_pos]
          congr 2; push_cast; ring
  have hunion : IntegrableOn (fun t : ℝ ↦ g t * (t : ℂ) ^ s) (Set.Ioc (0 : ℝ) 1 ∪ Set.Ici 1)
      TauCeti.multHaar := hint_lo.union hint_hi
  have hIoi : Set.Ioc (0 : ℝ) 1 ∪ Set.Ici (1 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext t; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ici, Set.mem_Ioi]
    constructor
    · rintro (⟨ht, _⟩ | h1)
      · exact ht
      · exact zero_lt_one.trans_le h1
    · intro ht
      rcases le_or_gt t 1 with h | h
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr h.le
  rw [hIoi] at hunion
  rwa [← integrableOn_univ, ← integrableOn_congr_set_ae multHaar_Ioi_ae_eq_univ]

/-- General uniform-convergence theorem on a compact set `S ⊆ ℂ` for truncated Mellin integrals
`∫ t in Icc a_n⁻¹ a_n, g t * t ^ s dt/t` as `a_n → ∞` (Remark 3.2.2.2). -/
private theorem tendstoUniformlyOn_mellin_truncated_of_decay {g : ℝ → ℂ}
    (hg_cont : ContinuousOn g (Set.Ioi (0 : ℝ)))
    {S : Set ℂ} (hS : IsCompact S)
    {α : ℝ} (hS_lo : ∀ s ∈ S, 0 < α + s.re)
    (h_lo : ∃ C₁ ≥ 0, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖g t‖ ≤ C₁ * t ^ α)
    (h_hi : ∀ N : ℕ, ∃ C₂ ≥ 0, ∀ t ∈ Set.Ici (1 : ℝ), ‖g t‖ ≤ C₂ * t ^ (-(N : ℤ)))
    {a : ℕ → ℝ} (ha_ge : ∀ n, 1 ≤ a n) (ha_top : Tendsto a atTop atTop) :
    TendstoUniformlyOn
      (fun n s ↦ ∫ t in Set.Icc (a n)⁻¹ (a n), g t * (t : ℂ) ^ s ∂TauCeti.multHaar)
      (fun s ↦ ∫ t : ℝ, g t * (t : ℂ) ^ s ∂TauCeti.multHaar) atTop S := by
  by_cases hSne : S.Nonempty
  · -- Extract uniform `σ_min` and `σ_max` on compact `S`.
    obtain ⟨s_min, hs_min, hmin⟩ := hS.exists_isMinOn hSne Complex.continuous_re.continuousOn
    obtain ⟨s_max, hs_max, hmax⟩ := hS.exists_isMaxOn hSne Complex.continuous_re.continuousOn
    set σ_lo : ℝ := s_min.re
    set σ_hi : ℝ := s_max.re
    have hδ_pos : 0 < α + σ_lo := hS_lo s_min hs_min
    obtain ⟨C₁, hC₁, hlo⟩ := h_lo
    set N : ℕ := Nat.floor (max 0 σ_hi) + 2
    obtain ⟨C₂, hC₂, hhi⟩ := h_hi N
    have hγ_pos : 0 < (N : ℝ) - σ_hi := by
      have h1 : max 0 σ_hi < (Nat.floor (max 0 σ_hi) : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : σ_hi ≤ max 0 σ_hi := le_max_right _ _
      have hN : (N : ℝ) = (Nat.floor (max 0 σ_hi) : ℝ) + 2 := by push_cast [N]; ring
      linarith
    -- Define the uniform dominating function `B : ℝ → ℝ` on `(0, ∞)`.
    let B : ℝ → ℝ := fun t ↦
      if t ≤ 1 then C₁ * t ^ (α + σ_lo) else C₂ * t ^ (σ_hi - (N : ℝ))
    have hB_int : Integrable B TauCeti.multHaar :=
      integrable_piecewise_rpow_multHaar hδ_pos (by linarith)
    -- Show `∫ t in (Icc (a n)⁻¹ (a n))ᶜ, B t ∂multHaar → 0` by dominated convergence!
    have htail_zero : Tendsto (fun n : ℕ ↦
        ∫ t, ((Set.Icc (a n)⁻¹ (a n))ᶜ).indicator B t ∂TauCeti.multHaar) atTop (𝓝 0) := by
      have hlim := tendsto_integral_of_dominated_convergence (fun t ↦ ‖B t‖)
        (F := fun n t ↦ ((Set.Icc (a n)⁻¹ (a n))ᶜ).indicator B t) (f := fun _ ↦ (0 : ℝ))
        (fun n ↦ hB_int.1.indicator measurableSet_Icc.compl)
        hB_int.norm
        (fun n ↦ Filter.Eventually.of_forall fun t ↦ by
          by_cases ht : t ∈ (Set.Icc (a n)⁻¹ (a n))ᶜ
          · rw [Set.indicator_of_mem ht]
          · rw [Set.indicator_of_notMem ht, norm_zero]; exact norm_nonneg _)
        (by
          filter_upwards [TauCeti.ae_pos_multHaar] with t ht
          have hev : ∀ᶠ n in atTop, t ∈ Set.Icc (a n)⁻¹ (a n) := by
            filter_upwards [ha_top.eventually (Filter.Ici_mem_atTop (max t t⁻¹))] with n hn
            have ha_pos : 0 < a n := zero_lt_one.trans_le (ha_ge n)
            have h1 : t⁻¹ ≤ a n := (le_max_right t t⁻¹).trans hn
            have h2 : t ≤ a n := (le_max_left t t⁻¹).trans hn
            exact ⟨(inv_le_comm₀ ha_pos ht).mpr h1, h2⟩
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev] with n hn
          rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hn)])
      simpa using hlim
    -- Translate uniform bound into `Metric.tendstoUniformlyOn_iff`.
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [htail_zero.eventually (Metric.ball_mem_nhds 0 hε)] with n hn s hs
    have hint_s : Integrable (fun t : ℝ ↦ g t * (t : ℂ) ^ s) TauCeti.multHaar :=
      integrable_mellin_of_decay hg_cont (lt_of_lt_of_le hδ_pos (add_le_add_right (hmin hs) α))
        ⟨C₁, hC₁, hlo⟩ h_hi
    have hdiff : (∫ t : ℝ, g t * (t : ℂ) ^ s ∂TauCeti.multHaar) -
        (∫ t in Set.Icc (a n)⁻¹ (a n), g t * (t : ℂ) ^ s ∂TauCeti.multHaar) =
        ∫ t, ((Set.Icc (a n)⁻¹ (a n))ᶜ).indicator
          (fun t : ℝ ↦ g t * (t : ℂ) ^ s) t ∂TauCeti.multHaar := by
      rw [← integral_indicator measurableSet_Icc,
        ← integral_sub hint_s (hint_s.indicator measurableSet_Icc)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only
      by_cases ht : t ∈ Set.Icc (a n)⁻¹ (a n)
      · rw [Set.indicator_of_mem ht,
          Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ht), sub_self]
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_mem ht, sub_zero]
    have hle_B : ∀ᵐ t ∂TauCeti.multHaar,
        ‖((Set.Icc (a n)⁻¹ (a n))ᶜ).indicator (fun t : ℝ ↦ g t * (t : ℂ) ^ s) t‖ ≤
          ((Set.Icc (a n)⁻¹ (a n))ᶜ).indicator B t := by
      filter_upwards [TauCeti.ae_pos_multHaar] with t ht
      by_cases hmem : t ∈ (Set.Icc (a n)⁻¹ (a n))ᶜ
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, norm_mul,
          Complex.norm_cpow_eq_rpow_re_of_pos ht]
        by_cases ht1 : t ≤ 1
        · simp only [B, ht1, ↓reduceIte]
          have hts : t ^ s.re ≤ t ^ σ_lo := Real.rpow_le_rpow_of_exponent_ge ht ht1 (hmin hs)
          calc ‖g t‖ * t ^ s.re ≤ (C₁ * t ^ α) * t ^ σ_lo :=
                mul_le_mul (hlo t ⟨ht, ht1⟩) hts (Real.rpow_nonneg ht.le _) (by positivity)
            _ = C₁ * t ^ (α + σ_lo) := by rw [mul_assoc, ← Real.rpow_add ht]
        · simp only [B, ht1, ↓reduceIte]
          have h1t : 1 ≤ t := le_of_not_ge ht1
          have hts : t ^ s.re ≤ t ^ σ_hi := Real.rpow_le_rpow_of_exponent_le h1t (hmax hs)
          calc ‖g t‖ * t ^ s.re ≤ (C₂ * t ^ (-(N : ℤ))) * t ^ σ_hi :=
                mul_le_mul (hhi t h1t) hts (Real.rpow_nonneg ht.le _) (by positivity)
            _ = C₂ * t ^ (σ_hi - (N : ℝ)) := by
                rw [← Real.rpow_intCast, mul_assoc, ← Real.rpow_add ht]
                congr 2; push_cast; ring
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, norm_zero]
    have hnorm_le : ‖(∫ t : ℝ, g t * (t : ℂ) ^ s ∂TauCeti.multHaar) -
        (∫ t in Set.Icc (a n)⁻¹ (a n), g t * (t : ℂ) ^ s ∂TauCeti.multHaar)‖ ≤
        ∫ t, ((Set.Icc (a n)⁻¹ (a n))ᶜ).indicator B t ∂TauCeti.multHaar := by
      rw [hdiff]
      exact (norm_integral_le_integral_norm _).trans
        (integral_mono_ae (hint_s.indicator measurableSet_Icc.compl).norm
          (hB_int.indicator measurableSet_Icc.compl) hle_B)
    have hn_lt : |∫ t, ((Set.Icc (a n)⁻¹ (a n))ᶜ).indicator B t ∂TauCeti.multHaar| < ε := by
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hn
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hnorm_le.trans (le_abs_self _)) hn_lt
  · rw [Set.not_nonempty_iff_eq_empty] at hSne
    subst hSne
    simp [tendstoUniformlyOn_empty]

/-! ### 2. Theorem 3.2.2.1 (3): Convergence, Entirety, and Identities of $\Phi_{K,\omega}$ Mellin -/

/-- Helper: pull a near-zero power bound `‖Φ_{K,ω}(f)(x)‖ ≤ C * |x|_K ^ r` along `τ(t)` for
`t ∈ (0, 1]`. -/
private theorem isotypic_bound_lo_along_section (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K))
    (f : AdelicSchwartz K) (ω : PontryaginDual (IdeleClassGroup.normOne K)) (r : ℝ)
    (h : ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : IdeleClassGroup (𝓞 K) K, ideleClassNormReal K x ≤ 1 →
        ‖isotypicAdelicTheta K μ₁ f ω x‖ ≤ C * (ideleClassNormReal K x) ^ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖isotypicAdelicTheta K μ₁ f ω (τ.toClassHom (realToNNRealUnits t))‖ ≤ C * t ^ r := by
  obtain ⟨C, hC, hbound⟩ := h
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have hnorm : ideleClassNormReal K (τ.toClassHom (realToNNRealUnits t)) = t := by
    rw [ideleClassNormReal_def, IdeleNormSection.ideleClassNorm_toClassHom,
      coe_realToNNRealUnits ht.1]
  have hb := hbound (τ.toClassHom (realToNNRealUnits t)) (by rw [hnorm]; exact ht.2)
  rwa [hnorm] at hb

/-- Helper: pull rapid decay `‖Φ_{K,ω}(f)(x)‖ ≤ C * |x|_K ^ (-N)` along `τ(t)` for `t ≥ 1`. -/
private theorem isotypic_bound_hi_along_section (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (f : AdelicSchwartz K) (ω : PontryaginDual (IdeleClassGroup.normOne K)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Ici (1 : ℝ),
      ‖isotypicAdelicTheta K μ₁ f ω (τ.toClassHom (realToNNRealUnits t))‖ ≤
        C * t ^ (-(N : ℤ)) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_isotypicAdelicTheta_le_rpow_neg μ₁ f ω N
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have hnorm : ideleClassNormReal K (τ.toClassHom (realToNNRealUnits t)) = t := by
    rw [ideleClassNormReal_def, IdeleNormSection.ideleClassNorm_toClassHom,
      coe_realToNNRealUnits (zero_lt_one.trans_le ht)]
  have hb := hbound (τ.toClassHom (realToNNRealUnits t)) (by rw [hnorm]; exact ht)
  rwa [hnorm] at hb

/-- Helper: uniform convergence on compact `S ⊆ ℂ` of `isotypicMellinTruncated` from any
power-decay bound `O(|x|_K ^ α)` near zero with `α + s.re > 0` on `S`. -/
private theorem tendstoUniformlyOn_isotypicMellinTruncated_of_lo_bound (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (f : AdelicSchwartz K) (ω : PontryaginDual (IdeleClassGroup.normOne K))
    {S : Set ℂ} (hS : IsCompact S) {α : ℝ} (hS_lo : ∀ s ∈ S, 0 < α + s.re)
    (h_lo : ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : IdeleClassGroup (𝓞 K) K, ideleClassNormReal K x ≤ 1 →
        ‖isotypicAdelicTheta K μ₁ f ω x‖ ≤ C * (ideleClassNormReal K x) ^ α)
    {a : ℕ → ℝ} (ha_ge : ∀ n, 1 ≤ a n) (ha_top : Tendsto a atTop atTop) :
    TendstoUniformlyOn
      (fun n s ↦ isotypicMellinTruncated K τ μ₁ f ω (a n)⁻¹ (a n) s)
      (isotypicMellinIntegral K τ μ₁ f ω) atTop S := by
  simp_rw [isotypicMellinTruncated_def]
  have heq : isotypicMellinIntegral K τ μ₁ f ω =
      fun s ↦ ∫ t : ℝ, isotypicAdelicTheta K μ₁ f ω
        (τ.toClassHom (realToNNRealUnits t)) * (t : ℂ) ^ s ∂TauCeti.multHaar :=
    funext (isotypicMellinIntegral_def τ μ₁ f ω)
  rw [heq]
  exact tendstoUniformlyOn_mellin_truncated_of_decay
    (continuousOn_isotypic_along_section τ μ₁ f ω) hS hS_lo
    (isotypic_bound_lo_along_section τ μ₁ f ω α h_lo)
    (isotypic_bound_hi_along_section τ μ₁ f ω) ha_ge ha_top

/-- **Theorem 3.2.2.1 (3)**: absolute convergence of the $\omega$-isotypic Mellin integral
$\int_0^\infty \Phi_{K,\omega}(f)(\tau(t)) t^s \frac{\mathrm{d}t}{t}$ for $\mathrm{Re}(s) > 1$. -/
theorem integrable_isotypicMellin_of_one_lt (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (f : AdelicSchwartz K) (ω : PontryaginDual (IdeleClassGroup.normOne K))
    {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun t : ℝ ↦
      isotypicAdelicTheta K μ₁ f ω (τ.toClassHom (realToNNRealUnits t)) * (t : ℂ) ^ s)
      TauCeti.multHaar := by
  refine integrable_mellin_of_decay (continuousOn_isotypic_along_section τ μ₁ f ω)
    (α := -1) (by linarith) ?_ (isotypic_bound_hi_along_section τ μ₁ f ω)
  simpa only [Real.rpow_neg_one] using
    isotypic_bound_lo_along_section τ μ₁ f ω (-1) (by
      simpa only [Real.rpow_neg_one] using exists_norm_isotypicAdelicTheta_le_inv μ₁ f ω)

/-- **Theorem 3.2.2.1 (3) & Remark 3.2.2.2**: uniform convergence on compact subsets of
$\{s : \mathrm{Re}(s) > 1\}$ of the truncated $\omega$-isotypic Mellin integrals. -/
theorem tendstoUniformlyOn_isotypicMellinTruncated_of_one_lt (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (f : AdelicSchwartz K) (ω : PontryaginDual (IdeleClassGroup.normOne K))
    {S : Set ℂ} (hS : IsCompact S) (hS_gt : ∀ s ∈ S, 1 < s.re)
    {a : ℕ → ℝ} (ha_ge : ∀ n, 1 ≤ a n) (ha_top : Tendsto a atTop atTop) :
    TendstoUniformlyOn
      (fun n s ↦ isotypicMellinTruncated K τ μ₁ f ω (a n)⁻¹ (a n) s)
      (isotypicMellinIntegral K τ μ₁ f ω) atTop S :=
  tendstoUniformlyOn_isotypicMellinTruncated_of_lo_bound τ μ₁ f ω hS (α := -1)
    (fun s hs ↦ by linarith [hS_gt s hs])
    (by simpa only [Real.rpow_neg_one] using exists_norm_isotypicAdelicTheta_le_inv μ₁ f ω)
    ha_ge ha_top

/-- Helper: deduce holomorphicity of `isotypicMellinIntegral` on an open set `U` from uniform
convergence of truncated integrals `isotypicMellinTruncated ... (a n)⁻¹ (a n)` on every compact
subset `S ⊆ U`. -/
private theorem differentiableOn_isotypicMellinIntegral_of_tendsto (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (f : AdelicSchwartz K) (ω : PontryaginDual (IdeleClassGroup.normOne K))
    {U : Set ℂ} (hU : IsOpen U)
    (hconv : ∀ {S : Set ℂ}, S ⊆ U → IsCompact S → ∀ (a : ℕ → ℝ),
      (∀ n, 1 ≤ a n) → Tendsto a atTop atTop →
      TendstoUniformlyOn (fun n s ↦ isotypicMellinTruncated K τ μ₁ f ω (a n)⁻¹ (a n) s)
        (isotypicMellinIntegral K τ μ₁ f ω) atTop S) :
    DifferentiableOn ℂ (isotypicMellinIntegral K τ μ₁ f ω) U := by
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have ha_ge : ∀ n, 1 ≤ a n := fun n ↦ by dsimp only [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have ha_top : Tendsto a atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hloc : TendstoLocallyUniformlyOn
      (fun n s ↦ isotypicMellinTruncated K τ μ₁ f ω (a n)⁻¹ (a n) s)
      (isotypicMellinIntegral K τ μ₁ f ω) atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
    intro S hS_sub hS_comp
    exact hconv hS_sub hS_comp a ha_ge ha_top
  exact hloc.differentiableOn
    (Filter.Eventually.of_forall fun n ↦
      (differentiable_isotypicMellinTruncated τ μ₁ f ω
        (inv_pos.mpr (zero_lt_one.trans_le (ha_ge n)))).differentiableOn)
    hU

/-- **Theorem 3.2.2.1 (3)**: holomorphicity of the $\omega$-isotypic Mellin integral on
$\{s : \mathrm{Re}(s) > 1\}$, proved as a locally uniform limit of entire truncated integrals. -/
theorem differentiableOn_isotypicMellinIntegral_of_one_lt (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (f : AdelicSchwartz K) (ω : PontryaginDual (IdeleClassGroup.normOne K)) :
    DifferentiableOn ℂ (isotypicMellinIntegral K τ μ₁ f ω) {s : ℂ | 1 < s.re} :=
  differentiableOn_isotypicMellinIntegral_of_tendsto τ μ₁ f ω
    (isOpen_lt continuous_const Complex.continuous_re) fun hS_sub hS_comp _ ha_ge ha_top ↦
    tendstoUniformlyOn_isotypicMellinTruncated_of_one_lt τ μ₁ f ω hS_comp
      (fun _ hs ↦ hS_sub hs) ha_ge ha_top

/-- **Theorem 3.2.2.1 (3)(a)**: when $f(0) = \hat{f}(0) = 0$, the $\omega$-isotypic Mellin integral
is absolutely convergent for EVERY $s \in \mathbb{C}$. -/
theorem integrable_isotypicMellin_of_vanish (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁] [μ₁.IsInvInvariant]
    {f : AdelicSchwartz K} (hf0 : f 0 = 0) (hfhat0 : f.fourier 0 = 0)
    (ω : PontryaginDual (IdeleClassGroup.normOne K)) (s : ℂ) :
    Integrable (fun t : ℝ ↦
      isotypicAdelicTheta K μ₁ f ω (τ.toClassHom (realToNNRealUnits t)) * (t : ℂ) ^ s)
      TauCeti.multHaar := by
  set M : ℕ := Nat.floor (max 0 (-s.re)) + 2
  have hM : 0 < (M : ℝ) + s.re := by
    have h1 : max 0 (-s.re) < (Nat.floor (max 0 (-s.re)) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : -s.re ≤ max 0 (-s.re) := le_max_right _ _
    have hM' : (M : ℝ) = (Nat.floor (max 0 (-s.re)) : ℝ) + 2 := by push_cast [M]; ring
    linarith
  refine integrable_mellin_of_decay (continuousOn_isotypic_along_section τ μ₁ f ω)
    (α := (M : ℝ)) hM ?_ (isotypic_bound_hi_along_section τ μ₁ f ω)
  exact isotypic_bound_lo_along_section τ μ₁ f ω (M : ℝ) (by
    simpa only [Real.rpow_natCast] using
      exists_norm_isotypicAdelicTheta_le_rpow_pos_of_vanish μ₁ hf0 hfhat0 ω M)

/-- **Theorem 3.2.2.1 (3)(a)**: uniform convergence on EVERY compact subset of $\mathbb{C}$ when
$f(0) = \hat{f}(0) = 0$. -/
theorem tendstoUniformlyOn_isotypicMellinTruncated_of_vanish (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁] [μ₁.IsInvInvariant]
    {f : AdelicSchwartz K} (hf0 : f 0 = 0) (hfhat0 : f.fourier 0 = 0)
    (ω : PontryaginDual (IdeleClassGroup.normOne K))
    {S : Set ℂ} (hS : IsCompact S)
    {a : ℕ → ℝ} (ha_ge : ∀ n, 1 ≤ a n) (ha_top : Tendsto a atTop atTop) :
    TendstoUniformlyOn
      (fun n s ↦ isotypicMellinTruncated K τ μ₁ f ω (a n)⁻¹ (a n) s)
      (isotypicMellinIntegral K τ μ₁ f ω) atTop S := by
  by_cases hSne : S.Nonempty
  · obtain ⟨s_min, hs_min, hmin⟩ := hS.exists_isMinOn hSne Complex.continuous_re.continuousOn
    set M : ℕ := Nat.floor (max 0 (-s_min.re)) + 2
    have hM : ∀ s ∈ S, 0 < (M : ℝ) + s.re := fun s hs ↦ by
      have h1 : max 0 (-s_min.re) < (Nat.floor (max 0 (-s_min.re)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h2 : -s_min.re ≤ max 0 (-s_min.re) := le_max_right _ _
      have h3 : s_min.re ≤ s.re := hmin hs
      have hM' : (M : ℝ) = (Nat.floor (max 0 (-s_min.re)) : ℝ) + 2 := by push_cast [M]; ring
      linarith
    exact tendstoUniformlyOn_isotypicMellinTruncated_of_lo_bound τ μ₁ f ω hS hM
      (by simpa only [Real.rpow_natCast] using
        exists_norm_isotypicAdelicTheta_le_rpow_pos_of_vanish μ₁ hf0 hfhat0 ω M)
      ha_ge ha_top
  · rw [Set.not_nonempty_iff_eq_empty] at hSne; subst hSne; simp [tendstoUniformlyOn_empty]

/-- **Theorem 3.2.2.1 (3)(a)**: entirety of `isotypicMellinIntegral` on $\mathbb{C}$ when
$f(0) = \hat{f}(0) = 0$. -/
theorem differentiable_isotypicMellinIntegral_of_vanish (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁] [μ₁.IsInvInvariant]
    {f : AdelicSchwartz K} (hf0 : f 0 = 0) (hfhat0 : f.fourier 0 = 0)
    (ω : PontryaginDual (IdeleClassGroup.normOne K)) :
    Differentiable ℂ (isotypicMellinIntegral K τ μ₁ f ω) := by
  rw [← differentiableOn_univ]
  exact differentiableOn_isotypicMellinIntegral_of_tendsto τ μ₁ f ω isOpen_univ
    fun _ hS_comp _ ha_ge ha_top ↦
      tendstoUniformlyOn_isotypicMellinTruncated_of_vanish τ μ₁ hf0 hfhat0 ω hS_comp ha_ge ha_top

/-- **Theorem 3.2.2.1 (3)(b)**: for EVERY nontrivial $\omega \neq 1$, with NO vanishing
assumptions on `f`, the $\omega$-isotypic Mellin integral is absolutely convergent for EVERY
$s \in \mathbb{C}$. -/
theorem integrable_isotypicMellin_of_ne_one (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁] [μ₁.IsMulLeftInvariant]
    [μ₁.IsInvInvariant]
    (f : AdelicSchwartz K) {ω : PontryaginDual (IdeleClassGroup.normOne K)} (hω : ω ≠ 1) (s : ℂ) :
    Integrable (fun t : ℝ ↦
      isotypicAdelicTheta K μ₁ f ω (τ.toClassHom (realToNNRealUnits t)) * (t : ℂ) ^ s)
      TauCeti.multHaar := by
  set M : ℕ := Nat.floor (max 0 (-s.re)) + 2
  have hM : 0 < (M : ℝ) + s.re := by
    have h1 : max 0 (-s.re) < (Nat.floor (max 0 (-s.re)) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : -s.re ≤ max 0 (-s.re) := le_max_right _ _
    have hM' : (M : ℝ) = (Nat.floor (max 0 (-s.re)) : ℝ) + 2 := by push_cast [M]; ring
    linarith
  refine integrable_mellin_of_decay (continuousOn_isotypic_along_section τ μ₁ f ω)
    (α := (M : ℝ)) hM ?_ (isotypic_bound_hi_along_section τ μ₁ f ω)
  exact isotypic_bound_lo_along_section τ μ₁ f ω (M : ℝ) (by
    simpa only [Real.rpow_natCast] using
      exists_norm_isotypicAdelicTheta_le_rpow_pos_of_ne_one μ₁ f hω M)

/-- **Theorem 3.2.2.1 (3)(b)**: for EVERY nontrivial $\omega \neq 1$, uniform convergence on EVERY
compact subset of $\mathbb{C}$ with no vanishing assumptions on `f`. -/
theorem tendstoUniformlyOn_isotypicMellinTruncated_of_ne_one (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁] [μ₁.IsMulLeftInvariant]
    [μ₁.IsInvInvariant]
    (f : AdelicSchwartz K) {ω : PontryaginDual (IdeleClassGroup.normOne K)} (hω : ω ≠ 1)
    {S : Set ℂ} (hS : IsCompact S)
    {a : ℕ → ℝ} (ha_ge : ∀ n, 1 ≤ a n) (ha_top : Tendsto a atTop atTop) :
    TendstoUniformlyOn
      (fun n s ↦ isotypicMellinTruncated K τ μ₁ f ω (a n)⁻¹ (a n) s)
      (isotypicMellinIntegral K τ μ₁ f ω) atTop S := by
  by_cases hSne : S.Nonempty
  · obtain ⟨s_min, hs_min, hmin⟩ := hS.exists_isMinOn hSne Complex.continuous_re.continuousOn
    set M : ℕ := Nat.floor (max 0 (-s_min.re)) + 2
    have hM : ∀ s ∈ S, 0 < (M : ℝ) + s.re := fun s hs ↦ by
      have h1 : max 0 (-s_min.re) < (Nat.floor (max 0 (-s_min.re)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h2 : -s_min.re ≤ max 0 (-s_min.re) := le_max_right _ _
      have h3 : s_min.re ≤ s.re := hmin hs
      have hM' : (M : ℝ) = (Nat.floor (max 0 (-s_min.re)) : ℝ) + 2 := by push_cast [M]; ring
      linarith
    exact tendstoUniformlyOn_isotypicMellinTruncated_of_lo_bound τ μ₁ f ω hS hM
      (by simpa only [Real.rpow_natCast] using
        exists_norm_isotypicAdelicTheta_le_rpow_pos_of_ne_one μ₁ f hω M)
      ha_ge ha_top
  · rw [Set.not_nonempty_iff_eq_empty] at hSne; subst hSne; simp [tendstoUniformlyOn_empty]

/-- **Theorem 3.2.2.1 (3)(b)**: entirety of `isotypicMellinIntegral` on $\mathbb{C}$ for every
nontrivial $\omega \neq 1$. -/
theorem differentiable_isotypicMellinIntegral_of_ne_one (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁] [μ₁.IsMulLeftInvariant]
    [μ₁.IsInvInvariant]
    (f : AdelicSchwartz K) {ω : PontryaginDual (IdeleClassGroup.normOne K)} (hω : ω ≠ 1) :
    Differentiable ℂ (isotypicMellinIntegral K τ μ₁ f ω) := by
  rw [← differentiableOn_univ]
  exact differentiableOn_isotypicMellinIntegral_of_tendsto τ μ₁ f ω isOpen_univ
    fun _ hS_comp _ ha_ge ha_top ↦
      tendstoUniformlyOn_isotypicMellinTruncated_of_ne_one τ μ₁ f hω hS_comp ha_ge ha_top

/-! ### 3. Split-Integral Identity (3.2.2.5) and Meromorphic Continuation / Residues -/

private theorem isotypicMellinIntegral_eq_globalIdelicZeta_aux (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁] [μ₁.IsMulLeftInvariant]
    [μ₁.IsInvInvariant]
    (f : AdelicSchwartz K) (ω : PontryaginDual (IdeleClassGroup.normOne K)) (s : ℂ)
    (hint : Integrable (fun t : ℝ ↦
      isotypicAdelicTheta K μ₁ f ω (τ.toClassHom (realToNNRealUnits t)) * (t : ℂ) ^ s)
      TauCeti.multHaar)
    (hpolar : 1 < s.re ∨ ω ≠ 1 ∨ (f 0 = 0 ∧ f.fourier 0 = 0)) :
    isotypicMellinIntegral K τ μ₁ f ω s =
      globalIdelicZeta K τ μ₁ f (quasiCharOfSection τ ω s) := by
  classical
  have hsplit : isotypicMellinIntegral K τ μ₁ f ω s =
      (∫ t in Set.Ici (1 : ℝ),
        isotypicAdelicTheta K μ₁ f ω (τ.toClassHom (realToNNRealUnits t)) * (t : ℂ) ^ s
        ∂TauCeti.multHaar) +
      (∫ t in Set.Ioo (0 : ℝ) 1,
        isotypicAdelicTheta K μ₁ f ω (τ.toClassHom (realToNNRealUnits t)) * (t : ℂ) ^ s
        ∂TauCeti.multHaar) := by
    rw [isotypicMellinIntegral_def]
    have hunion : Set.Ioi (0 : ℝ) = Set.Ici 1 ∪ Set.Ioo 0 1 := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ici, Set.mem_Ioo]
      constructor
      · intro ht
        rcases le_or_gt 1 t with h | h
        · exact Or.inl h
        · exact Or.inr ⟨ht, h⟩
      · rintro (h | ⟨ht, _⟩)
        · exact zero_lt_one.trans_le h
        · exact ht
    have hdisj : Disjoint (Set.Ici (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) :=
      Set.disjoint_left.mpr fun t h1 h2 ↦ not_lt_of_ge h1 h2.2
    rw [← setIntegral_univ, ← setIntegral_congr_set multHaar_Ioi_ae_eq_univ, hunion,
      setIntegral_union hdisj measurableSet_Ioo hint.integrableOn hint.integrableOn]
  have hdual_upper : idelicZetaUpper K τ μ₁ f.fourier (dualQuasiChar (quasiCharOfSection τ ω s)) =
      ∫ t in Set.Ioc (0 : ℝ) 1,
        ((t : ℂ)⁻¹ * isotypicAdelicTheta K μ₁ f.fourier ω⁻¹
          (τ.toClassHom (realToNNRealUnits t))⁻¹) * (t : ℂ) ^ s ∂TauCeti.multHaar := by
    rw [dualQuasiChar_quasiCharOfSection, idelicZetaUpper_eq_mellin]
    have hsub_hi : Set.Ici (1 : ℝ) ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦ zero_lt_one.trans_le ht
    have h1_int : IntegrableOn (fun t : ℝ ↦
        isotypicAdelicTheta K μ₁ f.fourier ω⁻¹ (τ.toClassHom (realToNNRealUnits t)) *
          (t : ℂ) ^ (1 - s)) (Set.Ici (1 : ℝ)) TauCeti.multHaar := by
      set N : ℕ := Nat.floor (max 0 (1 - s).re) + 2
      obtain ⟨C, hC, hbound⟩ := exists_norm_isotypicAdelicTheta_le_rpow_neg μ₁ f.fourier ω⁻¹ N
      have hN : (1 - s).re - (N : ℝ) < 0 := by
        have h1 := Nat.lt_floor_add_one (max 0 (1 - s).re)
        have h2 : (1 - s).re ≤ max 0 (1 - s).re := le_max_right _ _
        have hN' : (N : ℝ) = (Nat.floor (max 0 (1 - s).re) : ℝ) + 2 := by push_cast [N]; ring
        linarith
      have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
          isotypicAdelicTheta K μ₁ f.fourier ω⁻¹ (τ.toClassHom (realToNNRealUnits t)) *
            (t : ℂ) ^ (1 - s)) (TauCeti.multHaar.restrict (Set.Ici (1 : ℝ))) :=
        (((continuousOn_isotypic_along_section τ μ₁ f.fourier ω⁻¹).mono hsub_hi).mul
          fun t ht ↦ (Complex.continuousAt_ofReal_cpow_const t (1 - s)
            (Or.inr (ne_of_gt (hsub_hi ht)))).continuousWithinAt).aestronglyMeasurable
          measurableSet_Ici
      refine ((integrableOn_multHaar_Ici_one_rpow hN).const_mul C).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have ht_pos : 0 < t := zero_lt_one.trans_le ht
      have hnorm : ideleClassNormReal K (τ.toClassHom (realToNNRealUnits t)) = t := by
        rw [ideleClassNormReal_def, IdeleNormSection.ideleClassNorm_toClassHom,
          coe_realToNNRealUnits ht_pos]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      have hb := hbound (τ.toClassHom (realToNNRealUnits t)) (by rw [hnorm]; exact ht)
      rw [hnorm] at hb
      calc ‖isotypicAdelicTheta K μ₁ f.fourier ω⁻¹ (τ.toClassHom (realToNNRealUnits t))‖ *
              t ^ (1 - s).re
          ≤ (C * t ^ (-(N : ℤ))) * t ^ (1 - s).re :=
            mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg ht_pos.le _)
        _ = C * t ^ ((1 - s).re - (N : ℝ)) := by
            rw [← Real.rpow_intCast, mul_assoc, ← Real.rpow_add ht_pos]
            congr 2; push_cast; ring
    have hind_Ici : Integrable ((Set.Ici (1 : ℝ)).indicator fun t : ℝ ↦
        isotypicAdelicTheta K μ₁ f.fourier ω⁻¹ (τ.toClassHom (realToNNRealUnits t)) *
          (t : ℂ) ^ (1 - s)) TauCeti.multHaar :=
      (integrable_indicator_iff measurableSet_Ici).mpr h1_int
    rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ioc]
    have hmap_eq : (∫ x : ℝ, (Set.Ici (1 : ℝ)).indicator (fun t : ℝ ↦
          isotypicAdelicTheta K μ₁ f.fourier ω⁻¹ (τ.toClassHom (realToNNRealUnits t)) *
            (t : ℂ) ^ (1 - s)) x ∂TauCeti.multHaar) =
        ∫ x : ℝ, (Set.Ici (1 : ℝ)).indicator (fun t : ℝ ↦
          isotypicAdelicTheta K μ₁ f.fourier ω⁻¹ (τ.toClassHom (realToNNRealUnits t)) *
            (t : ℂ) ^ (1 - s)) x⁻¹ ∂TauCeti.multHaar := by
      conv_lhs => rw [← TauCeti.map_multHaar_inv]
      exact integral_map measurable_inv.aemeasurable
        (by rw [TauCeti.map_multHaar_inv]; exact hind_Ici.1)
    rw [hmap_eq]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.ae_pos_multHaar] with t ht
    by_cases hle : t ≤ 1
    · have hmem : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht, hle⟩
      have hmem' : t⁻¹ ∈ Set.Ici (1 : ℝ) := (one_le_inv₀ ht).mpr hle
      rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem]
      have hinv_unit : realToNNRealUnits t⁻¹ = (realToNNRealUnits t)⁻¹ := by
        apply Units.ext; apply NNReal.eq
        rw [Units.val_inv_eq_inv_val, NNReal.coe_inv, coe_realToNNRealUnits ht,
          coe_realToNNRealUnits (inv_pos.mpr ht)]
      have hpow : ((t⁻¹ : ℝ) : ℂ) ^ (1 - s) = (t : ℂ)⁻¹ * (t : ℂ) ^ s := by
        have hne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
        rw [Complex.ofReal_inv,
          Complex.cpow_def_of_ne_zero (inv_ne_zero hne),
          Complex.cpow_def_of_ne_zero hne,
          ← Complex.ofReal_inv, ← Complex.ofReal_log (inv_pos.mpr ht).le, Real.log_inv,
          Complex.ofReal_neg, Complex.ofReal_log ht.le]
        have heq : -(Complex.log (t : ℂ)) * (1 - s) =
            -Complex.log (t : ℂ) + Complex.log (t : ℂ) * s := by ring
        rw [heq, Complex.exp_add, Complex.exp_neg, Complex.exp_log hne, Complex.ofReal_inv]
      rw [hinv_unit, map_inv, hpow]
      ring
    · have hnot : t ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ hle h.2
      have hnot' : t⁻¹ ∉ Set.Ici (1 : ℝ) := fun h ↦ hle ((one_le_inv₀ ht).mp h)
      rw [Set.indicator_of_notMem hnot', Set.indicator_of_notMem hnot]
  rw [hsplit, setIntegral_congr_set multHaar_Ioo_ae_eq_Ioc, ← idelicZetaUpper_eq_mellin]
  rcases hpolar with hs1 | hω | ⟨hf0, hfhat0⟩
  · set Iω : ℂ := ∫ u : IdeleClassGroup.normOne K, ((ω u : Circle) : ℂ) ∂μ₁
    have hIω : Iω = if ω = 1 then (μ₁.real Set.univ : ℂ) else 0 := by
      by_cases h1 : ω = 1
      · subst h1
        have hfun : (fun u : IdeleClassGroup.normOne K ↦
            (((1 : PontryaginDual (IdeleClassGroup.normOne K)) u : Circle) : ℂ)) = fun _ ↦ 1 :=
          funext fun _ ↦ rfl
        simp only [Iω, ↓reduceIte, hfun, integral_const, mul_one, Complex.real_smul]
      · simp only [Iω, h1, ↓reduceIte]
        exact integral_pontryaginDual_eq_zero_of_ne_one μ₁ h1
    have hinv_eq : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        isotypicAdelicTheta K μ₁ f ω (τ.toClassHom (realToNNRealUnits t)) * (t : ℂ) ^ s =
          (((t : ℂ)⁻¹ * isotypicAdelicTheta K μ₁ f.fourier ω⁻¹
              (τ.toClassHom (realToNNRealUnits t))⁻¹) * (t : ℂ) ^ s) +
          ((f.fourier 0 * Iω) * (t : ℂ) ^ (s - 1)) -
          ((f 0 * Iω) * (t : ℂ) ^ s) := fun t ht ↦ by
      have hi := isotypicAdelicTheta_inversion μ₁ f ω (τ.toClassHom (realToNNRealUnits t))
      have hnorm : ideleClassNormReal K (τ.toClassHom (realToNNRealUnits t)) = t := by
        rw [ideleClassNormReal_def, IdeleNormSection.ideleClassNorm_toClassHom,
          coe_realToNNRealUnits ht.1]
      rw [hnorm] at hi
      have hne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
      have hpow_sub : (t : ℂ) ^ (s - 1) = (t : ℂ)⁻¹ * (t : ℂ) ^ s := by
        rw [Complex.cpow_sub _ _ hne, Complex.cpow_one, div_eq_inv_mul]
      rw [hpow_sub]
      have hsub := eq_sub_of_add_eq hi
      change _ = _ at hsub
      rw [hsub]
      dsimp only [Iω]
      ring
    have hsub_lo : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦ ht.1
    have hint_t1 : IntegrableOn (fun t : ℝ ↦
        ((t : ℂ)⁻¹ * isotypicAdelicTheta K μ₁ f.fourier ω⁻¹
          (τ.toClassHom (realToNNRealUnits t))⁻¹) * (t : ℂ) ^ s)
        (Set.Ioc (0 : ℝ) 1) TauCeti.multHaar := by
      obtain ⟨C, hC, hbound⟩ := exists_norm_isotypicAdelicTheta_le_rpow_neg μ₁ f.fourier ω⁻¹ 0
      have hcont_inv : ContinuousOn (fun t : ℝ ↦
          isotypicAdelicTheta K μ₁ f.fourier ω⁻¹ (τ.toClassHom (realToNNRealUnits t))⁻¹)
          (Set.Ioi (0 : ℝ)) :=
        (continuous_isotypicAdelicTheta μ₁ f.fourier ω⁻¹).comp_continuousOn
          (continuous_inv.comp_continuousOn
            (τ.toClassHom.continuous.comp_continuousOn continuousOn_realToNNRealUnits))
      have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
          ((t : ℂ)⁻¹ * isotypicAdelicTheta K μ₁ f.fourier ω⁻¹
            (τ.toClassHom (realToNNRealUnits t))⁻¹) * (t : ℂ) ^ s)
          (TauCeti.multHaar.restrict (Set.Ioc (0 : ℝ) 1)) :=
        (((Complex.continuous_ofReal.continuousOn.inv₀ fun t ht ↦
              Complex.ofReal_ne_zero.mpr (ne_of_gt (hsub_lo ht))).mul
            (hcont_inv.mono hsub_lo)).mul fun t ht ↦
              (Complex.continuousAt_ofReal_cpow_const t s
                (Or.inr (ne_of_gt (hsub_lo ht)))).continuousWithinAt).aestronglyMeasurable
          measurableSet_Ioc
      refine ((integrableOn_multHaar_Ioc_zero_one_rpow (r := s.re - 1) (by linarith)).const_mul
        C).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hnorm : ideleClassNormReal K (τ.toClassHom (realToNNRealUnits t))⁻¹ = t⁻¹ := by
        rw [ideleClassNormReal_inv, ideleClassNormReal_def,
          IdeleNormSection.ideleClassNorm_toClassHom, coe_realToNNRealUnits ht.1]
      have hb := hbound (τ.toClassHom (realToNNRealUnits t))⁻¹
        (by rw [hnorm]; exact (one_le_inv₀ ht.1).mpr ht.2)
      simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one] at hb
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht.1.le,
        Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
      calc t⁻¹ * ‖isotypicAdelicTheta K μ₁ f.fourier ω⁻¹ (τ.toClassHom (realToNNRealUnits t))⁻¹‖ *
              t ^ s.re
          ≤ t⁻¹ * C * t ^ s.re := by
            have h1 : 0 ≤ t⁻¹ := (inv_pos.mpr ht.1).le
            have h2 : 0 ≤ t ^ s.re := Real.rpow_nonneg ht.1.le _
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb h1) h2
        _ = C * t ^ (s.re - 1) := by
            rw [Real.rpow_sub ht.1, Real.rpow_one, div_eq_inv_mul]; ring
    have hint_cpow : ∀ z : ℂ, 0 < z.re →
        IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ z) (Set.Ioc (0 : ℝ) 1) TauCeti.multHaar :=
      fun z hz ↦ by
        have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ z)
            (TauCeti.multHaar.restrict (Set.Ioc (0 : ℝ) 1)) :=
          (ContinuousOn.aestronglyMeasurable
            (fun t ht ↦ (Complex.continuousAt_ofReal_cpow_const t z
              (Or.inr (ne_of_gt (hsub_lo ht)))).continuousWithinAt) measurableSet_Ioc)
        refine (integrableOn_multHaar_Ioc_zero_one_rpow hz).mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
    have hint_t2 : IntegrableOn (fun t : ℝ ↦ (f.fourier 0 * Iω) * (t : ℂ) ^ (s - 1))
        (Set.Ioc (0 : ℝ) 1) TauCeti.multHaar :=
      (hint_cpow (s - 1) (by simp; linarith)).const_mul _
    have hint_t3 : IntegrableOn (fun t : ℝ ↦ (f 0 * Iω) * (t : ℂ) ^ s)
        (Set.Ioc (0 : ℝ) 1) TauCeti.multHaar :=
      (hint_cpow s (by linarith)).const_mul _
    rw [setIntegral_congr_fun measurableSet_Ioc hinv_eq]
    have hsplit_int : (∫ t in Set.Ioc (0 : ℝ) 1,
        (((t : ℂ)⁻¹ * isotypicAdelicTheta K μ₁ f.fourier ω⁻¹
            (τ.toClassHom (realToNNRealUnits t))⁻¹) * (t : ℂ) ^ s +
          (f.fourier 0 * Iω) * (t : ℂ) ^ (s - 1) -
          (f 0 * Iω) * (t : ℂ) ^ s) ∂TauCeti.multHaar) =
        (∫ t in Set.Ioc (0 : ℝ) 1, ((t : ℂ)⁻¹ * isotypicAdelicTheta K μ₁ f.fourier ω⁻¹
            (τ.toClassHom (realToNNRealUnits t))⁻¹) * (t : ℂ) ^ s ∂TauCeti.multHaar) +
        (∫ t in Set.Ioc (0 : ℝ) 1, (f.fourier 0 * Iω) * (t : ℂ) ^ (s - 1) ∂TauCeti.multHaar) -
        (∫ t in Set.Ioc (0 : ℝ) 1, (f 0 * Iω) * (t : ℂ) ^ s ∂TauCeti.multHaar) := by
      have h12 : (∫ t in Set.Ioc (0 : ℝ) 1,
          (((t : ℂ)⁻¹ * isotypicAdelicTheta K μ₁ f.fourier ω⁻¹
              (τ.toClassHom (realToNNRealUnits t))⁻¹) * (t : ℂ) ^ s +
            (f.fourier 0 * Iω) * (t : ℂ) ^ (s - 1)) ∂TauCeti.multHaar) =
          (∫ t in Set.Ioc (0 : ℝ) 1, ((t : ℂ)⁻¹ * isotypicAdelicTheta K μ₁ f.fourier ω⁻¹
              (τ.toClassHom (realToNNRealUnits t))⁻¹) * (t : ℂ) ^ s ∂TauCeti.multHaar) +
          (∫ t in Set.Ioc (0 : ℝ) 1, (f.fourier 0 * Iω) * (t : ℂ) ^ (s - 1) ∂TauCeti.multHaar) :=
        integral_add hint_t1 hint_t2
      rw [← h12]
      exact integral_sub (hint_t1.add hint_t2) hint_t3
    rw [hsplit_int, integral_const_mul, integral_const_mul,
      integral_multHaar_Ioc_zero_one_cpow (s := s - 1) (by simp; linarith),
      integral_multHaar_Ioc_zero_one_cpow (s := s) (by linarith),
      ← hdual_upper, hIω]
    by_cases h1 : ω = 1
    · subst h1
      rw [globalIdelicZeta_of_eq_one τ μ₁ f (quasiCharNormOneRestriction_quasiCharOfSection τ 1 s),
        quasiCharParam_quasiCharOfSection]
      simp only [↓reduceIte, div_eq_mul_inv]
      ring
    · rw [globalIdelicZeta_of_ne_one τ μ₁ f
        (by rw [quasiCharNormOneRestriction_quasiCharOfSection]; exact h1)]
      simp [h1]
  · rw [globalIdelicZeta_of_ne_one τ μ₁ f
      (by rw [quasiCharNormOneRestriction_quasiCharOfSection]; exact hω), hdual_upper]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hi := isotypicAdelicTheta_inversion_of_ne_one μ₁ f hω
      (τ.toClassHom (realToNNRealUnits t))
    have hnorm : ideleClassNormReal K (τ.toClassHom (realToNNRealUnits t)) = t := by
      rw [ideleClassNormReal_def, IdeleNormSection.ideleClassNorm_toClassHom,
        coe_realToNNRealUnits ht.1]
    rw [hnorm] at hi
    rw [hi]
  · rw [globalIdelicZeta_of_vanish τ μ₁ hf0 hfhat0, hdual_upper]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hi := isotypicAdelicTheta_inversion_of_vanish μ₁ hf0 hfhat0 ω
      (τ.toClassHom (realToNNRealUnits t))
    have hnorm : ideleClassNormReal K (τ.toClassHom (realToNNRealUnits t)) = t := by
      rw [ideleClassNormReal_def, IdeleNormSection.ideleClassNorm_toClassHom,
        coe_realToNNRealUnits ht.1]
    rw [hnorm] at hi
    rw [hi]

/-- **Identity (3.2.2.5) on $\Omega(C_K)(\omega)_{> 1}$**:
$$\int_0^\infty \Phi_{K,\omega}(f)(\tau(t))\,t^s\,\frac{\mathrm{d}t}{t} =
  Z(f, \omega \otimes |\cdot|^s)$$
for every `f`, `ω`, and `s` with `1 < s.re`. -/
theorem isotypicMellinIntegral_eq_globalIdelicZeta_of_one_lt (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁] [μ₁.IsMulLeftInvariant]
    [μ₁.IsInvInvariant]
    (f : AdelicSchwartz K) (ω : PontryaginDual (IdeleClassGroup.normOne K))
    {s : ℂ} (hs : 1 < s.re) :
    isotypicMellinIntegral K τ μ₁ f ω s =
      globalIdelicZeta K τ μ₁ f (quasiCharOfSection τ ω s) :=
  isotypicMellinIntegral_eq_globalIdelicZeta_aux τ μ₁ f ω s
    (integrable_isotypicMellin_of_one_lt τ μ₁ f ω hs) (Or.inl hs)

/-- **Identity (3.2.2.5) on ALL of $\Omega(C_K)(\omega)$ for $\omega \neq 1$**:
$$\int_0^\infty \Phi_{K,\omega}(f)(\tau(t))\,t^s\,\frac{\mathrm{d}t}{t} =
  Z(f, \omega \otimes |\cdot|^s)$$
for every `f`, every nontrivial `ω ≠ 1`, and every `s : ℂ`. -/
theorem isotypicMellinIntegral_eq_globalIdelicZeta_of_ne_one (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁] [μ₁.IsMulLeftInvariant]
    [μ₁.IsInvInvariant]
    (f : AdelicSchwartz K) {ω : PontryaginDual (IdeleClassGroup.normOne K)} (hω : ω ≠ 1) (s : ℂ) :
    isotypicMellinIntegral K τ μ₁ f ω s =
      globalIdelicZeta K τ μ₁ f (quasiCharOfSection τ ω s) :=
  isotypicMellinIntegral_eq_globalIdelicZeta_aux τ μ₁ f ω s
    (integrable_isotypicMellin_of_ne_one τ μ₁ f hω s) (Or.inr (Or.inl hω))

/-- **Identity (3.2.2.5) on ALL of $\Omega(C_K)$ when $f(0) = \hat{f}(0) = 0$**:
$$\int_0^\infty \Phi_{K,\omega}(f)(\tau(t))\,t^s\,\frac{\mathrm{d}t}{t} =
  Z(f, \omega \otimes |\cdot|^s)$$
for every `ω` and every `s : ℂ`. -/
theorem isotypicMellinIntegral_eq_globalIdelicZeta_of_vanish (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁] [μ₁.IsMulLeftInvariant]
    [μ₁.IsInvInvariant]
    {f : AdelicSchwartz K} (hf0 : f 0 = 0) (hfhat0 : f.fourier 0 = 0)
    (ω : PontryaginDual (IdeleClassGroup.normOne K)) (s : ℂ) :
    isotypicMellinIntegral K τ μ₁ f ω s =
      globalIdelicZeta K τ μ₁ f (quasiCharOfSection τ ω s) :=
  isotypicMellinIntegral_eq_globalIdelicZeta_aux τ μ₁ f ω s
    (integrable_isotypicMellin_of_vanish τ μ₁ hf0 hfhat0 ω s) (Or.inr (Or.inr ⟨hf0, hfhat0⟩))

/-! ### 4. Theorem 3.2.2.1 (1), (1a), (2), (2a), (2b): Full $C_K$ Integrals and Residues -/

/-- **Theorem 3.2.2.1 (1) & (2)**: absolute convergence of
$L(f, c) = \int_{C_K} \Phi_K(f)(x)\,c(x)\,\mathrm{d}\mu(x)$ on $\Omega(C_K)_{> 1}$. -/
theorem integrable_idelicZetaIntegrand_of_one_lt (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (f : AdelicSchwartz K) {c : HeckeCharacter K} (hc : c ∈ quasiCharHalfPlane K 1) :
    Integrable (fun x : IdeleClassGroup (𝓞 K) K ↦ adelicThetaClass K f x * ((c x : ℂˣ) : ℂ))
      (ideleClassHaar τ μ₁) := by
  set σ : ℝ := c.shift
  have hσ : 1 < σ := hc
  obtain ⟨C₁, hC₁, hlo⟩ := exists_norm_adelicThetaClass_le_inv f
  set N : ℕ := Nat.floor (max 0 σ) + 2
  obtain ⟨C₂, hC₂, hhi⟩ := exists_norm_adelicThetaClass_le_rpow_neg f N
  have hN : σ - (N : ℝ) < 0 := by
    have h1 := Nat.lt_floor_add_one (max 0 σ)
    have h2 : σ ≤ max 0 σ := le_max_right _ _
    have hN' : (N : ℝ) = (Nat.floor (max 0 σ) : ℝ) + 2 := by push_cast [N]; ring
    linarith
  let g : ℝ → ℝ := fun t ↦ if t ≤ 1 then C₁ * t ^ (σ - 1) else C₂ * t ^ (σ - (N : ℝ))
  have hg_int : Integrable g TauCeti.multHaar :=
    integrable_piecewise_rpow_multHaar (by linarith) hN
  have hcont : Continuous fun x : IdeleClassGroup (𝓞 K) K ↦
      adelicThetaClass K f x * ((c x : ℂˣ) : ℂ) :=
    (continuous_adelicThetaClass f).mul (Units.continuous_val.comp c.continuous)
  refine integrable_ideleClassHaar_of_bound τ μ₁ hcont.aestronglyMeasurable hg_int fun x ↦ ?_
  have hx_pos : 0 < ideleClassNormReal K x := ideleClassNormReal_pos x
  rw [norm_mul, HeckeCharacter.norm_apply_eq_rpow_shift]
  change ‖adelicThetaClass K f x‖ * (ideleClassNormReal K x) ^ σ ≤ g (ideleClassNormReal K x)
  by_cases hx1 : ideleClassNormReal K x ≤ 1
  · simp only [g, hx1, ↓reduceIte]
    calc ‖adelicThetaClass K f x‖ * (ideleClassNormReal K x) ^ σ
        ≤ (C₁ * (ideleClassNormReal K x)⁻¹) * (ideleClassNormReal K x) ^ σ :=
          mul_le_mul_of_nonneg_right (hlo x hx1) (Real.rpow_nonneg hx_pos.le _)
      _ = C₁ * (ideleClassNormReal K x) ^ (σ - 1) := by
          rw [Real.rpow_sub hx_pos, Real.rpow_one, div_eq_inv_mul]; ring
  · simp only [g, hx1, ↓reduceIte]
    have h1x : 1 ≤ ideleClassNormReal K x := le_of_not_ge hx1
    calc ‖adelicThetaClass K f x‖ * (ideleClassNormReal K x) ^ σ
        ≤ (C₂ * (ideleClassNormReal K x) ^ (-(N : ℤ))) * (ideleClassNormReal K x) ^ σ :=
          mul_le_mul_of_nonneg_right (hhi x h1x) (Real.rpow_nonneg hx_pos.le _)
      _ = C₂ * (ideleClassNormReal K x) ^ (σ - (N : ℝ)) := by
          rw [← Real.rpow_intCast, mul_assoc, ← Real.rpow_add hx_pos]
          congr 2; push_cast; ring

/-- **Theorem 3.2.2.1 (2)(a)**: when $f(0) = \hat{f}(0) = 0$, the full $C_K$ integral
$L(f, c) = \int_{C_K} \Phi_K(f)(x)\,c(x)\,\mathrm{d}\mu(x)$ is absolutely convergent for EVERY
quasi-character $c \in \Omega(C_K)$. -/
theorem integrable_idelicZetaIntegrand_of_vanish (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    {f : AdelicSchwartz K} (hf0 : f 0 = 0) (hfhat0 : f.fourier 0 = 0) (c : HeckeCharacter K) :
    Integrable (fun x : IdeleClassGroup (𝓞 K) K ↦ adelicThetaClass K f x * ((c x : ℂˣ) : ℂ))
      (ideleClassHaar τ μ₁) := by
  set σ : ℝ := c.shift
  set M : ℕ := Nat.floor (max 0 (-σ)) + 2
  have hM : 0 < (M : ℝ) + σ := by
    have h1 := Nat.lt_floor_add_one (max 0 (-σ))
    have h2 : -σ ≤ max 0 (-σ) := le_max_right _ _
    have hM' : (M : ℝ) = (Nat.floor (max 0 (-σ)) : ℝ) + 2 := by push_cast [M]; ring
    linarith
  obtain ⟨C₁, hC₁, hlo⟩ := exists_norm_adelicThetaClass_le_rpow_pos_of_vanish hf0 hfhat0 M
  set N : ℕ := Nat.floor (max 0 σ) + 2
  obtain ⟨C₂, hC₂, hhi⟩ := exists_norm_adelicThetaClass_le_rpow_neg f N
  have hN : σ - (N : ℝ) < 0 := by
    have h1 := Nat.lt_floor_add_one (max 0 σ)
    have h2 : σ ≤ max 0 σ := le_max_right _ _
    have hN' : (N : ℝ) = (Nat.floor (max 0 σ) : ℝ) + 2 := by push_cast [N]; ring
    linarith
  let g : ℝ → ℝ := fun t ↦ if t ≤ 1 then C₁ * t ^ ((M : ℝ) + σ) else C₂ * t ^ (σ - (N : ℝ))
  have hg_int : Integrable g TauCeti.multHaar := integrable_piecewise_rpow_multHaar hM hN
  have hcont : Continuous fun x : IdeleClassGroup (𝓞 K) K ↦
      adelicThetaClass K f x * ((c x : ℂˣ) : ℂ) :=
    (continuous_adelicThetaClass f).mul (Units.continuous_val.comp c.continuous)
  refine integrable_ideleClassHaar_of_bound τ μ₁ hcont.aestronglyMeasurable hg_int fun x ↦ ?_
  have hx_pos : 0 < ideleClassNormReal K x := ideleClassNormReal_pos x
  rw [norm_mul, HeckeCharacter.norm_apply_eq_rpow_shift]
  change ‖adelicThetaClass K f x‖ * (ideleClassNormReal K x) ^ σ ≤ g (ideleClassNormReal K x)
  by_cases hx1 : ideleClassNormReal K x ≤ 1
  · simp only [g, hx1, ↓reduceIte]
    calc ‖adelicThetaClass K f x‖ * (ideleClassNormReal K x) ^ σ
        ≤ (C₁ * (ideleClassNormReal K x) ^ M) * (ideleClassNormReal K x) ^ σ :=
          mul_le_mul_of_nonneg_right (hlo x hx1) (Real.rpow_nonneg hx_pos.le _)
      _ = C₁ * (ideleClassNormReal K x) ^ ((M : ℝ) + σ) := by
          rw [← Real.rpow_natCast, mul_assoc, ← Real.rpow_add hx_pos]
  · simp only [g, hx1, ↓reduceIte]
    have h1x : 1 ≤ ideleClassNormReal K x := le_of_not_ge hx1
    calc ‖adelicThetaClass K f x‖ * (ideleClassNormReal K x) ^ σ
        ≤ (C₂ * (ideleClassNormReal K x) ^ (-(N : ℤ))) * (ideleClassNormReal K x) ^ σ :=
          mul_le_mul_of_nonneg_right (hhi x h1x) (Real.rpow_nonneg hx_pos.le _)
      _ = C₂ * (ideleClassNormReal K x) ^ (σ - (N : ℝ)) := by
          rw [← Real.rpow_intCast, mul_assoc, ← Real.rpow_add hx_pos]
          congr 2; push_cast; ring

/-- Fubini bridge between `idelicZetaIntegral` and `isotypicMellinIntegral` whenever the full
$C_K$ integrand is integrable. -/
theorem idelicZetaIntegral_eq_isotypicMellinIntegral (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (f : AdelicSchwartz K) (ω : PontryaginDual (IdeleClassGroup.normOne K)) (s : ℂ)
    (hint : Integrable (fun x : IdeleClassGroup (𝓞 K) K ↦
      adelicThetaClass K f x * ((quasiCharOfSection τ ω s x : ℂˣ) : ℂ)) (ideleClassHaar τ μ₁)) :
    idelicZetaIntegral K τ μ₁ f (quasiCharOfSection τ ω s) =
      isotypicMellinIntegral K τ μ₁ f ω s := by
  rw [idelicZetaIntegral_def, integral_ideleClassHaar τ μ₁ hint, isotypicMellinIntegral_def]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.ae_pos_multHaar] with t ht
  have hinner : (fun u : IdeleClassGroup.normOne K ↦
      adelicThetaClass K f ((u : IdeleClassGroup (𝓞 K) K) * τ.toClassHom (realToNNRealUnits t)) *
        ((quasiCharOfSection τ ω s
          ((u : IdeleClassGroup (𝓞 K) K) * τ.toClassHom (realToNNRealUnits t)) : ℂˣ) : ℂ)) =
      fun u : IdeleClassGroup.normOne K ↦
        (adelicThetaClass K f
            ((u : IdeleClassGroup (𝓞 K) K) * τ.toClassHom (realToNNRealUnits t)) *
          ((ω u : Circle) : ℂ)) * (t : ℂ) ^ s := by
    funext u
    rw [map_mul, Units.val_mul, quasiCharOfSection_apply_normOne, quasiCharOfSection_apply_section,
      coe_realToNNRealUnits ht]
    ring
  rw [hinner, integral_mul_const, isotypicAdelicTheta_def]

/-- **Theorem 3.2.2.1 (1)(a) & (3.2.2.5)**: `globalIdelicZeta` extends `idelicZetaIntegral` from
$\Omega(C_K)_{> 1}$ to all of $\Omega(C_K)$. -/
theorem globalIdelicZeta_eq_idelicZetaIntegral_of_one_lt (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁] [μ₁.IsMulLeftInvariant]
    [μ₁.IsInvInvariant]
    (f : AdelicSchwartz K) {c : HeckeCharacter K} (hc : c ∈ quasiCharHalfPlane K 1) :
    globalIdelicZeta K τ μ₁ f c = idelicZetaIntegral K τ μ₁ f c := by
  have hparam := eq_quasiCharOfSection_quasiCharParam τ c
  set ω := quasiCharNormOneRestriction c
  set s := quasiCharParam τ c
  have hs : 1 < s.re := by rwa [re_quasiCharParam]
  conv_lhs => rw [hparam]
  conv_rhs => rw [hparam]
  rw [← isotypicMellinIntegral_eq_globalIdelicZeta_of_one_lt τ μ₁ f ω hs,
    ← idelicZetaIntegral_eq_isotypicMellinIntegral τ μ₁ f ω s
      (by rw [← hparam]; exact integrable_idelicZetaIntegrand_of_one_lt τ μ₁ f hc)]

/-- **Theorem 3.2.2.1 (2)(a) & (3.2.2.5)**: when $f(0) = \hat{f}(0) = 0$, `globalIdelicZeta`
equals `idelicZetaIntegral` on ALL of $\Omega(C_K)$. -/
theorem globalIdelicZeta_eq_idelicZetaIntegral_of_vanish (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁] [μ₁.IsMulLeftInvariant]
    [μ₁.IsInvInvariant]
    {f : AdelicSchwartz K} (hf0 : f 0 = 0) (hfhat0 : f.fourier 0 = 0) (c : HeckeCharacter K) :
    globalIdelicZeta K τ μ₁ f c = idelicZetaIntegral K τ μ₁ f c := by
  have hparam := eq_quasiCharOfSection_quasiCharParam τ c
  set ω := quasiCharNormOneRestriction c
  set s := quasiCharParam τ c
  conv_lhs => rw [hparam]
  conv_rhs => rw [hparam]
  rw [← isotypicMellinIntegral_eq_globalIdelicZeta_of_vanish τ μ₁ hf0 hfhat0 ω s,
    ← idelicZetaIntegral_eq_isotypicMellinIntegral τ μ₁ f ω s
      (by rw [← hparam]; exact integrable_idelicZetaIntegrand_of_vanish τ μ₁ hf0 hfhat0 c)]

/-- **Theorem 3.2.2.1 (1) & (2) & Remark 3.2.2.2**: uniform convergence on compact subsets of
$\{s : \mathrm{Re}(s) > 1\}$ of the truncated shell integrals
$\int_{C_K[1/a_n, a_n]} \Phi_K(f)(x) c(x)\,\mathrm{d}\mu(x)$. -/
theorem tendstoUniformlyOn_idelicZetaTruncated_of_one_lt (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (f : AdelicSchwartz K) (ω : PontryaginDual (IdeleClassGroup.normOne K))
    {S : Set ℂ} (hS : IsCompact S) (hS_gt : ∀ s ∈ S, 1 < s.re)
    {a : ℕ → ℝ} (ha_ge : ∀ n, 1 ≤ a n) (ha_top : Tendsto a atTop atTop) :
    TendstoUniformlyOn
      (fun n s ↦ idelicZetaTruncated K τ μ₁ f (a n)⁻¹ (a n) (quasiCharOfSection τ ω s))
      (fun s ↦ idelicZetaIntegral K τ μ₁ f (quasiCharOfSection τ ω s)) atTop S := by
  have h1 := tendstoUniformlyOn_isotypicMellinTruncated_of_one_lt τ μ₁ f ω hS hS_gt ha_ge ha_top
  refine h1.congr ?_ |>.congr_right fun s hs ↦ ?_
  · refine Filter.Eventually.of_forall fun n s _ ↦ ?_
    exact (idelicZetaTruncated_eq_isotypicMellinTruncated τ μ₁ f ω
      (inv_pos.mpr (zero_lt_one.trans_le (ha_ge n))) s).symm
  · exact (idelicZetaIntegral_eq_isotypicMellinIntegral τ μ₁ f ω s
      (integrable_idelicZetaIntegrand_of_one_lt τ μ₁ f
        (by rw [mem_quasiCharHalfPlane_iff, shift_quasiCharOfSection]; exact hS_gt s hs))).symm

/-- **Theorem 3.2.2.1 (2)(a) & Remark 3.2.2.2**: when $f(0) = \hat{f}(0) = 0$, the truncated shell
integrals converge uniformly on EVERY compact subset of $\mathbb{C}$ to `idelicZetaIntegral`. -/
theorem tendstoUniformlyOn_idelicZetaTruncated_of_vanish (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁] [μ₁.IsInvInvariant]
    {f : AdelicSchwartz K} (hf0 : f 0 = 0) (hfhat0 : f.fourier 0 = 0)
    (ω : PontryaginDual (IdeleClassGroup.normOne K))
    {S : Set ℂ} (hS : IsCompact S)
    {a : ℕ → ℝ} (ha_ge : ∀ n, 1 ≤ a n) (ha_top : Tendsto a atTop atTop) :
    TendstoUniformlyOn
      (fun n s ↦ idelicZetaTruncated K τ μ₁ f (a n)⁻¹ (a n) (quasiCharOfSection τ ω s))
      (fun s ↦ idelicZetaIntegral K τ μ₁ f (quasiCharOfSection τ ω s)) atTop S := by
  have h1 := tendstoUniformlyOn_isotypicMellinTruncated_of_vanish τ μ₁ hf0 hfhat0 ω hS ha_ge ha_top
  refine h1.congr ?_ |>.congr_right fun s _ ↦ ?_
  · refine Filter.Eventually.of_forall fun n s _ ↦ ?_
    exact (idelicZetaTruncated_eq_isotypicMellinTruncated τ μ₁ f ω
      (inv_pos.mpr (zero_lt_one.trans_le (ha_ge n))) s).symm
  · exact (idelicZetaIntegral_eq_isotypicMellinIntegral τ μ₁ f ω s
      (integrable_idelicZetaIntegrand_of_vanish τ μ₁ hf0 hfhat0 _)).symm

/-- **Theorem 3.2.2.1 (2)(b) & Remark 3.2.2.2**: for EVERY nontrivial $\omega \neq 1$, with NO
vanishing assumptions on `f`, the truncated shell integrals
$\int_{C_K[1/a_n, a_n]} \Phi_K(f)(x) (\omega \otimes |\cdot|^s)(x)\,\mathrm{d}\mu(x)$ converge
uniformly on EVERY compact subset of $\mathbb{C}$ to `globalIdelicZeta`. -/
theorem tendstoUniformlyOn_idelicZetaTruncated_of_ne_one (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁] [μ₁.IsMulLeftInvariant]
    [μ₁.IsInvInvariant]
    (f : AdelicSchwartz K) {ω : PontryaginDual (IdeleClassGroup.normOne K)} (hω : ω ≠ 1)
    {S : Set ℂ} (hS : IsCompact S)
    {a : ℕ → ℝ} (ha_ge : ∀ n, 1 ≤ a n) (ha_top : Tendsto a atTop atTop) :
    TendstoUniformlyOn
      (fun n s ↦ idelicZetaTruncated K τ μ₁ f (a n)⁻¹ (a n) (quasiCharOfSection τ ω s))
      (fun s ↦ globalIdelicZeta K τ μ₁ f (quasiCharOfSection τ ω s)) atTop S := by
  have h1 := tendstoUniformlyOn_isotypicMellinTruncated_of_ne_one τ μ₁ f hω hS ha_ge ha_top
  refine h1.congr ?_ |>.congr_right fun s _ ↦ ?_
  · refine Filter.Eventually.of_forall fun n s _ ↦ ?_
    exact (idelicZetaTruncated_eq_isotypicMellinTruncated τ μ₁ f ω
      (inv_pos.mpr (zero_lt_one.trans_le (ha_ge n))) s).symm
  · exact isotypicMellinIntegral_eq_globalIdelicZeta_of_ne_one τ μ₁ f hω s

/-- **Theorem 3.2.2.1 (1)**: holomorphicity of `idelicZetaIntegral` on
$\Omega(C_K)(\omega)_{>1}$. -/
theorem differentiableOn_idelicZetaIntegral_of_one_lt (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (f : AdelicSchwartz K) (ω : PontryaginDual (IdeleClassGroup.normOne K)) :
    DifferentiableOn ℂ (fun s : ℂ ↦ idelicZetaIntegral K τ μ₁ f (quasiCharOfSection τ ω s))
      {s : ℂ | 1 < s.re} := by
  refine (differentiableOn_isotypicMellinIntegral_of_one_lt τ μ₁ f ω).congr fun s hs ↦ ?_
  exact idelicZetaIntegral_eq_isotypicMellinIntegral τ μ₁ f ω s
    (integrable_idelicZetaIntegrand_of_one_lt τ μ₁ f
      (by rw [mem_quasiCharHalfPlane_iff, shift_quasiCharOfSection]; exact hs))

/-- **Theorem 3.2.2.1 (1)(a) & (2)(b)**: `globalIdelicZeta` is entire on EVERY nontrivial component
$\Omega(C_K)(\omega)$ ($\omega \neq 1$). -/
theorem differentiable_globalIdelicZeta_of_ne_one (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁] [μ₁.IsMulLeftInvariant]
    [μ₁.IsInvInvariant]
    (f : AdelicSchwartz K) {ω : PontryaginDual (IdeleClassGroup.normOne K)} (hω : ω ≠ 1) :
    Differentiable ℂ (fun s : ℂ ↦ globalIdelicZeta K τ μ₁ f (quasiCharOfSection τ ω s)) := by
  have heq : (fun s : ℂ ↦ globalIdelicZeta K τ μ₁ f (quasiCharOfSection τ ω s)) =
      isotypicMellinIntegral K τ μ₁ f ω :=
    funext fun s ↦ (isotypicMellinIntegral_eq_globalIdelicZeta_of_ne_one τ μ₁ f hω s).symm
  rw [heq]
  exact differentiable_isotypicMellinIntegral_of_ne_one τ μ₁ f hω

/-- **Theorem 3.2.2.1 (2)(a) & (3.2.2.5)**: when $f(0) = \hat{f}(0) = 0$, `globalIdelicZeta`
is entire on EVERY component $\Omega(C_K)(\omega)$ (including $\omega = 1$). -/
theorem differentiable_globalIdelicZeta_of_vanish (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁] [μ₁.IsMulLeftInvariant]
    [μ₁.IsInvInvariant]
    {f : AdelicSchwartz K} (hf0 : f 0 = 0) (hfhat0 : f.fourier 0 = 0)
    (ω : PontryaginDual (IdeleClassGroup.normOne K)) :
    Differentiable ℂ (fun s : ℂ ↦ globalIdelicZeta K τ μ₁ f (quasiCharOfSection τ ω s)) := by
  have heq : (fun s : ℂ ↦ globalIdelicZeta K τ μ₁ f (quasiCharOfSection τ ω s)) =
      isotypicMellinIntegral K τ μ₁ f ω :=
    funext fun s ↦ (isotypicMellinIntegral_eq_globalIdelicZeta_of_vanish τ μ₁ hf0 hfhat0 ω s).symm
  rw [heq]
  exact differentiable_isotypicMellinIntegral_of_vanish τ μ₁ hf0 hfhat0 ω

/-- **Theorem 3.2.2.1 (1)(a) — Holomorphicity off the two simple poles**: on the trivial component
$\Omega(C_K)(1)$, `globalIdelicZeta` is holomorphic at every $s \notin \{0, 1\}$. -/
theorem differentiableAt_globalIdelicZeta_one (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (f : AdelicSchwartz K) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ (fun z : ℂ ↦ globalIdelicZeta K τ μ₁ f (quasiCharOfSection τ 1 z)) s := by
  have heq : (fun z : ℂ ↦ globalIdelicZeta K τ μ₁ f (quasiCharOfSection τ 1 z)) =
      fun z : ℂ ↦
        idelicZetaUpper K τ μ₁ f (quasiCharOfSection τ 1 z) +
        idelicZetaUpper K τ μ₁ f.fourier (quasiCharOfSection τ 1 (1 - z)) +
        (μ₁.real Set.univ : ℂ) * (f.fourier 0 / (z - 1) - f 0 / z) := by
    funext z
    rw [globalIdelicZeta_of_eq_one τ μ₁ f (quasiCharNormOneRestriction_quasiCharOfSection τ 1 z),
      dualQuasiChar_quasiCharOfSection, inv_one, quasiCharParam_quasiCharOfSection]
  rw [heq]
  have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦
      idelicZetaUpper K τ μ₁ f (quasiCharOfSection τ 1 z)) s :=
    (differentiable_idelicZetaUpper τ μ₁ f 1).differentiableAt
  have hd2 : DifferentiableAt ℂ (fun z : ℂ ↦
      idelicZetaUpper K τ μ₁ f.fourier (quasiCharOfSection τ 1 (1 - z))) s :=
    (differentiable_idelicZetaUpper τ μ₁ f.fourier 1).differentiableAt.comp s
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)
  have hd3 : DifferentiableAt ℂ (fun z : ℂ ↦
      (μ₁.real Set.univ : ℂ) * (f.fourier 0 / (z - 1) - f 0 / z)) s :=
    (differentiableAt_const _).mul
      (((differentiableAt_const _).div
          (differentiableAt_id.sub (differentiableAt_const (1 : ℂ)))
          (sub_ne_zero.mpr hs1)).sub
        ((differentiableAt_const _).div differentiableAt_id hs0))
  exact (hd1.add hd2).add hd3

/-- **Theorem 3.2.2.1 (1)(a) — Residue at $c = 1$ ($s = 0$, $\omega = 1$)**:
$$\lim_{s \to 0} s \cdot Z(f, |\cdot|_K^s) = -\mu_1(C_K^1)\,f(0).$$ -/
theorem globalIdelicZeta_residue_zero (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁] (f : AdelicSchwartz K) :
    Tendsto (fun s : ℂ ↦ s * globalIdelicZeta K τ μ₁ f (quasiCharOfSection τ 1 s))
      (𝓝[≠] (0 : ℂ)) (𝓝 (-(μ₁.real Set.univ : ℂ) * f 0)) := by
  have hev : (fun s : ℂ ↦ s * globalIdelicZeta K τ μ₁ f (quasiCharOfSection τ 1 s)) =ᶠ[𝓝[≠] (0 : ℂ)]
      fun s : ℂ ↦
        s * (idelicZetaUpper K τ μ₁ f (quasiCharOfSection τ 1 s) +
          idelicZetaUpper K τ μ₁ f.fourier (quasiCharOfSection τ 1 (1 - s)) +
          (μ₁.real Set.univ : ℂ) * (f.fourier 0 / (s - 1))) -
        (μ₁.real Set.univ : ℂ) * f 0 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [globalIdelicZeta_of_eq_one τ μ₁ f (quasiCharNormOneRestriction_quasiCharOfSection τ 1 s),
      dualQuasiChar_quasiCharOfSection, inv_one, quasiCharParam_quasiCharOfSection]
    have hne : s ≠ 0 := hs
    field_simp [hne]
    ring
  rw [tendsto_congr' hev]
  have hcont_reg : ContinuousAt (fun s : ℂ ↦
      idelicZetaUpper K τ μ₁ f (quasiCharOfSection τ 1 s) +
      idelicZetaUpper K τ μ₁ f.fourier (quasiCharOfSection τ 1 (1 - s)) +
      (μ₁.real Set.univ : ℂ) * (f.fourier 0 / (s - 1))) (0 : ℂ) := by
    have h1 : ContinuousAt (fun s : ℂ ↦
        idelicZetaUpper K τ μ₁ f (quasiCharOfSection τ 1 s)) (0 : ℂ) :=
      (differentiable_idelicZetaUpper τ μ₁ f 1).continuous.continuousAt
    have h2 : ContinuousAt (fun s : ℂ ↦
        idelicZetaUpper K τ μ₁ f.fourier (quasiCharOfSection τ 1 (1 - s))) (0 : ℂ) :=
      ((differentiable_idelicZetaUpper τ μ₁ f.fourier 1).continuous.comp
        (continuous_const.sub continuous_id)).continuousAt
    have h3 : ContinuousAt (fun s : ℂ ↦ (μ₁.real Set.univ : ℂ) * (f.fourier 0 / (s - 1))) 0 :=
      continuousAt_const.mul (continuousAt_const.div
        (continuousAt_id.sub continuousAt_const) (by norm_num))
    exact (h1.add h2).add h3
  have hlim0 : Tendsto (fun s : ℂ ↦ s * (idelicZetaUpper K τ μ₁ f (quasiCharOfSection τ 1 s) +
      idelicZetaUpper K τ μ₁ f.fourier (quasiCharOfSection τ 1 (1 - s)) +
      (μ₁.real Set.univ : ℂ) * (f.fourier 0 / (s - 1)))) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have hcont0 : ContinuousAt (fun s : ℂ ↦
        s * (idelicZetaUpper K τ μ₁ f (quasiCharOfSection τ 1 s) +
          idelicZetaUpper K τ μ₁ f.fourier (quasiCharOfSection τ 1 (1 - s)) +
          (μ₁.real Set.univ : ℂ) * (f.fourier 0 / (s - 1)))) (0 : ℂ) :=
      continuousAt_id.mul hcont_reg
    have hlim' : Tendsto (fun s : ℂ ↦ s * (idelicZetaUpper K τ μ₁ f (quasiCharOfSection τ 1 s) +
        idelicZetaUpper K τ μ₁ f.fourier (quasiCharOfSection τ 1 (1 - s)) +
        (μ₁.real Set.univ : ℂ) * (f.fourier 0 / (s - 1)))) (𝓝 (0 : ℂ)) (𝓝 0) := by
      simpa using hcont0.tendsto
    exact hlim'.mono_left nhdsWithin_le_nhds
  simpa [sub_eq_add_neg, neg_mul] using hlim0.sub tendsto_const_nhds

/-- **Theorem 3.2.2.1 (1)(a) — Residue at $c = |\cdot|_K$ ($s = 1$, $\omega = 1$)**:
$$\lim_{s \to 1} (s - 1) \cdot Z(f, |\cdot|_K^s) = +\mu_1(C_K^1)\,\hat{f}(0).$$ -/
theorem globalIdelicZeta_residue_one (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁] (f : AdelicSchwartz K) :
    Tendsto (fun s : ℂ ↦ (s - 1) * globalIdelicZeta K τ μ₁ f (quasiCharOfSection τ 1 s))
      (𝓝[≠] (1 : ℂ)) (𝓝 ((μ₁.real Set.univ : ℂ) * f.fourier 0)) := by
  have hev : (fun s : ℂ ↦ (s - 1) * globalIdelicZeta K τ μ₁ f (quasiCharOfSection τ 1 s))
      =ᶠ[𝓝[≠] (1 : ℂ)]
      fun s : ℂ ↦
        (s - 1) * (idelicZetaUpper K τ μ₁ f (quasiCharOfSection τ 1 s) +
          idelicZetaUpper K τ μ₁ f.fourier (quasiCharOfSection τ 1 (1 - s)) -
          (μ₁.real Set.univ : ℂ) * (f 0 / s)) +
        (μ₁.real Set.univ : ℂ) * f.fourier 0 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [globalIdelicZeta_of_eq_one τ μ₁ f (quasiCharNormOneRestriction_quasiCharOfSection τ 1 s),
      dualQuasiChar_quasiCharOfSection, inv_one, quasiCharParam_quasiCharOfSection]
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    field_simp [hne]
    ring
  rw [tendsto_congr' hev]
  have hcont_reg : ContinuousAt (fun s : ℂ ↦
      idelicZetaUpper K τ μ₁ f (quasiCharOfSection τ 1 s) +
      idelicZetaUpper K τ μ₁ f.fourier (quasiCharOfSection τ 1 (1 - s)) -
      (μ₁.real Set.univ : ℂ) * (f 0 / s)) (1 : ℂ) := by
    have h1 : ContinuousAt (fun s : ℂ ↦
        idelicZetaUpper K τ μ₁ f (quasiCharOfSection τ 1 s)) (1 : ℂ) :=
      (differentiable_idelicZetaUpper τ μ₁ f 1).continuous.continuousAt
    have h2 : ContinuousAt (fun s : ℂ ↦
        idelicZetaUpper K τ μ₁ f.fourier (quasiCharOfSection τ 1 (1 - s))) (1 : ℂ) :=
      ((differentiable_idelicZetaUpper τ μ₁ f.fourier 1).continuous.comp
        (continuous_const.sub continuous_id)).continuousAt
    have h3 : ContinuousAt (fun s : ℂ ↦ (μ₁.real Set.univ : ℂ) * (f 0 / s)) 1 :=
      continuousAt_const.mul (continuousAt_const.div continuousAt_id one_ne_zero)
    exact (h1.add h2).sub h3
  have hlim0 : Tendsto (fun s : ℂ ↦ (s - 1) * (idelicZetaUpper K τ μ₁ f (quasiCharOfSection τ 1 s) +
      idelicZetaUpper K τ μ₁ f.fourier (quasiCharOfSection τ 1 (1 - s)) -
      (μ₁.real Set.univ : ℂ) * (f 0 / s))) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
    have hcont1 : ContinuousAt (fun s : ℂ ↦ (s - 1) *
        (idelicZetaUpper K τ μ₁ f (quasiCharOfSection τ 1 s) +
          idelicZetaUpper K τ μ₁ f.fourier (quasiCharOfSection τ 1 (1 - s)) -
          (μ₁.real Set.univ : ℂ) * (f 0 / s))) (1 : ℂ) :=
      (continuousAt_id.sub continuousAt_const).mul hcont_reg
    have hlim' : Tendsto (fun s : ℂ ↦ (s - 1) *
        (idelicZetaUpper K τ μ₁ f (quasiCharOfSection τ 1 s) +
          idelicZetaUpper K τ μ₁ f.fourier (quasiCharOfSection τ 1 (1 - s)) -
          (μ₁.real Set.univ : ℂ) * (f 0 / s))) (𝓝 (1 : ℂ)) (𝓝 0) := by
      simpa using hcont1.tendsto
    exact hlim'.mono_left nhdsWithin_le_nhds
  simpa using hlim0.add tendsto_const_nhds

end NumberField.IdelicZeta
