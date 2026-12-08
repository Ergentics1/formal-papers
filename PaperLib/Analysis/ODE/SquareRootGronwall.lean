/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import PaperLib.Analysis.ODE.LebesgueGronwall

/-!
# Brézis Square-Root Grönwall Inequalities and Causal Volterra Convolution Calculus

1. **Brézis square-root and combined quadratic-linear Grönwall inequalities**:
   `brezis_gronwall_le`, `brezis_gronwall_ae_le`,
   `le_add_integral_exp_neg_mul_exp_of_sq_le_add_integrals`,
   `le_add_integral_mul_exp_of_sq_le_add_integrals`, `sq_add_dissip_le_of_gronwall`,
   `ae_le_add_setIntegral_mul_exp_of_sq_le_add_setIntegrals`, `sq_add_dissip_le_of_l2_forcing`.
2. **Causal Volterra time-convolution calculus on `[0, T]`**:
   `causalConv`, `causalPrimitive`, causal Young inequalities
   (`norm_causalConv_le_integral_abs_mul`, `integral_norm_causalConv_le`,
   `integral_norm_causalConv_sq_le`), and Hilbert-space `(1 * g)` energy, integration by parts,
   and Poincaré–Volterra bounds (`integral_inner_causalPrimitive_self`,
   `integral_inner_deriv_causalPrimitive`, `integral_norm_sq_causalPrimitive_le`).
3. **Non-vacuity and sharpness witnesses**:
   `brezis_gronwall_equality_witness`, `combined_gronwall_equality_witness`,
   `causalPrimitive_energy_equality_witness`, `brezis_gronwall_counterexample_not_integrable`,
   `brezis_gronwall_counterexample_signed_forcing`.
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Real Set Topology
open scoped InnerProductSpace

/-! ### Section 1: Brézis square-root and combined quadratic-linear Grönwall inequalities -/

section SquareRootGronwall

private lemma integrableOn_mul_of_bdd {k u : ℝ → ℝ} {s : Set ℝ} {M : ℝ}
    (hk : IntegrableOn k s volume) (hu : AEStronglyMeasurable u (volume.restrict s))
    (hM : ∀ᵐ x ∂volume.restrict s, ‖u x‖ ≤ M) :
    IntegrableOn (fun x ↦ k x * u x) s volume := by
  refine (hk.norm.mul_const (max M 0)).mono' (hk.aestronglyMeasurable.mul hu) ?_
  filter_upwards [hM] with x hx
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hx.trans (le_max_left M 0)) (norm_nonneg _)

private lemma integrableOn_mul_continuousOn {k u : ℝ → ℝ} {a b : ℝ}
    (hk : IntegrableOn k (Icc a b) volume) (hu : ContinuousOn u (Icc a b)) :
    IntegrableOn (fun s ↦ k s * u s) (Icc a b) volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  exact integrableOn_mul_of_bdd hk (hu.aestronglyMeasurable measurableSet_Icc)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; exact hM s hs)

private lemma integral_mono_sub_Icc {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : IntegrableOn f (Icc a c) volume) (hf₀ : ∀ s ∈ Icc b c, 0 ≤ f s) :
    (∫ s in a..b, f s) ≤ ∫ s in a..c, f s := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hf.mono_set (Icc_subset_Icc_right hbc)))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hbc).mpr
      (hf.mono_set (Icc_subset_Icc_left hab)))
  linarith [intervalIntegral.integral_nonneg (μ := volume) hbc hf₀]

private lemma integral_sq_sqrt_bound {a t c : ℝ} {φ g : ℝ → ℝ} (hat : a ≤ t) (hc : 0 < c)
    (hg_int : IntervalIntegrable g volume a t)
    (hgφ_int : IntervalIntegrable (fun s ↦ g s * φ s) volume a t)
    (hg₀ : ∀ᵐ s ∂volume.restrict (Icc a t), 0 ≤ g s)
    (hφ₀ : ∀ᵐ s ∂volume.restrict (Icc a t), 0 ≤ φ s)
    (hle : ∀ᵐ s ∂volume.restrict (Icc a t),
      φ s ^ 2 / 2 ≤ c ^ 2 / 2 + ∫ u in a..s, g u * φ u) :
    Real.sqrt (c ^ 2 + 2 * ∫ s in a..t, g s * φ s) ≤ c + ∫ s in a..t, g s := by
  let V : ℝ → ℝ := fun r ↦ c ^ 2 + 2 * ∫ s in a..r, g s * φ s
  have hV_pos : ∀ r ∈ uIcc a t, 0 < V r := fun r hr ↦ by
    rw [uIcc_of_le hat] at hr
    have hnn : 0 ≤ ∫ s in a..r, g s * φ s :=
      intervalIntegral.integral_nonneg_of_ae_restrict hr.1 (by
        filter_upwards [ae_mono (Measure.restrict_mono (Icc_subset_Icc_right hr.2) le_rfl) hg₀,
          ae_mono (Measure.restrict_mono (Icc_subset_Icc_right hr.2) le_rfl) hφ₀] with s h1 h2
        exact mul_nonneg h1 h2)
    have hsq : 0 < c ^ 2 := sq_pos_of_pos hc; dsimp only [V]; linarith
  have hS_ac : AbsolutelyContinuousOnInterval (fun r ↦ Real.sqrt (V r)) a t :=
    (((LipschitzWith.const (c ^ 2)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      ((hgφ_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).const_smul
        (2 : ℝ))).comp_of_contDiffAt fun _ ⟨r, hr, hVr⟩ ↦
      hVr ▸ Real.contDiffAt_sqrt (hV_pos r hr).ne'
  have hd_le :
      ∀ᵐ s ∂volume.restrict (Icc a t), deriv (fun r ↦ Real.sqrt (V r)) s ≤ g s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hgφ_int.ae_hasDerivAt_integral, (ae_restrict_iff' measurableSet_Icc).mp hg₀,
      (ae_restrict_iff' measurableSet_Icc).mp hφ₀, (ae_restrict_iff' measurableSet_Icc).mp hle]
      with s hsI hgs hφs hsle hst
    have hV_p := hV_pos s (uIcc_of_le hat ▸ hst)
    have hS_deriv : HasDerivAt (fun r ↦ Real.sqrt (V r))
        ((2 * Real.sqrt (V s))⁻¹ * (2 * (g s * φ s))) s :=
      ((Real.hasDerivAt_sqrt hV_p.ne').comp s
        (((hsI (uIcc_of_le hat ▸ hst) a left_mem_uIcc).const_mul (2 : ℝ)).const_add
          (c ^ 2))).congr_deriv (by ring)
    rw [hS_deriv.deriv]
    have hsqrt_pos : 0 < Real.sqrt (V s) := Real.sqrt_pos.mpr hV_p
    have hφ_le : φ s ≤ Real.sqrt (V s) := by
      rw [← Real.sqrt_sq (hφs hst)]
      exact Real.sqrt_le_sqrt (by dsimp only [V]; linarith [hsle hst])
    rw [show (2 * Real.sqrt (V s))⁻¹ * (2 * (g s * φ s)) = g s * (φ s / Real.sqrt (V s)) by
      field_simp [hsqrt_pos.ne']]
    nlinarith [hgs hst, (div_le_one hsqrt_pos).mpr hφ_le]
  have hint_le : Real.sqrt (V t) - Real.sqrt (V a) ≤ ∫ s in a..t, g s := by
    rw [← hS_ac.integral_deriv_eq_sub]
    exact intervalIntegral.integral_mono_ae_restrict hat hS_ac.intervalIntegrable_deriv hg_int hd_le
  have hVa : Real.sqrt (V a) = c := by simp [V, Real.sqrt_sq hc.le]
  linarith

private lemma exp_neg_half_mul_sq_le_brezis {φ w g : ℝ → ℝ} {a b c r : ℝ} (hab : a ≤ b)
    (hr : r ∈ Icc a b) (hw_i : IntervalIntegrable w volume a b)
    (hw₀ : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ w s)
    (hwφ_i : IntervalIntegrable (fun s ↦ w s * (φ s ^ 2 / 2)) volume a b)
    (hgφ_i : IntervalIntegrable (fun s ↦ g s * φ s) volume a b)
    (hgtψ_i : IntervalIntegrable
      (fun s ↦ Real.exp (-∫ u in a..s, w u) * (g s * φ s)) volume a r)
    (hle_ae : ∀ᵐ s ∂volume.restrict (Icc a b),
      φ s ^ 2 / 2 ≤
        c ^ 2 / 2 + (∫ u in a..s, w u * (φ u ^ 2 / 2)) + ∫ u in a..s, g u * φ u)
    (hle_r :
      φ r ^ 2 / 2 ≤
        c ^ 2 / 2 + (∫ u in a..r, w u * (φ u ^ 2 / 2)) + ∫ u in a..r, g u * φ u) :
    (Real.exp (-(1 / 2) * ∫ u in a..r, w u) * φ r) ^ 2 / 2 ≤
      c ^ 2 / 2 + ∫ s in a..r,
        (Real.exp (-(1 / 2) * ∫ u in a..s, w u) * g s) *
          (Real.exp (-(1 / 2) * ∫ u in a..s, w u) * φ s) := by
  let W : ℝ → ℝ := fun u ↦ ∫ v in a..u, w v
  let H : ℝ → ℝ := fun u ↦
    c ^ 2 / 2 + (∫ s in a..u, w s * (φ s ^ 2 / 2)) + ∫ s in a..u, g s * φ s
  let F : ℝ → ℝ := fun u ↦ Real.exp (-W u) * H u
  have hF_ac : AbsolutelyContinuousOnInterval F a r :=
    (((hw_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).neg.comp_of_contDiffAt
      fun _ _ ↦ Real.contDiff_exp.contDiffAt).mul
      ((((LipschitzWith.const (c ^ 2 / 2)).lipschitzOnWith.absolutelyContinuousOnInterval).add
        (hwφ_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).add
        (hgφ_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc))).mono
      (by rw [uIcc_of_le hr.1, uIcc_of_le hab]; exact Icc_subset_Icc_right hr.2)
  have hd_le :
      ∀ᵐ s ∂volume.restrict (Icc a r), deriv F s ≤ Real.exp (-W s) * (g s * φ s) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hw_i.ae_hasDerivAt_integral, hwφ_i.ae_hasDerivAt_integral,
      hgφ_i.ae_hasDerivAt_integral, (ae_restrict_iff' measurableSet_Icc).mp hw₀,
      (ae_restrict_iff' measurableSet_Icc).mp hle_ae] with s hsW hswφ hsgφ hws hsle hsr
    have hsb : s ∈ Icc a b := ⟨hsr.1, hsr.2.trans hr.2⟩
    have hdF : HasDerivAt F
        (Real.exp (-W s) * (w s * (φ s ^ 2 / 2 - H s) + g s * φ s)) s :=
      ((((hsW (uIcc_of_le hab ▸ hsb) a left_mem_uIcc).neg.exp).mul
        (((hswφ (uIcc_of_le hab ▸ hsb) a left_mem_uIcc).const_add (c ^ 2 / 2)).add
          (hsgφ (uIcc_of_le hab ▸ hsb) a left_mem_uIcc)))).congr_deriv
        (by dsimp only [W, H, Pi.neg_apply, Pi.add_apply]; ring)
    rw [hdF.deriv]
    have h1 : Real.exp (-W s) * (w s * (φ s ^ 2 / 2 - H s)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
        (mul_nonpos_of_nonneg_of_nonpos (hws hsb) (sub_nonpos.mpr (hsle hsb)))
    linarith
  have hint_le : F r - F a ≤ ∫ s in a..r, Real.exp (-W s) * (g s * φ s) := by
    rw [← hF_ac.integral_deriv_eq_sub]
    exact intervalIntegral.integral_mono_ae_restrict hr.1
      hF_ac.intervalIntegrable_deriv hgtψ_i hd_le
  have hcongr : (∫ s in a..r, Real.exp (-W s) * (g s * φ s)) =
      ∫ s in a..r,
        (Real.exp (-(1 / 2) * W s) * g s) * (Real.exp (-(1 / 2) * W s) * φ s) :=
    intervalIntegral.integral_congr fun s _ ↦ by
      rw [show Real.exp (-W s) = Real.exp (-(1 / 2) * W s) * Real.exp (-(1 / 2) * W s) by
        rw [← Real.exp_add]; congr 1; ring]; ring
  have hFa : F a = c ^ 2 / 2 := by simp [F, W, H]
  have hFr : Real.exp (-W r) * (φ r ^ 2 / 2) ≤ F r :=
    mul_le_mul_of_nonneg_left hle_r (Real.exp_nonneg _)
  have hlhs : (Real.exp (-(1 / 2) * W r) * φ r) ^ 2 / 2 = Real.exp (-W r) * (φ r ^ 2 / 2) := by
    rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-(1 / 2 : ℝ) * W r) = -W r by
      push_cast; ring]; ring
  change (Real.exp (-(1 / 2) * W r) * φ r) ^ 2 / 2 ≤
    c ^ 2 / 2 + ∫ s in a..r,
      (Real.exp (-(1 / 2) * W s) * g s) * (Real.exp (-(1 / 2) * W s) * φ s)
  linarith

/-- **Brézis square-root integral Grönwall inequality (continuous form).**
If `φ` is continuous and nonnegative on `[a, b]`, `0 ≤ c`, `g ∈ L¹([a, b])` is a.e.
nonnegative, and `φ t ^ 2 / 2 ≤ c ^ 2 / 2 + ∫ s in a..t, g s * φ s` on `[a, b]`, then
`φ t ≤ c + ∫ s in a..t, g s` for all `t ∈ [a, b]`. -/
theorem brezis_gronwall_le {φ g : ℝ → ℝ} {a b c : ℝ}
    (hφ : ContinuousOn φ (Icc a b)) (hφ₀ : ∀ t ∈ Icc a b, 0 ≤ φ t)
    (hc : 0 ≤ c) (hg : IntegrableOn g (Icc a b) volume)
    (hg₀ : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ g s)
    (hle : ∀ t ∈ Icc a b, φ t ^ 2 / 2 ≤ c ^ 2 / 2 + ∫ s in a..t, g s * φ s) :
    ∀ t ∈ Icc a b, φ t ≤ c + ∫ s in a..t, g s := by
  intro t ht
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hsqrt := integral_sq_sqrt_bound ht.1 (by linarith : 0 < c + ε)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hg.mono_set hsub))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((integrableOn_mul_continuousOn hg hφ).mono_set hsub))
    (ae_mono (Measure.restrict_mono hsub le_rfl) hg₀)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; exact hφ₀ s (hsub hs))
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; nlinarith [hle s (hsub hs)])
  have hφ_le : φ t ≤ Real.sqrt ((c + ε) ^ 2 + 2 * ∫ s in a..t, g s * φ s) := by
    rw [← Real.sqrt_sq (hφ₀ t ht)]; exact Real.sqrt_le_sqrt (by nlinarith [hle t ht])
  linarith [hφ_le.trans hsqrt]

/-- **Brézis square-root integral Grönwall inequality (almost-everywhere form).**
If `0 ≤ᵐ φ ≤ M` on `(a, b)` with `φ` strongly measurable, `0 ≤ c`, `g ∈ L¹(a, b)` is
a.e. nonnegative, and `φ t ^ 2 / 2 ≤ c ^ 2 / 2 + ∫ s in Ioo a t, g s * φ s` a.e. on
`(a, b)`, then `φ t ≤ c + ∫ s in Ioo a t, g s` a.e. on `(a, b)`. -/
theorem brezis_gronwall_ae_le {φ g : ℝ → ℝ} {a b c : ℝ}
    (hφ_meas : AEStronglyMeasurable φ (volume.restrict (Ioo a b)))
    (hφ₀ : 0 ≤ᵐ[volume.restrict (Ioo a b)] φ)
    (hφ_bdd : ∃ M, ∀ᵐ t ∂volume.restrict (Ioo a b), φ t ≤ M)
    (hc : 0 ≤ c) (hg : IntegrableOn g (Ioo a b) volume)
    (hg₀ : 0 ≤ᵐ[volume.restrict (Ioo a b)] g)
    (hle : ∀ᵐ t ∂volume.restrict (Ioo a b),
      φ t ^ 2 / 2 ≤ c ^ 2 / 2 + ∫ s in Ioo a t, g s * φ s) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), φ t ≤ c + ∫ s in Ioo a t, g s := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba]
  obtain ⟨M, hM⟩ := hφ_bdd
  have hgφ : IntegrableOn (fun s ↦ g s * φ s) (Ioo a b) volume :=
    integrableOn_mul_of_bdd hg hφ_meas
      (by filter_upwards [hφ₀, hM] with s h0 hsM; rwa [Real.norm_of_nonneg h0])
  have hfor_eps : ∀ ε > 0, ∀ᵐ t ∂volume.restrict (Ioo a b),
      φ t ≤ (c + ε) + ∫ s in Ioo a t, g s := fun ε hε ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hφ₀, hle] with t ht hφt hlet
    have hsub : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2.le
    have hres : volume.restrict (Icc a t) = volume.restrict (Ioo a t) :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
    have hsqrt := integral_sq_sqrt_bound ht.1.le (by linarith : 0 < c + ε)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mpr (hg.mono_set hsub))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mpr (hgφ.mono_set hsub))
      (by rw [hres]; exact ae_mono (Measure.restrict_mono hsub le_rfl) hg₀)
      (by rw [hres]; exact ae_mono (Measure.restrict_mono hsub le_rfl) hφ₀)
      (by rw [hres]
          filter_upwards [ae_restrict_mem measurableSet_Ioo,
            ae_mono (Measure.restrict_mono hsub le_rfl) hle] with s hs hles
          rw [intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]; nlinarith)
    rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo] at hsqrt
    have hφ_le : φ t ≤ Real.sqrt ((c + ε) ^ 2 + 2 * ∫ s in Ioo a t, g s * φ s) := by
      rw [← Real.sqrt_sq hφt]; exact Real.sqrt_le_sqrt (by nlinarith)
    exact hφ_le.trans hsqrt
  filter_upwards [ae_all_iff.mpr fun n : ℕ ↦
      hfor_eps ((n : ℝ) + 1)⁻¹ (by positivity)] with t ht
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  rw [one_div] at hn; linarith [ht n]

/-- **Combined quadratic and linear $L^1$-forcing Grönwall inequality (sharp integrating-factor
form).** If `φ` is continuous and nonnegative on `[a, b]`, `0 ≤ c`, `w, g ∈ L¹([a, b])` are
a.e. nonnegative, and
`φ t ^ 2 / 2 ≤ c ^ 2 / 2 + (∫ s in a..t, w s * (φ s ^ 2 / 2)) + ∫ s in a..t, g s * φ s`,
then `φ t ≤ (c + ∫ s in a..t, g s * exp (-(1 / 2) * ∫ u in a..s, w u)) *`
`exp ((1 / 2) * ∫ s in a..t, w s)`. -/
theorem le_add_integral_exp_neg_mul_exp_of_sq_le_add_integrals {φ w g : ℝ → ℝ} {a b c : ℝ}
    (hφ : ContinuousOn φ (Icc a b)) (hφ₀ : ∀ t ∈ Icc a b, 0 ≤ φ t) (hc : 0 ≤ c)
    (hw : IntegrableOn w (Icc a b) volume)
    (hw₀ : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ w s)
    (hg : IntegrableOn g (Icc a b) volume)
    (hg₀ : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ g s)
    (hle : ∀ t ∈ Icc a b,
      φ t ^ 2 / 2 ≤
        c ^ 2 / 2 + (∫ s in a..t, w s * (φ s ^ 2 / 2)) + ∫ s in a..t, g s * φ s) :
    ∀ t ∈ Icc a b,
      φ t ≤ (c + ∫ s in a..t, g s * Real.exp (-(1 / 2) * ∫ u in a..s, w u)) *
        Real.exp ((1 / 2) * ∫ s in a..t, w s) := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  let W : ℝ → ℝ := fun r ↦ ∫ u in a..r, w u
  have hW_cont : ContinuousOn W (Icc a b) :=
    uIcc_of_le hab ▸ intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hab ▸ hw)
  let E : ℝ → ℝ := fun r ↦ Real.exp (-(1 / 2) * W r)
  have hE_cont : ContinuousOn E (Icc a b) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hW_cont)
  have hgφ_int : IntegrableOn (fun s ↦ g s * φ s) (Icc a b) volume :=
    integrableOn_mul_continuousOn hg hφ
  have hEgφ_int : IntegrableOn (fun s ↦ Real.exp (-W s) * (g s * φ s)) (Icc a b) volume :=
    (integrableOn_mul_continuousOn hgφ_int
      (Real.continuous_exp.comp_continuousOn hW_cont.neg)).congr_fun
      (fun _ _ ↦ mul_comm _ _) measurableSet_Icc
  have hψ_ineq : ∀ r ∈ Icc a b,
      (E r * φ r) ^ 2 / 2 ≤ c ^ 2 / 2 + ∫ s in a..r, (E s * g s) * (E s * φ s) := fun r hr ↦
    exp_neg_half_mul_sq_le_brezis hab hr
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hw) hw₀
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (integrableOn_mul_continuousOn hw ((hφ.pow 2).div_const 2)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hgφ_int)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hEgφ_int.mono_set (Icc_subset_Icc_right hr.2)))
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; exact hle s hs) (hle r hr)
  have hbrezis := brezis_gronwall_le (hE_cont.mul hφ)
    (fun r hr ↦ mul_nonneg (Real.exp_nonneg _) (hφ₀ r hr)) hc
    ((integrableOn_mul_continuousOn hg hE_cont).congr_fun
      (fun _ _ ↦ mul_comm _ _) measurableSet_Icc)
    (by filter_upwards [hg₀] with s hs; exact mul_nonneg (Real.exp_nonneg _) hs) hψ_ineq t ht
  rw [show φ t = (E t * φ t) * Real.exp ((1 / 2) * W t) by
    dsimp only [E]; rw [mul_comm (Real.exp _) (φ t), mul_assoc, ← Real.exp_add]; simp]
  rw [intervalIntegral.integral_congr
    (g := fun s ↦ g s * E s) fun _ _ ↦ mul_comm _ _] at hbrezis
  exact mul_le_mul_of_nonneg_right hbrezis (Real.exp_nonneg _)

/-- **Combined quadratic and linear $L^1$-forcing Grönwall inequality (simplified form).**
Under the hypotheses of `le_add_integral_exp_neg_mul_exp_of_sq_le_add_integrals`,
`φ t ≤ (c + ∫ s in a..t, g s) * Real.exp ((1 / 2) * ∫ s in a..t, w s)` on `[a, b]`. -/
theorem le_add_integral_mul_exp_of_sq_le_add_integrals {φ w g : ℝ → ℝ} {a b c : ℝ}
    (hφ : ContinuousOn φ (Icc a b)) (hφ₀ : ∀ t ∈ Icc a b, 0 ≤ φ t) (hc : 0 ≤ c)
    (hw : IntegrableOn w (Icc a b) volume)
    (hw₀ : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ w s)
    (hg : IntegrableOn g (Icc a b) volume)
    (hg₀ : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ g s)
    (hle : ∀ t ∈ Icc a b,
      φ t ^ 2 / 2 ≤
        c ^ 2 / 2 + (∫ s in a..t, w s * (φ s ^ 2 / 2)) + ∫ s in a..t, g s * φ s) :
    ∀ t ∈ Icc a b,
      φ t ≤ (c + ∫ s in a..t, g s) * Real.exp ((1 / 2) * ∫ s in a..t, w s) := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hsharp := le_add_integral_exp_neg_mul_exp_of_sq_le_add_integrals
    hφ hφ₀ hc hw hw₀ hg hg₀ hle t ht
  have hE_cont : ContinuousOn (fun s ↦ Real.exp (-(1 / 2) * ∫ u in a..s, w u)) (Icc a b) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (uIcc_of_le hab ▸ intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hab ▸ hw)))
  have hint_le :
      (∫ s in a..t, g s * Real.exp (-(1 / 2) * ∫ u in a..s, w u)) ≤ ∫ s in a..t, g s := by
    refine intervalIntegral.integral_mono_ae_restrict ht.1
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((integrableOn_mul_continuousOn hg hE_cont).mono_set hsub))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hg.mono_set hsub)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_mono (Measure.restrict_mono hsub le_rfl) hg₀] with s hs hgs
    have hWs_nn : 0 ≤ ∫ u in a..s, w u := intervalIntegral.integral_nonneg_of_ae_restrict hs.1
      (ae_mono (Measure.restrict_mono (Icc_subset_Icc_right (hs.2.trans ht.2)) le_rfl) hw₀)
    nlinarith [Real.exp_le_one_iff.mpr (by linarith : -(1 / 2) * ∫ u in a..s, w u ≤ 0)]
  exact hsharp.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))

/-- **Combined quadratic-linear Grönwall inequality with dissipation tracking.**
If `φ` is continuous and nonnegative on `[a, b]`, `D t ≥ 0`, `0 ≤ c`, `w, g ∈ L¹([a, b])`
are a.e. nonnegative, and
`φ t ^ 2 / 2 + D t ≤ c ^ 2 / 2 + (∫ s in a..t, w s * (φ s ^ 2 / 2)) +`
`∫ s in a..t, g s * φ s` holds on `[a, b]`, then with
`B t := (c + ∫ s in a..t, g s) * Real.exp ((1 / 2) * ∫ s in a..t, w s)`, both
`φ t ≤ B t` and `φ t ^ 2 / 2 + D t ≤ B t ^ 2 / 2` hold on `[a, b]`. -/
theorem sq_add_dissip_le_of_gronwall {φ D w g : ℝ → ℝ} {a b c : ℝ}
    (hφ : ContinuousOn φ (Icc a b)) (hφ₀ : ∀ t ∈ Icc a b, 0 ≤ φ t)
    (hD₀ : ∀ t ∈ Icc a b, 0 ≤ D t) (hc : 0 ≤ c)
    (hw : IntegrableOn w (Icc a b) volume)
    (hw₀ : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ w s)
    (hg : IntegrableOn g (Icc a b) volume)
    (hg₀ : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ g s)
    (hle : ∀ t ∈ Icc a b,
      φ t ^ 2 / 2 + D t ≤
        c ^ 2 / 2 + (∫ s in a..t, w s * (φ s ^ 2 / 2)) + ∫ s in a..t, g s * φ s) :
    ∀ t ∈ Icc a b,
      φ t ≤ (c + ∫ s in a..t, g s) * Real.exp ((1 / 2) * ∫ s in a..t, w s) ∧
      φ t ^ 2 / 2 + D t ≤
        ((c + ∫ s in a..t, g s) * Real.exp ((1 / 2) * ∫ s in a..t, w s)) ^ 2 / 2 := by
  have hφ_bound := le_add_integral_mul_exp_of_sq_le_add_integrals hφ hφ₀ hc hw hw₀ hg hg₀
    (fun t ht ↦ by linarith [hle t ht, hD₀ t ht])
  intro t ht
  refine ⟨hφ_bound t ht, ?_⟩
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  let B : ℝ → ℝ :=
    fun r ↦ (c + ∫ u in a..r, g u) * Real.exp ((1 / 2) * ∫ u in a..r, w u)
  have hw_i := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hw.mono_set hsub)
  have hg_i := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hg.mono_set hsub)
  have hB_ac : AbsolutelyContinuousOnInterval B a t :=
    (((LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hg_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).mul
      (((hw_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).const_smul
        (1 / 2 : ℝ)).comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt)
  have hBsq_ac : AbsolutelyContinuousOnInterval (fun r ↦ B r ^ 2 / 2) a t :=
    ((hB_ac.mul hB_ac).const_smul (1 / 2 : ℝ)).congr fun r _ ↦ by
      dsimp only [Pi.mul_apply, smul_eq_mul]; ring
  have hwφ_i : IntervalIntegrable (fun s ↦ w s * (φ s ^ 2 / 2)) volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((integrableOn_mul_continuousOn hw ((hφ.pow 2).div_const 2)).mono_set hsub)
  have hgφ_i : IntervalIntegrable (fun s ↦ g s * φ s) volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((integrableOn_mul_continuousOn hg hφ).mono_set hsub)
  have hderiv_ge : ∀ᵐ s ∂volume.restrict (Icc a t),
      w s * (φ s ^ 2 / 2) + g s * φ s ≤ deriv (fun r ↦ B r ^ 2 / 2) s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hw_i.ae_hasDerivAt_integral, hg_i.ae_hasDerivAt_integral,
      (ae_restrict_iff' measurableSet_Icc).mp (ae_mono (Measure.restrict_mono hsub le_rfl) hw₀),
      (ae_restrict_iff' measurableSet_Icc).mp (ae_mono (Measure.restrict_mono hsub le_rfl) hg₀)]
      with s hsW hsG hws hgs hst
    have hsb : s ∈ Icc a b := hsub hst
    have hdB : HasDerivAt B
        (g s * Real.exp ((1 / 2) * ∫ u in a..s, w u) + (1 / 2) * w s * B s) s :=
      (((hsG (uIcc_of_le ht.1 ▸ hst) a left_mem_uIcc).const_add c).mul
        ((hsW (uIcc_of_le ht.1 ▸ hst) a left_mem_uIcc).const_mul (1 / 2 : ℝ)).exp).congr_deriv
        (by dsimp only [B]; ring)
    have hdBsq : HasDerivAt (fun r ↦ B r ^ 2 / 2)
        (B s * (g s * Real.exp ((1 / 2) * ∫ u in a..s, w u)) + w s * (B s ^ 2 / 2)) s := by
      have h : HasDerivAt (fun r ↦ B r ^ 2 / 2)
          ((2 : ℕ) * B s ^ (2 - 1) *
            (g s * Real.exp ((1 / 2) * ∫ u in a..s, w u) + (1 / 2) * w s * B s) / 2) s :=
        (hdB.pow 2).div_const 2
      exact h.congr_deriv (by push_cast; ring)
    rw [hdBsq.deriv]
    have hφB := hφ_bound s hsb
    have hW_nn : 0 ≤ ∫ u in a..s, w u := intervalIntegral.integral_nonneg_of_ae_restrict hst.1
      (ae_mono (Measure.restrict_mono (Icc_subset_Icc_right (hst.2.trans ht.2)) le_rfl) hw₀)
    have h1 : w s * (φ s ^ 2 / 2) ≤ w s * (B s ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [hφ₀ s hsb]) (hws hst)
    have h2 : g s * φ s ≤ B s * (g s * Real.exp ((1 / 2) * ∫ u in a..s, w u)) := by
      have h2a := mul_le_mul_of_nonneg_left hφB (hgs hst)
      have h2b := le_mul_of_one_le_right (mul_nonneg (hgs hst) ((hφ₀ s hsb).trans hφB))
        (Real.one_le_exp (by linarith : (0 : ℝ) ≤ (1 / 2) * ∫ u in a..s, w u))
      linarith
    linarith
  have hint_le : (∫ s in a..t, w s * (φ s ^ 2 / 2)) + ∫ s in a..t, g s * φ s ≤
      B t ^ 2 / 2 - c ^ 2 / 2 := by
    have hBa : B a = c := by simp [B]
    rw [← hBa, ← intervalIntegral.integral_add hwφ_i hgφ_i, ← hBsq_ac.integral_deriv_eq_sub]
    exact intervalIntegral.integral_mono_ae_restrict ht.1 (hwφ_i.add hgφ_i)
      hBsq_ac.intervalIntegrable_deriv hderiv_ge
  change φ t ^ 2 / 2 + D t ≤ B t ^ 2 / 2; linarith [hle t ht]

/-- **Combined quadratic and linear $L^1$-forcing Grönwall inequality (a.e. form).**
If `φ` is strongly measurable with `0 ≤ᵐ φ ≤ M` on `(a, b)`, `0 ≤ c`, `w, g ∈ L¹(a, b)`
are a.e. nonnegative, and
`φ t ^ 2 / 2 ≤ c ^ 2 / 2 + (∫ s in Ioo a t, w s * (φ s ^ 2 / 2)) +`
`∫ s in Ioo a t, g s * φ s` holds a.e. on `(a, b)`, then
`φ t ≤ (c + ∫ s in Ioo a t, g s) * exp ((1 / 2) * ∫ s in Ioo a t, w s)` a.e. on `(a, b)`. -/
theorem ae_le_add_setIntegral_mul_exp_of_sq_le_add_setIntegrals {φ w g : ℝ → ℝ} {a b c : ℝ}
    (hφ_meas : AEStronglyMeasurable φ (volume.restrict (Ioo a b)))
    (hφ₀ : 0 ≤ᵐ[volume.restrict (Ioo a b)] φ)
    (hφ_bdd : ∃ M, ∀ᵐ t ∂volume.restrict (Ioo a b), φ t ≤ M) (hc : 0 ≤ c)
    (hw : IntegrableOn w (Ioo a b) volume) (hw₀ : 0 ≤ᵐ[volume.restrict (Ioo a b)] w)
    (hg : IntegrableOn g (Ioo a b) volume) (hg₀ : 0 ≤ᵐ[volume.restrict (Ioo a b)] g)
    (hle : ∀ᵐ t ∂volume.restrict (Ioo a b),
      φ t ^ 2 / 2 ≤
        c ^ 2 / 2 + (∫ s in Ioo a t, w s * (φ s ^ 2 / 2)) + ∫ s in Ioo a t, g s * φ s) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      φ t ≤ (c + ∫ s in Ioo a t, g s) * Real.exp ((1 / 2) * ∫ s in Ioo a t, w s) := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba]
  obtain ⟨M, hM⟩ := hφ_bdd
  have hw_i := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hw
  let E : ℝ → ℝ := fun r ↦ Real.exp (-(1 / 2) * ∫ u in a..r, w u)
  have hE_cont : ContinuousOn E (Icc a b) := Real.continuous_exp.comp_continuousOn
    (continuousOn_const.mul (uIcc_of_le hab.le ▸
      (hw_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn'))
  have hE_le1 : ∀ r ∈ Icc a b, E r ≤ 1 := fun r hr ↦ Real.exp_le_one_iff.mpr <| by
    have hnn : 0 ≤ ∫ u in a..r, w u := by
      rw [intervalIntegral.integral_of_le hr.1, integral_Ioc_eq_integral_Ioo]
      exact integral_nonneg_of_ae
        (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hr.2) le_rfl) hw₀)
    linarith
  have hE_meas : AEStronglyMeasurable E (volume.restrict (Ioo a b)) :=
    (hE_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hwφ_int : IntegrableOn (fun s ↦ w s * (φ s ^ 2 / 2)) (Ioo a b) volume :=
    integrableOn_mul_of_bdd (M := (max M 0) ^ 2 / 2) hw
      ((hφ_meas.pow 2).mul aestronglyMeasurable_const) (by
        filter_upwards [hφ₀, hM] with s h0 hleM
        have h0' : 0 ≤ φ s := h0
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) zero_le_two)]
        nlinarith [le_max_left M 0])
  have hgφ_int : IntegrableOn (fun s ↦ g s * φ s) (Ioo a b) volume :=
    integrableOn_mul_of_bdd hg hφ_meas
      (by filter_upwards [hφ₀, hM] with s h0 hleM; rwa [Real.norm_of_nonneg h0])
  have hgt_int : IntegrableOn (fun s ↦ E s * g s) (Ioo a b) volume :=
    (integrableOn_mul_of_bdd (M := 1) hg hE_meas (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hE_le1 s (Ioo_subset_Icc_self hs)
      )).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioo
  have hE2gφ_int : IntegrableOn (fun s ↦ Real.exp (-∫ u in a..s, w u) * (g s * φ s))
      (Ioo a b) volume := by
    refine (integrableOn_mul_of_bdd (M := 1) hgφ_int ((hE_meas.mul hE_meas).congr
      (ae_of_all _ fun s ↦ by
        change E s * E s = _; dsimp only [E]; rw [← Real.exp_add]; congr 1; ring)) ?_).congr_fun
      (fun _ _ ↦ mul_comm _ _) measurableSet_Ioo
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), show Real.exp (-∫ u in a..s, w u) = E s * E s by
      dsimp only [E]; rw [← Real.exp_add]; congr 1; ring]
    nlinarith [hE_le1 s (Ioo_subset_Icc_self hs), Real.exp_nonneg (-(1 / 2) * ∫ u in a..s, w u)]
  have hres : volume.restrict (Icc a b) = volume.restrict (Ioo a b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  have hle_iv : ∀ᵐ s ∂volume.restrict (Icc a b),
      φ s ^ 2 / 2 ≤
        c ^ 2 / 2 + (∫ u in a..s, w u * (φ u ^ 2 / 2)) + ∫ u in a..s, g u * φ u := by
    rw [hres]; filter_upwards [ae_restrict_mem measurableSet_Ioo, hle] with s hs hsle
    rwa [intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]
  have hbrezis := brezis_gronwall_ae_le (φ := fun r ↦ E r * φ r) (hE_meas.mul hφ_meas)
    (by filter_upwards [hφ₀] with r hr; exact mul_nonneg (Real.exp_nonneg _) hr)
    ⟨max M 0, by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hφ₀, hM] with r hr h0 hleM
      have h1 : E r * φ r ≤ 1 * max M 0 := mul_le_mul (hE_le1 r (Ioo_subset_Icc_self hr))
        (hleM.trans (le_max_left M 0)) h0 zero_le_one
      linarith⟩
    hc hgt_int (by filter_upwards [hg₀] with s hs; exact mul_nonneg (Real.exp_nonneg _) hs)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo, hle] with r hr hler
        have hstep := exp_neg_half_mul_sq_le_brezis hab.le (Ioo_subset_Icc_self hr) hw_i
          (by rwa [hres]) ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hwφ_int)
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hgφ_int)
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1.le).mpr
            (hE2gφ_int.mono_set (Ioo_subset_Ioo_right hr.2.le))) hle_iv
          (by rwa [intervalIntegral.integral_of_le hr.1.le, integral_Ioc_eq_integral_Ioo,
            intervalIntegral.integral_of_le hr.1.le, integral_Ioc_eq_integral_Ioo])
        exact hstep.trans_eq (by
          rw [intervalIntegral.integral_of_le hr.1.le, integral_Ioc_eq_integral_Ioo]))
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hbrezis] with t ht hbt
  have hsub : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2.le
  have hgt_le : (∫ s in Ioo a t, E s * g s) ≤ ∫ s in Ioo a t, g s :=
    integral_mono_ae (hgt_int.mono_set hsub) (hg.mono_set hsub) <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_mono (Measure.restrict_mono hsub le_rfl) hg₀] with s hs hgs
      have hgs' : 0 ≤ g s := hgs; nlinarith [hE_le1 s ⟨hs.1.le, hs.2.le.trans ht.2.le⟩]
  rw [show φ t = (E t * φ t) * Real.exp ((1 / 2) * ∫ u in Ioo a t, w u) by
    dsimp only [E]; rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
      mul_comm (Real.exp _) (φ t), mul_assoc, ← Real.exp_add]; simp]
  exact mul_le_mul_of_nonneg_right (hbt.trans (by linarith)) (Real.exp_nonneg _)

/-- **$L^2$-forcing quadratic Grönwall inequality with dissipation via Young's inequality.**
If `φ` is continuous and nonnegative on `[a, b]`, `D t ≥ 0`, `0 < α`, `w, f² ∈ L¹([a, b])`
with `0 ≤ w` a.e., `f` strongly measurable on `[a, b]`, and
`φ t ^ 2 / 2 + D t ≤ c ^ 2 / 2 + (∫ s in a..t, w s * (φ s ^ 2 / 2)) +`
`∫ s in a..t, f s * φ s` on `[a, b]`, then for all `t ∈ [a, b]`,
`φ t ^ 2 / 2 + D t ≤ (c ^ 2 / 2 + (1 / (2 * α)) * ∫ s in a..t, f s ^ 2) *`
`exp (∫ s in a..t, (w s + α))`. -/
theorem sq_add_dissip_le_of_l2_forcing {φ D w f : ℝ → ℝ} {a b c α : ℝ}
    (hφ : ContinuousOn φ (Icc a b)) (hφ₀ : ∀ t ∈ Icc a b, 0 ≤ φ t)
    (hD₀ : ∀ t ∈ Icc a b, 0 ≤ D t) (hα : 0 < α)
    (hw : IntegrableOn w (Icc a b) volume)
    (hw₀ : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ w s)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc a b)))
    (hf2 : IntegrableOn (fun s ↦ f s ^ 2) (Icc a b) volume)
    (hle : ∀ t ∈ Icc a b,
      φ t ^ 2 / 2 + D t ≤
        c ^ 2 / 2 + (∫ s in a..t, w s * (φ s ^ 2 / 2)) + ∫ s in a..t, f s * φ s) :
    ∀ t ∈ Icc a b,
      φ t ^ 2 / 2 + D t ≤
        (c ^ 2 / 2 + (1 / (2 * α)) * ∫ s in a..t, f s ^ 2) *
          Real.exp (∫ s in a..t, (w s + α)) := by
  intro t ht
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hf_int : IntegrableOn f (Icc a b) volume :=
    (hf2.add (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (1 : ℝ)))).mono'
      hf_meas <| by
        filter_upwards with s; rw [Real.norm_eq_abs]; change |f s| ≤ f s ^ 2 + 1
        nlinarith [sq_nonneg (|f s| - 1), sq_abs (f s)]
  have hφ_int_bound : ∀ r ∈ Icc a t,
      φ r ^ 2 / 2 + D r ≤ (c ^ 2 / 2 + (1 / (2 * α)) * ∫ s in a..t, f s ^ 2) +
        ∫ s in a..r, (w s + α) * (φ s ^ 2 / 2) := fun r hr ↦ by
    have hsub_rb : Icc a r ⊆ Icc a b := (Icc_subset_Icc_right hr.2).trans hsub
    have hfφ_int := (integrableOn_mul_continuousOn hf_int hφ).mono_set hsub_rb
    have hf2_i := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
      ((hf2.mono_set hsub_rb).const_mul (1 / (2 * α)))
    have hαφ_i : IntervalIntegrable (fun s ↦ α * (φ s ^ 2 / 2)) volume a r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (((((hφ.pow 2).div_const 2).integrableOn_Icc (μ := volume)).mono_set
          hsub_rb).const_mul α)
    have hyoung : (∫ s in a..r, f s * φ s) ≤
        (1 / (2 * α)) * (∫ s in a..r, f s ^ 2) + ∫ s in a..r, α * (φ s ^ 2 / 2) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hf2_i hαφ_i]
      refine intervalIntegral.integral_mono_on hr.1
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr hfφ_int) (hf2_i.add hαφ_i)
        fun s _ ↦ ?_
      have : f s * φ s ≤ (f s ^ 2 + α ^ 2 * φ s ^ 2) / (2 * α) :=
        (le_div_iff₀ (by linarith)).mpr (by nlinarith [sq_nonneg (f s - α * φ s)])
      have hrew : (f s ^ 2 + α ^ 2 * φ s ^ 2) / (2 * α) =
          1 / (2 * α) * f s ^ 2 + α * (φ s ^ 2 / 2) := by field_simp [hα.ne']
      linarith
    have hf2_mono := integral_mono_sub_Icc hr.1 hr.2 (hf2.mono_set hsub) (fun _ _ ↦ sq_nonneg _)
    have hwφ_i : IntervalIntegrable (fun s ↦ w s * (φ s ^ 2 / 2)) volume a r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        ((integrableOn_mul_continuousOn hw ((hφ.pow 2).div_const 2)).mono_set hsub_rb)
    have hsum_eq : (∫ s in a..r, w s * (φ s ^ 2 / 2)) + ∫ s in a..r, α * (φ s ^ 2 / 2) =
        ∫ s in a..r, (w s + α) * (φ s ^ 2 / 2) := by
      rw [← intervalIntegral.integral_add hwφ_i hαφ_i]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    have hmul := mul_le_mul_of_nonneg_left hf2_mono (by positivity : (0 : ℝ) ≤ 1 / (2 * α))
    linarith [hle r (hsub hr)]
  let C₀ : ℝ := Real.sqrt (c ^ 2 + (1 / α) * ∫ s in a..t, f s ^ 2)
  have hf2_nn : 0 ≤ ∫ s in a..t, f s ^ 2 :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _
  have hC0_sq : C₀ ^ 2 / 2 = c ^ 2 / 2 + (1 / (2 * α)) * ∫ s in a..t, f s ^ 2 := by
    dsimp only [C₀]; rw [Real.sq_sqrt (by positivity)]; field_simp [hα.ne']
  have hres := sq_add_dissip_le_of_gronwall (a := a) (b := t) (c := C₀) (w := fun s ↦ w s + α)
    (g := fun _ ↦ 0) (hφ.mono hsub) (fun r hr ↦ hφ₀ r (hsub hr))
    (fun r hr ↦ hD₀ r (hsub hr)) (Real.sqrt_nonneg _)
    ((hw.mono_set hsub).add (integrableOn_const (C := α) (hs := measure_Icc_lt_top.ne)))
    (by filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hw₀] with s hs; linarith)
    integrableOn_zero (ae_of_all _ fun _ ↦ le_rfl)
    (fun r hr ↦ by
      simpa only [zero_mul, intervalIntegral.integral_zero, add_zero, hC0_sq] using
        hφ_int_bound r hr) t ⟨ht.1, le_rfl⟩
  refine hres.2.trans_eq ?_
  rw [intervalIntegral.integral_zero, add_zero, mul_pow, ← Real.exp_nat_mul,
    show (2 : ℕ) * ((1 / 2 : ℝ) * ∫ s in a..t, (w s + α)) = ∫ s in a..t, (w s + α) by
      push_cast; ring, mul_div_right_comm, hC0_sq]

end SquareRootGronwall

/-! ### Section 2: Causal Volterra time-convolution calculus on `[0, T]` -/

section CausalVolterra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Causal Volterra time convolution** of a scalar kernel `a : ℝ → ℝ` with `b : ℝ → E`:
`(a * b)(t) := ∫ s in (0 : ℝ)..t, a (t - s) • b s`. -/
@[expose] def causalConv (a : ℝ → ℝ) (b : ℝ → E) (t : ℝ) : E :=
  ∫ s in (0 : ℝ)..t, a (t - s) • b s

/-- **Causal time primitive** `(1 * g)(t) := ∫ s in (0 : ℝ)..t, g s`. -/
@[expose] def causalPrimitive (g : ℝ → E) (t : ℝ) : E :=
  ∫ s in (0 : ℝ)..t, g s

/-- Defining formula for `TauCeti.causalConv`. -/
theorem causalConv_def (a : ℝ → ℝ) (b : ℝ → E) (t : ℝ) :
    causalConv a b t = ∫ s in (0 : ℝ)..t, a (t - s) • b s := rfl

/-- Defining formula for `TauCeti.causalPrimitive`. -/
theorem causalPrimitive_def (g : ℝ → E) (t : ℝ) :
    causalPrimitive g t = ∫ s in (0 : ℝ)..t, g s := rfl

@[simp, grind =]
theorem causalConv_zero (a : ℝ → ℝ) (b : ℝ → E) : causalConv a b 0 = 0 :=
  intervalIntegral.integral_same

@[simp, grind =]
theorem causalPrimitive_zero (g : ℝ → E) : causalPrimitive g 0 = 0 :=
  intervalIntegral.integral_same

@[simp, grind =]
theorem causalConv_const_one (b : ℝ → E) (t : ℝ) :
    causalConv (fun _ ↦ (1 : ℝ)) b t = causalPrimitive b t := by
  simp [causalConv_def, causalPrimitive_def]

/-- Identification of `causalPrimitive g` with causal convolution against the constant `1`. -/
theorem causalPrimitive_eq_causalConv_one (g : ℝ → E) :
    causalPrimitive g = causalConv (fun _ ↦ (1 : ℝ)) g := by
  ext t; exact (causalConv_const_one g t).symm

/-- Additivity of `causalConv` in its second argument. -/
theorem causalConv_add_right {a : ℝ → ℝ} {b₁ b₂ : ℝ → E} {t : ℝ}
    (h₁ : IntervalIntegrable (fun s ↦ a (t - s) • b₁ s) volume 0 t)
    (h₂ : IntervalIntegrable (fun s ↦ a (t - s) • b₂ s) volume 0 t) :
    causalConv a (fun s ↦ b₁ s + b₂ s) t = causalConv a b₁ t + causalConv a b₂ t := by
  simp only [causalConv_def, smul_add]; exact intervalIntegral.integral_add h₁ h₂

/-- Scalar homogeneity of `causalConv` in its second argument. -/
theorem causalConv_smul_right (a : ℝ → ℝ) (c : ℝ) (b : ℝ → E) (t : ℝ) :
    causalConv a (fun s ↦ c • b s) t = c • causalConv a b t := by
  simp only [causalConv_def, smul_comm _ c]; exact intervalIntegral.integral_smul c _

/-- Additivity of `causalConv` in its kernel argument. -/
theorem causalConv_add_left {a₁ a₂ : ℝ → ℝ} {b : ℝ → E} {t : ℝ}
    (h₁ : IntervalIntegrable (fun s ↦ a₁ (t - s) • b s) volume 0 t)
    (h₂ : IntervalIntegrable (fun s ↦ a₂ (t - s) • b s) volume 0 t) :
    causalConv (fun s ↦ a₁ s + a₂ s) b t = causalConv a₁ b t + causalConv a₂ b t := by
  simp only [causalConv_def, add_smul]; exact intervalIntegral.integral_add h₁ h₂

/-- Scalar homogeneity of `causalConv` in its kernel argument. -/
theorem causalConv_smul_left (c : ℝ) (a : ℝ → ℝ) (b : ℝ → E) (t : ℝ) :
    causalConv (fun s ↦ c * a s) b t = c • causalConv a b t := by
  simp only [causalConv_def, mul_smul]; exact intervalIntegral.integral_smul c _

/-- Commutativity of scalar causal Volterra convolution: `(a * b)(t) = (b * a)(t)`. -/
theorem causalConv_comm_real (a b : ℝ → ℝ) (t : ℝ) :
    causalConv a b t = causalConv b a t := by
  simp only [causalConv_def, smul_eq_mul]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun u ↦ a u * b (t - u)) t (a := 0) (b := t)
  simp only [sub_zero, sub_self, sub_sub_cancel] at hsub
  rw [hsub]; exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _

/-- Additivity of `causalPrimitive`. -/
theorem causalPrimitive_add {g₁ g₂ : ℝ → E} {t : ℝ}
    (h₁ : IntervalIntegrable g₁ volume 0 t) (h₂ : IntervalIntegrable g₂ volume 0 t) :
    causalPrimitive (fun s ↦ g₁ s + g₂ s) t =
      causalPrimitive g₁ t + causalPrimitive g₂ t :=
  intervalIntegral.integral_add h₁ h₂

/-- Scalar homogeneity of `causalPrimitive`. -/
theorem causalPrimitive_smul (c : ℝ) (g : ℝ → E) (t : ℝ) :
    causalPrimitive (fun s ↦ c • g s) t = c • causalPrimitive g t :=
  intervalIntegral.integral_smul c g

/-- Fundamental theorem of calculus for `causalPrimitive` at a continuity point of `g`. -/
theorem hasDerivAt_causalPrimitive [CompleteSpace E] {g : ℝ → E} {t : ℝ}
    (hint : IntervalIntegrable g volume 0 t)
    (hmeas : StronglyMeasurableAtFilter g (𝓝 t) volume) (hcont : ContinuousAt g t) :
    HasDerivAt (causalPrimitive g) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right hint hmeas hcont

/-- Continuity of `causalPrimitive g` on `[0, T]` for `g ∈ L¹([0, T]; E)`. -/
theorem continuousOn_causalPrimitive {g : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hg : IntegrableOn g (Icc 0 T) volume) : ContinuousOn (causalPrimitive g) (Icc 0 T) := by
  have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (uIcc_of_le hT ▸ hg)
  rwa [uIcc_of_le hT] at h

private lemma measurePreserving_sub_left_Icc_zero (t : ℝ) :
    MeasurePreserving (fun s ↦ t - s)
      (volume.restrict (Icc 0 t)) (volume.restrict (Icc 0 t)) := by
  have hpre : (fun s ↦ t - s) ⁻¹' Icc 0 t = Icc 0 t := by
    ext s; simp only [mem_preimage, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).restrict_preimage
    (s := Icc 0 t) measurableSet_Icc
  rwa [hpre] at h

/-- **Causal Young inequality ($L^1 \times L^\infty \to L^\infty$).**
If `0 ≤ t`, `a ∈ L¹([0, t])`, `b` is strongly measurable on `[0, t]`, and `‖b s‖ ≤ M`
a.e., then `‖causalConv a b t‖ ≤ (∫ s in (0 : ℝ)..t, |a s|) * M`. -/
theorem norm_causalConv_le_integral_abs_mul {a : ℝ → ℝ} {b : ℝ → E} {t M : ℝ}
    (ht : 0 ≤ t) (ha : IntegrableOn a (Icc 0 t) volume)
    (hb_meas : AEStronglyMeasurable b (volume.restrict (Icc 0 t)))
    (hbM : ∀ᵐ s ∂volume.restrict (Icc 0 t), ‖b s‖ ≤ M) :
    ‖causalConv a b t‖ ≤ (∫ s in (0 : ℝ)..t, |a s|) * M := by
  have ha_rev := (measurePreserving_sub_left_Icc_zero t).integrable_comp_of_integrable ha
  have hab_norm_int : IntervalIntegrable (fun s ↦ ‖a (t - s) • b s‖) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr <|
      (ha_rev.norm.mul_const (max M 0)).mono'
        ((ha_rev.aestronglyMeasurable.smul hb_meas).norm) <| by
        filter_upwards [hbM] with s hs; rw [norm_norm, norm_smul]
        exact mul_le_mul_of_nonneg_left (hs.trans (le_max_left M 0)) (norm_nonneg _)
  have hmono :
      (∫ s in (0 : ℝ)..t, ‖a (t - s) • b s‖) ≤ ∫ s in (0 : ℝ)..t, |a (t - s)| * M :=
    intervalIntegral.integral_mono_ae_restrict ht hab_norm_int
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr (ha_rev.abs.mul_const M)) <| by
        filter_upwards [hbM] with s hs
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  have hcomp : (∫ s in (0 : ℝ)..t, |a (t - s)|) = ∫ s in (0 : ℝ)..t, |a s| := by
    simpa only [sub_zero, sub_self] using
      intervalIntegral.integral_comp_sub_left (fun u ↦ |a u|) t (a := 0) (b := t)
  rw [intervalIntegral.integral_mul_const, hcomp] at hmono
  exact (intervalIntegral.norm_integral_le_integral_norm ht).trans hmono

private lemma causal_fubini_nonneg {f g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : IntegrableOn f (Icc 0 T) volume) (hf₀ : ∀ s ∈ Icc 0 T, 0 ≤ f s)
    (hg : IntegrableOn g (Icc 0 T) volume) (hg₀ : ∀ s ∈ Icc 0 T, 0 ≤ g s) :
    IntegrableOn (fun t ↦ ∫ s in (0 : ℝ)..t, f (t - s) * g s) (Icc 0 T) volume ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        IntegrableOn (fun s ↦ f (t - s) * g s) (Icc 0 t) volume) ∧
      (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, f (t - s) * g s) ≤
        (∫ s in (0 : ℝ)..T, f s) * ∫ s in (0 : ℝ)..T, g s := by
  let A := (Icc 0 T).indicator f
  let B := (Icc 0 T).indicator g
  let F : ℝ → ℝ → ℝ := fun t s ↦
    ({p : ℝ × ℝ | p.2 ≤ p.1}).indicator (fun p ↦ A (p.1 - p.2) * B p.2) (t, s)
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Icc 0 T)).prod (volume.restrict (Icc 0 T))) := by
    rw [Measure.prod_restrict]
    exact (((measurePreserving_sub_prod (volume : Measure ℝ) volume).integrable_comp_of_integrable
      (((integrable_indicator_iff measurableSet_Icc).mpr hf).mul_prod
        ((integrable_indicator_iff measurableSet_Icc).mpr hg))).indicator
      (isClosed_le continuous_snd continuous_fst).measurableSet).integrableOn
  have hrow : ∀ t ∈ Icc 0 T,
      (∫ s in Icc 0 T, F t s) = ∫ s in (0 : ℝ)..t, f (t - s) * g s := fun t ht ↦ by
    rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc,
      ← inter_eq_right.mpr (Icc_subset_Icc_right ht.2),
      ← setIntegral_indicator measurableSet_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    by_cases hst : s ≤ t
    · have hts : t - s ∈ Icc 0 T := ⟨by linarith, by linarith [ht.2, hs.1]⟩
      have hsm : s ∈ Icc 0 t := ⟨hs.1, hst⟩; simp [F, A, B, hst, hts, hs, hsm]
    · have hsm : s ∉ Icc 0 t := fun h ↦ hst h.2; simp [F, hst, hsm]
  refine ⟨IntegrableOn.congr_fun hF_int.integral_prod_left hrow measurableSet_Icc, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc, hF_int.prod_right_ae] with t ht hFt
    refine (IntegrableOn.mono_set hFt (Icc_subset_Icc_right ht.2)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hts : t - s ∈ Icc 0 T := ⟨by linarith [hs.2], by linarith [ht.2, hs.1]⟩
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩; simp [F, A, B, hs.2, hts, hsT]
  · rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
      ← setIntegral_congr_fun measurableSet_Icc hrow, integral_integral_swap hF_int]
    have hcol :
        ∀ s ∈ Icc 0 T, (∫ t in Icc 0 T, F t s) ≤ (∫ u in (0 : ℝ)..T, f u) * g s :=
      fun s hs ↦ by
        have hcol_eq : (∫ t in Icc 0 T, F t s) = ∫ t in s..T, f (t - s) * g s := by
          rw [intervalIntegral.integral_of_le hs.2, ← integral_Icc_eq_integral_Ioc,
            ← inter_eq_right.mpr (Icc_subset_Icc_left hs.1),
            ← setIntegral_indicator measurableSet_Icc]
          refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
          by_cases hst : s ≤ t
          · have hts : t - s ∈ Icc 0 T := ⟨by linarith, by linarith [ht.2, hs.1]⟩
            have htm : t ∈ Icc s T := ⟨hst, ht.2⟩; simp [F, A, B, hst, hts, hs, htm]
          · have htm : t ∉ Icc s T := fun h ↦ hst h.1; simp [F, hst, htm]
        rw [hcol_eq, intervalIntegral.integral_mul_const,
          intervalIntegral.integral_comp_sub_right f s, sub_self]
        exact mul_le_mul_of_nonneg_right
          (integral_mono_sub_Icc (sub_nonneg.mpr hs.2) (by linarith [hs.1]) hf
            (fun u hu ↦ hf₀ u ⟨(sub_nonneg.mpr hs.2).trans hu.1, hu.2⟩)) (hg₀ s hs)
    exact (setIntegral_mono_on hF_int.integral_prod_right (hg.const_mul _) measurableSet_Icc
      hcol).trans_eq (by rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hT])

/-- **Causal Young inequality ($L^1 \times L^1 \to L^1$).**
For `0 ≤ T`, `a ∈ L¹([0, T])`, and `b ∈ L¹([0, T]; E)`,
`∫ t in (0 : ℝ)..T, ‖causalConv a b t‖ ≤`
`(∫ s in (0 : ℝ)..T, |a s|) * ∫ s in (0 : ℝ)..T, ‖b s‖`. -/
theorem integral_norm_causalConv_le {a : ℝ → ℝ} {b : ℝ → E} {T : ℝ}
    (hT : 0 ≤ T) (ha : IntegrableOn a (Icc 0 T) volume) (hb : IntegrableOn b (Icc 0 T) volume) :
    (∫ t in (0 : ℝ)..T, ‖causalConv a b t‖) ≤
      (∫ s in (0 : ℝ)..T, |a s|) * ∫ s in (0 : ℝ)..T, ‖b s‖ := by
  obtain ⟨hdom_int, _, hdom_le⟩ := causal_fubini_nonneg hT ha.abs (fun _ _ ↦ abs_nonneg _)
    hb.norm (fun _ _ ↦ norm_nonneg _)
  by_cases hconv_int : IntegrableOn (fun t ↦ ‖causalConv a b t‖) (Icc 0 T) volume
  · refine (intervalIntegral.integral_mono_on hT
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hconv_int)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hdom_int)
      fun t ht ↦ ?_).trans hdom_le
    exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans_eq
      (intervalIntegral.integral_congr fun _ _ ↦ by rw [norm_smul, Real.norm_eq_abs])
  · rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
      integral_undef hconv_int]
    exact mul_nonneg (intervalIntegral.integral_nonneg hT fun _ _ ↦ abs_nonneg _)
      (intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _)

private lemma sq_integral_mul_le_integral_mul_integral_sq {k u : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hk₀ : ∀ s, 0 ≤ k s) (hk : IntervalIntegrable k volume 0 t)
    (hku : IntervalIntegrable (fun s ↦ k s * u s) volume 0 t)
    (hku2 : IntervalIntegrable (fun s ↦ k s * u s ^ 2) volume 0 t) :
    (∫ s in (0 : ℝ)..t, k s * u s) ^ 2 ≤
      (∫ s in (0 : ℝ)..t, k s) * ∫ s in (0 : ℝ)..t, k s * u s ^ 2 := by
  set I1 := ∫ s in (0 : ℝ)..t, k s
  set I2 := ∫ s in (0 : ℝ)..t, k s * u s
  set I3 := ∫ s in (0 : ℝ)..t, k s * u s ^ 2
  have hquad : ∀ lam : ℝ, 0 ≤ lam ^ 2 * I1 + 2 * lam * I2 + I3 := fun lam ↦ by
    rw [show lam ^ 2 * I1 + 2 * lam * I2 + I3 = ∫ s in (0 : ℝ)..t, k s * (lam + u s) ^ 2 by
      dsimp only [I1, I2, I3]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hk.const_mul _) (hku.const_mul _),
        ← intervalIntegral.integral_add ((hk.const_mul _).add (hku.const_mul _)) hku2]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring]
    exact intervalIntegral.integral_nonneg ht fun s _ ↦ mul_nonneg (hk₀ s) (sq_nonneg _)
  have hI1_nn : 0 ≤ I1 := intervalIntegral.integral_nonneg ht fun s _ ↦ hk₀ s
  rcases hI1_nn.eq_or_lt with h0 | hpos
  · have hI2 : I2 = 0 := by
      by_contra hne
      have hq := hquad (-(I3 + 1) / (2 * I2)); rw [← h0, mul_zero, zero_add] at hq
      have : 2 * (-(I3 + 1) / (2 * I2)) * I2 = -(I3 + 1) := by field_simp [hne]
      linarith
    rw [hI2, ← h0]; norm_num
  · have hq := hquad (-I2 / I1)
    have hrew : (-I2 / I1) ^ 2 * I1 + 2 * (-I2 / I1) * I2 + I3 = (I1 * I3 - I2 ^ 2) / I1 := by
      field_simp [hpos.ne']; ring
    rw [hrew, div_nonneg_iff] at hq
    rcases hq with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

/-- **Causal Young inequality ($L^1 \times L^2 \to L^2$).**
For `0 ≤ T`, `a ∈ L¹([0, T])`, and `b : ℝ → E` strongly measurable on `[0, T]` with
`‖b‖² ∈ L¹([0, T])`,
`∫ t in (0 : ℝ)..T, ‖causalConv a b t‖ ^ 2 ≤`
`(∫ s in (0 : ℝ)..T, |a s|) ^ 2 * ∫ s in (0 : ℝ)..T, ‖b s‖ ^ 2`. -/
theorem integral_norm_causalConv_sq_le {a : ℝ → ℝ} {b : ℝ → E} {T : ℝ}
    (hT : 0 ≤ T) (ha : IntegrableOn a (Icc 0 T) volume)
    (hb_meas : AEStronglyMeasurable b (volume.restrict (Icc 0 T)))
    (hb2 : IntegrableOn (fun s ↦ ‖b s‖ ^ 2) (Icc 0 T) volume) :
    (∫ t in (0 : ℝ)..T, ‖causalConv a b t‖ ^ 2) ≤
      (∫ s in (0 : ℝ)..T, |a s|) ^ 2 * ∫ s in (0 : ℝ)..T, ‖b s‖ ^ 2 := by
  let A_norm : ℝ := ∫ s in (0 : ℝ)..T, |a s|
  have hA_nn : 0 ≤ A_norm := intervalIntegral.integral_nonneg hT fun _ _ ↦ abs_nonneg _
  obtain ⟨hdom_int, hae_slice, hdom_le⟩ := causal_fubini_nonneg hT ha.abs
    (fun _ _ ↦ abs_nonneg _) hb2 (fun _ _ ↦ sq_nonneg _)
  by_cases hconv_int : IntegrableOn (fun t ↦ ‖causalConv a b t‖ ^ 2) (Icc 0 T) volume
  · have hmono : (∫ t in (0 : ℝ)..T, ‖causalConv a b t‖ ^ 2) ≤
        ∫ t in (0 : ℝ)..T, A_norm * ∫ s in (0 : ℝ)..t, |a (t - s)| * ‖b s‖ ^ 2 := by
      refine intervalIntegral.integral_mono_ae_restrict hT
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hconv_int)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hdom_int.const_mul A_norm)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hae_slice] with t ht hint_sq
      have ha_abs : IntegrableOn (fun s ↦ |a s|) (Icc 0 T) volume := ha.abs
      have ha_rev : IntegrableOn (fun s ↦ |a (t - s)|) (Icc 0 t) volume :=
        (measurePreserving_sub_left_Icc_zero t).integrable_comp_of_integrable
          (ha_abs.mono_set (Icc_subset_Icc_right ht.2))
      have hab_int : IntervalIntegrable (fun s ↦ |a (t - s)| * ‖b s‖) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr <|
          (ha_rev.add hint_sq).mono' (ha_rev.aestronglyMeasurable.mul
            ((hb_meas.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right ht.2)
              le_rfl)).norm)) <| by
            filter_upwards with s
            rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
            change |a (t - s)| * ‖b s‖ ≤ |a (t - s)| + |a (t - s)| * ‖b s‖ ^ 2
            nlinarith [abs_nonneg (a (t - s)), sq_nonneg (‖b s‖ - 1)]
      have hcs := sq_integral_mul_le_integral_mul_integral_sq ht.1
        (fun s ↦ abs_nonneg (a (t - s)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ha_rev) hab_int
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hint_sq)
      have hI1_le : (∫ s in (0 : ℝ)..t, |a (t - s)|) ≤ A_norm := by
        rw [show (∫ s in (0 : ℝ)..t, |a (t - s)|) = ∫ s in (0 : ℝ)..t, |a s| by
          simpa only [sub_zero, sub_self] using
            intervalIntegral.integral_comp_sub_left (fun u ↦ |a u|) t (a := 0) (b := t)]
        exact integral_mono_sub_Icc ht.1 ht.2 ha_abs (fun _ _ ↦ abs_nonneg _)
      have hnorm_le : ‖causalConv a b t‖ ≤ ∫ s in (0 : ℝ)..t, |a (t - s)| * ‖b s‖ :=
        (intervalIntegral.norm_integral_le_integral_norm ht.1).trans_eq
          (intervalIntegral.integral_congr fun _ _ ↦ by rw [norm_smul, Real.norm_eq_abs])
      have hsq_nn : 0 ≤ ∫ s in (0 : ℝ)..t, |a (t - s)| * ‖b s‖ ^ 2 :=
        intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)
      exact (by nlinarith [norm_nonneg (causalConv a b t)] :
          ‖causalConv a b t‖ ^ 2 ≤ (∫ s in (0 : ℝ)..t, |a (t - s)| * ‖b s‖) ^ 2).trans
        (hcs.trans (mul_le_mul_of_nonneg_right hI1_le hsq_nn))
    rw [intervalIntegral.integral_const_mul] at hmono
    exact hmono.trans ((mul_le_mul_of_nonneg_left hdom_le hA_nn).trans_eq (by
      dsimp only [A_norm]; ring))
  · rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
      integral_undef hconv_int]
    exact mul_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)

end CausalVolterra

/-! ### Section 3: Hilbert-space `(1 * g)` energy and integration-by-parts identities -/

section HilbertCausalPrimitive

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Hilbert-space `(1 * g)` energy identity.**
For `0 ≤ t` and `g ∈ L¹([0, t]; H)`,
`∫ s in (0 : ℝ)..t, ⟪g s, causalPrimitive g s⟫_ℝ =`
`(1 / 2) * ‖causalPrimitive g t‖ ^ 2`. -/
theorem integral_inner_causalPrimitive_self [CompleteSpace H] {g : ℝ → H} {t : ℝ}
    (ht : 0 ≤ t) (hg : IntegrableOn g (Icc 0 t) volume) :
    (∫ s in (0 : ℝ)..t, ⟪g s, causalPrimitive g s⟫_ℝ) =
      (1 / 2) * ‖causalPrimitive g t‖ ^ 2 := by
  have hg_i := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hg
  let φ : H → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hfderiv : ∀ x v : H, fderiv ℝ φ x v = ⟪x, v⟫_ℝ := fun x v ↦ by
    have h1 : HasFDerivAt (fun y : H ↦ ⟪y, y⟫_ℝ)
        ((fderivInnerCLM ℝ (x, x)).comp
          ((ContinuousLinearMap.id ℝ H).prod (ContinuousLinearMap.id ℝ H))) x :=
      (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    have h2 : HasFDerivAt φ ((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (x, x)).comp
        ((ContinuousLinearMap.id ℝ H).prod (ContinuousLinearMap.id ℝ H)))) x := by
      have := h1.const_mul (1 / 2 : ℝ)
      exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp [φ])
    rw [h2.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_eq_mul, real_inner_comm v x]
    ring
  have hFTC := (hg_i.absolutelyContinuousOnInterval_intervalIntegral'
    left_mem_uIcc).integral_fderiv_apply_eq_sub (V := g) (φ := φ)
    (by filter_upwards [hg_i.ae_hasDerivAt_integral] with s hs hmem
        exact hs (uIoc_subset_uIcc hmem) 0 left_mem_uIcc)
    (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hFTC' : (∫ s in (0 : ℝ)..t, fderiv ℝ φ (causalPrimitive g s) (g s)) =
      (1 / 2) * ‖causalPrimitive g t‖ ^ 2 := by
    simpa only [φ, causalPrimitive_def, intervalIntegral.integral_same, norm_zero,
      zero_pow two_ne_zero, mul_zero, sub_zero] using hFTC
  rw [← hFTC']; exact intervalIntegral.integral_congr fun s _ ↦ by rw [hfderiv, real_inner_comm]

/-- **Hilbert-space integration by parts against a causal primitive.**
If `0 ≤ t`, `u : ℝ → H` is absolutely continuous on `[0, t]` with a.e. derivative `u'` on
`(0, t]`, `u' ∈ L¹([0, t]; H)`, and `g ∈ L¹([0, t]; H)`, then
`∫ s in (0 : ℝ)..t, ⟪u' s, causalPrimitive g s⟫_ℝ =`
`⟪u t, causalPrimitive g t⟫_ℝ - ∫ s in (0 : ℝ)..t, ⟪u s, g s⟫_ℝ`. -/
theorem integral_inner_deriv_causalPrimitive [CompleteSpace H] {u u' g : ℝ → H} {t : ℝ}
    (ht : 0 ≤ t) (hu_ac : AbsolutelyContinuousOnInterval u 0 t)
    (hu' : ∀ᵐ s, s ∈ uIoc 0 t → HasDerivAt u (u' s) s)
    (hu'_int : IntegrableOn u' (Icc 0 t) volume) (hg : IntegrableOn g (Icc 0 t) volume) :
    (∫ s in (0 : ℝ)..t, ⟪u' s, causalPrimitive g s⟫_ℝ) =
      ⟪u t, causalPrimitive g t⟫_ℝ - ∫ s in (0 : ℝ)..t, ⟪u s, g s⟫_ℝ := by
  have hg_i := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hg
  let φ : H × H → ℝ := fun p ↦ ⟪p.1, p.2⟫_ℝ
  have hfderiv : ∀ p v : H × H,
      fderiv ℝ φ p v = ⟪v.1, p.2⟫_ℝ + ⟪p.1, v.2⟫_ℝ := fun p v ↦ by
    have h := (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := H)).hasFDerivAt p
    rw [h.fderiv]; simp [add_comm]
  have hFTC := (hu_ac.prodMk (hg_i.absolutelyContinuousOnInterval_intervalIntegral'
    left_mem_uIcc)).integral_fderiv_apply_eq_sub (V := fun s ↦ (u' s, g s)) (φ := φ)
    (by filter_upwards [hu', hg_i.ae_hasDerivAt_integral] with s hsu hsg hmem
        have h1 : HasDerivAt u (u' s) s := hsu hmem
        have h2 : HasDerivAt (fun x ↦ ∫ v in (0 : ℝ)..x, g v) (g s) s :=
          hsg (uIoc_subset_uIcc hmem) 0 left_mem_uIcc
        exact (h1.hasFDerivAt.prodMk h2.hasFDerivAt).hasDerivAt.congr_deriv (by simp))
    contDiff_inner
  have hFTC' : (∫ s in (0 : ℝ)..t, fderiv ℝ φ (u s, causalPrimitive g s) (u' s, g s)) =
      ⟪u t, causalPrimitive g t⟫_ℝ := by
    simpa only [φ, causalPrimitive_def, intervalIntegral.integral_same, inner_zero_right,
      sub_zero] using hFTC
  have hinner_int : ∀ {v w : ℝ → H}, IntegrableOn v (Icc 0 t) volume →
      ContinuousOn w (Icc 0 t) → IntervalIntegrable (fun s ↦ ⟪v s, w s⟫_ℝ) volume 0 t :=
    fun {v w} hv hw ↦ by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr ?_
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
      refine (hv.norm.mul_const (max M 0)).mono' (continuous_inner.comp_aestronglyMeasurable
        (hv.aestronglyMeasurable.prodMk (hw.aestronglyMeasurable measurableSet_Icc))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _))
  have h1_int := hinner_int hu'_int (continuousOn_causalPrimitive ht hg)
  have h2_int : IntervalIntegrable (fun s ↦ ⟪u s, g s⟫_ℝ) volume 0 t :=
    (hinner_int hg (uIcc_of_le ht ▸ hu_ac.continuousOn')).congr fun s _ ↦
      real_inner_comm (u s) (g s)
  have hsplit :
      (∫ s in (0 : ℝ)..t, fderiv ℝ φ (u s, causalPrimitive g s) (u' s, g s)) =
        (∫ s in (0 : ℝ)..t, ⟪u' s, causalPrimitive g s⟫_ℝ) +
          ∫ s in (0 : ℝ)..t, ⟪u s, g s⟫_ℝ := by
    rw [← intervalIntegral.integral_add h1_int h2_int]
    exact intervalIntegral.integral_congr fun s _ ↦ hfderiv (u s, causalPrimitive g s) (u' s, g s)
  linarith

/-- **Poincaré–Volterra $L^2$ bound for `causalPrimitive`.**
For `0 ≤ T` and `g : ℝ → H` strongly measurable on `[0, T]` with `‖g‖² ∈ L¹([0, T])`,
`∫ t in (0 : ℝ)..T, ‖causalPrimitive g t‖ ^ 2 ≤`
`(T ^ 2 / 2) * ∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2`. -/
theorem integral_norm_sq_causalPrimitive_le {g : ℝ → H} {T : ℝ} (hT : 0 ≤ T)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Icc 0 T)))
    (hg2 : IntegrableOn (fun s ↦ ‖g s‖ ^ 2) (Icc 0 T) volume) :
    (∫ t in (0 : ℝ)..T, ‖causalPrimitive g t‖ ^ 2) ≤
      (T ^ 2 / 2) * ∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2 := by
  have hg_int : IntegrableOn g (Icc 0 T) volume :=
    (hg2.add (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (1 : ℝ)))).mono'
      hg_meas <| by
        filter_upwards with s
        change ‖g s‖ ≤ ‖g s‖ ^ 2 + 1; nlinarith [sq_nonneg (‖g s‖ - 1)]
  have hg_norm : IntegrableOn (fun s ↦ ‖g s‖) (Icc 0 T) volume := hg_int.norm
  have hpoint : ∀ t ∈ Icc 0 T,
      ‖causalPrimitive g t‖ ^ 2 ≤ t * ∫ s in (0 : ℝ)..T, ‖g s‖ ^ 2 := fun t ht ↦ by
    have hnorm_i : IntervalIntegrable (fun s ↦ (1 : ℝ) * ‖g s‖) volume 0 t := by
      simpa only [one_mul] using
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hg_norm.mono_set (Icc_subset_Icc_right ht.2))
    have hsq_i : IntervalIntegrable (fun s ↦ (1 : ℝ) * ‖g s‖ ^ 2) volume 0 t := by
      simpa only [one_mul] using
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hg2.mono_set (Icc_subset_Icc_right ht.2))
    have hcs := sq_integral_mul_le_integral_mul_integral_sq (k := fun _ ↦ (1 : ℝ))
      (u := fun s ↦ ‖g s‖) ht.1 (fun _ ↦ zero_le_one) intervalIntegrable_const hnorm_i hsq_i
    simp only [one_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hcs
    have h1 : ‖causalPrimitive g t‖ ≤ ∫ s in (0 : ℝ)..t, ‖g s‖ :=
      intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := g) ht.1
    exact (by nlinarith [norm_nonneg (causalPrimitive g t)] :
        ‖causalPrimitive g t‖ ^ 2 ≤ (∫ s in (0 : ℝ)..t, ‖g s‖) ^ 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_left
        (integral_mono_sub_Icc ht.1 ht.2 hg2 (fun _ _ ↦ sq_nonneg _)) ht.1))
  have hfinal := intervalIntegral.integral_mono_on (μ := volume)
    (f := fun t ↦ ‖causalPrimitive g t‖ ^ 2)
    (g := fun t ↦ t * ∫ s in (0 : ℝ)..T, ‖g s‖ ^ 2) hT
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (((continuousOn_causalPrimitive hT hg_int).norm.pow 2).integrableOn_Icc (μ := volume)))
    ((continuous_id'.mul continuous_const).intervalIntegrable 0 T) hpoint
  rw [intervalIntegral.integral_mul_const, integral_id] at hfinal
  simpa only [zero_pow two_ne_zero, sub_zero] using hfinal

end HilbertCausalPrimitive

/-! ### Section 4: Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Exact equality witness for Brézis' square-root Grönwall lemma.**
For `a < b`, `0 ≤ c`, and `0 ≤ k`, `φ t = c + k * (t - a)` with `g = k` satisfies all
hypotheses of `brezis_gronwall_le` and attains exact equality on `[a, b]`. -/
theorem brezis_gronwall_equality_witness {a b c k : ℝ} (hab : a < b) (hc : 0 ≤ c)
    (hk : 0 ≤ k) :
    let φ : ℝ → ℝ := fun t ↦ c + k * (t - a)
    let g : ℝ → ℝ := fun _ ↦ k
    (0 < volume (Icc a b)) ∧ ContinuousOn φ (Icc a b) ∧ (∀ t ∈ Icc a b, 0 ≤ φ t) ∧
    IntegrableOn g (Icc a b) volume ∧ (∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ g s) ∧
    (∀ t ∈ Icc a b, φ t ^ 2 / 2 = c ^ 2 / 2 + ∫ s in a..t, g s * φ s) ∧
    (∀ t ∈ Icc a b, φ t = c + ∫ s in a..t, g s) := by
  intro φ g
  refine ⟨by rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab),
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn,
    fun t ht ↦ add_nonneg hc (mul_nonneg hk (sub_nonneg.mpr ht.1)),
    integrableOn_const (hs := measure_Icc_lt_top.ne), ae_of_all _ fun _ ↦ hk, fun t _ ↦ ?_,
    fun t _ ↦ by simp [φ, g, mul_comm (t - a)]⟩
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ φ s ^ 2 / 2) (f' := fun s ↦ g s * φ s)
    (fun s _ ↦ by
      have hd : HasDerivAt φ k s := by
        simpa only [mul_one] using (((hasDerivAt_id' s).sub_const a).const_mul k).const_add c
      exact ((hd.pow 2).div_const 2).congr_deriv (by dsimp only [g]; ring))
    ((continuous_const.mul (continuous_const.add
      (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable a t)
  have hφa : φ a = c := by simp [φ]
  rw [hφa] at hFTC; linarith

/-- **Exact equality witness for the combined quadratic-linear Grönwall bound.**
On `[0, 1]`, with `w = 2`, `g s = exp s`, `c = 1`, and `φ t = (1 + t) * exp t`, both the
integral relation and the sharp integrating-factor bound hold with exact equality on `[0, 1]`. -/
theorem combined_gronwall_equality_witness :
    let φ : ℝ → ℝ := fun t ↦ (1 + t) * Real.exp t
    let w : ℝ → ℝ := fun _ ↦ 2
    let g : ℝ → ℝ := fun s ↦ Real.exp s
    ContinuousOn φ (Icc (0 : ℝ) 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ φ t) ∧
    IntegrableOn w (Icc (0 : ℝ) 1) volume ∧
    (∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ w s) ∧
    IntegrableOn g (Icc (0 : ℝ) 1) volume ∧
    (∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ g s) ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      φ t ^ 2 / 2 = 1 ^ 2 / 2 + (∫ s in (0 : ℝ)..t, w s * (φ s ^ 2 / 2)) +
        ∫ s in (0 : ℝ)..t, g s * φ s) ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      φ t = (1 + ∫ s in (0 : ℝ)..t, g s * Real.exp (-(1 / 2) * ∫ u in (0 : ℝ)..s, w u)) *
        Real.exp ((1 / 2) * ∫ s in (0 : ℝ)..t, w s)) := by
  intro φ w g
  refine ⟨((continuous_const.add continuous_id).mul Real.continuous_exp).continuousOn,
    fun t ht ↦ mul_nonneg (by linarith [ht.1]) (Real.exp_nonneg _),
    integrableOn_const (hs := measure_Icc_lt_top.ne), ae_of_all _ fun _ ↦ by norm_num,
    Real.continuous_exp.integrableOn_Icc, ae_of_all _ fun _ ↦ Real.exp_nonneg _,
    fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · have hφ_cont : Continuous φ := (continuous_const.add continuous_id).mul Real.continuous_exp
    have hwφ_i : IntervalIntegrable (fun s ↦ w s * (φ s ^ 2 / 2)) volume 0 t :=
      (continuous_const.mul ((hφ_cont.pow 2).div_const 2)).intervalIntegrable 0 t
    have hgφ_i : IntervalIntegrable (fun s ↦ g s * φ s) volume 0 t :=
      (Real.continuous_exp.mul hφ_cont).intervalIntegrable 0 t
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ φ s ^ 2 / 2) (f' := fun s ↦ w s * (φ s ^ 2 / 2) + g s * φ s)
      (fun s _ ↦ by
        have hdφ : HasDerivAt φ (Real.exp s + (1 + s) * Real.exp s) s :=
          (((hasDerivAt_id' s).const_add 1).mul (Real.hasDerivAt_exp s)).congr_deriv (by ring)
        have hdsq : HasDerivAt (fun x ↦ φ x ^ 2 / 2)
            ((2 : ℕ) * φ s ^ (2 - 1) * (Real.exp s + (1 + s) * Real.exp s) / 2) s :=
          (hdφ.pow 2).div_const 2
        exact hdsq.congr_deriv (by dsimp only [φ, w, g]; push_cast; ring))
      (hwφ_i.add hgφ_i)
    rw [intervalIntegral.integral_add hwφ_i hgφ_i, show φ 0 = 1 by simp [φ]] at hFTC; linarith
  · have hw_eval : ∀ r : ℝ, (∫ u in (0 : ℝ)..r, w u) = 2 * r := fun _ ↦ by
      simp [w, mul_comm]
    simp_rw [hw_eval]
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun s _ ↦ by
      dsimp only [g]; rw [← Real.exp_add, show s + -(1 / 2) * (2 * s) = 0 by ring, Real.exp_zero]]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, φ]
    congr 1; congr 1; ring

/-- **Exact equality witness for the Hilbert-space `(1 * g)` energy identity.**
For `0 ≤ t` and any `v : H`, `g s = v` satisfies
`∫ s in 0..t, ⟪v, causalPrimitive (fun _ ↦ v) s⟫_ℝ =`
`(1 / 2) * ‖causalPrimitive (fun _ ↦ v) t‖ ^ 2 = (1 / 2) * t ^ 2 * ‖v‖ ^ 2`. -/
theorem causalPrimitive_energy_equality_witness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : H} {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, ⟪v, causalPrimitive (fun _ ↦ v) s⟫_ℝ) =
      (1 / 2) * ‖causalPrimitive (fun _ ↦ v) t‖ ^ 2 ∧
    (1 / 2) * ‖causalPrimitive (fun _ ↦ v) t‖ ^ 2 = (1 / 2) * t ^ 2 * ‖v‖ ^ 2 := by
  refine ⟨integral_inner_causalPrimitive_self ht
    (integrableOn_const (hs := measure_Icc_lt_top.ne)), ?_⟩
  rw [show causalPrimitive (fun _ ↦ v) t = t • v by simp [causalPrimitive_def], norm_smul,
    Real.norm_of_nonneg ht, mul_pow]; ring

/-- **Sharpness witness: dropping `g ∈ L¹([0, 1])` in Brézis' lemma.**
On `(0, 1)`, `g s = s⁻¹ ∉ L¹(0, 1)` is nonnegative and its Lebesgue integral diverges on every
`(0, t]` (`∫⁻ s in Ioo 0 t, ENNReal.ofReal (g s) = ⊤`). Moreover, no finite a priori upper bound
can hold at any `t ∈ (0, 1]`: for every `t ∈ (0, 1]` and every `B : ℝ`, there exists a
continuous nonnegative `φ` on `[0, 1]` with `g * φ ∈ L¹([0, 1])` satisfying Brézis' quadratic
integral inequality `φ r ^ 2 / 2 ≤ 0 ^ 2 / 2 + ∫ s in 0..r, g s * φ s` on `[0, 1]` yet
`B < φ t`. -/
theorem brezis_gronwall_counterexample_not_integrable :
    let g : ℝ → ℝ := fun s ↦ s⁻¹
    (∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ g s) ∧ ¬ IntegrableOn g (Ioo (0 : ℝ) 1) volume ∧
    (∀ t ∈ Ioc (0 : ℝ) 1, (∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (g s)) = ⊤) ∧
    (∀ t ∈ Ioc (0 : ℝ) 1, ∀ B : ℝ, ∃ φ : ℝ → ℝ,
      ContinuousOn φ (Icc (0 : ℝ) 1) ∧ (∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ φ r) ∧
      IntegrableOn (fun s ↦ g s * φ s) (Icc (0 : ℝ) 1) volume ∧
      (∀ r ∈ Icc (0 : ℝ) 1, φ r ^ 2 / 2 ≤ 0 ^ 2 / 2 + ∫ s in (0 : ℝ)..r, g s * φ s) ∧
      B < φ t) := by
  intro g
  have hnot_int_t : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ¬ IntegrableOn g (Ioo (0 : ℝ) t) volume := by
    intro t ht ht1 hint
    have hrest : IntegrableOn g (Ioo t 1) volume :=
      (ContinuousOn.inv₀ (s := Icc t 1) continuousOn_id fun s hs ↦
        (ht.trans_le hs.1).ne').integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hunion : Ioo (0 : ℝ) 1 =ᵐ[volume] (Ioo (0 : ℝ) t ∪ Ioo t 1 : Set ℝ) :=
      ae_eq_set.mpr ⟨measure_mono_null (fun x ⟨⟨h0, h1⟩, hnot⟩ ↦ by
        simp only [mem_union, mem_Ioo, not_or, not_and, not_lt] at hnot
        exact le_antisymm (not_lt.mp fun h ↦ not_le_of_gt h1 (hnot.2 h)) (hnot.1 h0))
        (measure_singleton t),
        by simp [sdiff_eq_empty.mpr (union_subset (Ioo_subset_Ioo_right ht1)
          (Ioo_subset_Ioo_left ht.le))]⟩
    exact MeasureTheory.not_integrableOn_inv_Ioo_zero_one ((hint.union hrest).congr_set_ae hunion)
  refine ⟨fun s hs ↦ inv_nonneg.mpr hs.1.le, MeasureTheory.not_integrableOn_inv_Ioo_zero_one,
    fun t ht ↦ ?_, fun t ht B ↦ ?_⟩
  · have hmeas : AEStronglyMeasurable g (volume.restrict (Ioo (0 : ℝ) t)) :=
      (ContinuousOn.inv₀ (s := Ioo (0 : ℝ) t) continuousOn_id fun s hs ↦
        hs.1.ne').aestronglyMeasurable measurableSet_Ioo
    have htop : (∫⁻ s in Ioo (0 : ℝ) t, ‖g s‖ₑ) = ⊤ := by
      by_contra hne
      exact hnot_int_t t ht.1 ht.2 ⟨hmeas, lt_top_iff_ne_top.mpr hne⟩
    rw [← htop]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [Real.eNorm_eq_ofReal (inv_nonneg.mpr hs.1.le)]
  · let D : ℝ := 2 + 2 * (-Real.log t) + max B 0
    have hlog_nonpos : Real.log t ≤ 0 := Real.log_nonpos ht.1.le ht.2
    have hD_ge : 2 ≤ D := by dsimp only [D]; linarith [le_max_right B 0]
    have hD_pos : 0 < D := by linarith
    let α : ℝ := D⁻¹
    have hα_pos : 0 < α := inv_pos.mpr hD_pos
    have hα_lt_one : α < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hprod_nonneg : ∀ s : ℝ, 0 ≤ s →
        g s * ((2 / α) * s ^ α) = (2 / α) * s ^ (α - 1) := by
      intro s hs
      rcases hs.eq_or_lt with rfl | hs_pos
      · simp [g, Real.zero_rpow hα_pos.ne', Real.zero_rpow (sub_ne_zero.mpr hα_lt_one.ne)]
      · dsimp only [g]
        rw [← mul_left_comm, ← Real.rpow_neg_one s, ← Real.rpow_add hs_pos, neg_add_eq_sub]
    refine ⟨fun r ↦ (2 / α) * r ^ α, ?_, ?_, ?_, ?_, ?_⟩
    · exact (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα_pos.le)).continuousOn
    · intro r hr
      exact mul_nonneg (div_nonneg zero_le_two hα_pos.le) (Real.rpow_nonneg hr.1 α)
    · have hrpow_int : IntegrableOn (fun s : ℝ ↦ (2 / α) * s ^ (α - 1)) (Icc (0 : ℝ) 1) volume :=
        ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul (2 / α)
      exact hrpow_int.congr_fun (fun s hs ↦ (hprod_nonneg s hs.1).symm) measurableSet_Icc
    · intro r hr
      have hprod : EqOn (fun s ↦ g s * ((2 / α) * s ^ α))
          (fun s ↦ (2 / α) * s ^ (α - 1)) (uIcc (0 : ℝ) r) := by
        rw [uIcc_of_le hr.1]
        exact fun s hs ↦ hprod_nonneg s hs.1
      rw [intervalIntegral.integral_congr hprod, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith))]
      have hα1 : α - 1 + 1 = α := sub_add_cancel α 1
      rw [hα1, Real.zero_rpow hα_pos.ne', sub_zero]
      have hr_nonneg : 0 ≤ r ^ α := Real.rpow_nonneg hr.1 α
      have hr_le_one : r ^ α ≤ 1 := Real.rpow_le_one hr.1 hr.2 hα_pos.le
      have hsq_le : (r ^ α) ^ 2 ≤ r ^ α := by nlinarith
      have hcoeff : 0 ≤ 2 / α ^ 2 := div_nonneg zero_le_two (sq_nonneg α)
      have hlhs : ((2 / α) * r ^ α) ^ 2 / 2 = (2 / α ^ 2) * (r ^ α) ^ 2 := by ring
      have hrhs : 0 ^ 2 / 2 + 2 / α * (r ^ α / α) = (2 / α ^ 2) * r ^ α := by ring
      rw [hlhs, hrhs]
      exact mul_le_mul_of_nonneg_left hsq_le hcoeff
    · have hhalf : (1 / 2 : ℝ) ≤ t ^ α := by
        rw [Real.rpow_def_of_pos ht.1]
        have hmul : -Real.log t * α ≤ 1 / 2 := by
          dsimp only [α]
          rw [← div_eq_mul_inv, div_le_div_iff₀ hD_pos two_pos]
          dsimp only [D]
          linarith [le_max_right B 0]
        have hlin : (1 / 2 : ℝ) ≤ Real.log t * α + 1 := by linarith
        exact hlin.trans (Real.add_one_le_exp (Real.log t * α))
      have hbound : D ≤ (2 / α) * t ^ α := by
        have h2 : 0 ≤ 2 / α := div_nonneg zero_le_two hα_pos.le
        have hstep : (2 / α) * (1 / 2) ≤ (2 / α) * t ^ α := mul_le_mul_of_nonneg_left hhalf h2
        have heq : (2 / α) * (1 / 2) = D := by
          dsimp only [α]; field_simp
        linarith
      have hB_lt : B < D := by dsimp only [D]; linarith [le_max_left B 0]
      linarith

/-- **Sharpness witness: dropping `g ≥ 0` in Brézis' lemma.**
On `[0, 1]`, `c = 0`, `φ = 0`, and signed constant forcing `g = -1 ∈ L¹([0, 1])` satisfy
`φ t ^ 2 / 2 ≤ 0 ^ 2 / 2 + ∫ s in 0..t, g s * φ s` on `[0, 1]`, yet
`φ t ≤ 0 + ∫ s in 0..t, g s = -t` fails for every `t ∈ (0, 1]`. -/
theorem brezis_gronwall_counterexample_signed_forcing :
    let φ : ℝ → ℝ := fun _ ↦ 0
    let g : ℝ → ℝ := fun _ ↦ -1
    ContinuousOn φ (Icc (0 : ℝ) 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ φ t) ∧
    IntegrableOn g (Icc (0 : ℝ) 1) volume ∧
    (∀ t ∈ Icc (0 : ℝ) 1, φ t ^ 2 / 2 ≤ 0 ^ 2 / 2 + ∫ s in (0 : ℝ)..t, g s * φ s) ∧
    (∀ t ∈ Ioc (0 : ℝ) 1, ¬ (φ t ≤ 0 + ∫ s in (0 : ℝ)..t, g s)) := by
  intro φ g
  refine ⟨continuousOn_const, fun _ _ ↦ le_rfl,
    integrableOn_const (hs := measure_Icc_lt_top.ne),
    fun _ _ ↦ by simp [φ, g], fun t ht hle ↦ ?_⟩
  simp only [φ, g, zero_add, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
  linarith [ht.1]

end Witnesses

end TauCeti
