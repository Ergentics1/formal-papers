module

public import PaperLib.Analysis.LaplaceTransform.WienerIkehara.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.DSlope

import PaperLib.Analysis.LaplaceTransform.WienerIkehara.BoundaryBridge
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Tauberian Extraction, Classical Wiener–Ikehara Theorem, and Oscillatory Branch Remainders

This module establishes the general Tauberian extraction theorem from $\Psi_R$-convolutions, deduces
the classical Wiener–Ikehara Tauberian theorem under boundary continuity of the subtracted simple
pole, and proves finite analytic Taylor decomposition via iterated `dslope` together with
$O(1 / T)$ oscillatory integral decay for fractional branch-point remainders.

## Main declarations

- `LaplaceTransform.tendsto_div_rpow_of_tauberianKernelScale_tendsto`: general Tauberian
  extraction from $\Psi_R$-convolutions for non-decreasing functions on $[0, \infty)$ ($l > -1$).
- `LaplaceTransform.nonneg_of_wiener_ikehara_monotoneOn`,
  `LaplaceTransform.wiener_ikehara_monotoneOn`,
  `LaplaceTransform.wiener_ikehara_monotoneOn_halfPlane`: classical Wiener–Ikehara Tauberian
  theorem under boundary continuity of the subtracted simple pole.
- `LaplaceTransform.dslopeIter`, `LaplaceTransform.analyticOnNhd_dslopeIter`,
  `LaplaceTransform.eq_sum_dslopeIter_add_pow_mul`,
  `LaplaceTransform.intervalIntegrable_oscillatory_cpow_remainder`,
  `LaplaceTransform.tendsto_oscillatory_cpow_remainder_div_rpow`: finite analytic Taylor
  expansion via iterated `dslope`, $L^1$ integrability for $\gamma > -1$, and $O(1 / T)$
  oscillatory integral decay for fractional branch-point remainders.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped FourierTransform RealInnerProductSpace Topology

namespace LaplaceTransform

/-- Asymptotic unit ratio $((T + d) / T)^l \to 1$ as $T \to +\infty$ for any shift $d \in
\mathbb{R}$ and exponent $l \in \mathbb{R}$. -/
lemma tendsto_add_const_div_rpow (d l : ℝ) :
    Tendsto (fun T : ℝ ↦ ((T + d) / T) ^ l) atTop (𝓝 1) := by
  have h1 : Tendsto (fun T : ℝ ↦ 1 + d * T⁻¹) atTop (𝓝 (1 + d * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
  rw [mul_zero, add_zero] at h1
  have hrpow : Tendsto (fun T : ℝ ↦ (1 + d * T⁻¹) ^ l) atTop (𝓝 ((1 : ℝ) ^ l)) :=
    (Real.continuousAt_rpow_const 1 l (Or.inl one_ne_zero)).tendsto.comp h1
  rw [Real.one_rpow] at hrpow
  refine hrpow.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  congr 1; field_simp [hT.ne']

/-- Translation invariance of power-normalized limits: if $F(T) / T^l \to c$ as $T \to +\infty$,
then $F(T + d) / T^l \to c$ for every fixed shift $d \in \mathbb{R}$. -/
lemma tendsto_comp_add_div_rpow {F : ℝ → ℝ} {l c : ℝ}
    (hF : Tendsto (fun T : ℝ ↦ F T / T ^ l) atTop (𝓝 c)) (d : ℝ) :
    Tendsto (fun T : ℝ ↦ F (T + d) / T ^ l) atTop (𝓝 c) := by
  have h2 := (hF.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := d)))).mul
    (tendsto_add_const_div_rpow d l)
  rw [mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-d))] with T hT
  dsimp only [Function.comp_def, id_eq]
  have hT_pos : 0 < T := lt_of_le_of_lt (le_max_left 0 (-d)) hT
  have hTd_pos : 0 < T + d := by linarith [lt_of_le_of_lt (le_max_right 0 (-d)) hT]
  rw [Real.div_rpow hTd_pos.le hT_pos.le, div_mul_div_cancel₀ (Real.rpow_pos_of_pos hTd_pos l).ne']

private lemma setIntegral_tauberianKernelScale_Icc_shift (R a η : ℝ) (hη : 0 ≤ η) :
    (∫ x in Icc a (a + η), tauberianKernelScale R (a + η / 2 - x)) =
      ∫ v in Icc (-(η / 2)) (η / 2), tauberianKernelScale R v := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : a ≤ a + η),
    ← intervalIntegral.integral_of_le (by linarith : -(η / 2) ≤ η / 2),
    intervalIntegral.integral_comp_sub_left]
  congr 1 <;> ring

/-- Eventual upper bound in the Tauberian convolution extraction principle: under $\Psi_R$
convolution convergence to $c \ge 0$, $\mathrm{e}^{-a T} S(T) / T^l < c + \varepsilon$ eventually as
$T \to +\infty$ for every $\varepsilon > 0$. -/
theorem eventually_lt_of_tauberianKernelScale_tendsto {S : ℝ → ℝ} {a l c : ℝ}
    (ha : 0 < a) (hS_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ S x) (hS_mono : MonotoneOn S (Ici 0))
    (hc : 0 ≤ c)
    (hconv : ∀ R > 0, ∀ T : ℝ,
      IntegrableOn (fun x : ℝ ↦ Real.exp (-a * x) * S x * tauberianKernelScale R (T - x))
        (Ioi 0))
    (hlim : ∀ R > 0, Tendsto (fun T : ℝ ↦
      (∫ x in Ioi 0, Real.exp (-a * x) * S x * tauberianKernelScale R (T - x)) / T ^ l)
      atTop (𝓝 c))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, Real.exp (-a * T) * S T / T ^ l < c + ε := by
  have hcont_eta : ContinuousAt (fun η : ℝ ↦ Real.exp (a * η) * (c + ε / 4)) 0 := by fun_prop
  have heta_val : Real.exp (a * 0) * (c + ε / 4) < c + ε / 2 := by
    simp only [mul_zero, Real.exp_zero, one_mul]; linarith
  obtain ⟨η, hη_pos, hη_lt⟩ : ∃ η > 0, Real.exp (a * η) * (c + ε / 4) < c + ε / 2 := by
    obtain ⟨η, hη1, hη2⟩ := (((hcont_eta.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).eventually (gt_mem_nhds heta_val)).and
      self_mem_nhdsWithin).exists
    exact ⟨η, hη2, hη1⟩
  have hratio_lt : (c + ε / 2) / (c + ε) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨R, hR_pos, hR_int⟩ :
      ∃ R > 0, (c + ε / 2) / (c + ε) <
        ∫ v in Icc (-(η / 2)) (η / 2), tauberianKernelScale R v := by
    obtain ⟨R, h1, h2⟩ := (((tendsto_setIntegral_tauberianKernelScale_Icc
      (half_pos hη_pos)).eventually (lt_mem_nhds hratio_lt)).and
      (eventually_gt_atTop (0 : ℝ))).exists
    exact ⟨R, h2, h1⟩
  have hI_pos : 0 < ∫ v in Icc (-(η / 2)) (η / 2), tauberianKernelScale R v :=
    lt_trans (div_pos (by positivity) (by positivity)) hR_int
  have hshift_lim := tendsto_comp_add_div_rpow (hlim R hR_pos) (η / 2)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hshift_lim.eventually (gt_mem_nhds (by linarith : c < c + ε / 4))] with T hT hT_int
  have hTl_pos : 0 < T ^ l := Real.rpow_pos_of_pos hT l
  have hsub_set : Icc T (T + η) ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le hT hx.1
  have hmono_set : (∫ x in Icc T (T + η),
      Real.exp (-a * x) * S x * tauberianKernelScale R (T + η / 2 - x)) ≤
      ∫ x in Ioi 0, Real.exp (-a * x) * S x * tauberianKernelScale R (T + η / 2 - x) := by
    refine setIntegral_mono_set (hconv R hR_pos (T + η / 2)) ?_ hsub_set.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (hS_nonneg x (le_of_lt hx)))
      (tauberianKernelScale_nonneg hR_pos.le _)
  have hlow_Icc : Real.exp (-a * η) * (Real.exp (-a * T) * S T) *
      (∫ v in Icc (-(η / 2)) (η / 2), tauberianKernelScale R v) ≤
      ∫ x in Icc T (T + η),
        Real.exp (-a * x) * S x * tauberianKernelScale R (T + η / 2 - x) := by
    rw [← setIntegral_tauberianKernelScale_Icc_shift R T η hη_pos.le, ← integral_const_mul]
    refine setIntegral_mono_on
      (((continuous_tauberianKernelScale R).comp
        (continuous_const.sub continuous_id)).integrableOn_Icc.const_mul _)
      ((hconv R hR_pos (T + η / 2)).mono_set hsub_set) measurableSet_Icc fun x hx ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (tauberianKernelScale_nonneg hR_pos.le _)
    have hSx : S T ≤ S x := hS_mono (mem_Ici.mpr hT.le) (mem_Ici.mpr (hT.le.trans hx.1)) hx.1
    have hexpx : Real.exp (-a * η) * Real.exp (-a * T) ≤ Real.exp (-a * x) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hx.2])
    simpa only [mul_assoc] using
      mul_le_mul hexpx hSx (hS_nonneg T (mem_Ici.mpr hT.le)) (Real.exp_pos _).le
  have hdiv_le : Real.exp (-a * η) * (Real.exp (-a * T) * S T / T ^ l) *
      (∫ v in Icc (-(η / 2)) (η / 2), tauberianKernelScale R v) ≤
      (∫ x in Ioi 0, Real.exp (-a * x) * S x * tauberianKernelScale R (T + η / 2 - x)) /
        T ^ l :=
    (le_of_eq (by ring)).trans (div_le_div_of_nonneg_right (hlow_Icc.trans hmono_set) hTl_pos.le)
  have hstep1 : Real.exp (-a * T) * S T / T ^ l *
      (∫ v in Icc (-(η / 2)) (η / 2), tauberianKernelScale R v) < c + ε / 2 := by
    have h3 := mul_lt_mul_of_pos_left (lt_of_le_of_lt hdiv_le hT_int) (Real.exp_pos (a * η))
    have hexp_cancel : Real.exp (a * η) *
        (Real.exp (-a * η) * (Real.exp (-a * T) * S T / T ^ l) *
          (∫ v in Icc (-(η / 2)) (η / 2), tauberianKernelScale R v)) =
        Real.exp (-a * T) * S T / T ^ l *
          (∫ v in Icc (-(η / 2)) (η / 2), tauberianKernelScale R v) := by
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
    exact lt_trans (hexp_cancel ▸ h3) hη_lt
  have hstep2 : (c + ε / 2) / (∫ v in Icc (-(η / 2)) (η / 2), tauberianKernelScale R v) < c + ε :=
    (div_lt_iff₀ hI_pos).mpr ((div_lt_iff₀ (by positivity)).mp hR_int |>.trans_eq (mul_comm _ _))
  exact lt_trans ((lt_div_iff₀ hI_pos).mpr hstep1) hstep2

private lemma tendsto_initial_segment_tauberianKernelScale_div_rpow
    {l R η T₀ M₀ C_dec : ℝ} (hR_pos : 0 < R) (hη1 : η < 1) (hT₀_ge : 1 ≤ T₀)
    (hM₀ : 0 ≤ M₀) (hC_dec_pos : 0 < C_dec) :
    Tendsto (fun T : ℝ ↦
      M₀ * T₀ * R * C_dec * (1 + R * (T - η / 2 - T₀)) ^ (-(|l| + 2)) / T ^ l) atTop (𝓝 0) := by
  have hdom : Tendsto (fun T : ℝ ↦
      M₀ * T₀ * R * C_dec * (2 / R) ^ (|l| + 2) * T ^ (-2 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).const_mul _
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_ge_atTop (2 * T₀ + 2)] with T hT
  have hT_pos : 0 < T := by linarith
  have hRsub_pos : 0 < R * (T - η / 2 - T₀) := mul_pos hR_pos (by linarith)
  rw [Real.norm_of_nonneg (by positivity)]
  have hk_pow := one_add_mul_rpow_neg_le hR_pos hT_pos (by linarith : T / 2 ≤ T - η / 2 - T₀)
    (by positivity : 0 ≤ |l| + 2)
  have hTl_inv : (T ^ l)⁻¹ ≤ T ^ |l| := by
    rw [← Real.rpow_neg hT_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_abs l)
  calc
    M₀ * T₀ * R * C_dec * (1 + R * (T - η / 2 - T₀)) ^ (-(|l| + 2)) / T ^ l ≤
        M₀ * T₀ * R * C_dec * ((2 / R) ^ (|l| + 2) * T ^ (-(|l| + 2))) * T ^ |l| := by
        rw [div_eq_mul_inv]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hk_pow (by positivity)) hTl_inv
          (by positivity) (by positivity)
    _ = M₀ * T₀ * R * C_dec * (2 / R) ^ (|l| + 2) * (T ^ (-(|l| + 2)) * T ^ |l|) := by ring
    _ = M₀ * T₀ * R * C_dec * (2 / R) ^ (|l| + 2) * T ^ (-2 : ℝ) := by
        congr 1; rw [← Real.rpow_add hT_pos]; congr 1; ring

private lemma eventually_sdiff_tauberianKernelScale_lt {f : ℝ → ℝ} {l c R η T₀ M₀ ε : ℝ}
    (hl : -1 < l) (hc : 0 ≤ c) (hR_pos : 0 < R) (hη0 : 0 < η) (hη1 : η < 1)
    (hT₀_ge : 1 ≤ T₀) (hM₀ : 0 ≤ M₀) (hε : 0 < ε)
    (hR_int : 1 - ε / (6 * (c + 1)) < ∫ v in Icc (-(η / 2)) (η / 2), tauberianKernelScale R v)
    (hf_int : ∀ T : ℝ, IntegrableOn (fun x : ℝ ↦ f x * tauberianKernelScale R (T - x)) (Ioi 0))
    (hf_bound : ∀ x ∈ Ioi (0 : ℝ), f x ≤ indicator (Ioc 0 T₀) (fun _ ↦ M₀) x + (c + 1) * x ^ l) :
    ∀ᶠ T in atTop,
      (∫ x in Ioi 0 \ Icc (T - η) T, f x * tauberianKernelScale R (T - η / 2 - x)) / T ^ l <
        ε / 6 + ε / 6 := by
  let I_R : ℝ := ∫ v in Icc (-(η / 2)) (η / 2), tauberianKernelScale R v
  obtain ⟨C_dec, hC_dec_pos, hC_dec⟩ := tauberianKernel_decay (|l| + 2)
  have hinit_lim := tendsto_initial_segment_tauberianKernelScale_div_rpow
    (l := l) hR_pos hη1 hT₀_ge hM₀ hC_dec_pos
  have hmodel_shift : Tendsto (fun T : ℝ ↦
      (∫ x in Ioi 0, x ^ l * tauberianKernelScale R (T - η / 2 - x)) / T ^ l) atTop (𝓝 1) := by
    refine (tendsto_comp_add_div_rpow
      (tendsto_rpow_tauberianKernelScale_div_rpow hl hR_pos) (-(η / 2))).congr fun T ↦ ?_
    rw [← sub_eq_add_neg T (η / 2)]
  have hmin_lim : Tendsto (fun T : ℝ ↦ min 1 (((T + -η) / T) ^ l)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).min (tendsto_add_const_div_rpow (-η) l)
  have hcompl_lim : Tendsto (fun T : ℝ ↦ (c + 1) *
      ((∫ x in Ioi 0, x ^ l * tauberianKernelScale R (T - η / 2 - x)) / T ^ l -
        min 1 (((T + -η) / T) ^ l) * I_R)) atTop (𝓝 ((c + 1) * (1 - I_R))) := by
    simpa only [one_mul] using (hmodel_shift.sub (hmin_lim.mul_const I_R)).const_mul (c + 1)
  have hcompl_bd : (c + 1) * (1 - I_R) < ε / 6 := by
    have h1 : 1 - I_R < ε / (6 * (c + 1)) := by dsimp only [I_R]; linarith [hR_int]
    exact (mul_lt_mul_of_pos_left h1 (by positivity)).trans_eq
      (by field_simp [(by positivity : (c + 1) ≠ 0)])
  filter_upwards [eventually_ge_atTop (2 * T₀ + 2),
    hinit_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 6)),
    hcompl_lim.eventually (gt_mem_nhds hcompl_bd)] with T hT_large hinit_lt hcompl_lt
  have hT_pos : 0 < T := by linarith
  have hTl_pos : 0 < T ^ l := Real.rpow_pos_of_pos hT_pos l
  have hs_core : Icc (T - η) T ⊆ Ioi 0 := fun x hx ↦ mem_Ioi.mpr (by linarith [hx.1])
  let D : Set ℝ := Ioi 0 \ Icc (T - η) T
  have hD_meas : MeasurableSet D := measurableSet_Ioi.diff measurableSet_Icc
  have hint_ind : IntegrableOn (fun x ↦ indicator (Ioc 0 T₀) (fun _ ↦ M₀) x *
      tauberianKernelScale R (T - η / 2 - x)) D := by
    have h1 : Integrable (fun x ↦ M₀ * tauberianKernelScale R (T - η / 2 - x)) :=
      ((integrable_tauberianKernelScale hR_pos).comp_sub_left (T - η / 2)).const_mul _
    refine (h1.integrableOn (s := D)).mono'
      (((measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable).mul
        (((continuous_tauberianKernelScale R).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable)) ?_
    filter_upwards with x
    by_cases hx : x ∈ Ioc 0 T₀
    · rw [indicator_of_mem hx,
        Real.norm_of_nonneg (mul_nonneg hM₀ (tauberianKernelScale_nonneg hR_pos.le _))]
    · rw [indicator_of_notMem hx, zero_mul, norm_zero]
      exact mul_nonneg hM₀ (tauberianKernelScale_nonneg hR_pos.le _)
  have hint_pow : IntegrableOn
      (fun x ↦ (c + 1) * x ^ l * tauberianKernelScale R (T - η / 2 - x)) D :=
    (((integrableOn_rpow_mul_tauberianKernelScale hl R (T - η / 2)).mono_set
      sdiff_subset).const_mul (c + 1)).congr
      (ae_restrict_of_forall_mem hD_meas fun x _ ↦ by ring)
  have hdom_D : (∫ x in D, f x * tauberianKernelScale R (T - η / 2 - x)) ≤
      (∫ x in D, indicator (Ioc 0 T₀) (fun _ ↦ M₀) x *
        tauberianKernelScale R (T - η / 2 - x)) +
      ∫ x in D, (c + 1) * x ^ l * tauberianKernelScale R (T - η / 2 - x) := by
    rw [← integral_add hint_ind hint_pow]
    refine setIntegral_mono_on ((hf_int (T - η / 2)).mono_set sdiff_subset)
      (hint_ind.add hint_pow) hD_meas fun x hx ↦ ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (hf_bound x hx.1) (tauberianKernelScale_nonneg hR_pos.le _)
  have hp1 : (∫ x in D, indicator (Ioc 0 T₀) (fun _ ↦ M₀) x *
      tauberianKernelScale R (T - η / 2 - x)) / T ^ l < ε / 6 := by
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ hTl_pos.le) hinit_lt
    have hsub_T₀ : Ioc 0 T₀ ⊆ D := fun x hx ↦ ⟨hx.1, fun hmem ↦ by linarith [hx.2, hmem.1]⟩
    have heq_D : (∫ x in D, indicator (Ioc 0 T₀) (fun _ ↦ M₀) x *
        tauberianKernelScale R (T - η / 2 - x)) =
        ∫ x in Ioc 0 T₀, M₀ * tauberianKernelScale R (T - η / 2 - x) := by
      rw [← integral_indicator hD_meas, ← integral_indicator measurableSet_Ioc]
      congr 1 with x
      by_cases hx : x ∈ Ioc 0 T₀
      · simp [hx, hsub_T₀ hx]
      · by_cases hxD : x ∈ D <;> simp [hx, hxD]
    rw [heq_D]
    have hconst_bd : ∀ x ∈ Ioc 0 T₀, M₀ * tauberianKernelScale R (T - η / 2 - x) ≤
        M₀ * R * C_dec * (1 + R * (T - η / 2 - T₀)) ^ (-(|l| + 2)) := fun x hx ↦ by
      rw [tauberianKernelScale_apply]
      have h2 := rpow_neg_one_add_abs_mul_le hR_pos.le (by linarith : 0 ≤ T - η / 2 - T₀)
        (by linarith [hx.2] : T - η / 2 - T₀ ≤ T - η / 2 - x) (by positivity : 0 ≤ |l| + 2)
      have hk := (hC_dec _).trans (mul_le_mul_of_nonneg_left h2 hC_dec_pos.le)
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk hR_pos.le) hM₀).trans_eq
        (by ring)
    have hint_M : IntegrableOn (fun x ↦ M₀ * tauberianKernelScale R (T - η / 2 - x)) (Ioc 0 T₀) :=
      (continuous_const.mul ((continuous_tauberianKernelScale R).comp
        (continuous_const.sub continuous_id))).integrableOn_Ioc
    have hmono := setIntegral_mono_on hint_M
      (integrableOn_const (μ := volume) (hs := by simp)) measurableSet_Ioc hconst_bd
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), sub_zero,
      smul_eq_mul] at hmono
    exact hmono.trans_eq (by ring)
  have hp2 : (∫ x in D, (c + 1) * x ^ l * tauberianKernelScale R (T - η / 2 - x)) / T ^ l <
      ε / 6 := by
    refine lt_of_le_of_lt ?_ hcompl_lt
    have hm_int := integrableOn_rpow_mul_tauberianKernelScale hl R (T - η / 2)
    have hdiff_eq : (∫ x in D, x ^ l * tauberianKernelScale R (T - η / 2 - x)) =
        (∫ x in Ioi 0, x ^ l * tauberianKernelScale R (T - η / 2 - x)) -
          ∫ x in Icc (T - η) T, x ^ l * tauberianKernelScale R (T - η / 2 - x) := by
      have hu := setIntegral_union disjoint_sdiff_self_right hD_meas
        (hm_int.mono_set hs_core) (hm_int.mono_set sdiff_subset)
      rw [union_sdiff_cancel hs_core] at hu; linarith
    have hcore_pow : min 1 (((T + -η) / T) ^ l) * I_R ≤
        (∫ x in Icc (T - η) T, x ^ l * tauberianKernelScale R (T - η / 2 - x)) / T ^ l := by
      have hchg : (∫ x in Icc (T - η) T, tauberianKernelScale R (T - η / 2 - x)) = I_R := by
        simpa [sub_add_cancel, show T - η + η / 2 = T - η / 2 by ring] using
          setIntegral_tauberianKernelScale_Icc_shift R (T - η) η hη0.le
      rw [← hchg, ← integral_const_mul, ← integral_div]
      refine setIntegral_mono_on
        (((continuous_tauberianKernelScale R).comp
          (continuous_const.sub continuous_id)).integrableOn_Icc.const_mul _)
        ((hm_int.mono_set hs_core).div_const _) measurableSet_Icc fun x hx ↦ ?_
      rw [mul_div_right_comm, ← Real.div_rpow (le_of_lt (hs_core hx)) hT_pos.le]
      refine mul_le_mul_of_nonneg_right ?_ (tauberianKernelScale_nonneg hR_pos.le _)
      rcases le_or_gt 0 l with hl0 | hl0
      · exact (min_le_right _ _).trans (by
          rw [← sub_eq_add_neg]
          exact Real.rpow_le_rpow (div_nonneg (by linarith) hT_pos.le)
            ((div_le_div_iff_of_pos_right hT_pos).mpr hx.1) hl0)
      · exact (min_le_left _ _).trans
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
            (div_pos (hs_core hx) hT_pos) ((div_le_one hT_pos).mpr hx.2) hl0.le)
    simp_rw [mul_assoc]
    rw [integral_const_mul, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hdiff_eq, sub_div]; linarith
  have hdiv_D := div_le_div_of_nonneg_right hdom_D hTl_pos.le
  rw [add_div] at hdiv_D; linarith

/-- Eventual lower bound in the Tauberian convolution extraction principle: under $\Psi_R$
convolution convergence to $c \ge 0$, $B < \mathrm{e}^{-a T} S(T) / T^l$ eventually as
$T \to +\infty$ for every $B < c$. -/
theorem eventually_gt_of_tauberianKernelScale_tendsto {S : ℝ → ℝ} {a l c : ℝ}
    (ha : 0 < a) (hl : -1 < l) (hS_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ S x)
    (hS_mono : MonotoneOn S (Ici 0)) (hc : 0 ≤ c)
    (hconv : ∀ R > 0, ∀ T : ℝ,
      IntegrableOn (fun x : ℝ ↦ Real.exp (-a * x) * S x * tauberianKernelScale R (T - x))
        (Ioi 0))
    (hlim : ∀ R > 0, Tendsto (fun T : ℝ ↦
      (∫ x in Ioi 0, Real.exp (-a * x) * S x * tauberianKernelScale R (T - x)) / T ^ l)
      atTop (𝓝 c))
    {B : ℝ} (hB : B < c) :
    ∀ᶠ T in atTop, B < Real.exp (-a * T) * S T / T ^ l := by
  by_cases hB0 : B < 0
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact lt_of_lt_of_le hB0 (div_nonneg
      (mul_nonneg (Real.exp_pos _).le (hS_nonneg T (mem_Ici.mpr hT.le)))
      (Real.rpow_pos_of_pos hT l).le)
  · push Not at hB0
    set ε := c - B
    have hε : 0 < ε := sub_pos.mpr hB
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
      ((eventually_lt_of_tauberianKernelScale_tendsto ha hS_nonneg hS_mono hc hconv hlim
        one_pos).and (eventually_ge_atTop (1 : ℝ)))
    have hT₀_ge : 1 ≤ T₀ := (hT₀ T₀ le_rfl).2
    have hST₀ : 0 ≤ S T₀ := hS_nonneg T₀ (mem_Ici.mpr (by linarith))
    have hf_bound : ∀ x ∈ Ioi (0 : ℝ),
        Real.exp (-a * x) * S x ≤ indicator (Ioc 0 T₀) (fun _ ↦ S T₀) x + (c + 1) * x ^ l := by
      intro x hx
      rcases le_or_gt x T₀ with hxT₀ | hxT₀
      · rw [indicator_of_mem (s := Ioc 0 T₀) ⟨hx, hxT₀⟩]
        have h1 : Real.exp (-a * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hx])
        have h2 : S x ≤ S T₀ := hS_mono (mem_Ici.mpr hx.le) (mem_Ici.mpr (by linarith)) hxT₀
        have h3 := mul_le_mul h1 h2 (hS_nonneg x (mem_Ici.mpr hx.le)) zero_le_one
        linarith [show 0 ≤ (c + 1) * x ^ l from mul_nonneg (by positivity)
          (Real.rpow_pos_of_pos hx l).le]
      · rw [indicator_of_notMem (s := Ioc 0 T₀) (fun h ↦ not_le_of_gt hxT₀ h.2), zero_add]
        exact le_of_lt ((div_lt_iff₀ (Real.rpow_pos_of_pos hx l)).mp (hT₀ x hxT₀.le).1)
    have hcont_eta : ContinuousAt (fun η : ℝ ↦ Real.exp (-a * η) * (c - ε / 2)) 0 := by fun_prop
    have heta_val : B < Real.exp (-a * 0) * (c - ε / 2) := by
      simp only [mul_zero, Real.exp_zero, one_mul]; dsimp only [ε]; linarith
    obtain ⟨η, ⟨hη0, hη1⟩, hη_gt⟩ :
        ∃ η ∈ Ioo (0 : ℝ) 1, B < Real.exp (-a * η) * (c - ε / 2) := by
      obtain ⟨η, h1, h2⟩ := (((hcont_eta.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).eventually (lt_mem_nhds heta_val)).and
        (Ioo_mem_nhdsGT zero_lt_one)).exists
      exact ⟨η, h2, h1⟩
    obtain ⟨R, hR_pos, hR_int⟩ : ∃ R > 0,
        1 - ε / (6 * (c + 1)) < ∫ v in Icc (-(η / 2)) (η / 2), tauberianKernelScale R v := by
      have hlt1 : 1 - ε / (6 * (c + 1)) < 1 := sub_lt_self 1 (by positivity)
      obtain ⟨R, h1, h2⟩ := (((tendsto_setIntegral_tauberianKernelScale_Icc
        (half_pos hη0)).eventually (lt_mem_nhds hlt1)).and (eventually_gt_atTop (0 : ℝ))).exists
      exact ⟨R, h2, h1⟩
    have hshift_lim : Tendsto (fun T : ℝ ↦
        (∫ x in Ioi 0, Real.exp (-a * x) * S x * tauberianKernelScale R (T - η / 2 - x)) /
          T ^ l) atTop (𝓝 c) := by
      refine (tendsto_comp_add_div_rpow (hlim R hR_pos) (-(η / 2))).congr fun T ↦ ?_
      rw [← sub_eq_add_neg T (η / 2)]
    filter_upwards [eventually_ge_atTop (2 * T₀ + 2),
      eventually_sdiff_tauberianKernelScale_lt hl hc hR_pos hη0 hη1 hT₀_ge hST₀ hε hR_int
        (hconv R hR_pos) hf_bound,
      hshift_lim.eventually (lt_mem_nhds (by linarith : c - ε / 6 < c))]
      with T hT_large hrest_le hmain_gt
    have hT_pos : 0 < T := by linarith
    have hTl_pos : 0 < T ^ l := Real.rpow_pos_of_pos hT_pos l
    let g : ℝ → ℝ := fun x ↦ Real.exp (-a * x) * S x * tauberianKernelScale R (T - η / 2 - x)
    have hg_int : IntegrableOn g (Ioi 0) := hconv R hR_pos (T - η / 2)
    have hs_core : Icc (T - η) T ⊆ Ioi 0 := fun x hx ↦ mem_Ioi.mpr (by linarith [hx.1])
    have hsplit_eq : (∫ x in Ioi 0, g x) =
        (∫ x in Icc (T - η) T, g x) + ∫ x in Ioi 0 \ Icc (T - η) T, g x := by
      rw [← setIntegral_union disjoint_sdiff_self_right
        (measurableSet_Ioi.diff measurableSet_Icc) (hg_int.mono_set hs_core)
        (hg_int.mono_set sdiff_subset), union_sdiff_cancel hs_core]
    have hcore_le : (∫ x in Icc (T - η) T, g x) / T ^ l ≤
        Real.exp (a * η) * (Real.exp (-a * T) * S T / T ^ l) := by
      have h1 : (∫ x in Icc (T - η) T, g x) ≤
          ∫ x in Icc (T - η) T, Real.exp (a * η) * (Real.exp (-a * T) * S T) *
            tauberianKernelScale R (T - η / 2 - x) := by
        refine setIntegral_mono_on (hg_int.mono_set hs_core)
          (((continuous_tauberianKernelScale R).comp
            (continuous_const.sub continuous_id)).integrableOn_Icc.const_mul _)
          measurableSet_Icc fun x hx ↦ ?_
        refine mul_le_mul_of_nonneg_right ?_ (tauberianKernelScale_nonneg hR_pos.le _)
        have hSx : S x ≤ S T :=
          hS_mono (mem_Ici.mpr (le_of_lt (hs_core hx))) (mem_Ici.mpr hT_pos.le) hx.2
        have hexpx : Real.exp (-a * x) ≤ Real.exp (a * η) * Real.exp (-a * T) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hx.1])
        simpa only [mul_assoc] using
          mul_le_mul hexpx hSx (hS_nonneg x (mem_Ici.mpr (le_of_lt (hs_core hx)))) (by positivity)
      rw [integral_const_mul] at h1
      have h2 : (∫ x in Icc (T - η) T, g x) ≤ Real.exp (a * η) * (Real.exp (-a * T) * S T) := by
        refine h1.trans ((mul_le_mul_of_nonneg_left
          (setIntegral_le_integral
            ((integrable_tauberianKernelScale hR_pos).comp_sub_left (T - η / 2))
            (Eventually.of_forall fun x ↦ tauberianKernelScale_nonneg hR_pos.le _))
          (mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le
            (hS_nonneg T (mem_Ici.mpr hT_pos.le))))).trans_eq ?_)
        rw [integral_sub_left_eq_self (tauberianKernelScale R) volume (T - η / 2),
          integral_tauberianKernelScale hR_pos, mul_one]
      simpa only [mul_div_assoc] using div_le_div_of_nonneg_right h2 hTl_pos.le
    have htot_eq : (∫ x in Ioi 0, g x) / T ^ l =
        (∫ x in Icc (T - η) T, g x) / T ^ l + (∫ x in Ioi 0 \ Icc (T - η) T, g x) / T ^ l := by
      rw [hsplit_eq, add_div]
    have hmul_gt := mul_lt_mul_of_pos_left
      (by linarith : c - ε / 2 < Real.exp (a * η) * (Real.exp (-a * T) * S T / T ^ l))
      (Real.exp_pos (-a * η))
    have hexp_cancel :
        Real.exp (-a * η) * (Real.exp (a * η) * (Real.exp (-a * T) * S T / T ^ l)) =
          Real.exp (-a * T) * S T / T ^ l := by
      rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
    exact lt_trans hη_gt (hexp_cancel ▸ hmul_gt)

/-- General Tauberian extraction from $\Psi_R$-convolutions: if $S \ge 0$ is non-decreasing on
$[0, \infty)$, $a > 0$, $l > -1$, $c \ge 0$, and $\frac{1}{T^l} \int_0^\infty \mathrm{e}^{-a x}
S(x) \Psi_R(T - x)\,\mathrm{d}x \to c$ as $T \to +\infty$ for every $R > 0$, then
$\lim_{T \to +\infty} \frac{S(T)}{T^l \mathrm{e}^{a T}} = c$. -/
theorem tendsto_div_rpow_of_tauberianKernelScale_tendsto {S : ℝ → ℝ} {a l c : ℝ}
    (ha : 0 < a) (hl : -1 < l) (hS_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ S x)
    (hS_mono : MonotoneOn S (Ici 0)) (hc : 0 ≤ c)
    (hconv : ∀ R > 0, ∀ T : ℝ,
      IntegrableOn (fun x : ℝ ↦ Real.exp (-a * x) * S x * tauberianKernelScale R (T - x))
        (Ioi 0))
    (hlim : ∀ R > 0, Tendsto (fun T : ℝ ↦
      (∫ x in Ioi 0, Real.exp (-a * x) * S x * tauberianKernelScale R (T - x)) / T ^ l)
      atTop (𝓝 c)) :
    Tendsto (fun T : ℝ ↦ S T / (T ^ l * Real.exp (a * T))) atTop (𝓝 c) := by
  have heq : (fun T : ℝ ↦ S T / (T ^ l * Real.exp (a * T))) =ᶠ[atTop]
      fun T : ℝ ↦ Real.exp (-a * T) * S T / T ^ l := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _
    rw [div_mul_eq_div_div, div_eq_mul_inv _ (Real.exp (a * T)), ← Real.exp_neg, neg_mul]; ring
  rw [tendsto_congr' heq, tendsto_order]
  exact ⟨fun B hB ↦ eventually_gt_of_tauberianKernelScale_tendsto ha hl hS_nonneg hS_mono hc
      hconv hlim hB,
    fun B hB ↦ by
      simpa only [add_sub_cancel] using
        eventually_lt_of_tauberianKernelScale_tendsto ha hS_nonneg hS_mono hc hconv hlim
          (sub_pos.mpr hB)⟩



/-- Residue non-negativity for simple boundary poles of Laplace transforms of non-negative
densities: if $S \ge 0$ on $(0, \infty)$, $\delta > 0$, $x \mapsto \mathrm{e}^{-\sigma x} S(x)$ is
integrable on $(0, \infty)$ for all $\sigma \in (a, a + \delta)$, and
$\int_0^\infty S(x) \mathrm{e}^{-s x}\,\mathrm{d}x - \frac{A}{s - a} = g(s)$ on
$a < \mathrm{Re}\,s \le a + \delta$ with $g$ continuous on
$\{a \le \mathrm{Re}\,s \le a + \delta\}$, then $A \ge 0$. -/
theorem nonneg_of_wiener_ikehara_monotoneOn {S : ℝ → ℝ} {a δ A : ℝ} {g : ℂ → ℂ}
    (hδ : 0 < δ) (hS_nonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ S x)
    (hS_int : ∀ σ ∈ Ioo a (a + δ), IntegrableOn (fun x : ℝ ↦ Real.exp (-σ * x) * S x) (Ioi 0))
    (hg_cont : ContinuousOn g {s : ℂ | a ≤ s.re ∧ s.re ≤ a + δ})
    (hg_eq : ∀ s : ℂ, a < s.re → s.re ≤ a + δ →
      (∫ x : ℝ in Ioi 0, (S x : ℂ) * Complex.exp (-s * x)) - (A : ℂ) / (s - a) = g s) :
    0 ≤ A := by
  let Q : ℂ → ℂ := fun z ↦ g (a + z)
  have hQ_cont : ContinuousOn Q {z : ℂ | 0 ≤ z.re ∧ z.re ≤ δ} :=
    hg_cont.comp (continuous_const.add continuous_id).continuousOn fun z hz ↦ by
      have hre : ((a : ℂ) + z).re = a + z.re := by simp
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  let σ : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 2)
  have hσ_mem : ∀ n : ℕ, σ n ∈ Ioo 0 δ := fun n ↦
    ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hσ_lim : Tendsto σ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa only [σ, Function.comp_def, div_eq_mul_inv, mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1)
  have hQ_lim : Tendsto (fun n : ℕ ↦ σ n * (Q (σ n)).re) atTop (𝓝 0) := by
    have h0_mem : (0 : ℂ) ∈ {z : ℂ | 0 ≤ z.re ∧ z.re ≤ δ} := ⟨by simp, by simp [hδ.le]⟩
    have hseq : Tendsto (fun n : ℕ ↦ (σ n : ℂ)) atTop
        (𝓝[{z : ℂ | 0 ≤ z.re ∧ z.re ≤ δ}] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa only [Function.comp_def, Complex.ofReal_zero] using
          (Complex.continuous_ofReal.tendsto 0).comp hσ_lim,
        Eventually.of_forall fun n ↦ ⟨by simp [(hσ_mem n).1.le], by simp [(hσ_mem n).2.le]⟩⟩
    have hc := (Complex.continuous_re.tendsto _).comp ((hQ_cont 0 h0_mem).tendsto.comp hseq)
    simpa only [Function.comp_def, zero_mul] using hσ_lim.mul hc
  have hlimA : Tendsto (fun n : ℕ ↦ A + σ n * (Q (σ n)).re) atTop (𝓝 A) := by
    simpa only [add_zero] using tendsto_const_nhds.add hQ_lim
  refine ge_of_tendsto' hlimA fun n ↦ ?_
  have hsn := hσ_mem n
  have hs_eq := hg_eq (a + σ n) (by simp [hsn.1]) (by simp [hsn.2.le])
  have hsub : (a : ℂ) + (σ n : ℂ) - a = (σ n : ℂ) := by ring
  rw [hsub, sub_eq_iff_eq_add] at hs_eq
  have hint_real : (∫ x : ℝ in Ioi 0, (S x : ℂ) * Complex.exp (-((a : ℂ) + σ n) * x)) =
      ((∫ x in Ioi 0, Real.exp (-(a + σ n) * x) * S x : ℝ) : ℂ) := by
    have hcomm := (Complex.ofRealCLM.integral_comp_comm
      (hS_int (a + σ n) ⟨by linarith [hsn.1], by linarith [hsn.2]⟩)).symm
    simp_rw [Complex.ofRealCLM_apply] at hcomm
    rw [hcomm]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp only [Complex.ofReal_mul, Complex.ofReal_exp, mul_comm (S x : ℂ)]
    congr 2; push_cast; ring
  rw [hint_real] at hs_eq
  have hmul := congr_arg (fun z : ℂ ↦ ((σ n : ℂ) * z).re) hs_eq
  have hσ_ne : (σ n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsn.1.ne'
  change ((σ n : ℂ) * ↑(∫ x in Ioi 0, Real.exp (-(a + σ n) * x) * S x)).re =
    ((σ n : ℂ) * (g (↑a + ↑(σ n)) + ↑A / ↑(σ n))).re at hmul
  rw [← Complex.ofReal_mul, Complex.ofReal_re, mul_add, mul_div_cancel₀ _ hσ_ne,
    Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul] at hmul
  have hint_nn : 0 ≤ σ n * ∫ x in Ioi 0, Real.exp (-(a + σ n) * x) * S x :=
    mul_nonneg hsn.1.le (setIntegral_nonneg measurableSet_Ioi fun x hx ↦
      mul_nonneg (Real.exp_pos _).le (hS_nonneg x hx))
  dsimp only [Q]
  linarith

private lemma tendsto_intervalIntegral_fourier_atTop_of_intervalIntegrable {R : ℝ} (hR : 0 < R)
    {Φ : ℝ → ℂ} (hΦ : IntervalIntegrable Φ volume (-R) R) :
    Tendsto (fun T : ℝ ↦
      ∫ u in (-R)..R, Φ u * Complex.exp (2 * Real.pi * Complex.I * u * T)) atTop (𝓝 0) := by
  have hle : -R ≤ R := by linarith
  let ψ : ℝ → ℂ := indicator (Ioc (-R) R) Φ
  have hψ : Integrable ψ :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hΦ)
  have hrl_cocomp : Tendsto (fun w : ℝ ↦ ∫ v : ℝ, Real.fourierChar (-⟪v, w⟫) • ψ v)
      (cocompact ℝ) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨g, hg_supp, hfg, hg_cont, -⟩ :=
      hψ.exists_hasCompactSupport_integral_sub_le (div_pos hε two_pos)
    refine ((Metric.tendsto_nhds.mp
        (tendsto_integral_exp_inner_smul_cocompact_of_continuous_compact_support
          hg_cont hg_supp)) _ (div_pos hε two_pos)).mp (Eventually.of_forall fun w hI ↦ ?_)
    rw [dist_eq_norm] at hI ⊢
    have hsub : ‖(∫ v : ℝ, Real.fourierChar (-⟪v, w⟫) • ψ v) -
        ∫ v : ℝ, Real.fourierChar (-⟪v, w⟫) • g v‖ ≤ ε / 2 := by
      refine le_trans ?_ hfg
      simp_rw [← integral_sub ((Real.fourierIntegral_convergent_iff w).2 hψ)
        ((Real.fourierIntegral_convergent_iff w).2
          (hg_cont.integrable_of_hasCompactSupport hg_supp)),
        ← smul_sub, ← Pi.sub_apply]
      exact Real.norm_fourier_le_integral_norm (ψ - g) w
    have hlt := add_lt_add_of_le_of_lt hsub hI
    rw [add_halves] at hlt
    refine ((le_of_eq ?_).trans (norm_add_le _ _)).trans_lt hlt
    simp only [sub_zero, sub_add_cancel]
  have hcocomp : Tendsto (fun T : ℝ ↦ -T) atTop (cocompact ℝ) := by
    rw [cocompact_eq_atBot_atTop]
    exact tendsto_neg_atTop_atBot.mono_right le_sup_left
  refine (hrl_cocomp.comp hcocomp).congr fun T ↦ ?_
  dsimp only [Function.comp_def]
  rw [intervalIntegral.integral_of_le hle, ← integral_indicator measurableSet_Ioc]
  congr 1 with u
  by_cases hu : u ∈ Ioc (-R) R
  · simp only [ψ, indicator_of_mem hu, RCLike.inner_apply, conj_trivial, Circle.smul_def,
      Real.fourierChar_apply, smul_eq_mul, mul_comm (Φ u)]
    congr 2
    push_cast
    ring
  · simp [ψ, indicator_of_notMem hu]

/-- **Classical Wiener–Ikehara Tauberian Theorem** (strip version): let $S : \mathbb{R} \to
\mathbb{R}$ be non-negative and non-decreasing on $[0, \infty)$, and let $a > 0$, $\delta > 0$,
and $A \in \mathbb{R}$. Suppose $x \mapsto \mathrm{e}^{-\sigma x} S(x)$ is integrable on
$(0, \infty)$ for all $\sigma \in (a, a + \delta)$, and $g : \mathbb{C} \to \mathbb{C}$ is
continuous on $\{s \in \mathbb{C} \mid a \le \mathrm{Re}\,s \le a + \delta\}$ with
$\int_0^\infty S(x) \mathrm{e}^{-s x}\,\mathrm{d}x - \frac{A}{s - a} = g(s)$ for all
$a < \mathrm{Re}\,s \le a + \delta$.
Then $\lim_{T \to +\infty} \mathrm{e}^{-a T} S(T) = A$. -/
theorem wiener_ikehara_monotoneOn {S : ℝ → ℝ} {a δ A : ℝ} {g : ℂ → ℂ}
    (ha : 0 < a) (hδ : 0 < δ) (hS_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ S x)
    (hS_mono : MonotoneOn S (Ici 0))
    (hS_int : ∀ σ ∈ Ioo a (a + δ), IntegrableOn (fun x : ℝ ↦ Real.exp (-σ * x) * S x) (Ioi 0))
    (hg_cont : ContinuousOn g {s : ℂ | a ≤ s.re ∧ s.re ≤ a + δ})
    (hg_eq : ∀ s : ℂ, a < s.re → s.re ≤ a + δ →
      (∫ x : ℝ in Ioi 0, (S x : ℂ) * Complex.exp (-s * x)) - (A : ℂ) / (s - a) = g s) :
    Tendsto (fun T : ℝ ↦ Real.exp (-a * T) * S T) atTop (𝓝 A) := by
  have hA_nonneg : 0 ≤ A := nonneg_of_wiener_ikehara_monotoneOn hδ
    (fun x hx ↦ hS_nonneg x (mem_Ici.mpr hx.le)) hS_int hg_cont hg_eq
  let f : ℝ → ℝ := fun x ↦ Real.exp (-a * x) * S x
  have hf_int : ∀ σ ∈ Ioo 0 δ, IntegrableOn (fun x : ℝ ↦ Real.exp (-σ * x) * f x) (Ioi 0) := by
    intro σ hσ
    refine (hS_int (a + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩).congr_fun (fun x _ ↦ ?_)
      measurableSet_Ioi
    dsimp only [f]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  let Q : ℂ → ℂ := fun z ↦ g (a + z)
  have hQ_cont : ContinuousOn Q {z : ℂ | 0 ≤ z.re ∧ z.re ≤ δ} :=
    hg_cont.comp (continuous_const.add continuous_id).continuousOn fun z hz ↦ by
      have hre : ((a : ℂ) + z).re = a + z.re := by simp
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have heq_f : ∀ z : ℂ, 0 < z.re → z.re ≤ δ →
      (∫ x : ℝ in Ioi 0, (f x : ℂ) * Complex.exp (-z * x)) =
        (∑ _k ∈ Finset.range 1, (A : ℂ) * Complex.Gamma (1 : ℝ) * z ^ (-((1 : ℝ) : ℂ))) +
          Q z := by
    intro z hz0 hzδ
    have hlap_f : (∫ x : ℝ in Ioi 0, (f x : ℂ) * Complex.exp (-z * x)) =
        ∫ x : ℝ in Ioi 0, (S x : ℂ) * Complex.exp (-((a : ℂ) + z) * x) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      dsimp only [f]
      rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_comm _ (S x : ℂ), mul_assoc,
        ← Complex.exp_add]
      congr 2; push_cast; ring
    have hg_z := hg_eq (a + z) (by simp [hz0]) (by simp [hzδ])
    have hsub : (a : ℂ) + z - a = z := by ring
    rw [hsub, sub_eq_iff_eq_add] at hg_z
    rw [hlap_f, hg_z, Finset.sum_range_one, Complex.ofReal_one, Complex.Gamma_one, mul_one,
      Complex.cpow_neg_one, ← div_eq_mul_inv, add_comm]
  have hf_nn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x := fun x hx ↦
    mul_nonneg (Real.exp_pos _).le (hS_nonneg x (mem_Ici.mpr hx.le))
  have hmain := tendsto_div_rpow_of_tauberianKernelScale_tendsto ha (l := 0) (by norm_num)
    hS_nonneg hS_mono hA_nonneg
    (fun R hR T ↦ integrableOn_tauberianKernelScale_of_sum_rpow_add_boundary
      hδ hf_nn hf_int (fun _ _ ↦ zero_lt_one) hQ_cont heq_f hR T) fun R hR ↦ ?_
  · refine hmain.congr fun T ↦ ?_
    rw [Real.rpow_zero, one_mul, div_eq_mul_inv, ← Real.exp_neg, neg_mul, mul_comm]
  · simp_rw [Real.rpow_zero, div_one]
    have hc_lim : Tendsto (fun T : ℝ ↦
        ((∫ x in Ioi 0, f x * tauberianKernelScale R (T - x) : ℝ) : ℂ)) atTop (𝓝 (A : ℂ)) := by
      have h1 : Tendsto (fun T : ℝ ↦ (A : ℂ) *
          ((∫ x in Ioi 0, x ^ ((1 : ℝ) - 1) * tauberianKernelScale R (T - x) : ℝ) : ℂ))
          atTop (𝓝 (A : ℂ)) := by
        have hp := tendsto_rpow_tauberianKernelScale_div_rpow (β := 0) (by norm_num) hR
        simp only [sub_self, Real.rpow_zero, div_one] at hp ⊢
        simpa using ((Complex.continuous_ofReal.tendsto 1).comp hp).const_mul (A : ℂ)
      have hΦ_cont : Continuous (fun u : ℝ ↦
          tauberianSymbol (u / R) * Q (2 * Real.pi * Complex.I * u)) :=
        (continuous_tauberianSymbol.comp (continuous_id.div_const R)).mul
          (hQ_cont.comp_continuous (by fun_prop) fun u ↦ ⟨by simp, by simp [hδ.le]⟩)
      have h2 : Tendsto (fun T : ℝ ↦
          ∫ u in (-R)..R, tauberianSymbol (u / R) *
            Complex.exp (2 * Real.pi * Complex.I * u * T) *
            Q (2 * Real.pi * Complex.I * u)) atTop (𝓝 0) :=
        (tendsto_intervalIntegral_fourier_atTop_of_intervalIntegrable hR
          (hΦ_cont.intervalIntegrable (-R) R)).congr
          fun T ↦ intervalIntegral.integral_congr fun u _ ↦ by ring
      have h12 := h1.add h2
      rw [add_zero] at h12
      refine h12.congr fun T ↦ ?_
      have hb := tauberianKernelScale_eq_sum_rpow_add_boundary
        hδ hf_nn hf_int (fun _ _ ↦ zero_lt_one) hQ_cont heq_f hR T
      simpa only [Finset.sum_range_one] using hb.symm
    simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto (A : ℂ)).comp hc_lim

/-- **Classical Wiener–Ikehara Tauberian Theorem** (closed half-plane version): if $S \ge 0$ is
non-decreasing on $[0, \infty)$, $a > 0$, $x \mapsto \mathrm{e}^{-\sigma x} S(x)$ is integrable on
$(0, \infty)$ for all $\sigma > a$, and $s \mapsto \int_0^\infty S(x) \mathrm{e}^{-s x}\,\mathrm{d}x
- \frac{A}{s - a}$ extends continuously to $\{s \in \mathbb{C} \mid \mathrm{Re}\,s \ge a\}$, then
$\lim_{T \to +\infty} \mathrm{e}^{-a T} S(T) = A$. -/
theorem wiener_ikehara_monotoneOn_halfPlane {S : ℝ → ℝ} {a A : ℝ} {g : ℂ → ℂ}
    (ha : 0 < a) (hS_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ S x) (hS_mono : MonotoneOn S (Ici 0))
    (hS_int : ∀ σ > a, IntegrableOn (fun x : ℝ ↦ Real.exp (-σ * x) * S x) (Ioi 0))
    (hg_cont : ContinuousOn g {s : ℂ | a ≤ s.re})
    (hg_eq : ∀ s : ℂ, a < s.re →
      (∫ x : ℝ in Ioi 0, (S x : ℂ) * Complex.exp (-s * x)) - (A : ℂ) / (s - a) = g s) :
    Tendsto (fun T : ℝ ↦ Real.exp (-a * T) * S T) atTop (𝓝 A) :=
  wiener_ikehara_monotoneOn ha one_pos hS_nonneg hS_mono (fun σ hσ ↦ hS_int σ hσ.1)
    (hg_cont.mono fun _ hs ↦ hs.1) (fun s hs _ ↦ hg_eq s hs)



/-- Iterated difference-quotient slope at $0$, defined recursively by $G^{(0)} = G_0$ and
$G^{(m + 1)} = \mathrm{dslope}(G^{(m)}, 0)$. -/
noncomputable def dslopeIter (G₀ : ℂ → ℂ) (m : ℕ) : ℂ → ℂ :=
  (fun f ↦ dslope f 0)^[m] G₀

/-- Unfolding lemma for `LaplaceTransform.dslopeIter`. -/
lemma dslopeIter_def (G₀ : ℂ → ℂ) (m : ℕ) :
    dslopeIter G₀ m = (fun f ↦ dslope f 0)^[m] G₀ :=
  rfl

/-- At order $0$, $G_0^{(0)}$ coincides with $G_0$. -/
@[simp, grind =]
theorem dslopeIter_zero (G₀ : ℂ → ℂ) : dslopeIter G₀ 0 = G₀ :=
  rfl

/-- At successor order $m + 1$, $G_0^{(m + 1)}$ is `dslope` applied at $0$ to $G_0^{(m)}$. -/
@[simp, grind =]
theorem dslopeIter_succ (G₀ : ℂ → ℂ) (m : ℕ) :
    dslopeIter G₀ (m + 1) = dslope (dslopeIter G₀ m) 0 :=
  Function.iterate_succ_apply' _ m G₀

/-- Preservation of analyticity under iterated difference-quotient slopes at $0$: if $G_0$ is
analytic on a neighborhood of $s \subseteq \mathbb{C}$ with $0 \in s$, then $G_0^{(m)}$ is
analytic on a neighborhood of $s$ for every $m \in \mathbb{N}$. -/
theorem analyticOnNhd_dslopeIter {G₀ : ℂ → ℂ} {s : Set ℂ} (hs0 : (0 : ℂ) ∈ s)
    (hG₀ : AnalyticOnNhd ℂ G₀ s) (m : ℕ) :
    AnalyticOnNhd ℂ (dslopeIter G₀ m) s := by
  induction m with
  | zero => exact hG₀
  | succ m ih =>
    rw [dslopeIter_succ]
    let U : Set ℂ := {w : ℂ | AnalyticAt ℂ (dslopeIter G₀ m) w}
    have hU_open : IsOpen U := isOpen_analyticAt ℂ (dslopeIter G₀ m)
    have hs_sub : s ⊆ U := fun w hw ↦ ih w hw
    have hU_nhds : U ∈ 𝓝 (0 : ℂ) := hU_open.mem_nhds (hs_sub hs0)
    have hDiff : DifferentiableOn ℂ (dslopeIter G₀ m) U :=
      fun w hw ↦ hw.differentiableAt.differentiableWithinAt
    exact (((Complex.differentiableOn_dslope hU_nhds).mpr hDiff).analyticOnNhd hU_open).mono hs_sub

/-- Exact algebraic Taylor identity at $0$ via `LaplaceTransform.dslopeIter`: for every
$G_0 : \mathbb{C} \to \mathbb{C}$, $m \in \mathbb{N}$, and $z \in \mathbb{C}$,
$G_0(z) = \sum_{k < m} G^{(k)}(0) z^k + z^m G^{(m)}(z)$. -/
theorem eq_sum_dslopeIter_add_pow_mul (G₀ : ℂ → ℂ) (m : ℕ) (z : ℂ) :
    G₀ z = (∑ k ∈ Finset.range m, dslopeIter G₀ k 0 * z ^ k) + z ^ m * dslopeIter G₀ m z := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hdslope : dslopeIter G₀ m z = dslopeIter G₀ m 0 + z * dslopeIter G₀ (m + 1) z := by
      rw [dslopeIter_succ]
      have h1 := sub_smul_dslope (dslopeIter G₀ m) 0 z
      rw [sub_zero, smul_eq_mul] at h1
      linear_combination -h1
    rw [Finset.sum_range_succ, ih, hdslope, pow_succ]
    ring

/-- For $z \ne 0$ and real exponent $\beta \in \mathbb{R}$, $\|z^\beta\| = \|z\|^\beta$. -/
lemma norm_cpow_ofReal_of_ne_zero {z : ℂ} (hz : z ≠ 0) (β : ℝ) :
    ‖z ^ (β : ℂ)‖ = ‖z‖ ^ β := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp, Complex.mul_re, Complex.log_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]

private lemma continuous_pureImag_cpow {γ : ℝ} (hγ : 0 < γ) :
    Continuous (fun u : ℝ ↦ (2 * Real.pi * Complex.I * u) ^ (γ : ℂ)) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u = 0
  · subst hu
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hcont : ContinuousAt (fun x : ℝ ↦ (2 * Real.pi * |x|) ^ γ) 0 := by
      have hc : Continuous (fun x : ℝ ↦ 2 * Real.pi * |x|) := by fun_prop
      exact hc.continuousAt.rpow_const (Or.inr hγ.le)
    have hval : (2 * Real.pi * |(0 : ℝ)|) ^ γ = 0 := by simp [Real.zero_rpow hγ.ne']
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont ε hε
    refine ⟨δ₀, hδ₀_pos, fun x hx ↦ ?_⟩
    have h0 : (2 * (Real.pi : ℂ) * Complex.I * (0 : ℝ)) ^ (γ : ℂ) = 0 := by
      simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hγ.ne')]
    rw [h0, dist_zero_right]
    by_cases hx0 : x = 0
    · subst hx0; simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hγ.ne'), hε]
    · have hz_ne : (2 * (Real.pi : ℂ) * Complex.I * x) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero, hx0]
      rw [norm_cpow_ofReal_of_ne_zero hz_ne γ]
      have hnorm : ‖(2 * (Real.pi : ℂ) * Complex.I * x)‖ = 2 * Real.pi * |x| := by
        simp [abs_of_pos Real.pi_pos]
      rw [hnorm]
      have hlt := hδ₀ hx
      rw [hval, Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (by positivity) γ)] at hlt
      exact hlt
  · have hslit : (2 * (Real.pi : ℂ) * Complex.I * u) ∈ Complex.slitPlane := by
      refine Or.inr ?_
      have him : (2 * (Real.pi : ℂ) * Complex.I * u).im = 2 * Real.pi * u := by simp
      rw [him]
      exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hu
    exact ContinuousAt.cpow (by fun_prop) continuousAt_const hslit

private lemma intervalIntegrable_mul_pureImag_cpow_pos {Θ : ℝ → ℂ} {R β : ℝ}
    (hΘ : Continuous Θ) (hR : 0 < R) (hβ : -1 < β) :
    IntervalIntegrable
      (fun u : ℝ ↦ Θ u * (2 * Real.pi * Complex.I * u) ^ (β : ℂ)) volume 0 R := by
  let cI : ℂ := 2 * Real.pi * Complex.I
  have hcI_ne : cI ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  obtain ⟨BΘ, hBΘ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hΘ.continuousOn (s := Icc (-R) R))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le]
  have hrpow : IntegrableOn (fun u : ℝ ↦ max BΘ 0 * (2 * Real.pi) ^ β * u ^ β) (Ioc 0 R) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp
      (intervalIntegral.intervalIntegrable_rpow' hβ)).const_mul _
  refine hrpow.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine hΘ.continuousOn.mul (ContinuousOn.cpow_const (by fun_prop) fun u hu ↦ Or.inr ?_)
    have him : (2 * (Real.pi : ℂ) * Complex.I * u).im = 2 * Real.pi * u := by simp
    rw [him]; exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hu.1.ne'
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hz_ne : cI * u ≠ 0 := mul_ne_zero hcI_ne (Complex.ofReal_ne_zero.mpr hu.1.ne')
    have hnorm_cI : ‖cI‖ = 2 * Real.pi := by simp [cI, abs_of_pos Real.pi_pos]
    have hnorm_z : ‖cI * u‖ = 2 * Real.pi * u := by
      rw [norm_mul, hnorm_cI, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    change ‖Θ u * (cI * ↑u) ^ (β : ℂ)‖ ≤ _
    rw [norm_mul, norm_cpow_ofReal_of_ne_zero hz_ne β, hnorm_z,
      Real.mul_rpow h2pi_pos.le hu.1.le, ← mul_assoc]
    have hΘ_u : ‖Θ u‖ ≤ max BΘ 0 :=
      (hBΘ u ⟨by linarith [hu.1], hu.2⟩).trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hΘ_u (Real.rpow_nonneg h2pi_pos.le _))
      (Real.rpow_nonneg hu.1.le _)

private lemma intervalIntegrable_mul_pureImag_cpow {Θ : ℝ → ℂ} {R β : ℝ}
    (hΘ : Continuous Θ) (hR : 0 < R) (hβ : -1 < β) :
    IntervalIntegrable
      (fun u : ℝ ↦ Θ u * (2 * Real.pi * Complex.I * u) ^ (β : ℂ)) volume (-R) R := by
  let cI : ℂ := 2 * Real.pi * Complex.I
  have hcI_ne : cI ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hpos := intervalIntegrable_mul_pureImag_cpow_pos hΘ hR hβ
  have hneg : IntervalIntegrable
      (fun u : ℝ ↦ Θ u * (cI * u) ^ (β : ℂ)) volume (-R) 0 := by
    have hdom : IntervalIntegrable
        (fun u : ℝ ↦ ‖Θ u * (cI * (-u : ℝ)) ^ (β : ℂ)‖) volume (-R) 0 := by
      have hbase := (intervalIntegrable_mul_pureImag_cpow_pos
        (hΘ.comp continuous_neg) hR hβ).norm
      have hcomp := IntervalIntegrable.comp_mul_left (c := (-1 : ℝ)) hbase
      simpa only [Function.comp_def, div_neg, div_one, zero_div, neg_zero, neg_one_mul,
        neg_neg, cI] using hcomp.symm
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)] at hdom ⊢
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      refine hΘ.continuousOn.mul (ContinuousOn.cpow_const (by fun_prop) fun u hu ↦ Or.inr ?_)
      simpa [cI] using mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hu.2.ne
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hz1 : cI * u ≠ 0 := mul_ne_zero hcI_ne (Complex.ofReal_ne_zero.mpr hu.2.ne)
      have hz2 : cI * (-u : ℝ) ≠ 0 :=
        mul_ne_zero hcI_ne (Complex.ofReal_ne_zero.mpr (neg_pos.mpr hu.2).ne')
      rw [norm_mul, norm_mul, norm_cpow_ofReal_of_ne_zero hz1 β,
        norm_cpow_ofReal_of_ne_zero hz2 β]
      have hn : ‖cI * (u : ℂ)‖ = ‖cI * ((-u : ℝ) : ℂ)‖ := by simp
      rw [hn]
  exact hneg.trans hpos

private lemma intervalIntegrable_mul_pureImag_cpow_sub_one {Θ : ℝ → ℂ} {R γ : ℝ}
    (hΘ : Continuous Θ) (hR : 0 < R) (hγ : 0 < γ) :
    IntervalIntegrable
      (fun u : ℝ ↦ Θ u * ((2 * Real.pi * Complex.I * u) ^ ((γ : ℂ) - 1) * (γ : ℂ) *
        (2 * Real.pi * Complex.I))) volume 0 R := by
  have hbase := intervalIntegrable_mul_pureImag_cpow_pos
    (Θ := fun u ↦ Θ u * ((γ : ℂ) * (2 * Real.pi * Complex.I)))
    (hΘ.mul continuous_const) hR (by linarith : -1 < γ - 1)
  have heq : (fun u : ℝ ↦ Θ u * ((γ : ℂ) * (2 * Real.pi * Complex.I)) *
      (2 * Real.pi * Complex.I * u) ^ ((γ - 1 : ℝ) : ℂ)) =
      (fun u : ℝ ↦ Θ u * ((2 * Real.pi * Complex.I * u) ^ ((γ : ℂ) - 1) * (γ : ℂ) *
        (2 * Real.pi * Complex.I))) := by
    funext u
    have hexp : ((γ - 1 : ℝ) : ℂ) = (γ : ℂ) - 1 := by push_cast; rfl
    rw [hexp]; ring
  exact heq ▸ hbase

private lemma norm_intervalIntegral_mul_cexp_le_of_eq_zero {W W' : ℝ → ℂ} {a b T : ℝ}
    (hab : a ≤ b) (hT : 0 < T) (hW_cont : Continuous W)
    (hWa : W a = 0) (hWb : W b = 0)
    (hW_deriv : ∀ u ∈ Ioo a b, HasDerivAt W (W' u) u)
    (hW'_int : IntervalIntegrable W' volume a b) :
    ‖∫ u in a..b, W u * Complex.exp (2 * Real.pi * Complex.I * u * T)‖ ≤
      (∫ u in a..b, ‖W' u‖) * (2 * Real.pi * T)⁻¹ := by
  let cI : ℂ := 2 * Real.pi * Complex.I
  have hcI_ne : cI ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hcIT_ne : cI * (T : ℂ) ≠ 0 := mul_ne_zero hcI_ne (Complex.ofReal_ne_zero.mpr hT.ne')
  let v : ℝ → ℂ := fun u ↦ Complex.exp (cI * u * T) / (cI * T)
  let v' : ℝ → ℂ := fun u ↦ Complex.exp (cI * u * T)
  have hv_deriv : ∀ u : ℝ, HasDerivAt v (v' u) u := fun u ↦ by
    have hofR : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 u := by simpa using (hasDerivAt_id u).ofReal_comp
    have hlin : HasDerivAt (fun x : ℝ ↦ cI * (x : ℂ) * T) (cI * T) u := by
      simpa only [mul_one] using (hofR.const_mul cI).mul_const (T : ℂ)
    simpa only [v, v', mul_div_cancel_right₀ _ hcIT_ne] using hlin.cexp.div_const (cI * T)
  have hv'_int : IntervalIntegrable v' volume a b :=
    Continuous.intervalIntegrable (by dsimp only [v']; fun_prop) a b
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := a) (b := b) hW_cont.continuousOn (by dsimp only [v]; fun_prop)
    (fun u hu ↦ hW_deriv u (by rwa [min_eq_left hab, max_eq_right hab] at hu))
    (fun u _ ↦ hv_deriv u) hW'_int hv'_int
  simp only [hWa, hWb, zero_mul, sub_zero, zero_sub] at hibp
  have hv_norm : ∀ u : ℝ, ‖v u‖ = (2 * Real.pi * T)⁻¹ := fun u ↦ by
    dsimp only [v]
    have hexp1 : ‖Complex.exp (cI * u * T)‖ = 1 := by
      have harg : cI * (u : ℂ) * T = ↑(2 * Real.pi * u * T) * Complex.I := by
        dsimp only [cI]; push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hden : ‖cI * (T : ℂ)‖ = 2 * Real.pi * T := by
      simp [cI, abs_of_pos Real.pi_pos, abs_of_pos hT]
    rw [norm_div, hexp1, hden, one_div]
  have hgoal_eq : (∫ u in a..b, W u * Complex.exp (2 * Real.pi * Complex.I * u * T)) =
      -(∫ u in a..b, W' u * v u) := hibp
  rw [hgoal_eq, norm_neg]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le (f := fun u ↦ W' u * v u)
    (g := fun u ↦ ‖W' u‖ * (2 * Real.pi * T)⁻¹) hab
    (Eventually.of_forall fun u _ ↦ by rw [norm_mul, hv_norm u])
    (hW'_int.norm.mul_const _)
  rwa [intervalIntegral.integral_mul_const] at h1

/-- Integrability of the oscillatory branch-point remainder integrand: for $R > 0$, $\delta > 0$,
$\gamma > -1$, $G_m$ analytic on a neighborhood of $\{0 \le \mathrm{Re}\,z \le \delta\}$, and any
$T \in \mathbb{R}$, the integrand
$u \mapsto \widehat{\Psi}(u / R)\mathrm{e}^{2\pi\mathrm{i} u T}(2\pi\mathrm{i} u)^\gamma
G_m(2\pi\mathrm{i} u)$ is integrable on $[-R, R]$. -/
theorem intervalIntegrable_oscillatory_cpow_remainder {R δ γ : ℝ} {Gm : ℂ → ℂ}
    (hR : 0 < R) (hδ : 0 < δ) (hγ : -1 < γ)
    (hGm : AnalyticOnNhd ℂ Gm {z : ℂ | 0 ≤ z.re ∧ z.re ≤ δ}) (T : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ tauberianSymbol (u / R) *
      Complex.exp (2 * Real.pi * Complex.I * u * T) *
      ((2 * Real.pi * Complex.I * u) ^ (γ : ℂ) * Gm (2 * Real.pi * Complex.I * u)))
      volume (-R) R := by
  have him_mem : ∀ u : ℝ, (2 * Real.pi * Complex.I * u : ℂ) ∈
      {z : ℂ | 0 ≤ z.re ∧ z.re ≤ δ} := fun u ↦ ⟨by simp, by simp [hδ.le]⟩
  have hΘ_cont : Continuous (fun u : ℝ ↦
      tauberianSymbol (u / R) * Complex.exp (2 * Real.pi * Complex.I * u * T) *
        Gm (2 * Real.pi * Complex.I * u)) :=
    ((continuous_tauberianSymbol.comp (continuous_id.div_const R)).mul (by fun_prop)).mul
      (hGm.continuousOn.comp_continuous (by fun_prop) him_mem)
  have heq : (fun u : ℝ ↦
      tauberianSymbol (u / R) * Complex.exp (2 * Real.pi * Complex.I * u * T) *
        Gm (2 * Real.pi * Complex.I * u) * (2 * Real.pi * Complex.I * u) ^ (γ : ℂ)) =
      (fun u : ℝ ↦ tauberianSymbol (u / R) *
        Complex.exp (2 * Real.pi * Complex.I * u * T) *
        ((2 * Real.pi * Complex.I * u) ^ (γ : ℂ) * Gm (2 * Real.pi * Complex.I * u))) := by
    funext u; ring
  exact heq ▸ intervalIntegrable_mul_pureImag_cpow hΘ_cont hR hγ

/-- Oscillatory branch-point remainder decay: for $R > 0$, $l > -1$, $\delta > 0$, $\gamma > -1$
with $l < 0 \implies \gamma > 0$, and $G_m$ analytic on a neighborhood of $\{0 \le
\mathrm{Re}\,z \le \delta\}$,
$\lim_{T \to +\infty} \frac{1}{T^l} \int_{-R}^R \widehat{\Psi}(u / R) \mathrm{e}^{2\pi \mathrm{i}
u T} (2\pi \mathrm{i} u)^\gamma G_m(2\pi \mathrm{i} u)\,\mathrm{d}u = 0.$ -/
theorem tendsto_oscillatory_cpow_remainder_div_rpow {R l δ γ : ℝ} {Gm : ℂ → ℂ}
    (hR : 0 < R) (hl : -1 < l) (hδ : 0 < δ) (hγ : -1 < γ) (hlγ : l < 0 → 0 < γ)
    (hGm : AnalyticOnNhd ℂ Gm {z : ℂ | 0 ≤ z.re ∧ z.re ≤ δ}) :
    Tendsto (fun T : ℝ ↦
      (∫ u in (-R)..R, tauberianSymbol (u / R) *
        Complex.exp (2 * Real.pi * Complex.I * u * T) *
        ((2 * Real.pi * Complex.I * u) ^ (γ : ℂ) * Gm (2 * Real.pi * Complex.I * u))) /
        ((T ^ l : ℝ) : ℂ)) atTop (𝓝 0) := by
  rcases le_or_gt 0 l with hl0 | hl_neg
  · let Φ : ℝ → ℂ := fun u ↦ tauberianSymbol (u / R) *
      ((2 * Real.pi * Complex.I * u) ^ (γ : ℂ) * Gm (2 * Real.pi * Complex.I * u))
    have hΦ_int : IntervalIntegrable Φ volume (-R) R := by
      have heq : (fun u : ℝ ↦ tauberianSymbol (u / R) *
          Complex.exp (2 * Real.pi * Complex.I * u * (0 : ℝ)) *
          ((2 * Real.pi * Complex.I * u) ^ (γ : ℂ) * Gm (2 * Real.pi * Complex.I * u))) = Φ := by
        funext u; dsimp only [Φ]; simp
      exact heq ▸ intervalIntegrable_oscillatory_cpow_remainder hR hδ hγ hGm 0
    have hrl : Tendsto (fun T : ℝ ↦
        ∫ u in (-R)..R, tauberianSymbol (u / R) *
          Complex.exp (2 * Real.pi * Complex.I * u * T) *
          ((2 * Real.pi * Complex.I * u) ^ (γ : ℂ) * Gm (2 * Real.pi * Complex.I * u)))
        atTop (𝓝 0) :=
      (tendsto_intervalIntegral_fourier_atTop_of_intervalIntegrable hR hΦ_int).congr fun T ↦
        intervalIntegral.integral_congr fun u _ ↦ by dsimp only [Φ]; ring
    have hrl_norm : Tendsto (fun T : ℝ ↦ ‖∫ u in (-R)..R, tauberianSymbol (u / R) *
        Complex.exp (2 * Real.pi * Complex.I * u * T) *
        ((2 * Real.pi * Complex.I * u) ^ (γ : ℂ) * Gm (2 * Real.pi * Complex.I * u))‖)
        atTop (𝓝 0) := by simpa using hrl.norm
    refine squeeze_zero_norm' ?_ hrl_norm
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT1
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) l)]
    exact div_le_self (norm_nonneg _) (Real.one_le_rpow hT1 hl0)
  · have hγ_pos : 0 < γ := hlγ hl_neg
    let cI : ℂ := 2 * Real.pi * Complex.I
    have hcI_ne : cI ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have him_mem : ∀ u : ℝ, cI * u ∈ {z : ℂ | 0 ≤ z.re ∧ z.re ≤ δ} := fun u ↦
      ⟨by simp [cI], by simp [cI, hδ.le]⟩
    let Θ : ℝ → ℂ := fun u ↦ tauberianSymbol (u / R) * Gm (cI * u)
    let Θ' : ℝ → ℂ := fun u ↦
      (deriv tauberianSymbol (u / R) * ((R⁻¹ : ℝ) : ℂ)) * Gm (cI * u) +
        tauberianSymbol (u / R) * (deriv Gm (cI * u) * cI)
    have hΘ_cont : Continuous Θ :=
      (continuous_tauberianSymbol.comp (continuous_id.div_const R)).mul
        (hGm.continuousOn.comp_continuous (by fun_prop) him_mem)
    have hΘ'_cont : Continuous Θ' :=
      (((continuous_deriv_tauberianSymbol.comp (continuous_id.div_const R)).mul
        continuous_const).mul
          (hGm.continuousOn.comp_continuous (by fun_prop) him_mem)).add
        ((continuous_tauberianSymbol.comp (continuous_id.div_const R)).mul
          ((hGm.deriv.continuousOn.comp_continuous (by fun_prop) him_mem).mul continuous_const))
    have hofReal_deriv : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 u := fun u ↦ by
      simpa using (hasDerivAt_id u).ofReal_comp
    have hΘ_deriv : ∀ u : ℝ, HasDerivAt Θ (Θ' u) u := fun u ↦ by
      have hd1 : HasDerivAt (fun x : ℝ ↦ tauberianSymbol (x / R))
          (deriv tauberianSymbol (u / R) * ((R⁻¹ : ℝ) : ℂ)) u := by
        have hs := (hasDerivAt_tauberianSymbol (u / R)).deriv ▸ hasDerivAt_tauberianSymbol (u / R)
        have hc := hs.scomp u ((hasDerivAt_id u).div_const R)
        refine hc.congr_deriv ?_
        simp [Complex.real_smul, div_eq_mul_inv, mul_comm]
      have hd2 : HasDerivAt (fun x : ℝ ↦ Gm (cI * x)) (deriv Gm (cI * u) * cI) u := by
        have hg : HasDerivAt Gm (deriv Gm (cI * u)) (cI * u) :=
          (hGm (cI * u) (him_mem u)).differentiableAt.hasDerivAt
        exact hg.comp u (by simpa only [mul_one] using (hofReal_deriv u).const_mul cI)
      exact hd1.mul hd2
    let W : ℝ → ℂ := fun u ↦ Θ u * (cI * u) ^ (γ : ℂ)
    let W' : ℝ → ℂ := fun u ↦
      Θ' u * (cI * u) ^ (γ : ℂ) +
        Θ u * ((cI * u) ^ ((γ : ℂ) - 1) * (γ : ℂ) * cI)
    have hW_cont : Continuous W := hΘ_cont.mul (continuous_pureImag_cpow hγ_pos)
    have hW_zero : W 0 = 0 ∧ W R = 0 ∧ W (-R) = 0 :=
      ⟨by simp [W, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hγ_pos.ne')],
        by simp [W, Θ, div_self hR.ne',
          tauberianSymbol_eq_zero_of_one_le_abs (u := 1) (by norm_num)],
        by simp [W, Θ, neg_div, div_self hR.ne',
          tauberianSymbol_eq_zero_of_one_le_abs (u := -1) (by norm_num)]⟩
    have hW_deriv : ∀ {u : ℝ}, u ≠ 0 → HasDerivAt W (W' u) u := fun {u} hu ↦ by
      have hslit : cI * u ∈ Complex.slitPlane := Or.inr <| by
        simpa [cI] using mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hu
      have hlin : HasDerivAt (fun x : ℝ ↦ cI * (x : ℂ)) cI u := by
        simpa only [mul_one] using (hofReal_deriv u).const_mul cI
      have hcp : HasDerivAt (fun x : ℝ ↦ (cI * (x : ℂ)) ^ (γ : ℂ))
          ((cI * u) ^ ((γ : ℂ) - 1) * (γ : ℂ) * cI) u := by
        refine (((hasDerivAt_id (cI * u)).cpow_const hslit).comp u hlin).congr_deriv ?_
        dsimp only [id_eq]; ring
      exact (hΘ_deriv u).mul hcp
    have hW'_int_pos : IntervalIntegrable W' volume 0 R :=
      (Continuous.intervalIntegrable
        (hΘ'_cont.mul (continuous_pureImag_cpow hγ_pos)) 0 R).add
        (intervalIntegrable_mul_pureImag_cpow_sub_one hΘ_cont hR hγ_pos)
    have hW'_int_neg : IntervalIntegrable W' volume (-R) 0 := by
      refine (Continuous.intervalIntegrable
        (hΘ'_cont.mul (continuous_pureImag_cpow hγ_pos)) (-R) 0).add ?_
      have hneg : IntervalIntegrable (fun u : ℝ ↦
          ‖Θ u * ((cI * (-u : ℝ)) ^ ((γ : ℂ) - 1) * (γ : ℂ) * cI)‖) volume (-R) 0 := by
        have hbase := (intervalIntegrable_mul_pureImag_cpow_sub_one
          (hΘ_cont.comp continuous_neg) hR hγ_pos).norm
        have hcomp := IntervalIntegrable.comp_mul_left (c := (-1 : ℝ)) hbase
        simpa only [Function.comp_def, div_neg, div_one, zero_div, neg_zero, neg_one_mul,
          neg_neg, cI] using hcomp.symm
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)] at hneg ⊢
      refine hneg.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
        refine hΘ_cont.continuousOn.mul (((ContinuousOn.cpow_const (by fun_prop) fun u hu ↦
          Or.inr ?_).mul continuousOn_const).mul continuousOn_const)
        simpa [cI] using mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hu.2.ne
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hz1 : cI * u ≠ 0 := mul_ne_zero hcI_ne (Complex.ofReal_ne_zero.mpr hu.2.ne)
        have hz2 : cI * (-u : ℝ) ≠ 0 :=
          mul_ne_zero hcI_ne (Complex.ofReal_ne_zero.mpr (neg_pos.mpr hu.2).ne')
        have hexp_eq : ((γ : ℂ) - 1) = ((γ - 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [norm_mul (Θ u), norm_mul (Θ u),
          norm_mul _ cI, norm_mul _ cI, norm_mul _ (γ : ℂ), norm_mul _ (γ : ℂ), hexp_eq,
          norm_cpow_ofReal_of_ne_zero hz1 (γ - 1), norm_cpow_ofReal_of_ne_zero hz2 (γ - 1)]
        have hn : ‖cI * (u : ℂ)‖ = ‖cI * ((-u : ℝ) : ℂ)‖ := by simp
        rw [hn]
    let C_int : ℝ := (∫ u in (-R)..0, ‖W' u‖) + ∫ u in (0 : ℝ)..R, ‖W' u‖
    have hdom_lim : Tendsto (fun T : ℝ ↦ (C_int / (2 * Real.pi)) * T ^ (-(l + 1)))
        atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < l + 1)).const_mul _
    refine squeeze_zero_norm' ?_ hdom_lim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hsplit : (∫ u in (-R)..R, tauberianSymbol (u / R) *
        Complex.exp (2 * Real.pi * Complex.I * u * T) *
        ((2 * Real.pi * Complex.I * u) ^ (γ : ℂ) * Gm (2 * Real.pi * Complex.I * u))) =
        (∫ u in (-R)..0, W u * Complex.exp (2 * Real.pi * Complex.I * u * T)) +
          ∫ u in (0 : ℝ)..R, W u * Complex.exp (2 * Real.pi * Complex.I * u * T) := by
      have hrew : (∫ u in (-R)..R, tauberianSymbol (u / R) *
          Complex.exp (2 * Real.pi * Complex.I * u * T) *
          ((2 * Real.pi * Complex.I * u) ^ (γ : ℂ) * Gm (2 * Real.pi * Complex.I * u))) =
          ∫ u in (-R)..R, W u * Complex.exp (2 * Real.pi * Complex.I * u * T) :=
        intervalIntegral.integral_congr fun u _ ↦ by dsimp only [W, Θ, cI]; ring
      have hcont : Continuous (fun u : ℝ ↦ W u * Complex.exp (2 * Real.pi * Complex.I * u * T)) :=
        hW_cont.mul (by fun_prop)
      rw [hrew, ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-R) 0) (hcont.intervalIntegrable 0 R)]
    have hb1 := norm_intervalIntegral_mul_cexp_le_of_eq_zero (by linarith) hT hW_cont
      hW_zero.2.2 hW_zero.1 (fun _ hu ↦ hW_deriv hu.2.ne) hW'_int_neg
    have hb2 := norm_intervalIntegral_mul_cexp_le_of_eq_zero hR.le hT hW_cont
      hW_zero.1 hW_zero.2.1 (fun _ hu ↦ hW_deriv hu.1.ne') hW'_int_pos
    have hnorm_int : ‖∫ u in (-R)..R, tauberianSymbol (u / R) *
        Complex.exp (2 * Real.pi * Complex.I * u * T) *
        ((2 * Real.pi * Complex.I * u) ^ (γ : ℂ) * Gm (2 * Real.pi * Complex.I * u))‖ ≤
        C_int / (2 * Real.pi * T) := by
      rw [hsplit]
      exact (norm_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by dsimp only [C_int]; ring))
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos hT l).le]
    refine (div_le_div_of_nonneg_right hnorm_int (Real.rpow_pos_of_pos hT l).le).trans_eq ?_
    rw [show (C_int / (2 * Real.pi * T)) / T ^ l =
      (C_int / (2 * Real.pi)) * (T⁻¹ * (T ^ l)⁻¹) by ring,
      ← Real.rpow_neg_one, ← Real.rpow_neg hT.le, ← Real.rpow_add hT]
    congr 2; ring

end LaplaceTransform
