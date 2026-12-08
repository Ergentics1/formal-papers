module

public import PaperLib.Analysis.Interpolation.RestrictedWeakType.Basic

import PaperLib.Analysis.Interpolation.Reiteration
import PaperLib.MeasureTheory.Function.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Integral.Hardy

/-!
# Off-Diagonal Restricted Weak-Type Interpolation (Stein–Weiss / Hunt)

Building on `PaperLib.Analysis.Interpolation.RestrictedWeakType.Basic`, this module proves the
Stein–Weiss / Hunt off-diagonal restricted weak-type interpolation theorems in full quasi-Banach
generality (`0 < p₀, p₁, q₀, q₁, s ≤ ∞` with `p₀ ≠ p₁`, `q₀ ≠ q₁`), derives strong `L^p → L^q`
interpolated bounds across finite-to-finite, finite-to-`(∞, ∞)`, finite-to-`(p₁, ∞)`, and
finite-to-`(∞, q₁)` endpoint configurations (in both restricted weak-type and bilinear indicator
form), transfers these bounds to dominated normed-space operators, and supplies `(ℕ, Measure.count)`
non-vacuity and sharpness witnesses.

## Main declarations

* Stein–Weiss / Hunt off-diagonal interpolation & normed-space transfer:
  `MeasureTheory.exists_eLorentzNorm_le_of_hasRestrictedWeakType`,
  `MeasureTheory.exists_eLpNorm_le_of_hasRestrictedWeakType`,
  `MeasureTheory.exists_eLpNorm_le_of_bilinear_indicator`,
  `MeasureTheory.exists_eLpNorm_le_of_hasRestrictedWeakType_of_top`,
  `MeasureTheory.exists_eLpNorm_le_of_bilinear_indicator_of_top`,
  `MeasureTheory.exists_eLpNorm_le_of_hasRestrictedWeakType_top_right`,
  `MeasureTheory.exists_eLpNorm_le_of_bilinear_indicator_top_right`,
  `MeasureTheory.exists_eLpNorm_le_of_hasRestrictedWeakType_top_left`,
  `MeasureTheory.eLpNorm_real_le_of_dominated`,
  `MeasureTheory.exists_eLpNorm_real_le_of_hasRestrictedWeakType`,
  `MeasureTheory.exists_eLpNorm_real_le_of_hasRestrictedWeakType_of_top`,
  `MeasureTheory.exists_eLpNorm_real_le_of_hasRestrictedWeakType_top_right`,
  `MeasureTheory.exists_memLp_real_of_hasRestrictedWeakType`.
* Discrete non-vacuity & sharpness witnesses:
  `MeasureTheory.hasRestrictedWeakType_id_count`,
  `MeasureTheory.eLpNorm_indicator_singleton_zero_count`,
  `MeasureTheory.not_exists_hasRestrictedWeakType_id_count_two_one`,
  `MeasureTheory.restrictedWeakHarmonicOp`, `MeasureTheory.restrictedWeakHarmonicOp_def`,
  `MeasureTheory.restrictedWeakHarmonicOp_apply`,
  `MeasureTheory.hasRestrictedWeakType_restrictedWeakHarmonicOp`,
  `MeasureTheory.eLpNorm_restrictedWeakHarmonicOp_singleton_eq_top`,
  `MeasureTheory.exists_hasRestrictedWeakType_and_eLpNorm_eq_top`.
-/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Stein–Weiss / Hunt Off-Diagonal Restricted Weak-Type Interpolation -/

section OffDiagonalInterpolationHelpers

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

omit [MeasurableSpace α] [MeasurableSpace β] in
private lemma op_add_le {T : (α → ℝ≥0∞) → β → ℝ≥0∞}
    (hsmul : ∀ (c : ℝ≥0∞) (g : α → ℝ≥0∞), T (fun x ↦ c * g x) ≤ fun y ↦ c * T g y)
    (hsum : ∀ (g : ℕ → α → ℝ≥0∞) (y : β), T (fun x ↦ ∑' n, g n x) y ≤ ∑' n, T (g n) y)
    (g₀ g₁ : α → ℝ≥0∞) (y : β) : T (g₀ + g₁) y ≤ T g₀ y + T g₁ y := by
  have hT0 : T 0 = 0 := funext fun z ↦
    nonpos_iff_eq_zero.1 (by simpa [Pi.zero_def] using hsmul 0 0 z)
  let G : ℕ → α → ℝ≥0∞
    | 0 => g₀
    | 1 => g₁
    | _ + 2 => 0
  have hG_sum : (fun x ↦ ∑' n, G n x) = g₀ + g₁ := by
    ext x; rw [tsum_eq_add_tsum_ite 0, tsum_eq_add_tsum_ite 1,
      tsum_eq_zero_iff.2 fun n ↦ by rcases n with _ | _ | n <;> simp [G]]; simp [G]
  rw [← hG_sum]; refine (hsum G y).trans ?_
  rw [tsum_eq_add_tsum_ite 0, tsum_eq_add_tsum_ite 1,
    tsum_eq_zero_iff.2 fun n ↦ by rcases n with _ | _ | n <;> simp [G, hT0]]; simp [G]

private lemma eLorentzNorm_rpow_eq_eLpNorm_multHaar {E : Type*} [ENorm E] (f : α → E)
    {p s : ℝ≥0∞} {r : ℝ} (hp0 : p ≠ 0) (hs0 : s ≠ 0) (hstop : s ≠ ∞) (hr0 : 0 < r)
    (μ : Measure α) :
    eLorentzNorm f p s μ ^ r =
      eLpNorm (fun t : ℝ ↦ (ENNReal.ofReal t ^ (p⁻¹).toReal *
        μ.decreasingRearrangement (‖f ·‖ₑ) t) ^ r)
        (ENNReal.ofReal (s.toReal / r)) TauCeti.multHaar := by
  have hsr_pos : 0 < s.toReal / r := div_pos (ENNReal.toReal_pos hs0 hstop) hr0
  have hm : Measurable fun t : ℝ ↦
      (ENNReal.ofReal t ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) t) ^ r :=
    ((ENNReal.measurable_ofReal.pow_const _).mul
      (μ.measurable_decreasingRearrangement _)).pow_const r
  rw [eLorentzNorm_eq_lintegral_rpow f hp0 hs0 hstop μ, ← ENNReal.rpow_mul, ENNReal.toReal_inv s,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hsr_pos).ne'
      ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hsr_pos.le, one_div_div, inv_mul_eq_div]
  congr 1
  have hcongr : ∫⁻ t, ‖(ENNReal.ofReal t ^ (p⁻¹).toReal *
        μ.decreasingRearrangement (‖f ·‖ₑ) t) ^ r‖ₑ ^ (s.toReal / r) ∂TauCeti.multHaar =
      ∫⁻ t, (ENNReal.ofReal t ^ (p⁻¹).toReal *
        μ.decreasingRearrangement (‖f ·‖ₑ) t) ^ s.toReal ∂TauCeti.multHaar :=
    lintegral_congr fun t ↦ by rw [eNorm_eq_self, ← ENNReal.rpow_mul, mul_div_cancel₀ _ hr0.ne']
  rw [hcongr, ← lintegral_multHaar_eq (fun t ↦ (ENNReal.ofReal t ^ (p⁻¹).toReal *
    μ.decreasingRearrangement (‖f ·‖ₑ) t) ^ s.toReal) (((ENNReal.measurable_ofReal.pow_const _).mul
      (μ.measurable_decreasingRearrangement _)).pow_const s.toReal)]

private lemma interp_ne_zero {p p₀ p₁ : ℝ≥0∞} {θ : ℝ} (hp₀0 : p₀ ≠ 0) (hp₁0 : p₁ ≠ 0)
    (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) : p ≠ 0 := by
  intro h0; have htop := hp_eq; rw [h0, ENNReal.inv_zero] at htop
  exact (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hp₀0)), ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hp₁0))⟩).ne htop.symm

private lemma decreasingRearrangement_truncAbove_le {μ : Measure α} (f : α → ℝ≥0∞) (a s : ℝ) :
    μ.decreasingRearrangement (fun x ↦ f x - μ.decreasingRearrangement f a) s ≤
      if s < a then μ.decreasingRearrangement f s else 0 := by
  split_ifs with hsa
  · exact μ.decreasingRearrangement_mono (fun _ ↦ tsub_le_self) s
  · refine μ.decreasingRearrangement_le_iff.2 ((measure_mono fun x hx ↦
      show μ.decreasingRearrangement f a < f x from
        lt_of_not_ge fun hle ↦ (tsub_eq_zero_of_le hle).not_gt hx).trans
      ((μ.measure_setOf_decreasingRearrangement_lt_le f a).trans
        (ENNReal.ofReal_le_ofReal (not_lt.1 hsa))))

private lemma eLorentzNorm_truncAbove_le_Ioc {μ : Measure α} (f : α → ℝ≥0∞)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) {r : ℝ} (hr0 : 0 < r) (a : ℝ) :
    eLorentzNorm (fun x ↦ f x - μ.decreasingRearrangement f a) p (ENNReal.ofReal r) μ ≤
      (∫⁻ s in Ioc 0 a, (ENNReal.ofReal s ^ (p⁻¹).toReal *
        μ.decreasingRearrangement f s) ^ r ∂TauCeti.multHaar) ^ r⁻¹ := by
  rw [eLorentzNorm_eq_lintegral_rpow _ hp0 (ENNReal.ofReal_pos.2 hr0).ne' ENNReal.ofReal_ne_top μ,
    ENNReal.toReal_inv (ENNReal.ofReal r), ENNReal.toReal_ofReal hr0.le]
  refine ENNReal.rpow_le_rpow ?_ (inv_nonneg.2 hr0.le)
  have hm : Measurable fun s : ℝ ↦ (ENNReal.ofReal s ^ (p⁻¹).toReal *
      μ.decreasingRearrangement (fun x ↦ f x - μ.decreasingRearrangement f a) s) ^ r :=
    ((ENNReal.measurable_ofReal.pow_const _).mul
      (μ.measurable_decreasingRearrangement _)).pow_const r
  simp only [eNorm_eq_self]
  rw [← lintegral_multHaar_eq _ hm, ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_mono_ae (TauCeti.ae_pos_multHaar.mono fun s hs ↦ ?_)
  have htr := decreasingRearrangement_truncAbove_le (μ := μ) f a s
  by_cases hsa : s < a
  · simp only [hsa, ↓reduceIte] at htr
    rw [indicator_of_mem (mem_Ioc.2 ⟨hs, hsa.le⟩)]
    exact ENNReal.rpow_le_rpow (mul_le_mul_right htr _) hr0.le
  · simp only [hsa, ↓reduceIte] at htr
    rw [nonpos_iff_eq_zero.1 htr, mul_zero, ENNReal.zero_rpow_of_pos hr0]; exact _root_.zero_le

private lemma eLorentzNorm_truncBelow_le_Ioc_add_Ici {μ : Measure α} (f : α → ℝ≥0∞)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {a : ℝ} (ha : 0 < a) :
    eLorentzNorm (fun x ↦ min (f x) (μ.decreasingRearrangement f a)) p (ENNReal.ofReal r) μ ≤
      ENNReal.ofReal (2 ^ (r⁻¹ - 1)) *
        (ENNReal.ofReal ((p.toReal / r) ^ r⁻¹) *
          ENNReal.ofReal a ^ (p⁻¹).toReal * μ.decreasingRearrangement f a +
        (∫⁻ s in Ici a, (ENNReal.ofReal s ^ (p⁻¹).toReal *
          μ.decreasingRearrangement f s) ^ r ∂TauCeti.multHaar) ^ r⁻¹) := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  rw [eLorentzNorm_eq_lintegral_rpow _ hp0 (ENNReal.ofReal_pos.2 hr0).ne' ENNReal.ofReal_ne_top μ,
    ENNReal.toReal_inv (ENNReal.ofReal r), ENNReal.toReal_ofReal hr0.le]
  have hm : Measurable fun s : ℝ ↦ (ENNReal.ofReal s ^ (p⁻¹).toReal *
      μ.decreasingRearrangement (fun x ↦ min (f x) (μ.decreasingRearrangement f a)) s) ^ r :=
    ((ENNReal.measurable_ofReal.pow_const _).mul
      (μ.measurable_decreasingRearrangement _)).pow_const r
  simp only [eNorm_eq_self]; rw [← lintegral_multHaar_eq _ hm]
  set h := μ.decreasingRearrangement f a
  set F₁ : ℝ → ℝ≥0∞ := fun s ↦ (ENNReal.ofReal s ^ (p⁻¹).toReal * h) ^ r
  set F₂ : ℝ → ℝ≥0∞ := fun s ↦ (ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement f s) ^ r
  have hF₁m : Measurable F₁ :=
    ((ENNReal.measurable_ofReal.pow_const _).mul measurable_const).pow_const r
  have hsplit : ∫⁻ s, (ENNReal.ofReal s ^ (p⁻¹).toReal *
      μ.decreasingRearrangement (fun x ↦ min (f x) h) s) ^ r ∂TauCeti.multHaar ≤
      (∫⁻ s in Ioc 0 a, F₁ s ∂TauCeti.multHaar) +
      (∫⁻ s in Ici a, F₂ s ∂TauCeti.multHaar) := by
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ici,
      ← lintegral_add_left (hF₁m.indicator measurableSet_Ioc)]
    refine lintegral_mono_ae (TauCeti.ae_pos_multHaar.mono fun s hs ↦ ?_)
    by_cases hsa : s ≤ a
    · rw [indicator_of_mem (mem_Ioc.2 ⟨hs, hsa⟩)]
      have hle : μ.decreasingRearrangement (fun x ↦ min (f x) h) s ≤ h :=
        (μ.decreasingRearrangement_le_essSup _ s).trans
          (essSup_le_of_ae_le _ (ae_of_all _ fun _ ↦ min_le_right _ _))
      exact (ENNReal.rpow_le_rpow (mul_le_mul_right hle _) hr0.le).trans le_self_add
    · rw [indicator_of_mem (mem_Ici.2 (not_le.1 hsa).le)]
      exact (ENNReal.rpow_le_rpow (mul_le_mul_right
        (μ.decreasingRearrangement_mono (fun _ ↦ min_le_left _ _) s) _) hr0.le).trans le_add_self
  have hI₁ : ∫⁻ s in Ioc 0 a, F₁ s ∂TauCeti.multHaar =
      ENNReal.ofReal (p.toReal / r) * (ENNReal.ofReal a ^ (p⁻¹).toReal * h) ^ r := by
    have hcongr : ∫⁻ s in Ioc 0 a, F₁ s ∂TauCeti.multHaar =
        ∫⁻ s in Ioc 0 a, ENNReal.ofReal (s ^ (r / p.toReal - 1)) * h ^ r := by
      rw [← lintegral_indicator measurableSet_Ioc, lintegral_multHaar_eq _
        (hF₁m.indicator measurableSet_Ioc), ← lintegral_indicator measurableSet_Ioi,
        ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs : s ∈ Ioc (0 : ℝ) a
      · rw [indicator_of_mem (mem_Ioi.2 hs.1), indicator_of_mem hs, indicator_of_mem hs]
        dsimp [F₁]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, ENNReal.toReal_inv,
          inv_mul_eq_div, ENNReal.ofReal_rpow_of_pos hs.1, ← ENNReal.ofReal_inv_of_pos hs.1,
          mul_right_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _),
          ← Real.rpow_neg_one, ← Real.rpow_add hs.1, sub_eq_add_neg]
      · by_cases hs0 : s ∈ Ioi (0 : ℝ) <;> simp [hs, hs0]
    rw [hcongr, lintegral_mul_const _ (by fun_prop), setLIntegral_congr Ioo_ae_eq_Ioc.symm,
      TauCeti.lintegral_ofReal_rpow_Ioo (s := r / p.toReal - 1)
        (by linarith [div_pos hr0 hp]) ha.le,
      sub_add_cancel, ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul,
      ENNReal.toReal_inv, inv_mul_eq_div, ENNReal.ofReal_rpow_of_pos ha, div_eq_mul_inv, inv_div,
      ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _), mul_comm]; ring
  have hpow_add := ENNReal.rpow_add_le_mul_rpow_add_rpow
    (∫⁻ s in Ioc 0 a, F₁ s ∂TauCeti.multHaar) (∫⁻ s in Ici a, F₂ s ∂TauCeti.multHaar)
    ((one_le_inv₀ hr0).2 hr1)
  rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_pos two_pos] at hpow_add
  refine ((ENNReal.rpow_le_rpow hsplit (inv_nonneg.2 hr0.le)).trans hpow_add).trans_eq ?_
  rw [hI₁, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr0.le),
    ENNReal.ofReal_rpow_of_pos (div_pos hp hr0), ← ENNReal.rpow_mul,
    mul_inv_cancel₀ hr0.ne', ENNReal.rpow_one, mul_assoc]

private lemma setLIntegral_Ioc_rpow_multHaar {α : ℝ} (hα : 0 < α) {a : ℝ} (ha : 0 < a) :
    ∫⁻ u in Ioc 0 a, ENNReal.ofReal (u ^ α) ∂TauCeti.multHaar = ENNReal.ofReal (a ^ α / α) := by
  have hm : Measurable fun u : ℝ ↦ (Ioc 0 a).indicator (fun u ↦ ENNReal.ofReal (u ^ α)) u :=
    (by fun_prop : Measurable fun u : ℝ ↦ ENNReal.ofReal (u ^ α)).indicator measurableSet_Ioc
  rw [← lintegral_indicator measurableSet_Ioc, lintegral_multHaar_eq _ hm,
    ← lintegral_indicator measurableSet_Ioi]
  have hcongr : (fun u : ℝ ↦ (Ioi 0).indicator (fun u ↦
      (Ioc 0 a).indicator (fun u ↦ ENNReal.ofReal (u ^ α)) u * (ENNReal.ofReal u)⁻¹) u) =
      (Ioc 0 a).indicator (fun u ↦ ENNReal.ofReal (u ^ (α - 1))) := by
    ext u; by_cases hu : u ∈ Ioc (0 : ℝ) a
    · rw [indicator_of_mem (mem_Ioi.2 hu.1), indicator_of_mem hu, indicator_of_mem hu,
        ← ENNReal.ofReal_inv_of_pos hu.1, ← ENNReal.ofReal_mul (Real.rpow_nonneg hu.1.le _),
        ← Real.rpow_neg_one, ← Real.rpow_add hu.1, sub_eq_add_neg]
    · by_cases hu0 : u ∈ Ioi (0 : ℝ) <;> simp [hu, hu0]
  rw [hcongr, lintegral_indicator measurableSet_Ioc, setLIntegral_congr Ioo_ae_eq_Ioc.symm,
    TauCeti.lintegral_ofReal_rpow_Ioo (s := α - 1) (by linarith) ha.le, sub_add_cancel]

private lemma setLIntegral_Ici_neg_rpow_multHaar {α : ℝ} (hα : 0 < α) {a : ℝ} (ha : 0 < a) :
    ∫⁻ u in Ici a, ENNReal.ofReal (u ^ (-α)) ∂TauCeti.multHaar =
      ENNReal.ofReal (a ^ (-α) / α) := by
  have hm : Measurable fun u : ℝ ↦ (Ici a).indicator (fun u ↦ ENNReal.ofReal (u ^ (-α))) u :=
    (by fun_prop : Measurable fun u : ℝ ↦ ENNReal.ofReal (u ^ (-α))).indicator measurableSet_Ici
  rw [← lintegral_indicator measurableSet_Ici, ← TauCeti.map_multHaar_inv,
    lintegral_map hm measurable_inv]
  have hcongr : (fun v : ℝ ↦ (Ici a).indicator (fun u ↦ ENNReal.ofReal (u ^ (-α))) v⁻¹) =ᵐ[
      TauCeti.multHaar] (Ioc 0 a⁻¹).indicator (fun v ↦ ENNReal.ofReal (v ^ α)) := by
    filter_upwards [TauCeti.ae_pos_multHaar] with v hv
    by_cases hva : v ≤ a⁻¹
    · rw [indicator_of_mem (mem_Ici.2 ((le_inv_comm₀ ha hv).2 hva)),
        indicator_of_mem (mem_Ioc.2 ⟨hv, hva⟩), Real.inv_rpow hv.le, Real.rpow_neg hv.le, inv_inv]
    · rw [indicator_of_notMem fun (h : v⁻¹ ∈ Ici a) ↦ hva ((le_inv_comm₀ ha hv).1 h),
        indicator_of_notMem fun (h : v ∈ Ioc 0 a⁻¹) ↦ hva h.2]
  rw [lintegral_congr_ae hcongr, lintegral_indicator measurableSet_Ioc,
    setLIntegral_Ioc_rpow_multHaar hα (inv_pos.2 ha), Real.inv_rpow ha.le, Real.rpow_neg ha.le]

private lemma decreasingRearrangement_le_rpow_mul_eLorentzNorm {μ : Measure α} (f : α → ℝ≥0∞)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) {u : ℝ} (hu : 0 < u) :
    μ.decreasingRearrangement f u ≤ ENNReal.ofReal u ^ (-(p⁻¹).toReal) * eLorentzNorm f p ∞ μ := by
  have hle : ENNReal.ofReal u ^ (p⁻¹).toReal * μ.decreasingRearrangement f u ≤
      eLorentzNorm f p ∞ μ :=
    (eLorentzNorm_top_right f hp0 μ).symm ▸ le_iSup₂_of_le u hu (by simp [eNorm_eq_self])
  have hmul := mul_le_mul_right hle (ENNReal.ofReal u ^ (-(p⁻¹).toReal))
  rwa [← mul_assoc, ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 hu).ne' ENNReal.ofReal_ne_top,
    neg_add_cancel, ENNReal.rpow_zero, one_mul] at hmul

private lemma rpow_rearr_mul_rpow_le {μ : Measure α} (f : α → ℝ≥0∞)
    {p₀ p : ℝ≥0∞} {r γ u : ℝ} (hp0 : p ≠ 0) (hr0 : 0 < r) (hu : 0 < u)
    (hrel : ((p₀⁻¹).toReal - (p⁻¹).toReal) * r = γ) :
    (ENNReal.ofReal u ^ (p₀⁻¹).toReal * μ.decreasingRearrangement f u) ^ r ≤
      ENNReal.ofReal (u ^ γ) * eLorentzNorm f p ∞ μ ^ r := by
  refine (ENNReal.rpow_le_rpow (mul_le_mul_right
    (decreasingRearrangement_le_rpow_mul_eLorentzNorm f hp0 hu) _) hr0.le).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 hu).ne' ENNReal.ofReal_ne_top,
    ← sub_eq_add_neg, ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul,
    ENNReal.ofReal_rpow_of_pos hu, hrel]

private lemma setLIntegral_Ioc_rearr_rpow_le {μ : Measure α} (f : α → ℝ≥0∞)
    {p₀ p : ℝ≥0∞} {r α₀ a : ℝ} (hp0 : p ≠ 0) (hr0 : 0 < r) (hα₀ : 0 < α₀) (ha : 0 < a)
    (hrel : ((p₀⁻¹).toReal - (p⁻¹).toReal) * r = α₀) :
    ∫⁻ u in Ioc 0 a, (ENNReal.ofReal u ^ (p₀⁻¹).toReal *
        μ.decreasingRearrangement f u) ^ r ∂TauCeti.multHaar ≤
      ENNReal.ofReal (a ^ α₀ / α₀) * eLorentzNorm f p ∞ μ ^ r :=
  (setLIntegral_mono_ae' (g := fun u ↦ ENNReal.ofReal (u ^ α₀) *
      eLorentzNorm f p ∞ μ ^ r) measurableSet_Ioc
    (TauCeti.ae_pos_multHaar.mono fun _ hu _ ↦ rpow_rearr_mul_rpow_le f hp0 hr0 hu hrel)).trans_eq
    (by rw [lintegral_mul_const _ (by fun_prop), setLIntegral_Ioc_rpow_multHaar hα₀ ha])

private lemma setLIntegral_Ici_rearr_rpow_le {μ : Measure α} (f : α → ℝ≥0∞)
    {p₁ p : ℝ≥0∞} {r α₁ a : ℝ} (hp0 : p ≠ 0) (hr0 : 0 < r) (hα₁ : 0 < α₁) (ha : 0 < a)
    (hrel : ((p₁⁻¹).toReal - (p⁻¹).toReal) * r = -α₁) :
    ∫⁻ u in Ici a, (ENNReal.ofReal u ^ (p₁⁻¹).toReal *
        μ.decreasingRearrangement f u) ^ r ∂TauCeti.multHaar ≤
      ENNReal.ofReal (a ^ (-α₁) / α₁) * eLorentzNorm f p ∞ μ ^ r :=
  (setLIntegral_mono_ae' (g := fun u ↦ ENNReal.ofReal (u ^ (-α₁)) *
      eLorentzNorm f p ∞ μ ^ r) measurableSet_Ici
    (TauCeti.ae_pos_multHaar.mono fun _ hu _ ↦ rpow_rearr_mul_rpow_le f hp0 hr0 hu hrel)).trans_eq
    (by rw [lintegral_mul_const _ (by fun_prop), setLIntegral_Ici_neg_rpow_multHaar hα₁ ha])

private lemma ofReal_rpow_mul_rpow_rearr_ae {μ : Measure α} (f : α → ℝ≥0∞)
    {p' p : ℝ≥0∞} {r γ : ℝ} (hr0 : 0 < r) (hrel : γ + r * (p'⁻¹).toReal = r * (p⁻¹).toReal) :
    (fun u : ℝ ↦ ENNReal.ofReal (u ^ γ) *
        (ENNReal.ofReal u ^ (p'⁻¹).toReal * μ.decreasingRearrangement f u) ^ r) =ᵐ[TauCeti.multHaar]
      fun u : ℝ ↦ (ENNReal.ofReal u ^ (p⁻¹).toReal * μ.decreasingRearrangement f u) ^ r := by
  filter_upwards [TauCeti.ae_pos_multHaar] with u hu
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_pos hu,
    ENNReal.ofReal_rpow_of_pos hu, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _),
    ← Real.rpow_add hu, mul_comm (p'⁻¹).toReal r, hrel, mul_comm r (p⁻¹).toReal]

private abbrev calderonHyp (μ : Measure α) (ν : Measure β) (p₀ p₁ q₀ q₁ : ℝ≥0∞)
    (r m : ℝ) (A₀ A₁ : ℝ≥0∞) (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) : Prop :=
  ∀ t : ℝ, 0 < t → ν.decreasingRearrangement g t ≤
    A₀ * ENNReal.ofReal t ^ (-(q₀⁻¹).toReal) *
      (∫⁻ u in Ioc 0 (t ^ m), (ENNReal.ofReal u ^ (p₀⁻¹).toReal *
        μ.decreasingRearrangement f u) ^ r ∂TauCeti.multHaar) ^ r⁻¹ +
    A₁ * ENNReal.ofReal t ^ (-(q₁⁻¹).toReal) *
      (if p₁ = ∞ then μ.decreasingRearrangement f (t ^ m)
      else ENNReal.ofReal ((p₁.toReal / r) ^ r⁻¹) * ENNReal.ofReal (t ^ m) ^ (p₁⁻¹).toReal *
          μ.decreasingRearrangement f (t ^ m) +
        (∫⁻ u in Ici (t ^ m), (ENNReal.ofReal u ^ (p₁⁻¹).toReal *
          μ.decreasingRearrangement f u) ^ r ∂TauCeti.multHaar) ^ r⁻¹)

private lemma ofReal_half_mul_rpow {q : ℝ≥0∞} {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (2⁻¹ * t) ^ (-(q⁻¹).toReal) =
      ENNReal.ofReal (2 ^ (q⁻¹).toReal) * ENNReal.ofReal t ^ (-(q⁻¹).toReal) := by
  rw [ENNReal.ofReal_rpow_of_pos (by positivity : 0 < 2⁻¹ * t), ENNReal.ofReal_rpow_of_pos ht,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _), Real.mul_rpow (by norm_num) ht.le,
    Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le, inv_inv]

private lemma eLorentzNorm_top_of_calderon_rearrangement
    {μ : Measure α} {ν : Measure β} {p₀ p₁ q₀ q₁ p q : ℝ≥0∞} {r m α₀ α₁ : ℝ} {A₀ A₁ : ℝ≥0∞}
    (hp₁0 : p₁ ≠ 0) (hp_ne0 : p ≠ 0) (hq_ne0 : q ≠ 0)
    (hr0 : 0 < r) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hp0_sub : ((p₀⁻¹).toReal - (p⁻¹).toReal) * r = α₀)
    (hp1_rel : α₁ + r * (p₁⁻¹).toReal = r * (p⁻¹).toReal)
    (hp1_sub : ((p₁⁻¹).toReal - (p⁻¹).toReal) * r = -α₁)
    (htq0 : ∀ t : ℝ, 0 < t → ENNReal.ofReal t ^ ((q⁻¹).toReal - (q₀⁻¹).toReal) =
      ENNReal.ofReal ((t ^ m) ^ (-(α₀ / r))))
    (htq1 : ∀ t : ℝ, 0 < t → ENNReal.ofReal t ^ ((q⁻¹).toReal - (q₁⁻¹).toReal) =
      ENNReal.ofReal ((t ^ m) ^ (α₁ / r))) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (f : α → ℝ≥0∞) (g : β → ℝ≥0∞),
      calderonHyp μ ν p₀ p₁ q₀ q₁ r m A₀ A₁ f g →
      eLorentzNorm g q ∞ ν ≤ K * (A₀ + A₁) * eLorentzNorm f p ∞ μ := by
  set c₀ : ℝ := α₀⁻¹ ^ r⁻¹
  set c₁ : ℝ := if p₁ = ∞ then 1 else (p₁.toReal / r) ^ r⁻¹ + α₁⁻¹ ^ r⁻¹
  refine ⟨ENNReal.ofReal (max c₀ c₁), ENNReal.ofReal_ne_top, fun f g hbg ↦ ?_⟩
  set M : ℝ≥0∞ := eLorentzNorm f p ∞ μ
  rw [eLorentzNorm_top_right g hq_ne0 ν]; refine iSup₂_le fun t (ht : 0 < t) ↦ ?_
  set a : ℝ := t ^ m; have ha : 0 < a := Real.rpow_pos_of_pos ht m
  have hmul := mul_le_mul_right (hbg t ht) (ENNReal.ofReal t ^ (q⁻¹).toReal)
  simp only [eNorm_eq_self]
  have hq_split : ∀ (q' X A : ℝ≥0∞), ENNReal.ofReal t ^ (q⁻¹).toReal *
      (A * ENNReal.ofReal t ^ (-(q'⁻¹).toReal) * X) =
      A * (ENNReal.ofReal t ^ ((q⁻¹).toReal - (q'⁻¹).toReal) * X) := fun q' X A ↦ by
    rw [sub_eq_add_neg, ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 ht).ne'
      ENNReal.ofReal_ne_top]; ring
  have hterm0 : ENNReal.ofReal t ^ (q⁻¹).toReal * (A₀ * ENNReal.ofReal t ^ (-(q₀⁻¹).toReal) *
      (∫⁻ u in Ioc 0 a, (ENNReal.ofReal u ^ (p₀⁻¹).toReal *
        μ.decreasingRearrangement f u) ^ r ∂TauCeti.multHaar) ^ r⁻¹) ≤
      ENNReal.ofReal c₀ * A₀ * M := by
    have hrpow := ENNReal.rpow_le_rpow
      (setLIntegral_Ioc_rearr_rpow_le (μ := μ) f hp_ne0 hr0 hα₀ ha hp0_sub) (inv_nonneg.2 hr0.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr0.le), ← ENNReal.rpow_mul,
      mul_inv_cancel₀ hr0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_pos (div_pos (Real.rpow_pos_of_pos ha _) hα₀), div_eq_mul_inv,
      Real.mul_rpow (Real.rpow_nonneg ha.le _) (inv_nonneg.2 hα₀.le),
      ← Real.rpow_mul ha.le, ← div_eq_mul_inv] at hrpow
    rw [hq_split q₀ _ A₀, htq0 t ht]
    refine (mul_le_mul_right (mul_le_mul_right hrpow _) A₀).trans_eq ?_
    rw [← mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _),
      ← mul_assoc (a ^ _), ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul]
    dsimp [c₀, M]; ring
  have hterm1 : ENNReal.ofReal t ^ (q⁻¹).toReal * (A₁ * ENNReal.ofReal t ^ (-(q₁⁻¹).toReal) *
      (if p₁ = ∞ then μ.decreasingRearrangement f a
      else ENNReal.ofReal ((p₁.toReal / r) ^ r⁻¹) *
          ENNReal.ofReal a ^ (p₁⁻¹).toReal * μ.decreasingRearrangement f a +
        (∫⁻ u in Ici a, (ENNReal.ofReal u ^ (p₁⁻¹).toReal *
          μ.decreasingRearrangement f u) ^ r ∂TauCeti.multHaar) ^ r⁻¹)) ≤
      ENNReal.ofReal c₁ * A₁ * M := by
    have ha_le_M : ENNReal.ofReal a ^ (p⁻¹).toReal * μ.decreasingRearrangement f a ≤ M := by
      dsimp [M]; rw [eLorentzNorm_top_right f hp_ne0 μ]; exact le_iSup₂_of_le a ha (by simp)
    rw [hq_split q₁ _ A₁, htq1 t ht]
    rcases eq_or_ne p₁ ∞ with rfl | hp₁top
    · simp only [↓reduceIte, c₁, ENNReal.ofReal_one, one_mul]
      rw [show α₁ / r = (p⁻¹).toReal by
          rw [show α₁ = r * (p⁻¹).toReal by simpa using hp1_rel, mul_div_cancel_left₀ _ hr0.ne'],
        ← ENNReal.ofReal_rpow_of_pos ha]; exact mul_le_mul_right ha_le_M A₁
    · rw [ite_eq_right_iff.2 fun h ↦ (hp₁top h).elim]
      have hp₁ : 0 < p₁.toReal := ENNReal.toReal_pos hp₁0 hp₁top
      have hpart1 : ENNReal.ofReal (a ^ (α₁ / r)) * (ENNReal.ofReal ((p₁.toReal / r) ^ r⁻¹) *
          ENNReal.ofReal a ^ (p₁⁻¹).toReal * μ.decreasingRearrangement f a) ≤
          ENNReal.ofReal ((p₁.toReal / r) ^ r⁻¹) * M := by
        have hexp : α₁ / r + (p₁⁻¹).toReal = (p⁻¹).toReal :=
          mul_left_cancel₀ hr0.ne' <| by rw [mul_add, mul_div_cancel₀ _ hr0.ne']; exact hp1_rel
        refine le_trans ?_ (mul_le_mul_right ha_le_M (ENNReal.ofReal ((p₁.toReal / r) ^ r⁻¹)))
        rw [← ENNReal.ofReal_rpow_of_pos ha, ← hexp,
          ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 ha).ne' ENNReal.ofReal_ne_top]; ring_nf; rfl
      have hpart2 : ENNReal.ofReal (a ^ (α₁ / r)) * (∫⁻ u in Ici a,
          (ENNReal.ofReal u ^ (p₁⁻¹).toReal * μ.decreasingRearrangement f u) ^ r
            ∂TauCeti.multHaar) ^ r⁻¹ ≤ ENNReal.ofReal (α₁⁻¹ ^ r⁻¹) * M := by
        have h := ENNReal.rpow_le_rpow
          (setLIntegral_Ici_rearr_rpow_le (μ := μ) f hp_ne0 hr0 hα₁ ha hp1_sub)
          (inv_nonneg.2 hr0.le)
        rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr0.le), ← ENNReal.rpow_mul,
          mul_inv_cancel₀ hr0.ne', ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_pos (div_pos (Real.rpow_pos_of_pos ha _) hα₁), div_eq_mul_inv,
          Real.mul_rpow (Real.rpow_nonneg ha.le _) (inv_nonneg.2 hα₁.le),
          ← Real.rpow_mul ha.le, neg_mul, ← div_eq_mul_inv] at h
        refine (mul_le_mul_right h _).trans_eq ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _),
          ← mul_assoc (a ^ _), ← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero, one_mul]
      have hc1_eq : ENNReal.ofReal c₁ =
          ENNReal.ofReal ((p₁.toReal / r) ^ r⁻¹) + ENNReal.ofReal (α₁⁻¹ ^ r⁻¹) := by
        dsimp [c₁]; rw [ite_eq_right_iff.2 fun h ↦ (hp₁top h).elim, ENNReal.ofReal_add
          (Real.rpow_nonneg (div_nonneg hp₁.le hr0.le) _)
          (Real.rpow_nonneg (inv_nonneg.2 hα₁.le) _)]
      exact (mul_le_mul_right ((mul_add _ _ _).trans_le (add_le_add hpart1 hpart2)) A₁).trans_eq
        (by rw [hc1_eq]; ring)
  rw [mul_add] at hmul
  exact (hmul.trans (add_le_add hterm0 hterm1)).trans
    ((add_le_add (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      A₀) M) (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _))
      A₁) M)).trans_eq (by ring))

private lemma ofReal_rpow_mul_inv_rpow_eq {t a α : ℝ} {q q' r : ℝ≥0∞}
    (ht : 0 < t) (ha : 0 < a) (hr0 : 0 < r.toReal)
    (htq : ENNReal.ofReal t ^ ((q⁻¹).toReal - (q'⁻¹).toReal) = ENNReal.ofReal (a ^ (α / r.toReal)))
    (X A : ℝ≥0∞) :
    (ENNReal.ofReal t ^ (q⁻¹).toReal * (A * ENNReal.ofReal t ^ (-(q'⁻¹).toReal) * X)) ^ r.toReal =
      A ^ r.toReal * (ENNReal.ofReal (a ^ α) * X ^ r.toReal) := by
  have he : ENNReal.ofReal t ^ (q⁻¹).toReal * (A * ENNReal.ofReal t ^ (-(q'⁻¹).toReal) * X) =
      A * (ENNReal.ofReal (a ^ (α / r.toReal)) * X) := by
    rw [← htq, sub_eq_add_neg, ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 ht).ne'
      ENNReal.ofReal_ne_top]; ring
  rw [he, ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ha _), ← Real.rpow_mul ha.le,
    div_mul_cancel₀ _ hr0.ne']

private lemma calderon_pt_bound_fin {μ : Measure α} {ν : Measure β} {p₀ p₁ q₀ q₁ p q : ℝ≥0∞}
    {r m α₀ α₁ : ℝ} {A₀ A₁ : ℝ≥0∞} (f : α → ℝ≥0∞) (g : β → ℝ≥0∞)
    (hp₁0 : p₁ ≠ 0) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hp1_rel : α₁ + r * (p₁⁻¹).toReal = r * (p⁻¹).toReal)
    (htq0 : ∀ t : ℝ, 0 < t → ENNReal.ofReal t ^ ((q⁻¹).toReal - (q₀⁻¹).toReal) =
      ENNReal.ofReal ((t ^ m) ^ (-(α₀ / r))))
    (htq1 : ∀ t : ℝ, 0 < t → ENNReal.ofReal t ^ ((q⁻¹).toReal - (q₁⁻¹).toReal) =
      ENNReal.ofReal ((t ^ m) ^ (α₁ / r)))
    (hbg : calderonHyp μ ν p₀ p₁ q₀ q₁ r m A₀ A₁ f g) :
    ∀ᵐ t ∂TauCeti.multHaar,
      (ENNReal.ofReal t ^ (q⁻¹).toReal * ν.decreasingRearrangement g t) ^ r ≤
        A₀ ^ r * (ENNReal.ofReal ((t ^ m) ^ (-α₀)) * ∫⁻ u in Ioc 0 (t ^ m),
          (ENNReal.ofReal u ^ (p₀⁻¹).toReal * μ.decreasingRearrangement f u) ^ r
            ∂TauCeti.multHaar) +
        A₁ ^ r * (if p₁ = ∞ then (ENNReal.ofReal (t ^ m) ^ (p⁻¹).toReal *
            μ.decreasingRearrangement f (t ^ m)) ^ r
          else ENNReal.ofReal (p₁.toReal / r) * (ENNReal.ofReal (t ^ m) ^ (p⁻¹).toReal *
              μ.decreasingRearrangement f (t ^ m)) ^ r +
            ENNReal.ofReal ((t ^ m) ^ α₁) * ∫⁻ u in Ici (t ^ m),
              (ENNReal.ofReal u ^ (p₁⁻¹).toReal *
                μ.decreasingRearrangement f u) ^ r ∂TauCeti.multHaar) := by
  filter_upwards [TauCeti.ae_pos_multHaar] with t ht
  set a : ℝ := t ^ m; have ha : 0 < a := Real.rpow_pos_of_pos ht m
  have hmul := mul_le_mul_right (hbg t ht) (ENNReal.ofReal t ^ (q⁻¹).toReal); rw [mul_add] at hmul
  refine ((ENNReal.rpow_le_rpow hmul hr0.le).trans
    (ENNReal.rpow_add_le_add_rpow _ _ hr0.le hr1)).trans (add_le_add ?_ ?_)
  · have h0 := ofReal_rpow_mul_inv_rpow_eq (q := q) (q' := q₀) (r := ENNReal.ofReal r)
      ht ha (by simpa [hr0.le] using hr0)
      (by rw [ENNReal.toReal_ofReal hr0.le, neg_div]; exact htq0 t ht)
      ((∫⁻ u in Ioc 0 a, (ENNReal.ofReal u ^ (p₀⁻¹).toReal *
        μ.decreasingRearrangement f u) ^ r ∂TauCeti.multHaar) ^ r⁻¹) A₀
    simp only [ENNReal.toReal_ofReal hr0.le] at h0
    rw [h0, ← ENNReal.rpow_mul, inv_mul_cancel₀ hr0.ne', ENNReal.rpow_one]
  · have h1 := ofReal_rpow_mul_inv_rpow_eq (q := q) (q' := q₁) (r := ENNReal.ofReal r)
      ht ha (by simpa [hr0.le] using hr0) (by rw [ENNReal.toReal_ofReal hr0.le]; exact htq1 t ht)
    simp only [ENNReal.toReal_ofReal hr0.le] at h1; rw [h1 _ A₁]; refine mul_le_mul_right ?_ _
    rcases eq_or_ne p₁ ∞ with rfl | hp₁top
    · simp only [↓reduceIte]
      rw [show α₁ = r * (p⁻¹).toReal by simpa using hp1_rel,
        ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul,
        ENNReal.ofReal_rpow_of_pos ha, mul_comm (p⁻¹).toReal r]
    · simp only [hp₁top, ↓reduceIte]; have hp₁ : 0 < p₁.toReal := ENNReal.toReal_pos hp₁0 hp₁top
      refine (mul_le_mul_right (ENNReal.rpow_add_le_add_rpow _ _ hr0.le hr1) _).trans_eq ?_
      rw [mul_add, ← ENNReal.rpow_mul, inv_mul_cancel₀ hr0.ne', ENNReal.rpow_one]; congr 1
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (div_pos hp₁ hr0) _),
        ← Real.rpow_mul (div_nonneg hp₁.le hr0.le), inv_mul_cancel₀ hr0.ne', Real.rpow_one,
        ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_pos ha, ← mul_assoc (ENNReal.ofReal (a ^ α₁)),
        mul_left_comm (ENNReal.ofReal (a ^ α₁)), mul_assoc (ENNReal.ofReal (p₁.toReal / r))]
      congr 1
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _), ← Real.rpow_add ha,
        mul_comm (p₁⁻¹).toReal r, hp1_rel, mul_comm r (p⁻¹).toReal,
        ← ENNReal.ofReal_rpow_of_pos ha, ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul]

private lemma eLorentzNorm_finite_of_calderon_rearrangement
    {μ : Measure α} {ν : Measure β} {p₀ p₁ q₀ q₁ p q s : ℝ≥0∞} {r m α₀ α₁ : ℝ} {A₀ A₁ : ℝ≥0∞}
    (hp₁0 : p₁ ≠ 0) (hp_ne0 : p ≠ 0) (hq_ne0 : q ≠ 0)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hs0 : s ≠ 0) (hstop : s ≠ ∞) (hsr_le : r ≤ s.toReal)
    (hm : m ≠ 0) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hp0_rel : -α₀ + r * (p₀⁻¹).toReal = r * (p⁻¹).toReal)
    (hp1_rel : α₁ + r * (p₁⁻¹).toReal = r * (p⁻¹).toReal)
    (htq0 : ∀ t : ℝ, 0 < t → ENNReal.ofReal t ^ ((q⁻¹).toReal - (q₀⁻¹).toReal) =
      ENNReal.ofReal ((t ^ m) ^ (-(α₀ / r))))
    (htq1 : ∀ t : ℝ, 0 < t → ENNReal.ofReal t ^ ((q⁻¹).toReal - (q₁⁻¹).toReal) =
      ENNReal.ofReal ((t ^ m) ^ (α₁ / r))) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (f : α → ℝ≥0∞) (g : β → ℝ≥0∞),
      calderonHyp μ ν p₀ p₁ q₀ q₁ r m A₀ A₁ f g →
      eLorentzNorm g q s ν ≤ K * (A₀ + A₁) * eLorentzNorm f p s μ := by
  set sr : ℝ≥0∞ := ENNReal.ofReal (s.toReal / r)
  have hsr0 : sr ≠ 0 := (ENNReal.ofReal_pos.2 (div_pos (ENNReal.toReal_pos hs0 hstop) hr0)).ne'
  have hsr1 : 1 ≤ sr := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal ((one_le_div hr0).2 hsr_le)
  set c_pow : ℝ := |m| ^ (-sr.toReal⁻¹)
  set d₀ : ℝ := c_pow * α₀⁻¹
  set d₁ : ℝ := c_pow * (if p₁ = ∞ then 1 else p₁.toReal / r + α₁⁻¹)
  set D : ℝ := max d₀ d₁
  have hc_pow_pos : 0 < c_pow := Real.rpow_pos_of_pos (abs_pos.2 hm) _
  have hD_pos : 0 < D := lt_of_lt_of_le (mul_pos hc_pow_pos (inv_pos.2 hα₀)) (le_max_left _ _)
  refine ⟨ENNReal.ofReal ((2 * D) ^ r⁻¹), ENNReal.ofReal_ne_top, fun f g hbg ↦ ?_⟩
  set F : ℝ → ℝ≥0∞ := fun u ↦ (ENNReal.ofReal u ^ (p⁻¹).toReal * μ.decreasingRearrangement f u) ^ r
  set H₀ : ℝ → ℝ≥0∞ := fun u ↦
    (ENNReal.ofReal u ^ (p₀⁻¹).toReal * μ.decreasingRearrangement f u) ^ r
  set H₁ : ℝ → ℝ≥0∞ := fun u ↦
    (ENNReal.ofReal u ^ (p₁⁻¹).toReal * μ.decreasingRearrangement f u) ^ r
  have hmr : ∀ q' : ℝ≥0∞, Measurable fun u : ℝ ↦
      (ENNReal.ofReal u ^ (q'⁻¹).toReal * μ.decreasingRearrangement f u) ^ r := fun _ ↦
    ((ENNReal.measurable_ofReal.pow_const _).mul
      (μ.measurable_decreasingRearrangement f)).pow_const r
  set G_lhs : ℝ → ℝ≥0∞ := fun t ↦
    (ENNReal.ofReal t ^ (q⁻¹).toReal * ν.decreasingRearrangement g t) ^ r
  have hG_lhs_meas : Measurable G_lhs :=
    ((ENNReal.measurable_ofReal.pow_const _).mul
      (ν.measurable_decreasingRearrangement g)).pow_const r
  set U₀ : ℝ → ℝ≥0∞ :=
    fun v ↦ ENNReal.ofReal (v ^ (-α₀)) * ∫⁻ u in Ioc 0 v, H₀ u ∂TauCeti.multHaar
  set U₁ : ℝ → ℝ≥0∞ := fun v ↦ if p₁ = ∞ then F v else ENNReal.ofReal (p₁.toReal / r) * F v +
    ENNReal.ofReal (v ^ α₁) * ∫⁻ u in Ici v, H₁ u ∂TauCeti.multHaar
  have hF_meas := hmr p
  have hU₀_meas : Measurable U₀ := ((measurable_id.pow_const _).ennreal_ofReal).mul
    (Monotone.measurable fun _ _ hv ↦ lintegral_mono_set (Ioc_subset_Ioc_right hv))
  have hU₁_meas : Measurable U₁ := by
    by_cases hp₁top : p₁ = ∞
    · rw [show U₁ = F from funext fun v ↦ ite_eq_left hp₁top]; exact hF_meas
    · simp only [U₁, hp₁top, ↓reduceIte]
      exact (measurable_const.mul hF_meas).add (((measurable_id.pow_const _).ennreal_ofReal).mul
        (Antitone.measurable fun _ _ hv ↦ lintegral_mono_set (Ici_subset_Ici.2 hv)))
  have hU₀_bd : eLpNorm (fun t : ℝ ↦ U₀ (t ^ m)) sr TauCeti.multHaar ≤
      ENNReal.ofReal d₀ * eLpNorm F sr TauCeti.multHaar := by
    rw [TauCeti.eLpNorm_rpow_multHaar hm hsr0 hU₀_meas.aestronglyMeasurable]
    refine (mul_le_mul_right (TauCeti.eLpNorm_rpow_neg_mul_setLIntegral_Ioc_multHaar_le hα₀ hsr1
      (hmr p₀).aemeasurable) _).trans_eq ?_
    rw [eLpNorm_congr_ae (ofReal_rpow_mul_rpow_rearr_ae (μ := μ) f hr0 hp0_rel),
      ← mul_assoc, ← ENNReal.ofReal_mul hc_pow_pos.le]
  have hU₁_bd : eLpNorm (fun t : ℝ ↦ U₁ (t ^ m)) sr TauCeti.multHaar ≤
      ENNReal.ofReal d₁ * eLpNorm F sr TauCeti.multHaar := by
    rw [TauCeti.eLpNorm_rpow_multHaar hm hsr0 hU₁_meas.aestronglyMeasurable]
    rcases eq_or_ne p₁ ∞ with rfl | hp₁top
    · simp [U₁, d₁, c_pow]
    · have hp₁ : 0 < p₁.toReal := ENNReal.toReal_pos hp₁0 hp₁top
      simp only [U₁, d₁, hp₁top, ↓reduceIte]
      have h1 : eLpNorm (fun v : ℝ ↦ ENNReal.ofReal (p₁.toReal / r) * F v) sr TauCeti.multHaar =
          ENNReal.ofReal (p₁.toReal / r) * eLpNorm F sr TauCeti.multHaar :=
        eLpNorm_const_mul_ennreal hF_meas.aestronglyMeasurable
      have h2 := (TauCeti.eLpNorm_rpow_mul_setLIntegral_Ici_multHaar_le hα₁ hsr1
        (hmr p₁).aemeasurable).trans_eq
        (by rw [eLpNorm_congr_ae (ofReal_rpow_mul_rpow_rearr_ae (μ := μ) f hr0 hp1_rel)])
      refine (mul_le_mul_right ((eLpNorm_add_le hsr1).trans ((add_le_add h1.le h2).trans_eq
        (by rw [← add_mul, ← ENNReal.ofReal_add (div_nonneg hp₁.le hr0.le)
          (inv_nonneg.2 hα₁.le)]))) _).trans_eq ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul hc_pow_pos.le]
  have hnorm_r : eLorentzNorm g q s ν ^ r ≤
      ENNReal.ofReal (2 * D) * (A₀ + A₁) ^ r * eLorentzNorm f p s μ ^ r := by
    rw [eLorentzNorm_rpow_eq_eLpNorm_multHaar g hq_ne0 hs0 hstop hr0 ν,
      eLorentzNorm_rpow_eq_eLpNorm_multHaar f hp_ne0 hs0 hstop hr0 μ]
    have hpt := (calderon_pt_bound_fin f g hp₁0 hr0 hr1 hp1_rel htq0 htq1 hbg).mono fun t ht ↦ by
      simpa only [eNorm_eq_self, G_lhs, U₀, U₁, F, H₀, H₁] using ht
    have htri : eLpNorm (fun t : ℝ ↦ A₀ ^ r * U₀ (t ^ m) + A₁ ^ r * U₁ (t ^ m)) sr
          TauCeti.multHaar ≤ A₀ ^ r * eLpNorm (fun t : ℝ ↦ U₀ (t ^ m)) sr TauCeti.multHaar +
          A₁ ^ r * eLpNorm (fun t : ℝ ↦ U₁ (t ^ m)) sr TauCeti.multHaar := by
      refine (eLpNorm_add_le (f := fun t : ℝ ↦ A₀ ^ r * U₀ (t ^ m))
        (g := fun t : ℝ ↦ A₁ ^ r * U₁ (t ^ m)) hsr1).trans_eq ?_
      rw [eLpNorm_const_mul_ennreal (f := fun t : ℝ ↦ U₀ (t ^ m))
          (hU₀_meas.comp (measurable_id.pow_const m)).aestronglyMeasurable,
        eLpNorm_const_mul_ennreal (f := fun t : ℝ ↦ U₁ (t ^ m))
          (hU₁_meas.comp (measurable_id.pow_const m)).aestronglyMeasurable]
    have hA_sum : A₀ ^ r + A₁ ^ r ≤ 2 * (A₀ + A₁) ^ r := by
      simpa [two_mul] using add_le_add (ENNReal.rpow_le_rpow le_self_add hr0.le)
        (ENNReal.rpow_le_rpow le_add_self hr0.le)
    have hstep := (eLpNorm_mono_eNorm_ae hG_lhs_meas.aestronglyMeasurable hpt).trans
      (htri.trans (add_le_add (mul_le_mul_right hU₀_bd _) (mul_le_mul_right hU₁_bd _)))
    have hD_le : A₀ ^ r * (ENNReal.ofReal d₀ * eLpNorm F sr TauCeti.multHaar) +
        A₁ ^ r * (ENNReal.ofReal d₁ * eLpNorm F sr TauCeti.multHaar) ≤
        ENNReal.ofReal D * (A₀ ^ r + A₁ ^ r) * eLpNorm F sr TauCeti.multHaar :=
      (add_le_add
        (mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left d₀ d₁)) _) _)
        (mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right d₀ d₁)) _) _))
        |>.trans_eq (by ring)
    refine (hstep.trans (hD_le.trans (mul_le_mul_left (mul_le_mul_right hA_sum _) _))).trans_eq ?_
    simp only [eNorm_eq_self, F]
    rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]; ring
  have hrpow := ENNReal.rpow_le_rpow hnorm_r (inv_nonneg.2 hr0.le)
  rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hr0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr0.le),
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr0.le), ← ENNReal.rpow_mul,
    mul_inv_cancel₀ hr0.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul, mul_inv_cancel₀ hr0.ne',
    ENNReal.rpow_one, ENNReal.ofReal_rpow_of_pos (mul_pos two_pos hD_pos)] at hrpow

private lemma calderon_exponents {p₀ p₁ q₀ q₁ p q : ℝ≥0∞} {θ r : ℝ}
    (hp₀0 : p₀ ≠ 0) (hp₀lt : p₀ < p₁) (hq₀0 : q₀ ≠ 0) (hq₁0 : q₁ ≠ 0) (hqneq : q₀ ≠ q₁)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hr0 : 0 < r)
    (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq_eq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) :
    let Δp := (p₀⁻¹).toReal - (p₁⁻¹).toReal
    let Δq := (q₀⁻¹).toReal - (q₁⁻¹).toReal
    let α₀ := r * θ * Δp
    let α₁ := r * (1 - θ) * Δp
    0 < Δp ∧ Δq / Δp ≠ 0 ∧ 0 < α₀ ∧ 0 < α₁ ∧
      -α₀ + r * (p₀⁻¹).toReal = r * (p⁻¹).toReal ∧ α₁ + r * (p₁⁻¹).toReal = r * (p⁻¹).toReal ∧
      (∀ t : ℝ, 0 < t → ENNReal.ofReal t ^ ((q⁻¹).toReal - (q₀⁻¹).toReal) =
        ENNReal.ofReal ((t ^ (Δq / Δp)) ^ (-(α₀ / r)))) ∧
      (∀ t : ℝ, 0 < t → ENNReal.ofReal t ^ ((q⁻¹).toReal - (q₁⁻¹).toReal) =
        ENNReal.ofReal ((t ^ (Δq / Δp)) ^ (α₁ / r))) := by
  have hp₁0 : p₁ ≠ 0 := ((pos_iff_ne_zero.2 hp₀0).trans hp₀lt).ne'
  have hinv_real : ∀ {a b c : ℝ≥0∞}, a ≠ 0 → b ≠ 0 →
      c⁻¹ = ENNReal.ofReal (1 - θ) * a⁻¹ + ENNReal.ofReal θ * b⁻¹ →
      (c⁻¹).toReal = (1 - θ) * (a⁻¹).toReal + θ * (b⁻¹).toReal := fun ha hb hc ↦ by
    rw [TauCeti.inv_eq_ofReal_of_inv_eq ha hb (Ioo_subset_Icc_self hθ) hc,
      ENNReal.toReal_ofReal (add_nonneg (mul_nonneg (sub_nonneg.2 hθ.2.le)
        ENNReal.toReal_nonneg) (mul_nonneg hθ.1.le ENNReal.toReal_nonneg))]
  have hp_inv_real := hinv_real hp₀0 hp₁0 hp_eq; have hq_inv_real := hinv_real hq₀0 hq₁0 hq_eq
  have hΔp : 0 < (p₀⁻¹).toReal - (p₁⁻¹).toReal :=
    sub_pos.2 (ENNReal.toReal_strict_mono (ENNReal.inv_ne_top.2 hp₀0) (ENNReal.inv_lt_inv.2 hp₀lt))
  have hq_inv_ne : (q₀⁻¹).toReal ≠ (q₁⁻¹).toReal := fun h ↦ hqneq <| by
    have hinv : q₀⁻¹ = q₁⁻¹ := by
      rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hq₀0),
        ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hq₁0), h]
    simpa using congrArg Inv.inv hinv
  refine ⟨hΔp, div_ne_zero (sub_ne_zero.2 hq_inv_ne) hΔp.ne', mul_pos (mul_pos hr0 hθ.1) hΔp,
    mul_pos (mul_pos hr0 (sub_pos.2 hθ.2)) hΔp, by rw [hp_inv_real]; ring,
    by rw [hp_inv_real]; ring, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [ENNReal.ofReal_rpow_of_pos ht, ← Real.rpow_mul ht.le]; congr 2
    apply mul_left_cancel₀ hr0.ne'; rw [show (q⁻¹).toReal - (q₀⁻¹).toReal =
      -θ * ((q₀⁻¹).toReal - (q₁⁻¹).toReal) by rw [hq_inv_real]; ring]; field_simp
  · rw [ENNReal.ofReal_rpow_of_pos ht, ← Real.rpow_mul ht.le]; congr 2
    apply mul_left_cancel₀ hr0.ne'; rw [show (q⁻¹).toReal - (q₁⁻¹).toReal =
      (1 - θ) * ((q₀⁻¹).toReal - (q₁⁻¹).toReal) by rw [hq_inv_real]; ring]; field_simp

private lemma eLorentzNorm_le_of_calderon_rearrangement
    {μ : Measure α} {ν : Measure β} {p₀ p₁ q₀ q₁ p q s : ℝ≥0∞} {θ r : ℝ} {A₀ A₁ : ℝ≥0∞}
    (hp₀0 : p₀ ≠ 0) (hp₀lt : p₀ < p₁) (hq₀0 : q₀ ≠ 0) (hq₁0 : q₁ ≠ 0) (hqneq : q₀ ≠ q₁)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hr0 : 0 < r) (hr1 : r ≤ 1) (hs0 : s ≠ 0)
    (hsr : r ≤ s.toReal ∨ s = ∞)
    (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq_eq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (f : α → ℝ≥0∞) (g : β → ℝ≥0∞),
      calderonHyp μ ν p₀ p₁ q₀ q₁ r (((q₀⁻¹).toReal - (q₁⁻¹).toReal) /
        ((p₀⁻¹).toReal - (p₁⁻¹).toReal)) A₀ A₁ f g →
      eLorentzNorm g q s ν ≤ K * (A₀ + A₁) * eLorentzNorm f p s μ := by
  have hp₁0 : p₁ ≠ 0 := ((pos_iff_ne_zero.2 hp₀0).trans hp₀lt).ne'
  have hp_ne0 := interp_ne_zero hp₀0 hp₁0 hp_eq
  have hq_ne0 := interp_ne_zero hq₀0 hq₁0 hq_eq
  obtain ⟨_, hm, hα₀, hα₁, hp0_rel, hp1_rel, htq0, htq1⟩ :=
    calderon_exponents hp₀0 hp₀lt hq₀0 hq₁0 hqneq hθ hr0 hp_eq hq_eq
  rcases eq_or_ne s ∞ with rfl | hstop
  · exact eLorentzNorm_top_of_calderon_rearrangement hp₁0 hp_ne0 hq_ne0 hr0 hα₀ hα₁
      (by nlinarith [hp0_rel]) hp1_rel (by nlinarith [hp1_rel]) htq0 htq1
  · exact eLorentzNorm_finite_of_calderon_rearrangement hp₁0 hp_ne0 hq_ne0 hr0 hr1 hs0 hstop
      (hsr.resolve_right hstop) hm hα₀ hα₁ hp0_rel hp1_rel htq0 htq1

private lemma zero_lt_ite_top (q : ℝ≥0∞) (hq0 : q ≠ 0) :
    0 < if q = ∞ then (1 : ℝ) else q.toReal := by
  split_ifs with h <;> [exact one_pos; exact ENNReal.toReal_pos hq0 h]

private lemma truncBelow_part1_le {T : (α → ℝ≥0∞) → β → ℝ≥0∞} {μ : Measure α} {ν : Measure β}
    [SigmaFinite ν] {p₁ q₁ p C₁ : ℝ≥0∞} {r α₁ a t : ℝ} (hp₁0 : p₁ ≠ 0) (hq₁0 : q₁ ≠ 0)
    (hC₁ : C₁ ≠ ∞) (hp_ne0 : p ≠ 0) (hp_ne_top : p ≠ ∞) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hrq₁ : q₁ ≠ ∞ → r < q₁.toReal) (ht : 0 < t) (ha : 0 < a) (hα₁ : 0 < α₁)
    (hp1_rel : α₁ + r * (p₁⁻¹).toReal = r * (p⁻¹).toReal)
    (hmono : Monotone T)
    (hsmul : ∀ (c : ℝ≥0∞) (g : α → ℝ≥0∞), T (fun x ↦ c * g x) ≤ fun y ↦ c * T g y)
    (hsum : ∀ (g : ℕ → α → ℝ≥0∞) (y : β), T (fun x ↦ ∑' n, g n x) y ≤ ∑' n, T (g n) y)
    (hmeas : ∀ E : Set α, MeasurableSet E → μ E < ∞ → AEMeasurable (T (E.indicator 1)) ν)
    (hT₁ : HasRestrictedWeakType T μ ν p₁ q₁ C₁)
    {g : α → ℝ≥0∞} (hg_meas : Measurable g) (hfin_top : eLorentzNorm g p ∞ μ < ∞)
    (hh_top : μ.decreasingRearrangement g a < ∞) :
    ν.decreasingRearrangement (T (fun x ↦ min (g x) (μ.decreasingRearrangement g a))) (2⁻¹ * t) ≤
      (ENNReal.ofReal (2 ^ (q₁⁻¹).toReal) *
        (if p₁ = ∞ then ENNReal.ofReal (((1 - (2 : ℝ) ^ (-r))⁻¹ *
            if q₁ = ∞ then 1 else (q₁.toReal / r) / (q₁.toReal / r - 1)) ^ r⁻¹) * C₁
        else ENNReal.ofReal (((4 : ℝ) ^ r * r / (p₁.toReal * ((2 : ℝ) ^ r - 1)) *
            if q₁ = ∞ then 1 else (q₁.toReal / r) / (q₁.toReal / r - 1)) ^ r⁻¹) * C₁ *
          ENNReal.ofReal (2 ^ (r⁻¹ - 1)))) * ENNReal.ofReal t ^ (-(q₁⁻¹).toReal) *
        (if p₁ = ∞ then μ.decreasingRearrangement g a
        else ENNReal.ofReal ((p₁.toReal / r) ^ r⁻¹) * ENNReal.ofReal a ^ (p₁⁻¹).toReal *
            μ.decreasingRearrangement g a +
          (∫⁻ u in Ici a, (ENNReal.ofReal u ^ (p₁⁻¹).toReal *
            μ.decreasingRearrangement g u) ^ r ∂TauCeti.multHaar) ^ r⁻¹) := by
  set h := μ.decreasingRearrangement g a; set g₁ : α → ℝ≥0∞ := fun x ↦ min (g x) h
  have hg₁_meas : Measurable g₁ := hg_meas.min measurable_const
  have ht2 : 0 < 2⁻¹ * t := by positivity
  have h1 := decreasingRearrangement_le_rpow_mul_eLorentzNorm (μ := ν) (T g₁) hq₁0 ht2
  rw [ofReal_half_mul_rpow ht] at h1
  rcases eq_or_ne p₁ ∞ with rfl | hp₁top
  · simp only [↓reduceIte]
    have hfin_sup : ∀ ε : ℝ, 0 < ε → μ {x | ENNReal.ofReal ε < g₁ x} < ∞ := fun ε hε ↦ by
      have hlt : ENNReal.ofReal ε * μ {x | ENNReal.ofReal ε < g x} ^ (p⁻¹).toReal < ∞ := by
        rw [eLorentzNorm_top_right_eq_iSup_meas_lt g hp_ne0 hp_ne_top μ] at hfin_top
        exact (le_iSup₂_of_le ε hε (by simp [eNorm_eq_self])).trans_lt hfin_top
      have hsub : {x | ENNReal.ofReal ε < g₁ x} ⊆ {x | ENNReal.ofReal ε < g x} := fun _ hx ↦
        lt_of_lt_of_le (by simpa [g₁] using hx) (min_le_left _ _)
      refine (measure_mono hsub).trans_lt ?_
      by_contra! htop
      have hpinv : 0 < (p⁻¹).toReal :=
        ENNReal.toReal_inv p ▸ inv_pos.2 (ENNReal.toReal_pos hp_ne0 hp_ne_top)
      rw [top_le_iff.1 htop, ENNReal.top_rpow_of_pos hpinv,
        ENNReal.mul_top (ENNReal.ofReal_pos.2 hε).ne'] at hlt
      exact lt_irrefl _ hlt
    exact h1.trans ((mul_le_mul_right (eLorentzNorm_top_right_le_of_hasRestrictedWeakType_top_left
      hq₁0 hC₁ hr0 hr1 hrq₁ hmono hsmul hsum (fun _ ↦ hmeas) hT₁ hg₁_meas hh_top
      (fun _ ↦ min_le_right _ _) hfin_sup) _).trans_eq (by ring))
  · simp only [hp₁top, ↓reduceIte]
    have hI₁_fin : ∫⁻ u in Ici a, (ENNReal.ofReal u ^ (p₁⁻¹).toReal *
        μ.decreasingRearrangement g u) ^ r ∂TauCeti.multHaar < ∞ :=
      (setLIntegral_Ici_rearr_rpow_le g hp_ne0 hr0 hα₁ ha (by linarith)).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.rpow_lt_top_of_nonneg hr0.le hfin_top.ne))
    have hg₁_fin : eLorentzNorm g₁ p₁ (ENNReal.ofReal r) μ < ∞ :=
      (eLorentzNorm_truncBelow_le_Ioc_add_Ici g hp₁0 hp₁top hr0 hr1 ha).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2
          ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)) hh_top,
           ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.2 hr0.le) hI₁_fin.ne⟩))
    have h2 := eLorentzNorm_top_right_le_of_hasRestrictedWeakType_rpow hp₁0 hp₁top hq₁0 hC₁
      hr0 hr1 hrq₁ hmono hsmul hsum (fun _ ↦ hmeas) hT₁ hg₁_meas hg₁_fin
    refine h1.trans ((mul_le_mul_right (h2.trans (mul_le_mul_right
      (eLorentzNorm_truncBelow_le_Ioc_add_Ici (μ := μ) g hp₁0 hp₁top hr0 hr1 ha) _)) _).trans_eq ?_)
    ring

private lemma exists_eLorentzNorm_le_of_hasRestrictedWeakType_lt
    {T : (α → ℝ≥0∞) → β → ℝ≥0∞} {μ : Measure α} {ν : Measure β} [SigmaFinite ν]
    {p₀ p₁ q₀ q₁ p q s C₀ C₁ : ℝ≥0∞} {θ : ℝ}
    (hp₀0 : p₀ ≠ 0) (hp₀lt : p₀ < p₁) (hq₀0 : q₀ ≠ 0) (hq₁0 : q₁ ≠ 0) (hqneq : q₀ ≠ q₁)
    (hC₀ : C₀ ≠ ∞) (hC₁ : C₁ ≠ ∞) (hθ : θ ∈ Ioo (0 : ℝ) 1) (hs0 : s ≠ 0)
    (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq_eq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hmono : Monotone T)
    (hsmul : ∀ (c : ℝ≥0∞) (g : α → ℝ≥0∞), T (fun x ↦ c * g x) ≤ fun y ↦ c * T g y)
    (hsum : ∀ (g : ℕ → α → ℝ≥0∞) (y : β), T (fun x ↦ ∑' n, g n x) y ≤ ∑' n, T (g n) y)
    (hmeas : ∀ E : Set α, MeasurableSet E → μ E < ∞ → AEMeasurable (T (E.indicator 1)) ν)
    (hT₀ : HasRestrictedWeakType T μ ν p₀ q₀ C₀) (hT₁ : HasRestrictedWeakType T μ ν p₁ q₁ C₁) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : α → ℝ≥0∞, AEMeasurable f μ →
      eLorentzNorm (T f) q s ν ≤ C * eLorentzNorm f p s μ := by
  have hp₀top : p₀ ≠ ∞ := hp₀lt.ne_top
  have hp₁0 : p₁ ≠ 0 := ((pos_iff_ne_zero.2 hp₀0).trans hp₀lt).ne'
  have hp_ne0 := interp_ne_zero hp₀0 hp₁0 hp_eq
  have hp_ne_top : p ≠ ∞ := fun htop ↦ hp₀top ((TauCeti.eq_top_iff_of_inv_eq hθ hp_eq).1 htop).1
  set q₀_r : ℝ := if q₀ = ∞ then 1 else q₀.toReal
  set q₁_r : ℝ := if q₁ = ∞ then 1 else q₁.toReal
  set s_r : ℝ := if s = ∞ then 1 else s.toReal
  set r : ℝ := 2⁻¹ * min (min 1 q₀_r) (min q₁_r s_r)
  have hr_def : r = 2⁻¹ * min (min 1 q₀_r) (min q₁_r s_r) := rfl
  have hr0 : 0 < r := mul_pos (by norm_num) (lt_min (lt_min one_pos (zero_lt_ite_top q₀ hq₀0))
    (lt_min (zero_lt_ite_top q₁ hq₁0) (zero_lt_ite_top s hs0)))
  have hr1 : r ≤ 1 := by
    have := (min_le_left (min 1 q₀_r) (min q₁_r s_r)).trans (min_le_left 1 q₀_r)
    linarith [hr_def]
  have hr_lt_of : ∀ {x : ℝ≥0∞}, x ≠ 0 → x ≠ ∞ → min (min 1 q₀_r) (min q₁_r s_r) ≤ x.toReal →
      r < x.toReal := fun hx0 hxtop hle ↦ by
    have := ENNReal.toReal_pos hx0 hxtop; linarith [hr_def]
  have hrq₀ : q₀ ≠ ∞ → r < q₀.toReal := fun htop ↦ hr_lt_of hq₀0 htop <|
    (min_le_left (min 1 q₀_r) (min q₁_r s_r)).trans (min_le_right 1 q₀_r) |>.trans_eq
      (ite_eq_right_iff.2 fun h ↦ (htop h).elim)
  have hrq₁ : q₁ ≠ ∞ → r < q₁.toReal := fun htop ↦ hr_lt_of hq₁0 htop <|
    (min_le_right (min 1 q₀_r) (min q₁_r s_r)).trans (min_le_left q₁_r s_r) |>.trans_eq
      (ite_eq_right_iff.2 fun h ↦ (htop h).elim)
  have hsr : r ≤ s.toReal ∨ s = ∞ := (eq_or_ne s ∞).symm.imp (fun hstop ↦ (hr_lt_of hs0 hstop <|
    (min_le_right (min 1 q₀_r) (min q₁_r s_r)).trans (min_le_right q₁_r s_r) |>.trans_eq
      (ite_eq_right_iff.2 fun h ↦ (hstop h).elim)).le) id
  obtain ⟨_, _, hα₀, hα₁, _, hp1_rel, _, _⟩ :=
    calderon_exponents hp₀0 hp₀lt hq₀0 hq₁0 hqneq hθ hr0 hp_eq hq_eq
  set B₀ : ℝ≥0∞ := ENNReal.ofReal (2 ^ (q₀⁻¹).toReal) *
    ENNReal.ofReal (((4 : ℝ) ^ r * r / (p₀.toReal * ((2 : ℝ) ^ r - 1)) *
      if q₀ = ∞ then 1 else (q₀.toReal / r) / (q₀.toReal / r - 1)) ^ r⁻¹) * C₀
  set B₁ : ℝ≥0∞ := ENNReal.ofReal (2 ^ (q₁⁻¹).toReal) *
    (if p₁ = ∞ then ENNReal.ofReal (((1 - (2 : ℝ) ^ (-r))⁻¹ *
        if q₁ = ∞ then 1 else (q₁.toReal / r) / (q₁.toReal / r - 1)) ^ r⁻¹) * C₁
    else ENNReal.ofReal (((4 : ℝ) ^ r * r / (p₁.toReal * ((2 : ℝ) ^ r - 1)) *
        if q₁ = ∞ then 1 else (q₁.toReal / r) / (q₁.toReal / r - 1)) ^ r⁻¹) * C₁ *
      ENNReal.ofReal (2 ^ (r⁻¹ - 1)))
  have hB₀_top : B₀ ≠ ∞ := by finiteness
  have hB₁_top : B₁ ≠ ∞ := by dsimp [B₁]; split_ifs <;> finiteness
  obtain ⟨K, hK_top, hK⟩ := eLorentzNorm_le_of_calderon_rearrangement (μ := μ) (ν := ν)
    (A₀ := B₀) (A₁ := B₁) hp₀0 hp₀lt hq₀0 hq₁0 hqneq hθ hr0 hr1 hs0 hsr hp_eq hq_eq
  refine ⟨K * (B₀ + B₁) + 1, by finiteness, fun f hf ↦ ?_⟩
  rcases eq_or_ne (eLorentzNorm f p s μ) ∞ with hinf | hfin
  · rw [hinf, ENNReal.mul_top (by simp)]; exact le_top
  set g : α → ℝ≥0∞ := hf.mk f; have hg_meas := hf.measurable_mk; have hg_ae := hf.ae_eq_mk
  rw [eLorentzNorm_congr_ae (ae_eq_of_ae_eq_of_hasRestrictedWeakType hp₀0 hp₀top hq₀0 hmono hsmul
    hsum hT₀ hg_ae) q s, eLorentzNorm_congr_ae hg_ae p s]
  have hfin_top : eLorentzNorm g p ∞ μ < ∞ :=
    (eLorentzNorm_le_of_exponent_le g hp_ne0 hp_ne_top hs0 le_top μ).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top <| by
        rw [← eLorentzNorm_congr_ae hg_ae p s]; exact hfin.lt_top)
  refine (hK g (T g) fun t ht ↦ ?_).trans (mul_le_mul_left (le_self_add :
    K * (B₀ + B₁) ≤ K * (B₀ + B₁) + 1) _)
  set a : ℝ := t ^ (((q₀⁻¹).toReal - (q₁⁻¹).toReal) / ((p₀⁻¹).toReal - (p₁⁻¹).toReal))
  have ha : 0 < a := Real.rpow_pos_of_pos ht _
  set h : ℝ≥0∞ := μ.decreasingRearrangement g a
  have hh_top : h < ∞ := (decreasingRearrangement_le_rpow_mul_eLorentzNorm g hp_ne0 ha).trans_lt
    (ENNReal.mul_lt_top (ENNReal.ofReal_rpow_of_pos ha ▸ ENNReal.ofReal_lt_top) hfin_top)
  set g₀ : α → ℝ≥0∞ := fun x ↦ g x - h; set g₁ : α → ℝ≥0∞ := fun x ↦ min (g x) h
  have hg_le : g ≤ g₀ + g₁ := fun x ↦ by
    dsimp [g₀, g₁]; rcases le_total (g x) h with hle | hle
    · rw [min_eq_left hle]; exact le_add_self
    · rw [min_eq_right hle, tsub_add_cancel_of_le hle]
  have ht2 : 0 < 2⁻¹ * t := by positivity
  have hrearr_add : ν.decreasingRearrangement (T g) t ≤
      ν.decreasingRearrangement (T g₀) (2⁻¹ * t) + ν.decreasingRearrangement (T g₁) (2⁻¹ * t) := by
    have hsum_t : t = 2⁻¹ * t + 2⁻¹ * t := by ring
    exact (by rw [← hsum_t]; exact ν.decreasingRearrangement_mono (fun y ↦ (hmono hg_le y).trans
        (op_add_le hsmul hsum g₀ g₁ y)) t :
      ν.decreasingRearrangement (T g) t ≤ _).trans
      (ν.decreasingRearrangement_add_le _ _ ht2.le ht2.le)
  have hI₀_fin : ∫⁻ u in Ioc 0 a, (ENNReal.ofReal u ^ (p₀⁻¹).toReal *
      μ.decreasingRearrangement g u) ^ r ∂TauCeti.multHaar < ∞ :=
    (setLIntegral_Ioc_rearr_rpow_le g hp_ne0 hr0 hα₀ ha (by linarith)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg hr0.le hfin_top.ne))
  have hpart0 : ν.decreasingRearrangement (T g₀) (2⁻¹ * t) ≤
      B₀ * ENNReal.ofReal t ^ (-(q₀⁻¹).toReal) *
        (∫⁻ u in Ioc 0 a, (ENNReal.ofReal u ^ (p₀⁻¹).toReal *
          μ.decreasingRearrangement g u) ^ r ∂TauCeti.multHaar) ^ r⁻¹ := by
    have h1 := decreasingRearrangement_le_rpow_mul_eLorentzNorm (μ := ν) (T g₀) hq₀0 ht2
    have h2 := eLorentzNorm_top_right_le_of_hasRestrictedWeakType_rpow hp₀0 hp₀top hq₀0 hC₀
      hr0 hr1 hrq₀ hmono hsmul hsum (fun _ ↦ hmeas) hT₀ (hg_meas.sub measurable_const)
      ((eLorentzNorm_truncAbove_le_Ioc g hp₀0 hr0 a).trans_lt
        (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.2 hr0.le) hI₀_fin.ne))
    rw [ofReal_half_mul_rpow ht] at h1
    refine h1.trans ((mul_le_mul_right (h2.trans (mul_le_mul_right
      (eLorentzNorm_truncAbove_le_Ioc (μ := μ) g hp₀0 hr0 a) _)) _).trans_eq ?_)
    dsimp [B₀]; ring
  exact hrearr_add.trans (add_le_add hpart0 (truncBelow_part1_le hp₁0 hq₁0 hC₁ hp_ne0 hp_ne_top
    hr0 hr1 hrq₁ ht ha hα₁ hp1_rel hmono hsmul hsum hmeas hT₁ hg_meas hfin_top hh_top))

end OffDiagonalInterpolationHelpers

end MeasureTheory

end

@[expose] public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section OffDiagonalInterpolation

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **Stein–Weiss / Hunt off-diagonal restricted weak-type Lorentz interpolation.** -/
theorem exists_eLorentzNorm_le_of_hasRestrictedWeakType {T : (α → ℝ≥0∞) → β → ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} [SigmaFinite ν] {p₀ p₁ q₀ q₁ p q s C₀ C₁ : ℝ≥0∞} {θ : ℝ}
    (hp₀0 : p₀ ≠ 0) (hp₁0 : p₁ ≠ 0) (hpneq : p₀ ≠ p₁) (hq₀0 : q₀ ≠ 0) (hq₁0 : q₁ ≠ 0)
    (hqneq : q₀ ≠ q₁) (hC₀ : C₀ ≠ ∞) (hC₁ : C₁ ≠ ∞) (hθ : θ ∈ Ioo (0 : ℝ) 1) (hs0 : s ≠ 0)
    (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq_eq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) (hmono : Monotone T)
    (hsmul : ∀ (c : ℝ≥0∞) (g : α → ℝ≥0∞), T (fun x ↦ c * g x) ≤ fun y ↦ c * T g y)
    (hsum : ∀ (g : ℕ → α → ℝ≥0∞) (y : β), T (fun x ↦ ∑' n, g n x) y ≤ ∑' n, T (g n) y)
    (hmeas : ∀ E : Set α, MeasurableSet E → μ E < ∞ → AEMeasurable (T (E.indicator 1)) ν)
    (hT₀ : HasRestrictedWeakType T μ ν p₀ q₀ C₀) (hT₁ : HasRestrictedWeakType T μ ν p₁ q₁ C₁) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : α → ℝ≥0∞, AEMeasurable f μ →
      eLorentzNorm (T f) q s ν ≤ C * eLorentzNorm f p s μ := by
  rcases lt_or_gt_of_ne hpneq with hlt | hgt
  · exact exists_eLorentzNorm_le_of_hasRestrictedWeakType_lt hp₀0 hlt hq₀0 hq₁0 hqneq
      hC₀ hC₁ hθ hs0 hp_eq hq_eq hmono hsmul hsum hmeas hT₀ hT₁
  · exact exists_eLorentzNorm_le_of_hasRestrictedWeakType_lt hp₁0 hgt hq₁0 hq₀0 hqneq.symm
      hC₁ hC₀ ⟨sub_pos.2 hθ.2, sub_lt_self 1 hθ.1⟩ hs0
      (by rw [sub_sub_cancel, add_comm]; exact hp_eq)
      (by rw [sub_sub_cancel, add_comm]; exact hq_eq) hmono hsmul hsum hmeas hT₁ hT₀

/-- **Strong `L^p → L^q` Stein–Weiss / Hunt restricted weak-type interpolation (`p ≤ q`).** -/
theorem exists_eLpNorm_le_of_hasRestrictedWeakType {T : (α → ℝ≥0∞) → β → ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} [SigmaFinite ν] {p₀ p₁ q₀ q₁ p q C₀ C₁ : ℝ≥0∞} {θ : ℝ}
    (hp₀0 : p₀ ≠ 0) (hp₁0 : p₁ ≠ 0) (hpneq : p₀ ≠ p₁) (hq₀0 : q₀ ≠ 0) (hq₁0 : q₁ ≠ 0)
    (hqneq : q₀ ≠ q₁) (hC₀ : C₀ ≠ ∞) (hC₁ : C₁ ≠ ∞) (hθ : θ ∈ Ioo (0 : ℝ) 1) (hpq : p ≤ q)
    (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq_eq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) (hmono : Monotone T)
    (hsmul : ∀ (c : ℝ≥0∞) (g : α → ℝ≥0∞), T (fun x ↦ c * g x) ≤ fun y ↦ c * T g y)
    (hsum : ∀ (g : ℕ → α → ℝ≥0∞) (y : β), T (fun x ↦ ∑' n, g n x) y ≤ ∑' n, T (g n) y)
    (hmeas : ∀ E : Set α, MeasurableSet E → μ E < ∞ → AEMeasurable (T (E.indicator 1)) ν)
    (hT₀ : HasRestrictedWeakType T μ ν p₀ q₀ C₀) (hT₁ : HasRestrictedWeakType T μ ν p₁ q₁ C₁) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : α → ℝ≥0∞, AEMeasurable f μ → AEMeasurable (T f) ν →
      eLpNorm (T f) q ν ≤ C * eLpNorm f p μ := by
  have hp_ne0 := interp_ne_zero hp₀0 hp₁0 hp_eq
  have hq_ne0 : q ≠ 0 := (pos_iff_ne_zero.2 hp_ne0 |>.trans_le hpq).ne'
  have hq_ne_top : q ≠ ∞ := fun htop ↦
    have ⟨h0, h1⟩ := (TauCeti.eq_top_iff_of_inv_eq hθ hq_eq).1 htop; hqneq (h0.trans h1.symm)
  obtain ⟨C, hC_top, hC⟩ := exists_eLorentzNorm_le_of_hasRestrictedWeakType hp₀0 hp₁0 hpneq
    hq₀0 hq₁0 hqneq hC₀ hC₁ hθ hp_ne0 hp_eq hq_eq hmono hsmul hsum hmeas hT₀ hT₁
  set K : ℝ≥0∞ := ENNReal.ofReal ((p.toReal / q.toReal) ^ ((p⁻¹).toReal - (q⁻¹).toReal))
  refine ⟨K * C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC_top, fun f hf hTf ↦ ?_⟩
  rw [← eLorentzNorm_same_eq_eLpNorm hTf.aestronglyMeasurable q,
    ← eLorentzNorm_same_eq_eLpNorm hf.aestronglyMeasurable p]
  exact ((eLorentzNorm_le_of_exponent_le (T f) hq_ne0 hq_ne_top hp_ne0 hpq ν).trans
    (mul_le_mul_right (hC f hf) K)).trans_eq (mul_assoc K C _).symm

/-- **Strong `L^p → L^q` interpolation from bilinear indicator bounds (`p ≤ q`).** -/
theorem exists_eLpNorm_le_of_bilinear_indicator {T : (α → ℝ≥0∞) → β → ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} [SigmaFinite ν] {p₀ p₁ q₀ q₁ p q C₀ C₁ : ℝ≥0∞} {θ : ℝ}
    (hp₀0 : p₀ ≠ 0) (hp₁0 : p₁ ≠ 0) (hpneq : p₀ ≠ p₁) (hq₀0 : q₀ ≠ 0) (hq₁0 : q₁ ≠ 0)
    (hqneq : q₀ ≠ q₁) (hC₀ : C₀ ≠ ∞) (hC₁ : C₁ ≠ ∞) (hθ : θ ∈ Ioo (0 : ℝ) 1) (hpq : p ≤ q)
    (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq_eq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) (hmono : Monotone T)
    (hsmul : ∀ (c : ℝ≥0∞) (g : α → ℝ≥0∞), T (fun x ↦ c * g x) ≤ fun y ↦ c * T g y)
    (hsum : ∀ (g : ℕ → α → ℝ≥0∞) (y : β), T (fun x ↦ ∑' n, g n x) y ≤ ∑' n, T (g n) y)
    (hmeas : ∀ E : Set α, MeasurableSet E → μ E < ∞ → AEMeasurable (T (E.indicator 1)) ν)
    (hbil₀ : ∀ E : Set α, MeasurableSet E → μ E < ∞ → ∀ F : Set β, MeasurableSet F → ν F < ∞ →
      ∫⁻ y in F, T (E.indicator 1) y ∂ν ≤ C₀ * μ E ^ (1 / p₀.toReal) * ν F ^ (1 - 1 / q₀.toReal))
    (hbil₁ : ∀ E : Set α, MeasurableSet E → μ E < ∞ → ∀ F : Set β, MeasurableSet F → ν F < ∞ →
      ∫⁻ y in F, T (E.indicator 1) y ∂ν ≤ C₁ * μ E ^ (1 / p₁.toReal) * ν F ^ (1 - 1 / q₁.toReal)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : α → ℝ≥0∞, AEMeasurable f μ → AEMeasurable (T f) ν →
      eLpNorm (T f) q ν ≤ C * eLpNorm f p μ :=
  exists_eLpNorm_le_of_hasRestrictedWeakType hp₀0 hp₁0 hpneq hq₀0 hq₁0 hqneq hC₀ hC₁ hθ hpq
    hp_eq hq_eq hmono hsmul hsum hmeas
    (hasRestrictedWeakType_of_bilinear_indicator hq₀0 hmeas hbil₀)
    (hasRestrictedWeakType_of_bilinear_indicator hq₁0 hmeas hbil₁)

/-- **Finite-to-`(∞, ∞)` strong `L^p → L^q` restricted weak-type interpolation (`p ≤ q`).** -/
theorem exists_eLpNorm_le_of_hasRestrictedWeakType_of_top {T : (α → ℝ≥0∞) → β → ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} [SigmaFinite ν] {p₀ q₀ p q C₀ C₁ : ℝ≥0∞} {θ : ℝ}
    (hp₀0 : p₀ ≠ 0) (hp₀top : p₀ ≠ ∞) (hq₀0 : q₀ ≠ 0) (hq₀top : q₀ ≠ ∞) (hC₀ : C₀ ≠ ∞)
    (hC₁ : C₁ ≠ ∞) (hθ : θ ∈ Ioo (0 : ℝ) 1) (hpq : p ≤ q)
    (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹) (hq_eq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹)
    (hmono : Monotone T)
    (hsmul : ∀ (c : ℝ≥0∞) (g : α → ℝ≥0∞), T (fun x ↦ c * g x) ≤ fun y ↦ c * T g y)
    (hsum : ∀ (g : ℕ → α → ℝ≥0∞) (y : β), T (fun x ↦ ∑' n, g n x) y ≤ ∑' n, T (g n) y)
    (hmeas : ∀ E : Set α, MeasurableSet E → μ E < ∞ → AEMeasurable (T (E.indicator 1)) ν)
    (hT₀ : HasRestrictedWeakType T μ ν p₀ q₀ C₀) (hT₁ : HasRestrictedWeakType T μ ν ∞ ∞ C₁) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : α → ℝ≥0∞, AEMeasurable f μ → AEMeasurable (T f) ν →
      eLpNorm (T f) q ν ≤ C * eLpNorm f p μ :=
  exists_eLpNorm_le_of_hasRestrictedWeakType hp₀0 ENNReal.top_ne_zero hp₀top hq₀0
    ENNReal.top_ne_zero hq₀top hC₀ hC₁ hθ hpq (by simpa using hp_eq) (by simpa using hq_eq)
    hmono hsmul hsum hmeas hT₀ hT₁

/-- **Finite-to-`(∞, ∞)` strong `L^p → L^q` interpolation from bilinear indicator bounds.** -/
theorem exists_eLpNorm_le_of_bilinear_indicator_of_top {T : (α → ℝ≥0∞) → β → ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} [SigmaFinite ν] {p₀ q₀ p q C₀ C₁ : ℝ≥0∞} {θ : ℝ}
    (hp₀0 : p₀ ≠ 0) (hp₀top : p₀ ≠ ∞) (hq₀0 : q₀ ≠ 0) (hq₀top : q₀ ≠ ∞) (hC₀ : C₀ ≠ ∞)
    (hC₁ : C₁ ≠ ∞) (hθ : θ ∈ Ioo (0 : ℝ) 1) (hpq : p ≤ q)
    (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹) (hq_eq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹)
    (hmono : Monotone T)
    (hsmul : ∀ (c : ℝ≥0∞) (g : α → ℝ≥0∞), T (fun x ↦ c * g x) ≤ fun y ↦ c * T g y)
    (hsum : ∀ (g : ℕ → α → ℝ≥0∞) (y : β), T (fun x ↦ ∑' n, g n x) y ≤ ∑' n, T (g n) y)
    (hmeas : ∀ E : Set α, MeasurableSet E → μ E < ∞ → AEMeasurable (T (E.indicator 1)) ν)
    (hbil₀ : ∀ E : Set α, MeasurableSet E → μ E < ∞ → ∀ F : Set β, MeasurableSet F → ν F < ∞ →
      ∫⁻ y in F, T (E.indicator 1) y ∂ν ≤ C₀ * μ E ^ (1 / p₀.toReal) * ν F ^ (1 - 1 / q₀.toReal))
    (hbil₁ : ∀ E : Set α, MeasurableSet E → μ E < ∞ → ∀ F : Set β, MeasurableSet F → ν F < ∞ →
      ∫⁻ y in F, T (E.indicator 1) y ∂ν ≤ C₁ * ν F) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : α → ℝ≥0∞, AEMeasurable f μ → AEMeasurable (T f) ν →
      eLpNorm (T f) q ν ≤ C * eLpNorm f p μ :=
  exists_eLpNorm_le_of_hasRestrictedWeakType_of_top hp₀0 hp₀top hq₀0 hq₀top hC₀ hC₁ hθ hpq
    hp_eq hq_eq hmono hsmul hsum hmeas
    (hasRestrictedWeakType_of_bilinear_indicator hq₀0 hmeas hbil₀)
    (hasRestrictedWeakType_of_bilinear_indicator ENNReal.top_ne_zero hmeas
      fun E hE hμE F hF hνF ↦ by simpa using hbil₁ E hE hμE F hF hνF)

/-- **Finite-to-`(p₁, ∞)` strong `L^p → L^q` restricted weak-type interpolation (`p ≤ q`).** -/
theorem exists_eLpNorm_le_of_hasRestrictedWeakType_top_right {T : (α → ℝ≥0∞) → β → ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} [SigmaFinite ν] {p₀ p₁ q₀ p q C₀ C₁ : ℝ≥0∞} {θ : ℝ}
    (hp₀0 : p₀ ≠ 0) (hp₁0 : p₁ ≠ 0) (hpneq : p₀ ≠ p₁) (hq₀0 : q₀ ≠ 0) (hq₀top : q₀ ≠ ∞)
    (hC₀ : C₀ ≠ ∞) (hC₁ : C₁ ≠ ∞) (hθ : θ ∈ Ioo (0 : ℝ) 1) (hpq : p ≤ q)
    (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq_eq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹) (hmono : Monotone T)
    (hsmul : ∀ (c : ℝ≥0∞) (g : α → ℝ≥0∞), T (fun x ↦ c * g x) ≤ fun y ↦ c * T g y)
    (hsum : ∀ (g : ℕ → α → ℝ≥0∞) (y : β), T (fun x ↦ ∑' n, g n x) y ≤ ∑' n, T (g n) y)
    (hmeas : ∀ E : Set α, MeasurableSet E → μ E < ∞ → AEMeasurable (T (E.indicator 1)) ν)
    (hT₀ : HasRestrictedWeakType T μ ν p₀ q₀ C₀) (hT₁ : HasRestrictedWeakType T μ ν p₁ ∞ C₁) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : α → ℝ≥0∞, AEMeasurable f μ → AEMeasurable (T f) ν →
      eLpNorm (T f) q ν ≤ C * eLpNorm f p μ :=
  exists_eLpNorm_le_of_hasRestrictedWeakType hp₀0 hp₁0 hpneq hq₀0 ENNReal.top_ne_zero hq₀top
    hC₀ hC₁ hθ hpq hp_eq (by simpa using hq_eq) hmono hsmul hsum hmeas hT₀ hT₁

/-- **Finite-to-`(p₁, ∞)` strong `L^p → L^q` interpolation from bilinear indicator bounds.** -/
theorem exists_eLpNorm_le_of_bilinear_indicator_top_right {T : (α → ℝ≥0∞) → β → ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} [SigmaFinite ν] {p₀ p₁ q₀ p q C₀ C₁ : ℝ≥0∞} {θ : ℝ}
    (hp₀0 : p₀ ≠ 0) (hp₁0 : p₁ ≠ 0) (hpneq : p₀ ≠ p₁) (hq₀0 : q₀ ≠ 0) (hq₀top : q₀ ≠ ∞)
    (hC₀ : C₀ ≠ ∞) (hC₁ : C₁ ≠ ∞) (hθ : θ ∈ Ioo (0 : ℝ) 1) (hpq : p ≤ q)
    (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq_eq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹) (hmono : Monotone T)
    (hsmul : ∀ (c : ℝ≥0∞) (g : α → ℝ≥0∞), T (fun x ↦ c * g x) ≤ fun y ↦ c * T g y)
    (hsum : ∀ (g : ℕ → α → ℝ≥0∞) (y : β), T (fun x ↦ ∑' n, g n x) y ≤ ∑' n, T (g n) y)
    (hmeas : ∀ E : Set α, MeasurableSet E → μ E < ∞ → AEMeasurable (T (E.indicator 1)) ν)
    (hbil₀ : ∀ E : Set α, MeasurableSet E → μ E < ∞ → ∀ F : Set β, MeasurableSet F → ν F < ∞ →
      ∫⁻ y in F, T (E.indicator 1) y ∂ν ≤ C₀ * μ E ^ (1 / p₀.toReal) * ν F ^ (1 - 1 / q₀.toReal))
    (hbil₁ : ∀ E : Set α, MeasurableSet E → μ E < ∞ → ∀ F : Set β, MeasurableSet F → ν F < ∞ →
      ∫⁻ y in F, T (E.indicator 1) y ∂ν ≤ C₁ * μ E ^ (1 / p₁.toReal) * ν F) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : α → ℝ≥0∞, AEMeasurable f μ → AEMeasurable (T f) ν →
      eLpNorm (T f) q ν ≤ C * eLpNorm f p μ :=
  exists_eLpNorm_le_of_hasRestrictedWeakType_top_right hp₀0 hp₁0 hpneq hq₀0 hq₀top hC₀ hC₁ hθ hpq
    hp_eq hq_eq hmono hsmul hsum hmeas
    (hasRestrictedWeakType_of_bilinear_indicator hq₀0 hmeas hbil₀)
    (hasRestrictedWeakType_of_bilinear_indicator ENNReal.top_ne_zero hmeas
      fun E hE hμE F hF hνF ↦ by simpa using hbil₁ E hE hμE F hF hνF)

/-- **Finite-to-`(∞, q₁)` strong `L^p → L^q` restricted weak-type interpolation (`p ≤ q`).** -/
theorem exists_eLpNorm_le_of_hasRestrictedWeakType_top_left {T : (α → ℝ≥0∞) → β → ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} [SigmaFinite ν] {p₀ q₀ q₁ p q C₀ C₁ : ℝ≥0∞} {θ : ℝ}
    (hp₀0 : p₀ ≠ 0) (hp₀top : p₀ ≠ ∞) (hq₀0 : q₀ ≠ 0) (hq₁0 : q₁ ≠ 0) (hqneq : q₀ ≠ q₁)
    (hC₀ : C₀ ≠ ∞) (hC₁ : C₁ ≠ ∞) (hθ : θ ∈ Ioo (0 : ℝ) 1) (hpq : p ≤ q)
    (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹)
    (hq_eq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) (hmono : Monotone T)
    (hsmul : ∀ (c : ℝ≥0∞) (g : α → ℝ≥0∞), T (fun x ↦ c * g x) ≤ fun y ↦ c * T g y)
    (hsum : ∀ (g : ℕ → α → ℝ≥0∞) (y : β), T (fun x ↦ ∑' n, g n x) y ≤ ∑' n, T (g n) y)
    (hmeas : ∀ E : Set α, MeasurableSet E → μ E < ∞ → AEMeasurable (T (E.indicator 1)) ν)
    (hT₀ : HasRestrictedWeakType T μ ν p₀ q₀ C₀) (hT₁ : HasRestrictedWeakType T μ ν ∞ q₁ C₁) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : α → ℝ≥0∞, AEMeasurable f μ → AEMeasurable (T f) ν →
      eLpNorm (T f) q ν ≤ C * eLpNorm f p μ :=
  exists_eLpNorm_le_of_hasRestrictedWeakType hp₀0 ENNReal.top_ne_zero hp₀top
    hq₀0 hq₁0 hqneq hC₀ hC₁ hθ hpq (by simpa using hp_eq) hq_eq hmono hsmul hsum hmeas hT₀ hT₁

end OffDiagonalInterpolation

section NormedDominated

variable {α β E F : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [TopologicalSpace E] [ContinuousENorm E] [TopologicalSpace F] [ContinuousENorm F]

private lemma eLorentzNorm_mono_enorm_ae {ν : Measure β} {f : β → E} {g : β → F}
    (h : ∀ᵐ y ∂ν, ‖f y‖ₑ ≤ ‖g y‖ₑ) (p q : ℝ≥0∞) : eLorentzNorm f p q ν ≤ eLorentzNorm g p q ν := by
  have hrearr := fun s ↦ ν.decreasingRearrangement_mono_ae h s
  rcases eq_or_ne p 0 with rfl | hp0; · simp
  rcases eq_or_ne q 0 with rfl | hq0; · simp
  rcases eq_or_ne q ∞ with rfl | hqtop
  · rw [eLorentzNorm_top_right f hp0 ν, eLorentzNorm_top_right g hp0 ν]
    exact iSup₂_mono fun s _ ↦ mul_le_mul_right (hrearr s) _
  · rw [eLorentzNorm_eq_lintegral_rpow f hp0 hq0 hqtop ν,
      eLorentzNorm_eq_lintegral_rpow g hp0 hq0 hqtop ν]
    exact ENNReal.rpow_le_rpow (lintegral_mono fun s ↦ mul_le_mul_left
      (ENNReal.rpow_le_rpow (mul_le_mul_right (hrearr s) _) ENNReal.toReal_nonneg) _)
      ENNReal.toReal_nonneg

/-- **Normed-space transfer for dominated operators.** -/
theorem eLpNorm_real_le_of_dominated {S : (α → E) → β → F} {T : (α → ℝ≥0∞) → β → ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} {p q C : ℝ≥0∞} {f : α → E}
    (hf : AEStronglyMeasurable f μ) (hSf : AEStronglyMeasurable (S f) ν)
    (hdom : ∀ᵐ y ∂ν, ‖S f y‖ₑ ≤ T (fun x ↦ ‖f x‖ₑ) y)
    (hT : eLpNorm (T (fun x ↦ ‖f x‖ₑ)) q ν ≤ C * eLpNorm (fun x ↦ ‖f x‖ₑ) p μ) :
    eLpNorm (S f) q ν ≤ C * eLpNorm f p μ :=
  (eLpNorm_mono_eNorm_ae hSf (by simpa [eNorm_eq_self] using hdom)).trans
    (hT.trans (mul_le_mul_right (eLpNorm_mono_eNorm hf.eNorm.aestronglyMeasurable
      fun _ ↦ by simp) C))

/-- **Stein–Weiss / Hunt interpolation for dominated normed-space operators (`p ≤ q`).** -/
theorem exists_eLpNorm_real_le_of_hasRestrictedWeakType {S : (α → E) → β → F}
    {T : (α → ℝ≥0∞) → β → ℝ≥0∞} {μ : Measure α} {ν : Measure β} [SigmaFinite ν]
    {p₀ p₁ q₀ q₁ p q C₀ C₁ : ℝ≥0∞} {θ : ℝ} (hp₀0 : p₀ ≠ 0) (hp₁0 : p₁ ≠ 0) (hpneq : p₀ ≠ p₁)
    (hq₀0 : q₀ ≠ 0) (hq₁0 : q₁ ≠ 0) (hqneq : q₀ ≠ q₁) (hC₀ : C₀ ≠ ∞) (hC₁ : C₁ ≠ ∞)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hpq : p ≤ q)
    (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq_eq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) (hmono : Monotone T)
    (hsmul : ∀ (c : ℝ≥0∞) (g : α → ℝ≥0∞), T (fun x ↦ c * g x) ≤ fun y ↦ c * T g y)
    (hsum : ∀ (g : ℕ → α → ℝ≥0∞) (y : β), T (fun x ↦ ∑' n, g n x) y ≤ ∑' n, T (g n) y)
    (hmeas : ∀ E : Set α, MeasurableSet E → μ E < ∞ → AEMeasurable (T (E.indicator 1)) ν)
    (hT₀ : HasRestrictedWeakType T μ ν p₀ q₀ C₀) (hT₁ : HasRestrictedWeakType T μ ν p₁ q₁ C₁)
    (hdom : ∀ f : α → E, AEStronglyMeasurable f μ → ∀ᵐ y ∂ν, ‖S f y‖ₑ ≤ T (fun x ↦ ‖f x‖ₑ) y) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : α → E, AEStronglyMeasurable f μ →
      AEStronglyMeasurable (S f) ν → eLpNorm (S f) q ν ≤ C * eLpNorm f p μ := by
  have hp_ne0 := interp_ne_zero hp₀0 hp₁0 hp_eq
  have hq_ne0 : q ≠ 0 := (pos_iff_ne_zero.2 hp_ne0 |>.trans_le hpq).ne'
  have hq_ne_top : q ≠ ∞ := fun htop ↦
    have ⟨h0, h1⟩ := (TauCeti.eq_top_iff_of_inv_eq hθ hq_eq).1 htop; hqneq (h0.trans h1.symm)
  obtain ⟨C, hC_top, hC⟩ := exists_eLorentzNorm_le_of_hasRestrictedWeakType hp₀0 hp₁0 hpneq
    hq₀0 hq₁0 hqneq hC₀ hC₁ hθ hp_ne0 hp_eq hq_eq hmono hsmul hsum hmeas hT₀ hT₁
  set K : ℝ≥0∞ := ENNReal.ofReal ((p.toReal / q.toReal) ^ ((p⁻¹).toReal - (q⁻¹).toReal))
  refine ⟨K * C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC_top, fun f hf hSf ↦ ?_⟩
  have hfe : eLorentzNorm (fun x ↦ ‖f x‖ₑ) p p μ = eLpNorm f p μ := by
    rw [eLorentzNorm_same_eq_eLpNorm hf.eNorm.aestronglyMeasurable p]
    exact le_antisymm (eLpNorm_mono_eNorm hf.eNorm.aestronglyMeasurable fun _ ↦ by simp)
      (eLpNorm_mono_eNorm hf fun _ ↦ by simp)
  rw [← eLorentzNorm_same_eq_eLpNorm hSf q, ← hfe]
  exact ((eLorentzNorm_mono_enorm_ae (by simpa [eNorm_eq_self] using hdom f hf) q q).trans
    ((eLorentzNorm_le_of_exponent_le (T (fun x ↦ ‖f x‖ₑ)) hq_ne0 hq_ne_top hp_ne0 hpq ν).trans
      (mul_le_mul_right (hC (fun x ↦ ‖f x‖ₑ) hf.eNorm) K))).trans_eq (mul_assoc K C _).symm

/-- **Finite-to-`(∞, ∞)` interpolation for dominated normed-space operators (`p ≤ q`).** -/
theorem exists_eLpNorm_real_le_of_hasRestrictedWeakType_of_top {S : (α → E) → β → F}
    {T : (α → ℝ≥0∞) → β → ℝ≥0∞} {μ : Measure α} {ν : Measure β} [SigmaFinite ν]
    {p₀ q₀ p q C₀ C₁ : ℝ≥0∞} {θ : ℝ} (hp₀0 : p₀ ≠ 0) (hp₀top : p₀ ≠ ∞)
    (hq₀0 : q₀ ≠ 0) (hq₀top : q₀ ≠ ∞) (hC₀ : C₀ ≠ ∞) (hC₁ : C₁ ≠ ∞) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hpq : p ≤ q) (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹)
    (hq_eq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹) (hmono : Monotone T)
    (hsmul : ∀ (c : ℝ≥0∞) (g : α → ℝ≥0∞), T (fun x ↦ c * g x) ≤ fun y ↦ c * T g y)
    (hsum : ∀ (g : ℕ → α → ℝ≥0∞) (y : β), T (fun x ↦ ∑' n, g n x) y ≤ ∑' n, T (g n) y)
    (hmeas : ∀ E : Set α, MeasurableSet E → μ E < ∞ → AEMeasurable (T (E.indicator 1)) ν)
    (hT₀ : HasRestrictedWeakType T μ ν p₀ q₀ C₀) (hT₁ : HasRestrictedWeakType T μ ν ∞ ∞ C₁)
    (hdom : ∀ f : α → E, AEStronglyMeasurable f μ → ∀ᵐ y ∂ν, ‖S f y‖ₑ ≤ T (fun x ↦ ‖f x‖ₑ) y) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : α → E, AEStronglyMeasurable f μ →
      AEStronglyMeasurable (S f) ν → eLpNorm (S f) q ν ≤ C * eLpNorm f p μ :=
  exists_eLpNorm_real_le_of_hasRestrictedWeakType hp₀0 ENNReal.top_ne_zero hp₀top
    hq₀0 ENNReal.top_ne_zero hq₀top hC₀ hC₁ hθ hpq
    (by simpa using hp_eq) (by simpa using hq_eq) hmono hsmul hsum hmeas hT₀ hT₁ hdom

/-- **Finite-to-`(p₁, ∞)` interpolation for dominated normed-space operators (`p ≤ q`).** -/
theorem exists_eLpNorm_real_le_of_hasRestrictedWeakType_top_right {S : (α → E) → β → F}
    {T : (α → ℝ≥0∞) → β → ℝ≥0∞} {μ : Measure α} {ν : Measure β} [SigmaFinite ν]
    {p₀ p₁ q₀ p q C₀ C₁ : ℝ≥0∞} {θ : ℝ} (hp₀0 : p₀ ≠ 0) (hp₁0 : p₁ ≠ 0)
    (hpneq : p₀ ≠ p₁) (hq₀0 : q₀ ≠ 0) (hq₀top : q₀ ≠ ∞) (hC₀ : C₀ ≠ ∞) (hC₁ : C₁ ≠ ∞)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hpq : p ≤ q)
    (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq_eq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹) (hmono : Monotone T)
    (hsmul : ∀ (c : ℝ≥0∞) (g : α → ℝ≥0∞), T (fun x ↦ c * g x) ≤ fun y ↦ c * T g y)
    (hsum : ∀ (g : ℕ → α → ℝ≥0∞) (y : β), T (fun x ↦ ∑' n, g n x) y ≤ ∑' n, T (g n) y)
    (hmeas : ∀ E : Set α, MeasurableSet E → μ E < ∞ → AEMeasurable (T (E.indicator 1)) ν)
    (hT₀ : HasRestrictedWeakType T μ ν p₀ q₀ C₀) (hT₁ : HasRestrictedWeakType T μ ν p₁ ∞ C₁)
    (hdom : ∀ f : α → E, AEStronglyMeasurable f μ → ∀ᵐ y ∂ν, ‖S f y‖ₑ ≤ T (fun x ↦ ‖f x‖ₑ) y) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : α → E, AEStronglyMeasurable f μ →
      AEStronglyMeasurable (S f) ν → eLpNorm (S f) q ν ≤ C * eLpNorm f p μ :=
  exists_eLpNorm_real_le_of_hasRestrictedWeakType hp₀0 hp₁0 hpneq
    hq₀0 ENNReal.top_ne_zero hq₀top hC₀ hC₁ hθ hpq
    hp_eq (by simpa using hq_eq) hmono hsmul hsum hmeas hT₀ hT₁ hdom

/-- **`MemLp` mapping corollary for dominated normed-space operators (`p ≤ q`).** -/
theorem exists_memLp_real_of_hasRestrictedWeakType {S : (α → E) → β → F}
    {T : (α → ℝ≥0∞) → β → ℝ≥0∞} {μ : Measure α} {ν : Measure β} [SigmaFinite ν]
    {p₀ p₁ q₀ q₁ p q C₀ C₁ : ℝ≥0∞} {θ : ℝ} (hp₀0 : p₀ ≠ 0) (hp₁0 : p₁ ≠ 0)
    (hpneq : p₀ ≠ p₁) (hq₀0 : q₀ ≠ 0) (hq₁0 : q₁ ≠ 0) (hqneq : q₀ ≠ q₁) (hC₀ : C₀ ≠ ∞)
    (hC₁ : C₁ ≠ ∞) (hθ : θ ∈ Ioo (0 : ℝ) 1) (hpq : p ≤ q)
    (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq_eq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) (hmono : Monotone T)
    (hsmul : ∀ (c : ℝ≥0∞) (g : α → ℝ≥0∞), T (fun x ↦ c * g x) ≤ fun y ↦ c * T g y)
    (hsum : ∀ (g : ℕ → α → ℝ≥0∞) (y : β), T (fun x ↦ ∑' n, g n x) y ≤ ∑' n, T (g n) y)
    (hmeas : ∀ E : Set α, MeasurableSet E → μ E < ∞ → AEMeasurable (T (E.indicator 1)) ν)
    (hT₀ : HasRestrictedWeakType T μ ν p₀ q₀ C₀) (hT₁ : HasRestrictedWeakType T μ ν p₁ q₁ C₁)
    (hdom : ∀ f : α → E, AEStronglyMeasurable f μ → ∀ᵐ y ∂ν, ‖S f y‖ₑ ≤ T (fun x ↦ ‖f x‖ₑ) y) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : α → E, MemLp f p μ → AEStronglyMeasurable (S f) ν →
      MemLp (S f) q ν ∧ eLpNorm (S f) q ν ≤ C * eLpNorm f p μ := by
  obtain ⟨C, hC_top, hC⟩ := exists_eLpNorm_real_le_of_hasRestrictedWeakType hp₀0 hp₁0 hpneq
    hq₀0 hq₁0 hqneq hC₀ hC₁ hθ hpq hp_eq hq_eq hmono hsmul hsum hmeas hT₀ hT₁ hdom
  exact ⟨C, hC_top, fun f hf hSf ↦
    let hbd := hC f hf.aestronglyMeasurable hSf
    ⟨hbd.trans_lt (ENNReal.mul_lt_top hC_top.lt_top hf.eLpNorm_lt_top), hbd⟩⟩

end NormedDominated

/-! ### 3. Discrete Non-Vacuity and Sharpness Witnesses on `(ℕ, Measure.count)` -/

section DiscreteWitnesses

private lemma eLpNorm_indicator_one_count {E : Set ℕ} (hE : E.Nonempty) {r : ℝ≥0∞} (hr0 : r ≠ 0) :
    eLpNorm (E.indicator (1 : ℕ → ℝ≥0∞)) r Measure.count = Measure.count E ^ (1 / r.toReal) := by
  have hm : AEStronglyMeasurable (E.indicator (1 : ℕ → ℝ≥0∞)) Measure.count :=
    (measurable_of_countable _).aestronglyMeasurable
  rcases eq_or_ne r ∞ with rfl | hrtop
  · simp only [ENNReal.toReal_top, div_zero, ENNReal.rpow_zero]
    rw [eLpNorm_exponent_top hm, eLpNormEssSup_eq_essSup_eNorm]
    refine le_antisymm (essSup_le_of_ae_le 1 (ae_of_all _ fun n ↦ ?_)) ?_
    · by_cases hn : n ∈ E <;> simp [hn]
    · obtain ⟨x, hx⟩ := hE; by_contra! hlt
      have hmem : x ∈ {n | ¬ ‖E.indicator (1 : ℕ → ℝ≥0∞) n‖ₑ ≤
          essSup (fun n ↦ ‖E.indicator (1 : ℕ → ℝ≥0∞) n‖ₑ) Measure.count} := by
        simpa [hx] using hlt
      have h1 : (1 : ℝ≥0∞) ≤ Measure.count {n | ¬ ‖E.indicator (1 : ℕ → ℝ≥0∞) n‖ₑ ≤
          essSup (fun n ↦ ‖E.indicator (1 : ℕ → ℝ≥0∞) n‖ₑ) Measure.count} := by
        simpa using measure_mono (μ := Measure.count) (singleton_subset_iff.2 hmem)
      rw [ae_iff.1 (ae_le_essSup (μ := Measure.count)
        (f := fun n ↦ ‖E.indicator (1 : ℕ → ℝ≥0∞) n‖ₑ))] at h1
      exact one_ne_zero (nonpos_iff_eq_zero.1 h1)
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrtop hm, lintegral_count]
    have hr := ENNReal.toReal_pos hr0 hrtop
    have hts : (∑' n : ℕ, ‖E.indicator (1 : ℕ → ℝ≥0∞) n‖ₑ ^ r.toReal) =
        ∑' n : ℕ, E.indicator (1 : ℕ → ℝ≥0∞) n :=
      tsum_congr fun n ↦ by by_cases hn : n ∈ E <;> simp [hn, hr]
    rw [hts, ← lintegral_count, lintegral_indicator MeasurableSet.of_discrete]; simp

/-- **Positive non-vacuity witness on `(ℕ, Measure.count)`.** -/
theorem hasRestrictedWeakType_id_count {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hpq : p ≤ q) :
    HasRestrictedWeakType (id : (ℕ → ℝ≥0∞) → ℕ → ℝ≥0∞) Measure.count Measure.count p q 1 := by
  have hq0 : q ≠ 0 := (pos_iff_ne_zero.2 hp0 |>.trans_le hpq).ne'
  refine hasRestrictedWeakType_of_eLpNorm_le hq0 fun E _ _ ↦ ?_
  rw [one_mul, id_eq]; rcases E.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have h1 : (1 : ℝ≥0∞) ≤ Measure.count E := by
      simpa using measure_mono (μ := Measure.count) (singleton_subset_iff.2 hx)
    rw [eLpNorm_indicator_one_count ⟨x, hx⟩ hq0, eLpNorm_indicator_one_count ⟨x, hx⟩ hp0]
    refine ENNReal.rpow_le_rpow_of_exponent_le h1 ?_
    rcases eq_or_ne q ∞ with rfl | hqtop
    · simp
    · exact one_div_le_one_div_of_le (ENNReal.toReal_pos hp0 (ne_top_of_le_ne_top hqtop hpq))
        (ENNReal.toReal_mono hqtop hpq)

/-- **Nontrivial positive norm witness on `(ℕ, Measure.count)`.** -/
theorem eLpNorm_indicator_singleton_zero_count {p : ℝ≥0∞} (hp0 : p ≠ 0) :
    eLpNorm (({0} : Set ℕ).indicator (1 : ℕ → ℝ≥0∞)) p Measure.count = 1 := by
  rw [eLpNorm_indicator_one_count (singleton_nonempty 0) hp0]; simp

/-- **Negative witness for `HasRestrictedWeakType` on `(ℕ, Measure.count)`.** -/
theorem not_exists_hasRestrictedWeakType_id_count_two_one :
    ¬ ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      HasRestrictedWeakType (id : (ℕ → ℝ≥0∞) → ℕ → ℝ≥0∞) Measure.count Measure.count 2 1 C := by
  rintro ⟨C, hC_top, hT⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * C.toReal) ^ 2)
  set n : ℕ := N + 1; set E : Set ℕ := (Finset.range n : Set ℕ)
  have hE_count : Measure.count E = (n : ℝ≥0∞) := by rw [Measure.count_apply_finset]; simp
  have hbd := (hasRestrictedWeakType_of_ne_top_iff ENNReal.one_ne_top).1 hT E
    MeasurableSet.of_discrete (hE_count ▸ ENNReal.natCast_lt_top n) (2⁻¹ : ℝ≥0)
  have hset : {y | ((2⁻¹ : ℝ≥0) : ℝ≥0∞) < E.indicator (1 : ℕ → ℝ≥0∞) y} = E := by
    ext y; by_cases hy : y ∈ E
    · simp only [mem_ofPred_eq, indicator_of_mem hy, Pi.one_apply, iff_true, hy]; norm_num
    · simp [hy]
  rw [id_eq, hset, hE_count, ENNReal.toReal_one, div_one, ENNReal.rpow_one,
    ENNReal.toReal_ofNat] at hbd
  have hreal : (2⁻¹ : ℝ) * (n : ℝ) ≤ C.toReal * (n : ℝ) ^ (1 / (2 : ℝ)) := by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hC_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.natCast_ne_top n))) hbd
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv,
      NNReal.coe_ofNat, ENNReal.toReal_natCast, ← ENNReal.toReal_rpow,
      ENNReal.toReal_natCast] at h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsq : (n : ℝ) ^ (1 / (2 : ℝ)) ≤ 2 * C.toReal := by
    have hpow : (n : ℝ) = (n : ℝ) ^ (1 / (2 : ℝ)) * (n : ℝ) ^ (1 / (2 : ℝ)) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith [Real.rpow_pos_of_pos hn_pos (1 / (2 : ℝ))]
  have hle : (n : ℝ) ≤ (2 * C.toReal) ^ 2 :=
    (by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num :
      (n : ℝ) = ((n : ℝ) ^ (1 / (2 : ℝ))) ^ 2) ▸
      pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _) hsq 2
  exact ((by dsimp [n]; push_cast; linarith : (2 * C.toReal) ^ 2 < (n : ℝ))).not_ge hle

/-- The discrete harmonic-weight operator `f ↦ (n ↦ (∑' k, f k) / (n + 1))` on `(ℕ, Measure.count)`,
used to separate restricted weak type `(1, 1)` from strong type `(1, 1)`. -/
def restrictedWeakHarmonicOp (f : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ := (∑' k : ℕ, f k) / ((n : ℝ≥0∞) + 1)

/-- Definitional unfolding of `MeasureTheory.restrictedWeakHarmonicOp`. -/
theorem restrictedWeakHarmonicOp_def (f : ℕ → ℝ≥0∞) (n : ℕ) :
    restrictedWeakHarmonicOp f n = (∑' k : ℕ, f k) / ((n : ℝ≥0∞) + 1) := rfl

/-- Evaluation lemma for `MeasureTheory.restrictedWeakHarmonicOp`. -/
@[simp, grind =] theorem restrictedWeakHarmonicOp_apply (f : ℕ → ℝ≥0∞) (n : ℕ) :
    restrictedWeakHarmonicOp f n = (∑' k : ℕ, f k) / ((n : ℝ≥0∞) + 1) := rfl

/-- `restrictedWeakHarmonicOp` has restricted weak type `(1, 1)` with constant `1` on
`(ℕ, Measure.count)`. -/
theorem hasRestrictedWeakType_restrictedWeakHarmonicOp :
    HasRestrictedWeakType restrictedWeakHarmonicOp Measure.count Measure.count 1 1 1 := by
  rw [hasRestrictedWeakType_of_ne_top_iff ENNReal.one_ne_top]
  intro E hE hEfin t; simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one, one_mul]
  rcases eq_or_ne t 0 with rfl | ht0; · simp
  have hsum_E : (∑' k : ℕ, E.indicator (1 : ℕ → ℝ≥0∞) k) = Measure.count E := by
    rw [← lintegral_count, lintegral_indicator hE]; simp
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht0)
  set N : ℕ := Nat.floor ((Measure.count E).toReal / (t : ℝ))
  have hsub : {n : ℕ | (t : ℝ≥0∞) < restrictedWeakHarmonicOp (E.indicator 1) n} ⊆
      (Finset.range N : Set ℕ) := fun n hn ↦ by
    rw [Finset.mem_coe, Finset.mem_range]
    simp only [mem_ofPred_eq, restrictedWeakHarmonicOp_apply, hsum_E] at hn
    have hmul := (ENNReal.lt_div_iff_mul_lt (Or.inl (by simp)) (Or.inl (by simp))).1 hn
    have hreal : (t : ℝ) * ((n : ℝ) + 1) < (Measure.count E).toReal := by
      simpa [ENNReal.toReal_mul, ENNReal.toReal_add] using (ENNReal.toReal_lt_toReal
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (by simp)) hEfin.ne).2 hmul
    exact Nat.lt_of_not_ge fun hge ↦ by
      have hfl : (Measure.count E).toReal / (t : ℝ) < (n : ℝ) + 1 :=
        (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_succ hge)
      linarith [(div_lt_iff₀ ht_pos).1 hfl]
  have hmeas_le : Measure.count
      {n : ℕ | (t : ℝ≥0∞) < restrictedWeakHarmonicOp (E.indicator 1) n} ≤ (N : ℝ≥0∞) :=
    (measure_mono hsub).trans_eq (by rw [Measure.count_apply_finset]; simp)
  refine (mul_le_mul_right hmeas_le _).trans ?_
  rw [← ENNReal.ofReal_toReal hEfin.ne, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul ht_pos.le]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' ht_pos).1
    (Nat.floor_le (div_nonneg ENNReal.toReal_nonneg ht_pos.le)))

/-- On `(ℕ, Measure.count)`, `restrictedWeakHarmonicOp` maps `{0}.indicator 1` outside `L^1`. -/
theorem eLpNorm_restrictedWeakHarmonicOp_singleton_eq_top :
    eLpNorm (restrictedWeakHarmonicOp (({0} : Set ℕ).indicator 1)) 1 Measure.count = ∞ := by
  have hm : AEStronglyMeasurable (restrictedWeakHarmonicOp (({0} : Set ℕ).indicator 1))
      Measure.count := (measurable_of_countable _).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hm, lintegral_count]
  have hsum0 : (∑' k : ℕ, ({0} : Set ℕ).indicator (1 : ℕ → ℝ≥0∞) k) = 1 :=
    tsum_eq_single 0 (fun k hk ↦ by simp [hk]) |>.trans (by simp)
  have hcongr : (∑' n : ℕ, ‖restrictedWeakHarmonicOp (({0} : Set ℕ).indicator 1) n‖ₑ) =
      ∑' n : ℕ, (((((n : ℝ≥0) + 1)⁻¹ : ℝ≥0)) : ℝ≥0∞) := tsum_congr fun n ↦ by
    simp only [eNorm_eq_self, restrictedWeakHarmonicOp_apply, hsum0, one_div]
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_one, ← ENNReal.coe_add,
      ← ENNReal.coe_inv (by positivity)]
  rw [hcongr]; by_contra hne
  have hsumm_real : Summable fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ := by
    simpa using NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 hne)
  exact Real.not_summable_natCast_inv
    ((summable_nat_add_iff 1).1 (by simpa [Nat.cast_add, Nat.cast_one] using hsumm_real))

/-- **Sharpness witness separating single-endpoint restricted weak type `(1, 1)` from strong
type `(1, 1)`.** -/
theorem exists_hasRestrictedWeakType_and_eLpNorm_eq_top :
    ∃ T : (ℕ → ℝ≥0∞) → ℕ → ℝ≥0∞,
      Monotone T ∧ (∀ (c : ℝ≥0∞) (g : ℕ → ℝ≥0∞), T (fun x ↦ c * g x) ≤ fun y ↦ c * T g y) ∧
      (∀ (g : ℕ → ℕ → ℝ≥0∞) (y : ℕ), T (fun x ↦ ∑' n, g n x) y ≤ ∑' n, T (g n) y) ∧
      HasRestrictedWeakType T Measure.count Measure.count 1 1 1 ∧
      ∃ f : ℕ → ℝ≥0∞, Measurable f ∧ eLpNorm f 1 Measure.count = 1 ∧
        eLpNorm (T f) 1 Measure.count = ∞ :=
  ⟨restrictedWeakHarmonicOp, fun _ _ hfg _ ↦ ENNReal.div_le_div_right (tsum_le_tsum hfg) _,
    fun c g n ↦ by simp [restrictedWeakHarmonicOp_apply, ENNReal.tsum_mul_left, div_eq_mul_inv,
      mul_assoc],
    fun g n ↦ by simp only [restrictedWeakHarmonicOp_apply, div_eq_mul_inv,
      ← ENNReal.tsum_mul_right]; exact tsum_comm.le,
    hasRestrictedWeakType_restrictedWeakHarmonicOp, ({0} : Set ℕ).indicator 1,
    measurable_const.indicator (measurableSet_singleton 0),
    eLpNorm_indicator_singleton_zero_count one_ne_zero,
    eLpNorm_restrictedWeakHarmonicOp_singleton_eq_top⟩
end DiscreteWitnesses
end MeasureTheory
