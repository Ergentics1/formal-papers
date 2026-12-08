module

public import PaperLib.Analysis.FractionalPLaplacian.WeakOperator
public import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedPLaplacian.Truncation

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Convex.StrictConvexSpace
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.StrictConvex
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Weak Dirichlet Problem, Comparison, and Truncation Bounds for the Fractional `p`-Laplacian

Variational existence, weak comparison principle, uniqueness, symmetric truncation bounds,
level-jump tail estimates, subgradient minimality, and unit-ball non-vanishing witnesses for the
regional-complement fractional `p`-Laplacian `(-Δ)_p^s u = f` in `W_0^{s,p}(Ω)` (`1 < p < ∞`,
`0 < s < 1`) on finite-dimensional real inner product spaces `E` equipped with Lebesgue volume
`volume` (`n = Module.finrank ℝ E`), proved under standard Lean axioms.

## Main declarations

* `MeasureTheory.exists_isWeakFracPLaplaceSol`: variational existence of measurable zero-extended
  weak solutions on bounded measurable domains `Ω ⊆ E` for `f ∈ L^∞(Ω)`.
* `MeasureTheory.memWspZero_posPart`, `MeasureTheory.ae_le_of_isWeakFracPLaplaceSol`,
  `MeasureTheory.isWeakFracPLaplaceSol_ae_eq`,
  `MeasureTheory.ae_nonneg_of_isWeakFracPLaplaceSol`: positive-part stability of `W_0^{s,p}(Ω)`,
  weak comparison principle, almost-everywhere uniqueness, and nonnegativity.
* `MeasureTheory.memWspZero_symmTrunc`,
  `MeasureTheory.gagliardoSeminorm_rpow_symmTrunc_le_of_isWeakFracPLaplaceSol`,
  `MeasureTheory.gagliardoEnergy_symmTrunc_le_of_isWeakFracPLaplaceSol`: symmetric truncation
  closure and `L¹`-data Gagliardo energy bounds `[T_k(u)]_{W^{s,p}(E)}^p ≤ k ∫_Ω |f|`.
* `MeasureTheory.levelJumpRegion`, `MeasureTheory.mem_levelJumpRegion`,
  `MeasureTheory.integrableOn_and_setIntegral_levelJumpRegion_le`: two-point level-jump region
  across `[h, h + 1]` and nonlocal tail bound controlled by `∫_{Ω ∩ {|u| > h}} |f|`.
* `MeasureTheory.subgradient_le_of_isWeakFracPLaplaceSol`,
  `MeasureTheory.not_ae_eq_zero_of_isWeakFracPLaplaceSol_const_one_ball`,
  `MeasureTheory.exists_not_ae_eq_zero_isWeakFracPLaplaceSol_ball`: Dirichlet energy minimality
  over `W_0^{s,p}(Ω)` and unit-ball non-vanishing witnesses for constant unit forcing `f = 1`.
-/

public section

noncomputable section

namespace MeasureTheory

open Bornology Filter Function Metric Module PaperLib Set TauCeti TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

/-! ### 1. Fractional Poincaré Inequality and Variational Existence -/

section Existence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem exists_setLIntegral_le_gagliardoEnergy_of_isBounded [Nontrivial E]
    {p s : ℝ} (hp : 0 < p) (hs0 : 0 < s) {Ω : Set E} (hb : IsBounded Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, (∀ᵐ x ∂volume.restrict Ωᶜ, u x = 0) →
      ∫⁻ x in Ω, ‖u x‖ₑ ^ p ∂volume ≤ ENNReal.ofReal C * gagliardoEnergy p s Set.univ u := by
  obtain ⟨R₀, hR₀⟩ := hb.subset_closedBall (0 : E)
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hΩ_sub : Ω ⊆ closedBall (0 : E) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  set x₀ : E := ((2 * R) / ‖v₀‖) • v₀
  have hx₀_norm : ‖x₀‖ = 2 * R := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_pos_iff.mpr hv₀).ne']
  set B : Set E := ball x₀ R
  have hB_compl : B ⊆ Ωᶜ := fun y hy hxΩ ↦ by
    have hyx₀ : ‖y - x₀‖ < R := by simpa [B, dist_eq_norm] using hy
    have hyR : ‖y‖ ≤ R := by simpa using hΩ_sub hxΩ
    linarith [norm_le_insert y x₀]
  have hB_pos : 0 < (volume : Measure E) B := measure_ball_pos volume x₀ hR_pos
  have hB_lt : (volume : Measure E) B < ⊤ := measure_ball_lt_top
  set β : ℝ := (Module.finrank ℝ E : ℝ) + p * s
  have hβ_pos : 0 < β := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (mul_pos hp hs0)
  set K : ℝ≥0∞ := ENNReal.ofReal ((4 * R) ^ β) / (volume : Measure E) B
  have hK_lt : K < ⊤ := ENNReal.div_lt_top ENNReal.ofReal_ne_top hB_pos.ne'
  refine ⟨K.toReal + 1, by positivity, fun u hu ↦ ?_⟩
  have hK_le : K ≤ ENNReal.ofReal (K.toReal + 1) :=
    (ENNReal.ofReal_toReal hK_lt.ne).symm.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have huB : ∀ᵐ y ∂volume.restrict B, u y = 0 := ae_restrict_of_ae_restrict_of_subset hB_compl hu
  have hpt : ∀ x ∈ closedBall (0 : E) R, ‖u x‖ₑ ^ p ≤ K *
      ∫⁻ y : E, ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ β ∂volume := fun x hxR_mem ↦ by
    have hxR : ‖x‖ ≤ R := by simpa using hxR_mem
    have hconst : (volume : Measure E) B * ‖u x‖ₑ ^ p = ∫⁻ y in B, ‖u x - u y‖ₑ ^ p ∂volume := by
      have hae : (fun _ : E ↦ ‖u x‖ₑ ^ p) =ᵐ[volume.restrict B] fun y ↦ ‖u x - u y‖ₑ ^ p :=
        huB.mono fun y hy ↦ by simp [hy]
      rw [← lintegral_congr_ae hae, setLIntegral_const, mul_comm]
    have hdom : ∫⁻ y in B, ‖u x - u y‖ₑ ^ p ∂volume ≤
        ENNReal.ofReal ((4 * R) ^ β) * ∫⁻ y in B, ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ β ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ((ae_restrict_mem isOpen_ball.measurableSet).mono fun y hyB ↦ ?_)
      have hyx₀ : ‖y - x₀‖ < R := by simpa [B, dist_eq_norm] using hyB
      have hxy4 : ‖x - y‖ ≤ 4 * R := by
        have h1 := norm_sub_le (x - x₀) (y - x₀)
        rw [show x - x₀ - (y - x₀) = x - y by abel] at h1
        linarith [norm_sub_le x x₀]
      have hrpow_le : ‖x - y‖ₑ ^ β ≤ ENNReal.ofReal ((4 * R) ^ β) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hβ_pos.le]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hxy4) hβ_pos.le
      by_cases hxy0 : x = y
      · simp [hxy0, ENNReal.zero_rpow_of_pos hp]
      · have h0 : ‖x - y‖ₑ ^ β ≠ 0 :=
          (ENNReal.rpow_pos (eNorm_pos.mpr (sub_ne_zero.mpr hxy0)) eNorm_lt_top.ne).ne'
        calc ‖u x - u y‖ₑ ^ p
            = ‖x - y‖ₑ ^ β * (‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ β) :=
              (ENNReal.mul_div_cancel h0 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hrpow_le)).symm
          _ ≤ ENNReal.ofReal ((4 * R) ^ β) * (‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ β) := by gcongr
    have hsub_u : ∫⁻ y in B, ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ β ∂volume ≤
        ∫⁻ y : E, ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ β ∂volume := setLIntegral_le_lintegral B _
    have hmul_le : (volume : Measure E) B * ‖u x‖ₑ ^ p ≤
        ENNReal.ofReal ((4 * R) ^ β) * ∫⁻ y : E, ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ β ∂volume :=
      hconst.trans_le (hdom.trans (by gcongr))
    calc ‖u x‖ₑ ^ p
        = ((volume : Measure E) B * ‖u x‖ₑ ^ p) / (volume : Measure E) B := by
          rw [mul_comm, ENNReal.mul_div_cancel_right hB_pos.ne' hB_lt.ne]
      _ ≤ (ENNReal.ofReal ((4 * R) ^ β) *
            ∫⁻ y : E, ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ β ∂volume) / (volume : Measure E) B :=
          ENNReal.div_le_div_right hmul_le _
      _ = K * ∫⁻ y : E, ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ β ∂volume := by
          dsimp only [K]; simp only [div_eq_mul_inv]; ring
  calc ∫⁻ x in Ω, ‖u x‖ₑ ^ p ∂volume
      ≤ ∫⁻ x in closedBall (0 : E) R, ‖u x‖ₑ ^ p ∂volume := lintegral_mono_set hΩ_sub
    _ ≤ ∫⁻ x in closedBall (0 : E) R,
          K * ∫⁻ y : E, ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ β ∂volume ∂volume :=
        setLIntegral_mono' isClosed_closedBall.measurableSet hpt
    _ ≤ ∫⁻ x : E, K * ∫⁻ y : E, ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ β ∂volume ∂volume :=
        setLIntegral_le_lintegral _ _
    _ = K * gagliardoEnergy p s Set.univ u := by
        rw [lintegral_const_mul' _ _ hK_lt.ne, gagliardoEnergy_def, Measure.restrict_univ]
    _ ≤ ENNReal.ofReal (K.toReal + 1) * gagliardoEnergy p s Set.univ u := by gcongr

private theorem surjective_inclusionInDoubleDual_prod {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (hA : Surjective (NormedSpace.inclusionInDoubleDual ℝ A))
    (hB : Surjective (NormedSpace.inclusionInDoubleDual ℝ B)) :
    Surjective (NormedSpace.inclusionInDoubleDual ℝ (A × B)) := by
  intro Φ
  let i₁ : StrongDual ℝ A →L[ℝ] StrongDual ℝ (A × B) :=
    (ContinuousLinearMap.fst ℝ A B).precomp ℝ
  let i₂ : StrongDual ℝ B →L[ℝ] StrongDual ℝ (A × B) :=
    (ContinuousLinearMap.snd ℝ A B).precomp ℝ
  obtain ⟨a, ha⟩ := hA (Φ.comp i₁)
  obtain ⟨b, hb⟩ := hB (Φ.comp i₂)
  refine ⟨(a, b), ContinuousLinearMap.ext fun ℓ ↦ ?_⟩
  have hℓ : ℓ = i₁ (ℓ.comp (ContinuousLinearMap.inl ℝ A B)) +
      i₂ (ℓ.comp (ContinuousLinearMap.inr ℝ A B)) :=
    ContinuousLinearMap.ext fun p ↦ by
      change ℓ p = ℓ (p.1, 0) + ℓ (0, p.2)
      rw [← ℓ.map_add]; simp
  have ha' : ℓ (a, 0) = Φ (i₁ (ℓ.comp (ContinuousLinearMap.inl ℝ A B))) :=
    DFunLike.congr_fun ha (ℓ.comp (ContinuousLinearMap.inl ℝ A B))
  have hb' : ℓ (0, b) = Φ (i₂ (ℓ.comp (ContinuousLinearMap.inr ℝ A B))) :=
    DFunLike.congr_fun hb (ℓ.comp (ContinuousLinearMap.inr ℝ A B))
  have hsum : ℓ (a, 0) + ℓ (0, b) = ℓ (a, b) := by rw [← map_add]; simp
  change ℓ (a, b) = Φ ℓ
  rw [← hsum, ha', hb', ← map_add, ← hℓ]

/-- **Existence of Weak Solutions for Bounded Data (`f ∈ L^∞(Ω)`).**
For `[Nontrivial E]`, bounded measurable `Ω ⊆ E`, `1 < p`, `0 < s`, and
`MemLp f ∞ (volume.restrict Ω)`, there exists a measurable `u : E → ℝ` vanishing everywhere on
`Ωᶜ` with `IsWeakFracPLaplaceSol p s Ω f u`. -/
theorem exists_isWeakFracPLaplaceSol [Nontrivial E] {p s : ℝ} (hp : 1 < p) (hs0 : 0 < s)
    {Ω : Set E} (hΩ : MeasurableSet Ω) (hb : IsBounded Ω) {f : E → ℝ}
    (hf : MemLp f ∞ (volume.restrict Ω)) :
    ∃ u : E → ℝ, Measurable u ∧ (∀ x ∈ Ωᶜ, u x = 0) ∧ IsWeakFracPLaplaceSol p s Ω f u := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set q : ℝ≥0∞ := ENNReal.ofReal p
  set q' : ℝ≥0∞ := ENNReal.conjExponent q
  have hq1 : 1 < q := by rwa [ENNReal.one_lt_ofReal]
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hq_top : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_real : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hFact_q : Fact (1 ≤ q) := ⟨hq1.le⟩
  have hFact_q' : Fact (1 ≤ q') := ⟨ENNReal.HolderConjugate.one_le q' q⟩
  have hFin_Ω : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let X₁ := Lp ℝ q ((volume : Measure E).restrict Ω)
  let X₂ := Lp ℝ q ((volume : Measure E).prod (volume : Measure E))
  let W : Set (X₁ × X₂) :=
    {P | ∀ᵐ z ∂((volume : Measure E).prod (volume : Measure E)),
      P.2 z = fracPDiffQuot p s (Ω.indicator P.1) z}
  have hind_zero : Ω.indicator (0 : X₁) =ᵐ[volume] (0 : E → ℝ) :=
    ((ae_eq_restrict_iff_indicator_ae_eq hΩ).mp (Lp.coeFn_zero ℝ q (volume.restrict Ω))).trans
      (Filter.Eventually.of_forall fun _ ↦ by simp)
  have hW_ne : W.Nonempty := ⟨(0, 0), by
    filter_upwards [Lp.coeFn_zero ℝ q ((volume : Measure E).prod (volume : Measure E)),
      fracPDiffQuot_congr_ae (p := p) (s := s) hind_zero] with z hz1 hz2
    exact hz1.trans (hz2.trans (fracPDiffQuot_zero p s z)).symm⟩
  have hW_lin : ∀ {P Q : X₁ × X₂}, P ∈ W → Q ∈ W → ∀ a b : ℝ, a • P + b • Q ∈ W := by
    intro P Q hP hQ a b
    have hcomb_res : ⇑(a • P.1 + b • Q.1) =ᵐ[volume.restrict Ω]
        fun x ↦ a * P.1 x + b * Q.1 x := by
      filter_upwards [Lp.coeFn_add (a • P.1) (b • Q.1), Lp.coeFn_smul a P.1,
        Lp.coeFn_smul b Q.1] with x hx ha hb
      rw [hx, Pi.add_apply, ha, hb, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have hind_comb : Ω.indicator ⇑(a • P.1 + b • Q.1) =ᵐ[volume]
        a • Ω.indicator P.1 + b • Ω.indicator Q.1 :=
      ((ae_eq_restrict_iff_indicator_ae_eq hΩ).mp hcomb_res).trans
        (Filter.Eventually.of_forall fun x ↦ by by_cases hx : x ∈ Ω <;> simp [hx])
    filter_upwards [Lp.coeFn_add (a • P.2) (b • Q.2), Lp.coeFn_smul a P.2, Lp.coeFn_smul b Q.2,
      hP, hQ, fracPDiffQuot_congr_ae (p := p) (s := s) hind_comb] with z hz ha hb hPz hQz hcz
    change ⇑(a • P.2 + b • Q.2) z = fracPDiffQuot p s (Ω.indicator ⇑(a • P.1 + b • Q.1)) z
    rw [hz, Pi.add_apply, ha, hb, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      hPz, hQz, hcz, fracPDiffQuot_add, fracPDiffQuot_smul, fracPDiffQuot_smul]
  have hW_conv : Convex ℝ W := fun _ hP _ hQ a b _ _ _ ↦ hW_lin hP hQ a b
  have hW_closed : IsClosed W := isSeqClosed_iff_isClosed.mp fun seq P hseq hlim ↦ by
    obtain ⟨φ, hφ_mono, hφ⟩ :=
      (tendstoInMeasure_of_tendsto_Lp ((continuous_fst.tendsto P).comp hlim)).exists_seq_tendsto_ae
    have hind_lim : ∀ᵐ x ∂volume,
        Tendsto (fun k ↦ Ω.indicator (seq (φ k)).1 x) atTop (𝓝 (Ω.indicator P.1 x)) :=
      (ae_imp_of_ae_restrict hφ).mono fun x hx ↦ by
        by_cases hxΩ : x ∈ Ω
        · simpa [hxΩ, Function.comp_def] using hx hxΩ
        · simp [hxΩ]
    obtain ⟨ψ, hψ_mono, hψ⟩ := (tendstoInMeasure_of_tendsto_Lp
      (((continuous_snd.tendsto P).comp hlim).comp hφ_mono.tendsto_atTop)).exists_seq_tendsto_ae
    have hqmp1 : MeasureTheory.QuasiMeasurePreserving Prod.fst
        ((volume : Measure E).prod (volume : Measure E)) (volume : Measure E) :=
      Measure.quasiMeasurePreserving_fst
    have hqmp2 : MeasureTheory.QuasiMeasurePreserving Prod.snd
        ((volume : Measure E).prod (volume : Measure E)) (volume : Measure E) :=
      Measure.quasiMeasurePreserving_snd
    filter_upwards [hψ, ae_all_iff.mpr fun m ↦ hseq (φ (ψ m)),
      hqmp1.ae hind_lim, hqmp2.ae hind_lim] with z hz2 hzm hzf hzs
    refine tendsto_nhds_unique hz2 (Tendsto.congr (fun m ↦ (hzm m).symm) ?_)
    simp_rw [fracPDiffQuot_def]
    exact ((hzf.comp hψ_mono.tendsto_atTop).sub
      (hzs.comp hψ_mono.tendsto_atTop)).div_const _
  obtain ⟨C_P, hCP_pos, hCP⟩ := exists_setLIntegral_le_gagliardoEnergy_of_isBounded hp0 hs0 hb
  have hpoinc_W : ∀ P ∈ W, ‖P.1‖ ^ p ≤ C_P * ‖P.2‖ ^ p := fun P hP ↦ by
    set uP : E → ℝ := Ω.indicator P.1
    have h1 : ∫⁻ x in Ω, ‖uP x‖ₑ ^ p ∂volume = ‖P.1‖ₑ ^ p := by
      have hae : (fun x ↦ ‖uP x‖ₑ ^ p) =ᵐ[volume.restrict Ω] fun x ↦ ‖P.1 x‖ₑ ^ p :=
        (ae_restrict_mem hΩ).mono fun x hx ↦ by simp [uP, hx]
      rw [lintegral_congr_ae hae, Lp.eNorm_def,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top (Lp.aestronglyMeasurable P.1),
        hq_real, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    have h2 : gagliardoEnergy p s Set.univ uP = ‖P.2‖ₑ ^ p := by
      have hae2 : (fun z ↦ ‖fracPDiffQuot p s uP z‖ₑ ^ p) =ᵐ[volume.prod volume]
          fun z ↦ ‖P.2 z‖ₑ ^ p := hP.mono fun z hz ↦ by dsimp only; rw [hz]
      rw [gagliardoEnergy_univ_eq_lintegral_fracPDiffQuot hp0 s
        ((aemeasurable_indicator_iff hΩ).mpr (Lp.aestronglyMeasurable P.1).aemeasurable),
        lintegral_congr_ae hae2, Lp.eNorm_def,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top (Lp.aestronglyMeasurable P.2),
        hq_real, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    have hle := hCP uP ((ae_restrict_mem hΩ.compl).mono fun _ hx ↦ indicator_of_notMem hx _)
    rw [h1, h2] at hle
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_lt_top.ne)) hle
    rwa [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_ofReal hCP_pos.le,
      ← ENNReal.toReal_rpow, toReal_eNorm, toReal_eNorm] at hr
  have hf_q' : MemLp f q' (volume.restrict Ω) := hf.mono_exponent le_top
  let L₁ : X₁ →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict Ω) q' q (hf_q'.toLp f)
  let L : StrongDual ℝ (X₁ × X₂) := L₁.comp (ContinuousLinearMap.fst ℝ X₁ X₂)
  let J : X₁ × X₂ → ℝ := fun P ↦ (1 / p) * ‖P.2‖ ^ p - L P
  have hJ_cont : Continuous J :=
    (continuous_const.mul ((continuous_snd.norm).rpow_const fun _ ↦ Or.inr hp0.le)).sub
      L.continuous
  have hStrict_X₂ : StrictConvexSpace ℝ X₂ := MeasureTheory.Lp.strictConvexSpace hq1 hq_top
  have hJ_strict : StrictConvexOn ℝ W J := by
    refine ⟨hW_conv, fun P hP Q hQ hPQ a b ha hb hab ↦ ?_⟩
    have hP2Q2 : P.2 ≠ Q.2 := fun heq ↦ hPQ <| Prod.ext (by
      have hp_zero := hpoinc_W (P - Q) (by simpa [sub_eq_add_neg] using hW_lin hP hQ 1 (-1))
      simp only [Prod.fst_sub, Prod.snd_sub, heq, sub_self, norm_zero,
        Real.zero_rpow hp0.ne', mul_zero] at hp_zero
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (by
        by_contra hgt; push Not at hgt; exact (Real.rpow_pos_of_pos hgt p).not_ge hp_zero))) heq
    have hsc := (TauCeti.strictConvexOn_norm_rpow (E := X₂) hp).2 (mem_univ P.2) (mem_univ Q.2)
      hP2Q2 ha hb hab
    have hL_lin : L (a • P + b • Q) = a * L P + b * L Q := by simp [map_add, map_smul]
    change (1 / p) * ‖a • P.2 + b • Q.2‖ ^ p - L (a • P + b • Q) <
      a * ((1 / p) * ‖P.2‖ ^ p - L P) + b * ((1 / p) * ‖Q.2‖ ^ p - L Q)
    simp only [smul_eq_mul] at hsc; rw [hL_lin]
    linarith [mul_lt_mul_of_pos_left hsc (one_div_pos.mpr hp0)]
  have hJ_coerc : IsNormCoerciveOn (fun P ↦ (J P : EReal)) W := by
    set M : ℝ := max (C_P ^ (1 / p)) 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hMp : M ^ p ≠ 0 := (Real.rpow_pos_of_pos hM_pos p).ne'
    set c₀ : ℝ := (1 / p) / M ^ p
    have hc₀_pos : 0 < c₀ := by positivity
    have hgrowth : ∀ P ∈ W, ((c₀ * ‖P‖ ^ p - 0 : ℝ) : EReal) ≤
        (((1 / p) * ‖P.2‖ ^ p : ℝ) : EReal) := fun P hP ↦ EReal.coe_le_coe_iff.mpr <| by
      have h1 : ‖P.1‖ ≤ C_P ^ (1 / p) * ‖P.2‖ := by
        have h := Real.rpow_le_rpow (by positivity) (hpoinc_W P hP) (one_div_pos.mpr hp0).le
        rwa [← Real.rpow_mul (norm_nonneg P.1), mul_one_div_cancel hp0.ne', Real.rpow_one,
          Real.mul_rpow hCP_pos.le (Real.rpow_nonneg (norm_nonneg P.2) p),
          ← Real.rpow_mul (norm_nonneg P.2), mul_one_div_cancel hp0.ne', Real.rpow_one] at h
      have h2 : ‖P.2‖ ≤ M * ‖P.2‖ :=
        le_mul_of_one_le_left (norm_nonneg P.2) (le_max_right (C_P ^ (1 / p)) 1)
      have hnormP : ‖P‖ ≤ M * ‖P.2‖ := max_le
        (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg P.2))) h2
      have hrpowP : ‖P‖ ^ p ≤ M ^ p * ‖P.2‖ ^ p :=
        (Real.rpow_le_rpow (norm_nonneg P) hnormP hp0.le).trans_eq
          (Real.mul_rpow hM_pos.le (norm_nonneg P.2))
      rw [sub_zero]
      calc c₀ * ‖P‖ ^ p ≤ c₀ * (M ^ p * ‖P.2‖ ^ p) := mul_le_mul_of_nonneg_left hrpowP hc₀_pos.le
        _ = (1 / p) * ‖P.2‖ ^ p := by dsimp only [c₀]; field_simp [hMp]
    exact (isNormCoerciveOn_add_strongDual_of_rpow_norm_le hc₀_pos hp hgrowth (-L)).mono
      fun P _ ↦ by simp [J, sub_eq_add_neg]
  obtain ⟨P₀, ⟨hP₀W, hP₀_min⟩, -⟩ := existsUnique_isMinOn_of_strictConvexOn
    (surjective_inclusionInDoubleDual_prod
      (MeasureTheory.Lp.surjective_inclusionInDoubleDual hq1 hq_top)
      (MeasureTheory.Lp.surjective_inclusionInDoubleDual hq1 hq_top))
    hW_ne hW_closed hJ_strict (hJ_cont.lowerSemicontinuous.lowerSemicontinuousOn W)
    (Or.inr hJ_coerc)
  set u : E → ℝ := Ω.indicator ((Lp.aestronglyMeasurable P₀.1).mk P₀.1)
  have hu_meas : Measurable u := ((Lp.aestronglyMeasurable P₀.1).measurable_mk).indicator hΩ
  have hu_compl_all : ∀ x ∈ Ωᶜ, u x = 0 := fun _ hx ↦ indicator_of_notMem hx _
  have hu_ae_ind : u =ᵐ[volume] Ω.indicator P₀.1 :=
    (ae_eq_restrict_iff_indicator_ae_eq hΩ).mp (Lp.aestronglyMeasurable P₀.1).ae_eq_mk.symm
  have hu_memLp_univ : MemLp u q (volume.restrict Set.univ) := by
    rw [Measure.restrict_univ]
    exact (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr
      ((Lp.memLp P₀.1).ae_eq (Lp.aestronglyMeasurable P₀.1).ae_eq_mk)
  have hP₀2_ae : P₀.2 =ᵐ[volume.prod volume] fracPDiffQuot p s u :=
    Filter.EventuallyEq.trans hP₀W (fracPDiffQuot_congr_ae hu_ae_ind.symm)
  have hu_gag : gagliardoEnergy p s Set.univ u ≠ ⊤ :=
    (memLp_fracPDiffQuot_iff hp0 s hu_meas.aemeasurable).mp ((Lp.memLp P₀.2).ae_eq hP₀2_ae)
  have hu_wsp0 : MemWspZero p s Ω u := (memWspZero_iff p s Ω u).mpr
    ⟨(memWsp_iff p s Set.univ u).mpr ⟨hu_memLp_univ, hu_gag⟩,
      (ae_restrict_mem hΩ.compl).mono fun x hx ↦ hu_compl_all x hx⟩
  refine ⟨u, hu_meas, hu_compl_all, isWeakFracPLaplaceSol_iff.mpr
    ⟨hu_wsp0, fun v hv ↦ ⟨hf_q'.integrable_mul hv.memWsp.memLp, ?_⟩⟩⟩
  let V₁ : X₁ := hv.memWsp.memLp.toLp v
  have hDv_mem : MemLp (fracPDiffQuot p s v) q (volume.prod volume) :=
    (memLp_fracPDiffQuot_iff hp0 s (memWspZero_aemeasurable hv)).mpr
      hv.memWsp_univ.gagliardoEnergy_ne_top
  let V₂ : X₂ := hDv_mem.toLp (fracPDiffQuot p s v)
  have hind_V₁ : Ω.indicator V₁ =ᵐ[volume] v := by
    have h_on : Ω.indicator V₁ =ᵐ[volume.restrict Ω] v :=
      ((ae_restrict_mem hΩ).and hv.memWsp.memLp.coeFn_toLp).mono fun x ⟨hxΩ, hxv⟩ ↦ by
        simpa [hxΩ] using hxv
    have h_off : Ω.indicator V₁ =ᵐ[volume.restrict Ωᶜ] v :=
      ((ae_restrict_mem hΩ.compl).and hv.ae_eq_zero_compl).mono fun x ⟨hxΩ, hxv⟩ ↦ by
        simp [indicator_of_notMem hxΩ, hxv]
    filter_upwards [ae_imp_of_ae_restrict h_on, ae_imp_of_ae_restrict h_off] with x h1 h2
    by_cases hx : x ∈ Ω
    · exact h1 hx
    · exact h2 hx
  have hVW : (V₁, V₂) ∈ W :=
    Filter.EventuallyEq.trans hDv_mem.coeFn_toLp (fracPDiffQuot_congr_ae hind_V₁.symm)
  have hel : ∀ ψ : X₁ × X₂, ψ ∈ W →
      0 ≤ (∫ z, PDE.porosityPhi (p - 1) (P₀.2 z) * ψ.2 z ∂(volume.prod volume)) - L ψ := by
    intro ψ hψ
    let g : ℝ → ℝ := fun t ↦ (1 / p) * ‖P₀.2 + t • ψ.2‖ ^ p - t * L ψ
    have hd : HasDerivAt g
        ((∫ z, PDE.porosityPhi (p - 1) (P₀.2 z) * ψ.2 z ∂(volume.prod volume)) - L ψ) 0 :=
      (hasDerivAt_lp_norm_rpow_div hp P₀.2 ψ.2).sub
        (by simpa only [id_eq, one_mul] using (hasDerivAt_id' (0 : ℝ)).mul_const (L ψ))
    have hmin_t : ∀ t : ℝ, g 0 ≤ g t := fun t ↦ by
      have hle := isMinOn_iff.mp hP₀_min (P₀ + t • ψ) (by simpa using hW_lin hP₀W hψ 1 t)
      change (1 / p) * ‖P₀.2‖ ^ p - L P₀ ≤ (1 / p) * ‖P₀.2 + t • ψ.2‖ ^ p - L (P₀ + t • ψ) at hle
      rw [map_add, map_smul, smul_eq_mul] at hle
      dsimp only [g]; simp only [zero_smul, add_zero, zero_mul, sub_zero]; linarith
    have hslope : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ (t - 0)⁻¹ • (g t - g 0) :=
      eventually_nhdsWithin_iff.mpr <| Filter.Eventually.of_forall fun t (ht : 0 < t) ↦ by
        simp only [sub_zero, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr (hmin_t t))
    exact ge_of_tendsto hd.tendsto_slope_zero_right (by simpa [slope_def_module] using hslope)
  have hge1 := hel (V₁, V₂) hVW
  have hge2 := hel (-(V₁, V₂)) (by simpa using hW_lin hVW hVW (-1) 0)
  have hneg_int : ∫ z, PDE.porosityPhi (p - 1) (P₀.2 z) * (-V₂ : X₂) z ∂(volume.prod volume) =
      -∫ z, PDE.porosityPhi (p - 1) (P₀.2 z) * V₂ z ∂(volume.prod volume) := by
    rw [← integral_neg]
    exact integral_congr_ae ((Lp.coeFn_neg V₂).mono fun z hz ↦ by
      dsimp only [Pi.neg_apply] at hz ⊢; rw [hz, mul_neg])
  rw [Prod.snd_neg, hneg_int, map_neg] at hge2
  have heq_pair : ∫ z, PDE.porosityPhi (p - 1) (P₀.2 z) * V₂ z ∂(volume.prod volume) =
      L (V₁, V₂) := by linarith
  have hLHS : ∫ z in nonlocalComplement Ω, fracPLaplaceIntegrand p s u v z ∂(volume.prod volume) =
      ∫ z, PDE.porosityPhi (p - 1) (P₀.2 z) * V₂ z ∂(volume.prod volume) := by
    rw [setIntegral_nonlocalComplement_fracPLaplaceIntegrand_eq_integral p s Ω u
      hv.ae_eq_zero_compl]
    exact integral_congr_ae ((hP₀2_ae.and hDv_mem.coeFn_toLp).mono fun z ⟨hz1, hz2⟩ ↦ by
      dsimp only; rw [fracPLaplaceIntegrand_eq_porosityPhi_fracPDiffQuot hp s u v z, hz1, hz2])
  have hRHS : L (V₁, V₂) = ∫ x in Ω, f x * v x ∂volume := by
    change L₁ V₁ = _; rw [ContinuousLinearMap.lpPairing_mul_eq_integral]
    exact integral_congr_ae ((hf_q'.coeFn_toLp.and hv.memWsp.memLp.coeFn_toLp).mono
      fun _ ⟨hfx, hvx⟩ ↦ by dsimp only; rw [hfx, hvx])
  rw [hLHS, heq_pair, hRHS]

end Existence

/-! ### 2. Weak Comparison Principle, Uniqueness, and Nonnegativity -/

section ComparisonAndUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `W_0^{s,p}(Ω)` is closed under taking positive parts `u_+ = max u 0` when `0 ≤ p`. -/
theorem memWspZero_posPart {p : ℝ} (hp : 0 ≤ p) {s : ℝ} {Ω : Set E} {u : E → ℝ}
    (hu : MemWspZero p s Ω u) : MemWspZero p s Ω (fun x ↦ max (u x) 0) := by
  have hup := hu.memWsp_univ.memLp
  have hsm : AEStronglyMeasurable (fun x ↦ max (u x) 0) (volume.restrict Set.univ) :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable hup.aestronglyMeasurable
  have hmemLp : MemLp (fun x ↦ max (u x) 0) (ENNReal.ofReal p) (volume.restrict Set.univ) :=
    MemLp.mono' hup.norm hsm (Filter.Eventually.of_forall fun x ↦ by
      rcases le_total (u x) 0 with hx | hx
      · simp [max_eq_right hx]
      · simp [max_eq_left hx, abs_of_nonneg hx])
  exact (memWspZero_iff p s Ω _).mpr
    ⟨(memWsp_iff p s Set.univ _).mpr ⟨hmemLp, ne_top_of_le_ne_top
      hu.memWsp_univ.gagliardoEnergy_ne_top (gagliardoEnergy_posPart_le hp s Set.univ u)⟩,
    hu.ae_eq_zero_compl.mono fun _ hx ↦ by simp [hx]⟩

/-- **Weak Comparison Principle for the Fractional `p`-Laplacian.**
On a bounded domain `Ω ⊆ E` (`[Nontrivial E]`, `1 < p`, `0 < s`), if `u₁` and `u₂` are weak
solutions for `f₁ ≤ᵐ[volume.restrict Ω] f₂`, then `u₁ ≤ᵐ[volume] u₂`. -/
theorem ae_le_of_isWeakFracPLaplaceSol [Nontrivial E] {p s : ℝ} (hp : 1 < p) (hs0 : 0 < s)
    {Ω : Set E} (hb : IsBounded Ω) {f₁ f₂ u₁ u₂ : E → ℝ}
    (hu₁ : IsWeakFracPLaplaceSol p s Ω f₁ u₁) (hu₂ : IsWeakFracPLaplaceSol p s Ω f₂ u₂)
    (hf : f₁ ≤ᵐ[volume.restrict Ω] f₂) :
    u₁ ≤ᵐ[volume] u₂ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let w : E → ℝ := fun x ↦ max (u₁ x - u₂ x) 0
  have hw : MemWspZero p s Ω w :=
    memWspZero_posPart hp0.le (hu₁.memWspZero.sub hp.le hu₂.memWspZero)
  have hw_m : AEMeasurable w volume := memWspZero_aemeasurable hw
  have hint₁ := integrable_fracPLaplaceIntegrand hp (memWspZero_aemeasurable hu₁.memWspZero) hw_m
    hu₁.memWspZero.memWsp_univ.gagliardoEnergy_ne_top hw.memWsp_univ.gagliardoEnergy_ne_top
  have hint₂ := integrable_fracPLaplaceIntegrand hp (memWspZero_aemeasurable hu₂.memWspZero) hw_m
    hu₂.memWspZero.memWsp_univ.gagliardoEnergy_ne_top hw.memWsp_univ.gagliardoEnergy_ne_top
  have hrhs_le : ∫ x in Ω, f₁ x * w x ∂volume ≤ ∫ x in Ω, f₂ x * w x ∂volume :=
    integral_mono_ae (hu₁.integrableOn hw) (hu₂.integrableOn hw) <|
      hf.mono fun _ hx ↦ mul_le_mul_of_nonneg_right hx (le_max_right _ _)
  have hint_sub_le : ∫ z, (fracPLaplaceIntegrand p s u₁ w z - fracPLaplaceIntegrand p s u₂ w z)
      ∂(volume.prod volume) ≤ 0 := by
    rw [integral_sub hint₁ hint₂, hu₁.integral_eq hw, hu₂.integral_eq hw]; linarith
  have hnonneg : ∀ z : E × E,
      0 ≤ fracPLaplaceIntegrand p s u₁ w z - fracPLaplaceIntegrand p s u₂ w z :=
    fracPLaplaceIntegrand_sub_posPart_nonneg hp s u₁ u₂
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hnonneg)
    (hint₁.sub hint₂)).mp (le_antisymm hint_sub_le (integral_nonneg hnonneg))
  have hdiag_null : (volume.prod volume) {z : E × E | z.1 = z.2} = 0 := by
    have hsing : (fun x : E ↦ (volume : Measure E) (Prod.mk x ⁻¹' {z : E × E | z.1 = z.2})) =
        fun _ ↦ 0 := funext fun x ↦ by
      rw [show Prod.mk x ⁻¹' {z : E × E | z.1 = z.2} = ({x} : Set E) by ext y; simp [eq_comm],
        measure_singleton]
    rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet, hsing,
      lintegral_zero]
  have hw_gag_zero : gagliardoEnergy p s Set.univ w = 0 := by
    rw [gagliardoEnergy_univ_eq_lintegral_fracPDiffQuot hp0 s hw_m]
    refine (lintegral_eq_zero_iff'
      ((aemeasurable_fracPDiffQuot p s hw_m).eNorm.pow_const p)).mpr ?_
    filter_upwards [hae_zero, compl_mem_ae_iff.mpr hdiag_null] with z hz0 hzne
    have hweq : w z.1 = w z.2 :=
      (fracPLaplaceIntegrand_sub_posPart_eq_zero_iff hp s u₁ u₂ hzne).mp hz0
    rw [fracPDiffQuot_def, hweq]; simp [ENNReal.zero_rpow_of_pos hp0]
  obtain ⟨C_P, -, hCP⟩ := exists_setLIntegral_le_gagliardoEnergy_of_isBounded hp0 hs0 hb
  have hlp_zero : ∫⁻ x in Ω, ‖w x‖ₑ ^ p ∂volume = 0 := by
    have hle := hCP w hw.ae_eq_zero_compl; rw [hw_gag_zero, mul_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  have hw_on : ∀ᵐ x ∂volume.restrict Ω, w x = 0 :=
    ((lintegral_eq_zero_iff' (hw_m.restrict.eNorm.pow_const p)).mp hlp_zero).mono
      fun x hx ↦ by_contra fun hne ↦
        (ENNReal.rpow_pos (eNorm_pos.mpr hne) eNorm_lt_top.ne).ne' hx
  filter_upwards [ae_imp_of_ae_restrict hw_on, ae_imp_of_ae_restrict hw.ae_eq_zero_compl]
    with x h1 h2
  have hwx : w x = 0 := by
    by_cases hx : x ∈ Ω
    · exact h1 hx
    · exact h2 hx
  linarith [(le_max_left (u₁ x - u₂ x) 0).trans_eq hwx]

/-- **Almost-Everywhere Uniqueness of Weak Solutions** on bounded `Ω` (`1 < p`, `0 < s`). -/
theorem isWeakFracPLaplaceSol_ae_eq [Nontrivial E] {p s : ℝ} (hp : 1 < p) (hs0 : 0 < s)
    {Ω : Set E} (hb : IsBounded Ω) {f u₁ u₂ : E → ℝ}
    (hu₁ : IsWeakFracPLaplaceSol p s Ω f u₁) (hu₂ : IsWeakFracPLaplaceSol p s Ω f u₂) :
    u₁ =ᵐ[volume] u₂ :=
  (ae_le_of_isWeakFracPLaplaceSol hp hs0 hb hu₁ hu₂ EventuallyLE.rfl).antisymm
    (ae_le_of_isWeakFracPLaplaceSol hp hs0 hb hu₂ hu₁ EventuallyLE.rfl)

/-- **Nonnegativity of Weak Solutions** when `0 ≤ᵐ[volume.restrict Ω] f`. -/
theorem ae_nonneg_of_isWeakFracPLaplaceSol [Nontrivial E] {p s : ℝ} (hp : 1 < p) (hs0 : 0 < s)
    {Ω : Set E} (hb : IsBounded Ω) {f u : E → ℝ}
    (hu : IsWeakFracPLaplaceSol p s Ω f u) (hf : 0 ≤ᵐ[volume.restrict Ω] f) :
    0 ≤ᵐ[volume] u :=
  ae_le_of_isWeakFracPLaplaceSol hp hs0 hb
    (isWeakFracPLaplaceSol_zero (zero_lt_one.trans hp) s Ω) hu hf

end ComparisonAndUniqueness

/-! ### 3. Symmetric Truncation Energy Bound and Level-Jump Tail Bound -/

section TruncationAndTail

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem symmTrunc_sub_le_sub (k : ℝ) {a b : ℝ} (hba : b ≤ a) :
    PDE.symmTrunc k a - PDE.symmTrunc k b ≤ a - b := by
  rw [PDE.symmTrunc_def, PDE.symmTrunc_def]
  have h1 : -k ≤ max (-k) (min k b) + (a - b) := by linarith [le_max_left (-k) (min k b)]
  have h2 : min k a ≤ max (-k) (min k b) + (a - b) := by
    rcases le_total k b with hkb | hbk
    · rw [min_eq_left hkb]; linarith [min_le_left k a, le_max_right (-k) k]
    · rw [min_eq_right hbk]; linarith [min_le_right k a, le_max_right (-k) b]
  linarith [max_le h1 h2]

private theorem abs_symmTrunc_sub_le (k a b : ℝ) :
    |PDE.symmTrunc k a - PDE.symmTrunc k b| ≤ |a - b| := by
  wlog hba : b ≤ a generalizing a b
  · simpa only [abs_sub_comm] using this b a (le_of_not_ge hba)
  rw [abs_of_nonneg (sub_nonneg.mpr (PDE.symmTrunc_mono k hba)), abs_of_nonneg (sub_nonneg.mpr hba)]
  exact symmTrunc_sub_le_sub k hba

/-- `W_0^{s,p}(Ω)` is closed under symmetric truncation `PDE.symmTrunc k` (`0 ≤ p`, `0 ≤ k`). -/
theorem memWspZero_symmTrunc {p : ℝ} (hp : 0 ≤ p) {s : ℝ} {Ω : Set E} {k : ℝ} (hk : 0 ≤ k)
    {u : E → ℝ} (hu : MemWspZero p s Ω u) :
    MemWspZero p s Ω (fun x ↦ PDE.symmTrunc k (u x)) := by
  have hup := hu.memWsp_univ.memLp
  have hsm : AEStronglyMeasurable (fun x ↦ PDE.symmTrunc k (u x)) (volume.restrict Set.univ) :=
    (PDE.continuous_symmTrunc k).comp_aestronglyMeasurable hup.aestronglyMeasurable
  have hmemLp : MemLp (fun x ↦ PDE.symmTrunc k (u x)) (ENNReal.ofReal p)
      (volume.restrict Set.univ) :=
    MemLp.mono' hup.norm hsm (Filter.Eventually.of_forall fun x ↦ by
      simpa [PDE.symmTrunc_zero_right hk] using abs_symmTrunc_sub_le k (u x) 0)
  have hgag : gagliardoEnergy p s Set.univ (fun x ↦ PDE.symmTrunc k (u x)) ≤
      gagliardoEnergy p s Set.univ u := by
    simpa using gagliardoEnergy_comp_le_of_lipschitz hp s Set.univ zero_le_one
      (fun a b ↦ by simpa using abs_symmTrunc_sub_le k a b) u
  exact (memWspZero_iff p s Ω _).mpr
    ⟨(memWsp_iff p s Set.univ _).mpr
      ⟨hmemLp, ne_top_of_le_ne_top hu.memWsp_univ.gagliardoEnergy_ne_top hgag⟩,
    hu.ae_eq_zero_compl.mono fun _ hx ↦ by simp [hx, hk]⟩

private theorem rpow_symmTrunc_sub_le_porosityPhi_mul {p : ℝ} (hp : 1 < p) (k a b : ℝ) :
    |PDE.symmTrunc k a - PDE.symmTrunc k b| ^ p ≤
      PDE.porosityPhi (p - 1) (a - b) * (PDE.symmTrunc k a - PDE.symmTrunc k b) := by
  wlog hba : b ≤ a generalizing a b
  · simpa only [abs_sub_comm, show b - a = -(a - b) by ring,
      show PDE.symmTrunc k b - PDE.symmTrunc k a =
        -(PDE.symmTrunc k a - PDE.symmTrunc k b) by ring,
      abs_neg, PDE.porosityPhi_neg, neg_mul_neg] using this b a (le_of_not_ge hba)
  have hT_nn : 0 ≤ PDE.symmTrunc k a - PDE.symmTrunc k b :=
    sub_nonneg.mpr (PDE.symmTrunc_mono k hba)
  rw [abs_of_nonneg hT_nn, PDE.porosityPhi_eq_rpow_of_nonneg (sub_pos.mpr hp) (sub_nonneg.mpr hba)]
  rcases hT_nn.eq_or_lt with heq | hpos
  · rw [← heq, Real.zero_rpow (zero_lt_one.trans hp).ne', mul_zero]
  · calc (PDE.symmTrunc k a - PDE.symmTrunc k b) ^ p
        = (PDE.symmTrunc k a - PDE.symmTrunc k b) ^ (p - 1) *
            (PDE.symmTrunc k a - PDE.symmTrunc k b) := by
          rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
      _ ≤ (a - b) ^ (p - 1) * (PDE.symmTrunc k a - PDE.symmTrunc k b) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hT_nn (symmTrunc_sub_le_sub k hba) (sub_pos.mpr hp).le) hT_nn

/-- **Symmetric Truncation Seminorm Power Bound:**
`[T_k(u)]_{W^{s,p}(E)} ^ p ≤ k * ∫ x in Ω, |f x| ∂volume` (`1 < p`, `0 < k`). -/
theorem gagliardoSeminorm_rpow_symmTrunc_le_of_isWeakFracPLaplaceSol {p s : ℝ} (hp : 1 < p)
    {Ω : Set E} {f u : E → ℝ} (hu : IsWeakFracPLaplaceSol p s Ω f u)
    (hf : IntegrableOn f Ω volume) {k : ℝ} (hk : 0 < k) :
    (gagliardoSeminorm p s Set.univ (fun x ↦ PDE.symmTrunc k (u x))) ^ p ≤
      k * ∫ x in Ω, |f x| ∂volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let v : E → ℝ := fun x ↦ PDE.symmTrunc k (u x)
  have hv : MemWspZero p s Ω v := memWspZero_symmTrunc hp0.le hk.le hu.memWspZero
  have hv_m : AEMeasurable v volume := memWspZero_aemeasurable hv
  have hint_vv := integrable_fracPLaplaceIntegrand hp hv_m hv_m
    hv.memWsp_univ.gagliardoEnergy_ne_top hv.memWsp_univ.gagliardoEnergy_ne_top
  have hint_uv := integrable_fracPLaplaceIntegrand hp (memWspZero_aemeasurable hu.memWspZero) hv_m
    hu.memWspZero.memWsp_univ.gagliardoEnergy_ne_top hv.memWsp_univ.gagliardoEnergy_ne_top
  have hpt : ∀ z : E × E, fracPLaplaceIntegrand p s v v z ≤ fracPLaplaceIntegrand p s u v z := by
    intro z
    rw [fracPLaplaceIntegrand_self_eq_rpow_div hp s v z,
      fracPLaplaceIntegrand_eq_porosityPhi p s u v z]
    exact div_le_div_of_nonneg_right (rpow_symmTrunc_sub_le_porosityPhi_mul hp k (u z.1) (u z.2))
      (Real.rpow_nonneg (norm_nonneg _) _)
  calc (gagliardoSeminorm p s Set.univ v) ^ p
      = ∫ z, fracPLaplaceIntegrand p s v v z ∂(volume.prod volume) :=
        (integral_fracPLaplaceIntegrand_self hp hv_m
          hv.memWsp_univ.gagliardoEnergy_ne_top).symm
    _ ≤ ∫ z, fracPLaplaceIntegrand p s u v z ∂(volume.prod volume) :=
        integral_mono hint_vv hint_uv hpt
    _ = ∫ x in Ω, f x * v x ∂volume := hu.integral_eq hv
    _ ≤ ∫ x in Ω, k * |f x| ∂volume :=
        integral_mono (hu.integrableOn hv) (hf.abs.const_mul k) fun x ↦ by
          calc f x * v x ≤ |v x| * |f x| := (le_abs_self _).trans_eq (by rw [abs_mul, mul_comm])
            _ ≤ k * |f x| := mul_le_mul_of_nonneg_right (PDE.abs_symmTrunc_le hk.le (u x))
                (abs_nonneg _)
    _ = k * ∫ x in Ω, |f x| ∂volume := integral_const_mul k _

/-- **Symmetric Truncation Energy Bound (`ℝ≥0∞` form):**
`gagliardoEnergy p s Set.univ (fun x ↦ PDE.symmTrunc k (u x)) ≤ ENNReal.ofReal (k * ∫_Ω |f|)`. -/
theorem gagliardoEnergy_symmTrunc_le_of_isWeakFracPLaplaceSol {p s : ℝ} (hp : 1 < p)
    {Ω : Set E} {f u : E → ℝ} (hu : IsWeakFracPLaplaceSol p s Ω f u)
    (hf : IntegrableOn f Ω volume) {k : ℝ} (hk : 0 < k) :
    gagliardoEnergy p s Set.univ (fun x ↦ PDE.symmTrunc k (u x)) ≤
      ENNReal.ofReal (k * ∫ x in Ω, |f x| ∂volume) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hv : MemWspZero p s Ω (fun x ↦ PDE.symmTrunc k (u x)) :=
    memWspZero_symmTrunc hp0.le hk.le hu.memWspZero
  have hle := gagliardoSeminorm_rpow_symmTrunc_le_of_isWeakFracPLaplaceSol hp hu hf hk
  rw [gagliardoSeminorm_def, ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp0.ne',
    Real.rpow_one] at hle
  rw [← ENNReal.ofReal_toReal hv.memWsp_univ.gagliardoEnergy_ne_top]
  exact ENNReal.ofReal_le_ofReal hle

/-- The two-point level-jump region
`{(v, w) ∈ ℝ × ℝ | max |v| |w| ≥ h + 1 ∧ min |v| |w| ≤ h}` across `[h, h + 1]`. -/
def levelJumpRegion (h : ℝ) : Set (ℝ × ℝ) :=
  {vw | max |vw.1| |vw.2| ≥ h + 1 ∧ min |vw.1| |vw.2| ≤ h}

/-- Definitional unfolding of `MeasureTheory.levelJumpRegion`. -/
theorem levelJumpRegion_def (h : ℝ) :
    levelJumpRegion h = {vw | max |vw.1| |vw.2| ≥ h + 1 ∧ min |vw.1| |vw.2| ≤ h} := by rfl

/-- Membership characterization for `MeasureTheory.levelJumpRegion`. -/
@[simp, grind =]
theorem mem_levelJumpRegion {h : ℝ} {vw : ℝ × ℝ} :
    vw ∈ levelJumpRegion h ↔ max |vw.1| |vw.2| ≥ h + 1 ∧ min |vw.1| |vw.2| ≤ h := by rfl

private theorem isClosed_levelJumpRegion (h : ℝ) : IsClosed (levelJumpRegion h) :=
  (isClosed_le continuous_const ((continuous_abs.comp continuous_fst).max
    (continuous_abs.comp continuous_snd))).inter
    (isClosed_le ((continuous_abs.comp continuous_fst).min
      (continuous_abs.comp continuous_snd)) continuous_const)

/-- **Level-Jump Tail Bound on `levelJumpRegion h`.**
For `IsWeakFracPLaplaceSol p s Ω f u` (`1 < p`) with `IntegrableOn f Ω volume` and `0 ≤ h`,
testing with `v = fun x ↦ PDE.symmTrunc 1 (u x - PDE.symmTrunc h (u x))` gives integrability and
the bound
`∫ z in {z ∈ nonlocalComplement Ω | (u z.1, u z.2) ∈ levelJumpRegion h}, ... ≤
  ∫ x in {x ∈ Ω | h < |u x|}, |f x|`. -/
theorem integrableOn_and_setIntegral_levelJumpRegion_le {p s : ℝ} (hp : 1 < p) {Ω : Set E}
    {f u : E → ℝ} (hu : IsWeakFracPLaplaceSol p s Ω f u) (hf : IntegrableOn f Ω volume)
    {h : ℝ} (hh : 0 ≤ h) :
    IntegrableOn
        (fun z : E × E ↦ |u z.1 - u z.2| ^ (p - 1) /
          ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + p * s))
        {z ∈ nonlocalComplement Ω | (u z.1, u z.2) ∈ levelJumpRegion h}
        (volume.prod volume) ∧
      ∫ z in {z ∈ nonlocalComplement Ω | (u z.1, u z.2) ∈ levelJumpRegion h},
          |u z.1 - u z.2| ^ (p - 1) /
            ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂(volume.prod volume) ≤
        ∫ x in {x ∈ Ω | h < |u x|}, |f x| ∂volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let v : E → ℝ := fun x ↦ PDE.symmTrunc 1 (u x - PDE.symmTrunc h (u x))
  have hv : MemWspZero p s Ω v :=
    memWspZero_symmTrunc hp0.le zero_le_one
      (hu.memWspZero.sub hp.le (memWspZero_symmTrunc hp0.le hh hu.memWspZero))
  have hu_m := memWspZero_aemeasurable hu.memWspZero
  have hint_uv := integrable_fracPLaplaceIntegrand hp hu_m (memWspZero_aemeasurable hv)
    hu.memWspZero.memWsp_univ.gagliardoEnergy_ne_top hv.memWsp_univ.gagliardoEnergy_ne_top
  let g : ℝ → ℝ := fun t ↦ PDE.symmTrunc 1 (t - PDE.symmTrunc h t)
  have hg_mono : Monotone g := fun b a hba ↦
    PDE.symmTrunc_mono 1 (by linarith [symmTrunc_sub_le_sub h hba])
  have hg_zero : ∀ {t : ℝ}, |t| ≤ h → g t = 0 := fun {_} ht ↦ by simp [g, PDE.symmTrunc_eq_self ht]
  have hg_ge : ∀ {t : ℝ}, h + 1 ≤ t → g t = 1 := fun {t} ht ↦ by
    change PDE.symmTrunc 1 (t - PDE.symmTrunc h t) = 1
    rw [PDE.symmTrunc_of_le hh (by linarith), PDE.symmTrunc_of_le zero_le_one (by linarith)]
  have hg_le : ∀ {t : ℝ}, t ≤ -(h + 1) → g t = -1 := fun {t} ht ↦ by
    change PDE.symmTrunc 1 (t - PDE.symmTrunc h t) = -1
    rw [PDE.symmTrunc_of_le_neg hh (by linarith), PDE.symmTrunc_of_le_neg zero_le_one (by linarith)]
  have hpt_nn : ∀ z : E × E, 0 ≤ fracPLaplaceIntegrand p s u v z := fun z ↦ by
    rw [fracPLaplaceIntegrand_eq_porosityPhi]
    refine div_nonneg ?_ (Real.rpow_nonneg (norm_nonneg _) _)
    rcases le_total (u z.2) (u z.1) with hle | hge
    · exact mul_nonneg (PDE.porosityPhi_nonneg_iff.mpr (sub_nonneg.mpr hle))
        (sub_nonneg.mpr (hg_mono hle))
    · exact mul_nonneg_of_nonpos_of_nonpos (PDE.porosityPhi_nonpos_iff.mpr (sub_nonpos.mpr hge))
        (sub_nonpos.mpr (hg_mono hge))
  have hjump_eq : ∀ a b : ℝ, (a, b) ∈ levelJumpRegion h →
      PDE.porosityPhi (p - 1) (a - b) * (g a - g b) = |a - b| ^ (p - 1) := by
    intro a b hab
    wlog hba_abs : |b| ≤ |a| generalizing a b
    · have hswap : (b, a) ∈ levelJumpRegion h := by
        rw [mem_levelJumpRegion] at hab ⊢; simpa [max_comm, min_comm] using hab
      simpa only [abs_sub_comm, show b - a = -(a - b) by ring,
        show g b - g a = -(g a - g b) by ring, abs_neg, PDE.porosityPhi_neg, neg_mul_neg] using
        this b a hswap (le_of_not_ge hba_abs)
    rw [mem_levelJumpRegion, max_eq_left hba_abs, min_eq_right hba_abs] at hab
    rw [hg_zero hab.2, sub_zero]
    rcases le_or_gt 0 a with ha0 | ha0
    · have ha1 : h + 1 ≤ a := by rw [abs_of_nonneg ha0] at hab; exact hab.1
      have hab_pos : 0 < a - b := by linarith [le_abs_self b, hab.2]
      rw [hg_ge ha1, mul_one, PDE.porosityPhi_eq_rpow_of_pos hab_pos, abs_of_pos hab_pos]
    · have ha1 : a ≤ -(h + 1) := by rw [abs_of_neg ha0] at hab; linarith [hab.1]
      have hab_neg : a - b < 0 := by linarith [neg_abs_le b, hab.2]
      rw [hg_le ha1, mul_neg_one,
        PDE.porosityPhi_eq_neg_rpow_of_nonpos (sub_pos.mpr hp) hab_neg.le, neg_neg,
        abs_of_neg hab_neg]
  let K : E × E → ℝ := fun z ↦
    |u z.1 - u z.2| ^ (p - 1) / ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + p * s)
  let L : Set (E × E) := {z : E × E | (u z.1, u z.2) ∈ levelJumpRegion h}
  let R : Set (E × E) := {z ∈ nonlocalComplement Ω | (u z.1, u z.2) ∈ levelJumpRegion h}
  have hRL : R ⊆ L := fun _ hz ↦ hz.2
  have hL_null : NullMeasurableSet L (volume.prod volume) :=
    ((hu_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      (hu_m.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).nullMeasurableSet_preimage
      (isClosed_levelJumpRegion h).measurableSet
  have hKL_ae : K =ᵐ[(volume.prod volume).restrict L] fracPLaplaceIntegrand p s u v :=
    (ae_restrict_mem₀ hL_null).mono fun z hz ↦ by
      dsimp only [K]; rw [fracPLaplaceIntegrand_eq_porosityPhi, ← hjump_eq (u z.1) (u z.2) hz]
  have hint_KL : IntegrableOn K L (volume.prod volume) := hint_uv.integrableOn.congr hKL_ae.symm
  refine ⟨hint_KL.mono_set hRL, ?_⟩
  have hK_nn : ∀ z : E × E, 0 ≤ K z := fun _ ↦
    div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hLHS : ∫ z in R, K z ∂(volume.prod volume) ≤ ∫ x in Ω, f x * v x ∂volume :=
    calc ∫ z in R, K z ∂(volume.prod volume)
        ≤ ∫ z in L, K z ∂(volume.prod volume) :=
          setIntegral_mono_set hint_KL (Filter.Eventually.of_forall hK_nn) hRL.eventuallySubset
      _ = ∫ z in L, fracPLaplaceIntegrand p s u v z ∂(volume.prod volume) :=
          integral_congr_ae hKL_ae
      _ ≤ ∫ z, fracPLaplaceIntegrand p s u v z ∂(volume.prod volume) :=
          setIntegral_le_integral hint_uv (Filter.Eventually.of_forall hpt_nn)
      _ = ∫ x in Ω, f x * v x ∂volume := hu.integral_eq hv
  let A : Set E := {x : E | h < |u x|}
  have hA_null : NullMeasurableSet A (volume.restrict Ω) :=
    hu_m.restrict.norm.nullMeasurableSet_preimage isOpen_Ioi.measurableSet
  have hA_eq : ∫ x in Ω, f x * v x ∂volume = ∫ x in A, f x * v x ∂(volume.restrict Ω) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [v, g, hg_zero (not_lt.mp hx)]).symm
  have hA_le : ∫ x in A, f x * v x ∂(volume.restrict Ω) ≤ ∫ x in A, |f x| ∂(volume.restrict Ω) :=
    integral_mono (hu.integrableOn hv).integrableOn hf.abs.integrableOn fun x ↦ by
      calc f x * v x ≤ |f x| * |v x| := (le_abs_self _).trans_eq (abs_mul _ _)
        _ ≤ |f x| * 1 := mul_le_mul_of_nonneg_left (PDE.abs_symmTrunc_le zero_le_one _)
            (abs_nonneg _)
        _ = |f x| := mul_one _
  have hA_res : (volume.restrict Ω).restrict A = volume.restrict {x ∈ Ω | h < |u x|} := by
    rw [Measure.restrict_restrict₀ hA_null]; congr 1; ext x; exact and_comm
  exact hLHS.trans (hA_eq.trans_le (hA_le.trans_eq (by rw [hA_res])))

end TruncationAndTail

/-! ### 4. Variational Subgradient Lower Bound and Unit-Ball Witness -/

section SubgradientAndWitness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Variational Subgradient Lower Bound:** any weak solution `u` minimizes
`(1 / p) * [φ]_{W^{s,p}(E)} ^ p - ∫_Ω f φ` over all `φ ∈ W_0^{s,p}(Ω)` (`1 < p`). -/
theorem subgradient_le_of_isWeakFracPLaplaceSol {p s : ℝ} (hp : 1 < p) {Ω : Set E}
    {f u φ : E → ℝ} (hu : IsWeakFracPLaplaceSol p s Ω f u) (hφ : MemWspZero p s Ω φ) :
    (1 / p) * (gagliardoSeminorm p s Set.univ u) ^ p - ∫ x in Ω, f x * u x ∂volume ≤
      (1 / p) * (gagliardoSeminorm p s Set.univ φ) ^ p - ∫ x in Ω, f x * φ x ∂volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hdiff : MemWspZero p s Ω (φ - u) := hφ.sub hp.le hu.memWspZero
  have hint_self : ∀ {w : E → ℝ}, MemWspZero p s Ω w →
      Integrable (fun z ↦ (1 / p) * |fracPDiffQuot p s w z| ^ p) (volume.prod volume) ∧
        ∫ z, (1 / p) * |fracPDiffQuot p s w z| ^ p ∂(volume.prod volume) =
          (1 / p) * (gagliardoSeminorm p s Set.univ w) ^ p := fun {w} hw ↦ by
    have hw_m := memWspZero_aemeasurable hw
    have hDw := (memLp_fracPDiffQuot_iff hp0 s hw_m).mpr hw.memWsp_univ.gagliardoEnergy_ne_top
    have hi := hDw.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at hi
    refine ⟨by simpa [Real.norm_eq_abs] using hi.const_mul (1 / p), ?_⟩
    rw [integral_const_mul,
      ← integral_fracPLaplaceIntegrand_self hp hw_m hw.memWsp_univ.gagliardoEnergy_ne_top]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦
      (fracPLaplaceIntegrand_self_eq_abs_fracPDiffQuot_rpow hp s w z).symm)
  have hint_pair := integrable_fracPLaplaceIntegrand hp
    (memWspZero_aemeasurable hu.memWspZero) (memWspZero_aemeasurable hdiff)
    hu.memWspZero.memWsp_univ.gagliardoEnergy_ne_top hdiff.memWsp_univ.gagliardoEnergy_ne_top
  have hpt : ∀ z : E × E,
      ((fun z ↦ (1 / p) * |fracPDiffQuot p s u z| ^ p) + fracPLaplaceIntegrand p s u (φ - u)) z ≤
        (1 / p) * |fracPDiffQuot p s φ z| ^ p :=
    fracPDiffQuot_rpow_div_add_fracPLaplaceIntegrand_sub_le hp s u φ
  have hint_le := integral_mono ((hint_self hu.memWspZero).1.add hint_pair) (hint_self hφ).1 hpt
  have hadd_eq : ∫ z,
      ((fun z ↦ (1 / p) * |fracPDiffQuot p s u z| ^ p) + fracPLaplaceIntegrand p s u (φ - u)) z
      ∂(volume.prod volume) =
      (∫ z, (1 / p) * |fracPDiffQuot p s u z| ^ p ∂(volume.prod volume)) +
        ∫ z, fracPLaplaceIntegrand p s u (φ - u) z ∂(volume.prod volume) :=
    integral_add (hint_self hu.memWspZero).1 hint_pair
  rw [hadd_eq, (hint_self hu.memWspZero).2, (hint_self hφ).2, hu.integral_eq hdiff] at hint_le
  have hlin : ∫ x in Ω, f x * (φ - u) x ∂volume =
      (∫ x in Ω, f x * φ x ∂volume) - ∫ x in Ω, f x * u x ∂volume := by
    rw [show (fun x ↦ f x * (φ - u) x) = fun x ↦ f x * φ x - f x * u x by ext x; simp [mul_sub],
      integral_sub (hu.integrableOn hφ) (hu.integrableOn hu.memWspZero)]
  linarith

/-- **Non-Triviality Witness on the Unit Ball (`f = 1`):** on `Metric.ball (0 : E) 1`
(`[Nontrivial E]`, `1 < p`, `0 < s < 1`), no weak solution `u` of `(-Δ)_p^s u = 1` vanishes
`volume.restrict (Metric.ball (0 : E) 1)`-almost everywhere. -/
theorem not_ae_eq_zero_of_isWeakFracPLaplaceSol_const_one_ball [Nontrivial E] {p s : ℝ}
    (hp : 1 < p) (hs0 : 0 < s) (hs1 : s < 1) {u : E → ℝ}
    (hu : IsWeakFracPLaplaceSol p s (ball (0 : E) 1) (fun _ ↦ 1) u) :
    ¬ (u =ᵐ[volume.restrict (ball (0 : E) 1)] 0) := by
  intro h0
  have hu_all : u =ᵐ[volume] 0 := by
    filter_upwards [ae_imp_of_ae_restrict h0,
      ae_imp_of_ae_restrict hu.memWspZero.ae_eq_zero_compl] with x h1 h2
    by_cases hx : x ∈ ball (0 : E) 1
    · exact h1 hx
    · exact h2 hx
  have hsol0 : IsWeakFracPLaplaceSol p s (ball (0 : E) 1) (fun _ ↦ 1) 0 :=
    hu.congr_ae EventuallyEq.rfl hu_all
  let B : Opens E := ⟨ball (0 : E) 1, isOpen_ball⟩
  let bump : ContDiffBump (0 : E) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ_test : 𝓓(B, ℝ) := ⟨bump, bump.contDiff, bump.hasCompactSupport, by
    rw [bump.tsupport_eq]; exact closedBall_subset_ball (show (1 / 2 : ℝ) < 1 by norm_num)⟩
  have hFact_p : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le⟩
  let w : W1p0 (volume : Measure E) B (ENNReal.ofReal p) :=
    ⟨W1p.ofTestFunctionₗ volume B (ENNReal.ofReal p) φ_test,
      W1p.ofTestFunctionₗ_mem_w1p0Submodule φ_test⟩
  have hw_mem := W1p0.memWspZero_indicator ENNReal.ofReal_ne_top hs0 hs1 w
  rw [ENNReal.toReal_ofReal (zero_lt_one.trans hp).le] at hw_mem
  have hae_bump : (ball (0 : E) 1).indicator
      (W1p.value (w : W1p (volume : Measure E) B (ENNReal.ofReal p))) =ᵐ[volume] bump :=
    ((ae_eq_restrict_iff_indicator_ae_eq isOpen_ball.measurableSet).mp
      (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := B) (p := ENNReal.ofReal p)
        φ_test)).trans (Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ ball (0 : E) 1
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx]
        exact (image_eq_zero_of_notMem_tsupport fun hxt ↦ hx (φ_test.tsupport_subset hxt)).symm)
  have hbump_wsp0 : MemWspZero p s (ball (0 : E) 1) bump := memWspZero_congr_ae hw_mem hae_bump
  have heq := hsol0.setIntegral_eq hbump_wsp0
  have hLHS : ∫ z in nonlocalComplement (ball (0 : E) 1),
      fracPLaplaceIntegrand p s 0 bump z ∂(volume.prod volume) = 0 := by simp
  have hint_b : IntegrableOn (bump : E → ℝ) (ball (0 : E) 1) volume := by
    simpa using hsol0.integrableOn hbump_wsp0
  have hsub : ball (0 : E) (1 / 4) ⊆ ball (0 : E) 1 := ball_subset_ball (by norm_num)
  have h14 : (volume : Measure E).real (ball (0 : E) (1 / 4)) ≤
      ∫ x in ball (0 : E) (1 / 4), (bump : E → ℝ) x ∂volume := by
    rw [← show ∫ _ in ball (0 : E) (1 / 4), (1 : ℝ) ∂volume =
      (volume : Measure E).real (ball (0 : E) (1 / 4)) by simp]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
      (hint_b.mono_set hsub) isOpen_ball.measurableSet
      fun x hx ↦ (bump.one_of_mem_closedBall (ball_subset_closedBall hx)).ge
  have hle_b : ∫ x in ball (0 : E) (1 / 4), (bump : E → ℝ) x ∂volume ≤
      ∫ x in ball (0 : E) 1, (1 : ℝ) * bump x ∂volume := by
    simpa using setIntegral_mono_set hint_b (Filter.Eventually.of_forall fun _ ↦ bump.nonneg)
      hsub.eventuallySubset
  have hpos_vol : 0 < (volume : Measure E).real (ball (0 : E) (1 / 4)) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume (0 : E) (by norm_num)).ne'
      measure_ball_lt_top.ne
  linarith

/-- **Combined Existence and Non-Vanishing Witness on `Metric.ball (0 : E) 1` (`f = 1`).** -/
theorem exists_not_ae_eq_zero_isWeakFracPLaplaceSol_ball [Nontrivial E] {p s : ℝ}
    (hp : 1 < p) (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ u : E → ℝ, Measurable u ∧ (∀ x ∈ (ball (0 : E) 1)ᶜ, u x = 0) ∧
      IsWeakFracPLaplaceSol p s (ball (0 : E) 1) (fun _ ↦ 1) u ∧
      ¬ (u =ᵐ[volume.restrict (ball (0 : E) 1)] 0) := by
  have hFin_B : IsFiniteMeasure (volume.restrict (ball (0 : E) 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨u, hu_m, hu_c, hu_sol⟩ := exists_isWeakFracPLaplaceSol hp hs0
    (isOpen_ball (x := (0 : E)) (ε := 1)).measurableSet isBounded_ball (memLp_const (1 : ℝ))
  exact ⟨u, hu_m, hu_c, hu_sol,
    not_ae_eq_zero_of_isWeakFracPLaplaceSol_const_one_ball hp hs0 hs1 hu_sol⟩

end SubgradientAndWitness

end MeasureTheory
