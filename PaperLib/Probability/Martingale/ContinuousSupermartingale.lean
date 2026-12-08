module

public import Mathlib.Probability.Martingale.Upcrossing
public import Mathlib.Probability.Process.LocalProperty

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Martingale.OptionalStopping
import TauCeti.Probability.Martingale.Local.Nonnegative

/-!
# Continuous-Time Nonnegative Supermartingale Convergence and Jump Finiteness

This module develops continuous-time (`ℝ≥0`-indexed) nonnegative supermartingale theory on raw
filtrations (requiring neither completeness nor right-continuity of the filtration):

1. **Local martingale minus nondecreasing drift bridge**: given adapted nonnegative `V`, adapted
   a.s. monotone `D` starting at `0`, and a local martingale `M` with `V + D = M` simultaneously
   in time a.s. and `V 0 ∈ L¹(P)`, we show that `M` (when adapted) and `V` are supermartingales,
   `D t` is integrable with `∫ D t ∂P ≤ ∫ V 0 ∂P`, `∫⁻ ⨆ t, ENNReal.ofReal (D t) ∂P ≤
   ENNReal.ofReal (∫ V 0 ∂P)`, and `D` has almost surely bounded trajectories.
2. **Dyadic upcrossings, Ville bounds, and continuous-time supermartingale convergence**: we
   prove subsequence monotonicity of `upcrossings`, dyadic upcrossing finiteness, dyadic and
   right-continuous Ville maximal inequalities giving a.s. path boundedness, and almost-sure
   convergence `MeasureTheory.Supermartingale.ae_exists_tendsto_atTop_of_nonneg_of_rightContinuous`
   together with the combined local-martingale-minus-drift corollary.
3. **Deterministic and stochastic jump finiteness**: every convergent path `f : ℝ≥0 → ℝ` admits
   only finitely many locally finite lower jumps of size `≥ c > 0`, forcing global boundedness of
   any monotone right-continuous counting function `N : ℝ≥0 → ℕ` whose jumps trigger lower jumps
   of `f`.
4. **Non-vacuity and sharpness witnesses**: `[Nontrivial]` witnesses on `Bool` and
   `ℝ` (`volume.restrict (Set.Icc 0 1)`) showing non-vacuity and sharpness of right-continuity,
   convergence, `0 < c`, and right-continuity of `N`.

## Main declarations

* `MeasureTheory.StronglyAdapted.supermartingale_of_locally_martingale_eq_add_mono`,
  `MeasureTheory.Supermartingale.supermartingale_of_ae_eq_add_mono`,
  `MeasureTheory.Supermartingale.integrable_and_integral_le_of_ae_eq_add_mono`,
  `MeasureTheory.Supermartingale.lintegral_iSup_ofReal_le_of_ae_eq_add_mono`,
  `MeasureTheory.Supermartingale.ae_bddAbove_range_of_ae_eq_add_mono`,
  `MeasureTheory.supermartingale_of_locally_martingale_sub_mono`,
  `MeasureTheory.integrable_and_integral_le_of_locally_martingale_sub_mono`,
  `MeasureTheory.lintegral_iSup_ofReal_le_of_locally_martingale_sub_mono`,
  `MeasureTheory.ae_bddAbove_range_of_locally_martingale_sub_mono`.
* `MeasureTheory.dyadicTime`, `MeasureTheory.upcrossingsBefore_comp_strictMono_le`,
  `MeasureTheory.upcrossings_comp_strictMono_le`,
  `MeasureTheory.Supermartingale.mul_lintegral_iSup_upcrossings_dyadic_le`,
  `MeasureTheory.Supermartingale.ae_iSup_upcrossings_dyadic_lt_top`,
  `MeasureTheory.Supermartingale.mul_measure_exists_dyadic_ge_le`,
  `MeasureTheory.Supermartingale.mul_measure_exists_gt_le_of_rightContinuous`,
  `MeasureTheory.Supermartingale.ae_bddAbove_dyadic_of_nonneg`,
  `MeasureTheory.Supermartingale.ae_bddAbove_of_nonneg_of_rightContinuous`,
  `MeasureTheory.Supermartingale.ae_exists_tendsto_atTop_of_nonneg_of_rightContinuous`,
  `MeasureTheory.ae_exists_tendsto_atTop_of_locally_martingale_sub_mono`.
* `MeasureTheory.finite_of_tendsto_atTop_of_lower_jump`,
  `MeasureTheory.continuousWithinAt_Ici_nat_iff`,
  `MeasureTheory.finite_jumpTimes_inter_Iic_of_monotone`,
  `MeasureTheory.exists_bdd_of_tendsto_atTop_of_jump_lower_bound`,
  `MeasureTheory.Supermartingale.ae_exists_bdd_of_jump_lower_bound`.
* `MeasureTheory.exists_nontrivial_continuousSupermartingale_localMartingale_drift`,
  `MeasureTheory.exists_nontrivial_nonneg_supermartingale_not_tendsto_atTop`,
  `MeasureTheory.exists_infinite_lower_jump_not_tendsto_atTop`,
  `MeasureTheory.exists_infinite_lower_jump_zero_threshold`,
  `MeasureTheory.exists_unbounded_monotone_nat_not_rightContinuous`.
-/

public section

noncomputable section

open Filter ProbabilityTheory Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory Topology

namespace MeasureTheory

/-! ### Local martingale minus nondecreasing drift bridge -/

section LocalMartingaleDriftBridge

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

private lemma ae_nonneg_of_monotone_zero {D : ℝ≥0 → Ω → ℝ}
    (hD : ∀ᵐ ω ∂P, Monotone (D · ω) ∧ D 0 ω = 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ D t ω := by
  filter_upwards [hD] with ω ⟨hmono, h0⟩ t
  rw [← h0]
  exact hmono bot_le

private lemma ae_nonneg_add_of_nonneg_of_mono {V M D : ℝ≥0 → Ω → ℝ}
    (hV0 : ∀ᵐ ω ∂P, ∀ t, 0 ≤ V t ω)
    (hD_mono : ∀ᵐ ω ∂P, Monotone (D · ω) ∧ D 0 ω = 0)
    (hsum : ∀ᵐ ω ∂P, ∀ t, V t ω + D t ω = M t ω) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ M t ω := by
  filter_upwards [hV0, ae_nonneg_of_monotone_zero hD_mono, hsum] with ω hVω hDω hsumω t
  rw [← hsumω t]
  exact add_nonneg (hVω t) (hDω t)

private lemma ae_eq_zero_of_add_mono {V M D : ℝ≥0 → Ω → ℝ}
    (hD_mono : ∀ᵐ ω ∂P, Monotone (D · ω) ∧ D 0 ω = 0)
    (hsum : ∀ᵐ ω ∂P, ∀ t, V t ω + D t ω = M t ω) :
    V 0 =ᵐ[P] M 0 := by
  filter_upwards [hD_mono, hsum] with ω ⟨_, h0⟩ hsumω
  have h := hsumω 0
  rw [h0, add_zero] at h
  exact h

private lemma iSup_ofReal_ae_eq_nat {D : ℝ≥0 → Ω → ℝ}
    (hD_mono : ∀ᵐ ω ∂P, Monotone (D · ω) ∧ D 0 ω = 0) :
    (fun ω ↦ ⨆ t : ℝ≥0, ENNReal.ofReal (D t ω)) =ᵐ[P]
      fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (D (n : ℝ≥0) ω) := by
  filter_upwards [hD_mono] with ω ⟨hmono, _⟩
  refine le_antisymm (iSup_le fun t ↦ ?_)
    (iSup_le fun n ↦ le_iSup (fun u : ℝ≥0 ↦ ENNReal.ofReal (D u ω)) (n : ℝ≥0))
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact (ENNReal.ofReal_le_ofReal (hmono hn)).trans
    (le_iSup (fun m : ℕ ↦ ENNReal.ofReal (D (m : ℝ≥0) ω)) n)

/-- A strongly adapted local martingale `M` that decomposes almost surely as `V + D` with
simultaneously nonnegative `V`, monotone `D` starting at `0`, and `V 0 ∈ L¹(P)` is a
supermartingale. -/
theorem StronglyAdapted.supermartingale_of_locally_martingale_eq_add_mono
    [SigmaFiniteFiltration P ℱ] {V M D : ℝ≥0 → Ω → ℝ}
    (hM_adp : StronglyAdapted ℱ M)
    (hV0 : ∀ᵐ ω ∂P, ∀ t, 0 ≤ V t ω)
    (hD_mono : ∀ᵐ ω ∂P, Monotone (D · ω) ∧ D 0 ω = 0)
    (hsum : ∀ᵐ ω ∂P, ∀ t, V t ω + D t ω = M t ω)
    (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P)
    (hV_int0 : Integrable (V 0) P) :
    Supermartingale M ℱ P :=
  hM_adp.supermartingale_of_locally_martingale_of_nonneg hM
    (ae_nonneg_add_of_nonneg_of_mono hV0 hD_mono hsum)
    (hV_int0.congr (ae_eq_zero_of_add_mono hD_mono hsum))

private lemma integrable_of_ae_eq_nonneg_localMartingale [SigmaFiniteFiltration P ℱ]
    {N M : ℝ≥0 → Ω → ℝ} (hadp : StronglyAdapted ℱ N)
    (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P)
    (heq : ∀ᵐ ω ∂P, ∀ t, N t ω = M t ω)
    (hpos : ∀ᵐ ω ∂P, ∀ t, 0 ≤ N t ω) (h0 : Integrable (N 0) P) (t : ℝ≥0) :
    Integrable (N t) P := by
  have hMpos : ∀ᵐ ω ∂P, ∀ u, 0 ≤ M u ω := by
    filter_upwards [heq, hpos] with ω hω hposω u
    rw [← hω u]
    exact hposω u
  have hM0 : Integrable (M 0) P := h0.congr (heq.mono fun ω hω ↦ hω 0)
  let Y := fun n ↦ stoppedProcess
    (fun u ↦ {ω | (⊥ : WithTop ℝ≥0) < hM.localSeq n ω}.indicator (M u)) (hM.localSeq n)
  have hY : ∀ n, Martingale (Y n) ℱ P := hM.stoppedProcess_localSeq
  have hYpos : ∀ n u, 0 ≤ᵐ[P] Y n u := fun n u ↦
    ae_nonneg_stoppedProcess_indicator hMpos (hM.localSeq n) u
  have hbound : ∀ n, eLpNorm (Y n t) 1 P ≤ ENNReal.ofReal (∫ ω, M 0 ω ∂P) := fun n ↦ by
    rw [eLpNorm_one_eq_lintegral_eNorm ((hY n).integrable t).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm ((hY n).integrable t)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∫ ω, ‖Y n t ω‖ ∂P
        = ∫ ω, Y n t ω ∂P := integral_congr_ae <| by
          filter_upwards [hYpos n t] with ω hω using Real.norm_of_nonneg hω
      _ = ∫ ω, Y n 0 ω ∂P := by
          rw [← integral_condExp (ℱ.le 0)]
          exact integral_congr_ae ((hY n).condExp_ae_eq bot_le)
      _ ≤ ∫ ω, M 0 ω ∂P := by
          refine integral_mono_ae ((hY n).integrable 0) hM0 ?_
          filter_upwards [hMpos] with ω hω
          have hbot : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ hM.localSeq n ω := by simp
          dsimp only [Y]
          rw [stoppedProcess_eq_of_le hbot]
          exact Set.indicator_le_self' (fun _ _ ↦ hω 0) ω
  have hYlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n t ω) atTop (𝓝 (N t ω)) := by
    filter_upwards [hM.ae_tendsto_stoppedProcess_localSeq t, heq] with ω hω heqω
    rwa [heqω t]
  have hnorm := Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hbound)
    (fun n ↦ ((hY n).integrable t).aestronglyMeasurable)
    ((hadp t).mono (ℱ.le t)).aestronglyMeasurable hYlim
  exact memLp_one_iff_integrable.mp (hnorm.trans_lt ENNReal.ofReal_lt_top)

private lemma supermartingale_of_ae_eq_locally_martingale_of_nonneg [SigmaFiniteFiltration P ℱ]
    {N M : ℝ≥0 → Ω → ℝ} (hadp : StronglyAdapted ℱ N)
    (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P)
    (heq : ∀ᵐ ω ∂P, ∀ t, N t ω = M t ω)
    (hpos : ∀ᵐ ω ∂P, ∀ t, 0 ≤ N t ω) (h0 : Integrable (N 0) P) :
    Supermartingale N ℱ P := by
  have hint := integrable_of_ae_eq_nonneg_localMartingale hadp hM heq hpos h0
  have hMpos : ∀ᵐ ω ∂P, ∀ u, 0 ≤ M u ω := by
    filter_upwards [heq, hpos] with ω hω hposω u
    rw [← hω u]
    exact hposω u
  refine ⟨hadp, ?_, hint⟩
  intro s t hst
  let Y := fun n ↦ stoppedProcess
    (fun u ↦ {ω | (⊥ : WithTop ℝ≥0) < hM.localSeq n ω}.indicator (M u)) (hM.localSeq n)
  have hY : ∀ n, Martingale (Y n) ℱ P := hM.stoppedProcess_localSeq
  let f := fun n ω ↦ min (Y n t ω) (N t ω)
  have hfint : ∀ n, Integrable (f n) P := fun n ↦ ((hY n).integrable t).inf (hint t)
  have hfbound : ∀ n, ∀ᵐ ω ∂P, ‖f n ω‖ ≤ N t ω := fun n ↦ by
    filter_upwards [ae_nonneg_stoppedProcess_indicator hMpos (hM.localSeq n) t, hpos] with ω hn hω
    rw [Real.norm_of_nonneg (le_min hn (hω t))]
    exact min_le_right _ _
  have hflim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (N t ω)) := by
    filter_upwards [hM.ae_tendsto_stoppedProcess_localSeq t, heq] with ω hω heqω
    rw [← heqω t] at hω
    simpa only [min_self] using hω.min (tendsto_const_nhds (x := N t ω))
  have hL1 := tendsto_condExpL1_of_dominated_convergence (ℱ.le s) (N t)
    (fun n ↦ (hfint n).aestronglyMeasurable) (hint t) hfbound hflim
  obtain ⟨ns, hns, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hL1).exists_seq_tendsto_ae
  have hle : ∀ n, P[f n | ℱ s] ≤ᵐ[P] Y n s := fun n ↦
    (condExp_mono (hfint n) ((hY n).integrable t)
      (Eventually.of_forall fun ω ↦ min_le_left _ _)).trans_eq ((hY n).condExp_ae_eq hst)
  filter_upwards [hlim, ae_all_iff.mpr hle,
    ae_all_iff.mpr (fun n ↦ condExp_ae_eq_condExpL1 (ℱ.le s) (f n)),
    condExp_ae_eq_condExpL1 (ℱ.le s) (N t), hM.ae_tendsto_stoppedProcess_localSeq s, heq]
    with ω hω hleω heq_n hteq hs heqω
  rw [hteq]
  rw [← heqω s] at hs
  exact le_of_tendsto_of_tendsto hω (hs.comp hns.tendsto_atTop)
    (Eventually.of_forall fun n ↦ (heq_n (ns n)).ge.trans (hleω (ns n)))

private lemma integrable_left_right_of_supermartingale_eq_add_mono {V M D : ℝ≥0 → Ω → ℝ}
    (hM : Supermartingale M ℱ P) (hV : StronglyAdapted ℱ V) (hD : StronglyAdapted ℱ D)
    (hV0 : ∀ᵐ ω ∂P, ∀ t, 0 ≤ V t ω)
    (hD_mono : ∀ᵐ ω ∂P, Monotone (D · ω) ∧ D 0 ω = 0)
    (hsum : ∀ᵐ ω ∂P, ∀ t, V t ω + D t ω = M t ω) (t : ℝ≥0) :
    Integrable (V t) P ∧ Integrable (D t) P := by
  have hD0 := ae_nonneg_of_monotone_zero hD_mono
  refine ⟨(hM.integrable t).mono' ((hV t).mono (ℱ.le t)).aestronglyMeasurable ?_,
    (hM.integrable t).mono' ((hD t).mono (ℱ.le t)).aestronglyMeasurable ?_⟩
  · filter_upwards [hV0, hD0, hsum] with ω hVω hDω hsumω
    rw [Real.norm_of_nonneg (hVω t), ← hsumω t]
    linarith [hDω t]
  · filter_upwards [hV0, hD0, hsum] with ω hVω hDω hsumω
    rw [Real.norm_of_nonneg (hDω t), ← hsumω t]
    linarith [hVω t]

/-- Subtracting an adapted nondecreasing drift `D` (with `D 0 = 0`) from a supermartingale `M`
yields a supermartingale `V`, provided `V ≥ 0` and `V + D = M` simultaneously in time a.s. -/
theorem Supermartingale.supermartingale_of_ae_eq_add_mono [SigmaFiniteFiltration P ℱ]
    {V M D : ℝ≥0 → Ω → ℝ} (hM : Supermartingale M ℱ P)
    (hV : StronglyAdapted ℱ V) (hD : StronglyAdapted ℱ D)
    (hV0 : ∀ᵐ ω ∂P, ∀ t, 0 ≤ V t ω)
    (hD_mono : ∀ᵐ ω ∂P, Monotone (D · ω) ∧ D 0 ω = 0)
    (hsum : ∀ᵐ ω ∂P, ∀ t, V t ω + D t ω = M t ω) :
    Supermartingale V ℱ P := by
  have hint := integrable_left_right_of_supermartingale_eq_add_mono hM hV hD hV0 hD_mono hsum
  refine ⟨hV, fun s t hst ↦ ?_, fun t ↦ (hint t).1⟩
  have hVt : V t =ᵐ[P] M t - D t := by
    filter_upwards [hsum] with ω hω
    simp only [Pi.sub_apply]
    linarith [hω t]
  have hcond_Dle : D s ≤ᵐ[P] P[D t | ℱ s] := by
    rw [← condExp_of_stronglyMeasurable (ℱ.le s) (hD s) (hint s).2]
    exact condExp_mono (hint s).2 (hint t).2 (hD_mono.mono fun ω ⟨hm, _⟩ ↦ hm hst)
  filter_upwards [condExp_congr_ae hVt, condExp_sub (hM.integrable t) (hint t).2 (ℱ s),
    hM.condExp_ae_le hst, hcond_Dle, hsum] with ω h1 h2 hMle hDle hsumω
  simp only [Pi.sub_apply] at h2
  linarith [hsumω s]

/-- Under a supermartingale decomposition `V + D = M` with `V ≥ 0` and monotone `D` starting at `0`,
every `D t` is integrable and satisfies `∫ ω, D t ω ∂P ≤ ∫ ω, V 0 ω ∂P`. -/
theorem Supermartingale.integrable_and_integral_le_of_ae_eq_add_mono [SigmaFiniteFiltration P ℱ]
    {V M D : ℝ≥0 → Ω → ℝ} (hM : Supermartingale M ℱ P)
    (hV : StronglyAdapted ℱ V) (hD : StronglyAdapted ℱ D)
    (hV0 : ∀ᵐ ω ∂P, ∀ t, 0 ≤ V t ω)
    (hD_mono : ∀ᵐ ω ∂P, Monotone (D · ω) ∧ D 0 ω = 0)
    (hsum : ∀ᵐ ω ∂P, ∀ t, V t ω + D t ω = M t ω) (t : ℝ≥0) :
    Integrable (D t) P ∧ ∫ ω, D t ω ∂P ≤ ∫ ω, V 0 ω ∂P := by
  have hDint : Integrable (D t) P :=
    (integrable_left_right_of_supermartingale_eq_add_mono hM hV hD hV0 hD_mono hsum t).2
  refine ⟨hDint, ?_⟩
  have hDM : D t ≤ᵐ[P] M t := by
    filter_upwards [hV0, hsum] with ω hVω hsumω
    linarith [hVω t, hsumω t]
  have hsup : ∫ ω, M t ω ∂P ≤ ∫ ω, M 0 ω ∂P := by
    simpa only [Measure.restrict_univ] using hM.setIntegral_le (i := 0) (j := t) bot_le
      MeasurableSet.univ
  calc ∫ ω, D t ω ∂P
      ≤ ∫ ω, M t ω ∂P := integral_mono_ae hDint (hM.integrable t) hDM
    _ ≤ ∫ ω, M 0 ω ∂P := hsup
    _ = ∫ ω, V 0 ω ∂P := integral_congr_ae (ae_eq_zero_of_add_mono hD_mono hsum).symm

/-- Monotone-convergence Lebesgue integral bound on the terminal drift `⨆ t, ENNReal.ofReal (D t)`
in a supermartingale decomposition `V + D = M` with `V ≥ 0` and monotone `D` starting at `0`. -/
theorem Supermartingale.lintegral_iSup_ofReal_le_of_ae_eq_add_mono [SigmaFiniteFiltration P ℱ]
    {V M D : ℝ≥0 → Ω → ℝ} (hM : Supermartingale M ℱ P)
    (hV : StronglyAdapted ℱ V) (hD : StronglyAdapted ℱ D)
    (hV0 : ∀ᵐ ω ∂P, ∀ t, 0 ≤ V t ω)
    (hD_mono : ∀ᵐ ω ∂P, Monotone (D · ω) ∧ D 0 ω = 0)
    (hsum : ∀ᵐ ω ∂P, ∀ t, V t ω + D t ω = M t ω) :
    ∫⁻ ω, (⨆ t : ℝ≥0, ENNReal.ofReal (D t ω)) ∂P ≤ ENNReal.ofReal (∫ ω, V 0 ω ∂P) := by
  have hD0 := ae_nonneg_of_monotone_zero hD_mono
  rw [lintegral_congr_ae (iSup_ofReal_ae_eq_nat hD_mono)]
  have hmeas : ∀ n : ℕ, AEMeasurable (fun ω ↦ ENNReal.ofReal (D (n : ℝ≥0) ω)) P := fun n ↦
    ENNReal.measurable_ofReal.comp_aemeasurable ((hD (n : ℝ≥0)).mono (ℱ.le _)).aemeasurable
  have hmono_ae : ∀ᵐ ω ∂P, Monotone fun n : ℕ ↦ ENNReal.ofReal (D (n : ℝ≥0) ω) :=
    hD_mono.mono fun ω ⟨hmono, _⟩ _ _ hmn ↦ ENNReal.ofReal_le_ofReal (hmono (Nat.cast_le.mpr hmn))
  rw [lintegral_iSup' hmeas hmono_ae]
  refine iSup_le fun n ↦ ?_
  have ⟨hDint, hDle⟩ :=
    hM.integrable_and_integral_le_of_ae_eq_add_mono hV hD hV0 hD_mono hsum (n : ℝ≥0)
  rw [← ofReal_integral_eq_lintegral_ofReal hDint (hD0.mono fun ω hω ↦ hω (n : ℝ≥0))]
  exact ENNReal.ofReal_le_ofReal hDle

/-- In a supermartingale decomposition `V + D = M` with `V ≥ 0` and monotone `D` starting at `0`,
the drift trajectory `t ↦ D t ω` is almost surely bounded above. -/
theorem Supermartingale.ae_bddAbove_range_of_ae_eq_add_mono [SigmaFiniteFiltration P ℱ]
    {V M D : ℝ≥0 → Ω → ℝ} (hM : Supermartingale M ℱ P)
    (hV : StronglyAdapted ℱ V) (hD : StronglyAdapted ℱ D)
    (hV0 : ∀ᵐ ω ∂P, ∀ t, 0 ≤ V t ω)
    (hD_mono : ∀ᵐ ω ∂P, Monotone (D · ω) ∧ D 0 ω = 0)
    (hsum : ∀ᵐ ω ∂P, ∀ t, V t ω + D t ω = M t ω) :
    ∀ᵐ ω ∂P, BddAbove (Set.range (D · ω)) := by
  have hlint := hM.lintegral_iSup_ofReal_le_of_ae_eq_add_mono hV hD hV0 hD_mono hsum
  have hsup_eq := iSup_ofReal_ae_eq_nat hD_mono
  have hmeas : AEMeasurable (fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (D (n : ℝ≥0) ω)) P :=
    AEMeasurable.iSup fun n ↦
      ENNReal.measurable_ofReal.comp_aemeasurable ((hD (n : ℝ≥0)).mono (ℱ.le _)).aemeasurable
  have hlt_top : ∫⁻ ω, (⨆ n : ℕ, ENNReal.ofReal (D (n : ℝ≥0) ω)) ∂P ≠ ∞ := by
    rw [← lintegral_congr_ae hsup_eq]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint
  filter_upwards [ae_lt_top' hmeas hlt_top, hsup_eq] with ω hfin heq
  rw [← heq] at hfin
  refine ⟨(⨆ t : ℝ≥0, ENNReal.ofReal (D t ω)).toReal, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp (le_iSup (fun u ↦ ENNReal.ofReal (D u ω)) t)

private lemma supermartingale_add_of_locally_martingale_sub_mono [SigmaFiniteFiltration P ℱ]
    {V M D : ℝ≥0 → Ω → ℝ}
    (hV : StronglyAdapted ℱ V) (hD : StronglyAdapted ℱ D)
    (hV0 : ∀ᵐ ω ∂P, ∀ t, 0 ≤ V t ω)
    (hD_mono : ∀ᵐ ω ∂P, Monotone (D · ω) ∧ D 0 ω = 0)
    (hsum : ∀ᵐ ω ∂P, ∀ t, V t ω + D t ω = M t ω)
    (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P)
    (hV_int0 : Integrable (V 0) P) :
    Supermartingale (V + D) ℱ P := by
  have hpos : ∀ᵐ ω ∂P, ∀ t, 0 ≤ (V + D) t ω := by
    filter_upwards [hV0, ae_nonneg_of_monotone_zero hD_mono] with ω hVω hDω t
    exact add_nonneg (hVω t) (hDω t)
  have h0 : Integrable ((V + D) 0) P :=
    hV_int0.congr (hD_mono.mono fun ω ⟨_, h0⟩ ↦ by simp [h0])
  exact supermartingale_of_ae_eq_locally_martingale_of_nonneg (hV.add hD) hM hsum hpos h0

/-- **Local martingale minus nondecreasing drift bridge (supermartingale property)**: if `V` is a
nonnegative adapted process, `D` is an adapted a.s. monotone process with `D 0 = 0`, `V + D = M`
simultaneously in time a.s. for a local martingale `M`, and `V 0 ∈ L¹(P)`, then `V` is a
supermartingale. -/
theorem supermartingale_of_locally_martingale_sub_mono [SigmaFiniteFiltration P ℱ]
    {V M D : ℝ≥0 → Ω → ℝ}
    (hV : StronglyAdapted ℱ V) (hD : StronglyAdapted ℱ D)
    (hV0 : ∀ᵐ ω ∂P, ∀ t, 0 ≤ V t ω)
    (hD_mono : ∀ᵐ ω ∂P, Monotone (D · ω) ∧ D 0 ω = 0)
    (hsum : ∀ᵐ ω ∂P, ∀ t, V t ω + D t ω = M t ω)
    (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P)
    (hV_int0 : Integrable (V 0) P) :
    Supermartingale V ℱ P :=
  (supermartingale_add_of_locally_martingale_sub_mono hV hD hV0 hD_mono hsum hM hV_int0)
    |>.supermartingale_of_ae_eq_add_mono hV hD hV0 hD_mono (ae_of_all _ fun _ _ ↦ rfl)

/-- **Local martingale minus nondecreasing drift bridge (drift integrability and expectation
bound)**: under the hypotheses of `supermartingale_of_locally_martingale_sub_mono`, every `D t` is
integrable and satisfies `∫ ω, D t ω ∂P ≤ ∫ ω, V 0 ω ∂P`. -/
theorem integrable_and_integral_le_of_locally_martingale_sub_mono [SigmaFiniteFiltration P ℱ]
    {V M D : ℝ≥0 → Ω → ℝ}
    (hV : StronglyAdapted ℱ V) (hD : StronglyAdapted ℱ D)
    (hV0 : ∀ᵐ ω ∂P, ∀ t, 0 ≤ V t ω)
    (hD_mono : ∀ᵐ ω ∂P, Monotone (D · ω) ∧ D 0 ω = 0)
    (hsum : ∀ᵐ ω ∂P, ∀ t, V t ω + D t ω = M t ω)
    (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P)
    (hV_int0 : Integrable (V 0) P) (t : ℝ≥0) :
    Integrable (D t) P ∧ ∫ ω, D t ω ∂P ≤ ∫ ω, V 0 ω ∂P :=
  (supermartingale_add_of_locally_martingale_sub_mono hV hD hV0 hD_mono hsum hM hV_int0)
    |>.integrable_and_integral_le_of_ae_eq_add_mono hV hD hV0 hD_mono
      (ae_of_all _ fun _ _ ↦ rfl) t

/-- **Local martingale minus nondecreasing drift bridge (terminal drift Lebesgue integral bound)**:
under the hypotheses of `supermartingale_of_locally_martingale_sub_mono`,
`∫⁻ ω, (⨆ t : ℝ≥0, ENNReal.ofReal (D t ω)) ∂P ≤ ENNReal.ofReal (∫ ω, V 0 ω ∂P)`. -/
theorem lintegral_iSup_ofReal_le_of_locally_martingale_sub_mono [SigmaFiniteFiltration P ℱ]
    {V M D : ℝ≥0 → Ω → ℝ}
    (hV : StronglyAdapted ℱ V) (hD : StronglyAdapted ℱ D)
    (hV0 : ∀ᵐ ω ∂P, ∀ t, 0 ≤ V t ω)
    (hD_mono : ∀ᵐ ω ∂P, Monotone (D · ω) ∧ D 0 ω = 0)
    (hsum : ∀ᵐ ω ∂P, ∀ t, V t ω + D t ω = M t ω)
    (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P)
    (hV_int0 : Integrable (V 0) P) :
    ∫⁻ ω, (⨆ t : ℝ≥0, ENNReal.ofReal (D t ω)) ∂P ≤ ENNReal.ofReal (∫ ω, V 0 ω ∂P) :=
  (supermartingale_add_of_locally_martingale_sub_mono hV hD hV0 hD_mono hsum hM hV_int0)
    |>.lintegral_iSup_ofReal_le_of_ae_eq_add_mono hV hD hV0 hD_mono (ae_of_all _ fun _ _ ↦ rfl)

/-- **Local martingale minus nondecreasing drift bridge (almost-sure drift boundedness)**: under
the hypotheses of `supermartingale_of_locally_martingale_sub_mono`, the nondecreasing drift `D`
is almost surely bounded above. -/
theorem ae_bddAbove_range_of_locally_martingale_sub_mono [SigmaFiniteFiltration P ℱ]
    {V M D : ℝ≥0 → Ω → ℝ}
    (hV : StronglyAdapted ℱ V) (hD : StronglyAdapted ℱ D)
    (hV0 : ∀ᵐ ω ∂P, ∀ t, 0 ≤ V t ω)
    (hD_mono : ∀ᵐ ω ∂P, Monotone (D · ω) ∧ D 0 ω = 0)
    (hsum : ∀ᵐ ω ∂P, ∀ t, V t ω + D t ω = M t ω)
    (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P)
    (hV_int0 : Integrable (V 0) P) :
    ∀ᵐ ω ∂P, BddAbove (Set.range (D · ω)) :=
  (supermartingale_add_of_locally_martingale_sub_mono hV hD hV0 hD_mono hsum hM hV_int0)
    |>.ae_bddAbove_range_of_ae_eq_add_mono hV hD hV0 hD_mono (ae_of_all _ fun _ _ ↦ rfl)

end LocalMartingaleDriftBridge

/-! ### Dyadic sampling, upcrossings, Ville bounds, and continuous-time convergence -/

section ContinuousSupermartingaleConvergence

/-- The `k`-th grid point `k / 2 ^ n` of the `n`-th dyadic partition of `ℝ≥0`. -/
@[expose] def dyadicTime (n k : ℕ) : ℝ≥0 :=
  (k : ℝ≥0) / (2 : ℝ≥0) ^ n

/-- Definitional equation for `MeasureTheory.dyadicTime`. -/
theorem dyadicTime_def (n k : ℕ) : dyadicTime n k = (k : ℝ≥0) / (2 : ℝ≥0) ^ n :=
  rfl

@[simp, grind =]
theorem dyadicTime_zero (n : ℕ) : dyadicTime n 0 = 0 := by
  simp [dyadicTime_def]

@[simp, grind =]
theorem dyadicTime_zero_left (k : ℕ) : dyadicTime 0 k = k := by
  simp [dyadicTime_def]

@[simp, grind =]
theorem dyadicTime_succ_two_mul (n k : ℕ) :
    dyadicTime (n + 1) (2 * k) = dyadicTime n k := by
  rw [dyadicTime_def, dyadicTime_def, pow_succ', Nat.cast_mul, Nat.cast_ofNat]
  exact mul_div_mul_left (k : ℝ≥0) ((2 : ℝ≥0) ^ n) two_ne_zero

/-- For each level `n`, `k ↦ dyadicTime n k` is strictly increasing. -/
theorem dyadicTime_strictMono (n : ℕ) : StrictMono (dyadicTime n) := fun _ _ hij ↦ by
  rw [dyadicTime_def, dyadicTime_def]
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (pow_pos zero_lt_two n)

/-- For each level `n`, `k ↦ dyadicTime n k` is monotone. -/
theorem dyadicTime_mono (n : ℕ) : Monotone (dyadicTime n) :=
  (dyadicTime_strictMono n).monotone

private lemma exists_pos_Ico_of_continuousWithinAt {α : Type*} [TopologicalSpace α]
    {f : ℝ≥0 → α} {t : ℝ≥0} {s : Set α}
    (hrc : ContinuousWithinAt f (Set.Ici t) t) (hs : s ∈ 𝓝 (f t)) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ x ∈ Set.Ico t (t + δ), f x ∈ s := by
  have hev : {x : ℝ≥0 | f x ∈ s} ∈ 𝓝[Set.Ici t] t := hrc.eventually hs
  rw [Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨r, hr, hball⟩ := hev
  refine ⟨⟨r, hr.le⟩, NNReal.coe_pos.mp hr, fun x ⟨hx1, hx2⟩ ↦ hball ⟨?_, hx1⟩⟩
  rw [Metric.mem_ball, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hx1))]
  have hx2' : (x : ℝ) < (t : ℝ) + r := hx2
  linarith

private lemma dyadicTime_floor_succ_mem_Ico (t : ℝ≥0) {δ : ℝ≥0} {n : ℕ}
    (hn : ((2 : ℝ)⁻¹) ^ n < (δ : ℝ)) :
    dyadicTime n (⌊(t : ℝ) * (2 : ℝ) ^ n⌋₊ + 1) ∈ Set.Ico t (t + δ) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  set k : ℕ := ⌊(t : ℝ) * (2 : ℝ) ^ n⌋₊ + 1
  have h1 : (t : ℝ) * (2 : ℝ) ^ n < (k : ℝ) := by
    dsimp only [k]
    push_cast
    exact Nat.lt_floor_add_one ((t : ℝ) * (2 : ℝ) ^ n)
  have h2 : (k : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ n + 1 := by
    dsimp only [k]
    push_cast
    linarith [Nat.floor_le (mul_nonneg t.coe_nonneg hpos.le)]
  constructor
  · have hltR : (t : ℝ) < (dyadicTime n k : ℝ) := by
      rw [dyadicTime_def, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
      exact (lt_div_iff₀ hpos).mpr h1
    exact (NNReal.coe_lt_coe.mp hltR).le
  · have hltR : (dyadicTime n k : ℝ) < (t : ℝ) + (δ : ℝ) := by
      rw [dyadicTime_def, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
      have h3 : (k : ℝ) / (2 : ℝ) ^ n ≤ (t : ℝ) + (1 : ℝ) / (2 : ℝ) ^ n := by
        rw [div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']
        exact h2
      have h4 : (1 : ℝ) / (2 : ℝ) ^ n = ((2 : ℝ)⁻¹) ^ n := by rw [one_div, inv_pow]
      linarith
    exact NNReal.coe_lt_coe.mp hltR

private lemma hittingBtwn_comp_mono_le {Ω : Type*} {f : ℕ → Ω → ℝ} {s : Set ℝ}
    {φ : ℕ → ℕ} (hφ : Monotone φ) {a₁ a₂ N : ℕ} {ω : Ω} (ha : a₁ ≤ φ a₂) :
    hittingBtwn f s a₁ (φ N) ω ≤ φ (hittingBtwn (fun k ↦ f (φ k)) s a₂ N ω) := by
  let g : ℕ → Ω → ℝ := fun j ↦ f (φ j)
  set k := hittingBtwn g s a₂ N ω
  have hkN : k ≤ N := hittingBtwn_le ω
  rcases eq_or_lt_of_le hkN with hk_eq | hk_lt
  · rw [hk_eq]
    exact hittingBtwn_le ω
  · have hmem : f (φ k) ω ∈ s := by
      obtain ⟨j, hj₁, hj₂⟩ := (hittingBtwn_le_iff_of_lt _ hk_lt).mp le_rfl
      exact stoppedValue_hittingBtwn_mem (u := g) (s := s) ⟨j, ⟨hj₁.1, hj₁.2.trans hkN⟩, hj₂⟩
    have ha₂k : a₂ ≤ k := by
      have ha₂N : a₂ ≤ N := by
        by_contra hlt
        rw [not_le] at hlt
        have hk_eq : k = N := by simp [k, hittingBtwn, Set.Icc_eq_empty_of_lt hlt]
        exact hk_lt.ne hk_eq
      exact le_hittingBtwn ha₂N ω
    exact hittingBtwn_le_of_mem (ha.trans (hφ ha₂k)) (hφ hkN) hmem

private lemma crossingTime_comp_mono_le {Ω : Type*} {a b : ℝ} {f : ℕ → Ω → ℝ}
    {φ : ℕ → ℕ} (hφ : Monotone φ) (N : ℕ) (ω : Ω) (m : ℕ) :
    upperCrossingTime a b f (φ N) m ω ≤ φ (upperCrossingTime a b (fun k ↦ f (φ k)) N m ω) ∧
      lowerCrossingTime a b f (φ N) m ω ≤ φ (lowerCrossingTime a b (fun k ↦ f (φ k)) N m ω) := by
  induction m with
  | zero =>
    refine ⟨by simp, ?_⟩
    simpa only [lowerCrossingTime_zero, Nat.bot_eq_zero] using
      hittingBtwn_comp_mono_le (s := Set.Iic a) hφ (Nat.zero_le (φ 0))
  | succ m ih =>
    have hu : upperCrossingTime a b f (φ N) (m + 1) ω ≤
        φ (upperCrossingTime a b (fun k ↦ f (φ k)) N (m + 1) ω) := by
      rw [upperCrossingTime_succ_eq, upperCrossingTime_succ_eq]
      exact hittingBtwn_comp_mono_le (s := Set.Ici b) hφ ih.2
    refine ⟨hu, ?_⟩
    simp only [lowerCrossingTime]
    exact hittingBtwn_comp_mono_le (s := Set.Iic a) hφ hu

/-- Passing to a strictly increasing subsequence cannot increase the finite-horizon upcrossing
count: `upcrossingsBefore a b (f ∘ φ) N ≤ upcrossingsBefore a b f (φ N)`. -/
theorem upcrossingsBefore_comp_strictMono_le {Ω : Type*} {a b : ℝ} (hab : a < b)
    {f : ℕ → Ω → ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ) (N : ℕ) (ω : Ω) :
    upcrossingsBefore a b (fun k ↦ f (φ k)) N ω ≤ upcrossingsBefore a b f (φ N) ω := by
  by_cases hN : N = 0
  · subst hN
    simp
  refine csSup_le (upperCrossingTime_lt_nonempty (Nat.pos_of_ne_zero hN)) fun m hm ↦ ?_
  refine le_csSup (upperCrossingTime_lt_bddAbove hab) ?_
  exact (crossingTime_comp_mono_le hφ.monotone N ω m).1.trans_lt (hφ hm)

/-- Passing to a strictly increasing subsequence cannot increase the total upcrossing count:
`upcrossings a b (f ∘ φ) ≤ upcrossings a b f`. -/
theorem upcrossings_comp_strictMono_le {Ω : Type*} {a b : ℝ} (hab : a < b)
    {f : ℕ → Ω → ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ) (ω : Ω) :
    upcrossings a b (fun k ↦ f (φ k)) ω ≤ upcrossings a b f ω := by
  refine iSup_le fun N ↦ ?_
  exact (Nat.cast_le.mpr (upcrossingsBefore_comp_strictMono_le hab hφ N ω)).trans
    (le_iSup (fun M ↦ (upcrossingsBefore a b f M ω : ℝ≥0∞)) (φ N))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

private def dyadicFiltration (ℱ : Filtration ℝ≥0 mΩ) (n : ℕ) : Filtration ℕ mΩ where
  seq k := ℱ (dyadicTime n k)
  mono' _ _ hij := ℱ.mono (dyadicTime_mono n hij)
  le' _ := ℱ.le _

private lemma Supermartingale.dyadic {V : ℝ≥0 → Ω → ℝ} (hV : Supermartingale V ℱ P) (n : ℕ) :
    Supermartingale (fun k ↦ V (dyadicTime n k)) (dyadicFiltration ℱ n) P :=
  ⟨fun k ↦ hV.stronglyAdapted (dyadicTime n k),
    fun _ _ hij ↦ hV.condExp_ae_le (dyadicTime_mono n hij),
    fun k ↦ hV.integrable (dyadicTime n k)⟩

private lemma mul_lintegral_upcrossings_dyadic_le [IsFiniteMeasure P]
    {V : ℝ≥0 → Ω → ℝ} (hV : Supermartingale V ℱ P)
    (hV0 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ V t ω) {a b : ℝ} (n : ℕ) :
    ENNReal.ofReal (b - a) *
        ∫⁻ ω, upcrossings (-b) (-a) (fun k ω ↦ -V (dyadicTime n k) ω) ω ∂P ≤
      ENNReal.ofReal (b⁺) * P Set.univ := by
  have hW : Submartingale (fun k ω ↦ -V (dyadicTime n k) ω) (dyadicFiltration ℱ n) P :=
    (hV.dyadic n).neg
  have hdoob := hW.mul_lintegral_upcrossings_le_lintegral_pos_part (-b) (-a)
  have hba : -a - -b = b - a := by ring
  rw [hba] at hdoob
  refine hdoob.trans (iSup_le fun N ↦ ?_)
  calc ∫⁻ ω, ENNReal.ofReal ((-V (dyadicTime n N) ω - -b)⁺) ∂P
      ≤ ∫⁻ _, ENNReal.ofReal (b⁺) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hV0] with ω hω
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : -V (dyadicTime n N) ω - -b ≤ b := by linarith [hω (dyadicTime n N)]
        exact sup_le_sup_right h1 0
    _ = ENNReal.ofReal (b⁺) * P Set.univ := lintegral_const _

/-- **Dyadic upcrossing estimate for continuous-time nonnegative supermartingales**: for a
nonnegative `ℝ≥0`-indexed supermartingale `V` on a finite measure space and reals `a < b`, the
supremum over all dyadic grids of the upcrossings of `-V` across `[-b, -a]` satisfies
`(b - a) * ∫⁻ ω, ⨆ n, upcrossings (-b) (-a) (-V ∘ dyadicTime n) ω ∂P ≤ b⁺ * P(Ω)`. -/
theorem Supermartingale.mul_lintegral_iSup_upcrossings_dyadic_le [IsFiniteMeasure P]
    {V : ℝ≥0 → Ω → ℝ} (hV : Supermartingale V ℱ P)
    (hV0 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ V t ω) {a b : ℝ} (hab : a < b) :
    ENNReal.ofReal (b - a) *
        ∫⁻ ω, (⨆ n : ℕ, upcrossings (-b) (-a) (fun k ω ↦ -V (dyadicTime n k) ω) ω) ∂P ≤
      ENNReal.ofReal (b⁺) * P Set.univ := by
  have hab' : -b < -a := neg_lt_neg hab
  have hmeas : ∀ n : ℕ,
      Measurable (upcrossings (-b) (-a) (fun k ω ↦ -V (dyadicTime n k) ω)) := fun n ↦
    ((hV.dyadic n).neg : Submartingale (fun k ω ↦ -V (dyadicTime n k) ω) _ P).stronglyAdapted
      |>.measurable_upcrossings hab'
  have hmono : Monotone fun n ω ↦
      upcrossings (-b) (-a) (fun k ω ↦ -V (dyadicTime n k) ω) ω :=
    monotone_nat_of_le_succ fun n ω ↦ by
      have hφ : StrictMono (fun k : ℕ ↦ 2 * k) := fun _ _ hij ↦
        Nat.mul_lt_mul_of_pos_left hij zero_lt_two
      have heq : (fun k ω ↦ -V (dyadicTime n k) ω) =
          fun k ↦ (fun j ω ↦ -V (dyadicTime (n + 1) j) ω) (2 * k) := by
        ext k ω
        dsimp only
        rw [dyadicTime_succ_two_mul]
      rw [heq]
      exact upcrossings_comp_strictMono_le (f := fun j ω ↦ -V (dyadicTime (n + 1) j) ω) hab' hφ ω
  rw [lintegral_iSup hmeas hmono, ENNReal.mul_iSup]
  exact iSup_le fun n ↦ mul_lintegral_upcrossings_dyadic_le hV hV0 n

/-- Almost-sure finiteness of dyadic upcrossings across every rational interval `[a, b]` (`a < b`)
for a nonnegative `ℝ≥0`-indexed supermartingale on a finite measure space. -/
theorem Supermartingale.ae_iSup_upcrossings_dyadic_lt_top [IsFiniteMeasure P]
    {V : ℝ≥0 → Ω → ℝ} (hV : Supermartingale V ℱ P)
    (hV0 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ V t ω) :
    ∀ᵐ ω ∂P, ∀ a b : ℚ, a < b →
      (⨆ n : ℕ, upcrossings (-(b : ℝ)) (-(a : ℝ)) (fun k ω ↦ -V (dyadicTime n k) ω) ω) < ∞ := by
  simp only [ae_all_iff, eventually_imp_distrib_left]
  intro a b hab
  have habR : (a : ℝ) < (b : ℝ) := Rat.cast_lt.mpr hab
  have hmeas : Measurable fun ω ↦
      ⨆ n : ℕ, upcrossings (-(b : ℝ)) (-(a : ℝ)) (fun k ω ↦ -V (dyadicTime n k) ω) ω :=
    Measurable.iSup fun n ↦ (hV.dyadic n).neg.stronglyAdapted.measurable_upcrossings
      (neg_lt_neg habR)
  refine ae_lt_top hmeas ?_
  have hle := hV.mul_lintegral_iSup_upcrossings_dyadic_le hV0 habR
  have hpos : ENNReal.ofReal ((b : ℝ) - a) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr habR)).ne'
  have hdiv : ∫⁻ ω, (⨆ n : ℕ,
      upcrossings (-(b : ℝ)) (-(a : ℝ)) (fun k ω ↦ -V (dyadicTime n k) ω) ω) ∂P ≤
      ENNReal.ofReal ((b : ℝ)⁺) * P Set.univ / ENNReal.ofReal ((b : ℝ) - a) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hle
  exact (hdiv.trans_lt (ENNReal.div_lt_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P Set.univ)) hpos)).ne

private lemma mul_measure_exists_nat_ge_le [IsFiniteMeasure P] {𝒢 : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : Supermartingale X 𝒢 P) (hX0 : ∀ᵐ ω ∂P, ∀ k, 0 ≤ X k ω) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * P {ω | ∃ k : ℕ, (ε : ℝ) ≤ X k ω} ≤ ENNReal.ofReal (∫ ω, X 0 ω ∂P) := by
  let Y : ℕ → Ω → ℝ := fun k ω ↦ max (X k ω) 0
  have hadpY : StronglyAdapted 𝒢 Y := fun k ↦ by
    let : MeasurableSpace Ω := 𝒢 k
    exact (hX.stronglyMeasurable k).sup stronglyMeasurable_const
  have hae : ∀ k, X k =ᵐ[P] Y k := fun k ↦ hX0.mono fun ω hω ↦ (max_eq_left (hω k)).symm
  have hY : Supermartingale Y 𝒢 P := hX.congr hadpY hae
  have hset_eq : ({ω | ∃ k : ℕ, (ε : ℝ) ≤ X k ω} : Set Ω) =ᵐ[P]
      {ω | ∃ k : ℕ, (ε : ℝ) ≤ Y k ω} := by
    filter_upwards [hX0] with ω hω
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.trans (le_max_left _ _)⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, by dsimp only [Y] at hk; rwa [max_eq_left (hω k)] at hk⟩⟩
  rw [measure_congr hset_eq, integral_congr_ae (hae 0)]
  let A : ℕ → Set Ω := fun N ↦ {ω | ∃ k ≤ N, (ε : ℝ) ≤ Y k ω}
  have hmono : Monotone A := fun _ _ hmn _ ⟨k, hk, h⟩ ↦ ⟨k, hk.trans hmn, h⟩
  have hUnion : (⋃ N : ℕ, A N) = {ω | ∃ k : ℕ, (ε : ℝ) ≤ Y k ω} := by
    ext ω
    simp only [Set.mem_iUnion, A, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, k, _, h⟩ ↦ ⟨k, h⟩, fun ⟨k, h⟩ ↦ ⟨k, k, le_rfl, h⟩⟩
  rw [← hUnion, hmono.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun N ↦ ?_
  have hA_meas : MeasurableSet (A N) := by
    have hEq : A N = ⋃ k ∈ Finset.range (N + 1), {ω | (ε : ℝ) ≤ Y k ω} := by
      ext ω
      simp [A]
    rw [hEq]
    exact Finset.measurableSet_biUnion _ fun k _ ↦
      measurableSet_le measurable_const ((hY.stronglyMeasurable k).mono (𝒢.le k)).measurable
  let τ : Ω → WithTop ℕ := fun ω ↦ (hittingBtwn Y (Set.Ici (ε : ℝ)) 0 N ω : ℕ)
  have hτ : IsStoppingTime 𝒢 τ :=
    hY.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hbdd : ∀ ω, τ ω ≤ N := fun ω ↦ WithTop.coe_le_coe.mpr (hittingBtwn_le ω)
  have host := hY.neg.expected_stoppedValue_mono (isStoppingTime_const 𝒢 (0 : ℕ)) hτ
    (fun _ ↦ bot_le) hbdd
  have hneg_τ : stoppedValue (-Y) τ = -stoppedValue Y τ := by ext ω; simp [stoppedValue]
  simp only [stoppedValue_const, hneg_τ, Pi.neg_apply] at host
  rw [integral_neg, integral_neg, neg_le_neg_iff] at host
  have hint_τ : Integrable (stoppedValue Y τ) P := by
    have h := hY.neg.integrable_stoppedValue hτ hbdd
    rw [hneg_τ] at h
    exact integrable_neg_iff.mp h
  have hpt : ∀ ω, (A N).indicator (fun _ ↦ (ε : ℝ)) ω ≤ stoppedValue Y τ ω := fun ω ↦ by
    by_cases hω : ω ∈ A N
    · rw [Set.indicator_of_mem hω]
      obtain ⟨k, hkN, hkε⟩ := hω
      exact stoppedValue_hittingBtwn_mem (u := Y) (s := Set.Ici (ε : ℝ))
        ⟨k, ⟨Nat.zero_le k, hkN⟩, hkε⟩
    · rw [Set.indicator_of_notMem hω]
      exact le_max_right _ _
  have hle_int := integral_mono ((integrable_const (ε : ℝ)).indicator hA_meas) hint_τ hpt
  rw [integral_indicator hA_meas, setIntegral_const, smul_eq_mul, mul_comm] at hle_int
  have hof := ENNReal.ofReal_le_ofReal (hle_int.trans host)
  rwa [ENNReal.ofReal_mul ε.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_measureReal] at hof

/-- **Dyadic Ville maximal inequality** for a continuous-time nonnegative supermartingale on a
finite measure space:
`(ε : ℝ≥0∞) * P {ω | ∃ n k, (ε : ℝ) ≤ V (dyadicTime n k) ω} ≤ ENNReal.ofReal (∫ ω, V 0 ω ∂P)`. -/
theorem Supermartingale.mul_measure_exists_dyadic_ge_le [IsFiniteMeasure P]
    {V : ℝ≥0 → Ω → ℝ} (hV : Supermartingale V ℱ P)
    (hV0 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ V t ω) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * P {ω | ∃ n k : ℕ, (ε : ℝ) ≤ V (dyadicTime n k) ω} ≤
      ENNReal.ofReal (∫ ω, V 0 ω ∂P) := by
  let E : ℕ → Set Ω := fun n ↦ {ω | ∃ k : ℕ, (ε : ℝ) ≤ V (dyadicTime n k) ω}
  have hmono : Monotone E := monotone_nat_of_le_succ fun n ω ⟨k, hk⟩ ↦
    ⟨2 * k, by rwa [dyadicTime_succ_two_mul]⟩
  have hUnion : (⋃ n : ℕ, E n) = {ω | ∃ n k : ℕ, (ε : ℝ) ≤ V (dyadicTime n k) ω} := by
    ext ω
    simp [E]
  rw [← hUnion, hmono.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun n ↦ ?_
  simpa only [E, dyadicTime_zero] using
    mul_measure_exists_nat_ge_le (hV.dyadic n)
      (hV0.mono fun ω hω k ↦ hω (dyadicTime n k)) ε

private lemma rightContinuous_le_of_dyadic_le {f : ℝ≥0 → ℝ} {M : ℝ}
    (hrc : ∀ t : ℝ≥0, ContinuousWithinAt f (Set.Ici t) t)
    (hbdd : ∀ n k : ℕ, f (dyadicTime n k) ≤ M) (t : ℝ≥0) : f t ≤ M := by
  by_contra! hlt
  obtain ⟨δ, hδ, hIco⟩ := exists_pos_Ico_of_continuousWithinAt (hrc t) (Ioi_mem_nhds hlt)
  have hlim : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (NNReal.coe_pos.mpr hδ))).exists
  exact not_lt_of_ge (hbdd n _) (hIco _ (dyadicTime_floor_succ_mem_Ico t hn))

/-- **Continuous-time Ville maximal inequality** for a right-continuous nonnegative supermartingale
on a finite measure space:
`(ε : ℝ≥0∞) * P {ω | ∃ t : ℝ≥0, (ε : ℝ) < V t ω} ≤ ENNReal.ofReal (∫ ω, V 0 ω ∂P)`. -/
theorem Supermartingale.mul_measure_exists_gt_le_of_rightContinuous [IsFiniteMeasure P]
    {V : ℝ≥0 → Ω → ℝ} (hV : Supermartingale V ℱ P)
    (hV0 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ V t ω)
    (hVrc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (V · ω) (Set.Ici t) t) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * P {ω | ∃ t : ℝ≥0, (ε : ℝ) < V t ω} ≤ ENNReal.ofReal (∫ ω, V 0 ω ∂P) := by
  have hsub : {ω | ∃ t : ℝ≥0, (ε : ℝ) < V t ω} ≤ᵐ[P]
      {ω | ∃ n k : ℕ, (ε : ℝ) ≤ V (dyadicTime n k) ω} := by
    filter_upwards [hVrc] with ω hrc ⟨t, ht⟩
    by_contra! hle
    exact not_lt_of_ge (rightContinuous_le_of_dyadic_le hrc (fun n k ↦ (hle n k).le) t) ht
  exact (mul_le_mul_of_nonneg_left (measure_mono_ae hsub) zero_le).trans
    (hV.mul_measure_exists_dyadic_ge_le hV0 ε)

/-- A nonnegative continuous-time supermartingale on a finite measure space is almost surely bounded
above along all dyadic rational times. -/
theorem Supermartingale.ae_bddAbove_dyadic_of_nonneg [IsFiniteMeasure P]
    {V : ℝ≥0 → Ω → ℝ} (hV : Supermartingale V ℱ P)
    (hV0 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ V t ω) :
    ∀ᵐ ω ∂P, ∃ M : ℝ, ∀ n k : ℕ, V (dyadicTime n k) ω ≤ M := by
  let B : ℕ → Set Ω := fun m ↦ {ω | ∃ n k : ℕ, (m : ℝ) ≤ V (dyadicTime n k) ω}
  have hnull : P (⋂ m : ℕ, B m) = 0 := by
    have hle : ∀ m : ℕ, m ≠ 0 → P (⋂ r : ℕ, B r) ≤ ENNReal.ofReal (∫ ω, V 0 ω ∂P) / m := by
      intro m hm
      have h1 := hV.mul_measure_exists_dyadic_ge_le hV0 (m : ℝ≥0)
      rw [ENNReal.coe_natCast] at h1
      have h2 : P (B m) ≤ ENNReal.ofReal (∫ ω, V 0 ω ∂P) / (m : ℝ≥0∞) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hm))
          (Or.inl (ENNReal.natCast_ne_top m)), mul_comm]
        simpa only [B, NNReal.coe_natCast] using h1
      exact (measure_mono (Set.iInter_subset B m)).trans h2
    have hlim : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (∫ ω, V 0 ω ∂P) / (m : ℝ≥0∞)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using
        ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr ENNReal.ofReal_ne_top)
    exact le_antisymm
      (ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, fun m hm ↦ hle m (by omega)⟩)) zero_le
  rw [ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) hnull
  simp only [Set.mem_ofPred_eq, not_exists, not_forall, not_le] at hω
  simp only [Set.mem_iInter, B, Set.mem_ofPred_eq]
  intro m
  obtain ⟨n, k, hnk⟩ := hω (m : ℝ)
  exact ⟨n, k, hnk.le⟩

/-- A nonnegative right-continuous supermartingale on a finite measure space has almost surely
globally bounded sample paths on `ℝ≥0`. -/
theorem Supermartingale.ae_bddAbove_of_nonneg_of_rightContinuous [IsFiniteMeasure P]
    {V : ℝ≥0 → Ω → ℝ} (hV : Supermartingale V ℱ P)
    (hV0 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ V t ω)
    (hVrc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (V · ω) (Set.Ici t) t) :
    ∀ᵐ ω ∂P, ∃ M : ℝ, ∀ t : ℝ≥0, V t ω ≤ M := by
  filter_upwards [hV.ae_bddAbove_dyadic_of_nonneg hV0, hVrc] with ω ⟨M, hM⟩ hrc
  exact ⟨M, rightContinuous_le_of_dyadic_le hrc hM⟩

private lemma exists_alternating_seq {f : ℝ≥0 → ℝ} {a b : ℝ}
    (hfa : ∀ T : ℝ≥0, ∃ t ≥ T, f t < a) (hfb : ∀ T : ℝ≥0, ∃ t ≥ T, b < f t) :
    ∃ u : ℕ → ℝ≥0, (∀ j, u j + 1 ≤ u (j + 1)) ∧
      (∀ i, b < f (u (2 * i))) ∧ (∀ i, f (u (2 * i + 1)) < a) := by
  classical
  let step : ℕ → ℝ≥0 → ℝ≥0 := fun j prev ↦
    if Even (j + 1) then (hfb (prev + 1)).choose else (hfa (prev + 1)).choose
  let u : ℕ → ℝ≥0 := Nat.rec (hfb 0).choose step
  refine ⟨u, fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · change u j + 1 ≤ step j (u j)
    dsimp only [step]
    split_ifs
    · exact (hfb (u j + 1)).choose_spec.1
    · exact (hfa (u j + 1)).choose_spec.1
  · cases i with
    | zero => exact (hfb 0).choose_spec.2
    | succ i =>
      have hsucc : 2 * (i + 1) = (2 * i + 1) + 1 := by omega
      rw [hsucc]
      change b < f (step (2 * i + 1) (u (2 * i + 1)))
      dsimp only [step]
      rw [ite_eq_left (by rw [← hsucc]; exact even_two_mul (i + 1))]
      exact (hfb (u (2 * i + 1) + 1)).choose_spec.2
  · change f (step (2 * i) (u (2 * i))) < a
    dsimp only [step]
    rw [ite_eq_right (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one i))]
    exact (hfa (u (2 * i) + 1)).choose_spec.2

private lemma not_frequently_of_iSup_upcrossings_dyadic_lt_top
    {V : ℝ≥0 → Ω → ℝ} {ω : Ω} {a b : ℝ} (hab : a < b)
    (hrc : ∀ t : ℝ≥0, ContinuousWithinAt (V · ω) (Set.Ici t) t)
    (hup : (⨆ n : ℕ, upcrossings (-b) (-a) (fun k ω' ↦ -V (dyadicTime n k) ω') ω) < ∞) :
    ¬ ((∃ᶠ t in atTop, V t ω < a) ∧ (∃ᶠ t in atTop, b < V t ω)) := by
  rintro ⟨hfa, hfb⟩
  rw [frequently_atTop] at hfa hfb
  have hK : ∃ K : ℕ, ∀ n N : ℕ,
      upcrossingsBefore (-b) (-a) (fun k ω' ↦ -V (dyadicTime n k) ω') N ω ≤ K := by
    lift (⨆ n : ℕ, upcrossings (-b) (-a) (fun k ω' ↦ -V (dyadicTime n k) ω') ω) to ℝ≥0
      using hup.ne with r hr
    obtain ⟨K, hK⟩ := exists_nat_ge r
    refine ⟨K, fun n N ↦ (Nat.cast_le (α := ℝ≥0∞)).mp ?_⟩
    calc (upcrossingsBefore (-b) (-a) (fun k ω' ↦ -V (dyadicTime n k) ω') N ω : ℝ≥0∞)
        ≤ upcrossings (-b) (-a) (fun k ω' ↦ -V (dyadicTime n k) ω') ω :=
          le_iSup (fun M ↦ (upcrossingsBefore (-b) (-a)
            (fun k ω' ↦ -V (dyadicTime n k) ω') M ω : ℝ≥0∞)) N
      _ ≤ ⨆ m : ℕ, upcrossings (-b) (-a) (fun k ω' ↦ -V (dyadicTime m k) ω') ω :=
          le_iSup (fun m ↦ upcrossings (-b) (-a) (fun k ω' ↦ -V (dyadicTime m k) ω') ω) n
      _ = (r : ℝ≥0∞) := hr.symm
      _ ≤ (K : ℝ≥0∞) := by exact_mod_cast hK
  obtain ⟨K, hK⟩ := hK
  obtain ⟨u, hu_step, hu_even, hu_odd⟩ := exists_alternating_seq hfa hfb
  have hrad : ∀ j : ℕ, ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ x ∈ Set.Ico (u j) (u j + δ), (Even j → b < V x ω) ∧ (¬ Even j → V x ω < a) := fun j ↦ by
    by_cases hev : Even j
    · obtain ⟨i, rfl⟩ := even_iff_exists_two_mul.mp hev
      obtain ⟨δ', hδ', hIco⟩ := exists_pos_Ico_of_continuousWithinAt (hrc (u (2 * i)))
        (Ioi_mem_nhds (hu_even i))
      refine ⟨min δ' (1 / 2), lt_min hδ' (by norm_num), min_le_right _ _,
        fun x ⟨hx1, hx2⟩ ↦ ⟨fun _ ↦ hIco x ⟨hx1, hx2.trans_le (by gcongr; exact min_le_left _ _)⟩,
          fun h ↦ absurd hev h⟩⟩
    · obtain ⟨i, rfl⟩ := Nat.not_even_iff_odd.mp hev
      obtain ⟨δ', hδ', hIco⟩ := exists_pos_Ico_of_continuousWithinAt (hrc (u (2 * i + 1)))
        (Iio_mem_nhds (hu_odd i))
      refine ⟨min δ' (1 / 2), lt_min hδ' (by norm_num), min_le_right _ _,
        fun x ⟨hx1, hx2⟩ ↦ ⟨fun h ↦ absurd h hev,
          fun _ ↦ hIco x ⟨hx1, hx2.trans_le (by gcongr; exact min_le_left _ _)⟩⟩⟩
  choose δ hδpos hδhalf hδprop using hrad
  let S : Finset ℕ := Finset.range (2 * (K + 1))
  have hSne : S.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  let δ₀ : ℝ≥0 := S.inf' hSne δ
  have hδ₀pos : 0 < δ₀ := (Finset.lt_inf'_iff hSne).mpr fun j _ ↦ hδpos j
  have hlim : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (NNReal.coe_pos.mpr hδ₀pos))).exists
  let k : ℕ → ℕ := fun j ↦ ⌊(u j : ℝ) * (2 : ℝ) ^ n⌋₊ + 1
  have hk_mem : ∀ j < 2 * (K + 1), dyadicTime n (k j) ∈ Set.Ico (u j) (u j + δ j) := fun j hj ↦ by
    have hδle : (δ₀ : ℝ) ≤ (δ j : ℝ) := Finset.inf'_le δ (Finset.mem_range.mpr hj)
    exact dyadicTime_floor_succ_mem_Ico (u j) (hn.trans_le hδle)
  have hk_lt : ∀ j, j + 1 < 2 * (K + 1) → k j < k (j + 1) := fun j hj ↦ by
    have h1 : dyadicTime n (k j) < u j + δ j := (hk_mem j (by omega)).2
    have hhalf : (1 / 2 : ℝ≥0) < 1 := by norm_num
    have h2 : u j + δ j < u j + 1 := add_lt_add_right ((hδhalf j).trans_lt hhalf) (u j)
    have h3 : u j + 1 ≤ dyadicTime n (k (j + 1)) := (hu_step j).trans (hk_mem (j + 1) hj).1
    exact (dyadicTime_strictMono n).lt_iff_lt.mp (h1.trans (h2.trans_le h3))
  let N : ℕ → ℕ
    | 0 => 0
    | m + 1 => k (2 * m + 1) + 1
  let W : ℕ → Ω → ℝ := fun r ω' ↦ -V (dyadicTime n r) ω'
  have hcount : ∀ m ≤ K + 1, m ≤ upcrossingsBefore (-b) (-a) W (N m) ω := by
    intro m hm
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hNm_le : N m ≤ k (2 * m) := by
        cases m with
        | zero => exact Nat.zero_le _
        | succ r => exact Nat.succ_le_of_lt (hk_lt (2 * r + 1) (by omega))
      have hk_pair : k (2 * m) ≤ k (2 * m + 1) := (hk_lt (2 * m) (by omega)).le
      have hlow : W (k (2 * m)) ω < -b :=
        neg_lt_neg ((hδprop (2 * m) _ (hk_mem (2 * m) (by omega))).1 (even_two_mul m))
      have hhigh : -a < W (k (2 * m + 1)) ω :=
        neg_lt_neg ((hδprop (2 * m + 1) _ (hk_mem (2 * m + 1) (by omega))).2
          (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m)))
      exact Nat.succ_le_of_lt ((ih (Nat.le_of_succ_le hm)).trans_lt
        (upcrossingsBefore_lt_of_exists_upcrossing (f := W) (neg_lt_neg hab) hNm_le hlow hk_pair
          hhigh))
  exact not_lt_of_ge (hK n (N (K + 1))) (Nat.lt_of_succ_le (hcount (K + 1) le_rfl))

/-- **Continuous-time nonnegative right-continuous supermartingale convergence theorem**: every
`ℝ≥0`-indexed nonnegative supermartingale with almost surely right-continuous paths on a finite
measure space converges almost surely as `t → ∞` to a finite nonnegative limit. -/
theorem Supermartingale.ae_exists_tendsto_atTop_of_nonneg_of_rightContinuous [IsFiniteMeasure P]
    {V : ℝ≥0 → Ω → ℝ} (hV : Supermartingale V ℱ P)
    (hV0 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ V t ω)
    (hVrc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (V · ω) (Set.Ici t) t) :
    ∀ᵐ ω ∂P, ∃ L : ℝ, 0 ≤ L ∧ Tendsto (V · ω) atTop (𝓝 L) := by
  filter_upwards [hV0, hVrc, hV.ae_bddAbove_of_nonneg_of_rightContinuous hV0 hVrc,
    hV.ae_iSup_upcrossings_dyadic_lt_top hV0] with ω hpos hrc ⟨M, hM⟩ hup
  have hno : ∀ a ∈ Set.range ((↑) : ℚ → ℝ), ∀ b ∈ Set.range ((↑) : ℚ → ℝ), a < b →
      ¬ ((∃ᶠ t in atTop, V t ω < a) ∧ (∃ᶠ t in atTop, b < V t ω)) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    exact not_frequently_of_iSup_upcrossings_dyadic_lt_top hab hrc (hup a b (Rat.cast_lt.mp hab))
  obtain ⟨L, hL⟩ := tendsto_of_no_upcrossings Rat.denseRange_cast hno
    (isBoundedUnder_of ⟨M, hM⟩) (isBoundedUnder_of ⟨0, hpos⟩)
  exact ⟨L, ge_of_tendsto' hL hpos, hL⟩

/-- **Combined local-martingale-minus-drift convergence theorem**: if `V` is a nonnegative adapted
right-continuous process, `D` is an adapted a.s. monotone process with `D 0 = 0`, `V + D = M`
simultaneously in time a.s. for a local martingale `M` on a finite measure space, and
`V 0 ∈ L¹(P)`, then `V t` converges almost surely as `t → ∞` to a finite nonnegative limit. -/
theorem ae_exists_tendsto_atTop_of_locally_martingale_sub_mono [IsFiniteMeasure P]
    {V M D : ℝ≥0 → Ω → ℝ}
    (hV : StronglyAdapted ℱ V) (hD : StronglyAdapted ℱ D)
    (hV0 : ∀ᵐ ω ∂P, ∀ t, 0 ≤ V t ω)
    (hVrc : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (V · ω) (Set.Ici t) t)
    (hD_mono : ∀ᵐ ω ∂P, Monotone (D · ω) ∧ D 0 ω = 0)
    (hsum : ∀ᵐ ω ∂P, ∀ t, V t ω + D t ω = M t ω)
    (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P)
    (hV_int0 : Integrable (V 0) P) :
    ∀ᵐ ω ∂P, ∃ L : ℝ, 0 ≤ L ∧ Tendsto (V · ω) atTop (𝓝 L) :=
  (supermartingale_of_locally_martingale_sub_mono hV hD hV0 hD_mono hsum hM hV_int0)
    |>.ae_exists_tendsto_atTop_of_nonneg_of_rightContinuous hV0 hVrc

end ContinuousSupermartingaleConvergence

/-! ### Deterministic and stochastic jump-finiteness for convergent paths -/

section JumpFiniteness

/-- **Jump-finiteness for convergent paths**: if `f : ℝ≥0 → ℝ` converges to a finite limit `L` as
`t → ∞`, `c > 0`, and `J ⊆ ℝ≥0` is a locally finite set of times at each of which `f` exhibits a
left-neighborhood jump of size at least `c`, then `J` is finite. -/
theorem finite_of_tendsto_atTop_of_lower_jump {f : ℝ≥0 → ℝ} {L c : ℝ}
    (hf : Tendsto f atTop (𝓝 L)) (hc : 0 < c) {J : Set ℝ≥0}
    (hloc : ∀ T : ℝ≥0, (J ∩ Set.Iic T).Finite)
    (hjump : ∀ t ∈ J, ∃ s : ℝ≥0, s < t ∧ ∀ u ∈ Set.Ioo s t, c ≤ f t - f u) :
    J.Finite := by
  have hev : ∀ᶠ x : ℝ≥0 in atTop, |f x - L| < c / 2 := by
    filter_upwards [hf.eventually (Metric.ball_mem_nhds L (half_pos hc))] with x hx
    simpa only [Metric.mem_ball, Real.dist_eq] using hx
  obtain ⟨T, hT⟩ := eventually_atTop.mp hev
  refine (hloc T).subset fun t ht ↦ ⟨ht, ?_⟩
  by_contra hlt
  rw [Set.mem_Iic, not_le] at hlt
  obtain ⟨s, hst, hsu⟩ := hjump t ht
  obtain ⟨u, hmu, hut⟩ := exists_between (max_lt hlt hst)
  have hcu : c ≤ f t - f u := hsu u ⟨(le_max_right T s).trans_lt hmu, hut⟩
  have hft : |f t - L| < c / 2 := hT t hlt.le
  have hfu : |f u - L| < c / 2 := hT u ((le_max_left T s).trans hmu.le)
  have h1 := le_abs_self (f t - L)
  have h2 := neg_le_abs (f u - L)
  linarith

/-- Characterization of right-continuity for a `ℕ`-valued path `N : ℝ≥0 → ℕ`: `N` is
right-continuous at `t` if and only if `N` is locally constant on `[t, t + δ)` for some `δ > 0`. -/
@[simp]
theorem continuousWithinAt_Ici_nat_iff {N : ℝ≥0 → ℕ} {t : ℝ≥0} :
    ContinuousWithinAt N (Set.Ici t) t ↔
      ∃ δ : ℝ≥0, 0 < δ ∧ ∀ u ∈ Set.Ico t (t + δ), N u = N t := by
  constructor
  · intro hrc
    obtain ⟨δ, hδ, hIco⟩ :=
      exists_pos_Ico_of_continuousWithinAt hrc ((isOpen_discrete {N t}).mem_nhds rfl)
    exact ⟨δ, hδ, fun u hu ↦ hIco u hu⟩
  · rintro ⟨δ, hδ, hconst⟩
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure, Filter.Eventually,
      Metric.mem_nhdsWithin_iff]
    refine ⟨(δ : ℝ), NNReal.coe_pos.mpr hδ, fun u ⟨hdist, hu1⟩ ↦ hconst u ⟨hu1, ?_⟩⟩
    rw [Metric.mem_ball, NNReal.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu1))] at hdist
    exact NNReal.coe_lt_coe.mp (by rw [NNReal.coe_add]; linarith)

/-- Every monotone `ℕ`-valued path `N : ℝ≥0 → ℕ` has only finitely many strict jump times
`{t | 0 < t ∧ ∀ s < t, N s < N t}` on each bounded interval `[0, T]`. -/
theorem finite_jumpTimes_inter_Iic_of_monotone {N : ℝ≥0 → ℕ} (hN_mono : Monotone N) (T : ℝ≥0) :
    ({t : ℝ≥0 | 0 < t ∧ ∀ s < t, N s < N t} ∩ Set.Iic T).Finite := by
  let S : Set ℝ≥0 := {t : ℝ≥0 | 0 < t ∧ ∀ s < t, N s < N t} ∩ Set.Iic T
  have hinj : Set.InjOn N S := by
    intro t₁ ht₁ t₂ ht₂ heq
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact absurd heq (ne_of_lt (ht₂.1.2 t₁ hlt))
    · rfl
    · exact absurd heq.symm (ne_of_lt (ht₁.1.2 t₂ hgt))
  have himg : N '' S ⊆ Set.Iic (N T) := by
    rintro _ ⟨t, ht, rfl⟩
    exact hN_mono ht.2
  exact Set.Finite.of_finite_image ((Set.finite_Iic (N T)).subset himg) hinj

private lemma exists_jumpTime_of_lt {N : ℝ≥0 → ℕ} (hN_mono : Monotone N)
    (hN_rc : ∀ t : ℝ≥0, ContinuousWithinAt N (Set.Ici t) t)
    {a b : ℝ≥0} (hab : a < b) (hNlt : N a < N b) :
    ∃ t : ℝ≥0, a < t ∧ t ≤ b ∧ 0 < t ∧ ∀ s < t, N s < N t := by
  let S : Set ℝ≥0 := {u : ℝ≥0 | a ≤ u ∧ N a < N u}
  have hSne : S.Nonempty := ⟨b, hab.le, hNlt⟩
  have hSbdd : BddBelow S := ⟨a, fun _ hu ↦ hu.1⟩
  let t : ℝ≥0 := sInf S
  have hat : a ≤ t := le_csInf hSne fun _ hu ↦ hu.1
  have htb : t ≤ b := csInf_le hSbdd ⟨hab.le, hNlt⟩
  have hNat : N a < N t := by
    by_contra hle
    rw [not_lt] at hle
    have hEq : N t = N a := le_antisymm hle (hN_mono hat)
    obtain ⟨δ, hδ, hconst⟩ := continuousWithinAt_Ici_nat_iff.mp (hN_rc t)
    have hlb : t + δ ≤ t := by
      refine le_csInf hSne fun u ⟨hau, hNu⟩ ↦ ?_
      have htu : t ≤ u := csInf_le hSbdd ⟨hau, hNu⟩
      by_contra hlt
      rw [not_le] at hlt
      rw [hconst u ⟨htu, hlt⟩, hEq] at hNu
      exact lt_irrefl _ hNu
    exact not_lt_of_ge hlb (lt_add_of_pos_right t hδ)
  have hat_lt : a < t := lt_of_le_of_ne hat fun h ↦ by rw [← h] at hNat; exact lt_irrefl _ hNat
  refine ⟨t, hat_lt, htb, bot_le.trans_lt hat_lt, fun s hst ↦ ?_⟩
  rcases lt_or_ge s a with hsa | has
  · exact (hN_mono hsa.le).trans_lt hNat
  · have hns : s ∉ S := fun hs ↦ not_le_of_gt hst (csInf_le hSbdd hs)
    have hle : N s ≤ N a := by
      by_contra hgt
      rw [not_le] at hgt
      exact hns ⟨has, hgt⟩
    exact hle.trans_lt hNat

/-- **Counting-function boundedness from convergent path with lower jumps**: if `f : ℝ≥0 → ℝ`
converges to a finite limit `L` as `t → ∞`, `c > 0`, `N : ℝ≥0 → ℕ` is monotone and
right-continuous, and at every jump time `t > 0` of `N` (where `∀ s < t, N s < N t`) the path `f`
exhibits a left-neighborhood jump of size at least `c`, then `N` is globally bounded. -/
theorem exists_bdd_of_tendsto_atTop_of_jump_lower_bound {f : ℝ≥0 → ℝ} {N : ℝ≥0 → ℕ} {L c : ℝ}
    (hf : Tendsto f atTop (𝓝 L)) (hc : 0 < c)
    (hN_mono : Monotone N) (hN_rc : ∀ t : ℝ≥0, ContinuousWithinAt N (Set.Ici t) t)
    (hjump : ∀ t : ℝ≥0, 0 < t → (∀ s < t, N s < N t) →
      ∃ s : ℝ≥0, s < t ∧ ∀ u ∈ Set.Ioo s t, c ≤ f t - f u) :
    ∃ M : ℕ, ∀ t : ℝ≥0, N t ≤ M := by
  let J : Set ℝ≥0 := {t : ℝ≥0 | 0 < t ∧ ∀ s < t, N s < N t}
  have hJfin : J.Finite :=
    finite_of_tendsto_atTop_of_lower_jump hf hc (finite_jumpTimes_inter_Iic_of_monotone hN_mono)
      fun t ht ↦ hjump t ht.1 ht.2
  obtain ⟨T, hT⟩ := hJfin.bddAbove
  refine ⟨N T, fun t ↦ ?_⟩
  rcases le_or_gt t T with htT | hTt
  · exact hN_mono htT
  · by_contra hgt
    rw [not_le] at hgt
    obtain ⟨t₀, hTt₀, _, ht₀pos, ht₀jump⟩ := exists_jumpTime_of_lt hN_mono hN_rc hTt hgt
    exact not_lt_of_ge (hT ⟨ht₀pos, ht₀jump⟩) hTt₀

/-- **Stochastic counting-function boundedness via nonnegative supermartingale convergence**: if
`V` is a nonnegative right-continuous `ℝ≥0`-indexed supermartingale on a finite measure space and
`N : ℝ≥0 → Ω → ℕ` is almost surely monotone and right-continuous with every jump time of `N`
triggering a lower jump of `V` of size at least `c > 0`, then `N` is almost surely globally
bounded. -/
theorem Supermartingale.ae_exists_bdd_of_jump_lower_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {V : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {c : ℝ}
    (hV : Supermartingale V ℱ P) (hc : 0 < c)
    (hV0 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ V t ω)
    (hVrc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (V · ω) (Set.Ici t) t)
    (hN_mono : ∀ᵐ ω ∂P, Monotone (N · ω))
    (hN_rc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (N · ω) (Set.Ici t) t)
    (hjump : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → (∀ s < t, N s ω < N t ω) →
      ∃ s : ℝ≥0, s < t ∧ ∀ u ∈ Set.Ioo s t, c ≤ V t ω - V u ω) :
    ∀ᵐ ω ∂P, ∃ M : ℕ, ∀ t : ℝ≥0, N t ω ≤ M := by
  filter_upwards [hV.ae_exists_tendsto_atTop_of_nonneg_of_rightContinuous hV0 hVrc,
    hN_mono, hN_rc, hjump] with ω ⟨_, _, hlim⟩ hmono hrc hj
  exact exists_bdd_of_tendsto_atTop_of_jump_lower_bound hlim hc hmono hrc hj

end JumpFiniteness

/-! ### Non-vacuity and sharpness witnesses on nontrivial spaces -/

section Witnesses

private lemma finite_range_nat_succ_inter_Iic (T : ℝ≥0) :
    ((Set.range fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0)) ∩ Set.Iic T).Finite := by
  refine ((Finset.range (⌊(T : ℝ)⌋₊ + 1)).finite_toSet.image
    fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0)).subset ?_
  rintro _ ⟨⟨n, rfl⟩, hnT⟩
  refine ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), rfl⟩
  have hnR : (n : ℝ) ≤ (T : ℝ) := by
    have h1 : ((n + 1 : ℕ) : ℝ) ≤ (T : ℝ) := hnT
    push_cast at h1
    linarith
  exact Nat.lt_succ_of_le (Nat.le_floor hnR)

/-- Active non-vacuity witness on the nontrivial fair-coin probability space `Bool`: there exist
non-constant processes `V`, `M`, `D : ℝ≥0 → Bool → ℝ` satisfying every hypothesis of the
local-martingale-minus-drift bridge and continuous-time supermartingale convergence theorem, with
`V 1 true ≠ V 1 false`. -/
theorem exists_nontrivial_continuousSupermartingale_localMartingale_drift :
    ∃ (P : Measure Bool) (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool))
      (V M D : ℝ≥0 → Bool → ℝ),
      IsProbabilityMeasure P ∧
      StronglyAdapted ℱ V ∧
      StronglyAdapted ℱ D ∧
      StronglyAdapted ℱ M ∧
      (∀ t ω, 0 ≤ V t ω) ∧
      (∀ t ω, ContinuousWithinAt (V · ω) (Set.Ici t) t) ∧
      (∀ ω, Monotone (D · ω) ∧ D 0 ω = 0) ∧
      (∀ t ω, V t ω + D t ω = M t ω) ∧
      Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P ∧
      Integrable (V 0) P ∧
      Supermartingale M ℱ P ∧
      Supermartingale V ℱ P ∧
      V 1 true ≠ V 1 false ∧
      (∀ᵐ ω ∂P, ∃ L : ℝ, 0 ≤ L ∧ Tendsto (V · ω) atTop (𝓝 L)) ∧
      (∀ᵐ ω ∂P, BddAbove (Set.range (D · ω))) := by
  let P : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool) :=
    Filtration.const ℝ≥0 (inferInstance : MeasurableSpace Bool) le_rfl
  let X : Bool → ℝ := fun b ↦ if b then 2 else 1
  let V : ℝ≥0 → Bool → ℝ := fun t b ↦ Real.exp (-(t : ℝ)) * X b
  let M : ℝ≥0 → Bool → ℝ := fun _ b ↦ X b
  let D : ℝ≥0 → Bool → ℝ := fun t b ↦ (1 - Real.exp (-(t : ℝ))) * X b
  have hXpos : ∀ b, 0 ≤ X b := fun b ↦ by cases b <;> norm_num [X]
  have hXint : Integrable X P := Integrable.of_finite
  have hVadp : StronglyAdapted ℱ V := fun t ↦ by
    change StronglyMeasurable (V t); exact StronglyMeasurable.of_discrete
  have hDadp : StronglyAdapted ℱ D := fun t ↦ by
    change StronglyMeasurable (D t); exact StronglyMeasurable.of_discrete
  have hMadp : StronglyAdapted ℱ M := fun t ↦ by
    change StronglyMeasurable (M t); exact StronglyMeasurable.of_discrete
  have hV0 : ∀ t b, 0 ≤ V t b := fun t b ↦ mul_nonneg (Real.exp_pos _).le (hXpos b)
  have hVrc : ∀ t b, ContinuousWithinAt (V · b) (Set.Ici t) t := fun t b ↦
    ((Real.continuous_exp.comp (continuous_neg.comp NNReal.continuous_coe)).mul
      continuous_const).continuousAt.continuousWithinAt
  have hDmono : ∀ b, Monotone (D · b) ∧ D 0 b = 0 := fun b ↦
    ⟨fun s t hst ↦ mul_le_mul_of_nonneg_right
        (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (NNReal.coe_le_coe.mpr hst))) 1)
        (hXpos b),
      by simp [D]⟩
  have hsum : ∀ t b, V t b + D t b = M t b := fun t b ↦ by dsimp only [V, D, M]; ring
  have hMmg : Martingale M ℱ P :=
    martingale_const_fun ℱ P (by change StronglyMeasurable X; exact StronglyMeasurable.of_discrete)
      hXint
  have hMloc : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P := Locally.of_prop hMmg
  have hVint0 : Integrable (V 0) P := by
    have heq : V 0 = X := by ext b; simp [V]
    rw [heq]
    exact hXint
  have hMsup : Supermartingale M ℱ P :=
    hMadp.supermartingale_of_locally_martingale_eq_add_mono (ae_of_all _ fun b t ↦ hV0 t b)
      (ae_of_all _ hDmono) (ae_of_all _ fun b t ↦ hsum t b) hMloc hVint0
  have hVsup : Supermartingale V ℱ P :=
    supermartingale_of_locally_martingale_sub_mono hVadp hDadp (ae_of_all _ fun b t ↦ hV0 t b)
      (ae_of_all _ hDmono) (ae_of_all _ fun b t ↦ hsum t b) hMloc hVint0
  have hne : V 1 true ≠ V 1 false := fun heq ↦ by
    have hmul := mul_left_cancel₀ (Real.exp_pos (-(1 : ℝ≥0) : ℝ)).ne' heq
    norm_num [X] at hmul
  exact ⟨P, ℱ, V, M, D, inferInstance, hVadp, hDadp, hMadp, hV0, hVrc, hDmono, hsum, hMloc,
    hVint0, hMsup, hVsup, hne,
    hVsup.ae_exists_tendsto_atTop_of_nonneg_of_rightContinuous (ae_of_all _ fun b t ↦ hV0 t b)
      (ae_of_all _ fun b t ↦ hVrc t b),
    ae_bddAbove_range_of_locally_martingale_sub_mono hVadp hDadp (ae_of_all _ fun b t ↦ hV0 t b)
      (ae_of_all _ hDmono) (ae_of_all _ fun b t ↦ hsum t b) hMloc hVint0⟩

/-- Sharpness witness for right-continuity in continuous-time supermartingale convergence: on the
nontrivial probability space `ℝ` with `volume.restrict (Set.Icc 0 1)`, the nonnegative
supermartingale `V t ω = 1_{fract(t) = ω}` is everywhere nonnegative and a.e. zero at every fixed
time, yet fails to converge as `t → ∞` for almost every `ω`. -/
theorem exists_nontrivial_nonneg_supermartingale_not_tendsto_atTop :
    ∃ (P : Measure ℝ) (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ))
      (V : ℝ≥0 → ℝ → ℝ),
      IsProbabilityMeasure P ∧
      Supermartingale V ℱ P ∧
      (∀ t ω, 0 ≤ V t ω) ∧
      ∀ᵐ ω ∂P, ¬ ∃ L : ℝ, Tendsto (V · ω) atTop (𝓝 L) := by
  let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hPprob : IsProbabilityMeasure P := ⟨by simp [P, Real.volume_Icc]⟩
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ) :=
    Filtration.const ℝ≥0 (inferInstance : MeasurableSpace ℝ) le_rfl
  let V : ℝ≥0 → ℝ → ℝ := fun t ω ↦ ({Int.fract (t : ℝ)} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) ω
  have hVadp : StronglyAdapted ℱ V := fun t ↦ by
    change StronglyMeasurable (V t)
    exact stronglyMeasurable_const.indicator (measurableSet_singleton _)
  have hVae0 : ∀ t : ℝ≥0, (0 : ℝ≥0 → ℝ → ℝ) t =ᵐ[P] V t := fun t ↦ by
    rw [EventuallyEq, ae_iff]
    have hsing : P {Int.fract (t : ℝ)} = 0 :=
      le_antisymm ((Measure.restrict_le_self _).trans_eq (measure_singleton _)) zero_le
    refine measure_mono_null (fun ω hω ↦ ?_) hsing
    by_contra hne
    exact hω (by simp only [V, Pi.zero_apply, Set.indicator_of_notMem hne])
  have hVsup : Supermartingale V ℱ P :=
    (martingale_zero ℝ ℱ P).supermartingale.congr hVadp hVae0
  have hV0 : ∀ t ω, 0 ≤ V t ω := fun t ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have hno_lim : ∀ᵐ ω ∂P, ¬ ∃ L : ℝ, Tendsto (V · ω) atTop (𝓝 L) := by
    have hIco : ∀ᵐ ω ∂P, ω ∈ Set.Ico (0 : ℝ) 1 := by
      have hsub : (Set.Ico (0 : ℝ) 1)ᶜ ∩ Set.Icc (0 : ℝ) 1 ⊆ {1} := by
        rintro ω ⟨hnot, h0, h1⟩
        simp only [Set.mem_compl_iff, Set.mem_Ico, not_and, not_lt] at hnot
        exact le_antisymm h1 (hnot h0)
      rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
      exact measure_mono_null hsub (measure_singleton 1)
    filter_upwards [hIco] with ω ⟨hω0, hω1⟩ ⟨L, hL⟩
    let w : ℝ≥0 := ⟨ω, hω0⟩
    have hw : (w : ℝ) = ω := rfl
    have hseq1 : Tendsto (fun n : ℕ ↦ (n : ℝ≥0) + w) atTop atTop :=
      tendsto_atTop_mono (fun _ ↦ le_self_add) tendsto_natCast_atTop_atTop
    have hval1 : (fun n : ℕ ↦ V ((n : ℝ≥0) + w) ω) = fun _ ↦ (1 : ℝ) := by
      ext n
      have hfr : Int.fract (((n : ℝ≥0) + w : ℝ≥0) : ℝ) = ω := by
        rw [NNReal.coe_add, NNReal.coe_natCast, hw, Int.fract_natCast_add,
          Int.fract_eq_self.mpr ⟨hω0, hω1⟩]
      dsimp only [V]
      rw [hfr, Set.indicator_of_mem (Set.mem_singleton ω)]
    have hL1 : L = 1 :=
      tendsto_nhds_unique (hL.comp hseq1)
        (by rw [Function.comp_def, hval1]; exact tendsto_const_nhds)
    let c : ℝ := if ω = 0 then 1 / 2 else 0
    have hc0 : 0 ≤ c := by dsimp only [c]; split_ifs <;> norm_num
    have hc1 : c < 1 := by dsimp only [c]; split_ifs <;> norm_num
    have hcne : c ≠ ω := by
      dsimp only [c]
      split_ifs with h
      · subst h; norm_num
      · exact Ne.symm h
    let cw : ℝ≥0 := ⟨c, hc0⟩
    have hcw : (cw : ℝ) = c := rfl
    have hseq0 : Tendsto (fun n : ℕ ↦ (n : ℝ≥0) + cw) atTop atTop :=
      tendsto_atTop_mono (fun _ ↦ le_self_add) tendsto_natCast_atTop_atTop
    have hval0 : (fun n : ℕ ↦ V ((n : ℝ≥0) + cw) ω) = fun _ ↦ (0 : ℝ) := by
      ext n
      have hfr : Int.fract (((n : ℝ≥0) + cw : ℝ≥0) : ℝ) = c := by
        rw [NNReal.coe_add, NNReal.coe_natCast, hcw, Int.fract_natCast_add,
          Int.fract_eq_self.mpr ⟨hc0, hc1⟩]
      dsimp only [V]
      rw [hfr, Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hcne.symm)]
    have hL0 : L = 0 :=
      tendsto_nhds_unique (hL.comp hseq0)
        (by rw [Function.comp_def, hval0]; exact tendsto_const_nhds)
    linarith
  exact ⟨P, ℱ, V, hPprob, hVsup, hV0, hno_lim⟩

/-- Sharpness witness for convergence in `MeasureTheory.finite_of_tendsto_atTop_of_lower_jump`:
dropping `Tendsto f atTop (𝓝 L)` allows an infinite locally finite set of unit lower jumps. -/
theorem exists_infinite_lower_jump_not_tendsto_atTop :
    ∃ (f : ℝ≥0 → ℝ) (J : Set ℝ≥0),
      (∀ T : ℝ≥0, (J ∩ Set.Iic T).Finite) ∧
      (∀ t ∈ J, ∃ s : ℝ≥0, s < t ∧ ∀ u ∈ Set.Ioo s t, (1 : ℝ) ≤ f t - f u) ∧
      (¬ ∃ L : ℝ, Tendsto f atTop (𝓝 L)) ∧
      J.Infinite := by
  classical
  let J : Set ℝ≥0 := Set.range fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0)
  let f : ℝ≥0 → ℝ := J.indicator fun _ ↦ (1 : ℝ)
  have hjump : ∀ t ∈ J, ∃ s : ℝ≥0, s < t ∧ ∀ u ∈ Set.Ioo s t, (1 : ℝ) ≤ f t - f u := by
    rintro _ ⟨n, rfl⟩
    refine ⟨(n : ℝ≥0), Nat.cast_lt.mpr (Nat.lt_succ_self n), fun u ⟨hu1, hu2⟩ ↦ ?_⟩
    have hu_not : u ∉ J := by
      rintro ⟨m, rfl⟩
      have h1 : n < m + 1 := Nat.cast_lt.mp hu1
      have h2 : m + 1 < n + 1 := Nat.cast_lt.mp hu2
      omega
    have hmem : ((n + 1 : ℕ) : ℝ≥0) ∈ J := ⟨n, rfl⟩
    dsimp only [f]
    rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hu_not]
    norm_num
  have hnolim : ¬ ∃ L : ℝ, Tendsto f atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have hL1 : L = 1 :=
      tendsto_nhds_unique (hL.comp h1) (by
        have heq : (f ∘ fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0)) = fun _ ↦ (1 : ℝ) := by
          ext n
          have hmem : ((n + 1 : ℕ) : ℝ≥0) ∈ J := ⟨n, rfl⟩
          change J.indicator (fun _ ↦ (1 : ℝ)) ((n + 1 : ℕ) : ℝ≥0) = 1
          exact Set.indicator_of_mem hmem _
        rw [heq]
        exact tendsto_const_nhds)
    have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ≥0) + 1 / 2) atTop atTop :=
      tendsto_atTop_mono (fun _ ↦ le_self_add) tendsto_natCast_atTop_atTop
    have hL0 : L = 0 :=
      tendsto_nhds_unique (hL.comp h2) (by
        have heq : (f ∘ fun n : ℕ ↦ (n : ℝ≥0) + 1 / 2) = fun _ ↦ (0 : ℝ) := by
          ext n
          change J.indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ≥0) + 1 / 2) = 0
          refine Set.indicator_of_notMem ?_ _
          rintro ⟨m, hm⟩
          have hR : ((m + 1 : ℕ) : ℝ) = (n : ℝ) + 1 / 2 := by
            have := congr_arg ((↑) : ℝ≥0 → ℝ) hm
            simpa using this
          have h2eq : (2 * (m + 1) : ℤ) = (2 * n + 1 : ℤ) := by
            exact_mod_cast (by linarith : (2 * ((m + 1 : ℕ) : ℝ)) = 2 * (n : ℝ) + 1)
          omega
        rw [heq]
        exact tendsto_const_nhds)
    linarith
  have hinf : J.Infinite := Set.infinite_range_of_injective fun i j h ↦ by
    have : i + 1 = j + 1 := Nat.cast_injective h
    omega
  exact ⟨f, J, finite_range_nat_succ_inter_Iic, hjump, hnolim, hinf⟩

/-- Sharpness witness for strict positivity `0 < c` in
`MeasureTheory.finite_of_tendsto_atTop_of_lower_jump`: at `c = 0`, even the constant path `0`
admits an infinite locally finite set satisfying the zero-threshold lower-jump condition. -/
theorem exists_infinite_lower_jump_zero_threshold :
    ∃ (f : ℝ≥0 → ℝ) (J : Set ℝ≥0),
      Tendsto f atTop (𝓝 0) ∧
      (∀ T : ℝ≥0, (J ∩ Set.Iic T).Finite) ∧
      (∀ t ∈ J, ∃ s : ℝ≥0, s < t ∧ ∀ u ∈ Set.Ioo s t, (0 : ℝ) ≤ f t - f u) ∧
      J.Infinite := by
  let J : Set ℝ≥0 := Set.range fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0)
  refine ⟨fun _ ↦ 0, J, tendsto_const_nhds, finite_range_nat_succ_inter_Iic, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨(n : ℝ≥0), Nat.cast_lt.mpr (Nat.lt_succ_self n), fun _ _ ↦ by norm_num⟩
  · exact Set.infinite_range_of_injective fun i j h ↦ by
      have : i + 1 = j + 1 := Nat.cast_injective h
      omega

/-- Sharpness witness for right-continuity of `N` in
`MeasureTheory.exists_bdd_of_tendsto_atTop_of_jump_lower_bound`: the left-continuous ceiling
function `N t = ⌈(t : ℝ)⌉₊` is monotone with `N 0 = 0` and has no strict jump times
`0 < t ∧ ∀ s < t, N s < N t`, yet is unbounded. -/
theorem exists_unbounded_monotone_nat_not_rightContinuous :
    ∃ N : ℝ≥0 → ℕ,
      Monotone N ∧
      N 0 = 0 ∧
      (∀ t : ℝ≥0, 0 < t → ¬ ∀ s < t, N s < N t) ∧
      ∀ M : ℕ, ∃ t : ℝ≥0, M < N t := by
  let N : ℝ≥0 → ℕ := fun t ↦ ⌈(t : ℝ)⌉₊
  refine ⟨N, fun _ _ hst ↦ Nat.ceil_mono (NNReal.coe_le_coe.mpr hst), by simp [N],
    fun t ht hall ↦ ?_, fun M ↦ ⟨((M + 1 : ℕ) : ℝ≥0), ?_⟩⟩
  · have hNt_pos : 0 < N t := Nat.ceil_pos.mpr (NNReal.coe_pos.mpr ht)
    have hlt : ((N t - 1 : ℕ) : ℝ) < (t : ℝ) :=
      Nat.lt_ceil.mp (Nat.sub_lt hNt_pos zero_lt_one)
    let s : ℝ≥0 := ⟨((N t - 1 : ℕ) : ℝ) + ((t : ℝ) - ((N t - 1 : ℕ) : ℝ)) / 2,
      by linarith [Nat.cast_nonneg (α := ℝ) (N t - 1)]⟩
    have hs : (s : ℝ) = ((N t - 1 : ℕ) : ℝ) + ((t : ℝ) - ((N t - 1 : ℕ) : ℝ)) / 2 := rfl
    have hst : s < t := NNReal.coe_lt_coe.mp (by rw [hs]; linarith)
    have hNs : N t ≤ N s := by
      have hgt : N t - 1 < N s := Nat.lt_ceil.mpr (by rw [hs]; linarith)
      omega
    exact not_lt_of_ge hNs (hall s hst)
  · dsimp only [N]
    rw [NNReal.coe_natCast, Nat.ceil_natCast]
    exact Nat.lt_succ_self M

end Witnesses

end MeasureTheory

end
