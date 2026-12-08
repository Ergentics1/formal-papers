module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.LimitProcess
public import TauCeti.Probability.Martingale.MaximalInequality.Lp

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Martingale.OptionalStopping
import TauCeti.MeasureTheory.Function.ConditionalExpectation.UniformIntegrable
import TauCeti.MeasureTheory.Function.DeLaValleePoussin
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Probability.Martingale.Basic

/-!
# Convex Compositions of Martingales and Doob's `L^p` Maximal Inequalities

This module develops convex preservation principles for martingales and submartingales on general
preordered filtrations, the layer-cake transference principle from event-refined tail bounds to
`L^p` moments, Doob's sharp `L^p` maximal inequalities for nonnegative submartingales and
Banach-valued martingales, and uniform `L^p` integrability and `L^p` convergence for `L^p`-bounded
discrete-time martingales (`1 < p < ∞`).

1. **Convex and monotone convex compositions**: composing a Banach-valued martingale with a
   continuous convex (resp. concave) scalar functional yields a submartingale (resp.
   supermartingale) via conditional Jensen's inequality; composing a real-valued submartingale
   with a nondecreasing convex function on `ℝ` yields a submartingale (continuity on `ℝ` is
   deduced automatically from convexity). As corollaries, we obtain positive-part, call-excess,
   upper-truncation, and `L^p` power / norm-power submartingales.
2. **Layer-cake `L^p` transference**: for any measure `μ`, exponent `1 < p < ∞`, and
   a.e.-nonnegative `U, V ∈ L^p(μ)` satisfying the event-refined tail bound
   `ε * μ {ε ≤ U} ≤ ∫_{ε ≤ U} V dμ`, Cavalieri's layer-cake formula on `μ` and on
   `μ.withDensity V` combined with Hölder's inequality yields
   `‖U‖_{L^p(μ)} ≤ (p / (p - 1)) ‖V‖_{L^p(μ)}` and
   `∫ U^p dμ ≤ (p / (p - 1))^p ∫ V^p dμ`.
3. **Doob's `L^p` maximal inequality and `L^p` martingale convergence**: combining Mathlib's
   event-refined `MeasureTheory.maximal_ineq` with the layer-cake transference gives Doob's `L^p`
   maximal inequalities on `partialSups` for nonnegative submartingales and Banach-valued
   martingales; combining de la Vallée Poussin uniform integrability, `TauCeti`'s conditional
   `L^p` uniform integrability, and Vitali's convergence theorem gives uniform `L^p` integrability,
   almost-sure and `L^p` convergence, and closure `X_n =ᵐ[μ] μ[X_∞ | ℱ_n]` for `L^p`-bounded
   martingales (`1 < p < ∞`).
4. **Non-vacuity and sharpness witnesses**: explicit Rademacher fair-coin probability witnesses on
   `ℝ` verifying that convex composition strictly turns a non-constant martingale into a
   submartingale that is not a martingale, and witnessing Doob's `L^p` maximal inequality and
   `L^p`-bounded martingale convergence non-vacuously.

## Main declarations

* `MeasureTheory.Martingale.submartingale_convex_comp`,
  `MeasureTheory.Martingale.supermartingale_concave_comp`: continuous convex / concave scalar
  compositions of Banach-valued martingales.
* `MeasureTheory.Submartingale.submartingale_convex_mono_comp`,
  `MeasureTheory.Supermartingale.supermartingale_concave_mono_comp`: nondecreasing convex / concave
  compositions of real-valued submartingales and supermartingales.
* `MeasureTheory.Submartingale.posPart`, `MeasureTheory.Submartingale.max_sub_const`,
  `MeasureTheory.Supermartingale.min_const`, `MeasureTheory.Submartingale.posPart_rpow`,
  `MeasureTheory.Submartingale.rpow_of_memLp`,
  `MeasureTheory.Martingale.norm_rpow_of_memLp`: positive-part,
  call-excess, upper-truncation, and `L^p` power submartingales.
* `MeasureTheory.eLpNorm_ofReal_le_of_mul_measure_ge_le_setIntegral`,
  `MeasureTheory.eLpNorm_le_of_mul_measure_ge_le_setIntegral`,
  `MeasureTheory.integral_rpow_le_of_mul_measure_ge_le_setIntegral`,
  `MeasureTheory.eLpNorm_ofReal_le_of_mul_measureReal_ge_le_setIntegral`,
  `MeasureTheory.integral_rpow_le_of_mul_measureReal_ge_le_setIntegral`: general layer-cake
  transference from event-refined tail bounds to `L^p` norms and moments.
* `MeasureTheory.Submartingale.memLp_partialSups`,
  `MeasureTheory.Submartingale.mul_measure_partialSups_ge_le_setIntegral`,
  `MeasureTheory.Submartingale.eLpNorm_ofReal_partialSups_le`: Doob's `L^p` maximal inequalities
  for a.e.-nonnegative discrete-time submartingales (re-exporting the `eLpNorm` and Bochner moment
  forms from `TauCeti.Probability.Martingale.MaximalInequality.Lp`).
* `MeasureTheory.Martingale.memLp_partialSups_norm`,
  `MeasureTheory.Martingale.eLpNorm_ofReal_partialSups_norm_le`: Doob's `L^p` maximal inequalities
  for Banach-valued martingales (re-exporting the `eLpNorm` and Bochner moment forms from
  `TauCeti.Probability.Martingale.MaximalInequality.Lp`).
* `MeasureTheory.Martingale.memLp_limitProcess_of_eLpNorm_bdd`,
  `MeasureTheory.Martingale.ae_tendsto_limitProcess_of_eLpNorm_bdd`,
  `MeasureTheory.Martingale.ae_eq_condExp_limitProcess_of_eLpNorm_bdd`,
  `MeasureTheory.Martingale.uniformIntegrable_of_eLpNorm_bdd`,
  `MeasureTheory.Martingale.tendsto_eLpNorm_limitProcess_of_eLpNorm_bdd`: `L^p` martingale
  convergence and closure for `L^p`-bounded real martingales (`1 < p < ∞`).
* `MeasureTheory.exists_martingale_sq_submartingale_not_martingale`,
  `MeasureTheory.exists_nontrivial_martingale_eLpNorm_bdd_and_maximal`: non-vacuity and strict
  submartingale witnesses on a nontrivial probability space.
-/

public section

noncomputable section

open Filter Set
open scoped NNReal ENNReal Topology

namespace MeasureTheory

/-! ### Convex and monotone convex compositions of martingales and submartingales -/

section BanachConvexComp

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Preorder ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ι mΩ} [SigmaFiniteFiltration μ ℱ]
  {X : ι → Ω → E} {φ ψ : E → ℝ}

/-- Composing a Banach-valued martingale with a continuous convex real-valued functional yields a
real-valued submartingale whenever each composite random variable is integrable. -/
theorem Martingale.submartingale_convex_comp
    (hX : Martingale X ℱ μ) (hφ_cvx : ConvexOn ℝ Set.univ φ) (hφ_cont : Continuous φ)
    (hint : ∀ t, Integrable (φ ∘ X t) μ) :
    Submartingale (fun t ↦ φ ∘ X t) ℱ μ := by
  refine ⟨fun t ↦ hφ_cont.comp_stronglyMeasurable (hX.stronglyMeasurable t),
    fun s t hst ↦ ?_, hint⟩
  have hj := _root_.ConvexOn.map_condExp_le_univ (ℱ.le s) hφ_cvx hφ_cont.lowerSemicontinuous
    (hX.integrable t) (hint t)
  filter_upwards [hX.condExp_ae_eq hst, hj] with ω hω hjω
  simpa only [Function.comp_apply, hω] using hjω

/-- Composing a Banach-valued martingale with a continuous concave real-valued functional yields a
real-valued supermartingale whenever each composite random variable is integrable. -/
theorem Martingale.supermartingale_concave_comp
    (hX : Martingale X ℱ μ) (hψ_conc : ConcaveOn ℝ Set.univ ψ) (hψ_cont : Continuous ψ)
    (hint : ∀ t, Integrable (ψ ∘ X t) μ) :
    Supermartingale (fun t ↦ ψ ∘ X t) ℱ μ := by
  have hsub : Submartingale (fun t ↦ (-ψ) ∘ X t) ℱ μ :=
    hX.submartingale_convex_comp hψ_conc.neg hψ_cont.neg (fun t ↦ (hint t).neg)
  simpa only [Pi.neg_def, Function.comp_def, neg_neg] using hsub.neg

end BanachConvexComp

section RealConvexMonoComp

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Preorder ι]
  {ℱ : Filtration ι mΩ}

/-- Composing a real-valued submartingale with a nondecreasing convex function on `ℝ` yields a
submartingale whenever each composite random variable is integrable. Continuity of `φ` is deduced
automatically from convexity on the open real line. -/
theorem Submartingale.submartingale_convex_mono_comp [SigmaFiniteFiltration μ ℱ]
    {Y : ι → Ω → ℝ} {φ : ℝ → ℝ}
    (hY : Submartingale Y ℱ μ) (hφ_cvx : ConvexOn ℝ Set.univ φ) (hφ_mono : Monotone φ)
    (hint : ∀ t, Integrable (φ ∘ Y t) μ) :
    Submartingale (fun t ↦ φ ∘ Y t) ℱ μ := by
  have hφ_cont : Continuous φ := continuousOn_univ.mp (hφ_cvx.continuousOn isOpen_univ)
  refine ⟨fun t ↦ hφ_cont.comp_stronglyMeasurable (hY.stronglyMeasurable t),
    fun s t hst ↦ ?_, hint⟩
  have hj := _root_.ConvexOn.map_condExp_le_univ (ℱ.le s) hφ_cvx hφ_cont.lowerSemicontinuous
    (hY.integrable t) (hint t)
  filter_upwards [hY.ae_le_condExp hst, hj] with ω hle hjω
  exact (hφ_mono hle).trans hjω

/-- Composing a real-valued supermartingale with a nondecreasing concave function on `ℝ` yields a
supermartingale whenever each composite random variable is integrable. -/
theorem Supermartingale.supermartingale_concave_mono_comp [SigmaFiniteFiltration μ ℱ]
    {Z : ι → Ω → ℝ} {ψ : ℝ → ℝ}
    (hZ : Supermartingale Z ℱ μ) (hψ_conc : ConcaveOn ℝ Set.univ ψ) (hψ_mono : Monotone ψ)
    (hint : ∀ t, Integrable (ψ ∘ Z t) μ) :
    Supermartingale (fun t ↦ ψ ∘ Z t) ℱ μ := by
  have hψ_cont : Continuous ψ :=
    continuous_neg_iff.mp (continuousOn_univ.mp (hψ_conc.neg.continuousOn isOpen_univ))
  refine ⟨fun t ↦ hψ_cont.comp_stronglyMeasurable (hZ.stronglyMeasurable t),
    fun s t hst ↦ ?_, hint⟩
  have hj := _root_.ConcaveOn.condExp_map_le_univ (ℱ.le s) hψ_conc hψ_cont.upperSemicontinuous
    (hZ.integrable t) (hint t)
  filter_upwards [hZ.condExp_ae_le hst, hj] with ω hle hjω
  exact hjω.trans (hψ_mono hle)

/-- The positive-part process `t ↦ ω ↦ max (Y t ω) 0` of a real-valued submartingale is a
nonnegative submartingale, without any finiteness assumption on `μ`. -/
theorem Submartingale.posPart {Y : ι → Ω → ℝ} (hY : Submartingale Y ℱ μ) :
    Submartingale (fun t ω ↦ max (Y t ω) 0) ℱ μ :=
  hY.sup (martingale_zero ℝ ℱ μ).submartingale

/-- On a finite measure space, the call-excess process `t ↦ ω ↦ max (Y t ω - c) 0` of a
real-valued submartingale above any real threshold `c` is a submartingale. -/
theorem Submartingale.max_sub_const [IsFiniteMeasure μ] {Y : ι → Ω → ℝ}
    (hY : Submartingale Y ℱ μ) (c : ℝ) :
    Submartingale (fun t ω ↦ max (Y t ω - c) 0) ℱ μ :=
  (hY.sub_martingale (martingale_const ℱ μ c)).posPart

/-- On a finite measure space, truncating a real-valued supermartingale above at a constant `c`
via `t ↦ ω ↦ min (Z t ω) c` yields a supermartingale. -/
theorem Supermartingale.min_const [IsFiniteMeasure μ] {Z : ι → Ω → ℝ}
    (hZ : Supermartingale Z ℱ μ) (c : ℝ) :
    Supermartingale (fun t ω ↦ min (Z t ω) c) ℱ μ := by
  have hsub : Submartingale (fun t ω ↦ max (-Z t ω) (-c)) ℱ μ :=
    hZ.neg.sup (martingale_const ℱ μ (-c)).submartingale
  have heq : (fun t ω ↦ -max (-Z t ω) (-c)) = fun t ω ↦ min (Z t ω) c := by
    ext t ω
    rcases le_total (Z t ω) c with h | h
    · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
    · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]
  simpa only [Pi.neg_def, heq] using hsub.neg

private lemma convexOn_univ_max_zero_rpow {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun u : ℝ ↦ max u 0 ^ p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hp0 : 0 ≤ p := by linarith
  have hmax : max (a * x + b * y) 0 ≤ a * max x 0 + b * max y 0 := by
    refine max_le ?_ (by positivity)
    linarith [mul_le_mul_of_nonneg_left (le_max_left x 0) ha,
      mul_le_mul_of_nonneg_left (le_max_left y 0) hb]
  exact (Real.rpow_le_rpow (le_max_right _ 0) hmax hp0).trans
    ((convexOn_rpow hp).2 (mem_Ici.mpr (le_max_right x 0))
      (mem_Ici.mpr (le_max_right y 0)) ha hb hab)

private lemma monotone_max_zero_rpow {p : ℝ} (hp : 0 ≤ p) :
    Monotone (fun u : ℝ ↦ max u 0 ^ p) :=
  fun x _ hxy ↦ Real.rpow_le_rpow (le_max_right x 0) (max_le_max_right 0 hxy) hp

/-- For every real exponent `p ≥ 1` and real-valued submartingale `Y` whose marginals belong to
`L^p(μ)`, the truncated power process `t ↦ ω ↦ max (Y t ω) 0 ^ p` is a submartingale. -/
theorem Submartingale.posPart_rpow [SigmaFiniteFiltration μ ℱ] {Y : ι → Ω → ℝ} {p : ℝ}
    (hY : Submartingale Y ℱ μ) (hp : 1 ≤ p)
    (hLp : ∀ t, MemLp (Y t) (ENNReal.ofReal p) μ) :
    Submartingale (fun t ω ↦ max (Y t ω) 0 ^ p) ℱ μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  refine hY.submartingale_convex_mono_comp (convexOn_univ_max_zero_rpow hp)
    (monotone_max_zero_rpow hp0.le) fun t ↦ ?_
  have hposLp : MemLp (fun ω ↦ max (Y t ω) 0) (ENNReal.ofReal p) μ := (hLp t).sup MemLp.zero
  simpa only [Function.comp_def, Real.norm_of_nonneg (le_max_right _ (0 : ℝ)),
    ENNReal.toReal_ofReal hp0.le] using
    (integrable_norm_rpow_iff hposLp.aestronglyMeasurable hq0 ENNReal.ofReal_ne_top).mpr hposLp

/-- For every real exponent `p ≥ 1` and a.e.-nonnegative real-valued submartingale `Y` whose
marginals belong to `L^p(μ)`, the power process `t ↦ ω ↦ Y t ω ^ p` is a submartingale. -/
theorem Submartingale.rpow_of_memLp [SigmaFiniteFiltration μ ℱ] {Y : ι → Ω → ℝ} {p : ℝ}
    (hY : Submartingale Y ℱ μ) (hpos : ∀ t, 0 ≤ᵐ[μ] Y t) (hp : 1 ≤ p)
    (hLp : ∀ t, MemLp (Y t) (ENNReal.ofReal p) μ) :
    Submartingale (fun t ω ↦ Y t ω ^ p) ℱ μ := by
  refine (hY.posPart_rpow hp hLp).congr
    (fun t ↦ ((hY.stronglyMeasurable t).measurable.pow_const p).stronglyMeasurable) fun t ↦ ?_
  filter_upwards [hpos t] with ω hω
  have hω' : 0 ≤ Y t ω := hω
  change max (Y t ω) 0 ^ p = Y t ω ^ p
  rw [max_eq_left hω']

end RealConvexMonoComp

/-- For every real exponent `p ≥ 1` and Banach-valued martingale `X` whose marginals belong to
`L^p(μ)`, the norm-power process `t ↦ ω ↦ ‖X t ω‖ ^ p` is a submartingale. -/
theorem Martingale.norm_rpow_of_memLp {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [Preorder ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ι mΩ} [SigmaFiniteFiltration μ ℱ] {X : ι → Ω → E} {p : ℝ}
    (hX : Martingale X ℱ μ) (hp : 1 ≤ p)
    (hLp : ∀ t, MemLp (X t) (ENNReal.ofReal p) μ) :
    Submartingale (fun t ω ↦ ‖X t ω‖ ^ p) ℱ μ :=
  hX.norm.rpow_of_memLp (fun _ ↦ .of_forall fun _ ↦ norm_nonneg _) hp fun t ↦ (hLp t).norm

/-! ### Layer-cake transference from event-refined tail bounds to `L^p` moments -/

section LayercakeTransference

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma lintegral_ofReal_rpow_le_aux {U V : Ω → ℝ} {p : ℝ} (hp : 1 < p)
    (hU_meas : Measurable U) (hV_meas : Measurable V) (hU_nn : 0 ≤ U)
    (hU_top : ∫⁻ ω, ENNReal.ofReal (U ω) ^ p ∂μ ≠ ∞)
    (htail : ∀ t > 0, ENNReal.ofReal t * μ {ω | t ≤ U ω} ≤
      ∫⁻ ω in {ω | t ≤ U ω}, ENNReal.ofReal (V ω) ∂μ) :
    (∫⁻ ω, ENNReal.ofReal (U ω) ^ p ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (p / (p - 1)) * (∫⁻ ω, ENNReal.ofReal (V ω) ^ p ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let ν : Measure Ω := μ.withDensity (fun ω ↦ ENNReal.ofReal (V ω))
  let g : ℝ → ℝ := fun t ↦ p * t ^ (p - 2)
  have hg_nn : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ g t := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact mul_nonneg hp0.le (Real.rpow_nonneg (mem_Ioi.mp ht).le (p - 2))
  have hg_int : ∀ t > 0, IntervalIntegrable g volume 0 t :=
    fun _ _ ↦ (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 2)).const_mul p
  have hprim : ∀ x : ℝ, 0 ≤ x → ∫ t in 0..x, g t = (p / (p - 1)) * x ^ (p - 1) := by
    intro x _
    simp only [g, intervalIntegral.integral_const_mul]
    rw [integral_rpow (Or.inl (by linarith : -1 < p - 2))]
    have hsub : p - 2 + 1 = p - 1 := by ring
    rw [hsub, Real.zero_rpow hp1.ne', sub_zero]
    ring
  have hstep1 : ∫⁻ ω, ENNReal.ofReal (U ω) ^ p ∂μ ≤
      ENNReal.ofReal (p / (p - 1)) *
        ∫⁻ ω, ENNReal.ofReal (V ω) * ENNReal.ofReal (U ω) ^ (p - 1) ∂μ := by
    calc
      ∫⁻ ω, ENNReal.ofReal (U ω) ^ p ∂μ
          = ∫⁻ ω, ENNReal.ofReal (U ω ^ p) ∂μ :=
            lintegral_congr fun ω ↦ ENNReal.ofReal_rpow_of_nonneg (hU_nn ω) hp0.le
      _ = ENNReal.ofReal p *
            ∫⁻ t in Ioi (0 : ℝ), μ {ω | t ≤ U ω} * ENNReal.ofReal (t ^ (p - 1)) :=
          lintegral_rpow_eq_lintegral_meas_le_mul μ (.of_forall hU_nn) hU_meas.aemeasurable hp0
      _ = ∫⁻ t in Ioi (0 : ℝ),
            (ENNReal.ofReal t * μ {ω | t ≤ U ω}) * ENNReal.ofReal (g t) := by
          rw [← lintegral_const_mul'' (ENNReal.ofReal p)]
          · refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
            have ht0 : 0 < t := mem_Ioi.mp ht
            have hrpow : t ^ (p - 1) = t * t ^ (p - 2) := by
              have h1 : p - 1 = 1 + (p - 2) := by ring
              rw [h1, Real.rpow_add ht0, Real.rpow_one]
            simp only [g, hrpow, ENNReal.ofReal_mul ht0.le, ENNReal.ofReal_mul hp0.le]
            ring
          · exact ((Antitone.measurable fun _ _ hst ↦
              measure_mono fun _ h ↦ hst.trans h).mul
              (measurable_id.pow_const (p - 1)).ennreal_ofReal).aemeasurable
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), ν {ω | t ≤ U ω} * ENNReal.ofReal (g t) := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
          gcongr
          rw [withDensity_apply _ (measurableSet_le measurable_const hU_meas)]
          exact htail t (mem_Ioi.mp ht)
      _ = ∫⁻ ω, ENNReal.ofReal (∫ t in 0..U ω, g t) ∂ν :=
          (lintegral_comp_eq_lintegral_meas_le_mul ν (.of_forall hU_nn) hU_meas.aemeasurable
            hg_int hg_nn).symm
      _ = ENNReal.ofReal (p / (p - 1)) *
            ∫⁻ ω, ENNReal.ofReal (V ω) * ENNReal.ofReal (U ω) ^ (p - 1) ∂μ := by
          have hmeas_inner : Measurable (fun ω ↦ ENNReal.ofReal (∫ t in 0..U ω, g t)) := by
            have hcongr : (fun ω ↦ ENNReal.ofReal (∫ t in 0..U ω, g t)) =
                fun ω ↦ ENNReal.ofReal ((p / (p - 1)) * U ω ^ (p - 1)) := by
              ext ω; rw [hprim (U ω) (hU_nn ω)]
            rw [hcongr]
            exact ((hU_meas.pow_const (p - 1)).const_mul (p / (p - 1))).ennreal_ofReal
          change ∫⁻ ω, ENNReal.ofReal (∫ t in 0..U ω, g t) ∂(μ.withDensity fun ω ↦
            ENNReal.ofReal (V ω)) = _
          rw [lintegral_withDensity_eq_lintegral_mul _ hV_meas.ennreal_ofReal hmeas_inner]
          have hq_nn : 0 ≤ p / (p - 1) := div_nonneg hp0.le hp1.le
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun ω ↦ ?_
          dsimp only [Pi.mul_apply]
          rw [hprim (U ω) (hU_nn ω), ENNReal.ofReal_mul hq_nn,
            ← ENNReal.ofReal_rpow_of_nonneg (hU_nn ω) hp1.le]
          ring
  let q := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hholder := ENNReal.lintegral_mul_rpow_le_lintegral_rpow_mul_lintegral_rpow (μ := μ) hpq
    hV_meas.ennreal_ofReal.aemeasurable hU_meas.ennreal_ofReal.aemeasurable
  set IU := ∫⁻ ω, ENNReal.ofReal (U ω) ^ p ∂μ
  set IV := ∫⁻ ω, ENNReal.ofReal (V ω) ^ p ∂μ
  by_cases hIU0 : IU = 0
  · rw [hIU0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0)]
    exact bot_le
  have hIU_split : IU = IU ^ (1 / p) * IU ^ (1 / q) := by
    rw [← ENNReal.rpow_add _ _ hIU0 hU_top, one_div, one_div, hpq.inv_add_inv_eq_one,
      ENNReal.rpow_one]
  have hcomb : IU ^ (1 / p) * IU ^ (1 / q) ≤
      (ENNReal.ofReal (p / (p - 1)) * IV ^ (1 / p)) * IU ^ (1 / q) := by
    rw [← hIU_split, mul_assoc]
    exact hstep1.trans (mul_right_mono hholder)
  exact (ENNReal.mul_le_mul_iff_left (by simp [hIU0, hU_top])
    (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hpq.symm.pos.le) hU_top)).mp hcomb

/-- **Layer-cake `L^p` norm transference (`ℝ` exponent).** For any measure `μ`, real exponent
`p > 1`, and a.e.-nonnegative functions `U, V ∈ L^p(μ)` satisfying the event-refined tail bound
`ε * μ {ε ≤ U} ≤ ENNReal.ofReal (∫_{ε ≤ U} V dμ)` for all `ε : ℝ≥0`, we have
`eLpNorm U (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (p / (p - 1)) * eLpNorm V (ENNReal.ofReal p) μ`. -/
theorem eLpNorm_ofReal_le_of_mul_measure_ge_le_setIntegral {U V : Ω → ℝ} {p : ℝ} (hp : 1 < p)
    (hU_nn : 0 ≤ᵐ[μ] U) (hV_nn : 0 ≤ᵐ[μ] V)
    (hU_Lp : MemLp U (ENNReal.ofReal p) μ) (hV_Lp : MemLp V (ENNReal.ofReal p) μ)
    (htail : ∀ ε : ℝ≥0, (ε : ℝ≥0∞) * μ {ω | (ε : ℝ) ≤ U ω} ≤
      ENNReal.ofReal (∫ ω in {ω | (ε : ℝ) ≤ U ω}, V ω ∂μ)) :
    eLpNorm U (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm V (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  have hU_aem : AEMeasurable U μ := hU_Lp.aestronglyMeasurable.aemeasurable
  have hV_aem : AEMeasurable V μ := hV_Lp.aestronglyMeasurable.aemeasurable
  let U' : Ω → ℝ := fun ω ↦ max (hU_aem.mk U ω) 0
  let V' : Ω → ℝ := fun ω ↦ max (hV_aem.mk V ω) 0
  have hU'_meas : Measurable U' := hU_aem.measurable_mk.max measurable_const
  have hV'_meas : Measurable V' := hV_aem.measurable_mk.max measurable_const
  have hU'_nn : 0 ≤ U' := fun _ ↦ le_max_right _ 0
  have hV'_nn : 0 ≤ V' := fun _ ↦ le_max_right _ 0
  have hUU' : U =ᵐ[μ] U' := by
    filter_upwards [hU_aem.ae_eq_mk, hU_nn] with ω h1 h2
    have h2' : 0 ≤ U ω := h2
    change U ω = max (hU_aem.mk U ω) 0
    rw [← h1, max_eq_left h2']
  have hVV' : V =ᵐ[μ] V' := by
    filter_upwards [hV_aem.ae_eq_mk, hV_nn] with ω h1 h2
    have h2' : 0 ≤ V ω := h2
    change V ω = max (hV_aem.mk V ω) 0
    rw [← h1, max_eq_left h2']
  have hnorm_eq : ∀ {W : Ω → ℝ}, 0 ≤ W → Measurable W →
      eLpNorm W (ENNReal.ofReal p) μ = (∫⁻ ω, ENNReal.ofReal (W ω) ^ p ∂μ) ^ (1 / p) := by
    intro W hW_nn hW_meas
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top
      hW_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    congr 2 with ω
    rw [Real.eNorm_of_nonneg (hW_nn ω)]
  have hU'_top : ∫⁻ ω, ENNReal.ofReal (U' ω) ^ p ∂μ ≠ ∞ := by
    have hlt := (hU_Lp.ae_eq hUU').eLpNorm_lt_top
    rw [hnorm_eq hU'_nn hU'_meas] at hlt
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0)] at hlt
    exact lt_irrefl ∞ hlt
  have htail' : ∀ t > 0, ENNReal.ofReal t * μ {ω | t ≤ U' ω} ≤
      ∫⁻ ω in {ω | t ≤ U' ω}, ENNReal.ofReal (V' ω) ∂μ := by
    intro t ht
    let ε : ℝ≥0 := ⟨t, ht.le⟩
    have hset : ({ω | t ≤ U ω} : Set Ω) =ᵐ[μ] {ω | t ≤ U' ω} :=
      eventuallyEqSet_iff.mpr (hUU'.mono fun ω hω ↦ by simp only [mem_ofPred_eq, hω])
    have heq_int : ∫ ω in {ω | t ≤ U ω}, V ω ∂μ = ∫ ω in {ω | t ≤ U' ω}, V' ω ∂μ := by
      rw [setIntegral_congr_set hset]
      exact setIntegral_congr_ae (measurableSet_le measurable_const hU'_meas)
        (hVV'.mono fun _ hω _ ↦ hω)
    have hle_lint : ENNReal.ofReal (∫ ω in {ω | t ≤ U' ω}, V' ω ∂μ) ≤
        ∫⁻ ω in {ω | t ≤ U' ω}, ENNReal.ofReal (V' ω) ∂μ := by
      by_cases hint : IntegrableOn V' {ω | t ≤ U' ω} μ
      · exact (ofReal_integral_eq_lintegral_ofReal hint (.of_forall hV'_nn)).le
      · simp [integral_undef hint]
    calc
      ENNReal.ofReal t * μ {ω | t ≤ U' ω}
          = (ε : ℝ≥0∞) * μ {ω | (ε : ℝ) ≤ U ω} := by
            rw [measure_congr hset.symm, ENNReal.ofReal_eq_coe_nnreal ht.le]; rfl
      _ ≤ ENNReal.ofReal (∫ ω in {ω | (ε : ℝ) ≤ U ω}, V ω ∂μ) := htail ε
      _ = ENNReal.ofReal (∫ ω in {ω | t ≤ U' ω}, V' ω ∂μ) := by rw [← heq_int]; rfl
      _ ≤ ∫⁻ ω in {ω | t ≤ U' ω}, ENNReal.ofReal (V' ω) ∂μ := hle_lint
  rw [eLpNorm_congr_ae hUU', eLpNorm_congr_ae hVV', hnorm_eq hU'_nn hU'_meas,
    hnorm_eq hV'_nn hV'_meas]
  exact lintegral_ofReal_rpow_le_aux hp hU'_meas hV'_meas hU'_nn hU'_top htail'

/-- **Layer-cake `L^p` norm transference (`ℝ≥0∞` exponent).** For any measure `μ`, finite exponent
`1 < p < ∞`, and a.e.-nonnegative functions `U, V ∈ L^p(μ)` satisfying
`ε * μ {ε ≤ U} ≤ ENNReal.ofReal (∫_{ε ≤ U} V dμ)` for all `ε : ℝ≥0`, we have
`eLpNorm U p μ ≤ (p / (p - 1)) * eLpNorm V p μ`. -/
theorem eLpNorm_le_of_mul_measure_ge_le_setIntegral {U V : Ω → ℝ} {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞)
    (hU_nn : 0 ≤ᵐ[μ] U) (hV_nn : 0 ≤ᵐ[μ] V)
    (hU_Lp : MemLp U p μ) (hV_Lp : MemLp V p μ)
    (htail : ∀ ε : ℝ≥0, (ε : ℝ≥0∞) * μ {ω | (ε : ℝ) ≤ U ω} ≤
      ENNReal.ofReal (∫ ω in {ω | (ε : ℝ) ≤ U ω}, V ω ∂μ)) :
    eLpNorm U p μ ≤ (p / (p - 1)) * eLpNorm V p μ := by
  have hp_real : 1 < p.toReal := by
    rwa [← ENNReal.toReal_one, ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top]
  have hp_eq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp_top
  have hconst : ENNReal.ofReal (p.toReal / (p.toReal - 1)) = p / (p - 1) := by
    rw [ENNReal.ofReal_div_of_pos (sub_pos.mpr hp_real), ENNReal.ofReal_sub _ zero_le_one,
      hp_eq, ENNReal.ofReal_one]
  have h := eLpNorm_ofReal_le_of_mul_measure_ge_le_setIntegral hp_real hU_nn hV_nn
    (hp_eq.symm ▸ hU_Lp) (hp_eq.symm ▸ hV_Lp) htail
  rwa [hp_eq, hconst] at h

/-- **Layer-cake `L^p` moment transference.** For any measure `μ`, real exponent `p > 1`, and
a.e.-nonnegative functions `U, V ∈ L^p(μ)` satisfying
`ε * μ {ε ≤ U} ≤ ENNReal.ofReal (∫_{ε ≤ U} V dμ)` for all `ε : ℝ≥0`, we have
`∫ ω, U ω ^ p ∂μ ≤ (p / (p - 1)) ^ p * ∫ ω, V ω ^ p ∂μ`. -/
theorem integral_rpow_le_of_mul_measure_ge_le_setIntegral {U V : Ω → ℝ} {p : ℝ} (hp : 1 < p)
    (hU_nn : 0 ≤ᵐ[μ] U) (hV_nn : 0 ≤ᵐ[μ] V)
    (hU_Lp : MemLp U (ENNReal.ofReal p) μ) (hV_Lp : MemLp V (ENNReal.ofReal p) μ)
    (htail : ∀ ε : ℝ≥0, (ε : ℝ≥0∞) * μ {ω | (ε : ℝ) ≤ U ω} ≤
      ENNReal.ofReal (∫ ω in {ω | (ε : ℝ) ≤ U ω}, V ω ∂μ)) :
    ∫ ω, U ω ^ p ∂μ ≤ (p / (p - 1)) ^ p * ∫ ω, V ω ^ p ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  have hrpow := ENNReal.rpow_le_rpow
    (eLpNorm_ofReal_le_of_mul_measure_ge_le_setIntegral hp hU_nn hV_nn hU_Lp hV_Lp htail) hp0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    ENNReal.ofReal_rpow_of_nonneg (div_nonneg hp0.le hp1.le) hp0.le] at hrpow
  have h_eq : ∀ {W : Ω → ℝ}, 0 ≤ᵐ[μ] W → MemLp W (ENNReal.ofReal p) μ →
      eLpNorm W (ENNReal.ofReal p) μ ^ p = ENNReal.ofReal (∫ ω, W ω ^ p ∂μ) := by
    intro W hW_nn hW_Lp
    have hint_norm := (integrable_norm_rpow_iff hW_Lp.aestronglyMeasurable hq0
      ENNReal.ofReal_ne_top).mpr hW_Lp
    rw [ENNReal.toReal_ofReal hp0.le] at hint_norm
    have hint : Integrable (fun ω ↦ W ω ^ p) μ :=
      hint_norm.congr (hW_nn.mono fun ω hω ↦ by
        have hω' : 0 ≤ W ω := hω
        dsimp only
        rw [Real.norm_of_nonneg hω'])
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hW_Lp.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one, ofReal_integral_eq_lintegral_ofReal hint
        (hW_nn.mono fun ω hω ↦ Real.rpow_nonneg hω p)]
    refine lintegral_congr_ae (hW_nn.mono fun ω hω ↦ ?_)
    have hω' : 0 ≤ W ω := hω
    dsimp only
    rw [Real.eNorm_of_nonneg hω', ENNReal.ofReal_rpow_of_nonneg hω' hp0.le]
  rw [h_eq hU_nn hU_Lp, h_eq hV_nn hV_Lp,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hp0.le hp1.le) p)] at hrpow
  have hV_int_nn : 0 ≤ ∫ ω, V ω ^ p ∂μ :=
    integral_nonneg_of_ae (hV_nn.mono fun ω hω ↦ Real.rpow_nonneg hω p)
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg (div_nonneg hp0.le hp1.le) p)
    hV_int_nn)).mp hrpow

private lemma tail_ennreal_of_mul_measureReal_le [IsFiniteMeasure μ] {U V : Ω → ℝ}
    (htail : ∀ x > 0, x * μ.real {ω | x ≤ U ω} ≤ ∫ ω in {ω | x ≤ U ω}, V ω ∂μ)
    (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * μ {ω | (ε : ℝ) ≤ U ω} ≤
      ENNReal.ofReal (∫ ω in {ω | (ε : ℝ) ≤ U ω}, V ω ∂μ) := by
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ ε) with rfl | hε
  · simp
  have hε_real : (0 : ℝ) < (ε : ℝ) := hε
  calc
    (ε : ℝ≥0∞) * μ {ω | (ε : ℝ) ≤ U ω}
        = ENNReal.ofReal ((ε : ℝ) * μ.real {ω | (ε : ℝ) ≤ U ω}) := by
          rw [ENNReal.ofReal_mul ε.coe_nonneg, ENNReal.ofReal_coe_nnreal,
            measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    _ ≤ ENNReal.ofReal (∫ ω in {ω | (ε : ℝ) ≤ U ω}, V ω ∂μ) :=
          ENNReal.ofReal_le_ofReal (htail ε hε_real)

/-- Finite-measure real-valued tail-bound variant of
`eLpNorm_ofReal_le_of_mul_measure_ge_le_setIntegral`. -/
theorem eLpNorm_ofReal_le_of_mul_measureReal_ge_le_setIntegral [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {p : ℝ} (hp : 1 < p) (hU_nn : 0 ≤ᵐ[μ] U) (hV_nn : 0 ≤ᵐ[μ] V)
    (hU_Lp : MemLp U (ENNReal.ofReal p) μ) (hV_Lp : MemLp V (ENNReal.ofReal p) μ)
    (htail : ∀ x > 0, x * μ.real {ω | x ≤ U ω} ≤ ∫ ω in {ω | x ≤ U ω}, V ω ∂μ) :
    eLpNorm U (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm V (ENNReal.ofReal p) μ :=
  eLpNorm_ofReal_le_of_mul_measure_ge_le_setIntegral hp hU_nn hV_nn hU_Lp hV_Lp
    (tail_ennreal_of_mul_measureReal_le htail)

/-- Finite-measure real-valued tail-bound variant of
`integral_rpow_le_of_mul_measure_ge_le_setIntegral`. -/
theorem integral_rpow_le_of_mul_measureReal_ge_le_setIntegral [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {p : ℝ} (hp : 1 < p) (hU_nn : 0 ≤ᵐ[μ] U) (hV_nn : 0 ≤ᵐ[μ] V)
    (hU_Lp : MemLp U (ENNReal.ofReal p) μ) (hV_Lp : MemLp V (ENNReal.ofReal p) μ)
    (htail : ∀ x > 0, x * μ.real {ω | x ≤ U ω} ≤ ∫ ω in {ω | x ≤ U ω}, V ω ∂μ) :
    ∫ ω, U ω ^ p ∂μ ≤ (p / (p - 1)) ^ p * ∫ ω, V ω ^ p ∂μ :=
  integral_rpow_le_of_mul_measure_ge_le_setIntegral hp hU_nn hV_nn hU_Lp hV_Lp
    (tail_ennreal_of_mul_measureReal_le htail)

end LayercakeTransference

/-! ### Doob's `L^p` maximal inequality and `L^p` martingale convergence -/

section DoobLpMaximal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

/-- For an a.e.-nonnegative discrete-time submartingale `Y` and `1 ≤ p`, terminal `L^p`
integrability `MemLp (Y n) p μ` implies `MemLp (partialSups Y n) p μ` for the finite-horizon
running maximum. -/
theorem Submartingale.memLp_partialSups {Y : ℕ → Ω → ℝ} {p : ℝ≥0∞}
    (hY : Submartingale Y ℱ μ) (hpos : ∀ k, 0 ≤ᵐ[μ] Y k) (hp : 1 ≤ p)
    {n : ℕ} (hn : MemLp (Y n) p μ) :
    MemLp (partialSups Y n) p μ := by
  rw [partialSups_apply]
  exact Finset.sup'_induction _ _ (p := fun g ↦ MemLp g p μ)
    (fun _ hf _ hg ↦ hf.sup hg)
    (fun j hj ↦ hY.memLp_of_le (Finset.mem_Iic.mp hj) (hpos j) hp hn)

/-- Event-refined Doob maximal inequality for `partialSups` of an a.e.-nonnegative submartingale
on a finite measure space. -/
theorem Submartingale.mul_measure_partialSups_ge_le_setIntegral [IsFiniteMeasure μ]
    {Y : ℕ → Ω → ℝ} (hY : Submartingale Y ℱ μ) (hpos : ∀ k, 0 ≤ᵐ[μ] Y k)
    (n : ℕ) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * μ {ω | (ε : ℝ) ≤ partialSups Y n ω} ≤
      ENNReal.ofReal (∫ ω in {ω | (ε : ℝ) ≤ partialSups Y n ω}, Y n ω ∂μ) := by
  let Yplus : ℕ → Ω → ℝ := fun k ω ↦ max (Y k ω) 0
  have hYplus : Submartingale Yplus ℱ μ := hY.posPart
  have hYY : ∀ k, Y k =ᵐ[μ] Yplus k :=
    fun k ↦ (hpos k).mono fun ω hω ↦ by
      have hω' : 0 ≤ Y k ω := hω
      exact (max_eq_left hω').symm
  have hall : ∀ᵐ ω ∂μ, ∀ k, Y k ω = Yplus k ω := ae_all_iff.mpr hYY
  have hsup_eq : partialSups Y n =ᵐ[μ] partialSups Yplus n := by
    filter_upwards [hall] with ω hω
    simp only [Pi.partialSups_apply, partialSups_apply]
    exact Finset.sup'_congr Finset.nonempty_Iic rfl fun k _ ↦ hω k
  have hset : ({ω | (ε : ℝ) ≤ partialSups Y n ω} : Set Ω) =ᵐ[μ]
      {ω | (ε : ℝ) ≤ partialSups Yplus n ω} :=
    eventuallyEqSet_iff.mpr (hsup_eq.mono fun _ hω ↦ by simp only [mem_ofPred_eq, hω])
  have hmax := maximal_ineq hYplus (fun _ _ ↦ le_max_right _ 0) (ε := ε) n
  have hsup_range : ∀ ω, partialSups Yplus n ω =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k ↦ Yplus k ω := by
    intro ω
    rw [Pi.partialSups_apply, partialSups_eq_sup'_range]
  simp_rw [← hsup_range] at hmax
  have hmeas_set : MeasurableSet {ω | (ε : ℝ) ≤ partialSups Yplus n ω} := by
    have hsm : StronglyMeasurable (partialSups Yplus n) := by
      rw [partialSups_apply]
      exact Finset.sup'_induction _ _ (fun _ hf _ hg ↦ hf.sup hg)
        (fun j _ ↦ (hYplus.stronglyMeasurable j).mono (ℱ.le j))
    exact measurableSet_le measurable_const hsm.measurable
  rw [measure_congr hset, setIntegral_congr_set hset,
    setIntegral_congr_ae hmeas_set (hYY n |>.mono fun _ hω _ ↦ hω)]
  exact hmax

/-- **Doob's `L^p` maximal inequality (`ℝ` exponent, norm form)** for an a.e.-nonnegative
discrete-time submartingale on a finite measure space. -/
theorem Submartingale.eLpNorm_ofReal_partialSups_le [IsFiniteMeasure μ] {Y : ℕ → Ω → ℝ} {p : ℝ}
    (hY : Submartingale Y ℱ μ) (hpos : ∀ k, 0 ≤ᵐ[μ] Y k)
    (hp : 1 < p) {n : ℕ} (hn : MemLp (Y n) (ENNReal.ofReal p) μ) :
    eLpNorm (partialSups Y n) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm (Y n) (ENNReal.ofReal p) μ := by
  have hsup_nn : 0 ≤ᵐ[μ] partialSups Y n :=
    (hpos 0).mono fun ω hω ↦ hω.trans (le_partialSups_of_le Y (Nat.zero_le n) ω)
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
  exact eLpNorm_ofReal_le_of_mul_measure_ge_le_setIntegral hp hsup_nn (hpos n)
    (hY.memLp_partialSups hpos hp_enn hn) hn (hY.mul_measure_partialSups_ge_le_setIntegral hpos n)

end DoobLpMaximal

section BanachMartingaleMaximal

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → E}

/-- For a Banach-valued martingale `X` and `1 ≤ p`, terminal `L^p` integrability `MemLp (X n) p μ`
implies `MemLp` of the finite-horizon norm running maximum `partialSups (fun k ω ↦ ‖X k ω‖) n`. -/
theorem Martingale.memLp_partialSups_norm {p : ℝ≥0∞}
    (hX : Martingale X ℱ μ) (hp : 1 ≤ p) {n : ℕ} (hn : MemLp (X n) p μ) :
    MemLp (partialSups (fun k ω ↦ ‖X k ω‖) n) p μ :=
  hX.norm.memLp_partialSups (fun _ ↦ .of_forall fun _ ↦ norm_nonneg _) hp hn.norm

/-- **Doob's `L^p` maximal inequality (`ℝ` exponent, norm form)** for the norm running maximum of
a Banach-valued martingale on a finite measure space. -/
theorem Martingale.eLpNorm_ofReal_partialSups_norm_le [IsFiniteMeasure μ] {p : ℝ}
    (hX : Martingale X ℱ μ) (hp : 1 < p) {n : ℕ} (hn : MemLp (X n) (ENNReal.ofReal p) μ) :
    eLpNorm (partialSups (fun k ω ↦ ‖X k ω‖) n) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm (X n) (ENNReal.ofReal p) μ := by
  have h := hX.norm.eLpNorm_ofReal_partialSups_le
    (fun _ ↦ .of_forall fun _ ↦ norm_nonneg _) hp hn.norm
  rwa [eLpNorm_congr_eNorm_ae hn.aestronglyMeasurable.norm hn.aestronglyMeasurable
    (.of_forall fun x ↦ eNorm_norm (X n x))] at h

end BanachMartingaleMaximal

section LpMartingaleConvergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {X : ℕ → Ω → ℝ} {p : ℝ≥0∞} {C : ℝ≥0}

private lemma exists_eLpNorm_one_bdd [IsFiniteMeasure μ] (hp : 1 ≤ p)
    (hmeas : ∀ n, AEStronglyMeasurable (X n) μ) (hbdd : ∀ n, eLpNorm (X n) p μ ≤ C) :
    ∃ R : ℝ≥0, ∀ n, eLpNorm (X n) 1 μ ≤ R := by
  have hexp : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
    rw [ENNReal.toReal_one, div_one, sub_nonneg]
    rcases eq_or_ne p ∞ with rfl | hptop
    · simp
    · exact div_le_one_of_le₀ (by simpa using ENNReal.toReal_mono hptop hp) ENNReal.toReal_nonneg
  set K : ℝ≥0∞ := (C : ℝ≥0∞) * μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)
  have hK_top : K ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top μ _))
  refine ⟨K.toNNReal, fun n ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hK_top]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp (hmeas n)).trans ?_
  dsimp only [K]; gcongr; exact hbdd n

private lemma uniformIntegrable_one_of_eLpNorm_bdd [IsFiniteMeasure μ]
    (hp : 1 < p) (hp_top : p ≠ ∞) (hmeas : ∀ n, AEStronglyMeasurable (X n) μ)
    (hbdd : ∀ n, eLpNorm (X n) p μ ≤ C) : UniformIntegrable X 1 μ := by
  have hp_real : 1 < p.toReal := by
    rwa [← ENNReal.toReal_one, ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top]
  have hp0 : 0 < p.toReal := zero_lt_one.trans hp_real
  have hsuper : Tendsto (fun t : ℝ ↦ t ^ p.toReal / t) atTop atTop := by
    refine (tendsto_rpow_atTop (sub_pos.mpr hp_real)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.rpow_sub ht, Real.rpow_one]
  have hlint : ∀ n, ∫⁻ ω, ENNReal.ofReal (‖X n ω‖ ^ p.toReal) ∂μ ≤ (C : ℝ≥0∞) ^ p.toReal := by
    intro n
    have h1 := ENNReal.rpow_le_rpow (hbdd n) hp0.le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp).ne' hp_top (hmeas n),
      ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h1
    refine (lintegral_congr fun ω ↦ ?_).trans_le h1
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
  obtain ⟨R, hR⟩ := exists_eLpNorm_one_bdd hp.le hmeas hbdd
  exact ⟨TauCeti.unifIntegrable_of_lintegral_ofReal_le hsuper hmeas
    (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.coe_ne_top) hlint,
    (iSup_le hR).trans_lt ENNReal.coe_lt_top⟩

/-- The almost-sure limit process `ℱ.limitProcess X μ` of an `L^p`-bounded real-valued martingale
belongs to `L^p(μ)`. -/
theorem Martingale.memLp_limitProcess_of_eLpNorm_bdd
    (hX : Martingale X ℱ μ) (hbdd : ∀ n, eLpNorm (X n) p μ ≤ C) :
    MemLp (ℱ.limitProcess X μ) p μ :=
  hX.submartingale.memLp_limitProcess ((iSup_le hbdd).trans_lt ENNReal.coe_lt_top)

/-- An `L^p`-bounded real-valued martingale (`1 ≤ p`) on a finite measure space converges
`μ`-almost everywhere to `ℱ.limitProcess X μ`. -/
theorem Martingale.ae_tendsto_limitProcess_of_eLpNorm_bdd [IsFiniteMeasure μ]
    (hX : Martingale X ℱ μ) (hp : 1 ≤ p) (hbdd : ∀ n, eLpNorm (X n) p μ ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (ℱ.limitProcess X μ ω)) := by
  obtain ⟨R, hR⟩ := exists_eLpNorm_one_bdd hp
    (fun n ↦ ((hX.stronglyMeasurable n).mono (ℱ.le n)).aestronglyMeasurable) hbdd
  exact hX.submartingale.ae_tendsto_limitProcess ((iSup_le hR).trans_lt ENNReal.coe_lt_top)

/-- Every `L^p`-bounded real-valued martingale (`1 < p < ∞`) on a finite measure space is closed by
its limit process: `X n =ᵐ[μ] μ[ℱ.limitProcess X μ | ℱ n]` for every `n : ℕ`. -/
theorem Martingale.ae_eq_condExp_limitProcess_of_eLpNorm_bdd [IsFiniteMeasure μ]
    (hX : Martingale X ℱ μ) (hp : 1 < p) (hp_top : p ≠ ∞)
    (hbdd : ∀ n, eLpNorm (X n) p μ ≤ C) (n : ℕ) :
    X n =ᵐ[μ] μ[ℱ.limitProcess X μ | ℱ n] := by
  have hmeas : ∀ k, AEStronglyMeasurable (X k) μ :=
    fun k ↦ ((hX.stronglyMeasurable k).mono (ℱ.le k)).aestronglyMeasurable
  exact hX.ae_eq_condExp_limitProcess
    (uniformIntegrable_one_of_eLpNorm_bdd hp hp_top hmeas hbdd) n

/-- Every `L^p`-bounded real-valued martingale (`1 < p < ∞`) on a finite measure space is
uniformly `L^p`-integrable (`UniformIntegrable X p μ`). -/
theorem Martingale.uniformIntegrable_of_eLpNorm_bdd [IsFiniteMeasure μ]
    (hX : Martingale X ℱ μ) (hp : 1 < p) (hp_top : p ≠ ∞)
    (hbdd : ∀ n, eLpNorm (X n) p μ ≤ C) :
    UniformIntegrable X p μ := by
  have hlim : MemLp (ℱ.limitProcess X μ) p μ :=
    hX.memLp_limitProcess_of_eLpNorm_bdd hbdd
  exact (hlim.uniformIntegrable_condExp hp.le hp_top ℱ.le).ae_eq
    fun n ↦ (hX.ae_eq_condExp_limitProcess_of_eLpNorm_bdd hp hp_top hbdd n).symm

/-- Every `L^p`-bounded real-valued martingale (`1 < p < ∞`) on a finite measure space converges in
`L^p(μ)` to `ℱ.limitProcess X μ`. -/
theorem Martingale.tendsto_eLpNorm_limitProcess_of_eLpNorm_bdd [IsFiniteMeasure μ]
    (hX : Martingale X ℱ μ) (hp : 1 < p) (hp_top : p ≠ ∞)
    (hbdd : ∀ n, eLpNorm (X n) p μ ≤ C) :
    Tendsto (fun n ↦ eLpNorm (X n - ℱ.limitProcess X μ) p μ) atTop (𝓝 0) := by
  have hmeas : ∀ n, AEStronglyMeasurable (X n) μ :=
    fun n ↦ ((hX.stronglyMeasurable n).mono (ℱ.le n)).aestronglyMeasurable
  exact tendsto_Lp_finite_of_tendsto_ae hp.le hp_top hmeas
    (hX.memLp_limitProcess_of_eLpNorm_bdd hbdd)
    (hX.uniformIntegrable_of_eLpNorm_bdd hp hp_top hbdd).unifIntegrable
    (hX.ae_tendsto_limitProcess_of_eLpNorm_bdd hp.le hbdd)

end LpMartingaleConvergence

/-! ### Non-vacuity and strict submartingale witnesses on a nontrivial probability space -/

section Witnesses

private def rademacherFiltration : Filtration ℕ (inferInstance : MeasurableSpace ℝ) where
  seq
    | 0 => ⊥
    | _ + 1 => inferInstance
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ _ => cases j with
      | zero => omega
      | succ _ => exact le_rfl
  le'
    | 0 => bot_le
    | _ + 1 => le_rfl

private def rademacherProcess : ℕ → ℝ → ℝ
  | 0, _ => 0
  | _ + 1, ω => max (min ω 1) (-1)

private lemma norm_rademacherProcess_le_one (n : ℕ) (ω : ℝ) :
    ‖rademacherProcess n ω‖ ≤ 1 := by
  cases n with
  | zero => simp [rademacherProcess]
  | succ _ =>
    simp only [rademacherProcess, Real.norm_eq_abs, abs_le]
    exact ⟨le_max_right _ _, max_le (min_le_right _ _) (by norm_num)⟩

private lemma stronglyAdapted_rademacherProcess :
    StronglyAdapted rademacherFiltration rademacherProcess := by
  intro n
  cases n with
  | zero =>
    change StronglyMeasurable[⊥] (fun _ : ℝ ↦ (0 : ℝ))
    exact stronglyMeasurable_const
  | succ _ =>
    change StronglyMeasurable[inferInstance] (fun ω : ℝ ↦ max (min ω 1) (-1))
    exact ((continuous_id'.min continuous_const).max continuous_const).stronglyMeasurable

private lemma memLp_rademacherProcess (n : ℕ) (p : ℝ≥0∞) :
    MemLp (rademacherProcess n) p
      (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (-1 : ℝ) ⟨1 / 2, by constructor <;> norm_num⟩) :=
  MemLp.of_bound ((stronglyAdapted_rademacherProcess n).mono
    (rademacherFiltration.le n)).aestronglyMeasurable 1
    (.of_forall (norm_rademacherProcess_le_one n))

private lemma martingale_rademacherProcess :
    Martingale rademacherProcess rademacherFiltration
      (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (-1 : ℝ)
        ⟨1 / 2, by constructor <;> norm_num⟩) := by
  refine martingale_of_setIntegral_eq_succ stronglyAdapted_rademacherProcess
    (fun _ ↦ ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _) fun i s hs ↦ ?_
  cases i with
  | zero =>
    change MeasurableSet[⊥] s at hs
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
    · simp
    · simp only [Measure.restrict_univ, rademacherProcess, integral_zero]
      rw [ProbabilityTheory.integral_bernoulliMeasure]
      norm_num
  | succ _ => rfl

/-- On `(ℝ, Borel ℝ)`, there exist a probability measure `μ`, a filtration `ℱ`, and a genuinely
non-constant martingale `X : ℕ → ℝ → ℝ` (`X 1 1 ≠ X 1 (-1)`) whose square `n ↦ ω ↦ X n ω ^ 2`
is a submartingale (by `Martingale.submartingale_convex_comp`) that is strictly not a martingale. -/
theorem exists_martingale_sq_submartingale_not_martingale :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℝ)) (X : ℕ → ℝ → ℝ),
      Martingale X ℱ μ ∧ X 1 1 ≠ X 1 (-1) ∧
      Submartingale (fun n ω ↦ X n ω ^ 2) ℱ μ ∧
      ¬ Martingale (fun n ω ↦ X n ω ^ 2) ℱ μ := by
  refine ⟨ProbabilityTheory.bernoulliMeasure (1 : ℝ) (-1 : ℝ)
      ⟨1 / 2, by constructor <;> norm_num⟩, inferInstance, rademacherFiltration, rademacherProcess,
    martingale_rademacherProcess, by simp [rademacherProcess]; norm_num, ?_, ?_⟩
  · have hcvx : ConvexOn ℝ Set.univ (fun u : ℝ ↦ u ^ 2) := Even.convexOn_pow (by decide)
    exact martingale_rademacherProcess.submartingale_convex_comp hcvx (continuous_pow 2)
      fun _ ↦ ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _
  · intro hM
    have heq := hM.setIntegral_eq (Nat.zero_le 1) (s := Set.univ) MeasurableSet.univ
    simp only [Measure.restrict_univ, rademacherProcess, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, integral_zero] at heq
    rw [ProbabilityTheory.integral_bernoulliMeasure] at heq
    norm_num at heq

/-- For every real exponent `p > 1`, there exist a probability measure `μ` on `ℝ`, a filtration
`ℱ`, and a non-constant martingale `X : ℕ → ℝ → ℝ` that is uniformly bounded in `L^p(μ)`, has
strictly positive `p`-th moment at time `1`, and satisfies Doob's `L^p` maximal inequality and
`L^p` convergence to `ℱ.limitProcess X μ`. -/
theorem exists_nontrivial_martingale_eLpNorm_bdd_and_maximal {p : ℝ} (hp : 1 < p) :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℝ)) (X : ℕ → ℝ → ℝ),
      Martingale X ℱ μ ∧ X 1 1 ≠ X 1 (-1) ∧
      (∀ n, eLpNorm (X n) (ENNReal.ofReal p) μ ≤ (1 : ℝ≥0)) ∧
      0 < ∫ ω, ‖X 1 ω‖ ^ p ∂μ ∧
      ∫ ω, partialSups (fun k ω ↦ ‖X k ω‖) 1 ω ^ p ∂μ ≤
        (p / (p - 1)) ^ p * ∫ ω, ‖X 1 ω‖ ^ p ∂μ ∧
      Tendsto (fun n ↦ eLpNorm (X n - ℱ.limitProcess X μ) (ENNReal.ofReal p) μ) atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_enn : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff hp0).mpr hp
  have hbdd : ∀ n, eLpNorm (rademacherProcess n) (ENNReal.ofReal p)
      (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (-1 : ℝ)
        ⟨1 / 2, by constructor <;> norm_num⟩) ≤ (1 : ℝ≥0) := by
    intro n
    have h := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal p)
      (μ := ProbabilityTheory.bernoulliMeasure (1 : ℝ) (-1 : ℝ)
        ⟨1 / 2, by constructor <;> norm_num⟩)
      ((stronglyAdapted_rademacherProcess n).mono
        (rademacherFiltration.le n)).aestronglyMeasurable
      (.of_forall (norm_rademacherProcess_le_one n))
    simpa [measure_univ] using h
  refine ⟨ProbabilityTheory.bernoulliMeasure (1 : ℝ) (-1 : ℝ)
      ⟨1 / 2, by constructor <;> norm_num⟩, inferInstance, rademacherFiltration, rademacherProcess,
    martingale_rademacherProcess, by simp [rademacherProcess]; norm_num, hbdd, ?_,
    martingale_rademacherProcess.integral_rpow_partialSups_norm_le 1 hp
      (memLp_rademacherProcess 1 (ENNReal.ofReal p)),
    martingale_rademacherProcess.tendsto_eLpNorm_limitProcess_of_eLpNorm_bdd hp_enn
      ENNReal.ofReal_ne_top hbdd⟩
  change 0 < ∫ ω, ‖max (min ω 1) (-1)‖ ^ p ∂ProbabilityTheory.bernoulliMeasure (1 : ℝ) (-1 : ℝ)
    ⟨1 / 2, by constructor <;> norm_num⟩
  rw [ProbabilityTheory.integral_bernoulliMeasure]
  norm_num

end Witnesses

end MeasureTheory
