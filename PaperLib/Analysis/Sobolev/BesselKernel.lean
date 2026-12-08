module

public import TauCeti.Analysis.PDE.HeatKernel.Basic
public import TauCeti.Analysis.Sobolev.BesselPotential.Basic
public import TauCeti.Analysis.Sobolev.BesselPotential.Kernel
public import TauCeti.MeasureTheory.Function.Lp.Convolution
public import TauCeti.MeasureTheory.Function.Lp.Order

import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.MeasureTheory.Function.Lp.CastMeasure

/-!
# Fourier-Normalized Positive Bessel Potential Kernel on Euclidean Space

Building on `TauCeti.Analysis.Sobolev.BesselPotential.Kernel` (which defines the nonnegative even
integrable unit-mass Bessel potential kernel `TauCeti.besselKernel s` and computes its Fourier
transform `(1 + ‖ξ‖²)^{-s/2}`), this module develops the `L¹`/`L^q` convolution theory and
tempered-distributional inversion for `TauCeti.besselKernel`.

Convolving any real `L^q(E)` function (`1 ≤ q < ∞`) with `besselKernel s` yields a positivity-
preserving right-inverse to `TemperedDistribution.besselPotential E ℂ s` landing in `H^{s,q}(E)`.
Combined with Calderón's identification
`MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq`, for `1 < q < ∞` and `k ≥ 1`,
convolution with `besselKernel k` maps `L^q(E; ℝ)` onto the `L^q` value image of
`TauCeti.Wkp volume ⊤ q k`.

## Main declarations

* `TauCeti.besselKernel_def`, `TauCeti.besselKernel_zero_eq_zero`: `(2 * π) ^ 2`-normalized
  subordination formula and `s = 0` sharpness witness.
* `TauCeti.eLpNorm_one_besselKernel`, `TauCeti.integral_besselKernel_real`: `L¹` seminorm
  normalization and concrete positive witness on `ℝ`.
* `TauCeti.fourierInv_besselKernel`: exact inverse Fourier transform `(1 + ‖ξ‖²)^{-s/2}`.
* `TauCeti.besselPotential_neg_toTemperedDistribution_ofReal_eq_convolutionLp`,
  `TauCeti.besselPotential_toTemperedDistribution_ofReal_convolutionLp`,
  `TauCeti.memSobolev_convolutionLp_besselKernel`, `TauCeti.convolutionLp_besselKernel_nonneg`:
  tempered-distributional inversion of `besselPotential` and positivity preservation on `L^q`.
* `TauCeti.exists_wkp_value_eq_convolutionLp_besselKernel`,
  `TauCeti.exists_convolutionLp_besselKernel_eq_value`: surjectivity of `G_k ⋆ ·` onto
  `W^{k,q}(E)` for `1 < q < ∞` and `k ≥ 1`.
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Set TopologicalSpace
open scoped Convolution ENNReal FourierTransform InnerProductSpace NNReal Real SchwartzMap

section BesselKernelBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Subordination formula for `TauCeti.besselKernel` written with `(2 * π) ^ 2` denominator. -/
theorem besselKernel_def (s : ℝ) (x : E) :
    besselKernel s x =
      (Real.Gamma (s / 2))⁻¹ *
        ∫ u in Ioi (0 : ℝ), u ^ (s / 2 - 1) * Real.exp (-u) * heatKernel (u / (2 * π) ^ 2) x := by
  rw [besselKernel_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [show (4 * π ^ 2 : ℝ) = (2 * π) ^ 2 by ring]

/-- Sharpness witness: at `s = 0`, `besselKernel 0 x = 0` because `Real.Gamma 0 = 0`, so `0 < s`
is necessary for unit mass. -/
@[simp]
theorem besselKernel_zero_eq_zero (x : E) : besselKernel 0 x = 0 := by
  simp [besselKernel_def]

end BesselKernelBasic

section BesselKernelFourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
private lemma measurable_besselIntegrand (s : ℝ) :
    Measurable (Function.uncurry fun (u : ℝ) (x : E) ↦
      u ^ (s / 2 - 1) * Real.exp (-u) * heatKernel (u / (2 * π) ^ 2) x) := by
  have h1 : Measurable (fun p : ℝ × E ↦ p.1 ^ (s / 2 - 1) * Real.exp (-p.1)) :=
    (measurable_fst.pow_const _).mul (Real.continuous_exp.measurable.comp measurable_fst.neg)
  have h2 : Measurable (fun p : ℝ × E ↦ heatKernel (p.1 / (2 * π) ^ 2) p.2) := by
    have heq : (fun p : ℝ × E ↦ heatKernel (p.1 / (2 * π) ^ 2) p.2) =
        fun p : ℝ × E ↦
          (4 * π * (p.1 / (2 * π) ^ 2)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-‖p.2‖ ^ 2 / (4 * (p.1 / (2 * π) ^ 2))) := by
      ext p; exact heatKernel_apply _ _
    rw [heq]
    have ht : Measurable (fun p : ℝ × E ↦ p.1 / (2 * π) ^ 2) :=
      measurable_fst.div_const _
    have hpre : Measurable (fun p : ℝ × E ↦
        (4 * π * (p.1 / (2 * π) ^ 2)) ^ (-(Module.finrank ℝ E : ℝ) / 2)) :=
      (measurable_const.mul ht).pow_const _
    have hexp : Measurable (fun p : ℝ × E ↦
        Real.exp (-‖p.2‖ ^ 2 / (4 * (p.1 / (2 * π) ^ 2)))) :=
      Real.continuous_exp.measurable.comp
        (((continuous_norm.measurable.comp measurable_snd).pow_const 2).neg.div
          (measurable_const.mul ht))
    exact hpre.mul hexp
  exact h1.mul h2

omit [FiniteDimensional ℝ E] in
private lemma measurable_besselKernel (s : ℝ) : Measurable (besselKernel s : E → ℝ) := by
  have heq : (besselKernel s : E → ℝ) = fun x ↦
      (Real.Gamma (s / 2))⁻¹ *
        ∫ u in Ioi (0 : ℝ),
          Function.uncurry (fun (u : ℝ) (x : E) ↦
            u ^ (s / 2 - 1) * Real.exp (-u) * heatKernel (u / (2 * π) ^ 2) x) (u, x) := by
    ext x; exact besselKernel_def s x
  rw [heq]
  exact measurable_const.mul
    (measurable_besselIntegrand (E := E) s).stronglyMeasurable.integral_prod_left.measurable

/-- For `s > 0`, the `L¹` seminorm of `besselKernel s` equals `1`. -/
@[simp]
theorem eLpNorm_one_besselKernel {s : ℝ} (hs : 0 < s) :
    eLpNorm (besselKernel s : E → ℝ) 1 volume = 1 := by
  have hint := integrable_besselKernel (E := E) hs
  rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable]
  have hcongr : ∫⁻ x : E, ‖besselKernel s x‖ₑ = ∫⁻ x : E, ENNReal.ofReal (besselKernel s x) :=
    lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (besselKernel_nonneg hs x)
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall (besselKernel_nonneg hs)),
    integral_besselKernel hs, ENNReal.ofReal_one]

/-- Positive witness: on `ℝ`, the Bessel kernel of order `2` has integral `1`. -/
theorem integral_besselKernel_real : ∫ x : ℝ, besselKernel 2 x = 1 :=
  integral_besselKernel two_pos

/-- Inverse Fourier transform of the Bessel potential kernel (identical by evenness). -/
theorem fourierInv_besselKernel {s : ℝ} (hs : 0 < s) (ξ : E) :
    𝓕⁻ (fun x : E ↦ (besselKernel s x : ℂ)) ξ = (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) := by
  rw [Real.fourierInv_eq_fourier_neg, fourier_besselKernel hs, norm_neg]

private lemma fourier_besselSymbol_mul_fourierInv_eq_convolution {s : ℝ} (hs : 0 < s)
    (φ : 𝓢(E, ℂ)) (y : E) :
    𝓕 (SchwartzMap.smulLeftCLM ℂ (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) (𝓕⁻ φ)) y =
      ∫ x : E, (besselKernel s (y - x) : ℂ) * φ x := by
  let K : E → ℂ := fun x ↦ (besselKernel s x : ℂ)
  have hK_int : Integrable K := (integrable_besselKernel (E := E) hs).ofReal
  let h : E → ℂ := K ⋆[ContinuousLinearMap.mul ℂ ℂ] (φ : E → ℂ)
  have hh_int : Integrable h := hK_int.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ)
    φ.integrable
  have hφ_bdd : BddAbove (range fun x : E ↦ ‖φ x‖) := by
    obtain ⟨C, _, hC⟩ := φ.decay 0 0
    refine ⟨C, ?_⟩
    rintro _ ⟨x, rfl⟩
    simpa [norm_iteratedFDeriv_zero] using hC x
  have hh_cont : Continuous h :=
    hφ_bdd.continuous_convolution_right_of_integrable (L := ContinuousLinearMap.mul ℂ ℂ)
      hK_int φ.continuous
  have htemp : (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  have hF_eq : 𝓕⁻ h = ⇑(SchwartzMap.smulLeftCLM ℂ
      (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) (𝓕⁻ φ)) := by
    ext ξ
    rw [Real.fourierInv_mul_convolution_eq hK_int φ.integrable, fourierInv_besselKernel hs,
      SchwartzMap.smulLeftCLM_apply_apply htemp, smul_eq_mul, SchwartzMap.fourierInv_coe]
  have hF_int : Integrable (𝓕 h) := by
    have h1 : Integrable (𝓕⁻ h) := by
      rw [hF_eq]
      exact (SchwartzMap.smulLeftCLM ℂ
        (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) (𝓕⁻ φ)).integrable
    have h2 : 𝓕 h = fun ξ : E ↦ 𝓕⁻ h (-ξ) := by
      ext ξ
      rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [h2]
    exact h1.comp_neg
  have hinv := congrFun (hh_cont.fourier_fourierInv_eq hh_int hF_int) y
  rw [hF_eq] at hinv
  rw [SchwartzMap.fourier_coe, hinv]
  simp only [h, MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
  rw [← integral_sub_left_eq_self _ volume y]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [K]

private lemma integrable_besselKernel_sub_mul_smul {s : ℝ} (hs : 0 < s)
    {q : ℝ≥0∞} [hq : Fact (1 ≤ q)] (φ : 𝓢(E, ℂ)) (g : Lp ℝ q (volume : Measure E)) :
    Integrable (Function.uncurry fun y x : E ↦
      ((besselKernel s (y - x) : ℂ) * φ x) * (g y : ℂ))
      ((volume : Measure E).prod volume) := by
  have hK_int : Integrable (besselKernel s : E → ℝ) := integrable_besselKernel hs
  have hmeas : AEStronglyMeasurable (Function.uncurry fun y x : E ↦
      ((besselKernel s (y - x) : ℂ) * φ x) * (g y : ℂ))
      ((volume : Measure E).prod volume) := by
    have hK_sub : Measurable (fun p : E × E ↦ (besselKernel s (p.1 - p.2) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        ((measurable_besselKernel (E := E) s).comp (measurable_fst.sub measurable_snd))
    exact (hK_sub.aestronglyMeasurable.mul
        (φ.continuous.comp continuous_snd).aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g)).comp_fst
  refine ⟨hmeas, ?_⟩
  set H : E → ℝ≥0∞ := (fun x ↦ ‖φ x‖ₑ) ⋆ₗ[volume] fun x ↦ ‖besselKernel s x‖ₑ
  have hof : ∀ r : ℝ, ‖(r : ℂ)‖ₑ = ‖r‖ₑ := fun r ↦ Complex.ofRealLI.eNorm_map r
  have hinner : ∀ y, ∫⁻ x, ‖((besselKernel s (y - x) : ℂ) * φ x) * (g y : ℂ)‖ₑ =
      ‖g y‖ₑ * H y := fun y ↦ by
    simp only [H, lconvolution_def]
    rw [← lintegral_const_mul' _ _ eNorm_ne_top]
    refine lintegral_congr fun x ↦ ?_
    rw [eNorm_mul, eNorm_mul, hof, hof, neg_add_eq_sub]
    ring
  rw [HasFiniteIntegral, lintegral_prod _ hmeas.eNorm]
  simp only [Function.uncurry_apply_pair, hinner]
  set q' : ℝ≥0∞ := (1 - q⁻¹)⁻¹
  have hqq' : q.HolderConjugate q' := ENNReal.HolderConjugate.inv_one_sub_inv' hq.out
  have hq' : 1 ≤ q' := ENNReal.one_le_inv.2 tsub_le_self
  have hHm : AEMeasurable H volume :=
    aemeasurable_lconvolution φ.continuous.eNorm.aemeasurable
      hK_int.aestronglyMeasurable.eNorm
  have hgH : AEStronglyMeasurable (fun y ↦ ‖g y‖ₑ * H y) volume :=
    ((Lp.aestronglyMeasurable g).eNorm.mul hHm).aestronglyMeasurable
  calc ∫⁻ y, ‖g y‖ₑ * H y
      = eLpNorm (fun y ↦ ‖g y‖ₑ * H y) 1 volume := by
        rw [eLpNorm_one_eq_lintegral_eNorm hgH]; simp
    _ ≤ 1 * eLpNorm g q volume * eLpNorm H q' volume :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (fun v h ↦ ‖v‖ₑ * h) 1
          (fun hf hH ↦ (hf.eNorm.mul hH.aemeasurable).aestronglyMeasurable)
          (Lp.aestronglyMeasurable g) hHm.aestronglyMeasurable (.of_forall fun _ ↦ by simp)
    _ ≤ 1 * eLpNorm g q volume *
          (eLpNorm (fun x ↦ ‖φ x‖ₑ) q' volume *
            eLpNorm (fun x ↦ ‖besselKernel s x‖ₑ) 1 volume) := by
        gcongr
        exact eLpNorm_lconvolution_le hq' le_rfl (by rw [inv_one, add_comm])
          φ.continuous.eNorm.aemeasurable hK_int.aestronglyMeasurable.eNorm
    _ < ⊤ := by
        rw [eLpNorm_eNorm _ φ.continuous.aestronglyMeasurable,
          eLpNorm_eNorm _ hK_int.aestronglyMeasurable, eLpNorm_one_besselKernel hs, mul_one,
          one_mul]
        exact ENNReal.mul_lt_top (Lp.eLpNorm_lt_top g) (φ.eLpNorm_lt_top q' volume)

/-- **Bessel potential inversion via positive kernel convolution.** For `s > 0`, `1 ≤ q < ∞`, and
any `g ∈ L^q(E; ℝ)`, the negative-order Bessel potential `J^{-s} g` equals the `L^q` convolution
`G_s ⋆ g` as tempered distributions. -/
theorem besselPotential_neg_toTemperedDistribution_ofReal_eq_convolutionLp
    {s : ℝ} (hs : 0 < s) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    (g : Lp ℝ q (volume : Measure E)) :
    TemperedDistribution.besselPotential E ℂ (-s)
        (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp g)) =
      Lp.toTemperedDistribution
        (Complex.ofRealCLM.compLp (convolutionLp hq (besselKernel s) volume g)) := by
  ext φ
  rw [TemperedDistribution.besselPotential, TemperedDistribution.fourierMultiplierCLM_apply_apply,
    Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
  have h1 : ∀ᵐ y ∂volume,
      𝓕 (SchwartzMap.smulLeftCLM ℂ (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) (𝓕⁻ φ)) y •
        (Complex.ofRealCLM.compLp g : E → ℂ) y =
      (∫ x : E, (besselKernel s (y - x) : ℂ) * φ x) * (g y : ℂ) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (p := q) (μ := volume) g] with y hy
    rw [hy, Complex.ofRealCLM_apply, smul_eq_mul,
      fourier_besselSymbol_mul_fourierInv_eq_convolution hs φ y]
  have hconv_ae :=
    convolutionLp_ae_eq_convolution hq (integrable_besselKernel hs) (Lp.memLp g)
  rw [Lp.toLp_coeFn] at hconv_ae
  have h2 : ∀ᵐ x ∂volume,
      φ x • (Complex.ofRealCLM.compLp (convolutionLp hq (besselKernel s) volume g) : E → ℂ) x =
      φ x * ∫ y : E, (besselKernel s (y - x) : ℂ) * (g y : ℂ) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (p := q) (μ := volume)
        (convolutionLp hq (besselKernel s) volume g), hconv_ae] with x hcoe hc
    rw [hcoe, Complex.ofRealCLM_apply, smul_eq_mul, hc, convolution_lsmul]
    congr 1
    rw [← integral_sub_left_eq_self _ volume x, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [sub_sub_cancel, smul_eq_mul, Complex.ofReal_mul,
      show besselKernel s (x - y) = besselKernel s (y - x) by rw [← besselKernel_neg, neg_sub]]
  rw [integral_congr_ae h1, integral_congr_ae h2]
  calc ∫ y : E, (∫ x : E, (besselKernel s (y - x) : ℂ) * φ x) * (g y : ℂ)
      = ∫ y : E, ∫ x : E, ((besselKernel s (y - x) : ℂ) * φ x) * (g y : ℂ) := by
        simp_rw [integral_mul_const]
    _ = ∫ x : E, ∫ y : E, ((besselKernel s (y - x) : ℂ) * φ x) * (g y : ℂ) :=
        integral_integral_swap (integrable_besselKernel_sub_mul_smul hs φ g)
    _ = ∫ x : E, φ x * ∫ y : E, (besselKernel s (y - x) : ℂ) * (g y : ℂ) := by
        simp_rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ integral_congr_ae (.of_forall fun y ↦ ?_))
        ring

/-- Convolution with `besselKernel s` is a right-inverse to `TemperedDistribution.besselPotential`
of order `s > 0` on real `L^q` functions (`1 ≤ q < ∞`). -/
theorem besselPotential_toTemperedDistribution_ofReal_convolutionLp
    {s : ℝ} (hs : 0 < s) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    (g : Lp ℝ q (volume : Measure E)) :
    TemperedDistribution.besselPotential E ℂ s
        (Lp.toTemperedDistribution
          (Complex.ofRealCLM.compLp (convolutionLp hq (besselKernel s) volume g))) =
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp g) := by
  rw [← besselPotential_neg_toTemperedDistribution_ofReal_eq_convolutionLp hs hq g,
    TemperedDistribution.besselPotential_besselPotential_apply, neg_add_cancel,
    TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply]

/-- For `s > 0` and `1 ≤ q < ∞`, convolving any real `L^q` function with `besselKernel s` yields
an element of the Bessel-potential Sobolev space `H^{s,q}(E)`. -/
theorem memSobolev_convolutionLp_besselKernel
    {s : ℝ} (hs : 0 < s) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    (g : Lp ℝ q (volume : Measure E)) :
    TemperedDistribution.MemSobolev s q
      (Lp.toTemperedDistribution
        (Complex.ofRealCLM.compLp (convolutionLp hq (besselKernel s) volume g))) :=
  ⟨Complex.ofRealCLM.compLp g,
    besselPotential_toTemperedDistribution_ofReal_convolutionLp hs hq g⟩

/-- Convolution with the positive Bessel kernel `besselKernel s` (`s > 0`) preserves nonnegativity
in `L^q(E; ℝ)` (`1 ≤ q < ∞`). -/
theorem convolutionLp_besselKernel_nonneg
    {s : ℝ} (hs : 0 < s) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {g : Lp ℝ q (volume : Measure E)} (hg : 0 ≤ g) :
    0 ≤ convolutionLp hq (besselKernel s) volume g := by
  rw [convolutionLp_apply hq (integrable_besselKernel hs)]
  refine integral_nonneg_of_ae (.of_forall fun y ↦ ?_)
  refine smul_nonneg (besselKernel_nonneg hs y) ?_
  rw [← Lp.coeFn_nonneg] at hg ⊢
  filter_upwards [(Lp.memLp g).coeFn_translateLp_toLp (-y),
    (measurePreserving_add_right volume (-y)).quasiMeasurePreserving.ae hg] with x hx hgx
  rw [Lp.toLp_coeFn] at hx
  exact hx.symm ▸ hgx

/-- For `1 < q < ∞` and `k ≥ 1`, convolving `g ∈ L^q(E)` with `besselKernel k` lands in
`W^{k,q}(E)`. -/
theorem exists_wkp_value_eq_convolutionLp_besselKernel
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ⊤)
    {k : ℕ} (hk : 0 < k) (g : Lp ℝ q (volume : Measure E)) :
    ∃ w : Wkp volume ⊤ q k,
      (Wkp.value k w : E → ℝ) =ᵐ[volume] convolutionLp hq_top (besselKernel k) volume g :=
  (Lp.memSobolev_natCast_iff_exists_wkp_value_eq hq hq_top k _).mp
    (memSobolev_convolutionLp_besselKernel (Nat.cast_pos.mpr hk) hq_top g)

/-- For `1 < q < ∞` and `k ≥ 1`, every whole-space Sobolev function `w ∈ W^{k,q}(E)` is
represented as the Bessel potential convolution `G_k ⋆ g` of a real `g ∈ L^q(E)`. -/
theorem exists_convolutionLp_besselKernel_eq_value
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ⊤)
    {k : ℕ} (hk : 0 < k) (w : Wkp volume ⊤ q k) :
    ∃ g : Lp ℝ q (volume : Measure E),
      (convolutionLp hq_top (besselKernel k) volume g : E → ℝ) =ᵐ[volume] Wkp.value k w := by
  have hvol : (volume : Measure E) = volume.restrict ((⊤ : Opens E) : Set E) := by simp
  let u : Lp ℝ q (volume : Measure E) := castLpₗᵢ (𝕜 := ℝ) hvol.symm (Wkp.value k w)
  have hu_coe : (Wkp.value k w : E → ℝ) =ᵐ[volume] u :=
    .of_forall fun x ↦ (coeFn_castLpₗᵢ hvol.symm (Wkp.value k w) x).symm
  have hmem : TemperedDistribution.MemSobolev (k : ℝ) q
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u)) :=
    (Lp.memSobolev_natCast_iff_exists_wkp_value_eq hq hq_top k u).mpr ⟨w, hu_coe⟩
  obtain ⟨h, hh⟩ := hmem
  let g₁ : Lp ℝ q (volume : Measure E) := Complex.reCLM.compLp h
  let g₂ : Lp ℝ q (volume : Measure E) := Complex.imCLM.compLp h
  have hh_decomp : h = Complex.ofRealCLM.compLp g₁ + Complex.I • Complex.ofRealCLM.compLp g₂ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLp g₁)
        (Complex.I • Complex.ofRealCLM.compLp g₂),
      Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLp g₂),
      Complex.ofRealCLM.coeFn_compLp g₁, Complex.ofRealCLM.coeFn_compLp g₂,
      Complex.reCLM.coeFn_compLp h, Complex.imCLM.coeFn_compLp h] with x hadd hsmul h1 h2 hr hi
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, h1, h2, Complex.ofRealCLM_apply,
      Complex.ofRealCLM_apply, hr, hi, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
      mul_comm Complex.I]
    exact (Complex.re_add_im (h x)).symm
  have hks : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hdist :
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u) =
        Lp.toTemperedDistribution
          (Complex.ofRealCLM.compLp (convolutionLp hq_top (besselKernel k) volume g₁) +
            Complex.I •
              Complex.ofRealCLM.compLp (convolutionLp hq_top (besselKernel k) volume g₂)) := by
    calc Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u)
        = TemperedDistribution.besselPotential E ℂ (-(k : ℝ))
            (TemperedDistribution.besselPotential E ℂ k
              (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u))) := by
          rw [TemperedDistribution.besselPotential_besselPotential_apply, add_neg_cancel,
            TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply]
      _ = TemperedDistribution.besselPotential E ℂ (-(k : ℝ))
            (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp g₁) +
              Complex.I • Lp.toTemperedDistribution (Complex.ofRealCLM.compLp g₂)) := by
          rw [hh, hh_decomp, Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_smul]
      _ = _ := by
          rw [map_add, map_smul,
            besselPotential_neg_toTemperedDistribution_ofReal_eq_convolutionLp hks hq_top g₁,
            besselPotential_neg_toTemperedDistribution_ofReal_eq_convolutionLp hks hq_top g₂,
            Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_smul]
  have hLp_eq : Complex.ofRealCLM.compLp u =
      Complex.ofRealCLM.compLp (convolutionLp hq_top (besselKernel k) volume g₁) +
        Complex.I •
          Complex.ofRealCLM.compLp (convolutionLp hq_top (besselKernel k) volume g₂) := by
    have hker := LinearMap.ker_eq_bot.mp
      (Lp.ker_toTemperedDistributionCLM_eq_bot (E := E) (F := ℂ) (μ := (volume : Measure E))
        (p := q))
    exact hker hdist
  refine ⟨g₁, ?_⟩
  have hre : u = convolutionLp hq_top (besselKernel k) volume g₁ := by
    apply Lp.ext
    filter_upwards [Lp.ext_iff.mp hLp_eq, Complex.ofRealCLM.coeFn_compLp u,
      Complex.ofRealCLM.coeFn_compLp (convolutionLp hq_top (besselKernel k) volume g₁),
      Complex.ofRealCLM.coeFn_compLp (convolutionLp hq_top (besselKernel k) volume g₂),
      Lp.coeFn_add (Complex.ofRealCLM.compLp (convolutionLp hq_top (besselKernel k) volume g₁))
        (Complex.I •
          Complex.ofRealCLM.compLp (convolutionLp hq_top (besselKernel k) volume g₂)),
      Lp.coeFn_smul Complex.I
        (Complex.ofRealCLM.compLp (convolutionLp hq_top (besselKernel k) volume g₂))]
      with x hpt hu1 hg1 hg2 hadd hsmul
    have hre_pt := congrArg Complex.re hpt
    rw [hu1, hadd, Pi.add_apply, hg1, hsmul, Pi.smul_apply, hg2] at hre_pt
    simpa [Complex.ofRealCLM_apply] using hre_pt
  exact (hre ▸ hu_coe.symm)

end BesselKernelFourier

end TauCeti
