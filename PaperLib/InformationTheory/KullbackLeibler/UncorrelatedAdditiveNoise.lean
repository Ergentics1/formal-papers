module

public import PaperLib.InformationTheory.GaussianChannel
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.Independence.Integration
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Worst-Case Uncorrelated Additive Noise for Scalar Complex Gaussian Inputs

This module proves the worst-case uncorrelated additive noise theorem for scalar circularly
symmetric proper complex Gaussian inputs: if $S \sim \mathcal{CN}(0, P)$ ($P \ge 0$) is a scalar
proper complex Gaussian random variable and $E \in L^2(\mu)$ is any complex-valued additive noise
satisfying the second-moment bound $\int \|E\|^2\,d\mu \le \sigma^2$ ($\sigma^2 > 0$) and zero
cross-correlation $\int E \overline{S}\,d\mu = 0$ (without assuming independence or Gaussianity of
$E$), then for every deterministic complex gain $g \in \mathbb{C}$,
$$I(S; g S + E) \ge \log\!\left(1 + \frac{P \|g\|^2}{\sigma^2}\right).$$
Rather than invoking differential entropy, the proof applies the Donsker–Varadhan variational
lower bound for Kullback–Leibler divergence directly to a quadratic log-likelihood test function
whose exponential tilt against the prior marginal $\mathcal{CN}(0, P)$ integrates slicewise to one
via Hermitian Gaussian completion of the square. We also prove exact attainment when $E \sim
\mathcal{CN}(0, \sigma^2)$ is independent of $S$, together with concrete non-vacuity and strict
suboptimality witnesses under standard Lean axioms (both singular multiplicative Rademacher
uncorrelated noise with unit second moment and finite-mutual-information sub-budget Gaussian
noise).

## Main declarations

* `InformationTheory.ofReal_complexAWGNCapacityNats_le_mutualInfoRV_of_uncorrelated`,
  `InformationTheory.complexAWGNCapacityBits_le_div_log_two_of_uncorrelated`:
  worst-case uncorrelated additive noise lower bound in nats (`ℝ≥0∞`) and in bits (`ℝ`) for scalar
  proper complex Gaussian inputs $S \sim \mathcal{CN}(0, P)$.
* `InformationTheory.ofReal_complexAWGNCapacityNats_le_mutualInfoRV_unit_of_uncorrelated`,
  `InformationTheory.complexAWGNCapacityBits_le_div_log_two_unit_of_uncorrelated`:
  unit-power ($P = 1$) specializations for $S \sim \mathcal{CN}(0, 1)$.
* `InformationTheory.integral_mul_star_eq_zero_of_indepFun_complexGaussian1D`,
  `InformationTheory.mutualInfoRV_eq_ofReal_complexAWGNCapacityNats_of_indepFun`,
  `InformationTheory.toReal_mutualInfoRV_div_log_two_eq_complexAWGNCapacityBits_of_indepFun`:
  automatic zero cross-correlation and exact worst-case attainment by independent proper complex
  Gaussian noise $E \sim \mathcal{CN}(0, \sigma^2)$.
* `InformationTheory.uncorrelated_complexGaussian1D_attainment_witness`,
  `InformationTheory.uncorrelated_rademacher_strict_inequality_witness`,
  `InformationTheory.uncorrelated_subbudget_gaussian_strict_witness`:
  concrete non-vacuity and sharpness witnesses under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open PaperLib.InformationTheory (channelMutualInfo_def)
open scoped ENNReal NNReal ComplexOrder Matrix

namespace InformationTheory

/-! ### Quadratic Donsker–Varadhan test function and complex Gaussian tilting -/

section Helpers

private noncomputable def dvTestFun (g : ℂ) (P σSq : ℝ) (p : ℂ × ℂ) : ℝ :=
  complexAWGNCapacityNats g P σSq - ‖p.2 - g * p.1‖ ^ 2 / σSq +
    ‖p.2‖ ^ 2 / (P * ‖g‖ ^ 2 + σSq)

private lemma continuous_dvTestFun (g : ℂ) (P σSq : ℝ) :
    Continuous (dvTestFun g P σSq) := by
  unfold dvTestFun
  fun_prop

private lemma norm_add_mul_sq_eq (g s e : ℂ) :
    ‖g * s + e‖ ^ 2 =
      ‖g‖ ^ 2 * ‖s‖ ^ 2 + 2 * (star g * (e * star s)).re + ‖e‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma integral_norm_sq_of_hasLaw_complexGaussian1D
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℂ} {v : ℝ}
    (hX : HasLaw X (complexGaussian1D 0 v) μ) (hv : 0 ≤ v) :
    ∫ ω, ‖X ω‖ ^ 2 ∂μ = v := by
  have hm := integral_map hX.aemeasurable (f := fun z : ℂ ↦ ‖z‖ ^ 2) (by fun_prop)
  rw [← hm, hX.map_eq, integral_norm_sq_complexGaussian1D hv]

private lemma posDef_unitMatrix_ofReal {v : ℝ} (hv : 0 < v) :
    (Matrix.of fun _ _ : Unit ↦ (v : ℂ)).PosDef := by
  have hdiag : (Matrix.of fun _ _ : Unit ↦ (v : ℂ)) =
      Matrix.diagonal (fun _ : Unit ↦ (v : ℂ)) := by
    ext i j
    simp
  rw [hdiag]
  exact Matrix.PosDef.diagonal fun _ ↦ Complex.pos_iff.mpr ⟨hv, rfl⟩

private lemma posSemidef_unitMatrix_ofReal {v : ℝ} (hv : 0 ≤ v) :
    (Matrix.of fun _ _ : Unit ↦ (v : ℂ)).PosSemidef := by
  have hdiag : (Matrix.of fun _ _ : Unit ↦ (v : ℂ)) =
      Matrix.diagonal (fun _ : Unit ↦ (v : ℂ)) := by
    ext i j
    simp
  rw [hdiag]
  exact Matrix.PosSemidef.diagonal fun _ ↦ Complex.nonneg_iff.mpr ⟨hv, rfl⟩

private lemma inv_unitMatrix_ofReal {v : ℝ} (hv : 0 < v) :
    (Matrix.of fun _ _ : Unit ↦ (v : ℂ))⁻¹ =
      Matrix.of fun _ _ : Unit ↦ ((v⁻¹ : ℝ) : ℂ) := by
  refine Matrix.inv_eq_right_inv ?_
  ext ⟨⟩ ⟨⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_unique, Matrix.one_apply_eq]
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ hv.ne', Complex.ofReal_one]

private lemma properComplexGaussianPDFReal_unit_apply (m : ℂ) {v : ℝ} (hv : 0 < v)
    (z : Unit → ℂ) :
    TauCeti.Probability.properComplexGaussianPDFReal
        (fun _ : Unit ↦ m) (Matrix.of fun _ _ : Unit ↦ (v : ℂ)) z =
      Real.exp (-(‖z () - m‖ ^ 2 / v)) / (Real.pi * v) := by
  have hC := posDef_unitMatrix_ofReal hv
  rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ z hC,
    inv_unitMatrix_ofReal hv]
  have hdet : (Matrix.of fun _ _ : Unit ↦ (v : ℂ)).det.re = v := by
    simp [Matrix.det_unique]
  have hquad :
      (star (z - fun _ : Unit ↦ m) ⬝ᵥ
          (Matrix.of fun _ _ : Unit ↦ ((v⁻¹ : ℝ) : ℂ)) *ᵥ
            (z - fun _ : Unit ↦ m)).re =
        ‖z () - m‖ ^ 2 / v := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_unique, Pi.sub_apply, Pi.star_apply,
      Matrix.of_apply, Complex.star_def]
    have hconj : starRingEnd ℂ (z () - m) * (((v⁻¹ : ℝ) : ℂ) * (z () - m)) =
        (((‖z () - m‖ ^ 2 / v : ℝ)) : ℂ) := by
      calc
        starRingEnd ℂ (z () - m) * (((v⁻¹ : ℝ) : ℂ) * (z () - m))
          = ((v⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ (z () - m) * (z () - m)) := by ring
        _ = ((v⁻¹ : ℝ) : ℂ) * (Complex.normSq (z () - m) : ℂ) := by
          rw [← Complex.normSq_eq_conj_mul_self]
        _ = (((‖z () - m‖ ^ 2 / v : ℝ)) : ℂ) := by
          rw [Complex.normSq_eq_norm_sq, div_eq_inv_mul]
          push_cast
          ring
    rw [hconj, Complex.ofReal_re]
  rw [hdet, hquad, Fintype.card_unit, pow_one]

private lemma complete_square_complex_awgn (g s y : ℂ) {P σSq : ℝ}
    (hP : 0 < P) (hσ : 0 < σSq) :
    let D := P * ‖g‖ ^ 2 + σSq
    let mPost : ℂ := ((P / D : ℝ) : ℂ) * (star g * y)
    let vPost : ℝ := P * σSq / D
    ‖y - g * s‖ ^ 2 / σSq + ‖s‖ ^ 2 / P - ‖y‖ ^ 2 / D =
      ‖s - mPost‖ ^ 2 / vPost := by
  intro D mPost vPost
  have hD : 0 < D := by dsimp [D]; positivity
  have hvPost : 0 < vPost := div_pos (mul_pos hP hσ) hD
  dsimp only [vPost, mPost, D]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  field_simp [hP.ne', hσ.ne', hD.ne']
  ring

private lemma pdf_mul_exp_dvTestFun_eq_posterior (g y : ℂ) {P σSq : ℝ}
    (hP : 0 < P) (hσ : 0 < σSq) (z : Unit → ℂ) :
    let D := P * ‖g‖ ^ 2 + σSq
    let mPost : ℂ := ((P / D : ℝ) : ℂ) * (star g * y)
    let vPost : ℝ := P * σSq / D
    TauCeti.Probability.properComplexGaussianPDFReal
        0 (Matrix.of fun _ _ : Unit ↦ (P : ℂ)) z *
      Real.exp (dvTestFun g P σSq (z (), y)) =
      TauCeti.Probability.properComplexGaussianPDFReal
        (fun _ : Unit ↦ mPost) (Matrix.of fun _ _ : Unit ↦ (vPost : ℂ)) z := by
  intro D mPost vPost
  have hD : 0 < D := by dsimp [D]; positivity
  have hvPost : 0 < vPost := div_pos (mul_pos hP hσ) hD
  have hzero : (0 : Unit → ℂ) = fun _ : Unit ↦ (0 : ℂ) := rfl
  rw [hzero, properComplexGaussianPDFReal_unit_apply 0 hP z,
    properComplexGaussianPDFReal_unit_apply mPost hvPost z, sub_zero]
  unfold dvTestFun
  rw [complexAWGNCapacityNats_def]
  have hcap_arg : 1 + P * ‖g‖ ^ 2 / σSq = D / σSq := by
    dsimp [D]
    field_simp [hσ.ne']
    ring
  rw [hcap_arg]
  have hexp_split :
      Real.exp (Real.log (D / σSq) - ‖y - g * z ()‖ ^ 2 / σSq + ‖y‖ ^ 2 / D) =
        (D / σSq) * Real.exp (-(‖y - g * z ()‖ ^ 2 / σSq - ‖y‖ ^ 2 / D)) := by
    have hsum :
        Real.log (D / σSq) - ‖y - g * z ()‖ ^ 2 / σSq + ‖y‖ ^ 2 / D =
          Real.log (D / σSq) + (-(‖y - g * z ()‖ ^ 2 / σSq - ‖y‖ ^ 2 / D)) := by ring
    rw [hsum, Real.exp_add, Real.exp_log (div_pos hD hσ)]
  change Real.exp (-(‖z ()‖ ^ 2 / P)) / (Real.pi * P) *
      Real.exp (Real.log (D / σSq) - ‖y - g * z ()‖ ^ 2 / σSq + ‖y‖ ^ 2 / D) =
    Real.exp (-(‖z () - mPost‖ ^ 2 / vPost)) / (Real.pi * vPost)
  rw [hexp_split]
  have hsq := complete_square_complex_awgn g (z ()) y hP hσ
  dsimp only at hsq
  have hexp_prod :
      Real.exp (-(‖z ()‖ ^ 2 / P)) * Real.exp (-(‖y - g * z ()‖ ^ 2 / σSq - ‖y‖ ^ 2 / D)) =
        Real.exp (-(‖z () - mPost‖ ^ 2 / vPost)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [D, mPost, vPost]
    linarith
  calc
    Real.exp (-(‖z ()‖ ^ 2 / P)) / (Real.pi * P) *
        ((D / σSq) * Real.exp (-(‖y - g * z ()‖ ^ 2 / σSq - ‖y‖ ^ 2 / D)))
      = (Real.exp (-(‖z ()‖ ^ 2 / P)) *
          Real.exp (-(‖y - g * z ()‖ ^ 2 / σSq - ‖y‖ ^ 2 / D))) *
          ((D / σSq) / (Real.pi * P)) := by ring
    _ = Real.exp (-(‖z () - mPost‖ ^ 2 / vPost)) * ((D / σSq) / (Real.pi * P)) := by
          rw [hexp_prod]
    _ = Real.exp (-(‖z () - mPost‖ ^ 2 / vPost)) / (Real.pi * vPost) := by
          dsimp [vPost]
          field_simp [hP.ne', hσ.ne', hD.ne', Real.pi_pos.ne']

private lemma lintegral_exp_dvTestFun_slice_eq_one (g y : ℂ) {P σSq : ℝ}
    (hP : 0 < P) (hσ : 0 < σSq) :
    ∫⁻ s : ℂ, ENNReal.ofReal (Real.exp (dvTestFun g P σSq (s, y))) ∂complexGaussian1D 0 P =
      1 := by
  let D : ℝ := P * ‖g‖ ^ 2 + σSq
  let mPost : ℂ := ((P / D : ℝ) : ℂ) * (star g * y)
  let vPost : ℝ := P * σSq / D
  have hD : 0 < D := by dsimp [D]; positivity
  have hvPost : 0 < vPost := div_pos (mul_pos hP hσ) hD
  have hCP : (Matrix.of fun _ _ : Unit ↦ (P : ℂ)).PosDef := posDef_unitMatrix_ofReal hP
  have hCPost : (Matrix.of fun _ _ : Unit ↦ (vPost : ℂ)).PosDef :=
    posDef_unitMatrix_ofReal hvPost
  have hm_eval : Measurable (fun z : Unit → ℂ ↦ z ()) := measurable_pi_apply ()
  have hm_slice : Measurable fun s : ℂ ↦
      ENNReal.ofReal (Real.exp (dvTestFun g P σSq (s, y))) := by
    have hc : Continuous fun s : ℂ ↦ Real.exp (dvTestFun g P σSq (s, y)) :=
      Real.continuous_exp.comp ((continuous_dvTestFun g P σSq).comp (Continuous.prodMk_left y))
    exact hc.measurable.ennreal_ofReal
  have hm_unit : Measurable fun z : Unit → ℂ ↦
      ENNReal.ofReal (Real.exp (dvTestFun g P σSq (z (), y))) :=
    hm_slice.comp hm_eval
  have hzero : (fun _ : Unit ↦ (0 : ℂ)) = 0 := rfl
  rw [complexGaussian1D_def, hzero, lintegral_map hm_slice hm_eval,
    TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 hCP,
    lintegral_withDensity_eq_lintegral_mul volume
      (TauCeti.Probability.measurable_properComplexGaussianPDF 0 _) hm_unit]
  have hcongr :
      (TauCeti.Probability.properComplexGaussianPDF 0
          (Matrix.of fun _ _ : Unit ↦ (P : ℂ)) *
        fun z : Unit → ℂ ↦ ENNReal.ofReal (Real.exp (dvTestFun g P σSq (z (), y)))) =
      TauCeti.Probability.properComplexGaussianPDF
        (fun _ : Unit ↦ mPost) (Matrix.of fun _ _ : Unit ↦ (vPost : ℂ)) := by
    funext z
    simp only [Pi.mul_apply, TauCeti.Probability.properComplexGaussianPDF_eq_ofReal]
    rw [← ENNReal.ofReal_mul (TauCeti.Probability.properComplexGaussianPDFReal_nonneg _ _ _),
      pdf_mul_exp_dvTestFun_eq_posterior g y hP hσ z]
  rw [hcongr]
  exact TauCeti.Probability.lintegral_properComplexGaussianPDF_eq_one _ hCPost

private lemma integrable_and_integral_exp_dvTestFun (g : ℂ) {P σSq : ℝ}
    (hP : 0 < P) (hσ : 0 < σSq) (ν : Measure ℂ) [IsProbabilityMeasure ν] :
    Integrable (fun p : ℂ × ℂ ↦ Real.exp (dvTestFun g P σSq p))
        ((complexGaussian1D 0 P).prod ν) ∧
      ∫ p : ℂ × ℂ, Real.exp (dvTestFun g P σSq p)
          ∂((complexGaussian1D 0 P).prod ν) = 1 := by
  let μ₀ := complexGaussian1D 0 P
  let F : ℂ × ℂ → ℝ := fun p ↦ Real.exp (dvTestFun g P σSq p)
  have hF_cont : Continuous F := Real.continuous_exp.comp (continuous_dvTestFun g P σSq)
  have hF_nn : ∀ p, 0 ≤ F p := fun _ ↦ Real.exp_nonneg _
  have hlint : ∫⁻ p : ℂ × ℂ, ENNReal.ofReal (F p) ∂(μ₀.prod ν) = 1 := by
    rw [lintegral_prod_symm' _ hF_cont.measurable.ennreal_ofReal]
    dsimp only [F, μ₀]
    simp_rw [lintegral_exp_dvTestFun_slice_eq_one g _ hP hσ]
    simp [lintegral_const]
  have hint : Integrable F (μ₀.prod ν) := by
    refine ⟨hF_cont.measurable.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun p ↦ ‖F p‖ₑ) = fun p ↦ ENNReal.ofReal (F p) := by
      funext p
      exact Real.eNorm_eq_ofReal (hF_nn p)
    rw [heq, hlint]
    exact ENNReal.one_lt_top
  refine ⟨hint, ?_⟩
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hF_nn)
  rw [hlint] at hofReal
  have hint_nn : 0 ≤ ∫ p, F p ∂(μ₀.prod ν) := integral_nonneg hF_nn
  have h1 := congrArg ENNReal.toReal hofReal
  rwa [ENNReal.toReal_ofReal hint_nn, ENNReal.toReal_one] at h1

private lemma integrable_and_le_integral_dvTestFun
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (g : ℂ) {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq) {S E : Ω → ℂ}
    (hS : HasLaw S (complexGaussian1D 0 P) μ) (hE : MemLp E 2 μ)
    (hE_var : ∫ ω, ‖E ω‖ ^ 2 ∂μ ≤ σSq) (huncorr : ∫ ω, E ω * star (S ω) ∂μ = 0) :
    let Y : Ω → ℂ := fun ω ↦ g * S ω + E ω
    let ρ : Measure (ℂ × ℂ) := μ.map fun ω ↦ (S ω, Y ω)
    Integrable (dvTestFun g P σSq) ρ ∧
      complexAWGNCapacityNats g P σSq ≤ ∫ p, dvTestFun g P σSq p ∂ρ := by
  intro Y ρ
  have hD : 0 < P * ‖g‖ ^ 2 + σSq := by positivity
  have hS_L2 : MemLp S 2 μ := hS.memLp (memLp_id_complexGaussian1D 0 P 2 (by simp))
  have hS_star_L2 : MemLp (fun ω ↦ star (S ω)) 2 μ :=
    hS_L2.norm.mono' (continuous_star.measurable.comp_aemeasurable
      hS.aemeasurable).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ (norm_star _).le)
  have hS_sq_int : Integrable (fun ω ↦ ‖S ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hS.aemeasurable.aestronglyMeasurable).mp hS_L2
  have hE_sq_int : Integrable (fun ω ↦ ‖E ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hE.aestronglyMeasurable).mp hE
  have hES_int : Integrable (fun ω ↦ E ω * star (S ω)) μ :=
    hE.integrable_mul hS_star_L2
  let L : ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.lsmul ℝ ℂ (star g))
  have hcross_int : Integrable (fun ω ↦ (star g * (E ω * star (S ω))).re) μ :=
    L.integrable_comp hES_int
  have hcross_zero : ∫ ω, (star g * (E ω * star (S ω))).re ∂μ = 0 := by
    change ∫ ω, L (E ω * star (S ω)) ∂μ = 0
    rw [L.integral_comp_comm hES_int, huncorr, map_zero]
  have hS_sq_eq : ∫ ω, ‖S ω‖ ^ 2 ∂μ = P :=
    integral_norm_sq_of_hasLaw_complexGaussian1D hS hP
  have hY_meas : AEMeasurable Y μ :=
    ((measurable_const_mul g).comp_aemeasurable hS.aemeasurable).add
      hE.aestronglyMeasurable.aemeasurable
  have hSY_meas : AEMeasurable (fun ω ↦ (S ω, Y ω)) μ := hS.aemeasurable.prodMk hY_meas
  have h12_int : Integrable (fun ω ↦
      ‖g‖ ^ 2 * ‖S ω‖ ^ 2 + 2 * (star g * (E ω * star (S ω))).re) μ :=
    (hS_sq_int.const_mul _).add (hcross_int.const_mul 2)
  have hY_sq_eq :
      (fun ω ↦ ‖Y ω‖ ^ 2) =
        fun ω ↦ (‖g‖ ^ 2 * ‖S ω‖ ^ 2 + 2 * (star g * (E ω * star (S ω))).re) + ‖E ω‖ ^ 2 := by
    funext ω
    exact norm_add_mul_sq_eq g (S ω) (E ω)
  have hY_sq_int : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ := by
    rw [hY_sq_eq]
    exact h12_int.add hE_sq_int
  have hY_sq_integral : ∫ ω, ‖Y ω‖ ^ 2 ∂μ = ‖g‖ ^ 2 * P + ∫ ω, ‖E ω‖ ^ 2 ∂μ := by
    rw [hY_sq_eq, integral_add h12_int hE_sq_int,
      integral_add (hS_sq_int.const_mul _) (hcross_int.const_mul 2),
      integral_const_mul, integral_const_mul, hS_sq_eq, hcross_zero]
    ring
  have hsub_int : Integrable (fun ω ↦ complexAWGNCapacityNats g P σSq - ‖E ω‖ ^ 2 / σSq) μ :=
    (integrable_const _).sub (hE_sq_int.div_const σSq)
  have hpull_eq :
      (fun ω ↦ dvTestFun g P σSq (S ω, Y ω)) =
        fun ω ↦ (complexAWGNCapacityNats g P σSq - ‖E ω‖ ^ 2 / σSq) +
          ‖Y ω‖ ^ 2 / (P * ‖g‖ ^ 2 + σSq) := by
    funext ω
    unfold dvTestFun
    have hsub : Y ω - g * S ω = E ω := by dsimp [Y]; ring
    rw [hsub]
  have hpull_int : Integrable (fun ω ↦ dvTestFun g P σSq (S ω, Y ω)) μ := by
    rw [hpull_eq]
    exact hsub_int.add (hY_sq_int.div_const _)
  have hf_meas : AEStronglyMeasurable (dvTestFun g P σSq) ρ :=
    (continuous_dvTestFun g P σSq).measurable.aestronglyMeasurable
  have hf_int : Integrable (dvTestFun g P σSq) ρ :=
    (integrable_map_measure hf_meas hSY_meas).mpr hpull_int
  refine ⟨hf_int, ?_⟩
  rw [integral_map hSY_meas hf_meas, hpull_eq,
    integral_add hsub_int (hY_sq_int.div_const _),
    integral_sub (integrable_const _) (hE_sq_int.div_const σSq),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_div, integral_div,
    hY_sq_integral]
  set V := ∫ ω, ‖E ω‖ ^ 2 ∂μ
  have hdiff :
      complexAWGNCapacityNats g P σSq - V / σSq +
          (‖g‖ ^ 2 * P + V) / (P * ‖g‖ ^ 2 + σSq) =
        complexAWGNCapacityNats g P σSq +
          (σSq - V) * (P * ‖g‖ ^ 2) / (σSq * (P * ‖g‖ ^ 2 + σSq)) := by
    field_simp [hσ.ne', hD.ne']
    ring
  rw [hdiff]
  have hslack : 0 ≤ (σSq - V) * (P * ‖g‖ ^ 2) / (σSq * (P * ‖g‖ ^ 2 + σSq)) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hE_var) (by positivity)) (mul_pos hσ hD).le
  linarith

end Helpers

/-! ### Worst-case uncorrelated additive noise lower bounds -/

section WorstCaseBounds

/-- **Worst-case uncorrelated additive noise theorem** (in nats, `ℝ≥0∞` form): if
$S \sim \mathcal{CN}(0, P)$ ($0 \le P$) and $E \in L^2(\mu)$ satisfies $\int \|E\|^2\,d\mu \le
\sigma^2$ ($0 < \sigma^2$) and $\int E \overline{S}\,d\mu = 0$, then for every complex channel
gain $g \in \mathbb{C}$,
$$\mathrm{ofReal}\bigl(C_{\mathrm{nat}}(g, P, \sigma^2)\bigr) \le I(S; g S + E).$$ -/
theorem ofReal_complexAWGNCapacityNats_le_mutualInfoRV_of_uncorrelated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (g : ℂ) {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq) {S E : Ω → ℂ}
    (hS : HasLaw S (complexGaussian1D 0 P) μ) (hE : MemLp E 2 μ)
    (hE_var : ∫ ω, ‖E ω‖ ^ 2 ∂μ ≤ σSq) (huncorr : ∫ ω, E ω * star (S ω) ∂μ = 0) :
    ENNReal.ofReal (complexAWGNCapacityNats g P σSq) ≤
      mutualInfoRV S (fun ω ↦ g * S ω + E ω) μ := by
  rcases hP.eq_or_lt with rfl | hP_pos
  · simp
  · let Y : Ω → ℂ := fun ω ↦ g * S ω + E ω
    let ρ : Measure (ℂ × ℂ) := μ.map fun ω ↦ (S ω, Y ω)
    have hY_meas : AEMeasurable Y μ :=
      ((measurable_const_mul g).comp_aemeasurable hS.aemeasurable).add
        hE.aestronglyMeasurable.aemeasurable
    have hSY_meas : AEMeasurable (fun ω ↦ (S ω, Y ω)) μ := hS.aemeasurable.prodMk hY_meas
    have _ : IsProbabilityMeasure ρ :=
      (Measure.isProbabilityMeasure_map_iff hSY_meas).mpr inferInstance
    have hfst : ρ.fst = complexGaussian1D 0 P := by
      rw [Measure.fst_map_prodMk₀ hS.aemeasurable hY_meas, hS.map_eq]
    obtain ⟨hf_int, hf_le⟩ :=
      integrable_and_le_integral_dvTestFun g hP hσ hS hE hE_var huncorr
    obtain ⟨hef_int, hef_eq⟩ :=
      integrable_and_integral_exp_dvTestFun g hP_pos hσ ρ.snd
    rw [← hfst] at hef_int hef_eq
    have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf_int hef_int
    rw [hef_eq, Real.log_one, sub_zero] at hdv
    rw [mutualInfoRV_def, mutualInfo_def]
    exact (ENNReal.ofReal_le_ofReal hf_le).trans hdv

/-- **Worst-case uncorrelated additive noise theorem** (in bits, `ℝ` form): under the hypotheses of
`ofReal_complexAWGNCapacityNats_le_mutualInfoRV_of_uncorrelated`, whenever
`mutualInfoRV S (fun ω ↦ g * S ω + E ω) μ ≠ ∞`,
$$C_{\mathrm{bit}}(g, P, \sigma^2) \le \frac{I(S; g S + E)}{\log 2}.$$ -/
theorem complexAWGNCapacityBits_le_div_log_two_of_uncorrelated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (g : ℂ) {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq) {S E : Ω → ℂ}
    (hS : HasLaw S (complexGaussian1D 0 P) μ) (hE : MemLp E 2 μ)
    (hE_var : ∫ ω, ‖E ω‖ ^ 2 ∂μ ≤ σSq) (huncorr : ∫ ω, E ω * star (S ω) ∂μ = 0)
    (hfin : mutualInfoRV S (fun ω ↦ g * S ω + E ω) μ ≠ ∞) :
    complexAWGNCapacityBits g P σSq ≤
      (mutualInfoRV S (fun ω ↦ g * S ω + E ω) μ).toReal / Real.log 2 := by
  have hle := ENNReal.toReal_mono hfin
    (ofReal_complexAWGNCapacityNats_le_mutualInfoRV_of_uncorrelated g hP hσ hS hE hE_var huncorr)
  rw [ENNReal.toReal_ofReal (complexAWGNCapacityNats_nonneg hP hσ.le)] at hle
  rw [complexAWGNCapacityBits_eq_div_log_two]
  exact div_le_div_of_nonneg_right hle (Real.log_pos one_lt_two).le

/-- Unit-power ($P = 1$) specialization of
`ofReal_complexAWGNCapacityNats_le_mutualInfoRV_of_uncorrelated` for
$S \sim \mathcal{CN}(0, 1)$. -/
theorem ofReal_complexAWGNCapacityNats_le_mutualInfoRV_unit_of_uncorrelated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (g : ℂ) {σSq : ℝ} (hσ : 0 < σSq) {S E : Ω → ℂ}
    (hS : HasLaw S (complexGaussian1D 0 1) μ) (hE : MemLp E 2 μ)
    (hE_var : ∫ ω, ‖E ω‖ ^ 2 ∂μ ≤ σSq) (huncorr : ∫ ω, E ω * star (S ω) ∂μ = 0) :
    ENNReal.ofReal (complexAWGNCapacityNats g 1 σSq) ≤
      mutualInfoRV S (fun ω ↦ g * S ω + E ω) μ :=
  ofReal_complexAWGNCapacityNats_le_mutualInfoRV_of_uncorrelated
    g zero_le_one hσ hS hE hE_var huncorr

/-- Unit-power ($P = 1$) specialization of
`complexAWGNCapacityBits_le_div_log_two_of_uncorrelated` for
$S \sim \mathcal{CN}(0, 1)$. -/
theorem complexAWGNCapacityBits_le_div_log_two_unit_of_uncorrelated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (g : ℂ) {σSq : ℝ} (hσ : 0 < σSq) {S E : Ω → ℂ}
    (hS : HasLaw S (complexGaussian1D 0 1) μ) (hE : MemLp E 2 μ)
    (hE_var : ∫ ω, ‖E ω‖ ^ 2 ∂μ ≤ σSq) (huncorr : ∫ ω, E ω * star (S ω) ∂μ = 0)
    (hfin : mutualInfoRV S (fun ω ↦ g * S ω + E ω) μ ≠ ∞) :
    complexAWGNCapacityBits g 1 σSq ≤
      (mutualInfoRV S (fun ω ↦ g * S ω + E ω) μ).toReal / Real.log 2 :=
  complexAWGNCapacityBits_le_div_log_two_of_uncorrelated
    g zero_le_one hσ hS hE hE_var huncorr hfin

end WorstCaseBounds

/-! ### Exact worst-case attainment by independent proper complex Gaussian noise -/

section IndependentAttainment

private lemma map_add_const_complexGaussian1D_zero (c : ℂ) {σSq : ℝ} (hσ : 0 ≤ σSq) :
    (complexGaussian1D 0 σSq).map (fun e : ℂ ↦ c + e) = complexGaussian1D c σSq := by
  let C : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (σSq : ℂ)
  have hC : C.PosSemidef := posSemidef_unitMatrix_ofReal hσ
  have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure
    (fun _ : Unit ↦ (0 : ℂ)) hC (1 : Matrix Unit Unit ℂ) (fun _ : Unit ↦ c)
  have hmap : (fun e : ℂ ↦ c + e) ∘ (fun z : Unit → ℂ ↦ z ()) =
      (fun z : Unit → ℂ ↦ z ()) ∘
        (fun z : Unit → ℂ ↦ (1 : Matrix Unit Unit ℂ) *ᵥ z + fun _ : Unit ↦ c) := by
    funext z
    simp [add_comm]
  have hmean : (1 : Matrix Unit Unit ℂ) *ᵥ (fun _ : Unit ↦ (0 : ℂ)) + (fun _ : Unit ↦ c) =
      fun _ : Unit ↦ c := by
    ext ⟨⟩
    simp
  have hcov : (1 : Matrix Unit Unit ℂ) * C * (1 : Matrix Unit Unit ℂ)ᴴ = C := by
    simp
  have hm : Measurable (fun z : Unit → ℂ ↦ z ()) := measurable_pi_apply ()
  rw [complexGaussian1D_def, Measure.map_map (by fun_prop) hm, hmap,
    ← Measure.map_map hm (by fun_prop), haff, hmean, hcov, ← complexGaussian1D_def]

private lemma map_shear_prod_eq_compProd_complexAWGNKernel
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (g : ℂ) {σSq : ℝ} (hσ : 0 ≤ σSq) :
    (ν.prod (complexGaussian1D 0 σSq)).map (fun q : ℂ × ℂ ↦ (q.1, g * q.1 + q.2)) =
      ν ⊗ₘ complexAWGNKernel g σSq := by
  let Φ : ℂ × ℂ → ℂ × ℂ := fun q ↦ (q.1, g * q.1 + q.2)
  have hΦ : Measurable Φ := by fun_prop
  ext A hA
  rw [Measure.map_apply hΦ hA, Measure.prod_apply (hΦ hA), Measure.compProd_apply hA]
  refine lintegral_congr fun s ↦ ?_
  have hpre : Prod.mk s ⁻¹' (Φ ⁻¹' A) = (fun e : ℂ ↦ g * s + e) ⁻¹' (Prod.mk s ⁻¹' A) := rfl
  rw [hpre, ← Measure.map_apply (by fun_prop) (hA.preimage (measurable_prodMk_left)),
    map_add_const_complexGaussian1D_zero (g * s) hσ, complexAWGNKernel_apply]

/-- A centered scalar proper complex Gaussian noise $E \sim \mathcal{CN}(0, \sigma^2)$ independent
of an almost-everywhere measurable complex random variable $S$ has zero cross-correlation
$\int E \overline{S}\,d\mu = 0$. -/
theorem integral_mul_star_eq_zero_of_indepFun_complexGaussian1D
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {σSq : ℝ} {S E : Ω → ℂ} (hS : AEMeasurable S μ)
    (hE : HasLaw E (complexGaussian1D 0 σSq) μ) (hindep : S ⟂ᵢ[μ] E) :
    ∫ ω, E ω * star (S ω) ∂μ = 0 := by
  have hindep_star : E ⟂ᵢ[μ] (fun ω ↦ star (S ω)) :=
    (hindep.comp continuous_star.measurable measurable_id).symm
  have hS_meas : AEStronglyMeasurable (fun ω ↦ star (S ω)) μ :=
    (continuous_star.measurable.comp_aemeasurable hS).aestronglyMeasurable
  change (μ[E * fun ω ↦ star (S ω)]) = 0
  rw [hindep_star.integral_mul_eq_mul_integral hE.aemeasurable.aestronglyMeasurable hS_meas]
  have hE_zero : ∫ ω, E ω ∂μ = 0 := by
    have hm := integral_map hE.aemeasurable (f := fun z : ℂ ↦ z) aestronglyMeasurable_id
    rw [← hm, hE.map_eq, integral_id_complexGaussian1D]
  rw [hE_zero, zero_mul]

/-- **Exact worst-case attainment by independent proper complex Gaussian noise** (in nats): if
$S \sim \mathcal{CN}(0, P)$ ($0 \le P$) and $E \sim \mathcal{CN}(0, \sigma^2)$ ($0 < \sigma^2$)
are independent under $\mu$, then for every complex channel gain $g \in \mathbb{C}$,
$$I(S; g S + E) = \mathrm{ofReal}\bigl(C_{\mathrm{nat}}(g, P, \sigma^2)\bigr).$$ -/
theorem mutualInfoRV_eq_ofReal_complexAWGNCapacityNats_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (g : ℂ) {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq) {S E : Ω → ℂ}
    (hS : HasLaw S (complexGaussian1D 0 P) μ)
    (hE : HasLaw E (complexGaussian1D 0 σSq) μ)
    (hindep : S ⟂ᵢ[μ] E) :
    mutualInfoRV S (fun ω ↦ g * S ω + E ω) μ =
      ENNReal.ofReal (complexAWGNCapacityNats g P σSq) := by
  let Φ : ℂ × ℂ → ℂ × ℂ := fun q ↦ (q.1, g * q.1 + q.2)
  have hΦ : Measurable Φ := by fun_prop
  have hSE_meas : AEMeasurable (fun ω ↦ (S ω, E ω)) μ :=
    hS.aemeasurable.prodMk hE.aemeasurable
  have hjoint : (μ.map fun ω ↦ (S ω, g * S ω + E ω)) =
      (complexGaussian1D 0 P) ⊗ₘ complexAWGNKernel g σSq := by
    have hcomp : (fun ω ↦ (S ω, g * S ω + E ω)) = Φ ∘ fun ω ↦ (S ω, E ω) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hSE_meas,
      (indepFun_iff_map_prod_eq_prod_map_map hS.aemeasurable hE.aemeasurable).mp hindep,
      hS.map_eq, hE.map_eq, map_shear_prod_eq_compProd_complexAWGNKernel _ g hσ.le]
  rw [mutualInfoRV_def, hjoint, ← channelMutualInfo_def,
    channelMutualInfo_complexGaussian1D_complexAWGNKernel g hP hσ]

/-- **Exact worst-case attainment by independent proper complex Gaussian noise** (in bits): if
$S \sim \mathcal{CN}(0, P)$ ($0 \le P$) and $E \sim \mathcal{CN}(0, \sigma^2)$ ($0 < \sigma^2$)
are independent under $\mu$, then
$$\frac{I(S; g S + E)}{\log 2} = C_{\mathrm{bit}}(g, P, \sigma^2).$$ -/
theorem toReal_mutualInfoRV_div_log_two_eq_complexAWGNCapacityBits_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (g : ℂ) {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq) {S E : Ω → ℂ}
    (hS : HasLaw S (complexGaussian1D 0 P) μ)
    (hE : HasLaw E (complexGaussian1D 0 σSq) μ)
    (hindep : S ⟂ᵢ[μ] E) :
    (mutualInfoRV S (fun ω ↦ g * S ω + E ω) μ).toReal / Real.log 2 =
      complexAWGNCapacityBits g P σSq := by
  rw [mutualInfoRV_eq_ofReal_complexAWGNCapacityNats_of_indepFun g hP hσ hS hE hindep,
    ENNReal.toReal_ofReal (complexAWGNCapacityNats_nonneg hP hσ.le),
    complexAWGNCapacityBits_eq_div_log_two]

end IndependentAttainment

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma complexGaussian1D_singleton_eq_zero (m w : ℂ) {v : ℝ} (hv : 0 < v) :
    complexGaussian1D m v {w} = 0 := by
  have hm : Measurable (fun z : Unit → ℂ ↦ z ()) := measurable_pi_apply ()
  have hC : (Matrix.of fun _ _ : Unit ↦ (v : ℂ)).PosDef := posDef_unitMatrix_ofReal hv
  rw [complexGaussian1D_def, Measure.map_apply hm (measurableSet_singleton w),
    TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity _ hC]
  have hpre : (fun z : Unit → ℂ ↦ z ()) ⁻¹' {w} = {fun _ : Unit ↦ w} := by
    ext z
    simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun hz ↦ funext fun ⟨⟩ ↦ hz, fun hz ↦ congrFun hz ()⟩
  rw [hpre, withDensity_apply _ (measurableSet_singleton _)]
  have hvol : (volume : Measure (Unit → ℂ)) {fun _ : Unit ↦ w} = 0 := measure_singleton _
  simp [Measure.restrict_eq_zero.mpr hvol]

/-- **Worst-case attainment witness** at unit SNR ($g = 1, P = 1, \sigma^2 = 1$): on
$(\mathbb{C} \times \mathbb{C}, \mathcal{CN}(0, 1) \otimes \mathcal{CN}(0, 1))$, the coordinate
projections $S = \mathrm{fst}$ and $E = \mathrm{snd}$ satisfy all hypotheses of
`ofReal_complexAWGNCapacityNats_le_mutualInfoRV_of_uncorrelated` with equality
$\int \|E\|^2 = 1$ and $\int E \overline{S} = 0$, while achieving the exact lower bound
$I(S; S + E) = \log 2$ nats ($1$ bit). -/
theorem uncorrelated_complexGaussian1D_attainment_witness :
    let μ := (complexGaussian1D 0 1).prod (complexGaussian1D 0 1)
    let S : ℂ × ℂ → ℂ := Prod.fst
    let E : ℂ × ℂ → ℂ := Prod.snd
    HasLaw S (complexGaussian1D 0 1) μ ∧
      MemLp E 2 μ ∧
      ∫ p, ‖E p‖ ^ 2 ∂μ = 1 ∧
      ∫ p, E p * star (S p) ∂μ = 0 ∧
      mutualInfoRV S (fun p ↦ S p + E p) μ = ENNReal.ofReal (Real.log 2) ∧
      (mutualInfoRV S (fun p ↦ S p + E p) μ).toReal / Real.log 2 = 1 := by
  intro μ S E
  have hS : HasLaw S (complexGaussian1D 0 1) μ := measurePreserving_fst.hasLaw
  have hE_law : HasLaw E (complexGaussian1D 0 1) μ := measurePreserving_snd.hasLaw
  have hindep : S ⟂ᵢ[μ] E := ProbabilityTheory.indepFun_prod measurable_id measurable_id
  have hE_L2 : MemLp E 2 μ := hE_law.memLp (memLp_id_complexGaussian1D 0 1 2 (by simp))
  have hE_var : ∫ p, ‖E p‖ ^ 2 ∂μ = 1 :=
    integral_norm_sq_of_hasLaw_complexGaussian1D hE_law zero_le_one
  have huncorr : ∫ p, E p * star (S p) ∂μ = 0 :=
    integral_mul_star_eq_zero_of_indepFun_complexGaussian1D hS.aemeasurable hE_law hindep
  have hsum : (fun p : ℂ × ℂ ↦ S p + E p) = fun p ↦ (1 : ℂ) * S p + E p := by
    funext p
    simp
  refine ⟨hS, hE_L2, hE_var, huncorr, ?_, ?_⟩
  · rw [hsum,
      mutualInfoRV_eq_ofReal_complexAWGNCapacityNats_of_indepFun 1 zero_le_one zero_lt_one
        hS hE_law hindep,
      complexAWGNCapacityNats_def]
    norm_num
  · rw [hsum,
      toReal_mutualInfoRV_div_log_two_eq_complexAWGNCapacityBits_of_indepFun 1 zero_le_one
        zero_lt_one hS hE_law hindep,
      complexAWGNCapacityBits_one_one_one]

/-- **Strict inequality witness with equal second moment (dependent uncorrelated Rademacher
noise)**: on $\mathrm{Bool} \times \mathbb{C}$ under $\mathrm{Unif}(\mathrm{Bool}) \otimes
\mathcal{CN}(0, 1)$, let $S(b, z) = z$ and $E(b, z) = (\pm 1)_b \, z$. Then $S \sim
\mathcal{CN}(0, 1)$, $E \in L^2$ has exact unit variance $\int \|E\|^2 = 1$, and $E$ is
uncorrelated with $S$ ($\int E \overline{S} = 0$), yet $S + E = 2 S$ on $\{b = \mathrm{true}\}$,
forcing $I(S; S + E) = \infty > \log 2$. This witnesses both strict suboptimality of non-Gaussian
dependent uncorrelated noise at equal variance and the necessity of the finiteness hypothesis in
`complexAWGNCapacityBits_le_div_log_two_of_uncorrelated`. -/
theorem uncorrelated_rademacher_strict_inequality_witness :
    let μ := uniformBoolMeasure.prod (complexGaussian1D 0 1)
    let S : Bool × ℂ → ℂ := Prod.snd
    let E : Bool × ℂ → ℂ := fun p ↦ (if p.1 then (1 : ℂ) else -1) * p.2
    HasLaw S (complexGaussian1D 0 1) μ ∧
      MemLp E 2 μ ∧
      ∫ p, ‖E p‖ ^ 2 ∂μ = 1 ∧
      ∫ p, E p * star (S p) ∂μ = 0 ∧
      mutualInfoRV S (fun p ↦ S p + E p) μ = ∞ ∧
      ENNReal.ofReal (complexAWGNCapacityNats 1 1 1) <
        mutualInfoRV S (fun p ↦ S p + E p) μ := by
  intro μ S E
  have hS : HasLaw S (complexGaussian1D 0 1) μ := measurePreserving_snd.hasLaw
  have hS_L2 : MemLp S 2 μ := hS.memLp (memLp_id_complexGaussian1D 0 1 2 (by simp))
  have hnorm_E : ∀ p : Bool × ℂ, ‖E p‖ = ‖S p‖ := by
    rintro ⟨b, z⟩
    cases b <;> simp [E, S]
  have hE_meas : Measurable E := by
    refine Measurable.mul ?_ measurable_snd
    exact Measurable.ite ((measurableSet_singleton true).preimage measurable_fst)
      measurable_const measurable_const
  have hE_L2 : MemLp E 2 μ :=
    hS_L2.norm.mono' hE_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ (hnorm_E p).le)
  have hE_var : ∫ p, ‖E p‖ ^ 2 ∂μ = 1 := by
    simp_rw [hnorm_E]
    exact integral_norm_sq_of_hasLaw_complexGaussian1D hS zero_le_one
  have huncorr : ∫ p, E p * star (S p) ∂μ = 0 := by
    have hprod_eq : (fun p : Bool × ℂ ↦ E p * star (S p)) =
        fun p ↦ (if p.1 then (1 : ℂ) else -1) * (p.2 * star p.2) := by
      funext p
      dsimp [E, S]
      ring
    rw [hprod_eq, integral_prod_mul (μ := uniformBoolMeasure) (ν := complexGaussian1D 0 1)
      (f := fun b : Bool ↦ if b then (1 : ℂ) else -1) (g := fun z : ℂ ↦ z * star z)]
    have hbool : ∫ b : Bool, (if b then (1 : ℂ) else -1) ∂uniformBoolMeasure = 0 := by
      rw [integral_fintype Integrable.of_finite]
      simp only [Fintype.sum_bool, Measure.real, uniformBoolMeasure_singleton]
      norm_num
    rw [hbool, zero_mul]
  have hMI_top : mutualInfoRV S (fun p ↦ S p + E p) μ = ∞ := by
    let Y : Bool × ℂ → ℂ := fun p ↦ S p + E p
    let ρ : Measure (ℂ × ℂ) := μ.map fun p ↦ (S p, Y p)
    have hY_meas : Measurable Y := measurable_snd.add hE_meas
    have hSY_meas : Measurable fun p : Bool × ℂ ↦ (S p, Y p) := measurable_snd.prodMk hY_meas
    have _ : IsProbabilityMeasure ρ :=
      (Measure.isProbabilityMeasure_map_iff hSY_meas.aemeasurable).mpr inferInstance
    have hfst : ρ.fst = complexGaussian1D 0 1 := by
      rw [Measure.fst_map_prodMk measurable_snd hY_meas, hS.map_eq]
    let A : Set (ℂ × ℂ) := {q : ℂ × ℂ | q.1 ≠ 0 ∧ q.2 = 2 * q.1}
    have hA_meas : MeasurableSet A := by
      have h1 : MeasurableSet {q : ℂ × ℂ | q.1 ≠ 0} :=
        (isOpen_ne.preimage continuous_fst).measurableSet
      have h2 : MeasurableSet {q : ℂ × ℂ | q.2 = 2 * q.1} :=
        (isClosed_eq continuous_snd (continuous_const.mul continuous_fst)).measurableSet
      exact h1.inter h2
    have hρA_ne : ρ A ≠ 0 := by
      rw [Measure.map_apply hSY_meas hA_meas]
      have hpre : (fun p : Bool × ℂ ↦ (S p, Y p)) ⁻¹' A =
          ({true} : Set Bool) ×ˢ ({0}ᶜ : Set ℂ) := by
        ext ⟨b, z⟩
        cases b
        · simp [A, S, Y, E]
        · simp [A, S, Y, E, two_mul]
      rw [hpre, Measure.prod_prod, uniformBoolMeasure_singleton]
      have hcompl : complexGaussian1D 0 1 ({0}ᶜ : Set ℂ) = 1 := by
        rw [prob_compl_eq_one_sub (measurableSet_singleton (0 : ℂ)),
          complexGaussian1D_singleton_eq_zero 0 0 zero_lt_one, tsub_zero]
      rw [hcompl, mul_one]
      simp
    have hprodA_zero : (ρ.fst.prod ρ.snd) A = 0 := by
      rw [Measure.prod_apply_symm hA_meas]
      have hslice : ∀ y : ℂ, ρ.fst ((fun s : ℂ ↦ (s, y)) ⁻¹' A) = 0 := fun y ↦ by
        have hsub : (fun s : ℂ ↦ (s, y)) ⁻¹' A ⊆ {y / 2} := by
          intro s hs
          simp only [A, mem_preimage, Set.mem_ofPred_eq, mem_singleton_iff] at hs ⊢
          calc
            s = (2 * s) / 2 := by ring
            _ = y / 2 := by rw [hs.2]
        refine nonpos_iff_eq_zero.mp ?_
        calc
          ρ.fst ((fun s : ℂ ↦ (s, y)) ⁻¹' A) ≤ ρ.fst {y / 2} := measure_mono hsub
          _ = 0 := by rw [hfst]; exact complexGaussian1D_singleton_eq_zero 0 (y / 2) zero_lt_one
      simp_rw [hslice]
      simp
    rw [mutualInfoRV_def, mutualInfo_def]
    exact klDiv_of_not_ac fun hac ↦ hρA_ne (hac hprodA_zero)
  refine ⟨hS, hE_L2, hE_var, huncorr, hMI_top, ?_⟩
  rw [hMI_top]
  exact ENNReal.ofReal_lt_top

/-- **Finite-mutual-information strict inequality witness** for the real-bits lower bound at
$g = 1, P = 1, \sigma^2 = 1$: on $(\mathbb{C} \times \mathbb{C}, \mathcal{CN}(0, 1) \otimes
\mathcal{CN}(0, 1 / 3))$, the independent noise $E = \mathrm{snd} \sim \mathcal{CN}(0, 1 / 3)$
satisfies $\int \|E\|^2 = 1 / 3 \le 1$, $\int E \overline{S} = 0$, and
$I(S; S + E) < \infty$, while achieving $2 > 1 = C_{\mathrm{bit}}(1, 1, 1)$ bits. -/
theorem uncorrelated_subbudget_gaussian_strict_witness :
    let μ := (complexGaussian1D 0 1).prod (complexGaussian1D 0 (1 / 3))
    let S : ℂ × ℂ → ℂ := Prod.fst
    let E : ℂ × ℂ → ℂ := Prod.snd
    HasLaw S (complexGaussian1D 0 1) μ ∧
      MemLp E 2 μ ∧
      ∫ p, ‖E p‖ ^ 2 ∂μ ≤ 1 ∧
      ∫ p, E p * star (S p) ∂μ = 0 ∧
      mutualInfoRV S (fun p ↦ S p + E p) μ ≠ ∞ ∧
      complexAWGNCapacityBits 1 1 1 <
        (mutualInfoRV S (fun p ↦ S p + E p) μ).toReal / Real.log 2 := by
  intro μ S E
  have hS : HasLaw S (complexGaussian1D 0 1) μ := measurePreserving_fst.hasLaw
  have hE_law : HasLaw E (complexGaussian1D 0 (1 / 3)) μ := measurePreserving_snd.hasLaw
  have hindep : S ⟂ᵢ[μ] E := ProbabilityTheory.indepFun_prod measurable_id measurable_id
  have hE_L2 : MemLp E 2 μ := hE_law.memLp (memLp_id_complexGaussian1D 0 (1 / 3) 2 (by simp))
  have hE_var : ∫ p, ‖E p‖ ^ 2 ∂μ ≤ 1 := by
    rw [integral_norm_sq_of_hasLaw_complexGaussian1D hE_law (by norm_num)]
    norm_num
  have huncorr : ∫ p, E p * star (S p) ∂μ = 0 :=
    integral_mul_star_eq_zero_of_indepFun_complexGaussian1D hS.aemeasurable hE_law hindep
  have hsum : (fun p : ℂ × ℂ ↦ S p + E p) = fun p ↦ (1 : ℂ) * S p + E p := by
    funext p
    simp
  have hMI : mutualInfoRV S (fun p ↦ S p + E p) μ =
      ENNReal.ofReal (complexAWGNCapacityNats 1 1 (1 / 3)) := by
    rw [hsum]
    exact mutualInfoRV_eq_ofReal_complexAWGNCapacityNats_of_indepFun 1 zero_le_one (by norm_num)
      hS hE_law hindep
  have hbits : (mutualInfoRV S (fun p ↦ S p + E p) μ).toReal / Real.log 2 = 2 := by
    rw [hsum,
      toReal_mutualInfoRV_div_log_two_eq_complexAWGNCapacityBits_of_indepFun 1 zero_le_one
        (by norm_num) hS hE_law hindep,
      complexAWGNCapacityBits_eq_div_log_two, complexAWGNCapacityNats_def]
    have hfour : (1 : ℝ) + 1 * ‖(1 : ℂ)‖ ^ 2 / (1 / 3) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [hfour, Real.log_pow, Nat.cast_ofNat,
      mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  refine ⟨hS, hE_L2, hE_var, huncorr, ?_, ?_⟩
  · rw [hMI]
    exact ENNReal.ofReal_ne_top
  · rw [complexAWGNCapacityBits_one_one_one, hbits]
    norm_num

end Witnesses

end InformationTheory
