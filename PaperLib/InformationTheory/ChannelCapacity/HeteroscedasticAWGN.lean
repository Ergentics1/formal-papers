module

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Kernel.Composition.KernelLemmas
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Heteroscedastic AWGN Channel Capacity, Conditional Jensen Bounds, and Nested Garbling

This module develops the mutual-information and conditional mutual-information theory of
finite-dimensional heteroscedastic additive white Gaussian noise (AWGN) channels over
$\mathbb{R}^\iota$:

1. **Heteroscedastic AWGN Markov kernel**: `heteroscedasticAwgnKernel` maps
   $x \in \mathbb{R}^\iota$ to the product Gaussian law
   $\bigotimes_{i \in \iota} \mathcal{N}(x_i, v_i)$ with per-coordinate noise variances
   $v : \iota \to \mathbb{R}_{\ge 0}$, specializing to `awgnKernel` when $v$ is constant.
2. **Unconditional capacity upper bound and Gaussian optimality**: for any input probability
   measure $\mu$ with coordinate second moments and variances $\mathrm{Var}_\mu(x_i) \le P_i$,
   `channelMutualInfo_heteroscedasticAwgnKernel_le` establishes
   $I(\mu, \kappa_v) \le \sum_{i \in \iota} \frac{1}{2}\log(1 + P_i / v_i)$, while
   `channelMutualInfo_pi_gaussianReal_eq` shows exact equality for product Gaussian inputs.
3. **Conditional AWGN capacity with per-coordinate Jensen**: disintegrating along a conditioning
   variable $C$ and combining fiberwise channel bounds, the law of total variance, and Jensen's
   inequality for $u \mapsto \log(1 + u / v_i)$ yields
   `condMutualInfoRV_add_heteroscedastic_gaussian_le`:
   $I_P(X; X + N \mid C) \le \sum_{i \in \iota} \frac{1}{2}\log(1 + \bar{v}_i / v_i)$ whenever the
   expected conditional variance $\mathbb{E}[(X_i - \mathbb{E}[X_i \mid C])^2] \le \bar{v}_i$.
4. **Nested garbling monotonicity**: decomposing incremental independent noise $N_1 + N_2$ along
   the conditional Markov chain $(C, X) - (X + N_1) - (X + N_1 + N_2)$ yields
   `condMutualInfoRV_add_awgn_anti`, isotropic variance scaling
   `condMutualInfoRV_add_isotropic_awgn_anti`, and noise-dominance comparison
   `condMutualInfoRV_add_heteroscedastic_gaussian_anti`.
5. **Sharpness and strict garbling witnesses**: concrete two-coordinate heteroscedastic Gaussian
   capacity attainment (`exists_heteroscedasticAwgn_sharp_witness`) and conditional strict nested
   garbling (`exists_condMutualInfoRV_awgn_strict_garbling_witness`).

## Main declarations

* `InformationTheory.heteroscedasticAwgnKernel`,
  `InformationTheory.heteroscedasticAwgnKernel_def`,
  `InformationTheory.heteroscedasticAwgnKernel_apply`,
  `InformationTheory.instIsMarkovKernel_heteroscedasticAwgnKernel`,
  `InformationTheory.heteroscedasticAwgnKernel_const`
* `InformationTheory.channelMutualInfo_heteroscedasticAwgnKernel_le`,
  `InformationTheory.comp_heteroscedasticAwgnKernel_pi_gaussianReal`,
  `InformationTheory.channelMutualInfo_pi_gaussianReal_eq`
* `InformationTheory.sampleCondMutualInfo_add_heteroscedastic_gaussian_ae`,
  `InformationTheory.condMutualInfoRV_add_heteroscedastic_gaussian_le`
* `InformationTheory.hasLaw_add_pi_gaussianReal`,
  `InformationTheory.condMutualInfoRV_add_awgn_anti`,
  `InformationTheory.condMutualInfoRV_add_isotropic_awgn_anti`,
  `InformationTheory.condMutualInfoRV_add_heteroscedastic_gaussian_anti`,
  `InformationTheory.condMutualInfoRV_add_isotropic_gaussian_anti`
* `InformationTheory.exists_heteroscedasticAwgn_sharp_witness`,
  `InformationTheory.exists_condMutualInfoRV_awgn_strict_garbling_witness`
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open PaperLib.InformationTheory (channelMutualInfo channelMutualInfo_def)
open scoped ENNReal NNReal MeasureTheory

namespace InformationTheory

/-! ### Heteroscedastic AWGN Markov kernel and unconditional capacity bound -/

section HeteroscedasticKernel

private lemma measurable_gaussianReal_left (v : ℝ≥0) :
    Measurable fun m : ℝ ↦ gaussianReal m v := by
  by_cases hv : v = 0
  · subst hv
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp_rw [gaussianReal_zero_var, Measure.dirac_apply' _ hs]
    exact measurable_one.indicator hs
  · refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp_rw [gaussianReal_apply _ hv s]
    have hpdf : Measurable fun p : ℝ × ℝ ↦ gaussianPDF p.1 v p.2 :=
      ENNReal.measurable_ofReal.comp
        (measurable_uncurry_gaussianPDFReal.comp
          (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
    exact hpdf.lintegral_prod_right'

/-- The finite-dimensional heteroscedastic additive white Gaussian noise (AWGN) Markov kernel
mapping $x \in \mathbb{R}^\iota$ to $\bigotimes_{i \in \iota} \mathcal{N}(x_i, v_i)$. -/
@[expose] noncomputable def heteroscedasticAwgnKernel (ι : Type*) [Fintype ι] (v : ι → ℝ≥0) :
    Kernel (ι → ℝ) (ι → ℝ) where
  toFun x := Measure.pi fun i : ι ↦ gaussianReal (x i) (v i)
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    refine MeasurableSpace.induction_on_inter (m := MeasurableSpace.pi)
      (C := fun t _ ↦ Measurable fun x : ι → ℝ ↦
        (Measure.pi fun i : ι ↦ gaussianReal (x i) (v i)) t)
      generateFrom_pi.symm isPiSystem_pi (by simp) ?_ ?_ ?_ s hs
    · rintro t ⟨S, hS, rfl⟩
      simp_rw [Measure.pi_pi]
      refine Finset.measurable_prod _ fun i _ ↦ ?_
      exact ((Measure.measurable_coe (hS i trivial)).comp
        (measurable_gaussianReal_left (v i))).comp (measurable_pi_apply i)
    · intro t ht ih
      simp_rw [measure_compl ht (measure_ne_top _ _), measure_univ]
      exact measurable_const.sub ih
    · intro f hdisj hf ih
      simp_rw [measure_iUnion hdisj hf]
      exact Measurable.tsum ih

/-- Definitional unfolding of `heteroscedasticAwgnKernel`. -/
theorem heteroscedasticAwgnKernel_def (ι : Type*) [Fintype ι] (v : ι → ℝ≥0) :
    ⇑(heteroscedasticAwgnKernel ι v) =
      fun x ↦ Measure.pi fun i : ι ↦ gaussianReal (x i) (v i) :=
  rfl

/-- Pointwise evaluation of `heteroscedasticAwgnKernel`. -/
@[simp, grind =]
theorem heteroscedasticAwgnKernel_apply (ι : Type*) [Fintype ι] (v : ι → ℝ≥0) (x : ι → ℝ) :
    heteroscedasticAwgnKernel ι v x = Measure.pi fun i : ι ↦ gaussianReal (x i) (v i) := rfl

/-- `heteroscedasticAwgnKernel` is a Markov kernel for any variance vector `v : ι → ℝ≥0`. -/
instance instIsMarkovKernel_heteroscedasticAwgnKernel (ι : Type*) [Fintype ι] (v : ι → ℝ≥0) :
    IsMarkovKernel (heteroscedasticAwgnKernel ι v) :=
  ⟨fun x ↦ by rw [heteroscedasticAwgnKernel_apply]; infer_instance⟩

/-- When all coordinate noise variances are equal to `v`, `heteroscedasticAwgnKernel` coincides
with `InformationTheory.awgnKernel`. -/
@[simp]
theorem heteroscedasticAwgnKernel_const (ι : Type*) [Fintype ι] (v : ℝ≥0) :
    heteroscedasticAwgnKernel ι (fun _ ↦ v) = awgnKernel ι v :=
  Kernel.ext fun _ ↦ rfl

private lemma heteroscedasticAwgnKernel_apply_eq_map {ι : Type*} [Fintype ι]
    (v : ι → ℝ≥0) (x : ι → ℝ) :
    heteroscedasticAwgnKernel ι v x =
      (Measure.pi fun i : ι ↦ gaussianReal 0 (v i)).map (fun n ↦ x + n) := by
  rw [heteroscedasticAwgnKernel_apply]
  have hpi : (fun n : ι → ℝ ↦ x + n) = fun n i ↦ (fun y : ℝ ↦ x i + y) (n i) := rfl
  have hf : ∀ i : ι, AEMeasurable (fun y : ℝ ↦ x i + y) (gaussianReal 0 (v i)) := fun i ↦
    (measurable_const_add (x i)).aemeasurable
  rw [hpi, Measure.pi_map_pi hf]
  congr 1
  ext i
  rw [gaussianReal_map_const_add, zero_add]

private lemma map_add_prod_pi {ι : Type*} [Fintype ι]
    (μ ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    ((Measure.pi μ).prod (Measure.pi ν)).map (fun p : (ι → ℝ) × (ι → ℝ) ↦ p.1 + p.2) =
      Measure.pi fun i ↦ (μ i) ∗ (ν i) := by
  classical
  let f_add : (ι → ℝ) × (ι → ℝ) → ι → ℝ := fun p ↦ p.1 + p.2
  have hf_add : Measurable f_add := measurable_fst.add measurable_snd
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hf_add (MeasurableSet.univ_pi hs),
    Measure.prod_apply ((MeasurableSet.univ_pi hs).preimage hf_add)]
  have hpre : ∀ x : ι → ℝ,
      Prod.mk x ⁻¹' (f_add ⁻¹' Set.univ.pi s) =
        Set.univ.pi fun i ↦ {y : ℝ | x i + y ∈ s i} := fun x ↦ by
    ext y
    simp [f_add]
  simp_rw [hpre, Measure.pi_pi]
  let f : ι → ℝ → ℝ := fun i x ↦ (ν i).real {y : ℝ | x + y ∈ s i}
  have hf_meas : ∀ i : ι, Measurable (f i) := fun i ↦ by
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ∈ s i} :=
      (hs i).preimage (measurable_fst.add measurable_snd)
    exact (measurable_measure_prodMk_left hset).ennreal_toReal
  have hf_int : ∀ i : ι, Integrable (f i) (μ i) := fun i ↦
    Integrable.of_bound (hf_meas i).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  have hprod_ofReal : ∀ x : ι → ℝ,
      (∏ i : ι, ν i {y : ℝ | x i + y ∈ s i}) = ENNReal.ofReal (∏ i : ι, f i (x i)) := fun x ↦ by
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ measureReal_nonneg]
    exact Finset.prod_congr rfl fun i _ ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  simp_rw [hprod_ofReal]
  have hnonneg : ∀ x : ι → ℝ, 0 ≤ ∏ i : ι, f i (x i) := fun x ↦
    Finset.prod_nonneg fun i _ ↦ measureReal_nonneg
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hf_int)
    (ae_of_all _ hnonneg),
    MeasureTheory.integral_fintype_prod_eq_prod (fun i x ↦ f i x),
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ integral_nonneg fun _ ↦ measureReal_nonneg]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hf_int i) (ae_of_all _ fun _ ↦ measureReal_nonneg)]
  have hofReal_f : ∀ x : ℝ, ENNReal.ofReal (f i x) = ν i {y : ℝ | x + y ∈ s i} := fun x ↦
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  simp_rw [hofReal_f]
  have hadd_r : Measurable (fun x : ℝ × ℝ ↦ x.1 + x.2) := measurable_fst.add measurable_snd
  rw [Measure.conv, Measure.map_apply hadd_r (hs i),
    Measure.prod_apply ((hs i).preimage hadd_r)]
  rfl

private lemma integrable_kl_gaussian_coord {ι : Type*} (μ : Measure (ι → ℝ))
    [IsProbabilityMeasure μ] (i : ι) (m_i : ℝ) (v w : ℝ≥0)
    (hmem : MemLp (fun x : ι → ℝ ↦ x i) 2 μ) :
    Integrable (fun x : ι → ℝ ↦
      2⁻¹ * (Real.log ((w : ℝ) / (v : ℝ)) + ((v : ℝ) + (x i - m_i) ^ 2) / (w : ℝ) - 1)) μ := by
  have hsq : Integrable (fun x : ι → ℝ ↦ (x i - m_i) ^ 2) μ :=
    ((hmem.sub (memLp_const m_i))).integrable_sq
  have h1 : Integrable (fun x : ι → ℝ ↦ ((v : ℝ) + (x i - m_i) ^ 2) / (w : ℝ)) μ :=
    ((integrable_const (v : ℝ)).add hsq).div_const (w : ℝ)
  exact ((integrable_const _).add h1 |>.sub (integrable_const _)).const_mul 2⁻¹

private lemma integral_kl_gaussian_coord {ι : Type*} (μ : Measure (ι → ℝ))
    [IsProbabilityMeasure μ] (i : ι) (m_i : ℝ) (v w : ℝ≥0)
    (hmem : MemLp (fun x : ι → ℝ ↦ x i) 2 μ)
    (hm : m_i = ∫ x : ι → ℝ, x i ∂μ) :
    ∫ x : ι → ℝ,
        2⁻¹ * (Real.log ((w : ℝ) / (v : ℝ)) + ((v : ℝ) + (x i - m_i) ^ 2) / (w : ℝ) - 1) ∂μ =
      2⁻¹ * (Real.log ((w : ℝ) / (v : ℝ)) +
        ((v : ℝ) + Var[fun x : ι → ℝ ↦ x i; μ]) / (w : ℝ) - 1) := by
  have hsq : Integrable (fun x : ι → ℝ ↦ (x i - m_i) ^ 2) μ :=
    ((hmem.sub (memLp_const m_i))).integrable_sq
  have h1 : Integrable (fun x : ι → ℝ ↦ ((v : ℝ) + (x i - m_i) ^ 2) / (w : ℝ)) μ :=
    ((integrable_const (v : ℝ)).add hsq).div_const (w : ℝ)
  have hsub : ∫ x : ι → ℝ, (Real.log ((w : ℝ) / (v : ℝ)) +
      ((v : ℝ) + (x i - m_i) ^ 2) / (w : ℝ) - 1) ∂μ =
      (∫ x : ι → ℝ, (Real.log ((w : ℝ) / (v : ℝ)) +
        ((v : ℝ) + (x i - m_i) ^ 2) / (w : ℝ)) ∂μ) - ∫ _, (1 : ℝ) ∂μ :=
    integral_sub ((integrable_const _).add h1) (integrable_const _)
  have hadd : ∫ x : ι → ℝ, (Real.log ((w : ℝ) / (v : ℝ)) +
      ((v : ℝ) + (x i - m_i) ^ 2) / (w : ℝ)) ∂μ =
      (∫ _, Real.log ((w : ℝ) / (v : ℝ)) ∂μ) +
        ∫ x : ι → ℝ, ((v : ℝ) + (x i - m_i) ^ 2) / (w : ℝ) ∂μ :=
    integral_add (integrable_const _) h1
  rw [integral_const_mul, hsub, hadd, integral_div, integral_add (integrable_const _) hsq,
    integral_const, integral_const, integral_const, probReal_univ, smul_eq_mul, one_mul,
    one_smul, one_smul]
  have hvar_eq : ∫ x : ι → ℝ, (x i - m_i) ^ 2 ∂μ = Var[fun x : ι → ℝ ↦ x i; μ] := by
    simpa [hm] using (variance_eq_integral hmem.aemeasurable).symm
  rw [hvar_eq]

/-- **Heteroscedastic AWGN channel capacity upper bound**: if each coordinate `x ↦ x i` has finite
second moment and variance `Var[fun x ↦ x i; μ] ≤ P i` (`P i ≥ 0`) across a heteroscedastic AWGN
channel with coordinate noise variances `v i > 0`, then
`channelMutualInfo μ (heteroscedasticAwgnKernel ι v) ≤`
`  ENNReal.ofReal (∑ i, 2⁻¹ * log (1 + P i / v i))`. -/
theorem channelMutualInfo_heteroscedasticAwgnKernel_le {ι : Type*} [Fintype ι]
    (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] {v : ι → ℝ≥0} (hv : ∀ i, v i ≠ 0)
    {P : ι → ℝ} (hP : ∀ i, 0 ≤ P i)
    (hmem : ∀ i : ι, MemLp (fun x : ι → ℝ ↦ x i) 2 μ)
    (hvar : ∀ i : ι, Var[fun x : ι → ℝ ↦ x i; μ] ≤ P i) :
    channelMutualInfo μ (heteroscedasticAwgnKernel ι v) ≤
      ENNReal.ofReal (∑ i : ι, 2⁻¹ * Real.log (1 + P i / (v i : ℝ))) := by
  classical
  let m : ι → ℝ := fun i ↦ ∫ x : ι → ℝ, x i ∂μ
  let w : ι → ℝ≥0 := fun i ↦ v i + (P i).toNNReal
  have hw : ∀ i, w i ≠ 0 := fun i ↦ add_ne_zero.mpr (Or.inl (hv i))
  let ν : Measure (ι → ℝ) := Measure.pi fun i ↦ gaussianReal (m i) (w i)
  have hv_pos : ∀ i, (0 : ℝ) < (v i : ℝ) := fun i ↦
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv i))
  have hw_val : ∀ i, (w i : ℝ) = (v i : ℝ) + P i := fun i ↦ by
    simp [w, Real.coe_toNNReal (P i) (hP i)]
  have hw_pos : ∀ i, (0 : ℝ) < (w i : ℝ) := fun i ↦ by
    rw [hw_val i]
    linarith [hv_pos i, hP i]
  have hdual := channelMutualInfo_le_lintegral_klDiv μ (heteroscedasticAwgnKernel ι v) ν
  have hpoint : ∀ x : ι → ℝ,
      klDiv (heteroscedasticAwgnKernel ι v x) ν =
        ENNReal.ofReal (∑ i : ι,
          2⁻¹ * (Real.log ((w i : ℝ) / (v i : ℝ)) +
            ((v i : ℝ) + (x i - m i) ^ 2) / (w i : ℝ) - 1)) := fun x ↦ by
    rw [heteroscedasticAwgnKernel_apply]
    dsimp [ν]
    rw [klDiv_pi_gaussianReal x m hv hw, Finset.mul_sum]
  simp_rw [hpoint] at hdual
  let f_i : ι → (ι → ℝ) → ℝ := fun i x ↦
    2⁻¹ * (Real.log ((w i : ℝ) / (v i : ℝ)) +
      ((v i : ℝ) + (x i - m i) ^ 2) / (w i : ℝ) - 1)
  have hint_coord : ∀ i : ι, Integrable (f_i i) μ := fun i ↦
    integrable_kl_gaussian_coord μ i (m i) (v i) (w i) (hmem i)
  have hint_sum : Integrable (fun x : ι → ℝ ↦ ∑ i : ι, f_i i x) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_coord i
  have hnonneg : ∀ x : ι → ℝ, 0 ≤ ∑ i : ι, f_i i x := fun x ↦ by
    have hkl := toReal_klDiv_pi_gaussianReal x m hv hw
    have hkl_nn : 0 ≤ (klDiv (Measure.pi fun i ↦ gaussianReal (x i) (v i)) ν).toReal :=
      ENNReal.toReal_nonneg
    dsimp [ν] at hkl_nn
    rw [hkl, Finset.mul_sum] at hkl_nn
    exact hkl_nn
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sum (ae_of_all _ hnonneg)] at hdual
  refine hdual.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_coord i]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  change ∫ x : ι → ℝ,
      2⁻¹ * (Real.log ((w i : ℝ) / (v i : ℝ)) +
        ((v i : ℝ) + (x i - m i) ^ 2) / (w i : ℝ) - 1) ∂μ ≤ _
  rw [integral_kl_gaussian_coord μ i (m i) (v i) (w i) (hmem i) rfl]
  have hquot : ((v i : ℝ) + Var[fun x : ι → ℝ ↦ x i; μ]) / (w i : ℝ) ≤ 1 := by
    rw [div_le_one (hw_pos i), hw_val i]
    linarith [hvar i]
  have hdiv_eq : (w i : ℝ) / (v i : ℝ) = 1 + P i / (v i : ℝ) := by
    rw [hw_val i, add_div, div_self (hv_pos i).ne']
  rw [hdiv_eq]
  linarith

private lemma comp_heteroscedasticAwgnKernel_eq_map {ι : Type*} [Fintype ι]
    (μ : Measure (ι → ℝ)) (v : ι → ℝ≥0) :
    heteroscedasticAwgnKernel ι v ∘ₘ μ =
      (μ.prod (Measure.pi fun i : ι ↦ gaussianReal 0 (v i))).map
        (fun p : (ι → ℝ) × (ι → ℝ) ↦ p.1 + p.2) := by
  have hadd_meas : Measurable (fun p : (ι → ℝ) × (ι → ℝ) ↦ p.1 + p.2) :=
    measurable_fst.add measurable_snd
  ext s hs
  rw [Measure.bind_apply hs (heteroscedasticAwgnKernel ι v).aemeasurable,
    Measure.map_apply hadd_meas hs, Measure.prod_apply (hs.preimage hadd_meas)]
  refine lintegral_congr fun x ↦ ?_
  rw [heteroscedasticAwgnKernel_apply_eq_map,
    Measure.map_apply (measurable_const_add x) hs]
  rfl

/-- Output distribution of a product Gaussian input transmitted through
`heteroscedasticAwgnKernel`:
`heteroscedasticAwgnKernel ι v ∘ₘ (Measure.pi fun i ↦ gaussianReal (m i) (p i)) =
  Measure.pi fun i ↦ gaussianReal (m i) (p i + v i)`. -/
theorem comp_heteroscedasticAwgnKernel_pi_gaussianReal {ι : Type*} [Fintype ι]
    (m : ι → ℝ) (p v : ι → ℝ≥0) :
    heteroscedasticAwgnKernel ι v ∘ₘ (Measure.pi fun i ↦ gaussianReal (m i) (p i)) =
      Measure.pi fun i ↦ gaussianReal (m i) (p i + v i) := by
  rw [comp_heteroscedasticAwgnKernel_eq_map, map_add_prod_pi]
  congr 1
  ext i
  rw [gaussianReal_conv_gaussianReal, add_zero]

/-- **Gaussian capacity attainment**: a product Gaussian input
`μ = Measure.pi fun i ↦ gaussianReal (m i) (p i)` attains exact equality in the heteroscedastic
AWGN capacity bound:
`channelMutualInfo μ (heteroscedasticAwgnKernel ι v) =`
`  ENNReal.ofReal (∑ i, 2⁻¹ * log (1 + p i / v i))`. -/
theorem channelMutualInfo_pi_gaussianReal_eq {ι : Type*} [Fintype ι]
    (m : ι → ℝ) (p : ι → ℝ≥0) {v : ι → ℝ≥0} (hv : ∀ i, v i ≠ 0) :
    channelMutualInfo (Measure.pi fun i ↦ gaussianReal (m i) (p i))
        (heteroscedasticAwgnKernel ι v) =
      ENNReal.ofReal (∑ i : ι, 2⁻¹ * Real.log (1 + (p i : ℝ) / (v i : ℝ))) := by
  classical
  let μ : Measure (ι → ℝ) := Measure.pi fun i ↦ gaussianReal (m i) (p i)
  let w : ι → ℝ≥0 := fun i ↦ p i + v i
  have hw : ∀ i, w i ≠ 0 := fun i ↦ add_ne_zero.mpr (Or.inr (hv i))
  have hv_pos : ∀ i, (0 : ℝ) < (v i : ℝ) := fun i ↦
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv i))
  have hw_pos : ∀ i, (0 : ℝ) < (w i : ℝ) := fun i ↦
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hw i))
  rw [channelMutualInfo_eq_lintegral_klDiv μ (heteroscedasticAwgnKernel ι v),
    comp_heteroscedasticAwgnKernel_pi_gaussianReal]
  have hpoint : ∀ x : ι → ℝ,
      klDiv (heteroscedasticAwgnKernel ι v x)
          (Measure.pi fun i ↦ gaussianReal (m i) (p i + v i)) =
        ENNReal.ofReal (∑ i : ι,
          2⁻¹ * (Real.log ((w i : ℝ) / (v i : ℝ)) +
            ((v i : ℝ) + (x i - m i) ^ 2) / (w i : ℝ) - 1)) := fun x ↦ by
    rw [heteroscedasticAwgnKernel_apply, klDiv_pi_gaussianReal x m hv hw, Finset.mul_sum]
  simp_rw [hpoint]
  have hmem : ∀ i : ι, MemLp (fun x : ι → ℝ ↦ x i) 2 μ := fun i ↦
    (memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun j ↦ gaussianReal (m j) (p j)) i)
  let f_i : ι → (ι → ℝ) → ℝ := fun i x ↦
    2⁻¹ * (Real.log ((w i : ℝ) / (v i : ℝ)) +
      ((v i : ℝ) + (x i - m i) ^ 2) / (w i : ℝ) - 1)
  have hint_coord : ∀ i : ι, Integrable (f_i i) μ := fun i ↦
    integrable_kl_gaussian_coord μ i (m i) (v i) (w i) (hmem i)
  have hint_sum : Integrable (fun x : ι → ℝ ↦ ∑ i : ι, f_i i x) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_coord i
  have hnonneg : ∀ x : ι → ℝ, 0 ≤ ∑ i : ι, f_i i x := fun x ↦ by
    have hkl := toReal_klDiv_pi_gaussianReal x m hv hw
    have hkl_nn : 0 ≤ (klDiv (Measure.pi fun i ↦ gaussianReal (x i) (v i))
        (Measure.pi fun i ↦ gaussianReal (m i) (w i))).toReal := ENNReal.toReal_nonneg
    rw [hkl, Finset.mul_sum] at hkl_nn
    exact hkl_nn
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sum (ae_of_all _ hnonneg)]
  congr 1
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_coord i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmean : m i = ∫ x : ι → ℝ, x i ∂μ := by
    symm
    rw [integral_eval, integral_id_gaussianReal]
  have hvar : Var[fun x : ι → ℝ ↦ x i; μ] = (p i : ℝ) := by
    have hlaw := (measurePreserving_eval (fun j ↦ gaussianReal (m j) (p j)) i).hasLaw
    rw [hlaw.variance_eq, variance_id_gaussianReal]
  change ∫ x : ι → ℝ,
      2⁻¹ * (Real.log ((w i : ℝ) / (v i : ℝ)) +
        ((v i : ℝ) + (x i - m i) ^ 2) / (w i : ℝ) - 1) ∂μ = _
  rw [integral_kl_gaussian_coord μ i (m i) (v i) (w i) (hmem i) hmean, hvar]
  have hw_eq : (w i : ℝ) = (p i : ℝ) + (v i : ℝ) := by simp [w]
  rw [hw_eq]
  have hquot : ((v i : ℝ) + (p i : ℝ)) / ((p i : ℝ) + (v i : ℝ)) = 1 := by
    rw [add_comm (v i : ℝ) (p i : ℝ)]
    exact div_self (hw_eq ▸ (hw_pos i).ne')
  have hdiv_eq : ((p i : ℝ) + (v i : ℝ)) / (v i : ℝ) = 1 + (p i : ℝ) / (v i : ℝ) := by
    rw [add_comm (p i : ℝ) (v i : ℝ), add_div, div_self (hv_pos i).ne']
  rw [hquot, hdiv_eq]
  ring

end HeteroscedasticKernel

/-! ### Conditional heteroscedastic AWGN capacity via per-coordinate Jensen -/

section ConditionalAWGN

private lemma map_prod_add_eq_compProd_awgn {Ω ι γ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {X N : Ω → ι → ℝ} {C : Ω → γ} {vN : ι → ℝ≥0}
    (hX : Measurable X) (hN : Measurable N) (hC : Measurable C)
    (hN_law : HasLaw N (Measure.pi fun i ↦ gaussianReal 0 (vN i)) P)
    (hind : IndepFun (fun ω ↦ (C ω, X ω)) N P) :
    P.map (fun ω ↦ (C ω, (X ω, X ω + N ω))) =
      (P.map C) ⊗ₘ (condDistrib X C P ⊗ₖ
        Kernel.prodMkLeft γ (heteroscedasticAwgnKernel ι vN)) := by
  let νN : Measure (ι → ℝ) := Measure.pi fun i ↦ gaussianReal 0 (vN i)
  let ψ : (γ × (ι → ℝ)) × (ι → ℝ) → γ × ((ι → ℝ) × (ι → ℝ)) :=
    fun q ↦ (q.1.1, (q.1.2, q.1.2 + q.2))
  have hψ : Measurable ψ :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk (measurable_fst.snd.add measurable_snd))
  have hCXN : P.map (fun ω ↦ ((C ω, X ω), N ω)) = (P.map fun ω ↦ (C ω, X ω)).prod νN := by
    rw [hind.map_prod_eq_prod_map_map (hC.prodMk hX).aemeasurable hN.aemeasurable, hN_law.map_eq]
  have hmap : P.map (fun ω ↦ (C ω, (X ω, X ω + N ω))) =
      (((P.map C) ⊗ₘ condDistrib X C P).prod νN).map ψ := by
    rw [compProd_map_condDistrib hC.aemeasurable hX.aemeasurable, ← hCXN,
      Measure.map_map hψ ((hC.prodMk hX).prodMk hN)]
    rfl
  rw [hmap]
  ext s hs
  rw [Measure.map_apply hψ hs, Measure.prod_apply (hs.preimage hψ),
    Measure.compProd_apply hs]
  have hset_cx : (fun cx : γ × (ι → ℝ) ↦ νN (Prod.mk cx ⁻¹' (ψ ⁻¹' s))) =
      fun cx ↦ (heteroscedasticAwgnKernel ι vN cx.2)
        {y : ι → ℝ | (cx.1, (cx.2, y)) ∈ s} := by
    ext ⟨c, x⟩
    dsimp only
    change νN {n : ι → ℝ | (c, (x, x + n)) ∈ s} = _
    have hsect : MeasurableSet {y : ι → ℝ | (c, (x, y)) ∈ s} :=
      measurable_prodMk_left (measurable_prodMk_left hs)
    rw [heteroscedasticAwgnKernel_apply_eq_map,
      Measure.map_apply (measurable_const_add x) hsect]
    rfl
  rw [hset_cx, Measure.lintegral_compProd]
  · refine lintegral_congr fun c ↦ ?_
    rw [Kernel.compProd_apply (measurable_prodMk_left hs)]
    refine lintegral_congr fun x ↦ ?_
    rw [Kernel.prodMkLeft_apply]
    rfl
  · have hset : MeasurableSet
        ((fun q : (γ × (ι → ℝ)) × (ι → ℝ) ↦ (q.1.1, (q.1.2, q.2))) ⁻¹' s) :=
      hs.preimage (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact Kernel.measurable_kernel_prodMk_left
      (κ := Kernel.prodMkLeft γ (heteroscedasticAwgnKernel ι vN)) hset

/-- Almost-everywhere fiberwise identification of sample conditional mutual information across an
independent heteroscedastic Gaussian noise channel:
`sampleCondMutualInfo X (fun ω ↦ X ω + N ω) C P c =
  channelMutualInfo (condDistrib X C P c) (heteroscedasticAwgnKernel ι vN)`. -/
theorem sampleCondMutualInfo_add_heteroscedastic_gaussian_ae
    {Ω ι γ : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X N : Ω → ι → ℝ} {C : Ω → γ} {vN : ι → ℝ≥0}
    (hX : Measurable X) (hN : Measurable N) (hC : Measurable C)
    (hN_law : HasLaw N (Measure.pi fun i ↦ gaussianReal 0 (vN i)) P)
    (hind : IndepFun (fun ω ↦ (C ω, X ω)) N P) :
    ∀ᵐ c ∂(P.map C),
      sampleCondMutualInfo X (fun ω ↦ X ω + N ω) C P c =
        channelMutualInfo (condDistrib X C P c) (heteroscedasticAwgnKernel ι vN) := by
  let κpair : Kernel γ ((ι → ℝ) × (ι → ℝ)) :=
    condDistrib X C P ⊗ₖ Kernel.prodMkLeft γ (heteroscedasticAwgnKernel ι vN)
  have hcomp : P.map (fun ω ↦ (C ω, (X ω, X ω + N ω))) = (P.map C) ⊗ₘ κpair :=
    map_prod_add_eq_compProd_awgn hX hN hC hN_law hind
  have hae : condDistrib (fun ω ↦ (X ω, X ω + N ω)) C P =ᵐ[P.map C] κpair :=
    condDistrib_ae_eq_of_measure_eq_compProd hC.aemeasurable (hX.prodMk (hX.add hN)).aemeasurable
      hcomp
  filter_upwards [hae] with c hc
  rw [sampleCondMutualInfo_def, hc, channelMutualInfo_def]
  dsimp [κpair]
  congr 1
  ext s hs
  rw [Kernel.compProd_apply hs, Measure.compProd_apply hs]
  refine lintegral_congr fun x ↦ ?_
  rw [Kernel.prodMkLeft_apply]

private lemma concaveOn_log_one_add_div {σSq : ℝ} (hσ : 0 < σSq) :
    ConcaveOn ℝ (Ici 0) (fun u : ℝ ↦ Real.log (1 + u / σSq)) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1x : 0 < 1 + x / σSq := by
    have := div_nonneg (show 0 ≤ x from hx) hσ.le
    linarith
  have h1y : 0 < 1 + y / σSq := by
    have := div_nonneg (show 0 ≤ y from hy) hσ.le
    linarith
  have hlin : 1 + (a * x + b * y) / σSq = a * (1 + x / σSq) + b * (1 + y / σSq) := by
    calc 1 + (a * x + b * y) / σSq
        = (a + b) + (a * x + b * y) / σSq := by rw [hab]
      _ = a * (1 + x / σSq) + b * (1 + y / σSq) := by ring
  simpa only [smul_eq_mul, ← hlin] using strictConcaveOn_log_Ioi.concaveOn.2 h1x h1y ha hb hab

private lemma continuousOn_log_one_add_div {σSq : ℝ} (hσ : 0 < σSq) :
    ContinuousOn (fun u : ℝ ↦ Real.log (1 + u / σSq)) (Ici 0) := by
  refine ContinuousOn.log (by fun_prop) fun u hu ↦ ?_
  have := div_nonneg (show 0 ≤ u from hu) hσ.le
  linarith

/-- **Conditional heteroscedastic AWGN capacity bound with per-coordinate Jensen**:
if `N` has law `Measure.pi fun i ↦ gaussianReal 0 (vN i)` (`∀ i, vN i ≠ 0`), `N` is independent of
`(C, X)`, each coordinate `X · i` is in `L²(P)`, and the expected conditional variance satisfies
`∫ ω, (X ω i - P[fun ω' ↦ X ω' i | MeasurableSpace.comap C inferInstance] ω) ^ 2 ∂P ≤ v_bar i`,
then
`condMutualInfoRV X (fun ω ↦ X ω + N ω) C P ≤
  ENNReal.ofReal (∑ i, 2⁻¹ * log (1 + v_bar i / vN i))`. -/
theorem condMutualInfoRV_add_heteroscedastic_gaussian_le
    {Ω ι γ : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X N : Ω → ι → ℝ} {C : Ω → γ} {vN : ι → ℝ≥0}
    (hX : Measurable X) (hN : Measurable N) (hC : Measurable C)
    (hN_law : HasLaw N (Measure.pi fun i ↦ gaussianReal 0 (vN i)) P)
    (hvN : ∀ i, vN i ≠ 0)
    (hind : IndepFun (fun ω ↦ (C ω, X ω)) N P)
    (hmem : ∀ i : ι, MemLp (fun ω ↦ X ω i) 2 P)
    {v_bar : ι → ℝ}
    (hvar : ∀ i : ι,
      ∫ ω, (X ω i - P[fun ω' ↦ X ω' i | MeasurableSpace.comap C inferInstance] ω) ^ 2 ∂P ≤
        v_bar i) :
    condMutualInfoRV X (fun ω ↦ X ω + N ω) C P ≤
      ENNReal.ofReal (∑ i : ι, 2⁻¹ * Real.log (1 + v_bar i / (vN i : ℝ))) := by
  classical
  let m : ι → γ → ℝ := fun i c ↦ ∫ x : ι → ℝ, x i ∂(condDistrib X C P c)
  let V : ι → γ → ℝ := fun i c ↦ Var[fun x : ι → ℝ ↦ x i; condDistrib X C P c]
  have hm_meas : ∀ i : ι, Measurable (m i) := fun i ↦ by
    have hsm : StronglyMeasurable (fun q : γ × (ι → ℝ) ↦ q.2 i) :=
      ((measurable_pi_apply i).comp measurable_snd).stronglyMeasurable
    exact (StronglyMeasurable.integral_condDistrib (Y := X) (X := C) (μ := P) hsm).measurable
  have hmem_cd : ∀ i : ι,
      ∀ᵐ c ∂(P.map C), MemLp (fun x : ι → ℝ ↦ x i) 2 (condDistrib X C P c) := fun i ↦ by
    have hsq_P : Integrable (fun ω ↦ (X ω i) ^ 2) P := (hmem i).integrable_sq
    have hsq_map : Integrable (fun cx : γ × (ι → ℝ) ↦ (cx.2 i) ^ 2)
        (P.map fun ω ↦ (C ω, X ω)) :=
      (integrable_map_measure
        (((measurable_pi_apply i).pow_const 2).comp measurable_snd).aestronglyMeasurable
        (hC.prodMk hX).aemeasurable).mpr hsq_P
    filter_upwards [hsq_map.condDistrib_ae_map hC.aemeasurable hX.aemeasurable] with c hc
    exact (memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable).mpr hc
  have hmem_all : ∀ᵐ c ∂(P.map C),
      ∀ i : ι, MemLp (fun x : ι → ℝ ↦ x i) 2 (condDistrib X C P c) :=
    ae_all_iff.mpr hmem_cd
  have hsq_cd_int : ∀ i : ι,
      Integrable (fun c ↦ ∫ x : ι → ℝ, (x i) ^ 2 ∂(condDistrib X C P c)) (P.map C) := fun i ↦ by
    have hsq_P : Integrable (fun ω ↦ (X ω i) ^ 2) P := (hmem i).integrable_sq
    have hsq_map : Integrable (fun cx : γ × (ι → ℝ) ↦ (cx.2 i) ^ 2)
        (P.map fun ω ↦ (C ω, X ω)) :=
      (integrable_map_measure
        (((measurable_pi_apply i).pow_const 2).comp measurable_snd).aestronglyMeasurable
        (hC.prodMk hX).aemeasurable).mpr hsq_P
    exact hsq_map.integral_condDistrib_map hC.aemeasurable hX.aemeasurable
  have hV_ae : ∀ i : ι,
      V i =ᵐ[P.map C]
        fun c ↦ (∫ x : ι → ℝ, (x i) ^ 2 ∂(condDistrib X C P c)) - (m i c) ^ 2 := fun i ↦ by
    filter_upwards [hmem_cd i] with c hc
    simpa [V, m] using variance_eq_sub hc
  have hV_meas : ∀ i : ι, AEStronglyMeasurable (V i) (P.map C) := fun i ↦ by
    have hsm : StronglyMeasurable (fun q : γ × (ι → ℝ) ↦ (q.2 i) ^ 2) :=
      (((measurable_pi_apply i).pow_const 2).comp measurable_snd).stronglyMeasurable
    have hdiff_meas : Measurable fun c ↦
        (∫ x : ι → ℝ, (x i) ^ 2 ∂(condDistrib X C P c)) - (m i c) ^ 2 :=
      (StronglyMeasurable.integral_condDistrib (Y := X) (X := C) (μ := P) hsm).measurable.sub
        ((hm_meas i).pow_const 2)
    exact hdiff_meas.aestronglyMeasurable.congr (hV_ae i).symm
  have hV_le_sq : ∀ i : ι,
      ∀ᵐ c ∂(P.map C), ‖V i c‖ ≤ ∫ x : ι → ℝ, (x i) ^ 2 ∂(condDistrib X C P c) := fun i ↦ by
    filter_upwards [hmem_cd i] with c hc
    have hnn : 0 ≤ V i c := variance_nonneg _ _
    have hsub : V i c = (∫ x : ι → ℝ, (x i) ^ 2 ∂(condDistrib X C P c)) - (m i c) ^ 2 := by
      simpa [V, m] using variance_eq_sub hc
    rw [Real.norm_of_nonneg hnn, hsub]
    linarith [sq_nonneg (m i c)]
  have hV_int : ∀ i : ι, Integrable (V i) (P.map C) := fun i ↦
    (hsq_cd_int i).mono' (hV_meas i) (hV_le_sq i)
  have hm_sq_int : ∀ i : ι, Integrable (fun c ↦ (m i c) ^ 2) (P.map C) := fun i ↦ by
    refine (hsq_cd_int i).mono' ((hm_meas i).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hV_ae i] with c hc
    have hnn : 0 ≤ V i c := variance_nonneg _ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    linarith
  have htot_var : ∀ i : ι,
      ∫ c, V i c ∂(P.map C) =
        ∫ ω, (X ω i - P[fun ω' ↦ X ω' i | MeasurableSpace.comap C inferInstance] ω) ^ 2 ∂P :=
    fun i ↦ by
    have hV_eq_int : ∀ᵐ c ∂(P.map C),
        V i c = ∫ x : ι → ℝ, (x i - m i c) ^ 2 ∂(condDistrib X C P c) := by
      filter_upwards [hmem_cd i] with c hc
      simpa [V, m] using variance_eq_integral hc.aemeasurable
    have hsub_prod_int : Integrable (fun cx : γ × (ι → ℝ) ↦ (cx.2 i - m i cx.1) ^ 2)
        ((P.map C) ⊗ₘ condDistrib X C P) := by
      rw [compProd_map_condDistrib hC.aemeasurable hX.aemeasurable]
      have hmeas_cx : Measurable fun cx : γ × (ι → ℝ) ↦ (cx.2 i - m i cx.1) ^ 2 :=
        ((measurable_pi_apply i).comp measurable_snd |>.sub
          ((hm_meas i).comp measurable_fst)).pow_const 2
      have h2_sq : Integrable (fun cx : γ × (ι → ℝ) ↦ 2 * (cx.2 i) ^ 2)
          (P.map fun ω ↦ (C ω, X ω)) :=
        ((integrable_map_measure
          (((measurable_pi_apply i).pow_const 2).comp measurable_snd).aestronglyMeasurable
          (hC.prodMk hX).aemeasurable).mpr (hmem i).integrable_sq).const_mul 2
      have hm_P : Integrable (fun ω ↦ (m i (C ω)) ^ 2) P :=
        (hm_sq_int i).comp_aemeasurable hC.aemeasurable
      have hm_fst : AEStronglyMeasurable (fun cx : γ × (ι → ℝ) ↦ (m i cx.1) ^ 2)
          (P.map fun ω ↦ (C ω, X ω)) :=
        (((hm_meas i).pow_const 2).comp measurable_fst).aestronglyMeasurable
      have h2_m : Integrable (fun cx : γ × (ι → ℝ) ↦ 2 * (m i cx.1) ^ 2)
          (P.map fun ω ↦ (C ω, X ω)) :=
        ((integrable_map_measure hm_fst (hC.prodMk hX).aemeasurable).mpr hm_P).const_mul 2
      refine (h2_sq.add h2_m).mono' hmeas_cx.aestronglyMeasurable (ae_of_all _ fun cx ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      change (cx.2 i - m i cx.1) ^ 2 ≤ 2 * (cx.2 i) ^ 2 + 2 * (m i cx.1) ^ 2
      nlinarith [sq_nonneg (cx.2 i + m i cx.1)]
    have hce_ae :
        P[fun ω' ↦ X ω' i | MeasurableSpace.comap C inferInstance] =ᵐ[P]
          fun ω ↦ m i (C ω) := by
      simpa [m] using condExp_ae_eq_integral_condDistrib hC hX.aemeasurable
        (measurable_pi_apply i).stronglyMeasurable ((hmem i).integrable one_le_two)
    calc ∫ c, V i c ∂(P.map C)
        = ∫ c, ∫ x : ι → ℝ, (x i - m i c) ^ 2 ∂(condDistrib X C P c) ∂(P.map C) :=
          integral_congr_ae hV_eq_int
      _ = ∫ cx : γ × (ι → ℝ), (cx.2 i - m i cx.1) ^ 2
            ∂((P.map C) ⊗ₘ condDistrib X C P) :=
          (Measure.integral_compProd hsub_prod_int).symm
      _ = ∫ cx : γ × (ι → ℝ), (cx.2 i - m i cx.1) ^ 2 ∂(P.map fun ω ↦ (C ω, X ω)) := by
          rw [compProd_map_condDistrib hC.aemeasurable hX.aemeasurable]
      _ = ∫ ω, (X ω i - m i (C ω)) ^ 2 ∂P := by
          refine integral_map (hC.prodMk hX).aemeasurable ?_
          rw [← compProd_map_condDistrib hC.aemeasurable hX.aemeasurable]
          exact hsub_prod_int.aestronglyMeasurable
      _ = ∫ ω, (X ω i - P[fun ω' ↦ X ω' i | MeasurableSpace.comap C inferInstance] ω) ^ 2 ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hce_ae] with ω hω
          rw [hω]
  have hvN_pos : ∀ i, (0 : ℝ) < (vN i : ℝ) := fun i ↦
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hvN i))
  let g_i : ι → γ → ℝ := fun i c ↦ 2⁻¹ * Real.log (1 + V i c / (vN i : ℝ))
  have hg_nn : ∀ i c, 0 ≤ g_i i c := fun i c ↦ by
    refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
    have := div_nonneg (variance_nonneg (fun x : ι → ℝ ↦ x i) (condDistrib X C P c))
      (hvN_pos i).le
    linarith
  have hg_int : ∀ i : ι, Integrable (g_i i) (P.map C) := fun i ↦ by
    have hm_g : AEStronglyMeasurable (g_i i) (P.map C) :=
      ((measurable_const.mul (Real.measurable_log.comp
        (measurable_const.add (measurable_id.div_const (vN i : ℝ))))).comp_aemeasurable
        (hV_meas i).aemeasurable).aestronglyMeasurable
    refine ((hV_int i).div_const (2 * (vN i : ℝ))).mono' hm_g (ae_of_all _ fun c ↦ ?_)
    rw [Real.norm_of_nonneg (hg_nn i c)]
    have hpos : 0 < 1 + V i c / (vN i : ℝ) := by
      have := div_nonneg (variance_nonneg (fun x : ι → ℝ ↦ x i) (condDistrib X C P c))
        (hvN_pos i).le
      linarith
    have hlog := Real.log_le_sub_one_of_pos hpos
    calc 2⁻¹ * Real.log (1 + V i c / (vN i : ℝ))
        ≤ 2⁻¹ * (V i c / (vN i : ℝ)) := by linarith
      _ = V i c / (2 * (vN i : ℝ)) := by ring
  have hsample_bound : ∀ᵐ c ∂(P.map C),
      sampleCondMutualInfo X (fun ω ↦ X ω + N ω) C P c ≤
        ENNReal.ofReal (∑ i : ι, g_i i c) := by
    filter_upwards [sampleCondMutualInfo_add_heteroscedastic_gaussian_ae hX hN hC hN_law hind,
      hmem_all] with c hc_sample hc_mem
    rw [hc_sample]
    exact channelMutualInfo_heteroscedasticAwgnKernel_le (condDistrib X C P c) hvN
      (fun i ↦ variance_nonneg _ _) hc_mem (fun _ ↦ le_rfl)
  rw [condMutualInfoRV_eq_lintegral_sampleCondMutualInfo (Y := fun ω ↦ X ω + N ω)
    hX.aemeasurable (hX.add hN).aemeasurable hC.aemeasurable]
  calc ∫⁻ c, sampleCondMutualInfo X (fun ω ↦ X ω + N ω) C P c ∂(P.map C)
      ≤ ∫⁻ c, ENNReal.ofReal (∑ i : ι, g_i i c) ∂(P.map C) :=
        lintegral_mono_ae hsample_bound
    _ = ENNReal.ofReal (∫ c, ∑ i : ι, g_i i c ∂(P.map C)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          (integrable_finsetSum Finset.univ fun i _ ↦ hg_int i)
          (ae_of_all _ fun c ↦ Finset.sum_nonneg fun i _ ↦ hg_nn i c)]
    _ ≤ ENNReal.ofReal (∑ i : ι, 2⁻¹ * Real.log (1 + v_bar i / (vN i : ℝ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_finsetSum Finset.univ fun i _ ↦ hg_int i]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hlog_int : Integrable (fun c ↦ Real.log (1 + V i c / (vN i : ℝ))) (P.map C) := by
          simpa [g_i] using (hg_int i).const_mul 2
        have hjensen := (concaveOn_log_one_add_div (hvN_pos i)).le_map_integral
          (continuousOn_log_one_add_div (hvN_pos i)) isClosed_Ici
          (ae_of_all _ fun c ↦ variance_nonneg _ _) (hV_int i) hlog_int
        have hV_nonneg : 0 ≤ ∫ c, V i c ∂(P.map C) :=
          integral_nonneg fun c ↦ variance_nonneg _ _
        have hV_le_bar : ∫ c, V i c ∂(P.map C) ≤ v_bar i := (htot_var i).symm ▸ hvar i
        have hlog_mono :
            Real.log (1 + (∫ c, V i c ∂(P.map C)) / (vN i : ℝ)) ≤
              Real.log (1 + v_bar i / (vN i : ℝ)) := by
          refine Real.log_le_log ?_ ?_
          · have := div_nonneg hV_nonneg (hvN_pos i).le; linarith
          · linarith [div_le_div_of_nonneg_right hV_le_bar (hvN_pos i).le]
        have heq_mul : ∫ c, g_i i c ∂(P.map C) =
            2⁻¹ * ∫ c, Real.log (1 + V i c / (vN i : ℝ)) ∂(P.map C) := by
          simpa [g_i] using integral_const_mul (2⁻¹ : ℝ)
            (fun c ↦ Real.log (1 + V i c / (vN i : ℝ)))
        rw [heq_mul]
        exact mul_le_mul_of_nonneg_left (hjensen.trans hlog_mono) (by positivity)

end ConditionalAWGN

/-! ### Nested garbling data-processing monotonicity -/

section NestedGarbling

/-- Sum of two independent product Gaussian random vectors `N₁ ~ N(m₁, v₁)` and `N₂ ~ N(m₂, v₂)`
has product Gaussian law `N(m₁ + m₂, v₁ + v₂)`. -/
theorem hasLaw_add_pi_gaussianReal {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {N₁ N₂ : Ω → ι → ℝ} {m₁ m₂ : ι → ℝ} {v₁ v₂ : ι → ℝ≥0}
    (hN₁ : HasLaw N₁ (Measure.pi fun i ↦ gaussianReal (m₁ i) (v₁ i)) P)
    (hN₂ : HasLaw N₂ (Measure.pi fun i ↦ gaussianReal (m₂ i) (v₂ i)) P)
    (h12 : IndepFun N₁ N₂ P) :
    HasLaw (fun ω ↦ N₁ ω + N₂ ω)
      (Measure.pi fun i ↦ gaussianReal (m₁ i + m₂ i) (v₁ i + v₂ i)) P where
  aemeasurable := hN₁.aemeasurable.add hN₂.aemeasurable
  map_eq := by
    have hpair : P.map (fun ω ↦ (N₁ ω, N₂ ω)) =
        (Measure.pi fun i ↦ gaussianReal (m₁ i) (v₁ i)).prod
          (Measure.pi fun i ↦ gaussianReal (m₂ i) (v₂ i)) := by
      rw [h12.map_prod_eq_prod_map_map hN₁.aemeasurable hN₂.aemeasurable,
        hN₁.map_eq, hN₂.map_eq]
    have hadd_m : Measurable (fun p : (ι → ℝ) × (ι → ℝ) ↦ p.1 + p.2) :=
      measurable_fst.add measurable_snd
    have hcomp : P.map (fun ω ↦ N₁ ω + N₂ ω) =
        (P.map fun ω ↦ (N₁ ω, N₂ ω)).map (fun p : (ι → ℝ) × (ι → ℝ) ↦ p.1 + p.2) :=
      (AEMeasurable.map_map_of_aemeasurable hadd_m.aemeasurable
        (hN₁.aemeasurable.prodMk hN₂.aemeasurable)).symm
    rw [hcomp, hpair, map_add_prod_pi]
    congr 1
    funext i
    exact gaussianReal_conv_gaussianReal

private lemma indepFun_triple_of_indepFun_pair {Ω α₁ α₂ α₃ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace α₃]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → α₁} {N₁ : Ω → α₂} {N₂ : Ω → α₃}
    (hA : Measurable A) (hN₁ : Measurable N₁) (hN₂ : Measurable N₂)
    (hind_a : IndepFun A (fun ω ↦ (N₁ ω, N₂ ω)) P) (hind_n : IndepFun N₁ N₂ P) :
    IndepFun (fun ω ↦ (A ω, N₁ ω)) N₂ P := by
  refine (indepFun_iff_map_prod_eq_prod_map_map (hA.prodMk hN₁).aemeasurable
    hN₂.aemeasurable).mpr ?_
  have h1 : P.map (fun ω ↦ (A ω, (N₁ ω, N₂ ω))) =
      (P.map A).prod ((P.map N₁).prod (P.map N₂)) := by
    rw [hind_a.map_prod_eq_prod_map_map hA.aemeasurable (hN₁.prodMk hN₂).aemeasurable,
      hind_n.map_prod_eq_prod_map_map hN₁.aemeasurable hN₂.aemeasurable]
  have h2 : P.map (fun ω ↦ ((A ω, N₁ ω), N₂ ω)) =
      (P.map (fun ω ↦ (A ω, (N₁ ω, N₂ ω)))).map MeasurableEquiv.prodAssoc.symm :=
    (Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      (hA.prodMk (hN₁.prodMk hN₂))).symm
  have h3 : P.map (fun ω ↦ (A ω, N₁ ω)) = (P.map A).prod (P.map N₁) := by
    have hAN₁ : IndepFun A N₁ P := hind_a.comp measurable_id measurable_fst
    exact hAN₁.map_prod_eq_prod_map_map hA.aemeasurable hN₁.aemeasurable
  have hassoc : ((P.map A).prod (P.map N₁)).prod (P.map N₂) =
      ((P.map A).prod ((P.map N₁).prod (P.map N₂))).map MeasurableEquiv.prodAssoc.symm := by
    rw [← Measure.prodAssoc_prod, MeasurableEquiv.map_symm_map]
  rw [h2, h1, ← hassoc, h3]

private lemma condMutualInfoRV_add_right_le_of_indepFun
    {Ω ι γ : Type*} [MeasurableSpace Ω] [Finite ι] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X N₁ N₂ : Ω → ι → ℝ} {C : Ω → γ}
    (hX : Measurable X) (hN₁ : Measurable N₁) (hN₂ : Measurable N₂) (hC : Measurable C)
    (hind : IndepFun (fun ω ↦ ((C ω, X ω), N₁ ω)) N₂ P) :
    condMutualInfoRV X (fun ω ↦ X ω + N₁ ω + N₂ ω) C P ≤
      condMutualInfoRV X (fun ω ↦ X ω + N₁ ω) C P := by
  let φ : (γ × (ι → ℝ)) × (ι → ℝ) → (ι → ℝ) × ((ι → ℝ) × γ) :=
    fun p ↦ (p.1.2, (p.1.2 + p.2, p.1.1))
  have hφ : Measurable φ :=
    measurable_fst.snd.prodMk ((measurable_fst.snd.add measurable_snd).prodMk measurable_fst.fst)
  have hind_swap :
      IndepFun N₂ (fun ω ↦ (X ω, (X ω + N₁ ω, C ω))) P :=
    hind.symm.comp measurable_id hφ
  let g : ((ι → ℝ) × γ) × (ι → ℝ) → ι → ℝ := fun q ↦ q.1.1 + q.2
  have hg : Measurable g := measurable_fst.fst.add measurable_snd
  have hmarkov :
      condMutualInfoRV X (fun ω ↦ X ω + N₁ ω + N₂ ω)
          (fun ω ↦ (X ω + N₁ ω, C ω)) P = 0 := by
    simpa [g] using condMutualInfoRV_eq_zero_of_indepFun_of_comp
      hX.aemeasurable ((hX.add hN₁).prodMk hC).aemeasurable hN₂.aemeasurable hg hind_swap
  exact condMutualInfoRV_le_of_condMutualInfoRV_eq_zero
    hX.aemeasurable (hX.add hN₁).aemeasurable ((hX.add hN₁).add hN₂).aemeasurable hC.aemeasurable
    hmarkov

/-- **Nested garbling data-processing monotonicity**: when `(C, X)` is independent of `(N₁, N₂)`
and `N₁` is independent of `N₂`, adding the independent increment `N₂` degrades conditional mutual
information:
`condMutualInfoRV X (fun ω ↦ X ω + N₁ ω + N₂ ω) C P ≤`
`  condMutualInfoRV X (fun ω ↦ X ω + N₁ ω) C P`. -/
theorem condMutualInfoRV_add_awgn_anti
    {Ω ι γ : Type*} [MeasurableSpace Ω] [Finite ι] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X N₁ N₂ : Ω → ι → ℝ} {C : Ω → γ}
    (hX : Measurable X) (hN₁ : Measurable N₁) (hN₂ : Measurable N₂) (hC : Measurable C)
    (hind_cx : IndepFun (fun ω ↦ (C ω, X ω)) (fun ω ↦ (N₁ ω, N₂ ω)) P)
    (hind_n : IndepFun N₁ N₂ P) :
    condMutualInfoRV X (fun ω ↦ X ω + N₁ ω + N₂ ω) C P ≤
      condMutualInfoRV X (fun ω ↦ X ω + N₁ ω) C P :=
  condMutualInfoRV_add_right_le_of_indepFun hX hN₁ hN₂ hC
    (indepFun_triple_of_indepFun_pair (hC.prodMk hX) hN₁ hN₂ hind_cx hind_n)

/-- **Isotropic AWGN nested garbling**: for `σ₁ ≤ σ₂` and independent Gaussian noises
`N₁ ~ N(0, σ₁² I)` and `N₂ ~ N(0, (σ₂² - σ₁²) I)` independent of `(C, X)`, the degraded sum
`N₁ + N₂` has law `N(0, σ₂² I)` and satisfies
`condMutualInfoRV X (fun ω ↦ X ω + N₁ ω + N₂ ω) C P ≤`
`  condMutualInfoRV X (fun ω ↦ X ω + N₁ ω) C P`. -/
theorem condMutualInfoRV_add_isotropic_awgn_anti
    {Ω ι γ : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X N₁ N₂ : Ω → ι → ℝ} {C : Ω → γ} {σ₁ σ₂ : ℝ≥0}
    (hσ : σ₁ ≤ σ₂)
    (hX : Measurable X) (hN₁ : Measurable N₁) (hN₂ : Measurable N₂) (hC : Measurable C)
    (hN₁_law : HasLaw N₁ (Measure.pi fun _ : ι ↦ gaussianReal 0 (σ₁ ^ 2)) P)
    (hN₂_law : HasLaw N₂ (Measure.pi fun _ : ι ↦ gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2)) P)
    (hind_cx : IndepFun (fun ω ↦ (C ω, X ω)) (fun ω ↦ (N₁ ω, N₂ ω)) P)
    (hind_n : IndepFun N₁ N₂ P) :
    HasLaw (fun ω ↦ N₁ ω + N₂ ω) (Measure.pi fun _ : ι ↦ gaussianReal 0 (σ₂ ^ 2)) P ∧
      condMutualInfoRV X (fun ω ↦ X ω + N₁ ω + N₂ ω) C P ≤
        condMutualInfoRV X (fun ω ↦ X ω + N₁ ω) C P := by
  refine ⟨?_, condMutualInfoRV_add_awgn_anti hX hN₁ hN₂ hC hind_cx hind_n⟩
  have hadd := hasLaw_add_pi_gaussianReal hN₁_law hN₂_law hind_n
  have hsq : σ₁ ^ 2 + (σ₂ ^ 2 - σ₁ ^ 2) = σ₂ ^ 2 :=
    add_tsub_cancel_of_le (pow_le_pow_left' hσ 2)
  simpa [hsq] using hadd

private lemma condMutualInfoRV_eq_of_map_eq {Ω₁ Ω₂ α β γ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ]
    {P₁ : Measure Ω₁} [IsFiniteMeasure P₁] {P₂ : Measure Ω₂} [IsFiniteMeasure P₂]
    {X₁ : Ω₁ → α} {Y₁ : Ω₁ → β} {C₁ : Ω₁ → γ}
    {X₂ : Ω₂ → α} {Y₂ : Ω₂ → β} {C₂ : Ω₂ → γ}
    (heq : P₁.map (fun ω ↦ (C₁ ω, (X₁ ω, Y₁ ω))) = P₂.map (fun ω ↦ (C₂ ω, (X₂ ω, Y₂ ω)))) :
    condMutualInfoRV X₁ Y₁ C₁ P₁ = condMutualInfoRV X₂ Y₂ C₂ P₂ := by
  simp only [condMutualInfoRV_def, heq]

/-- **Heteroscedastic Gaussian noise-variance monotonicity**: if `N₁ ~ N(0, v₁)` and
`N₂ ~ N(0, v₂)` are each independent of `(C, X)` and `v₁ i ≤ v₂ i` coordinatewise, then
`condMutualInfoRV X (fun ω ↦ X ω + N₂ ω) C P ≤ condMutualInfoRV X (fun ω ↦ X ω + N₁ ω) C P`. -/
theorem condMutualInfoRV_add_heteroscedastic_gaussian_anti
    {Ω ι γ : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X N₁ N₂ : Ω → ι → ℝ} {C : Ω → γ} {v₁ v₂ : ι → ℝ≥0}
    (hX : Measurable X) (hN₁ : Measurable N₁) (hN₂ : Measurable N₂) (hC : Measurable C)
    (hN₁_law : HasLaw N₁ (Measure.pi fun i ↦ gaussianReal 0 (v₁ i)) P)
    (hN₂_law : HasLaw N₂ (Measure.pi fun i ↦ gaussianReal 0 (v₂ i)) P)
    (hind₁ : IndepFun (fun ω ↦ (C ω, X ω)) N₁ P)
    (hind₂ : IndepFun (fun ω ↦ (C ω, X ω)) N₂ P)
    (hv : ∀ i, v₁ i ≤ v₂ i) :
    condMutualInfoRV X (fun ω ↦ X ω + N₂ ω) C P ≤
      condMutualInfoRV X (fun ω ↦ X ω + N₁ ω) C P := by
  let Δ : ι → ℝ≥0 := fun i ↦ v₂ i - v₁ i
  let νΔ : Measure (ι → ℝ) := Measure.pi fun i ↦ gaussianReal 0 (Δ i)
  let P' : Measure (Ω × (ι → ℝ)) := P.prod νΔ
  let X' : Ω × (ι → ℝ) → ι → ℝ := fun p ↦ X p.1
  let C' : Ω × (ι → ℝ) → γ := fun p ↦ C p.1
  let N₁' : Ω × (ι → ℝ) → ι → ℝ := fun p ↦ N₁ p.1
  let D' : Ω × (ι → ℝ) → ι → ℝ := Prod.snd
  have hCX' : Measurable (fun p : Ω × (ι → ℝ) ↦ (C' p, X' p)) :=
    (hC.prodMk hX).comp measurable_fst
  have hN₁' : Measurable N₁' := hN₁.comp measurable_fst
  have hD' : Measurable D' := measurable_snd
  have hind_fst_snd : IndepFun (Prod.fst : Ω × (ι → ℝ) → Ω) Prod.snd P' := by
    refine (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr ?_
    simp [P', Measure.map_fst_prod, Measure.map_snd_prod]
  have hind' : IndepFun (fun p ↦ ((C' p, X' p), N₁' p)) D' P' :=
    hind_fst_snd.comp ((hC.prodMk hX).prodMk hN₁) measurable_id
  have hanti' := condMutualInfoRV_add_right_le_of_indepFun
    (X := X') (N₁ := N₁') (N₂ := D') (C := C')
    (hX.comp measurable_fst) hN₁' hD' (hC.comp measurable_fst) hind'
  have hfst_map : P'.map Prod.fst = P := by
    simp [P', Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd_map : P'.map D' = νΔ := by
    simp [P', D', Measure.map_snd_prod, measure_univ, one_smul]
  have hlaw_1 : P'.map (fun p ↦ (C' p, (X' p, X' p + N₁' p))) =
      P.map (fun ω ↦ (C ω, (X ω, X ω + N₁ ω))) := by
    have hm : Measurable (fun ω : Ω ↦ (C ω, (X ω, X ω + N₁ ω))) :=
      hC.prodMk (hX.prodMk (by fun_prop))
    calc P'.map (fun p ↦ (C' p, (X' p, X' p + N₁' p)))
        = (P'.map Prod.fst).map (fun ω ↦ (C ω, (X ω, X ω + N₁ ω))) :=
          (Measure.map_map hm measurable_fst).symm
      _ = P.map (fun ω ↦ (C ω, (X ω, X ω + N₁ ω))) := by rw [hfst_map]
  have hN₁'_law : HasLaw N₁' (Measure.pi fun i ↦ gaussianReal 0 (v₁ i)) P' :=
    ⟨hN₁'.aemeasurable, by
      calc P'.map N₁' = (P'.map Prod.fst).map N₁ := (Measure.map_map hN₁ measurable_fst).symm
        _ = Measure.pi fun i ↦ gaussianReal 0 (v₁ i) := by rw [hfst_map, hN₁_law.map_eq]⟩
  have hD'_law : HasLaw D' (Measure.pi fun i ↦ gaussianReal 0 (Δ i)) P' :=
    ⟨hD'.aemeasurable, hsnd_map⟩
  have hN₁D'_ind : IndepFun N₁' D' P' := hind_fst_snd.comp hN₁ measurable_id
  have hsum_law :
      HasLaw (fun p ↦ N₁' p + D' p) (Measure.pi fun i ↦ gaussianReal 0 (v₂ i)) P' := by
    have hadd := hasLaw_add_pi_gaussianReal hN₁'_law hD'_law hN₁D'_ind
    simpa [Δ, add_tsub_cancel_of_le (hv _)] using hadd
  have hind'_sum : IndepFun (fun p ↦ (C' p, X' p)) (fun p ↦ N₁' p + D' p) P' := by
    have hind_cx_n₁ : IndepFun (fun p ↦ (C' p, X' p)) N₁' P' := by
      refine (indepFun_iff_map_prod_eq_prod_map_map hCX'.aemeasurable
        hN₁'_law.aemeasurable).mpr ?_
      have hl : P'.map (fun p ↦ ((C' p, X' p), N₁' p)) =
          P.map (fun ω ↦ ((C ω, X ω), N₁ ω)) := by
        calc P'.map (fun p ↦ ((C' p, X' p), N₁' p))
            = (P'.map Prod.fst).map (fun ω ↦ ((C ω, X ω), N₁ ω)) :=
              (Measure.map_map ((hC.prodMk hX).prodMk hN₁) measurable_fst).symm
          _ = P.map (fun ω ↦ ((C ω, X ω), N₁ ω)) := by rw [hfst_map]
      have hcx : P'.map (fun p ↦ (C' p, X' p)) = P.map (fun ω ↦ (C ω, X ω)) := by
        calc P'.map (fun p ↦ (C' p, X' p))
            = (P'.map Prod.fst).map (fun ω ↦ (C ω, X ω)) :=
              (Measure.map_map (hC.prodMk hX) measurable_fst).symm
          _ = P.map (fun ω ↦ (C ω, X ω)) := by rw [hfst_map]
      rw [hl, hcx, hN₁'_law.map_eq, ← hN₁_law.map_eq,
        hind₁.map_prod_eq_prod_map_map (hC.prodMk hX).aemeasurable hN₁.aemeasurable]
    have hprod_law : P'.map (fun p ↦ ((C' p, X' p), (N₁' p, D' p))) =
        (P'.map fun p ↦ (C' p, X' p)).prod (P'.map fun p ↦ (N₁' p, D' p)) := by
      have h1 : P'.map (fun p ↦ (((C' p, X' p), N₁' p), D' p)) =
          (P'.map fun p ↦ ((C' p, X' p), N₁' p)).prod (P'.map D') :=
        hind'.map_prod_eq_prod_map_map (hCX'.prodMk hN₁').aemeasurable hD'.aemeasurable
      have heq_assoc : P'.map (fun p ↦ ((C' p, X' p), (N₁' p, D' p))) =
          (P'.map fun p ↦ (((C' p, X' p), N₁' p), D' p)).map MeasurableEquiv.prodAssoc :=
        (Measure.map_map MeasurableEquiv.prodAssoc.measurable
          ((hCX'.prodMk hN₁').prodMk hD')).symm
      have hfst_law : P'.map (fun p ↦ ((C' p, X' p), N₁' p)) =
          (P'.map fun p ↦ (C' p, X' p)).prod (P'.map N₁') :=
        hind_cx_n₁.map_prod_eq_prod_map_map hCX'.aemeasurable hN₁'_law.aemeasurable
      have hpair_ind : P'.map (fun p ↦ (N₁' p, D' p)) = (P'.map N₁').prod (P'.map D') :=
        hN₁D'_ind.map_prod_eq_prod_map_map hN₁'_law.aemeasurable hD'_law.aemeasurable
      rw [heq_assoc, h1, hfst_law, hpair_ind, Measure.prodAssoc_prod]
    have hind_pair : IndepFun (fun p ↦ (C' p, X' p)) (fun p ↦ (N₁' p, D' p)) P' :=
      (indepFun_iff_map_prod_eq_prod_map_map hCX'.aemeasurable
        (hN₁'_law.aemeasurable.prodMk hD'_law.aemeasurable)).mpr hprod_law
    exact hind_pair.comp measurable_id (measurable_fst.add measurable_snd)
  have hlaw_2 : P'.map (fun p ↦ (C' p, (X' p, X' p + N₁' p + D' p))) =
      P.map (fun ω ↦ (C ω, (X ω, X ω + N₂ ω))) := by
    let φ : (γ × (ι → ℝ)) × (ι → ℝ) → γ × ((ι → ℝ) × (ι → ℝ)) :=
      fun q ↦ (q.1.1, (q.1.2, q.1.2 + q.2))
    have hφ : Measurable φ :=
      measurable_fst.fst.prodMk
        (measurable_fst.snd.prodMk (measurable_fst.snd.add measurable_snd))
    have hsum_m : Measurable (fun p : Ω × (ι → ℝ) ↦ N₁' p + D' p) := hN₁'.add hD'
    have hlhs : P'.map (fun p ↦ (C' p, (X' p, X' p + N₁' p + D' p))) =
        (P'.map fun p ↦ ((C' p, X' p), N₁' p + D' p)).map φ := by
      rw [Measure.map_map hφ (hCX'.prodMk hsum_m)]
      simp only [φ, Function.comp_def, add_assoc]
    have hrhs : P.map (fun ω ↦ (C ω, (X ω, X ω + N₂ ω))) =
        (P.map fun ω ↦ ((C ω, X ω), N₂ ω)).map φ :=
      (Measure.map_map hφ ((hC.prodMk hX).prodMk hN₂)).symm
    have hcx_eq : P'.map (fun p ↦ (C' p, X' p)) = P.map (fun ω ↦ (C ω, X ω)) := by
      calc P'.map (fun p ↦ (C' p, X' p))
          = (P'.map Prod.fst).map (fun ω ↦ (C ω, X ω)) :=
            (Measure.map_map (hC.prodMk hX) measurable_fst).symm
        _ = P.map (fun ω ↦ (C ω, X ω)) := by rw [hfst_map]
    rw [hlhs, hrhs,
      hind'_sum.map_prod_eq_prod_map_map hCX'.aemeasurable hsum_law.aemeasurable,
      hind₂.map_prod_eq_prod_map_map (hC.prodMk hX).aemeasurable hN₂.aemeasurable,
      hcx_eq, hsum_law.map_eq, hN₂_law.map_eq]
  rw [← condMutualInfoRV_eq_of_map_eq hlaw_1, ← condMutualInfoRV_eq_of_map_eq hlaw_2]
  exact hanti'

/-- **Isotropic Gaussian noise-variance monotonicity**: if `N₁ ~ N(0, σ₁² I)` and
`N₂ ~ N(0, σ₂² I)` are each independent of `(C, X)` and `σ₁ ≤ σ₂`, then
`condMutualInfoRV X (fun ω ↦ X ω + N₂ ω) C P ≤ condMutualInfoRV X (fun ω ↦ X ω + N₁ ω) C P`. -/
theorem condMutualInfoRV_add_isotropic_gaussian_anti
    {Ω ι γ : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X N₁ N₂ : Ω → ι → ℝ} {C : Ω → γ} {σ₁ σ₂ : ℝ≥0}
    (hX : Measurable X) (hN₁ : Measurable N₁) (hN₂ : Measurable N₂) (hC : Measurable C)
    (hN₁_law : HasLaw N₁ (Measure.pi fun _ : ι ↦ gaussianReal 0 (σ₁ ^ 2)) P)
    (hN₂_law : HasLaw N₂ (Measure.pi fun _ : ι ↦ gaussianReal 0 (σ₂ ^ 2)) P)
    (hind₁ : IndepFun (fun ω ↦ (C ω, X ω)) N₁ P)
    (hind₂ : IndepFun (fun ω ↦ (C ω, X ω)) N₂ P)
    (hσ : σ₁ ≤ σ₂) :
    condMutualInfoRV X (fun ω ↦ X ω + N₂ ω) C P ≤
      condMutualInfoRV X (fun ω ↦ X ω + N₁ ω) C P :=
  condMutualInfoRV_add_heteroscedastic_gaussian_anti hX hN₁ hN₂ hC hN₁_law hN₂_law hind₁ hind₂
    fun _ ↦ pow_le_pow_left' hσ 2

end NestedGarbling

/-! ### Sharpness and strict nested garbling witnesses -/

section Witnesses

/-- **Heteroscedastic AWGN capacity sharpness witness**: there exists a heteroscedastic
two-coordinate channel (`v 0 ≠ v 1`) and a product Gaussian input probability measure `μ` with
distinct coordinate variances `P 0 ≠ P 1` such that
`channelMutualInfo μ (heteroscedasticAwgnKernel (Fin 2) v)` is strictly positive, finite, and
attains exact equality in `channelMutualInfo_heteroscedasticAwgnKernel_le`. -/
theorem exists_heteroscedasticAwgn_sharp_witness :
    ∃ (v p : Fin 2 → ℝ≥0) (μ : Measure (Fin 2 → ℝ)) (_hμ : IsProbabilityMeasure μ),
      v 0 ≠ v 1 ∧ (∀ i, v i ≠ 0) ∧ (∀ i, p i ≠ 0) ∧
        (∀ i, MemLp (fun x : Fin 2 → ℝ ↦ x i) 2 μ) ∧
        (∀ i, Var[fun x : Fin 2 → ℝ ↦ x i; μ] = p i) ∧
        0 < channelMutualInfo μ (heteroscedasticAwgnKernel (Fin 2) v) ∧
        channelMutualInfo μ (heteroscedasticAwgnKernel (Fin 2) v) ≠ ∞ ∧
        channelMutualInfo μ (heteroscedasticAwgnKernel (Fin 2) v) =
          ENNReal.ofReal (∑ i : Fin 2, 2⁻¹ * Real.log (1 + (p i : ℝ) / (v i : ℝ))) := by
  let v : Fin 2 → ℝ≥0 := ![1, 2]
  let p : Fin 2 → ℝ≥0 := ![1, 4]
  let μ : Measure (Fin 2 → ℝ) := Measure.pi fun i ↦ gaussianReal 0 (p i)
  have hμ : IsProbabilityMeasure μ := inferInstance
  have hv01 : v 0 ≠ v 1 := by
    intro h
    have := congrArg NNReal.toReal h
    norm_num [v] at this
  have hv : ∀ i, v i ≠ 0 := by intro i; fin_cases i <;> norm_num [v]
  have hp : ∀ i, p i ≠ 0 := by intro i; fin_cases i <;> norm_num [p]
  have hmem : ∀ i : Fin 2, MemLp (fun x : Fin 2 → ℝ ↦ x i) 2 μ := fun i ↦
    (memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun j ↦ gaussianReal 0 (p j)) i)
  have hvar : ∀ i : Fin 2, Var[fun x : Fin 2 → ℝ ↦ x i; μ] = p i := fun i ↦ by
    have hlaw := (measurePreserving_eval (fun j ↦ gaussianReal 0 (p j)) i).hasLaw
    rw [hlaw.variance_eq, variance_id_gaussianReal]
  have heq := channelMutualInfo_pi_gaussianReal_eq (fun _ : Fin 2 ↦ (0 : ℝ)) p hv
  have hpos_sum : 0 < ∑ i : Fin 2, 2⁻¹ * Real.log (1 + (p i : ℝ) / (v i : ℝ)) := by
    rw [Fin.sum_univ_two]
    have h0 : 0 < Real.log (1 + (p 0 : ℝ) / (v 0 : ℝ)) := Real.log_pos (by norm_num [p, v])
    have h1 : 0 < Real.log (1 + (p 1 : ℝ) / (v 1 : ℝ)) := Real.log_pos (by norm_num [p, v])
    linarith
  refine ⟨v, p, μ, hμ, hv01, hv, hp, hmem, hvar, ?_, ?_, heq⟩
  · rw [heq, ENNReal.ofReal_pos]
    exact hpos_sum
  · rw [heq]
    exact ENNReal.ofReal_ne_top

private lemma map_prod_uniformBool_gaussian_condDistrib
    (μZ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μZ] :
    let m : Bool → Fin 2 → ℝ := fun b ↦ if b then (fun _ ↦ 1) else (fun _ ↦ -1)
    let P₀ : Measure (Bool × (Fin 2 → ℝ)) := uniformBoolMeasure.prod μZ
    let κ : Kernel Bool (Fin 2 → ℝ) :=
      { toFun := fun b ↦ μZ.map (fun z ↦ m b + z)
        measurable' := Measurable.of_discrete }
    P₀.map (fun p : Bool × (Fin 2 → ℝ) ↦ (p.1, m p.1 + p.2)) =
      (P₀.map Prod.fst) ⊗ₘ κ := by
  intro m P₀ κ
  have : IsMarkovKernel κ := ⟨fun b ↦ by dsimp [κ]; infer_instance⟩
  have hfst : P₀.map Prod.fst = uniformBoolMeasure := by
    simp [P₀, Measure.map_fst_prod, measure_univ, one_smul]
  have hm_meas : Measurable m := Measurable.of_discrete
  have hf_meas : Measurable (fun p : Bool × (Fin 2 → ℝ) ↦ (p.1, m p.1 + p.2)) :=
    measurable_fst.prodMk ((hm_meas.comp measurable_fst).add measurable_snd)
  rw [hfst]
  ext s hs
  rw [Measure.map_apply hf_meas hs, Measure.prod_apply (hs.preimage hf_meas),
    Measure.compProd_apply hs]
  refine lintegral_congr fun b ↦ ?_
  dsimp [κ]
  rw [Measure.map_apply (measurable_const_add (m b)) (measurable_prodMk_left hs)]
  rfl

/-- **Strict nested garbling and conditional capacity equality witness**: on
`Ω = (Bool × (Fin 2 → ℝ)) × ((Fin 2 → ℝ) × (Fin 2 → ℝ))` with nontrivial coin `C : Ω → Bool`,
conditionally Gaussian signal `X` with conditional variance `1` per coordinate, and independent
Gaussian noises `N₁ ~ N(0, 1² I)`, `N₂ ~ N(0, (2² - 1²) I)`, we obtain exact equality
`I_P(X; X + N₁ | C) = log 2` in `condMutualInfoRV_add_heteroscedastic_gaussian_le` together with
strict nested garbling `0 < I_P(X; X + N₁ + N₂ | C) = log(5/4) < I_P(X; X + N₁ | C) < ∞`. -/
theorem exists_condMutualInfoRV_awgn_strict_garbling_witness :
    ∃ (P : Measure ((Bool × (Fin 2 → ℝ)) × ((Fin 2 → ℝ) × (Fin 2 → ℝ))))
      (_hP : IsProbabilityMeasure P)
      (X N₁ N₂ : (Bool × (Fin 2 → ℝ)) × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → Fin 2 → ℝ)
      (C : (Bool × (Fin 2 → ℝ)) × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → Bool)
      (σ₁ σ₂ : ℝ≥0) (v_bar : Fin 2 → ℝ),
      0 < σ₁ ∧ σ₁ < σ₂ ∧
        Measurable X ∧ Measurable N₁ ∧ Measurable N₂ ∧ Measurable C ∧
        HasLaw N₁ (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 (σ₁ ^ 2)) P ∧
        HasLaw N₂ (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2)) P ∧
        IndepFun (fun ω ↦ (C ω, X ω)) (fun ω ↦ (N₁ ω, N₂ ω)) P ∧
        IndepFun N₁ N₂ P ∧
        (∀ i, MemLp (fun ω ↦ X ω i) 2 P) ∧
        (∀ i, ∫ ω,
          (X ω i - P[fun ω' ↦ X ω' i | MeasurableSpace.comap C inferInstance] ω) ^ 2 ∂P ≤
            v_bar i) ∧
        0 < condMutualInfoRV X (fun ω ↦ X ω + N₁ ω + N₂ ω) C P ∧
        condMutualInfoRV X (fun ω ↦ X ω + N₁ ω + N₂ ω) C P <
          condMutualInfoRV X (fun ω ↦ X ω + N₁ ω) C P ∧
        condMutualInfoRV X (fun ω ↦ X ω + N₁ ω) C P < ∞ ∧
        condMutualInfoRV X (fun ω ↦ X ω + N₁ ω) C P =
          ENNReal.ofReal
            (∑ i : Fin 2, 2⁻¹ * Real.log (1 + v_bar i / ((σ₁ ^ 2 : ℝ≥0) : ℝ))) := by
  let Ω := (Bool × (Fin 2 → ℝ)) × ((Fin 2 → ℝ) × (Fin 2 → ℝ))
  let μZ : Measure (Fin 2 → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let μN₁ : Measure (Fin 2 → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let μN₂ : Measure (Fin 2 → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 3
  let P₀ : Measure (Bool × (Fin 2 → ℝ)) := uniformBoolMeasure.prod μZ
  let P : Measure Ω := P₀.prod (μN₁.prod μN₂)
  have hP : IsProbabilityMeasure P := inferInstance
  let m : Bool → Fin 2 → ℝ := fun b ↦ if b then (fun _ ↦ 1) else (fun _ ↦ -1)
  let C : Ω → Bool := fun ω ↦ ω.1.1
  let Z : Ω → Fin 2 → ℝ := fun ω ↦ ω.1.2
  let X : Ω → Fin 2 → ℝ := fun ω ↦ m (C ω) + Z ω
  let N₁ : Ω → Fin 2 → ℝ := fun ω ↦ ω.2.1
  let N₂ : Ω → Fin 2 → ℝ := fun ω ↦ ω.2.2
  let σ₁ : ℝ≥0 := 1
  let σ₂ : ℝ≥0 := 2
  let v_bar : Fin 2 → ℝ := fun _ ↦ 1
  have hC : Measurable C := measurable_fst.comp measurable_fst
  have hZ : Measurable Z := measurable_snd.comp measurable_fst
  have hm_meas : Measurable m := Measurable.of_discrete
  have hX : Measurable X := (hm_meas.comp hC).add hZ
  have hN₁ : Measurable N₁ := measurable_fst.comp measurable_snd
  have hN₂ : Measurable N₂ := measurable_snd.comp measurable_snd
  have hP_fst : P.map Prod.fst = P₀ := by
    simp [P, Measure.map_fst_prod, measure_univ, one_smul]
  have hP_snd : P.map Prod.snd = μN₁.prod μN₂ := by
    simp [P, Measure.map_snd_prod, measure_univ, one_smul]
  have h41 : (σ₂ ^ 2 - σ₁ ^ 2 : ℝ≥0) = 3 := by
    rw [← NNReal.coe_inj, NNReal.coe_sub (by norm_num [σ₁, σ₂])]
    norm_num [σ₁, σ₂]
  have hN₁_law : HasLaw N₁ (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 (σ₁ ^ 2)) P := by
    refine ⟨hN₁.aemeasurable, ?_⟩
    rw [show N₁ = Prod.fst ∘ Prod.snd from rfl, ← Measure.map_map measurable_fst measurable_snd,
      hP_snd, Measure.map_fst_prod, measure_univ, one_smul]
    simp [μN₁, σ₁]
  have hN₂_law : HasLaw N₂ (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2)) P := by
    refine ⟨hN₂.aemeasurable, ?_⟩
    rw [show N₂ = Prod.snd ∘ Prod.snd from rfl, ← Measure.map_map measurable_snd measurable_snd,
      hP_snd, Measure.map_snd_prod, measure_univ, one_smul, h41]
  have hind_fst_snd : IndepFun (Prod.fst : Ω → Bool × (Fin 2 → ℝ)) Prod.snd P := by
    refine (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr ?_
    simp [P, Measure.map_fst_prod, Measure.map_snd_prod]
  have hind_cx : IndepFun (fun ω ↦ (C ω, X ω)) (fun ω ↦ (N₁ ω, N₂ ω)) P :=
    hind_fst_snd.comp (measurable_fst.prodMk ((hm_meas.comp measurable_fst).add measurable_snd))
      measurable_id
  have hind_n : IndepFun N₁ N₂ P := by
    refine (indepFun_iff_map_prod_eq_prod_map_map hN₁.aemeasurable hN₂.aemeasurable).mpr ?_
    have hp : P.map (fun ω ↦ (N₁ ω, N₂ ω)) = μN₁.prod μN₂ := hP_snd
    have h1 : P.map N₁ = μN₁ := by simpa [σ₁, μN₁] using hN₁_law.map_eq
    have h2 : P.map N₂ = μN₂ := by simpa [h41, μN₂] using hN₂_law.map_eq
    rw [hp, h1, h2]
  have hZ_law : HasLaw Z μZ P := by
    refine ⟨hZ.aemeasurable, ?_⟩
    rw [show Z = Prod.snd ∘ Prod.fst from rfl, ← Measure.map_map measurable_snd measurable_fst,
      hP_fst, Measure.map_snd_prod, measure_univ, one_smul]
  have hmem_Z : ∀ i : Fin 2, MemLp (fun ω ↦ Z ω i) 2 P := fun i ↦
    (memLp_id_gaussianReal 2).comp_measurePreserving
      ((measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) i).comp
        ⟨hZ, hZ_law.map_eq⟩)
  have hmem_X : ∀ i : Fin 2, MemLp (fun ω ↦ X ω i) 2 P := fun i ↦ by
    have hm_i : Measurable (fun b : Bool ↦ m b i) := Measurable.of_discrete
    have hm_bdd : MemLp (fun ω ↦ m (C ω) i) 2 P :=
      MemLp.of_bound (hm_i.comp hC).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by cases C ω <;> simp [m])
    exact hm_bdd.add (hmem_Z i)
  have hC_map : P.map C = uniformBoolMeasure := by
    rw [show C = Prod.fst ∘ Prod.fst from rfl, ← Measure.map_map measurable_fst measurable_fst,
      hP_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hvar_X : ∀ i : Fin 2,
      ∫ ω, (X ω i - P[fun ω' ↦ X ω' i | MeasurableSpace.comap C inferInstance] ω) ^ 2 ∂P ≤
        v_bar i := fun i ↦ by
    have hm_i : Measurable (fun b : Bool ↦ m b i) := Measurable.of_discrete
    have hm_meas_comap : Measurable[MeasurableSpace.comap C inferInstance] (fun ω ↦ m (C ω) i) :=
      hm_i.comp (Measurable.of_comap_le le_rfl)
    have hm_int : Integrable (fun ω ↦ m (C ω) i) P :=
      Integrable.of_bound (hm_i.comp hC).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by cases C ω <;> simp [m])
    have hZ_int : Integrable (fun ω ↦ Z ω i) P := (hmem_Z i).integrable one_le_two
    have hZe : P.map (fun ω ↦ Z ω i) = gaussianReal 0 1 := by
      rw [show (fun ω ↦ Z ω i) = (fun z : Fin 2 → ℝ ↦ z i) ∘ Z from rfl,
        ← Measure.map_map (measurable_pi_apply i) hZ, hZ_law.map_eq,
        (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) i).map_eq]
    have hZe_int : ∫ ω, Z ω i ∂P = ∫ x : ℝ, x ∂(P.map fun ω ↦ Z ω i) :=
      (integral_map ((measurable_pi_apply i).comp hZ).aemeasurable
        measurable_id.aestronglyMeasurable).symm
    have hint0 : ∫ ω, Z ω i ∂P = 0 := by
      rw [hZe_int, hZe, integral_id_gaussianReal]
    have hZ_ind_C : IndepFun (fun ω ↦ Z ω i) C P := by
      have hZC_prod : P.map (fun ω ↦ (Z ω, C ω)) = μZ.prod uniformBoolMeasure := by
        rw [show (fun ω : Ω ↦ (Z ω, C ω)) = Prod.swap ∘ Prod.fst from rfl,
          ← Measure.map_map measurable_swap measurable_fst, hP_fst, Measure.prod_swap]
      have hZC : IndepFun Z C P :=
        (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hC.aemeasurable).mpr
          (by rw [hZC_prod, hZ_law.map_eq, hC_map])
      exact hZC.comp (measurable_pi_apply i) measurable_id
    have hce_Z : P[fun ω ↦ Z ω i | MeasurableSpace.comap C inferInstance] =ᵐ[P] 0 := by
      have hind_m : Indep (MeasurableSpace.comap (fun ω ↦ Z ω i) inferInstance)
          (MeasurableSpace.comap C inferInstance) P :=
        (IndepFun_iff_Indep _ _ _).mp hZ_ind_C
      have hsm_Z : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ Z ω i) inferInstance]
          (fun ω ↦ Z ω i) := (comap_measurable (fun ω ↦ Z ω i)).stronglyMeasurable
      have hce := MeasureTheory.condExp_indep_eq ((measurable_pi_apply i).comp hZ).comap_le
        hC.comap_le hsm_Z hind_m
      filter_upwards [hce] with ω hω
      simpa [hint0] using hω
    have hce_m : P[fun ω ↦ m (C ω) i | MeasurableSpace.comap C inferInstance] =ᵐ[P]
        fun ω ↦ m (C ω) i :=
      Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable hC.comap_le
        hm_meas_comap.stronglyMeasurable hm_int)
    have hce_X : P[fun ω ↦ X ω i | MeasurableSpace.comap C inferInstance] =ᵐ[P]
        fun ω ↦ m (C ω) i := by
      have hadd := condExp_add hm_int hZ_int (MeasurableSpace.comap C inferInstance)
      filter_upwards [hadd, hce_m, hce_Z] with ω ha hm0 hz0
      change P[(fun ω' ↦ m (C ω') i) + (fun ω' ↦ Z ω' i) |
        MeasurableSpace.comap C inferInstance] ω = m (C ω) i
      rw [ha, Pi.add_apply, hm0, hz0, Pi.zero_apply, add_zero]
    have hsq_eq :
        (fun ω ↦ (X ω i - P[fun ω' ↦ X ω' i | MeasurableSpace.comap C inferInstance] ω) ^ 2) =ᵐ[P]
          fun ω ↦ (Z ω i) ^ 2 := by
      filter_upwards [hce_X] with ω hω
      rw [hω]
      simp [X]
    rw [integral_congr_ae hsq_eq]
    have hZe_law : HasLaw (fun ω ↦ Z ω i) (gaussianReal 0 1) P :=
      ⟨((measurable_pi_apply i).comp hZ).aemeasurable, hZe⟩
    have hZ_var_eq : Var[fun ω ↦ Z ω i; P] = 1 := by
      rw [hZe_law.variance_eq, variance_id_gaussianReal, NNReal.coe_one]
    have hZ_i : AEMeasurable (fun ω ↦ Z ω i) P := ((measurable_pi_apply i).comp hZ).aemeasurable
    have hZ_var : ∫ ω, (Z ω i) ^ 2 ∂P = 1 := by
      rw [← hZ_var_eq, variance_eq_integral hZ_i]
      simp [hint0]
    rw [hZ_var]
  let κ : Kernel Bool (Fin 2 → ℝ) :=
    { toFun := fun b ↦ Measure.pi fun _ : Fin 2 ↦ gaussianReal (m b 0) 1
      measurable' := Measurable.of_discrete }
  have hκ_mk : IsMarkovKernel κ := ⟨fun b ↦ by dsimp [κ]; infer_instance⟩
  have hκ_eq : ∀ b : Bool, μZ.map (fun z ↦ m b + z) = κ b := fun b ↦ by
    have hpi : (fun z : Fin 2 → ℝ ↦ m b + z) =
        fun z i ↦ (fun y : ℝ ↦ m b i + y) (z i) := rfl
    have hf : ∀ i : Fin 2, AEMeasurable (fun y : ℝ ↦ m b i + y) (gaussianReal 0 1) := fun i ↦
      (measurable_const_add (m b i)).aemeasurable
    dsimp [κ]
    rw [hpi, Measure.pi_map_pi hf]
    congr 1
    ext i
    rw [gaussianReal_map_const_add, zero_add]
    cases b <;> simp [m]
  have hcd_X : condDistrib X C P =ᵐ[P.map C] κ := by
    refine condDistrib_ae_eq_of_measure_eq_compProd hC.aemeasurable hX.aemeasurable ?_
    have hCX : P.map (fun ω ↦ (C ω, X ω)) =
        P₀.map (fun p : Bool × (Fin 2 → ℝ) ↦ (p.1, m p.1 + p.2)) := by
      have hm_pair : Measurable (fun p : Bool × (Fin 2 → ℝ) ↦ (p.1, m p.1 + p.2)) :=
        measurable_fst.prodMk ((hm_meas.comp measurable_fst).add measurable_snd)
      calc P.map (fun ω ↦ (C ω, X ω))
          = (P.map Prod.fst).map (fun p : Bool × (Fin 2 → ℝ) ↦ (p.1, m p.1 + p.2)) :=
            (Measure.map_map hm_pair measurable_fst).symm
        _ = P₀.map (fun p : Bool × (Fin 2 → ℝ) ↦ (p.1, m p.1 + p.2)) := by rw [hP_fst]
    rw [hCX, map_prod_uniformBool_gaussian_condDistrib μZ, hC_map,
      show (P₀.map Prod.fst) = uniformBoolMeasure by
        simp [P₀, Measure.map_fst_prod, measure_univ, one_smul]]
    congr 1
    exact Kernel.ext fun b ↦ hκ_eq b
  have hI1 : condMutualInfoRV X (fun ω ↦ X ω + N₁ ω) C P = ENNReal.ofReal (Real.log 2) := by
    have hind₁ : IndepFun (fun ω ↦ (C ω, X ω)) N₁ P :=
      hind_cx.comp measurable_id measurable_fst
    rw [condMutualInfoRV_eq_lintegral_sampleCondMutualInfo (Y := fun ω ↦ X ω + N₁ ω)
      hX.aemeasurable (hX.add hN₁).aemeasurable hC.aemeasurable]
    have hae : ∀ᵐ b ∂(P.map C),
        sampleCondMutualInfo X (fun ω ↦ X ω + N₁ ω) C P b = ENNReal.ofReal (Real.log 2) := by
      filter_upwards [sampleCondMutualInfo_add_heteroscedastic_gaussian_ae
        hX hN₁ hC hN₁_law hind₁, hcd_X] with b hb hcd
      rw [hb, hcd]
      dsimp [κ]
      have hv1 : ∀ _ : Fin 2, σ₁ ^ 2 ≠ 0 := fun _ ↦ by norm_num [σ₁]
      rw [channelMutualInfo_pi_gaussianReal_eq _ _ hv1]
      congr 1
      rw [Fin.sum_univ_two]
      norm_num [σ₁]
      ring
    rw [lintegral_congr_ae hae, lintegral_const, hC_map, measure_univ, mul_one]
  have hN₁₂_law : HasLaw (fun ω ↦ N₁ ω + N₂ ω)
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 (σ₂ ^ 2)) P := by
    have hadd := hasLaw_add_pi_gaussianReal hN₁_law hN₂_law hind_n
    have h4 : (σ₁ ^ 2 + (σ₂ ^ 2 - σ₁ ^ 2) : ℝ≥0) = σ₂ ^ 2 := by rw [h41]; norm_num [σ₁, σ₂]
    simpa [h4] using hadd
  have hI2 : condMutualInfoRV X (fun ω ↦ X ω + N₁ ω + N₂ ω) C P =
      ENNReal.ofReal (Real.log (5 / 4)) := by
    have hind₁₂ : IndepFun (fun ω ↦ (C ω, X ω)) (fun ω ↦ N₁ ω + N₂ ω) P :=
      hind_cx.comp measurable_id (measurable_fst.add measurable_snd)
    have hsum_eq : (fun ω ↦ X ω + N₁ ω + N₂ ω) = fun ω ↦ X ω + (N₁ ω + N₂ ω) := by
      ext ω i; simp [add_assoc]
    have hN₁₂ : Measurable (fun ω ↦ N₁ ω + N₂ ω) := hN₁.add hN₂
    rw [hsum_eq, condMutualInfoRV_eq_lintegral_sampleCondMutualInfo
      (Y := fun ω ↦ X ω + (N₁ ω + N₂ ω)) hX.aemeasurable
      (hX.add hN₁₂).aemeasurable hC.aemeasurable]
    have hae : ∀ᵐ b ∂(P.map C),
        sampleCondMutualInfo X (fun ω ↦ X ω + (N₁ ω + N₂ ω)) C P b =
          ENNReal.ofReal (Real.log (5 / 4)) := by
      filter_upwards [sampleCondMutualInfo_add_heteroscedastic_gaussian_ae hX hN₁₂ hC
        hN₁₂_law hind₁₂, hcd_X] with b hb hcd
      rw [hb, hcd]
      dsimp [κ]
      have hv2 : ∀ _ : Fin 2, σ₂ ^ 2 ≠ 0 := fun _ ↦ by norm_num [σ₂]
      rw [channelMutualInfo_pi_gaussianReal_eq _ _ hv2]
      congr 1
      rw [Fin.sum_univ_two]
      norm_num [σ₂]
      ring
    rw [lintegral_congr_ae hae, lintegral_const, hC_map, measure_univ, mul_one]
  have hsum_target :
      (∑ i : Fin 2, 2⁻¹ * Real.log (1 + v_bar i / ((σ₁ ^ 2 : ℝ≥0) : ℝ))) = Real.log 2 := by
    rw [Fin.sum_univ_two]
    norm_num [v_bar, σ₁]
    ring
  refine ⟨P, hP, X, N₁, N₂, C, σ₁, σ₂, v_bar, by norm_num [σ₁], by norm_num [σ₁, σ₂],
    hX, hN₁, hN₂, hC, hN₁_law, hN₂_law, hind_cx, hind_n, hmem_X, hvar_X, ?_, ?_, ?_, ?_⟩
  · rw [hI2, ENNReal.ofReal_pos]
    exact Real.log_pos (by norm_num)
  · rw [hI2, hI1]
    exact ENNReal.ofReal_lt_ofReal_iff (Real.log_pos (by norm_num)) |>.mpr
      (Real.log_lt_log (by norm_num) (by norm_num))
  · rw [hI1]
    exact ENNReal.ofReal_lt_top
  · rw [hI1, hsum_target]

end Witnesses

end InformationTheory
