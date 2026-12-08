module

public import PaperLib.Probability.SpinGlassConformalKPZ.PerturbedSK
public import PaperLib.Probability.SpinGlassConformalKPZ.PerturbedOverlap
public import PaperLib.Probability.SpinGlassConformalKPZ.GaussianComparison
public import PaperLib.Probability.SpinGlassConformalKPZ.CavityLowerBound

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Cavity Fields, Step Size, and One-Step SK Free-Energy Bounds

Provides Gaussian field helper lemmas, the one-step unperturbed SK free-energy Lipschitz bound
(`abs_integral_log_skPartition_succ_sub_le`), the mesoscopic block step size
`cavStepSize N = ⌊N^(7/8)⌋` and its asymptotics, and the finite-volume and limiting cavity
Gaussian fields (`pertCavityZ`, `pertCavityY`, `pertLimZ`, `pertLimY`) with covariance error
bounds against the `N`-spin overlap.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology ENNReal Polynomial

namespace ProbabilityTheory

section GaussianFieldHelpers

lemma hasGaussianLaw_linComb_pi {ι S : Type*} [Fintype ι] [Finite S] (A : S → ι → ℝ) :
    HasGaussianLaw (fun g : ι → ℝ ↦ fun s : S ↦ ∑ k : ι, A s k * g k)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  classical
  have := Fintype.ofFinite S
  let μ₀ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hind : iIndepFun (fun (k : ι) (g : ι → ℝ) ↦ g k) μ₀ :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hcoord (k : ι) : HasGaussianLaw (fun g : ι → ℝ ↦ g k) μ₀ := by
    refine ⟨(measurable_pi_apply k).aemeasurable, ?_⟩
    have hmp : μ₀.map (Function.eval k) = gaussianReal 0 1 :=
      (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) k).map_eq
    change IsGaussian (μ₀.map (Function.eval k))
    rw [hmp]
    infer_instance
  have hg : HasGaussianLaw (fun g : ι → ℝ ↦ g) μ₀ := hind.hasGaussianLaw hcoord
  let L : (ι → ℝ) →L[ℝ] (S → ℝ) :=
    { toFun g s := ∑ k : ι, A s k * g k
      map_add' g₁ g₂ := by ext s; simp [mul_add, Finset.sum_add_distrib]
      map_smul' c g := by ext s; simp [Finset.mul_sum, mul_left_comm]
      cont := continuous_pi fun s ↦ continuous_finsetSum Finset.univ fun k _ ↦
        continuous_const.mul (continuous_apply k) }
  exact hg.map_fun L

lemma integral_linComb_pi {ι S : Type*} [Fintype ι] (A : S → ι → ℝ) (s : S) :
    ∫ g : ι → ℝ, (∑ k : ι, A s k * g k)
      ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = 0 := by
  classical
  let μ₀ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hint (k : ι) : Integrable (fun g : ι → ℝ ↦ A s k * g k) μ₀ := by
    have hmp := measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) k
    exact (hmp.integrable_comp_of_integrable
      (memLp_id_gaussianReal' 2 (by simp) |>.integrable one_le_two)).const_mul (A s k)
  rw [integral_finsetSum Finset.univ fun k _ ↦ hint k]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [integral_const_mul]
  have hmp := measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) k
  have hev : (∫ g : ι → ℝ, g k ∂μ₀) = ∫ x : ℝ, x ∂gaussianReal 0 1 := by
    have him := integral_map (μ := μ₀) (φ := Function.eval k) (f := fun x : ℝ ↦ x)
      (measurable_pi_apply k).aemeasurable continuous_id.aestronglyMeasurable
    calc (∫ g : ι → ℝ, g k ∂μ₀)
        = ∫ x : ℝ, x ∂(μ₀.map (Function.eval k)) := him.symm
      _ = ∫ x : ℝ, x ∂gaussianReal 0 1 := by rw [hmp.map_eq]
  rw [hev, integral_id_gaussianReal, mul_zero]

lemma cov_linComb_pi {ι S : Type*} [Fintype ι] (A : S → ι → ℝ) (s t : S) :
    cov[fun g : ι → ℝ ↦ ∑ k : ι, A s k * g k,
      fun g : ι → ℝ ↦ ∑ k : ι, A t k * g k;
      Measure.pi fun _ : ι ↦ gaussianReal 0 1] = ∑ k : ι, A s k * A t k := by
  classical
  let μ₀ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hmem0 (k : ι) : MemLp (fun g : ι → ℝ ↦ g k) 2 μ₀ :=
    (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
      (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) k)
  have hind : iIndepFun (fun (k : ι) (g : ι → ℝ) ↦ g k) μ₀ :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hcov0 (k l : ι) : cov[fun g : ι → ℝ ↦ g k, fun g : ι → ℝ ↦ g l; μ₀] =
      if k = l then 1 else 0 := by
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte, covariance_self (hmem0 k).aemeasurable]
      have hmp := measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) k
      have hv : Var[id; μ₀.map (Function.eval k)] = Var[fun g : ι → ℝ ↦ g k; μ₀] :=
        variance_map aemeasurable_id hmp.measurable.aemeasurable
      rw [← hv, hmp.map_eq, variance_id_gaussianReal, NNReal.coe_one]
    · simp only [hkl, ↓reduceIte]
      exact (hind.indepFun hkl).covariance_eq_zero (hmem0 k) (hmem0 l)
  rw [covariance_fun_sum_left (fun k ↦ (hmem0 k).const_mul (A s k))
    (memLp_finsetSum _ fun l _ ↦ (hmem0 l).const_mul (A t l))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [covariance_fun_sum_right (fun l ↦ (hmem0 l).const_mul (A t l))
    ((hmem0 k).const_mul (A s k))]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, hcov0 k]
  rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [Ne.symm hlk])
    (fun hm ↦ absurd (Finset.mem_univ k) hm)]
  simp only [↓reduceIte]
  ring

lemma hasGaussianLaw_prod_fst {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {X : Ω₁ → E} (hX : HasGaussianLaw X P₁) :
    HasGaussianLaw (fun ω : Ω₁ × Ω₂ ↦ X ω.1) (P₁.prod P₂) := by
  refine ⟨hX.aemeasurable.comp_quasiMeasurePreserving
    (measurePreserving_fst (μ := P₁) (ν := P₂)).quasiMeasurePreserving, ?_⟩
  have hax : AEMeasurable X ((P₁.prod P₂).map Prod.fst) := by
    rw [(measurePreserving_fst (μ := P₁) (ν := P₂)).map_eq]
    exact hX.aemeasurable
  have hmap : (P₁.prod P₂).map (fun ω : Ω₁ × Ω₂ ↦ X ω.1) = P₁.map X := by
    change (P₁.prod P₂).map (X ∘ Prod.fst) = P₁.map X
    rw [← AEMeasurable.map_map_of_aemeasurable hax measurable_fst.aemeasurable,
      (measurePreserving_fst (μ := P₁) (ν := P₂)).map_eq]
  change IsGaussian ((P₁.prod P₂).map (fun ω : Ω₁ × Ω₂ ↦ X ω.1))
  rw [hmap]
  exact hX.isGaussian_map

lemma hasGaussianLaw_prod_snd {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {Y : Ω₂ → E} (hY : HasGaussianLaw Y P₂) :
    HasGaussianLaw (fun ω : Ω₁ × Ω₂ ↦ Y ω.2) (P₁.prod P₂) := by
  refine ⟨hY.aemeasurable.comp_quasiMeasurePreserving
    (measurePreserving_snd (μ := P₁) (ν := P₂)).quasiMeasurePreserving, ?_⟩
  have hay : AEMeasurable Y ((P₁.prod P₂).map Prod.snd) := by
    rw [(measurePreserving_snd (μ := P₁) (ν := P₂)).map_eq]
    exact hY.aemeasurable
  have hmap : (P₁.prod P₂).map (fun ω : Ω₁ × Ω₂ ↦ Y ω.2) = P₂.map Y := by
    change (P₁.prod P₂).map (Y ∘ Prod.snd) = P₂.map Y
    rw [← AEMeasurable.map_map_of_aemeasurable hay measurable_snd.aemeasurable,
      (measurePreserving_snd (μ := P₁) (ν := P₂)).map_eq]
  change IsGaussian ((P₁.prod P₂).map (fun ω : Ω₁ × Ω₂ ↦ Y ω.2))
  rw [hmap]
  exact hY.isGaussian_map

lemma hasGaussianLaw_prod_add {Ω₁ Ω₂ S : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [Finite S]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {X : Ω₁ → S → ℝ} (hX : HasGaussianLaw X P₁)
    {Y : Ω₂ → S → ℝ} (hY : HasGaussianLaw Y P₂) :
    HasGaussianLaw (fun ω : Ω₁ × Ω₂ ↦ fun s : S ↦ X ω.1 s + Y ω.2 s)
      (P₁.prod P₂) := by
  have := Fintype.ofFinite S
  have hX' := hasGaussianLaw_prod_fst (Ω₂ := Ω₂) (P₂ := P₂) hX
  have hY' := hasGaussianLaw_prod_snd (Ω₁ := Ω₁) (P₁ := P₁) hY
  have hind : (fun ω : Ω₁ × Ω₂ ↦ X ω.1) ⟂ᵢ[P₁.prod P₂]
      (fun ω : Ω₁ × Ω₂ ↦ Y ω.2) :=
    indepFun_prod₀ hX.aemeasurable hY.aemeasurable
  exact (hind.hasGaussianLaw hX' hY').fun_add

lemma integral_prod_add_eq_zero {Ω₁ Ω₂ S : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {X : Ω₁ → S → ℝ} (hX : HasGaussianLaw X P₁)
    (hEX : ∀ s, ∫ ω₁, X ω₁ s ∂P₁ = 0)
    {Y : Ω₂ → S → ℝ} (hY : HasGaussianLaw Y P₂)
    (hEY : ∀ s, ∫ ω₂, Y ω₂ s ∂P₂ = 0) (s : S) :
    ∫ ω : Ω₁ × Ω₂, (X ω.1 s + Y ω.2 s) ∂(P₁.prod P₂) = 0 := by
  have hXint : Integrable (fun ω₁ ↦ X ω₁ s) P₁ := (hX.eval s).integrable
  have hYint : Integrable (fun ω₂ ↦ Y ω₂ s) P₂ := (hY.eval s).integrable
  rw [integral_add (hXint.comp_fst P₂) (hYint.comp_snd P₁)]
  have h1 :
      (∫ ω : Ω₁ × Ω₂, X ω.1 s ∂P₁.prod P₂) = ∫ ω₁, X ω₁ s ∂P₁ := by
    rw [integral_prod _ (hXint.comp_fst P₂)]
    simp [integral_const, probReal_univ]
  have h2 :
      (∫ ω : Ω₁ × Ω₂, Y ω.2 s ∂P₁.prod P₂) = ∫ ω₂, Y ω₂ s ∂P₂ := by
    rw [integral_prod_symm _ (hYint.comp_snd P₁)]
    simp [integral_const, probReal_univ]
  rw [h1, h2, hEX s, hEY s, add_zero]

lemma cov_prod_add {Ω₁ Ω₂ S : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {X : Ω₁ → S → ℝ} (hX : HasGaussianLaw X P₁)
    {Y : Ω₂ → S → ℝ} (hY : HasGaussianLaw Y P₂) (s t : S) :
    cov[fun ω : Ω₁ × Ω₂ ↦ X ω.1 s + Y ω.2 s,
      fun ω : Ω₁ × Ω₂ ↦ X ω.1 t + Y ω.2 t; P₁.prod P₂] =
      cov[fun ω₁ ↦ X ω₁ s, fun ω₁ ↦ X ω₁ t; P₁] +
        cov[fun ω₂ ↦ Y ω₂ s, fun ω₂ ↦ Y ω₂ t; P₂] := by
  have hXs : MemLp (fun ω : Ω₁ × Ω₂ ↦ X ω.1 s) 2 (P₁.prod P₂) :=
    (hX.eval s).memLp_two.comp_measurePreserving measurePreserving_fst
  have hXt : MemLp (fun ω : Ω₁ × Ω₂ ↦ X ω.1 t) 2 (P₁.prod P₂) :=
    (hX.eval t).memLp_two.comp_measurePreserving measurePreserving_fst
  have hYs : MemLp (fun ω : Ω₁ × Ω₂ ↦ Y ω.2 s) 2 (P₁.prod P₂) :=
    (hY.eval s).memLp_two.comp_measurePreserving measurePreserving_snd
  have hYt : MemLp (fun ω : Ω₁ × Ω₂ ↦ Y ω.2 t) 2 (P₁.prod P₂) :=
    (hY.eval t).memLp_two.comp_measurePreserving measurePreserving_snd
  have hXY (u v : S) :
      cov[fun ω : Ω₁ × Ω₂ ↦ X ω.1 u,
        fun ω : Ω₁ × Ω₂ ↦ Y ω.2 v; P₁.prod P₂] = 0 := by
    have hind : (fun ω : Ω₁ × Ω₂ ↦ X ω.1 u) ⟂ᵢ[P₁.prod P₂]
        (fun ω : Ω₁ × Ω₂ ↦ Y ω.2 v) :=
      indepFun_prod₀ (hX.eval u).aemeasurable (hY.eval v).aemeasurable
    exact hind.covariance_eq_zero
      ((hX.eval u).memLp_two.comp_measurePreserving measurePreserving_fst)
      ((hY.eval v).memLp_two.comp_measurePreserving measurePreserving_snd)
  have hYX (u v : S) :
      cov[fun ω : Ω₁ × Ω₂ ↦ Y ω.2 u,
        fun ω : Ω₁ × Ω₂ ↦ X ω.1 v; P₁.prod P₂] = 0 := by
    rw [covariance_comm]; exact hXY v u
  have hcXX :
      cov[fun ω : Ω₁ × Ω₂ ↦ X ω.1 s,
          fun ω : Ω₁ × Ω₂ ↦ X ω.1 t; P₁.prod P₂] =
        cov[fun ω₁ ↦ X ω₁ s, fun ω₁ ↦ X ω₁ t; P₁] := by
    have hs : AEStronglyMeasurable (fun ω₁ ↦ X ω₁ s)
        ((P₁.prod P₂).map Prod.fst) := by
      rw [(measurePreserving_fst (μ := P₁) (ν := P₂)).map_eq]
      exact (hX.eval s).aemeasurable.aestronglyMeasurable
    have ht : AEStronglyMeasurable (fun ω₁ ↦ X ω₁ t)
        ((P₁.prod P₂).map Prod.fst) := by
      rw [(measurePreserving_fst (μ := P₁) (ν := P₂)).map_eq]
      exact (hX.eval t).aemeasurable.aestronglyMeasurable
    rw [← covariance_map_fun hs ht measurable_fst.aemeasurable,
      (measurePreserving_fst (μ := P₁) (ν := P₂)).map_eq]
  have hcYY :
      cov[fun ω : Ω₁ × Ω₂ ↦ Y ω.2 s,
          fun ω : Ω₁ × Ω₂ ↦ Y ω.2 t; P₁.prod P₂] =
        cov[fun ω₂ ↦ Y ω₂ s, fun ω₂ ↦ Y ω₂ t; P₂] := by
    have hs : AEStronglyMeasurable (fun ω₂ ↦ Y ω₂ s)
        ((P₁.prod P₂).map Prod.snd) := by
      rw [(measurePreserving_snd (μ := P₁) (ν := P₂)).map_eq]
      exact (hY.eval s).aemeasurable.aestronglyMeasurable
    have ht : AEStronglyMeasurable (fun ω₂ ↦ Y ω₂ t)
        ((P₁.prod P₂).map Prod.snd) := by
      rw [(measurePreserving_snd (μ := P₁) (ν := P₂)).map_eq]
      exact (hY.eval t).aemeasurable.aestronglyMeasurable
    rw [← covariance_map_fun hs ht measurable_snd.aemeasurable,
      (measurePreserving_snd (μ := P₁) (ν := P₂)).map_eq]
  change cov[(fun ω : Ω₁ × Ω₂ ↦ X ω.1 s) + (fun ω : Ω₁ × Ω₂ ↦ Y ω.2 s),
      (fun ω : Ω₁ × Ω₂ ↦ X ω.1 t) +
        (fun ω : Ω₁ × Ω₂ ↦ Y ω.2 t); P₁.prod P₂] = _
  rw [covariance_add_left hXs hYs (hXt.add hYt),
    covariance_add_right hXs hXt hYt, covariance_add_right hYs hXt hYt,
    hXY s t, hYX s t, add_zero, zero_add, hcXX, hcYY]

lemma integrable_log_sum_exp_of_hasGaussianLaw {Ω S : Type*} [MeasurableSpace Ω]
    [Fintype S] [Nonempty S] {P : Measure Ω} [IsProbabilityMeasure P] (b : S → ℝ)
    {X : Ω → S → ℝ} (hX : HasGaussianLaw X P) :
    Integrable (fun ω ↦ Real.log (∑ s : S, Real.exp (b s + X ω s))) P := by
  have hae : AEStronglyMeasurable
      (fun ω ↦ Real.log (∑ s : S, Real.exp (b s + X ω s))) P := by
    have hsum : AEStronglyMeasurable
        (fun ω ↦ ∑ s : S, Real.exp (b s + X ω s)) P :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun s _ ↦
        Real.continuous_exp.comp_aestronglyMeasurable
          (aestronglyMeasurable_const.add
            (hX.eval s).aemeasurable.aestronglyMeasurable)
    exact (Real.measurable_log.comp_aemeasurable hsum.aemeasurable).aestronglyMeasurable
  let c0 : ℝ := |Real.log (∑ s : S, Real.exp (b s))|
  have hdom : Integrable (fun ω ↦ c0 + ∑ s : S, |X ω s|) P :=
    (integrable_const c0).add (integrable_finsetSum Finset.univ fun s _ ↦
      (hX.eval s).integrable.abs)
  refine hdom.mono' hae (.of_forall fun ω ↦ ?_)
  set C : ℝ := ∑ τ : S, |X ω τ|
  have hsum_pos0 : 0 < ∑ s : S, Real.exp (b s) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hsum_pos1 : 0 < ∑ s : S, Real.exp (b s + X ω s) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hle_exp (s : S) : X ω s ≤ C :=
    (le_abs_self (X ω s)).trans
      (Finset.single_le_sum (fun τ _ ↦ abs_nonneg (X ω τ)) (Finset.mem_univ s))
  have hge_exp (s : S) : -C ≤ X ω s := by
    have := neg_abs_le (X ω s)
    have hle := Finset.single_le_sum (fun τ _ ↦ abs_nonneg (X ω τ)) (Finset.mem_univ s)
    linarith
  have hupper_sum :
      ∑ s : S, Real.exp (b s + X ω s) ≤ Real.exp C * ∑ s : S, Real.exp (b s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [Real.exp_add, mul_comm (Real.exp C)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hle_exp s)) (Real.exp_pos _).le
  have hlower_sum :
      Real.exp (-C) * ∑ s : S, Real.exp (b s) ≤ ∑ s : S, Real.exp (b s + X ω s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [Real.exp_add, mul_comm (Real.exp (-C))]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hge_exp s)) (Real.exp_pos _).le
  have hupper_log :
      Real.log (∑ s : S, Real.exp (b s + X ω s)) ≤
        C + Real.log (∑ s : S, Real.exp (b s)) := by
    have h := Real.log_le_log hsum_pos1 hupper_sum
    rwa [Real.log_mul (Real.exp_ne_zero C) hsum_pos0.ne', Real.log_exp] at h
  have hlower_log :
      -C + Real.log (∑ s : S, Real.exp (b s)) ≤
        Real.log (∑ s : S, Real.exp (b s + X ω s)) := by
    have h := Real.log_le_log (mul_pos (Real.exp_pos _) hsum_pos0) hlower_sum
    rwa [Real.log_mul (Real.exp_ne_zero (-C)) hsum_pos0.ne', Real.log_exp] at h
  have hsub : |Real.log (∑ s : S, Real.exp (b s + X ω s)) -
      Real.log (∑ s : S, Real.exp (b s))| ≤ C := abs_le.mpr ⟨by linarith, by linarith⟩
  have htri : |Real.log (∑ s : S, Real.exp (b s + X ω s))| ≤ c0 + C := by
    linarith [abs_sub_abs_le_abs_sub
      (Real.log (∑ s : S, Real.exp (b s + X ω s)))
      (Real.log (∑ s : S, Real.exp (b s)))]
  rwa [Real.norm_eq_abs]

end GaussianFieldHelpers

section OneStepUnperturbed

/-- Equivalence splitting `Fin (N + 1) → Bool` into `(Fin N → Bool) × Bool` via `Fin.snoc`. -/
def snocEquiv (N : ℕ) : (Fin N → Bool) × Bool ≃ (Fin (N + 1) → Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun σ := (fun i ↦ σ i.castSucc, σ (Fin.last N))
  left_inv p := by
    ext i
    · simp [Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
  right_inv σ := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [Fin.snoc_last]
    · simp [Fin.snoc_castSucc]

@[simp]
lemma snocEquiv_apply {N : ℕ} (p : (Fin N → Bool) × Bool) :
    snocEquiv N p = Fin.snoc p.1 p.2 := rfl

private lemma sum_isingSpin_snoc {N : ℕ} (τ : Fin N → Bool) (b : Bool) :
    ∑ i : Fin (N + 1), isingSpin (Fin.snoc (α := fun _ ↦ Bool) τ b i) =
      (∑ i : Fin N, isingSpin (τ i)) + isingSpin b := by
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

theorem abs_integral_log_skPartition_succ_sub_le (N : ℕ) (β h : ℝ) :
    |(∫ g, Real.log (skPartition (N + 1) β h g) ∂skCouplingMeasure (N + 1)) -
      (∫ g, Real.log (skPartition N β h g) ∂skCouplingMeasure N)| ≤
      Real.log (2 * Real.cosh h) + 2 * β ^ 2 := by
  have hlog_cosh_nn : 0 ≤ Real.log (2 * Real.cosh h) :=
    Real.log_nonneg (by linarith [Real.one_le_cosh h])
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 : (∫ g, Real.log (skPartition 0 β h g) ∂skCouplingMeasure 0) = 0 := by simp
    have h1_eq (g : Fin 1 × Fin 1 → ℝ) :
        Real.log (skPartition 1 β h g) =
          β * ((Real.sqrt 2)⁻¹ * g (0, 0)) + Real.log (2 * Real.cosh h) := by
      rw [skPartition_def]
      have hsum :
          ∑ σ : Fin 1 → Bool,
            Real.exp (β * skHamiltonian g σ + h * ∑ i : Fin 1, isingSpin (σ i)) =
            Real.exp (β * ((Real.sqrt 2)⁻¹ * g (0, 0))) * (2 * Real.cosh h) := by
        have hH (σ : Fin 1 → Bool) :
            skHamiltonian g σ = (Real.sqrt 2)⁻¹ * g (0, 0) := by
          rw [skHamiltonian_def]
          simp only [Nat.cast_one, mul_one, Fintype.sum_prod_type, Fin.sum_univ_one]
          have hsq : isingSpin (σ 0) * isingSpin (σ 0) = 1 := by cases σ 0 <;> simp
          rw [mul_assoc, hsq, mul_one]
        have hcosh : ∑ σ : Fin 1 → Bool, Real.exp (h * ∑ i : Fin 1, isingSpin (σ i)) =
            2 * Real.cosh h := by
          let e1 : (Fin 1 → Bool) ≃ Bool :=
            ⟨fun σ ↦ σ 0, fun b _ ↦ b,
              fun σ ↦ funext fun i ↦ by fin_cases i; rfl, fun _ ↦ rfl⟩
          rw [Fintype.sum_equiv e1 _ (fun b ↦ Real.exp (h * isingSpin b))
            fun σ ↦ by simp [e1], Fintype.sum_bool,
            isingSpin_true, isingSpin_false, mul_one, mul_neg, mul_one, Real.cosh_eq]
          ring
        simp_rw [hH, Real.exp_add, ← Finset.mul_sum, hcosh]
      rw [hsum, Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp]
    have hg0 : ∫ g : Fin 1 × Fin 1 → ℝ, g (0, 0) ∂skCouplingMeasure 1 = 0 := by
      have hmp := measurePreserving_eval (fun _ : Fin 1 × Fin 1 ↦ gaussianReal 0 1) (0, 0)
      rw [skCouplingMeasure_def]
      simpa [hmp.map_eq, integral_id_gaussianReal] using
        (integral_map (μ := Measure.pi fun _ : Fin 1 × Fin 1 ↦ gaussianReal 0 1)
          hmp.measurable.aemeasurable (f := id) aestronglyMeasurable_id).symm
    have hint_g : Integrable
        (fun g : Fin 1 × Fin 1 → ℝ ↦ β * ((Real.sqrt 2)⁻¹ * g (0, 0)))
        (skCouplingMeasure 1) := by
      have hmp := measurePreserving_eval (fun _ : Fin 1 × Fin 1 ↦ gaussianReal 0 1) (0, 0)
      exact ((hmp.integrable_comp_of_integrable
        ((memLp_id_gaussianReal' 2 (by simp)).integrable one_le_two)).const_mul _).const_mul _
    simp_rw [h1_eq]
    rw [integral_add hint_g (integrable_const _), integral_const_mul, integral_const_mul, hg0,
      mul_zero, mul_zero, zero_add, integral_const, probReal_univ, one_smul, h0, sub_zero,
      abs_of_nonneg hlog_cosh_nn]
    linarith [sq_nonneg β]
  · let S := (Fin N → Bool) × Bool
    let b0 (p : S) : ℝ := h * ∑ i : Fin N, isingSpin (p.1 i) + h * isingSpin p.2
    let A1 (p : S) (q : Fin (N + 1) × Fin (N + 1)) : ℝ :=
      β * (Real.sqrt (2 * ((N + 1 : ℕ) : ℝ)))⁻¹ *
        isingSpin (Fin.snoc (α := fun _ ↦ Bool) p.1 p.2 q.1) *
        isingSpin (Fin.snoc (α := fun _ ↦ Bool) p.1 p.2 q.2)
    let A2 (p : S) (q : Fin N × Fin N) : ℝ :=
      β * (Real.sqrt (2 * (N : ℝ)))⁻¹ * isingSpin (p.1 q.1) * isingSpin (p.1 q.2)
    let X1 (g : Fin (N + 1) × Fin (N + 1) → ℝ) (p : S) : ℝ := ∑ q, A1 p q * g q
    let X2 (g : Fin N × Fin N → ℝ) (p : S) : ℝ := ∑ q, A2 p q * g q
    have hX1_eq (g : Fin (N + 1) × Fin (N + 1) → ℝ) (p : S) :
        X1 g p = β * skHamiltonian g (Fin.snoc p.1 p.2) := by
      simp only [X1, A1, skHamiltonian_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      ring
    have hX2_eq (g : Fin N × Fin N → ℝ) (p : S) :
        X2 g p = β * skHamiltonian g p.1 := by
      simp only [X2, A2, skHamiltonian_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      ring
    have hZ1 (g : Fin (N + 1) × Fin (N + 1) → ℝ) :
        Real.log (skPartition (N + 1) β h g) =
          Real.log (∑ p : S, Real.exp (b0 p + X1 g p)) := by
      congr 1
      rw [skPartition_def, ← (snocEquiv N).sum_comp]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [snocEquiv, Equiv.coe_fn_mk, hX1_eq g p, sum_isingSpin_snoc, mul_add]
      congr 1; dsimp only [b0]; ring
    have hZ2 (g : Fin N × Fin N → ℝ) :
        Real.log (2 * Real.cosh h) + Real.log (skPartition N β h g) =
          Real.log (∑ p : S, Real.exp (b0 p + X2 g p)) := by
      have hsum :
          ∑ p : S, Real.exp (b0 p + X2 g p) = (2 * Real.cosh h) * skPartition N β h g := by
        rw [Fintype.sum_prod_type, skPartition_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        have hinner :
            ∑ b : Bool, Real.exp (b0 (τ, b) + X2 g (τ, b)) =
              (2 * Real.cosh h) *
                Real.exp (β * skHamiltonian g τ + h * ∑ i : Fin N, isingSpin (τ i)) := by
          have hexp (b : Bool) :
              Real.exp (b0 (τ, b) + X2 g (τ, b)) =
                Real.exp (β * skHamiltonian g τ + h * ∑ i : Fin N, isingSpin (τ i)) *
                  Real.exp (h * isingSpin b) := by
            rw [← Real.exp_add, hX2_eq g (τ, b)]
            congr 1; dsimp only [b0]; ring
          simp_rw [hexp, ← Finset.mul_sum, Fintype.sum_bool, isingSpin_true, isingSpin_false,
            mul_one, mul_neg, mul_one]
          rw [Real.cosh_eq]; ring
        exact hinner
      rw [hsum, Real.log_mul (by positivity) (skPartition_pos N β h g).ne']
    have hcov1 (p₁ p₂ : S) :
        cov[fun g ↦ X1 g p₁, fun g ↦ X1 g p₂; skCouplingMeasure (N + 1)] =
          β ^ 2 / (2 * ((N : ℝ) + 1)) *
            (∑ i : Fin N, isingSpin (p₁.1 i) * isingSpin (p₂.1 i) +
              isingSpin p₁.2 * isingSpin p₂.2) ^ 2 := by
      simp_rw [hX1_eq, covariance_const_mul_left, covariance_const_mul_right,
        covariance_skHamiltonian (Nat.succ_ne_zero N)]
      rw [siteOverlap_def, Finset.card_univ, Fintype.card_fin]
      simp only [Function.comp_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hN1]
    have hcov2 (p₁ p₂ : S) :
        cov[fun g ↦ X2 g p₁, fun g ↦ X2 g p₂; skCouplingMeasure N] =
          β ^ 2 / (2 * (N : ℝ)) *
            (∑ i : Fin N, isingSpin (p₁.1 i) * isingSpin (p₂.1 i)) ^ 2 := by
      simp_rw [hX2_eq, covariance_const_mul_left, covariance_const_mul_right,
        covariance_skHamiltonian hN.ne']
      rw [siteOverlap_def, Finset.card_univ, Fintype.card_fin]
      simp only [Function.comp_apply]
      have hNne : (N : ℝ) ≠ 0 := by positivity
      field_simp [hNne]
    have hΔ (p₁ p₂ : S) :
        |cov[fun g ↦ X1 g p₁, fun g ↦ X1 g p₂; skCouplingMeasure (N + 1)] -
          cov[fun g ↦ X2 g p₁, fun g ↦ X2 g p₂; skCouplingMeasure N]| ≤ 2 * β ^ 2 := by
      rw [hcov1 p₁ p₂, hcov2 p₁ p₂]
      set U : ℝ := ∑ i : Fin N, isingSpin (p₁.1 i) * isingSpin (p₂.1 i)
      set e : ℝ := isingSpin p₁.2 * isingSpin p₂.2
      have hU_abs : |U| ≤ (N : ℝ) := by
        calc |U| ≤ ∑ i : Fin N, |isingSpin (p₁.1 i) * isingSpin (p₂.1 i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = (N : ℝ) := by simp [abs_mul, abs_isingSpin]
      have he_sq : e ^ 2 = 1 := by
        dsimp only [e]
        cases p₁.2 <;> cases p₂.2 <;> simp
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
      have hid :
          β ^ 2 / (2 * ((N : ℝ) + 1)) * (U + e) ^ 2 -
            β ^ 2 / (2 * (N : ℝ)) * U ^ 2 =
            (β ^ 2 / 2) *
              ((2 * (N : ℝ) * U * e + (N : ℝ) - U ^ 2) / ((N : ℝ) * ((N : ℝ) + 1))) := by
        have h1 : (U + e) ^ 2 = U ^ 2 + 2 * U * e + 1 := by nlinarith [he_sq]
        rw [h1]
        field_simp [hNpos.ne', hN1pos.ne']
        ring
      rw [hid, abs_mul, abs_of_nonneg (by positivity : 0 ≤ β ^ 2 / 2),
        abs_div, abs_of_pos (mul_pos hNpos hN1pos)]
      have hU_sq : U ^ 2 ≤ (N : ℝ) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg U) hU_abs 2
      have he_abs : |e| = 1 := by
        dsimp only [e]
        cases p₁.2 <;> cases p₂.2 <;> simp
      have hnum : |2 * (N : ℝ) * U * e + (N : ℝ) - U ^ 2| ≤
          4 * (N : ℝ) * ((N : ℝ) + 1) := by
        calc |2 * (N : ℝ) * U * e + (N : ℝ) - U ^ 2|
            ≤ |2 * (N : ℝ) * U * e + (N : ℝ)| + |U ^ 2| := abs_sub _ _
          _ ≤ (|2 * (N : ℝ) * U * e| + |(N : ℝ)|) + U ^ 2 := by
              rw [abs_of_nonneg (sq_nonneg U)]
              exact add_le_add (abs_add_le _ _) le_rfl
          _ = 2 * (N : ℝ) * |U| * |e| + (N : ℝ) + U ^ 2 := by
              rw [abs_mul, abs_mul, abs_mul, abs_two,
                abs_of_nonneg hNpos.le]
          _ ≤ 2 * (N : ℝ) * (N : ℝ) * 1 + (N : ℝ) + (N : ℝ) ^ 2 := by
              rw [he_abs]
              gcongr
          _ ≤ 4 * (N : ℝ) * ((N : ℝ) + 1) := by
              nlinarith [hNpos.le]
      have hfrac :
          |2 * (N : ℝ) * U * e + (N : ℝ) - U ^ 2| / ((N : ℝ) * ((N : ℝ) + 1)) ≤ 4 :=
        (div_le_iff₀ (mul_pos hNpos hN1pos)).mpr (by linarith)
      calc (β ^ 2 / 2) *
            (|2 * (N : ℝ) * U * e + (N : ℝ) - U ^ 2| / ((N : ℝ) * ((N : ℝ) + 1)))
          ≤ (β ^ 2 / 2) * 4 := mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = 2 * β ^ 2 := by ring
    have hcomp := abs_integral_logSumExp_sub_le b0
      (hasGaussianLaw_linComb_pi A1) (integral_linComb_pi A1)
      (hasGaussianLaw_linComb_pi A2) (integral_linComb_pi A2) hΔ
    have hI1 :
        (∫ g, Real.log (∑ p : S, Real.exp (b0 p + X1 g p))
          ∂skCouplingMeasure (N + 1)) =
          ∫ g, Real.log (skPartition (N + 1) β h g) ∂skCouplingMeasure (N + 1) :=
      integral_congr_ae (.of_forall fun g ↦ (hZ1 g).symm)
    have hI2 :
        (∫ g, Real.log (∑ p : S, Real.exp (b0 p + X2 g p))
          ∂skCouplingMeasure N) =
          ∫ g, (Real.log (2 * Real.cosh h) + Real.log (skPartition N β h g))
            ∂skCouplingMeasure N :=
      integral_congr_ae (.of_forall fun g ↦ (hZ2 g).symm)
    change |(∫ g, Real.log (∑ p : S, Real.exp (b0 p + X1 g p))
          ∂skCouplingMeasure (N + 1)) -
        (∫ g, Real.log (∑ p : S, Real.exp (b0 p + X2 g p))
          ∂skCouplingMeasure N)| ≤ 2 * β ^ 2 at hcomp
    rw [hI1, hI2] at hcomp
    have hshift :
        (∫ g, (Real.log (2 * Real.cosh h) + Real.log (skPartition N β h g))
          ∂skCouplingMeasure N) =
          Real.log (2 * Real.cosh h) +
            ∫ g, Real.log (skPartition N β h g) ∂skCouplingMeasure N := by
      rw [integral_add (integrable_const _) (integrable_log_skPartition N β h),
        integral_const, probReal_univ, one_smul]
    rw [hshift] at hcomp
    have htri :
        |(∫ g, Real.log (skPartition (N + 1) β h g) ∂skCouplingMeasure (N + 1)) -
          (∫ g, Real.log (skPartition N β h g) ∂skCouplingMeasure N)| ≤
          |(∫ g, Real.log (skPartition (N + 1) β h g) ∂skCouplingMeasure (N + 1)) -
            (Real.log (2 * Real.cosh h) +
              ∫ g, Real.log (skPartition N β h g) ∂skCouplingMeasure N)| +
          |Real.log (2 * Real.cosh h)| := by
      have hid :
          (∫ g, Real.log (skPartition (N + 1) β h g) ∂skCouplingMeasure (N + 1)) -
            (∫ g, Real.log (skPartition N β h g) ∂skCouplingMeasure N) =
          ((∫ g, Real.log (skPartition (N + 1) β h g) ∂skCouplingMeasure (N + 1)) -
            (Real.log (2 * Real.cosh h) +
              ∫ g, Real.log (skPartition N β h g) ∂skCouplingMeasure N)) +
            Real.log (2 * Real.cosh h) := by ring
      rw [hid]
      exact abs_add_le _ _
    rw [abs_of_nonneg hlog_cosh_nn] at htri
    linarith

end OneStepUnperturbed

section StepSize

/-- Mesoscopic cavity block length `M_N = ⌊N ^ (7 / 8)⌋`. -/
noncomputable def cavStepSize (N : ℕ) : ℕ :=
  Nat.floor ((N : ℝ) ^ ((7 : ℝ) / 8))

lemma cavStepSize_le (N : ℕ) : cavStepSize N ≤ N := by
  dsimp only [cavStepSize]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact Nat.floor_le_of_le (by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
      calc (N : ℝ) ^ ((7 : ℝ) / 8) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
        _ = (N : ℝ) := Real.rpow_one (N : ℝ))

lemma tendsto_cavStepSize_atTop :
    Tendsto (fun N : ℕ ↦ (cavStepSize N : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro C
  have hrpow : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((7 : ℝ) / 8)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 8)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.mp hrpow (C + 1)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have h1 := hN₀ N hN
  have h2 := Nat.lt_floor_add_one ((N : ℝ) ^ ((7 : ℝ) / 8))
  change (N : ℝ) ^ ((7 : ℝ) / 8) < (cavStepSize N : ℝ) + 1 at h2
  linarith

lemma eventually_one_le_cavStepSize : ∀ᶠ N : ℕ in atTop, 1 ≤ cavStepSize N := by
  have hev := (tendsto_atTop.mp tendsto_cavStepSize_atTop) 1
  refine hev.mono fun N hN ↦ ?_
  exact_mod_cast hN

lemma tendsto_cavStepSize_div_atTop :
    Tendsto (fun N : ℕ ↦ (cavStepSize N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have hzero : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 : ℝ) / 8)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
      tendsto_natCast_atTop_atTop
    exact h.congr fun N ↦ by dsimp only [Function.comp_apply]; ring_nf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (.of_forall fun N ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hfl : (cavStepSize N : ℝ) ≤ (N : ℝ) ^ ((7 : ℝ) / 8) :=
    Nat.floor_le (Real.rpow_nonneg hNpos.le _)
  calc (cavStepSize N : ℝ) / (N : ℝ)
      ≤ (N : ℝ) ^ ((7 : ℝ) / 8) / (N : ℝ) := div_le_div_of_nonneg_right hfl hNpos.le
    _ = (N : ℝ) ^ ((7 : ℝ) / 8) * (N : ℝ) ^ (-1 : ℝ) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    _ = (N : ℝ) ^ (-(1 : ℝ) / 8) := by
        rw [← Real.rpow_add hNpos]; congr 1; norm_num

lemma tendsto_pertScale_sq_div_cavStepSize :
    Tendsto (fun N : ℕ ↦ (pertScale N) ^ 2 / (cavStepSize N : ℝ)) atTop (𝓝 0) := by
  have hzero : Tendsto (fun N : ℕ ↦ 2 * (N : ℝ) ^ (-(1 : ℝ) / 8)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
      tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.mul
      (h.congr fun N ↦ by dsimp only [Function.comp_apply]; ring_nf)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (.of_forall fun N ↦ by positivity) ?_
  have hev_pow : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (N : ℝ) ^ ((7 : ℝ) / 8) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 8)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop 1, hev_pow] with N hN hN2
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ ((7 : ℝ) / 8))
  have hM_lo : (1 / 2 : ℝ) * (N : ℝ) ^ ((7 : ℝ) / 8) ≤ (cavStepSize N : ℝ) := by
    change (N : ℝ) ^ ((7 : ℝ) / 8) < (cavStepSize N : ℝ) + 1 at hlt
    linarith
  have hM_pos : 0 < (cavStepSize N : ℝ) := by linarith
  have hsq : (pertScale N) ^ 2 = (N : ℝ) ^ ((3 : ℝ) / 4) := by
    have hsc : pertScale N = (N : ℝ) ^ ((3 : ℝ) / 8) := rfl
    rw [hsc, ← Real.rpow_natCast ((N : ℝ) ^ ((3 : ℝ) / 8)) 2, ← Real.rpow_mul hNpos.le]
    norm_num
  rw [hsq]
  calc (N : ℝ) ^ ((3 : ℝ) / 4) / (cavStepSize N : ℝ)
      ≤ (N : ℝ) ^ ((3 : ℝ) / 4) / ((1 / 2 : ℝ) * (N : ℝ) ^ ((7 : ℝ) / 8)) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hNpos.le _) (by positivity) hM_lo
    _ = 2 * ((N : ℝ) ^ ((3 : ℝ) / 4) * ((N : ℝ) ^ ((7 : ℝ) / 8))⁻¹) := by
        rw [div_eq_mul_inv, mul_inv]; ring
    _ = 2 * ((N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ (-((7 : ℝ) / 8))) := by
        rw [Real.rpow_neg hNpos.le]
    _ = 2 * (N : ℝ) ^ (-(1 : ℝ) / 8) := by
        rw [← Real.rpow_add hNpos]; congr 2; norm_num

end StepSize

section CavityFields

/-- Standard Gaussian measure on `Fin K → ℝ` for the cavity Z field. -/
noncomputable def pertCavityZMeasure (K : ℕ) : Measure (Fin K → ℝ) :=
  Measure.pi fun _ : Fin K ↦ gaussianReal 0 1

lemma pertCavityZMeasure_def (K : ℕ) :
    pertCavityZMeasure K = Measure.pi fun _ : Fin K ↦ gaussianReal 0 1 := rfl

instance instIsProbabilityMeasurePertCavityZMeasure (K : ℕ) :
    IsProbabilityMeasure (pertCavityZMeasure K) := by
  rw [pertCavityZMeasure_def]
  infer_instance

/-- Cavity Z Gaussian field at size `K`: variance scale `β^2 * K / (K + 1)`. -/
noncomputable def pertCavityZ (K : ℕ) (β : ℝ) (rc : Fin K → ℝ)
    (τ : Fin K → Bool) : ℝ :=
  β * (Real.sqrt ((K : ℝ) + 1))⁻¹ * ∑ i : Fin K, rc i * isingSpin (τ i)

/-- Cavity Y Gaussian field at size `K`: variance scale `β^2 * K / (2 * (K + 1))`. -/
noncomputable def pertCavityY (K : ℕ) (β : ℝ) (y : Fin K × Fin K → ℝ)
    (τ : Fin K → Bool) : ℝ :=
  β * (Real.sqrt ((K : ℝ) + 1))⁻¹ * skHamiltonian y τ

/-- Limiting `N`-spin cavity Z Gaussian field: covariance `β^2 * R_N(σ₁, σ₂)`. -/
noncomputable def pertLimZ (N : ℕ) (β : ℝ) (rc' : Fin N → ℝ)
    (σ : Fin N → Bool) : ℝ :=
  β * (Real.sqrt (N : ℝ))⁻¹ * ∑ i : Fin N, rc' i * isingSpin (σ i)

/-- Limiting `N`-spin cavity Y Gaussian field: covariance `(β^2 / 2) * R_N(σ₁, σ₂)^2`. -/
noncomputable def pertLimY (N : ℕ) (β : ℝ) (y' : Fin N × Fin N → ℝ)
    (σ : Fin N → Bool) : ℝ :=
  β * (Real.sqrt (N : ℝ))⁻¹ * skHamiltonian y' σ

@[simp]
lemma pertExtSpinRestr_snoc {N m : ℕ} (τ : Fin (N + m) → Bool) (b : Bool) :
    pertExtSpinRestr (N := N) (m := m + 1) (Fin.snoc τ b) = pertExtSpinRestr τ := by
  ext i
  have hcast : (Fin.castAdd (m + 1) i : Fin (N + m + 1)) =
      Fin.castSucc (Fin.castAdd m i) := by
    ext; simp
  change Fin.snoc (α := fun _ ↦ Bool) τ b (Fin.castAdd (m + 1) i) = τ (Fin.castAdd m i)
  rw [hcast, Fin.snoc_castSucc]

lemma hasGaussianLaw_pertCavityZ (K : ℕ) (β : ℝ) :
    HasGaussianLaw (pertCavityZ K β) (pertCavityZMeasure K) := by
  let A (τ : Fin K → Bool) (i : Fin K) : ℝ :=
    β * (Real.sqrt ((K : ℝ) + 1))⁻¹ * isingSpin (τ i)
  have heq : pertCavityZ K β = fun rc τ ↦ ∑ i : Fin K, A τ i * rc i := by
    ext rc τ
    simp only [pertCavityZ, A, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [heq, pertCavityZMeasure_def]
  exact hasGaussianLaw_linComb_pi A

lemma integral_pertCavityZ (K : ℕ) (β : ℝ) (τ : Fin K → Bool) :
    ∫ rc, pertCavityZ K β rc τ ∂pertCavityZMeasure K = 0 := by
  let A (τ' : Fin K → Bool) (i : Fin K) : ℝ :=
    β * (Real.sqrt ((K : ℝ) + 1))⁻¹ * isingSpin (τ' i)
  have heq : (fun rc ↦ pertCavityZ K β rc τ) = fun rc ↦ ∑ i : Fin K, A τ i * rc i := by
    ext rc
    simp only [pertCavityZ, A, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [heq, pertCavityZMeasure_def]
  exact integral_linComb_pi A τ

lemma cov_pertCavityZ (K : ℕ) (β : ℝ) (τ₁ τ₂ : Fin K → Bool) :
    cov[fun rc ↦ pertCavityZ K β rc τ₁, fun rc ↦ pertCavityZ K β rc τ₂;
      pertCavityZMeasure K] =
      β ^ 2 / ((K : ℝ) + 1) * ∑ i : Fin K, isingSpin (τ₁ i) * isingSpin (τ₂ i) := by
  let A (τ' : Fin K → Bool) (i : Fin K) : ℝ :=
    β * (Real.sqrt ((K : ℝ) + 1))⁻¹ * isingSpin (τ' i)
  have heq (τ' : Fin K → Bool) :
      (fun rc ↦ pertCavityZ K β rc τ') = fun rc ↦ ∑ i : Fin K, A τ' i * rc i := by
    ext rc
    simp only [pertCavityZ, A, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [heq τ₁, heq τ₂, pertCavityZMeasure_def, cov_linComb_pi A τ₁ τ₂]
  have hK1 : 0 ≤ (K : ℝ) + 1 := by positivity
  have hterm (i : Fin K) :
      A τ₁ i * A τ₂ i =
        β ^ 2 / ((K : ℝ) + 1) * (isingSpin (τ₁ i) * isingSpin (τ₂ i)) := by
    dsimp only [A]
    calc (β * (Real.sqrt ((K : ℝ) + 1))⁻¹ * isingSpin (τ₁ i)) *
          (β * (Real.sqrt ((K : ℝ) + 1))⁻¹ * isingSpin (τ₂ i))
        = β ^ 2 * ((Real.sqrt ((K : ℝ) + 1))⁻¹ * (Real.sqrt ((K : ℝ) + 1))⁻¹) *
            (isingSpin (τ₁ i) * isingSpin (τ₂ i)) := by ring
      _ = β ^ 2 / ((K : ℝ) + 1) * (isingSpin (τ₁ i) * isingSpin (τ₂ i)) := by
          rw [← mul_inv, Real.mul_self_sqrt hK1, div_eq_mul_inv]
  simp_rw [hterm, ← Finset.mul_sum]

lemma hasGaussianLaw_pertLimZ (N : ℕ) (β : ℝ) :
    HasGaussianLaw (pertLimZ N β) (pertCavityZMeasure N) := by
  let A (σ : Fin N → Bool) (i : Fin N) : ℝ :=
    β * (Real.sqrt (N : ℝ))⁻¹ * isingSpin (σ i)
  have heq : pertLimZ N β = fun rc σ ↦ ∑ i : Fin N, A σ i * rc i := by
    ext rc σ
    simp only [pertLimZ, A, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [heq, pertCavityZMeasure_def]
  exact hasGaussianLaw_linComb_pi A

lemma integral_pertLimZ (N : ℕ) (β : ℝ) (σ : Fin N → Bool) :
    ∫ rc, pertLimZ N β rc σ ∂pertCavityZMeasure N = 0 := by
  let A (σ' : Fin N → Bool) (i : Fin N) : ℝ :=
    β * (Real.sqrt (N : ℝ))⁻¹ * isingSpin (σ' i)
  have heq : (fun rc ↦ pertLimZ N β rc σ) = fun rc ↦ ∑ i : Fin N, A σ i * rc i := by
    ext rc
    simp only [pertLimZ, A, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [heq, pertCavityZMeasure_def]
  exact integral_linComb_pi A σ

lemma cov_pertLimZ {N : ℕ} (hN : 1 ≤ N) (β : ℝ) (σ₁ σ₂ : Fin N → Bool) :
    cov[fun rc ↦ pertLimZ N β rc σ₁, fun rc ↦ pertLimZ N β rc σ₂;
      pertCavityZMeasure N] =
      β ^ 2 * siteOverlap Finset.univ (isingSpin ∘ σ₁) (isingSpin ∘ σ₂) := by
  let A (σ' : Fin N → Bool) (i : Fin N) : ℝ :=
    β * (Real.sqrt (N : ℝ))⁻¹ * isingSpin (σ' i)
  have heq (σ' : Fin N → Bool) :
      (fun rc ↦ pertLimZ N β rc σ') = fun rc ↦ ∑ i : Fin N, A σ' i * rc i := by
    ext rc
    simp only [pertLimZ, A, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [heq σ₁, heq σ₂, pertCavityZMeasure_def, cov_linComb_pi A σ₁ σ₂]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hterm (i : Fin N) :
      A σ₁ i * A σ₂ i =
        β ^ 2 * (N : ℝ)⁻¹ * (isingSpin (σ₁ i) * isingSpin (σ₂ i)) := by
    dsimp only [A]
    calc (β * (Real.sqrt (N : ℝ))⁻¹ * isingSpin (σ₁ i)) *
          (β * (Real.sqrt (N : ℝ))⁻¹ * isingSpin (σ₂ i))
        = β ^ 2 * ((Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ))⁻¹) *
            (isingSpin (σ₁ i) * isingSpin (σ₂ i)) := by ring
      _ = β ^ 2 * (N : ℝ)⁻¹ * (isingSpin (σ₁ i) * isingSpin (σ₂ i)) := by
          rw [← mul_inv, Real.mul_self_sqrt hNpos.le]
  simp_rw [hterm, ← Finset.mul_sum, siteOverlap_def, Finset.card_univ, Fintype.card_fin]
  simp only [Function.comp_apply]
  ring

lemma hasGaussianLaw_skHamiltonian_scaled (K : ℕ) (c : ℝ) :
    HasGaussianLaw (fun (g : Fin K × Fin K → ℝ) (τ : Fin K → Bool) ↦
      c * skHamiltonian g τ) (skCouplingMeasure K) := by
  let A (τ : Fin K → Bool) (p : Fin K × Fin K) : ℝ :=
    c * (Real.sqrt (2 * (K : ℝ)))⁻¹ * isingSpin (τ p.1) * isingSpin (τ p.2)
  have heq : (fun (g : Fin K × Fin K → ℝ) (τ : Fin K → Bool) ↦ c * skHamiltonian g τ) =
      fun g τ ↦ ∑ p : Fin K × Fin K, A τ p * g p := by
    ext g τ
    simp only [skHamiltonian_def, A, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  rw [heq, skCouplingMeasure_def]
  exact hasGaussianLaw_linComb_pi A

lemma integral_skHamiltonian_scaled (K : ℕ) (c : ℝ) (τ : Fin K → Bool) :
    ∫ g, c * skHamiltonian g τ ∂skCouplingMeasure K = 0 := by
  rw [integral_const_mul, integral_skHamiltonian, mul_zero]

lemma cov_pertCavityY {K : ℕ} (hK : 1 ≤ K) (β : ℝ) (τ₁ τ₂ : Fin K → Bool) :
    cov[fun y ↦ pertCavityY K β y τ₁, fun y ↦ pertCavityY K β y τ₂;
      skCouplingMeasure K] =
      β ^ 2 * (K : ℝ) / (2 * ((K : ℝ) + 1)) *
        (siteOverlap Finset.univ (isingSpin ∘ τ₁) (isingSpin ∘ τ₂)) ^ 2 := by
  simp_rw [pertCavityY, covariance_const_mul_left, covariance_const_mul_right,
    covariance_skHamiltonian (Nat.pos_iff_ne_zero.mp hK)]
  have hK1 : 0 ≤ (K : ℝ) + 1 := by positivity
  have hK1_ne : (K : ℝ) + 1 ≠ 0 := by positivity
  calc β * (Real.sqrt ((K : ℝ) + 1))⁻¹ * (β * (Real.sqrt ((K : ℝ) + 1))⁻¹ *
        ((K : ℝ) / 2 *
          (siteOverlap Finset.univ (isingSpin ∘ τ₁) (isingSpin ∘ τ₂)) ^ 2))
      = β ^ 2 * ((Real.sqrt ((K : ℝ) + 1))⁻¹ * (Real.sqrt ((K : ℝ) + 1))⁻¹) *
          ((K : ℝ) / 2) *
          (siteOverlap Finset.univ (isingSpin ∘ τ₁) (isingSpin ∘ τ₂)) ^ 2 := by ring
    _ = β ^ 2 * ((K : ℝ) + 1)⁻¹ * ((K : ℝ) / 2) *
          (siteOverlap Finset.univ (isingSpin ∘ τ₁) (isingSpin ∘ τ₂)) ^ 2 := by
        rw [← mul_inv, Real.mul_self_sqrt hK1]
    _ = β ^ 2 * (K : ℝ) / (2 * ((K : ℝ) + 1)) *
          (siteOverlap Finset.univ (isingSpin ∘ τ₁) (isingSpin ∘ τ₂)) ^ 2 := by
        field_simp [hK1_ne]

lemma cov_pertLimY {N : ℕ} (hN : 1 ≤ N) (β : ℝ) (σ₁ σ₂ : Fin N → Bool) :
    cov[fun y ↦ pertLimY N β y σ₁, fun y ↦ pertLimY N β y σ₂; skCouplingMeasure N] =
      (β ^ 2 / 2) * (siteOverlap Finset.univ (isingSpin ∘ σ₁) (isingSpin ∘ σ₂)) ^ 2 := by
  simp_rw [pertLimY, covariance_const_mul_left, covariance_const_mul_right,
    covariance_skHamiltonian (Nat.pos_iff_ne_zero.mp hN)]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  calc β * (Real.sqrt (N : ℝ))⁻¹ * (β * (Real.sqrt (N : ℝ))⁻¹ *
        ((N : ℝ) / 2 * (siteOverlap Finset.univ (isingSpin ∘ σ₁) (isingSpin ∘ σ₂)) ^ 2))
      = β ^ 2 * ((Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ))⁻¹) * ((N : ℝ) / 2) *
          (siteOverlap Finset.univ (isingSpin ∘ σ₁) (isingSpin ∘ σ₂)) ^ 2 := by ring
    _ = β ^ 2 * (N : ℝ)⁻¹ * ((N : ℝ) / 2) *
          (siteOverlap Finset.univ (isingSpin ∘ σ₁) (isingSpin ∘ σ₂)) ^ 2 := by
        rw [← mul_inv, Real.mul_self_sqrt hNpos.le]
    _ = (β ^ 2 / 2) *
          (siteOverlap Finset.univ (isingSpin ∘ σ₁) (isingSpin ∘ σ₂)) ^ 2 := by
        field_simp [hNpos.ne']

lemma sum_isingSpin_split {N m : ℕ} (τ₁ τ₂ : Fin (N + m) → Bool) :
    (∑ i : Fin (N + m), isingSpin (τ₁ i) * isingSpin (τ₂ i)) =
      (∑ i : Fin N,
          isingSpin (pertExtSpinRestr τ₁ i) * isingSpin (pertExtSpinRestr τ₂ i)) +
        ∑ j : Fin m,
          isingSpin (τ₁ (Fin.natAdd N j)) * isingSpin (τ₂ (Fin.natAdd N j)) :=
  Fin.sum_univ_add (fun i : Fin (N + m) ↦ isingSpin (τ₁ i) * isingSpin (τ₂ i))

lemma abs_cov_pertCavityZ_sub_pertLimZ_le {N : ℕ} (hN : 1 ≤ N) (m : ℕ) (β : ℝ)
    (τ₁ τ₂ : Fin (N + m) → Bool) :
    |cov[fun rc ↦ pertCavityZ (N + m) β rc τ₁,
        fun rc ↦ pertCavityZ (N + m) β rc τ₂; pertCavityZMeasure (N + m)] -
      cov[fun rc' ↦ pertLimZ N β rc' (pertExtSpinRestr τ₁),
        fun rc' ↦ pertLimZ N β rc' (pertExtSpinRestr τ₂); pertCavityZMeasure N]| ≤
      2 * β ^ 2 * ((m : ℝ) + 1) / (N : ℝ) := by
  rw [cov_pertCavityZ (N + m) β τ₁ τ₂, cov_pertLimZ hN β _ _]
  rw [sum_isingSpin_split τ₁ τ₂]
  set UN : ℝ := ∑ i : Fin N,
    isingSpin (pertExtSpinRestr τ₁ i) * isingSpin (pertExtSpinRestr τ₂ i)
  set Um : ℝ := ∑ j : Fin m,
    isingSpin (τ₁ (Fin.natAdd N j)) * isingSpin (τ₂ (Fin.natAdd N j))
  have hRN : siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr τ₁)
      (isingSpin ∘ pertExtSpinRestr τ₂) = (N : ℝ)⁻¹ * UN := by
    rw [siteOverlap_def, Finset.card_univ, Fintype.card_fin]
    rfl
  rw [hRN]
  have hUN_abs : |UN| ≤ (N : ℝ) := by
    calc |UN| ≤ ∑ i : Fin N, |isingSpin (pertExtSpinRestr τ₁ i) *
          isingSpin (pertExtSpinRestr τ₂ i)| := Finset.abs_sum_le_sum_abs _ _
      _ = (N : ℝ) := by simp [abs_mul, abs_isingSpin]
  have hUm_abs : |Um| ≤ (m : ℝ) := by
    calc |Um| ≤ ∑ j : Fin m, |isingSpin (τ₁ (Fin.natAdd N j)) *
          isingSpin (τ₂ (Fin.natAdd N j))| := Finset.abs_sum_le_sum_abs _ _
      _ = (m : ℝ) := by simp [abs_mul, abs_isingSpin]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hK1pos : (0 : ℝ) < ((N + m : ℕ) : ℝ) + 1 := by positivity
  have hid :
      β ^ 2 / (((N + m : ℕ) : ℝ) + 1) * (UN + Um) - β ^ 2 * ((N : ℝ)⁻¹ * UN) =
        β ^ 2 * ((Um - ((m : ℝ) + 1) * ((N : ℝ)⁻¹ * UN)) /
          (((N + m : ℕ) : ℝ) + 1)) := by
    push_cast
    field_simp [hNpos.ne', hK1pos.ne']
    ring
  rw [hid, abs_mul, abs_of_nonneg (sq_nonneg β), abs_div, abs_of_pos hK1pos]
  have hRN_abs : |(N : ℝ)⁻¹ * UN| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
    calc (N : ℝ)⁻¹ * |UN| ≤ (N : ℝ)⁻¹ * (N : ℝ) :=
          mul_le_mul_of_nonneg_left hUN_abs (by positivity)
      _ = 1 := inv_mul_cancel₀ hNpos.ne'
  have hnum : |Um - ((m : ℝ) + 1) * ((N : ℝ)⁻¹ * UN)| ≤ 2 * ((m : ℝ) + 1) := by
    calc |Um - ((m : ℝ) + 1) * ((N : ℝ)⁻¹ * UN)|
        ≤ |Um| + |((m : ℝ) + 1) * ((N : ℝ)⁻¹ * UN)| := abs_sub _ _
      _ = |Um| + ((m : ℝ) + 1) * |(N : ℝ)⁻¹ * UN| := by
          rw [abs_mul ((m : ℝ) + 1) _, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) + 1)]
      _ ≤ (m : ℝ) + ((m : ℝ) + 1) * 1 := add_le_add hUm_abs
          (mul_le_mul_of_nonneg_left hRN_abs (by positivity))
      _ ≤ 2 * ((m : ℝ) + 1) := by linarith
  have hden : (N : ℝ) ≤ ((N + m : ℕ) : ℝ) + 1 := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  calc β ^ 2 * (|Um - ((m : ℝ) + 1) * ((N : ℝ)⁻¹ * UN)| / (((N + m : ℕ) : ℝ) + 1))
      ≤ β ^ 2 * (2 * ((m : ℝ) + 1) / (N : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg β)
        exact div_le_div₀ (by positivity) hnum hNpos hden
    _ = 2 * β ^ 2 * ((m : ℝ) + 1) / (N : ℝ) := by ring

lemma abs_cov_pertCavityY_sub_pertLimY_le {N : ℕ} (hN : 1 ≤ N) (m : ℕ) (β : ℝ)
    (τ₁ τ₂ : Fin (N + m) → Bool) :
    |cov[fun y ↦ pertCavityY (N + m) β y τ₁,
        fun y ↦ pertCavityY (N + m) β y τ₂; skCouplingMeasure (N + m)] -
      cov[fun y' ↦ pertLimY N β y' (pertExtSpinRestr τ₁),
        fun y' ↦ pertLimY N β y' (pertExtSpinRestr τ₂); skCouplingMeasure N]| ≤
      2 * β ^ 2 * ((m : ℝ) + 1) / (N : ℝ) := by
  have hK : 1 ≤ N + m := le_trans hN (Nat.le_add_right N m)
  rw [cov_pertCavityY hK β τ₁ τ₂, cov_pertLimY hN β _ _]
  set RK : ℝ := siteOverlap Finset.univ (isingSpin ∘ τ₁) (isingSpin ∘ τ₂)
  set RN : ℝ := siteOverlap Finset.univ
    (isingSpin ∘ pertExtSpinRestr τ₁) (isingSpin ∘ pertExtSpinRestr τ₂)
  set Um : ℝ := ∑ j : Fin m,
    isingSpin (τ₁ (Fin.natAdd N j)) * isingSpin (τ₂ (Fin.natAdd N j))
  have hUm_abs : |Um| ≤ (m : ℝ) := by
    calc |Um| ≤ ∑ j : Fin m, |isingSpin (τ₁ (Fin.natAdd N j)) *
          isingSpin (τ₂ (Fin.natAdd N j))| := Finset.abs_sum_le_sum_abs _ _
      _ = (m : ℝ) := by simp [abs_mul, abs_isingSpin]
  have hRK_abs : |RK| ≤ 1 := abs_le.mpr (siteOverlap_ising_mem_Icc τ₁ τ₂)
  have hRN_abs : |RN| ≤ 1 := abs_le.mpr (siteOverlap_ising_mem_Icc _ _)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hKpos : (0 : ℝ) < ((N + m : ℕ) : ℝ) := Nat.cast_pos.mpr hK
  have hK1pos : (0 : ℝ) < ((N + m : ℕ) : ℝ) + 1 := by positivity
  have hRK_eq : RK = (((N + m : ℕ) : ℝ))⁻¹ * ((N : ℝ) * RN + Um) := by
    dsimp only [RK, RN, Um]
    rw [siteOverlap_def, siteOverlap_def, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
    simp only [Function.comp_apply]
    rw [sum_isingSpin_split τ₁ τ₂]
    congr 1
    rw [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
  have hR_diff : |RK - RN| ≤ 2 * (m : ℝ) / (N : ℝ) := by
    have h1 : RK - RN = (Um - (m : ℝ) * RN) / ((N + m : ℕ) : ℝ) := by
      rw [hRK_eq]
      push_cast
      field_simp [hKpos.ne']
      ring
    rw [h1, abs_div, abs_of_pos hKpos]
    have hnum : |Um - (m : ℝ) * RN| ≤ 2 * (m : ℝ) := by
      have hm_abs : |(m : ℝ)| = (m : ℝ) := abs_of_nonneg (Nat.cast_nonneg m)
      calc |Um - (m : ℝ) * RN|
          ≤ |Um| + |(m : ℝ) * RN| := abs_sub _ _
        _ = |Um| + (m : ℝ) * |RN| := by rw [abs_mul (m : ℝ) RN, hm_abs]
        _ ≤ (m : ℝ) + (m : ℝ) * 1 := add_le_add hUm_abs
            (mul_le_mul_of_nonneg_left hRN_abs (Nat.cast_nonneg m))
        _ = 2 * (m : ℝ) := by ring
    have hNK : (N : ℝ) ≤ ((N + m : ℕ) : ℝ) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    exact div_le_div₀ (by positivity) hnum hNpos hNK
  have hid :
      β ^ 2 * ((N + m : ℕ) : ℝ) / (2 * (((N + m : ℕ) : ℝ) + 1)) * RK ^ 2 -
        (β ^ 2 / 2) * RN ^ 2 =
        (β ^ 2 / 2) *
          (-RK ^ 2 / (((N + m : ℕ) : ℝ) + 1) + (RK - RN) * (RK + RN)) := by
    field_simp [hK1pos.ne']
    ring
  rw [hid, abs_mul, abs_of_nonneg (by positivity : 0 ≤ β ^ 2 / 2)]
  have hterm1 : |-RK ^ 2 / (((N + m : ℕ) : ℝ) + 1)| ≤ 1 / (N : ℝ) := by
    rw [abs_div, abs_neg, abs_pow, abs_of_pos hK1pos]
    have hsq1 : |RK| ^ 2 ≤ 1 := by nlinarith [hRK_abs, abs_nonneg RK]
    have hNK1 : (N : ℝ) ≤ ((N + m : ℕ) : ℝ) + 1 := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    exact div_le_div₀ zero_le_one hsq1 hNpos hNK1
  have hterm2 : |(RK - RN) * (RK + RN)| ≤ 4 * (m : ℝ) / (N : ℝ) := by
    rw [abs_mul]
    have hsum : |RK + RN| ≤ 2 := (abs_add_le _ _).trans (by linarith)
    calc |RK - RN| * |RK + RN|
        ≤ (2 * (m : ℝ) / (N : ℝ)) * 2 :=
          mul_le_mul hR_diff hsum (abs_nonneg _) (by positivity)
      _ = 4 * (m : ℝ) / (N : ℝ) := by ring
  have hsum_le :
      |-RK ^ 2 / (((N + m : ℕ) : ℝ) + 1) + (RK - RN) * (RK + RN)| ≤
        4 * ((m : ℝ) + 1) / (N : ℝ) := by
    calc |-RK ^ 2 / (((N + m : ℕ) : ℝ) + 1) + (RK - RN) * (RK + RN)|
        ≤ |-RK ^ 2 / (((N + m : ℕ) : ℝ) + 1)| + |(RK - RN) * (RK + RN)| := abs_add_le _ _
      _ ≤ 1 / (N : ℝ) + 4 * (m : ℝ) / (N : ℝ) := add_le_add hterm1 hterm2
      _ ≤ 4 * ((m : ℝ) + 1) / (N : ℝ) := by
          rw [← add_div, div_le_div_iff_of_pos_right hNpos]
          linarith
  calc (β ^ 2 / 2) * |-RK ^ 2 / (((N + m : ℕ) : ℝ) + 1) + (RK - RN) * (RK + RN)|
      ≤ (β ^ 2 / 2) * (4 * ((m : ℝ) + 1) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 2 * β ^ 2 * ((m : ℝ) + 1) / (N : ℝ) := by ring

end CavityFields

end ProbabilityTheory
