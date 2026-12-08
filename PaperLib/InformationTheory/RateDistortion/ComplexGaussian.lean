module

public import PaperLib.InformationTheory.KullbackLeibler.Tensorization
public import PaperLib.InformationTheory.RateDistortion.Gaussian
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Complex.Euclidean.Space
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Proper Complex Gaussian Rate-Distortion and Distortion-Rate Theorems

This module establishes the coordinate-splitting factorization of diagonal proper complex Gaussian
laws and proves the exact closed-form information rate-distortion and distortion-rate theorems for
arbitrary proper complex Gaussian vectors under squared Euclidean distortion via unitary spectral
diagonalization and reverse water-filling over the Hermitian covariance eigenvalues.

## Main declarations

- `InformationTheory.properComplexGaussianMeasure_diagonal_eq_pi`: diagonal proper complex
  Gaussian laws split into independent real and imaginary Gaussian coordinates with variance
  `lam i / 2`.
- `InformationTheory.infoRateDistortion_properComplexGaussianMeasure`: for any mean `m : ι → ℂ`,
  positive semidefinite Hermitian covariance `C : Matrix ι ι ℂ`, and `Dq > 0`,
  `infoRateDistortion (properComplexGaussianMeasure m C) (fun x y ↦ ∑ i, ‖x i - y i‖ ^ 2) Dq`
  equals `ENNReal.ofReal (gaussianRateDistortion hC.isHermitian.eigenvalues Dq * Real.log 2)`.
- `InformationTheory.infoRateDistortion_properComplexGaussianMeasure_of_neg`: for `Dq < 0`, the
  information rate-distortion function is `⊤`.
- `InformationTheory.infoDistortionRate_properComplexGaussianMeasure`: for any `R ≥ 0` (in nats),
  `infoDistortionRate (properComplexGaussianMeasure m C) (fun x y ↦ ∑ i, ‖x i - y i‖ ^ 2) R`
  equals `gaussianDistortionRate hC.isHermitian.eigenvalues (R / Real.log 2)`.
-/

public section

open scoped BigOperators ComplexOrder ENNReal Matrix NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

noncomputable section

namespace InformationTheory

section ComplexGaussianRD

private lemma complexGaussianRealCovariance_diagonal {ι : Type*} [DecidableEq ι] (lam : ι → ℝ) :
    TauCeti.Probability.complexGaussianRealCovariance (Matrix.diagonal fun i ↦ (lam i : ℂ)) =
      Matrix.diagonal (Sum.elim (fun i ↦ lam i / 2) (fun i ↦ lam i / 2)) := by
  ext (i | i) (j | j)
  · by_cases hij : i = j <;> simp [hij]
  · by_cases hij : i = j <;> simp [hij]
  · by_cases hij : i = j <;> simp [hij]
  · by_cases hij : i = j <;> simp [hij]

/-- **Diagonal proper complex Gaussian coordinate splitting**: under `∀ i, 0 ≤ lam i`, pushing
forward `properComplexGaussianMeasure 0 (Matrix.diagonal fun i ↦ (lam i : ℂ))` along
`TauCeti.complexToRealPi ι` produces the product of centered real Gaussian laws with variance
`lam i / 2` across both real and imaginary coordinates. -/
theorem properComplexGaussianMeasure_diagonal_eq_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
        (Matrix.diagonal fun i ↦ (lam i : ℂ))).map (TauCeti.complexToRealPi ι) =
      Measure.pi (Sum.elim (fun i ↦ gaussianReal 0 (lam i / 2).toNNReal)
        (fun i ↦ gaussianReal 0 (lam i / 2).toNNReal)) := by
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (lam i : ℂ)
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦
    Complex.zero_le_real.mpr (hlam i)
  let S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := TauCeti.Probability.complexGaussianRealCovariance D
  have hS : S.PosSemidef :=
    (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff D).mpr hD
  let P : Measure (EuclideanSpace ℝ (ι ⊕ ι)) := multivariateGaussian 0 S
  have hmap_euc :
      (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) D).map
          (TauCeti.complexToRealEuclidean ι) = P := by
    rw [TauCeti.Probability.map_complexToRealEuclidean_properComplexGaussianMeasure, map_zero]
  let X : (ι ⊕ ι) → EuclideanSpace ℝ (ι ⊕ ι) → ℝ := fun k x ↦ x k
  have hX_meas : ∀ k, AEMeasurable (X k) P := fun k ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable).aemeasurable
  let L_equiv : EuclideanSpace ℝ (ι ⊕ ι) →L[ℝ] (ι ⊕ ι → ℝ) :=
    (EuclideanSpace.equiv (ι ⊕ ι) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hX_gauss : HasGaussianLaw (fun x ↦ (X · x)) P :=
    { isGaussian_map := by change IsGaussian (P.map L_equiv); infer_instance }
  have hcov : ∀ k l : ι ⊕ ι, k ≠ l → cov[X k, X l; P] = 0 := fun k l hkl ↦ by
    rw [covariance_eval_multivariateGaussian hS k l]
    dsimp only [S, D]
    rw [complexGaussianRealCovariance_diagonal, Matrix.diagonal_apply_ne _ hkl]
  have hind : iIndepFun X P := hX_gauss.iIndepFun_of_covariance_eq_zero hcov
  have hpi : P.map (fun x k ↦ X k x) = Measure.pi fun k ↦ P.map (X k) :=
    (iIndepFun_iff_map_fun_eq_pi_map hX_meas).mp hind
  have hmarg : (fun k : ι ⊕ ι ↦ P.map (X k)) =
      Sum.elim (fun i ↦ gaussianReal 0 (lam i / 2).toNNReal)
        (fun i ↦ gaussianReal 0 (lam i / 2).toNNReal) := by
    funext k
    rw [(measurePreserving_eval_multivariateGaussian hS (μ := 0) (i := k)).map_eq]
    dsimp only [S, D]
    rw [complexGaussianRealCovariance_diagonal]
    cases k <;> simp
  have hpi_fn : ⇑(TauCeti.complexToRealPi ι) =
      ⇑(EuclideanSpace.equiv (ι ⊕ ι) ℝ) ∘ ⇑(TauCeti.complexToRealEuclidean ι) := by
    funext z
    ext k
    rcases k with i | i <;>
      simp [TauCeti.complexToRealPi_apply, TauCeti.complexToRealEuclidean_apply]
  have hcomp :
      (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) D).map
          (TauCeti.complexToRealPi ι) = P.map (fun x k ↦ X k x) := by
    rw [hpi_fn, ← Measure.map_map (EuclideanSpace.equiv (ι ⊕ ι) ℝ).continuous.measurable
      (TauCeti.complexToRealEuclidean ι).continuous.measurable, hmap_euc]
    rfl
  rw [hcomp, hpi, hmarg]

private def realPairEquivComplex : (ℝ × ℝ) ≃ᵐ ℂ where
  toEquiv :=
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun z ↦ (z.re, z.im)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  measurable_toFun := Complex.equivRealProdCLM.symm.continuous.measurable
  measurable_invFun := Complex.equivRealProdCLM.continuous.measurable

private def piProdEquiv {ι : Type*} (α β : ι → Type*) :
    (∀ i, α i × β i) ≃ ((∀ i, α i) × (∀ i, β i)) where
  toFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

private def piProdMeasurableEquiv {ι : Type*} (α β : ι → Type*)
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)] :
    (∀ i, α i × β i) ≃ᵐ ((∀ i, α i) × (∀ i, β i)) where
  toEquiv := piProdEquiv α β
  measurable_toFun :=
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  measurable_invFun :=
    measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)

private def prodProdProdCommMeasurableEquiv (X₁ X₂ Y₁ Y₂ : Type*)
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂] :
    ((X₁ × Y₁) × (X₂ × Y₂)) ≃ᵐ ((X₁ × X₂) × (Y₁ × Y₂)) where
  toEquiv := Equiv.prodProdProdComm X₁ Y₁ X₂ Y₂
  measurable_toFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  measurable_invFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

private lemma pi_map_eval_fun.{u, v} {ι : Type u} [Fintype ι] {X Y : ι → Type v}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {g : ∀ i, X i → Y i} (hg : ∀ i, Measurable (g i)) :
    (Measure.pi μ).map (fun f i ↦ g i (f i)) = Measure.pi fun i ↦ (μ i).map (g i) := by
  have hmeas : Measurable (fun (f : ∀ i, X i) (i : ι) ↦ g i (f i)) :=
    measurable_pi_iff.mpr fun i ↦ (hg i).comp (measurable_pi_apply i)
  have _ : IsProbabilityMeasure ((Measure.pi μ).map (fun f i ↦ g i (f i))) := inferInstance
  have _ : ∀ i, IsProbabilityMeasure ((μ i).map (g i)) := fun _ ↦ inferInstance
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun (f : ∀ i, X i) (i : ι) ↦ g i (f i)) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ fun i ↦ g i ⁻¹' s i := rfl
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.map_apply (hg i) (hs i)]

private lemma properComplexGaussianMeasure_diagonal_eq_pi_complex {ι : Type*} [Fintype ι]
    [DecidableEq ι] {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
        (Matrix.diagonal fun i ↦ (lam i : ℂ)) =
      Measure.pi fun i ↦
        ((gaussianReal 0 (lam i / 2).toNNReal).prod
          (gaussianReal 0 (lam i / 2).toNNReal)).map realPairEquivComplex := by
  let ν : ι → Measure ℂ := fun i ↦
    ((gaussianReal 0 (lam i / 2).toNNReal).prod
      (gaussianReal 0 (lam i / 2).toNNReal)).map realPairEquivComplex
  have hν_prob : ∀ i, IsProbabilityMeasure (ν i) := fun _ ↦ inferInstance
  let e : (ι → ℂ) ≃ᵐ (ι ⊕ ι → ℝ) := (TauCeti.complexToRealPi ι).toHomeomorph.toMeasurableEquiv
  have he_coe : (e : (ι → ℂ) → (ι ⊕ ι → ℝ)) = TauCeti.complexToRealPi ι := rfl
  let ν_ri : ι ⊕ ι → Measure ℝ :=
    Sum.elim (fun i ↦ gaussianReal 0 (lam i / 2).toNNReal)
      (fun i ↦ gaussianReal 0 (lam i / 2).toNNReal)
  have hν_ri : ∀ k, IsProbabilityMeasure (ν_ri k) := by
    rintro (i | i) <;> dsimp [ν_ri] <;> infer_instance
  have hmap_ν : (Measure.pi ν).map (TauCeti.complexToRealPi ι) = Measure.pi ν_ri := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply (TauCeti.complexToRealPi ι).continuous.measurable
      (MeasurableSet.univ_pi hs)]
    have hpre : (TauCeti.complexToRealPi ι) ⁻¹' Set.pi Set.univ s =
        Set.pi Set.univ fun i : ι ↦
          realPairEquivComplex.symm ⁻¹' (s (Sum.inl i) ×ˢ s (Sum.inr i)) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, TauCeti.complexToRealPi_apply]
      exact ⟨fun h i ↦ ⟨h (Sum.inl i), h (Sum.inr i)⟩, fun h k ↦ by
        rcases k with i | i
        · exact (h i).1
        · exact (h i).2⟩
    rw [hpre, Measure.pi_pi]
    have hterm : ∀ i : ι,
        ν i (realPairEquivComplex.symm ⁻¹' (s (Sum.inl i) ×ˢ s (Sum.inr i))) =
          gaussianReal 0 (lam i / 2).toNNReal (s (Sum.inl i)) *
            gaussianReal 0 (lam i / 2).toNNReal (s (Sum.inr i)) := fun i ↦ by
      dsimp only [ν]
      rw [Measure.map_apply realPairEquivComplex.measurable
        ((hs (Sum.inl i)).prod (hs (Sum.inr i)) |>.preimage realPairEquivComplex.symm.measurable),
        show realPairEquivComplex ⁻¹' (realPairEquivComplex.symm ⁻¹'
          (s (Sum.inl i) ×ˢ s (Sum.inr i))) = s (Sum.inl i) ×ˢ s (Sum.inr i) by
          ext p; simp,
        Measure.prod_prod]
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib, Fintype.prod_sum_type]
    rfl
  have hmap_eq :
      (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
          (Matrix.diagonal fun i ↦ (lam i : ℂ))).map e = (Measure.pi ν).map e := by
    rw [he_coe, properComplexGaussianMeasure_diagonal_eq_pi hlam, hmap_ν]
  have h1 := congrArg (Measure.map e.symm) hmap_eq
  rw [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h1
  exact h1

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma mutualInfo_map_measurableEquiv {X₁ X₂ Y₁ Y₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (ρ : Measure (X₁ × X₂)) [IsProbabilityMeasure ρ] (e₁ : X₁ ≃ᵐ Y₁) (e₂ : X₂ ≃ᵐ Y₂) :
    mutualInfo (ρ.map (e₁.prodCongr e₂)) = mutualInfo ρ := by
  have hfst : (ρ.map (e₁.prodCongr e₂)).fst = ρ.fst.map e₁ := by
    rw [Measure.fst, Measure.map_map measurable_fst (e₁.prodCongr e₂).measurable]
    change ρ.map (e₁ ∘ Prod.fst) = _
    rw [← Measure.map_map e₁.measurable measurable_fst, Measure.fst]
  have hsnd : (ρ.map (e₁.prodCongr e₂)).snd = ρ.snd.map e₂ := by
    rw [Measure.snd, Measure.map_map measurable_snd (e₁.prodCongr e₂).measurable]
    change ρ.map (e₂ ∘ Prod.snd) = _
    rw [← Measure.map_map e₂.measurable measurable_snd, Measure.snd]
  rw [mutualInfo_def, mutualInfo_def, hfst, hsnd,
    Measure.map_prod_map _ _ e₁.measurable e₂.measurable]
  exact klDiv_map_measurableEquiv ρ (ρ.fst.prod ρ.snd) (e₁.prodCongr e₂)

private lemma prod_prod_eq_map_prodProdProdComm (X₁ X₂ Y₁ Y₂ : Type*)
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (P₁ : Measure X₁) (P₂ : Measure X₂) (Q₁ : Measure Y₁) (Q₂ : Measure Y₂)
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] :
    (P₁.prod P₂).prod (Q₁.prod Q₂) =
      ((P₁.prod Q₁).prod (P₂.prod Q₂)).map (prodProdProdCommMeasurableEquiv X₁ X₂ Y₁ Y₂) := by
  let σ := prodProdProdCommMeasurableEquiv X₁ X₂ Y₁ Y₂
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have hlhs :
      ∫⁻ p, f p ∂((P₁.prod P₂).prod (Q₁.prod Q₂)) =
        ∫⁻ x₁, ∫⁻ x₂, ∫⁻ y₁, ∫⁻ y₂, f ((x₁, x₂), (y₁, y₂)) ∂Q₂ ∂Q₁ ∂P₂ ∂P₁ := by
    rw [lintegral_prod _ hf.aemeasurable]
    have hF₁ : Measurable fun x : X₁ × X₂ ↦ ∫⁻ y, f (x, y) ∂(Q₁.prod Q₂) :=
      hf.lintegral_prod_right'
    rw [lintegral_prod _ hF₁.aemeasurable]
    refine lintegral_congr fun x₁ ↦ lintegral_congr fun x₂ ↦ ?_
    exact lintegral_prod _ (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hrhs :
      ∫⁻ p, f p ∂(((P₁.prod Q₁).prod (P₂.prod Q₂)).map σ) =
        ∫⁻ x₁, ∫⁻ y₁, ∫⁻ x₂, ∫⁻ y₂, f ((x₁, x₂), (y₁, y₂)) ∂Q₂ ∂P₂ ∂Q₁ ∂P₁ := by
    rw [lintegral_map hf σ.measurable]
    have hfσ : Measurable (f ∘ σ) := hf.comp σ.measurable
    change ∫⁻ a, (f ∘ σ) a ∂((P₁.prod Q₁).prod (P₂.prod Q₂)) = _
    rw [lintegral_prod _ hfσ.aemeasurable]
    have hG₁ : Measurable fun a : X₁ × Y₁ ↦ ∫⁻ b : X₂ × Y₂, (f ∘ σ) (a, b) ∂(P₂.prod Q₂) :=
      hfσ.lintegral_prod_right'
    rw [lintegral_prod _ hG₁.aemeasurable]
    refine lintegral_congr fun x₁ ↦ lintegral_congr fun y₁ ↦ ?_
    exact lintegral_prod _
      (hfσ.comp (measurable_const.prodMk measurable_id)).aemeasurable
  rw [hlhs, hrhs]
  refine lintegral_congr fun x₁ ↦ ?_
  have hswap : Measurable fun p : X₂ × Y₁ ↦ ∫⁻ y₂, f ((x₁, p.1), (p.2, y₂)) ∂Q₂ := by
    have hg : Measurable fun p : (X₂ × Y₁) × Y₂ ↦ f ((x₁, p.1.1), (p.1.2, p.2)) :=
      hf.comp ((measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact hg.lintegral_prod_right'
  exact lintegral_lintegral_swap hswap.aemeasurable

private lemma coupling_transport_measurableEquiv {X₁ X₂ Y₁ Y₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (P : Measure X₁) (e₁ : X₁ ≃ᵐ Y₁) (e₂ : X₂ ≃ᵐ Y₂)
    {d₁ : X₁ → X₂ → ℝ} {d₂ : Y₁ → Y₂ → ℝ}
    (hd₂ : Measurable (Function.uncurry d₂))
    (hd : ∀ x₁ x₂, d₂ (e₁ x₁) (e₂ x₂) = d₁ x₁ x₂)
    (ρ : Measure (X₁ × X₂)) [IsProbabilityMeasure ρ] (hfst : ρ.fst = P)
    (hint : Integrable (fun z ↦ d₁ z.1 z.2) ρ) :
    let σ := ρ.map (e₁.prodCongr e₂)
    IsProbabilityMeasure σ ∧ σ.fst = P.map e₁ ∧ Integrable (fun z ↦ d₂ z.1 z.2) σ ∧
      (∫ z, d₂ z.1 z.2 ∂σ) = (∫ z, d₁ z.1 z.2 ∂ρ) ∧ mutualInfo σ = mutualInfo ρ := by
  dsimp only
  let σ := ρ.map (e₁.prodCongr e₂)
  have hσ_fst : σ.fst = P.map e₁ := by
    rw [Measure.fst, Measure.map_map measurable_fst (e₁.prodCongr e₂).measurable]
    change ρ.map (e₁ ∘ Prod.fst) = _
    rw [← Measure.map_map e₁.measurable measurable_fst, ← Measure.fst, hfst]
  have hd_comp : (fun z : Y₁ × Y₂ ↦ d₂ z.1 z.2) ∘ ⇑(e₁.prodCongr e₂) =
      fun z : X₁ × X₂ ↦ d₁ z.1 z.2 := by
    ext ⟨x₁, x₂⟩
    exact hd x₁ x₂
  have hd₂' : Measurable fun z : Y₁ × Y₂ ↦ d₂ z.1 z.2 := hd₂
  have hint' : Integrable (fun z ↦ d₂ z.1 z.2) σ := by
    rw [integrable_map_measure hd₂'.aestronglyMeasurable
      (e₁.prodCongr e₂).measurable.aemeasurable, hd_comp]
    exact hint
  have hdist' : (∫ z, d₂ z.1 z.2 ∂σ) = (∫ z, d₁ z.1 z.2 ∂ρ) := by
    rw [integral_map (e₁.prodCongr e₂).measurable.aemeasurable hd₂'.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun ⟨x₁, x₂⟩ ↦ hd x₁ x₂)
  exact ⟨inferInstance, hσ_fst, hint', hdist', mutualInfo_map_measurableEquiv ρ e₁ e₂⟩

private lemma infoRateDistortion_map_measurableEquiv {X₁ X₂ Y₁ Y₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (P : Measure X₁) (e₁ : X₁ ≃ᵐ Y₁) (e₂ : X₂ ≃ᵐ Y₂)
    {d₁ : X₁ → X₂ → ℝ} {d₂ : Y₁ → Y₂ → ℝ}
    (hd₁ : Measurable (Function.uncurry d₁)) (hd₂ : Measurable (Function.uncurry d₂))
    (hd : ∀ x₁ x₂, d₂ (e₁ x₁) (e₂ x₂) = d₁ x₁ x₂) (D : ℝ) :
    infoRateDistortion (P.map e₁) d₂ D = infoRateDistortion P d₁ D := by
  have hsymm : ∀ y₁ y₂, d₁ (e₁.symm y₁) (e₂.symm y₂) = d₂ y₁ y₂ := fun y₁ y₂ ↦
    (hd (e₁.symm y₁) (e₂.symm y₂)).symm.trans (by simp)
  rw [infoRateDistortion_def, infoRateDistortion_def]
  congr 1; ext r; constructor
  · rintro ⟨σ, hσ, hfst, hint, hle, rfl⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ :=
      coupling_transport_measurableEquiv (P.map e₁) e₁.symm e₂.symm hd₁ hsymm σ hfst hint
    rw [MeasurableEquiv.map_symm_map] at h2
    exact ⟨_, h1, h2, h3, h4.trans_le hle, h5.symm⟩
  · rintro ⟨ρ, hρ, hfst, hint, hle, rfl⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ :=
      coupling_transport_measurableEquiv P e₁ e₂ hd₂ hd ρ hfst hint
    exact ⟨_, h1, h2, h3, h4.trans_le hle, h5.symm⟩

private lemma infoDistortionRate_map_measurableEquiv {X₁ X₂ Y₁ Y₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (P : Measure X₁) (e₁ : X₁ ≃ᵐ Y₁) (e₂ : X₂ ≃ᵐ Y₂)
    {d₁ : X₁ → X₂ → ℝ} {d₂ : Y₁ → Y₂ → ℝ}
    (hd₁ : Measurable (Function.uncurry d₁)) (hd₂ : Measurable (Function.uncurry d₂))
    (hd : ∀ x₁ x₂, d₂ (e₁ x₁) (e₂ x₂) = d₁ x₁ x₂) (R : ℝ) :
    infoDistortionRate (P.map e₁) d₂ R = infoDistortionRate P d₁ R := by
  have hsymm : ∀ y₁ y₂, d₁ (e₁.symm y₁) (e₂.symm y₂) = d₂ y₁ y₂ := fun y₁ y₂ ↦
    (hd (e₁.symm y₁) (e₂.symm y₂)).symm.trans (by simp)
  rw [infoDistortionRate_def, infoDistortionRate_def]
  congr 1; ext D; constructor
  · rintro ⟨σ, hσ, hfst, hint, hmi, rfl⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ :=
      coupling_transport_measurableEquiv (P.map e₁) e₁.symm e₂.symm hd₁ hsymm σ hfst hint
    rw [MeasurableEquiv.map_symm_map] at h2
    exact ⟨_, h1, h2, h3, h5 ▸ hmi, h4.symm⟩
  · rintro ⟨ρ, hρ, hfst, hint, hmi, rfl⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ :=
      coupling_transport_measurableEquiv P e₁ e₂ hd₂ hd ρ hfst hint
    exact ⟨_, h1, h2, h3, h5 ▸ hmi, h4.symm⟩

private lemma measurable_sum_norm_sq {ι : Type*} [Fintype ι] :
    Measurable (Function.uncurry fun x y : ι → ℂ ↦ ∑ i : ι, ‖x i - y i‖ ^ 2) :=
  Finset.measurable_sum Finset.univ fun i _ ↦
    ((((measurable_pi_apply i).comp measurable_fst).sub
      ((measurable_pi_apply i).comp measurable_snd)).norm.pow_const 2)

private lemma sum_norm_sq_eq_re_dotProduct {ι : Type*} [Fintype ι] (w : ι → ℂ) :
    (∑ i : ι, ‖w i‖ ^ 2) = (star w ⬝ᵥ w).re := by
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma sum_norm_sq_mulVec_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℂ} (hV : Vᴴ * V = 1) (w : ι → ℂ) :
    (∑ i : ι, ‖(V *ᵥ w) i‖ ^ 2) = ∑ i : ι, ‖w i‖ ^ 2 := by
  rw [sum_norm_sq_eq_re_dotProduct, sum_norm_sq_eq_re_dotProduct]
  congr 1
  calc
    star (V *ᵥ w) ⬝ᵥ (V *ᵥ w)
        = (star w ᵥ* Vᴴ) ⬝ᵥ (V *ᵥ w) := by rw [Matrix.star_mulVec]
    _ = star w ⬝ᵥ (Vᴴ *ᵥ (V *ᵥ w)) := (Matrix.dotProduct_mulVec (star w) Vᴴ (V *ᵥ w)).symm
    _ = star w ⬝ᵥ w := by rw [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]

private lemma spectral_unitary_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℂ) {C : Matrix ι ι ℂ} (hC : C.PosSemidef) :
    ∃ e : (ι → ℂ) ≃ᵐ (ι → ℂ),
      (∀ x y : ι → ℂ, (∑ i, ‖e x i - e y i‖ ^ 2) = ∑ i, ‖x i - y i‖ ^ 2) ∧
      (TauCeti.Probability.properComplexGaussianMeasure m C).map e =
        TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
          (Matrix.diagonal fun i ↦ (hC.isHermitian.eigenvalues i : ℂ)) := by
  let U := hC.isHermitian.eigenvectorUnitary
  let V : Matrix ι ι ℂ := star (U : Matrix ι ι ℂ)
  have hV_conj : Vᴴ = (U : Matrix ι ι ℂ) := star_star (U : Matrix ι ι ℂ)
  have hVhV : Vᴴ * V = 1 := by
    rw [hV_conj]
    exact Unitary.coe_mul_star_self U
  have hVVh : V * Vᴴ = 1 := by
    rw [hV_conj]
    exact Unitary.coe_star_mul_self U
  have hVCV : V * C * Vᴴ = Matrix.diagonal fun i ↦ (hC.isHermitian.eigenvalues i : ℂ) := by
    have hdiag := hC.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Unitary.conjStarAlgAut_star_apply, Unitary.coe_star, hV_conj, V, Function.comp_def]
      using hdiag
  let e : (ι → ℂ) ≃ᵐ (ι → ℂ) :=
    { toFun := fun z ↦ V *ᵥ z - V *ᵥ m
      invFun := fun w ↦ Vᴴ *ᵥ w + m
      left_inv := fun z ↦ by
        dsimp only
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          hVhV, Matrix.one_mulVec, Matrix.one_mulVec, sub_add_cancel]
      right_inv := fun w ↦ by
        dsimp only
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hVVh, Matrix.one_mulVec,
          add_sub_cancel_right]
      measurable_toFun :=
        ((LinearMap.continuous_of_finiteDimensional V.mulVecLin).measurable).sub measurable_const
      measurable_invFun :=
        ((LinearMap.continuous_of_finiteDimensional Vᴴ.mulVecLin).measurable).add measurable_const }
  refine ⟨e, fun x y ↦ ?_, ?_⟩
  · have hdiff : e x - e y = V *ᵥ (x - y) := by
      change (V *ᵥ x - V *ᵥ m) - (V *ᵥ y - V *ᵥ m) = V *ᵥ (x - y)
      ext i
      simp [Matrix.mulVec_sub]
    have hnorm : (∑ i, ‖e x i - e y i‖ ^ 2) = ∑ i, ‖(e x - e y) i‖ ^ 2 := rfl
    rw [hnorm, hdiff, sum_norm_sq_mulVec_unitary hVhV]
    rfl
  · have he_fn : (e : (ι → ℂ) → (ι → ℂ)) = fun z ↦ V *ᵥ z + (-V *ᵥ m) := by
      change (fun z ↦ V *ᵥ z - V *ᵥ m) = fun z ↦ V *ᵥ z + (-V *ᵥ m)
      ext z i
      simp [sub_eq_add_neg, Matrix.neg_mulVec]
    rw [he_fn, TauCeti.Probability.map_affine_properComplexGaussianMeasure m hC V (-V *ᵥ m),
      Matrix.neg_mulVec, add_neg_cancel, hVCV]

private lemma integral_sum_norm_sq_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    ∫ z : ι → ℂ, ∑ i : ι, ‖z i‖ ^ 2
        ∂TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
          (Matrix.diagonal fun i ↦ (lam i : ℂ)) =
      ∑ i : ι, lam i := by
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (lam i : ℂ)
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ Complex.zero_le_real.mpr (hlam i)
  have hint : ∀ i : ι, Integrable (fun z : ι → ℂ ↦ ‖z i‖ ^ 2)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) D) := fun i ↦ by
    simpa only [Pi.zero_apply, sub_zero] using
      TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0 D i
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hval :=
    TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure 0 hD i
  simpa [D] using hval

private lemma max_zero_log_add_amgm {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hb : 0 < b) :
    max 0 (Real.log (L / (a + b))) ≤
      max 0 (2⁻¹ * Real.log ((L / 2) / a)) + max 0 (2⁻¹ * Real.log ((L / 2) / b)) := by
  have h4ab : 4 * a * b ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hdiv : L ^ 2 / (a + b) ^ 2 ≤ L ^ 2 / (4 * a * b) :=
    div_le_div_of_nonneg_left (sq_nonneg L) (by positivity) h4ab
  have hlog_sum :
      Real.log (L / (a + b)) ≤
        2⁻¹ * Real.log ((L / 2) / a) + 2⁻¹ * Real.log ((L / 2) / b) := by
    have hlhs : Real.log (L / (a + b)) = 2⁻¹ * Real.log (L ^ 2 / (a + b) ^ 2) := by
      rw [← div_pow, Real.log_pow, Nat.cast_ofNat]; ring
    have hrhs :
        2⁻¹ * Real.log ((L / 2) / a) + 2⁻¹ * Real.log ((L / 2) / b) =
          2⁻¹ * Real.log (L ^ 2 / (4 * a * b)) := by
      rw [← mul_add, ← Real.log_mul (by positivity) (by positivity)]
      congr 2
      field_simp [ha.ne', hb.ne']
      ring
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hdiv) (by positivity)
  refine max_le (add_nonneg (le_max_left _ _) (le_max_left _ _)) ?_
  exact hlog_sum.trans (add_le_add (le_max_right _ _) (le_max_right _ _))

private lemma kkt_waterfill_bound {L γ d : ℝ} (hL : 0 < L) (hγ : 0 < γ) (hd : 0 < d) :
    max 0 (Real.log (L / γ)) - max 0 (Real.log (L / d)) ≤ (d - min γ L) / γ := by
  by_cases hLγ : L ≤ γ <;> by_cases hLd : L ≤ d
  · have h1 : Real.log (L / γ) ≤ 0 := Real.log_nonpos (div_pos hL hγ).le ((div_le_one hγ).mpr hLγ)
    have h2 : Real.log (L / d) ≤ 0 := Real.log_nonpos (div_pos hL hd).le ((div_le_one hd).mpr hLd)
    rw [max_eq_left h1, max_eq_left h2, sub_zero, min_eq_right hLγ]
    exact div_nonneg (sub_nonneg.mpr hLd) hγ.le
  · push Not at hLd
    have h1 : Real.log (L / γ) ≤ 0 := Real.log_nonpos (div_pos hL hγ).le ((div_le_one hγ).mpr hLγ)
    have h2 : 0 ≤ Real.log (L / d) := Real.log_nonneg ((one_le_div hd).mpr hLd.le)
    rw [max_eq_left h1, max_eq_right h2, zero_sub, ← Real.log_inv, inv_div, min_eq_right hLγ]
    have hlog : Real.log (d / L) ≤ d / L - 1 := Real.log_le_sub_one_of_pos (div_pos hd hL)
    have hsub : d / L - 1 = (d - L) / L := by field_simp [hL.ne']
    rw [hsub] at hlog
    have hneg : d - L ≤ 0 := sub_nonpos.mpr hLd.le
    have hcomp : (d - L) / L ≤ (d - L) / γ := by
      rw [div_le_div_iff₀ hL hγ]
      nlinarith
    exact hlog.trans hcomp
  · push Not at hLγ
    have h1 : 0 ≤ Real.log (L / γ) := Real.log_nonneg ((one_le_div hγ).mpr hLγ.le)
    have h2 : Real.log (L / d) ≤ 0 := Real.log_nonpos (div_pos hL hd).le ((div_le_one hd).mpr hLd)
    rw [max_eq_right h1, max_eq_left h2, sub_zero, min_eq_left hLγ.le]
    have hlog : Real.log (L / γ) ≤ L / γ - 1 := Real.log_le_sub_one_of_pos (div_pos hL hγ)
    have hsub : L / γ - 1 = (L - γ) / γ := by field_simp [hγ.ne']
    rw [hsub] at hlog
    exact hlog.trans (div_le_div_of_nonneg_right (by linarith) hγ.le)
  · push Not at hLγ hLd
    have h1 : 0 ≤ Real.log (L / γ) := Real.log_nonneg ((one_le_div hγ).mpr hLγ.le)
    have h2 : 0 ≤ Real.log (L / d) := Real.log_nonneg ((one_le_div hd).mpr hLd.le)
    rw [max_eq_right h1, max_eq_right h2, min_eq_left hLγ.le]
    have hdiff : Real.log (L / γ) - Real.log (L / d) = Real.log (d / γ) := by
      rw [← Real.log_div (div_pos hL hγ).ne' (div_pos hL hd).ne']
      congr 1
      field_simp [hL.ne', hγ.ne', hd.ne']
    rw [hdiff]
    have hlog : Real.log (d / γ) ≤ d / γ - 1 := Real.log_le_sub_one_of_pos (div_pos hd hγ)
    have hsub : d / γ - 1 = (d - γ) / γ := by field_simp [hγ.ne']
    exact hlog.trans_eq hsub

private lemma gaussianRateDistortion_eq_sum_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) {Dq : ℝ} (hDq0 : 0 < Dq) (hDq : Dq < ∑ i, lam i) :
    gaussianRateDistortion lam Dq * Real.log 2 =
      ∑ i : ι, max 0 (Real.log (lam i / reverseWaterfillLevel lam Dq)) := by
  have hγ : 0 < reverseWaterfillLevel lam Dq := reverseWaterfillLevel_pos hlam hDq0 hDq
  rw [gaussianRateDistortion_def, reverseWaterfillRate_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [max_mul_of_nonneg (0 : ℝ) _ (Real.log_pos one_lt_two).le, zero_mul, Real.logb,
    div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']

private lemma exists_coupling_gaussianReal_le {v : ℝ≥0} (hv : v ≠ 0) {d : ℝ} (hd : 0 < d)
    {η : ℝ} (hη : 0 < η) :
    ∃ σ : Measure (ℝ × ℝ), IsProbabilityMeasure σ ∧ σ.fst = gaussianReal 0 v ∧
      Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) σ ∧
      (∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂σ) ≤ d ∧
      mutualInfo σ ≤ ENNReal.ofReal (max 0 (2⁻¹ * Real.log ((v : ℝ) / d))) + ENNReal.ofReal η := by
  have hlt : infoRateDistortion (gaussianReal 0 v) (fun x y : ℝ ↦ (x - y) ^ 2) d <
      ENNReal.ofReal (max 0 (2⁻¹ * Real.log ((v : ℝ) / d))) + ENNReal.ofReal η := by
    rw [infoRateDistortion_gaussianReal hv hd]
    exact ENNReal.lt_add_right ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr hη).ne'
  rw [infoRateDistortion_def] at hlt
  obtain ⟨r, ⟨σ, hσ, hfst, hint, hle, rfl⟩, hr_lt⟩ := sInf_lt_iff.mp hlt
  exact ⟨σ, hσ, hfst, hint, hle, hr_lt.le⟩

private lemma sum_subtype_pos_eq {ι : Type*} [Fintype ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    (∑ i : { i : ι // 0 < lam i }, f (lam i.1)) = ∑ i : ι, f (lam i) := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun i ↦ 0 < lam i)
    (fun i ↦ by simp) (fun i ↦ f (lam i)), Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rfl
  · have h0 : lam i = 0 := le_antisymm (not_lt.mp hi) (hlam i)
    rw [h0, hf0]

private lemma infoRateDistortion_diagonal_achievability {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) {Dq : ℝ} (hDq : 0 < Dq) (hDq_lt : Dq < ∑ i, lam i) :
    infoRateDistortion
        (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
          (Matrix.diagonal fun i ↦ (lam i : ℂ)))
        (fun x y : ι → ℂ ↦ ∑ i : ι, ‖x i - y i‖ ^ 2) Dq ≤
      ENNReal.ofReal (gaussianRateDistortion lam Dq * Real.log 2) := by
  classical
  let ιPos := { i : ι // 0 < lam i }
  have hιPos : Nonempty ιPos := by
    by_contra hempty
    have hzero : ∀ i, lam i = 0 := fun i ↦
      le_antisymm (not_lt.mp fun hlt ↦ hempty ⟨⟨i, hlt⟩⟩) (hlam i)
    simp [hzero] at hDq_lt
    linarith
  let lamPos : ιPos → ℝ := fun i ↦ lam i.1
  have hlamPos : ∀ i : ιPos, 0 < lamPos i := fun i ↦ i.2
  have hsum_pos : (∑ i : ιPos, lamPos i) = ∑ i : ι, lam i :=
    sum_subtype_pos_eq hlam id rfl
  have hDq_pos_lt : Dq < ∑ i : ιPos, lamPos i := hsum_pos ▸ hDq_lt
  have hγ_eq : reverseWaterfillLevel lam Dq = reverseWaterfillLevel lamPos Dq :=
    (reverseWaterfillLevel_subtype_pos hlam Dq).symm
  let γ : ℝ := reverseWaterfillLevel lam Dq
  have hγ_pos : 0 < γ := by
    dsimp only [γ]
    rw [hγ_eq]
    exact reverseWaterfillLevel_pos hlamPos hDq hDq_pos_lt
  have hdist_eq : reverseWaterfillDist lam γ = Dq := by
    dsimp only [γ]
    rw [← reverseWaterfillDist_subtype_pos hlam hγ_pos.le]
    change reverseWaterfillDist lamPos (reverseWaterfillLevel lam Dq) = Dq
    rw [hγ_eq]
    exact reverseWaterfillDist_reverseWaterfillLevel hlamPos hDq.le hDq_pos_lt
  have hrate_eq : gaussianRateDistortion lam Dq * Real.log 2 =
      ∑ i : ι, max 0 (Real.log (lam i / γ)) := by
    rw [← gaussianRateDistortion_subtype_pos hlam Dq, gaussianRateDistortion_eq_sum_pos hlamPos hDq
      hDq_pos_lt]
    dsimp only [γ, lamPos]
    rw [hγ_eq]
    exact sum_subtype_pos_eq hlam (fun x ↦ max 0 (Real.log (x / reverseWaterfillLevel lamPos Dq)))
      (by simp)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let ε' : ℝ≥0∞ := min (ε : ℝ≥0∞) 1
  have hε'_pos : 0 < ε' := lt_min (ENNReal.coe_pos.mpr hε) zero_lt_one
  have hε'_top : ε' ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  suffices hbound : infoRateDistortion
      (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
        (Matrix.diagonal fun i ↦ (lam i : ℂ)))
      (fun x y : ι → ℂ ↦ ∑ i : ι, ‖x i - y i‖ ^ 2) Dq ≤
    ENNReal.ofReal (gaussianRateDistortion lam Dq * Real.log 2) + ε' from
    hbound.trans (add_le_add le_rfl (min_le_left _ _))
  let δ : ℝ := ε'.toReal
  have hδ_pos : 0 < δ := ENNReal.toReal_pos hε'_pos.ne' hε'_top
  have hε'_eq : ENNReal.ofReal δ = ε' := ENNReal.ofReal_toReal hε'_top
  let N : ℝ := 2 * (Fintype.card ι : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  let η : ℝ := δ / N
  have hη_pos : 0 < η := div_pos hδ_pos hN_pos
  have hν_eq := properComplexGaussianMeasure_diagonal_eq_pi_complex hlam
  let ν : ι → Measure ℂ := fun i ↦
    ((gaussianReal 0 (lam i / 2).toNNReal).prod
      (gaussianReal 0 (lam i / 2).toNNReal)).map realPairEquivComplex
  have hν_prob : ∀ i, IsProbabilityMeasure (ν i) := fun _ ↦ inferInstance
  let ψ := prodProdProdCommMeasurableEquiv ℝ ℝ ℝ ℝ
  let eℂ : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ ℂ × ℂ :=
    ψ.trans (realPairEquivComplex.prodCongr realPairEquivComplex)
  have hcoord : ∀ i : ι, ∃ ρ_i : Measure (ℂ × ℂ),
      IsProbabilityMeasure ρ_i ∧ ρ_i.fst = ν i ∧
      Integrable (fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖ ^ 2) ρ_i ∧
      (∫ p : ℂ × ℂ, ‖p.1 - p.2‖ ^ 2 ∂ρ_i) ≤ min γ (lam i) ∧
      mutualInfo ρ_i ≤ ENNReal.ofReal (max 0 (Real.log (lam i / γ))) + 2 * ENNReal.ofReal η := by
    intro i
    by_cases hi : γ < lam i
    · have hli_pos : 0 < lam i := lt_trans hγ_pos hi
      let v : ℝ≥0 := (lam i / 2).toNNReal
      have hv_ne : v ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
      have hv_coe : (v : ℝ) = lam i / 2 := Real.coe_toNNReal _ (by positivity)
      obtain ⟨σ, hσ, hσ_fst, hσ_int, hσ_dist, hσ_mi⟩ :=
        exists_coupling_gaussianReal_le hv_ne (div_pos hγ_pos zero_lt_two) hη_pos
      let ρ_i : Measure (ℂ × ℂ) := (σ.prod σ).map eℂ
      have hρi_prob : IsProbabilityMeasure ρ_i := inferInstance
      have hρi_fst : ρ_i.fst = ν i := by
        rw [Measure.fst, Measure.map_map measurable_fst eℂ.measurable]
        have hcomp : Prod.fst ∘ ⇑eℂ = ⇑realPairEquivComplex ∘ Prod.map Prod.fst Prod.fst := rfl
        rw [hcomp, ← Measure.map_map realPairEquivComplex.measurable
          (measurable_fst.prodMap measurable_fst), ← Measure.map_prod_map σ σ
          measurable_fst measurable_fst]
        change ((σ.fst).prod (σ.fst)).map realPairEquivComplex = ν i
        rw [hσ_fst]
      have hint_e : (fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖ ^ 2) ∘ ⇑eℂ =
          fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ (q.1.1 - q.1.2) ^ 2 + (q.2.1 - q.2.2) ^ 2 := by
        ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩
        rw [Function.comp_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        change (x₁ - y₁) * (x₁ - y₁) + (x₂ - y₂) * (x₂ - y₂) = _
        ring
      have hmeas_norm : Measurable (fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖ ^ 2) :=
        (measurable_fst.sub measurable_snd).norm.pow_const 2
      have hint1 : Integrable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ (q.1.1 - q.1.2) ^ 2) (σ.prod σ) := by
        change Integrable ((fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) ∘ Prod.fst) (σ.prod σ)
        rw [← integrable_map_measure (by fun_prop) measurable_fst.aemeasurable]
        simpa using hσ_int
      have hint2 : Integrable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ (q.2.1 - q.2.2) ^ 2) (σ.prod σ) := by
        change Integrable ((fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) ∘ Prod.snd) (σ.prod σ)
        rw [← integrable_map_measure (by fun_prop) measurable_snd.aemeasurable]
        simpa using hσ_int
      have hρi_int : Integrable (fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖ ^ 2) ρ_i := by
        rw [integrable_map_measure hmeas_norm.aestronglyMeasurable eℂ.measurable.aemeasurable,
          hint_e]
        exact hint1.add hint2
      have hρi_dist : (∫ p : ℂ × ℂ, ‖p.1 - p.2‖ ^ 2 ∂ρ_i) ≤ min γ (lam i) := by
        rw [integral_map eℂ.measurable.aemeasurable hmeas_norm.aestronglyMeasurable]
        change (∫ q : (ℝ × ℝ) × (ℝ × ℝ), ((fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖ ^ 2) ∘ ⇑eℂ) q
          ∂(σ.prod σ)) ≤ min γ (lam i)
        rw [hint_e, integral_add hint1 hint2]
        have hi1 : ∫ q : (ℝ × ℝ) × (ℝ × ℝ), (q.1.1 - q.1.2) ^ 2 ∂(σ.prod σ) =
            ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂σ := by
          rw [integral_prod _ hint1]
          have heq : (fun x : ℝ × ℝ ↦ ∫ y : ℝ × ℝ, (x.1 - x.2) ^ 2 ∂σ) =
              fun x ↦ (x.1 - x.2) ^ 2 := by
            ext x; simp [integral_const, probReal_univ]
          rw [heq]
        have hi2 : ∫ q : (ℝ × ℝ) × (ℝ × ℝ), (q.2.1 - q.2.2) ^ 2 ∂(σ.prod σ) =
            ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂σ := by
          rw [integral_prod_symm _ hint2]
          have heq : (fun y : ℝ × ℝ ↦ ∫ x : ℝ × ℝ, (y.1 - y.2) ^ 2 ∂σ) =
              fun y ↦ (y.1 - y.2) ^ 2 := by
            ext y; simp [integral_const, probReal_univ]
          rw [heq]
        rw [hi1, hi2, min_eq_left hi.le]
        linarith
      have hρi_mi : mutualInfo ρ_i ≤
          ENNReal.ofReal (max 0 (Real.log (lam i / γ))) + 2 * ENNReal.ofReal η := by
        let τ : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := (σ.prod σ).map ψ
        have hτ_fst : τ.fst = σ.fst.prod σ.fst := by
          rw [Measure.fst, Measure.map_map measurable_fst ψ.measurable,
            show Prod.fst ∘ ⇑ψ = Prod.map Prod.fst Prod.fst from rfl,
            ← Measure.map_prod_map σ σ measurable_fst measurable_fst]
          rfl
        have hτ_snd : τ.snd = σ.snd.prod σ.snd := by
          rw [Measure.snd, Measure.map_map measurable_snd ψ.measurable,
            show Prod.snd ∘ ⇑ψ = Prod.map Prod.snd Prod.snd from rfl,
            ← Measure.map_prod_map σ σ measurable_snd measurable_snd]
          rfl
        have hmi_τ : mutualInfo τ = mutualInfo σ + mutualInfo σ := by
          rw [mutualInfo_def, hτ_fst, hτ_snd,
            prod_prod_eq_map_prodProdProdComm ℝ ℝ ℝ ℝ σ.fst σ.fst σ.snd σ.snd,
            klDiv_map_measurableEquiv _ _ ψ, TauCeti.klDiv_prod_prod, ← mutualInfo_def]
        have hmi_eq : mutualInfo ρ_i = mutualInfo σ + mutualInfo σ := by
          have hρ_eq : ρ_i = τ.map (realPairEquivComplex.prodCongr realPairEquivComplex) := by
            dsimp only [ρ_i, τ, eℂ]
            rw [Measure.map_map (realPairEquivComplex.prodCongr realPairEquivComplex).measurable
              ψ.measurable]
            rfl
          rw [hρ_eq, mutualInfo_map_measurableEquiv τ realPairEquivComplex realPairEquivComplex,
            hmi_τ]
        have hlog_eq : 2⁻¹ * Real.log ((v : ℝ) / (γ / 2)) + 2⁻¹ * Real.log ((v : ℝ) / (γ / 2)) =
            Real.log (lam i / γ) := by
          rw [hv_coe, show (lam i / 2) / (γ / 2) = lam i / γ by field_simp [hγ_pos.ne']]
          ring
        have hpos_log : 0 ≤ Real.log (lam i / γ) :=
          Real.log_nonneg ((one_le_div hγ_pos).mpr hi.le)
        rw [hmi_eq]
        calc
          mutualInfo σ + mutualInfo σ
              ≤ (ENNReal.ofReal (max 0 (2⁻¹ * Real.log ((v : ℝ) / (γ / 2)))) + ENNReal.ofReal η) +
                (ENNReal.ofReal (max 0 (2⁻¹ * Real.log ((v : ℝ) / (γ / 2)))) + ENNReal.ofReal η) :=
                  add_le_add hσ_mi hσ_mi
          _ = (ENNReal.ofReal (max 0 (2⁻¹ * Real.log ((v : ℝ) / (γ / 2)))) +
                ENNReal.ofReal (max 0 (2⁻¹ * Real.log ((v : ℝ) / (γ / 2))))) +
                (ENNReal.ofReal η + ENNReal.ofReal η) := by abel
          _ = ENNReal.ofReal (max 0 (Real.log (lam i / γ))) + 2 * ENNReal.ofReal η := by
                have h2pos : 0 ≤ 2⁻¹ * Real.log ((v : ℝ) / (γ / 2)) := by
                  rw [hv_coe, show (lam i / 2) / (γ / 2) = lam i / γ by field_simp]
                  positivity
                rw [← ENNReal.ofReal_add (le_max_left _ _) (le_max_left _ _),
                  max_eq_right h2pos, max_eq_right hpos_log, hlog_eq, two_mul]
      exact ⟨ρ_i, hρi_prob, hρi_fst, hρi_int, hρi_dist, hρi_mi⟩
    · push Not at hi
      let ρ_i : Measure (ℂ × ℂ) := (ν i).prod (Measure.dirac 0)
      have hρi_fst : ρ_i.fst = ν i := by simp [ρ_i]
      have hcomp : (fun z : ℂ ↦ ‖z‖ ^ 2) ∘ ⇑realPairEquivComplex =
          fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2 := by
        ext ⟨x, y⟩
        rw [Function.comp_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        change x * x + y * y = _
        ring
      let μ_re := gaussianReal 0 (lam i / 2).toNNReal
      have hsq_id : Integrable (fun x : ℝ ↦ x ^ 2) μ_re :=
        (memLp_id_gaussianReal (μ := 0) (v := (lam i / 2).toNNReal) 2).integrable_sq
      have ha : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) (μ_re.prod μ_re) := by
        change Integrable ((fun x : ℝ ↦ x ^ 2) ∘ Prod.fst) (μ_re.prod μ_re)
        rw [← integrable_map_measure (by fun_prop) measurable_fst.aemeasurable]
        simpa using hsq_id
      have hb : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) (μ_re.prod μ_re) := by
        change Integrable ((fun x : ℝ ↦ x ^ 2) ∘ Prod.snd) (μ_re.prod μ_re)
        rw [← integrable_map_measure (by fun_prop) measurable_snd.aemeasurable]
        simpa using hsq_id
      have hint_ν : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (ν i) := by
        rw [integrable_map_measure (by fun_prop)
          realPairEquivComplex.measurable.aemeasurable, hcomp]
        exact ha.add hb
      have heq_int : (∫ z : ℂ, ‖z‖ ^ 2 ∂ν i) = lam i := by
        dsimp only [ν]
        rw [integral_map realPairEquivComplex.measurable.aemeasurable (by fun_prop)]
        change (∫ p : ℝ × ℝ, ((fun z : ℂ ↦ ‖z‖ ^ 2) ∘ ⇑realPairEquivComplex) p
          ∂(μ_re.prod μ_re)) = lam i
        rw [hcomp, integral_add ha hb, integral_prod _ ha, integral_prod_symm _ hb]
        have hsq_val : (∫ x : ℝ, x ^ 2 ∂μ_re) = lam i / 2 := by
          simpa [μ_re, Real.coe_toNNReal _ (div_nonneg (hlam i) zero_lt_two.le)] using
            integral_sub_sq_eq_variance_add_sq (P := μ_re) (memLp_id_gaussianReal 2) 0
        simp only [integral_const, probReal_univ, one_smul, hsq_val]
        ring
      let f_z : ℂ → ℂ × ℂ := fun z ↦ (z, 0)
      have hf_z : Measurable f_z := measurable_id.prodMk measurable_const
      have hprod_i : ρ_i = (ν i).map f_z := Measure.prod_dirac (0 : ℂ)
      have hρi_int : Integrable (fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖ ^ 2) ρ_i := by
        rw [hprod_i, integrable_map_measure (by fun_prop) hf_z.aemeasurable]
        simpa [Function.comp_def, f_z] using hint_ν
      have hρi_dist : (∫ p : ℂ × ℂ, ‖p.1 - p.2‖ ^ 2 ∂ρ_i) ≤ min γ (lam i) := by
        rw [hprod_i, integral_map hf_z.aemeasurable (by fun_prop)]
        simp [f_z, heq_int, min_eq_right hi]
      have hρi_mi : mutualInfo ρ_i ≤
          ENNReal.ofReal (max 0 (Real.log (lam i / γ))) + 2 * ENNReal.ofReal η := by
        simp [ρ_i]
      exact ⟨ρ_i, inferInstance, hρi_fst, hρi_int, hρi_dist, hρi_mi⟩
  choose ρ_coord hρc_prob hρc_fst hρc_int hρc_dist hρc_mi using hcoord
  let φ := piProdMeasurableEquiv (fun _ : ι ↦ ℂ) (fun _ : ι ↦ ℂ)
  let ρ : Measure ((ι → ℂ) × (ι → ℂ)) := (Measure.pi ρ_coord).map φ
  have hρ_prob : IsProbabilityMeasure ρ := inferInstance
  have hρ_fst : ρ.fst = TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
      (Matrix.diagonal fun i ↦ (lam i : ℂ)) := by
    rw [Measure.fst, Measure.map_map measurable_fst φ.measurable]
    change (Measure.pi ρ_coord).map (fun f i ↦ (f i).1) = _
    rw [pi_map_eval_fun ρ_coord fun _ ↦ measurable_fst, hν_eq]
    exact congrArg Measure.pi (funext hρc_fst)
  have hcoord_int : ∀ i : ι, Integrable (fun q : (ι → ℂ) × (ι → ℂ) ↦ ‖q.1 i - q.2 i‖ ^ 2) ρ := by
    intro i
    have hmeas_q : Measurable (fun q : (ι → ℂ) × (ι → ℂ) ↦ ‖q.1 i - q.2 i‖ ^ 2) :=
      (((measurable_pi_apply i).comp measurable_fst).sub
        ((measurable_pi_apply i).comp measurable_snd)).norm.pow_const 2
    rw [integrable_map_measure hmeas_q.aestronglyMeasurable φ.measurable.aemeasurable]
    have hcomp : (fun q : (ι → ℂ) × (ι → ℂ) ↦ ‖q.1 i - q.2 i‖ ^ 2) ∘ ⇑φ =
        (fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖ ^ 2) ∘ Function.eval i := rfl
    rw [hcomp]
    have hmp := measurePreserving_eval ρ_coord i
    exact (integrable_map_measure
      ((measurable_fst.sub measurable_snd).norm.pow_const 2).aestronglyMeasurable
      hmp.measurable.aemeasurable).mp (hmp.map_eq.symm ▸ hρc_int i)
  have hρ_int : Integrable (fun q : (ι → ℂ) × (ι → ℂ) ↦ ∑ i : ι, ‖q.1 i - q.2 i‖ ^ 2) ρ := by
    simpa only [Finset.sum_apply] using integrable_finsetSum Finset.univ fun i _ ↦ hcoord_int i
  have hρ_dist : (∫ q : (ι → ℂ) × (ι → ℂ), ∑ i : ι, ‖q.1 i - q.2 i‖ ^ 2 ∂ρ) ≤ Dq := by
    rw [integral_finsetSum _ fun i _ ↦ hcoord_int i]
    have hterm : ∀ i : ι,
        (∫ q : (ι → ℂ) × (ι → ℂ), ‖q.1 i - q.2 i‖ ^ 2 ∂ρ) =
          ∫ p : ℂ × ℂ, ‖p.1 - p.2‖ ^ 2 ∂(ρ_coord i) := fun i ↦ by
      have hmeas_q : Measurable (fun q : (ι → ℂ) × (ι → ℂ) ↦ ‖q.1 i - q.2 i‖ ^ 2) :=
        (((measurable_pi_apply i).comp measurable_fst).sub
          ((measurable_pi_apply i).comp measurable_snd)).norm.pow_const 2
      rw [integral_map φ.measurable.aemeasurable hmeas_q.aestronglyMeasurable]
      have hmp := measurePreserving_eval ρ_coord i
      have heval_eq :
          (∫ x : ι → ℂ × ℂ, (fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖ ^ 2) (Function.eval i x)
            ∂Measure.pi ρ_coord) =
            ∫ p : ℂ × ℂ, ‖p.1 - p.2‖ ^ 2 ∂((Measure.pi ρ_coord).map (Function.eval i)) :=
        (integral_map (μ := Measure.pi ρ_coord) (f := fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖ ^ 2)
          (measurable_pi_apply i).aemeasurable (by fun_prop)).symm
      change (∫ x : ι → ℂ × ℂ,
        (fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖ ^ 2) (Function.eval i x) ∂Measure.pi ρ_coord) = _
      rw [heval_eq, hmp.map_eq]
    simp_rw [hterm]
    exact (Finset.sum_le_sum fun i _ ↦ hρc_dist i).trans hdist_eq.le
  have hρ_mi : mutualInfo ρ ≤ ENNReal.ofReal (gaussianRateDistortion lam Dq * Real.log 2) + ε' := by
    have hmi_eq : mutualInfo ρ = ∑ i : ι, mutualInfo (ρ_coord i) :=
      mutualInfo_pi_couplings ρ_coord
    rw [hmi_eq]
    calc
      ∑ i : ι, mutualInfo (ρ_coord i)
          ≤ ∑ i : ι, (ENNReal.ofReal (max 0 (Real.log (lam i / γ))) + 2 * ENNReal.ofReal η) :=
              Finset.sum_le_sum fun i _ ↦ hρc_mi i
      _ = (∑ i : ι, ENNReal.ofReal (max 0 (Real.log (lam i / γ)))) +
            (Fintype.card ι : ℕ) • (2 * ENNReal.ofReal η) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
      _ = ENNReal.ofReal (∑ i : ι, max 0 (Real.log (lam i / γ))) +
            ENNReal.ofReal (2 * (Fintype.card ι : ℝ) * η) := by
              rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ le_max_left _ _), nsmul_eq_mul,
                ← ENNReal.ofReal_natCast,
                show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
                ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
              congr 2; ring
      _ ≤ ENNReal.ofReal (gaussianRateDistortion lam Dq * Real.log 2) + ENNReal.ofReal δ := by
              rw [hrate_eq]
              refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
              dsimp only [η, N]
              have hc : 2 * (Fintype.card ι : ℝ) ≤ 2 * (Fintype.card ι : ℝ) + 1 := by linarith
              calc
                2 * (Fintype.card ι : ℝ) * (δ / (2 * (Fintype.card ι : ℝ) + 1))
                    = (2 * (Fintype.card ι : ℝ) / (2 * (Fintype.card ι : ℝ) + 1)) * δ := by ring
                _ ≤ 1 * δ := mul_le_mul_of_nonneg_right ((div_le_one hN_pos).mpr hc) hδ_pos.le
                _ = δ := one_mul δ
      _ = ENNReal.ofReal (gaussianRateDistortion lam Dq * Real.log 2) + ε' := by rw [hε'_eq]
  rw [infoRateDistortion_def]
  have hmem : mutualInfo ρ ∈
      { r : ℝ≥0∞ | ∃ ρ' : Measure ((ι → ℂ) × (ι → ℂ)), IsProbabilityMeasure ρ' ∧
        ρ'.fst = TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
          (Matrix.diagonal fun i ↦ (lam i : ℂ)) ∧
        Integrable (fun z ↦ ∑ i : ι, ‖z.1 i - z.2 i‖ ^ 2) ρ' ∧
        (∫ z, ∑ i : ι, ‖z.1 i - z.2 i‖ ^ 2 ∂ρ') ≤ Dq ∧ r = mutualInfo ρ' } :=
    ⟨ρ, hρ_prob, hρ_fst, hρ_int, hρ_dist, rfl⟩
  exact (sInf_le hmem).trans hρ_mi

private lemma infoRateDistortion_diagonal_converse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) {Dq : ℝ} (hDq : 0 < Dq) (hDq_lt : Dq < ∑ i, lam i) :
    ENNReal.ofReal (gaussianRateDistortion lam Dq * Real.log 2) ≤
      infoRateDistortion
        (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
          (Matrix.diagonal fun i ↦ (lam i : ℂ)))
        (fun x y : ι → ℂ ↦ ∑ i : ι, ‖x i - y i‖ ^ 2) Dq := by
  classical
  let ιPos := { i : ι // 0 < lam i }
  have hιPos : Nonempty ιPos := by
    by_contra hempty
    have hzero : ∀ i, lam i = 0 := fun i ↦
      le_antisymm (not_lt.mp fun hlt ↦ hempty ⟨⟨i, hlt⟩⟩) (hlam i)
    simp [hzero] at hDq_lt
    linarith
  let lamPos : ιPos → ℝ := fun i ↦ lam i.1
  have hlamPos : ∀ i : ιPos, 0 < lamPos i := fun i ↦ i.2
  have hsum_pos : (∑ i : ιPos, lamPos i) = ∑ i : ι, lam i :=
    sum_subtype_pos_eq hlam id rfl
  have hDq_pos_lt : Dq < ∑ i : ιPos, lamPos i := hsum_pos ▸ hDq_lt
  let γ : ℝ := reverseWaterfillLevel lamPos Dq
  have hγ_pos : 0 < γ := reverseWaterfillLevel_pos hlamPos hDq hDq_pos_lt
  have hdist_eq : reverseWaterfillDist lamPos γ = Dq :=
    reverseWaterfillDist_reverseWaterfillLevel hlamPos hDq.le hDq_pos_lt
  have hrate_eq : gaussianRateDistortion lam Dq * Real.log 2 =
      ∑ i : ιPos, max 0 (Real.log (lamPos i / γ)) := by
    rw [← gaussianRateDistortion_subtype_pos hlam Dq]
    exact gaussianRateDistortion_eq_sum_pos hlamPos hDq hDq_pos_lt
  rw [infoRateDistortion_def]
  refine le_sInf fun r ⟨ρ, hρ, hfst, hint, hdist, hr_eq⟩ ↦ ?_
  subst hr_eq
  by_cases hfin : mutualInfo ρ = ∞
  · rw [hfin]; exact le_top
  let f_split : (ι → ℂ) → (ιPos ⊕ ιPos → ℝ) :=
    fun z k ↦ Sum.elim (fun i ↦ (z i.1).re) (fun i ↦ (z i.1).im) k
  have hf_split_meas : Measurable f_split :=
    measurable_pi_iff.mpr fun k ↦ by
      cases k with
      | inl i => exact Complex.continuous_re.measurable.comp (measurable_pi_apply i.1)
      | inr i => exact Complex.continuous_im.measurable.comp (measurable_pi_apply i.1)
  let ρ_R : Measure ((ιPos ⊕ ιPos → ℝ) × (ιPos ⊕ ιPos → ℝ)) :=
    ρ.map (Prod.map f_split f_split)
  have hρR_prob : IsProbabilityMeasure ρ_R := inferInstance
  have hρR_mi : mutualInfo ρ_R ≤ mutualInfo ρ :=
    mutualInfo_map_prodMap_le ρ hf_split_meas hf_split_meas
  have hρR_fin : mutualInfo ρ_R ≠ ∞ := ne_top_of_le_ne_top hfin hρR_mi
  let ν_pos : ιPos ⊕ ιPos → Measure ℝ :=
    Sum.elim (fun i : ιPos ↦ gaussianReal 0 (lamPos i / 2).toNNReal)
      (fun i : ιPos ↦ gaussianReal 0 (lamPos i / 2).toNNReal)
  have hν_pos : ∀ k, IsProbabilityMeasure (ν_pos k) := by
    rintro (i | i) <;> dsimp [ν_pos] <;> infer_instance
  have hρR_fst : ρ_R.fst = Measure.pi ν_pos := by
    have h1 : ρ_R.fst = ρ.fst.map f_split := by
      rw [Measure.fst, Measure.map_map measurable_fst (hf_split_meas.prodMap hf_split_meas)]
      change ρ.map (f_split ∘ Prod.fst) = _
      rw [← Measure.map_map hf_split_meas measurable_fst, Measure.fst]
    rw [h1, hfst]
    have hD : (Matrix.diagonal fun i : ι ↦ (lam i : ℂ)).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i ↦ Complex.zero_le_real.mpr (hlam i)
    have hcomp : f_split = ⇑(TauCeti.complexToRealPi ιPos) ∘ fun z : ι → ℂ ↦ z ∘ Subtype.val := by
      ext z k
      cases k with
      | inl i => simp [f_split, TauCeti.complexToRealPi_apply]
      | inr i => simp [f_split, TauCeti.complexToRealPi_apply]
    rw [hcomp, ← Measure.map_map (TauCeti.complexToRealPi ιPos).continuous.measurable
      (measurable_pi_iff.mpr fun i : ιPos ↦ measurable_pi_apply i.1),
      TauCeti.Probability.map_comp_properComplexGaussianMeasure 0 hD Subtype.val]
    have hsub : (Matrix.diagonal fun i : ι ↦ (lam i : ℂ)).submatrix Subtype.val Subtype.val =
        Matrix.diagonal fun i : ιPos ↦ (lamPos i : ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [lamPos]
      · have hij' : (i : ι) ≠ (j : ι) := fun h ↦ hij (Subtype.ext h)
        simp [hij, hij']
    have h0 : ((0 : ι → ℂ) ∘ (Subtype.val : ιPos → ι)) = (0 : ιPos → ℂ) := rfl
    rw [h0, hsub]
    exact properComplexGaussianMeasure_diagonal_eq_pi fun i ↦ (hlamPos i).le
  have hρR_pi : ρ_R.fst = Measure.pi fun k ↦ ρ_R.fst.map (Function.eval k) := by
    rw [hρR_fst]
    congr 1
    funext k
    exact (measurePreserving_eval ν_pos k).map_eq.symm
  have hmi_sum : ∑ k : ιPos ⊕ ιPos, mutualInfo (ρ_R.map fun p ↦ (p.1 k, p.2 k)) ≤ mutualInfo ρ :=
    (sum_mutualInfo_eval_le_mutualInfo ρ_R hρR_pi).trans hρR_mi
  have hsplit_sum_le : ∀ x y : ι → ℂ,
      (∑ k : ιPos ⊕ ιPos, (f_split x k - f_split y k) ^ 2) ≤ ∑ i : ι, ‖x i - y i‖ ^ 2 := by
    intro x y
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    have hterm : ∀ i : ιPos,
        (f_split x (Sum.inl i) - f_split y (Sum.inl i)) ^ 2 +
          (f_split x (Sum.inr i) - f_split y (Sum.inr i)) ^ 2 = ‖x i.1 - y i.1‖ ^ 2 := by
      intro i
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [f_split]
      ring
    simp_rw [hterm]
    have hsub_sum : (∑ i : ιPos, ‖x i.1 - y i.1‖ ^ 2) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < lam i), ‖x i - y i‖ ^ 2 :=
      (Finset.sum_subtype (Finset.univ.filter fun i ↦ 0 < lam i)
        (fun i ↦ by simp) (fun i ↦ ‖x i - y i‖ ^ 2)).symm
    rw [hsub_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  have hcoord_int : ∀ k : ιPos ⊕ ιPos,
      Integrable (fun p : (ιPos ⊕ ιPos → ℝ) × (ιPos ⊕ ιPos → ℝ) ↦ (p.1 k - p.2 k) ^ 2) ρ_R := by
    intro k
    have hmeas_k :
        Measurable (fun p : (ιPos ⊕ ιPos → ℝ) × (ιPos ⊕ ιPos → ℝ) ↦ (p.1 k - p.2 k) ^ 2) :=
      (((measurable_pi_apply k).comp measurable_fst).sub
        ((measurable_pi_apply k).comp measurable_snd)).pow_const 2
    rw [integrable_map_measure hmeas_k.aestronglyMeasurable
      (hf_split_meas.prodMap hf_split_meas).aemeasurable]
    refine hint.mono' (hmeas_k.comp (hf_split_meas.prodMap hf_split_meas)).aestronglyMeasurable
      (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
    rw [Function.comp_apply, Prod.map_apply, Real.norm_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum (f := fun j : ιPos ⊕ ιPos ↦ (f_split x j - f_split y j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans (hsplit_sum_le x y)
  let d_k : ιPos ⊕ ιPos → ℝ := fun k ↦
    ∫ p : (ιPos ⊕ ιPos → ℝ) × (ιPos ⊕ ιPos → ℝ), (p.1 k - p.2 k) ^ 2 ∂ρ_R
  have hsum_d : ∑ k : ιPos ⊕ ιPos, d_k k ≤ Dq := by
    dsimp only [d_k]
    rw [← integral_finsetSum Finset.univ fun k _ ↦ hcoord_int k]
    have hmeas_sum :
        Measurable (fun p : (ιPos ⊕ ιPos → ℝ) × (ιPos ⊕ ιPos → ℝ) ↦
          ∑ k : ιPos ⊕ ιPos, (p.1 k - p.2 k) ^ 2) :=
      Finset.measurable_sum Finset.univ fun k _ ↦
        (((measurable_pi_apply k).comp measurable_fst).sub
          ((measurable_pi_apply k).comp measurable_snd)).pow_const 2
    rw [integral_map (hf_split_meas.prodMap hf_split_meas).aemeasurable
      hmeas_sum.aestronglyMeasurable]
    have hint_split :
        Integrable (fun q : (ι → ℂ) × (ι → ℂ) ↦
          ∑ k : ιPos ⊕ ιPos, (f_split q.1 k - f_split q.2 k) ^ 2) ρ := by
      have h_each : ∀ k : ιPos ⊕ ιPos,
          Integrable (fun q : (ι → ℂ) × (ι → ℂ) ↦ (f_split q.1 k - f_split q.2 k) ^ 2) ρ :=
        fun k ↦ (integrable_map_measure
          ((((measurable_pi_apply k).comp measurable_fst).sub
            ((measurable_pi_apply k).comp measurable_snd)).pow_const 2).aestronglyMeasurable
          (hf_split_meas.prodMap hf_split_meas).aemeasurable).mp (hcoord_int k)
      simpa only [Finset.sum_apply] using integrable_finsetSum Finset.univ fun k _ ↦ h_each k
    exact (integral_mono hint_split hint fun ⟨x, y⟩ ↦ hsplit_sum_le x y).trans hdist
  let v_k : ιPos ⊕ ιPos → ℝ≥0 :=
    Sum.elim (fun i : ιPos ↦ (lamPos i / 2).toNNReal) (fun i : ιPos ↦ (lamPos i / 2).toNNReal)
  have hv_k_ne : ∀ k, v_k k ≠ 0 := fun k ↦ by
    cases k with
    | inl i => exact (Real.toNNReal_pos.mpr (div_pos (hlamPos i) zero_lt_two)).ne'
    | inr i => exact (Real.toNNReal_pos.mpr (div_pos (hlamPos i) zero_lt_two)).ne'
  have hv_k_coe : ∀ k, (v_k k : ℝ) =
      Sum.elim (fun i : ιPos ↦ lamPos i / 2) (fun i : ιPos ↦ lamPos i / 2) k := fun k ↦ by
    cases k with
    | inl i => exact Real.coe_toNNReal _ (div_nonneg (hlamPos i).le zero_lt_two.le)
    | inr i => exact Real.coe_toNNReal _ (div_nonneg (hlamPos i).le zero_lt_two.le)
  have hcoord_bound : ∀ k : ιPos ⊕ ιPos,
      0 < d_k k ∧
        ENNReal.ofReal (max 0 (2⁻¹ * Real.log ((v_k k : ℝ) / d_k k))) ≤
          mutualInfo (ρ_R.map fun p ↦ (p.1 k, p.2 k)) := by
    intro k
    let ρ_k : Measure (ℝ × ℝ) := ρ_R.map fun p ↦ (p.1 k, p.2 k)
    have hproj_k : Measurable fun p : (ιPos ⊕ ιPos → ℝ) × (ιPos ⊕ ιPos → ℝ) ↦ (p.1 k, p.2 k) :=
      ((measurable_pi_apply k).comp measurable_fst).prodMk
        ((measurable_pi_apply k).comp measurable_snd)
    have hρk_prob : IsProbabilityMeasure ρ_k := inferInstance
    have hρk_fst : ρ_k.fst = gaussianReal 0 (v_k k) := by
      rw [Measure.fst, Measure.map_map measurable_fst hproj_k]
      change ρ_R.map (Function.eval k ∘ Prod.fst) = _
      rw [← Measure.map_map (measurable_pi_apply k) measurable_fst, ← Measure.fst, hρR_fst,
        (measurePreserving_eval ν_pos k).map_eq]
      cases k <;> rfl
    have hρk_int : Integrable (fun q : ℝ × ℝ ↦ (q.1 - q.2) ^ 2) ρ_k :=
      (integrable_map_measure (by fun_prop) hproj_k.aemeasurable).mpr (hcoord_int k)
    have hρk_dist : (∫ q : ℝ × ℝ, (q.1 - q.2) ^ 2 ∂ρ_k) = d_k k :=
      integral_map hproj_k.aemeasurable (by fun_prop)
    have hdk_pos : 0 < d_k k := by
      refine lt_of_le_of_ne (hρk_dist ▸ integral_nonneg fun _ ↦ sq_nonneg _) (fun hd0 ↦ ?_)
      have hint0 : ∫ q : ℝ × ℝ, (q.1 - q.2) ^ 2 ∂ρ_k = 0 := hρk_dist.trans hd0.symm
      have hae0 : ∀ᵐ q ∂ρ_k, q.1 = q.2 :=
        ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hρk_int).mp hint0).mono fun q hq ↦
          sub_eq_zero.mp (sq_eq_zero_iff.mp hq)
      have hρk_snd : ρ_k.snd = gaussianReal 0 (v_k k) := by
        change ρ_k.map Prod.snd = _
        change ρ_k.map Prod.fst = _ at hρk_fst
        exact (Measure.map_congr (hae0.mono fun q hq ↦ hq.symm)).trans hρk_fst
      let diag : Set (ℝ × ℝ) := { q | q.1 = q.2 }
      have hdiag_meas : MeasurableSet diag := measurableSet_eq_fun measurable_fst measurable_snd
      have hdiag_ρ : ρ_k diag = 1 := by
        have hcompl : ρ_k diagᶜ = 0 := ae_iff.mp hae0
        have huniv := measure_univ (μ := ρ_k)
        rw [← measure_add_measure_compl hdiag_meas, hcompl, add_zero] at huniv
        exact huniv
      have hdiag_prod : (ρ_k.fst.prod ρ_k.snd) diag = 0 := by
        rw [Measure.prod_apply hdiag_meas]
        rw [lintegral_congr_ae (ae_of_all _ fun x ↦ ?_), lintegral_zero]
        have hsec : Prod.mk x ⁻¹' diag = ({x} : Set ℝ) := by
          ext y; simp [diag, eq_comm]
        rw [hsec, hρk_snd]
        exact gaussianReal_absolutelyContinuous 0 (hv_k_ne k) Real.volume_singleton
      have hnot_ac : ¬ (ρ_k ≪ ρ_k.fst.prod ρ_k.snd) := fun hac ↦ by
        have h1 := hac hdiag_prod
        rw [hdiag_ρ] at h1
        exact one_ne_zero h1
      have hmi_top : mutualInfo ρ_k = ∞ := by
        rw [mutualInfo_def]
        exact klDiv_of_not_ac hnot_ac
      have hmi_le : mutualInfo ρ_k ≤ mutualInfo ρ :=
        (Finset.single_le_sum (f := fun j ↦ mutualInfo (ρ_R.map fun p ↦ (p.1 j, p.2 j)))
          (fun _ _ ↦ bot_le) (Finset.mem_univ k)).trans hmi_sum
      rw [hmi_top] at hmi_le
      exact hfin (top_le_iff.mp hmi_le)
    refine ⟨hdk_pos, ?_⟩
    rw [← infoRateDistortion_gaussianReal (hv_k_ne k) hdk_pos, infoRateDistortion_def]
    exact sInf_le ⟨ρ_k, hρk_prob, hρk_fst, hρk_int, hρk_dist.le, rfl⟩
  let D_i : ιPos → ℝ := fun i ↦ d_k (Sum.inl i) + d_k (Sum.inr i)
  have hDi_pos : ∀ i : ιPos, 0 < D_i i := fun i ↦
    add_pos (hcoord_bound (Sum.inl i)).1 (hcoord_bound (Sum.inr i)).1
  have hDi_sum : ∑ i : ιPos, D_i i ≤ Dq := by
    have heq : ∑ i : ιPos, D_i i = ∑ k : ιPos ⊕ ιPos, d_k k := by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact heq.trans_le hsum_d
  have hkkt : ∑ i : ιPos, max 0 (Real.log (lamPos i / γ)) ≤
      ∑ i : ιPos, max 0 (Real.log (lamPos i / D_i i)) := by
    have hstep :
        ∑ i : ιPos, (max 0 (Real.log (lamPos i / γ)) - max 0 (Real.log (lamPos i / D_i i))) ≤
          ∑ i : ιPos, (D_i i - min γ (lamPos i)) / γ :=
      Finset.sum_le_sum fun i _ ↦ kkt_waterfill_bound (hlamPos i) hγ_pos (hDi_pos i)
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_sub_distrib] at hstep
    have hrw_eq : ∑ i : ιPos, min γ (lamPos i) = Dq := hdist_eq
    rw [hrw_eq] at hstep
    have hnonpos : (∑ i : ιPos, D_i i - Dq) / γ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hDi_sum) hγ_pos.le
    linarith
  have hamgm : ∑ i : ιPos, max 0 (Real.log (lamPos i / D_i i)) ≤
      ∑ k : ιPos ⊕ ιPos, max 0 (2⁻¹ * Real.log ((v_k k : ℝ) / d_k k)) := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := max_zero_log_add_amgm (hlamPos i)
      (hcoord_bound (Sum.inl i)).1 (hcoord_bound (Sum.inr i)).1
    simpa [D_i, hv_k_coe] using h1
  calc
    ENNReal.ofReal (gaussianRateDistortion lam Dq * Real.log 2)
        = ENNReal.ofReal (∑ i : ιPos, max 0 (Real.log (lamPos i / γ))) := by rw [hrate_eq]
    _ ≤ ENNReal.ofReal (∑ k : ιPos ⊕ ιPos, max 0 (2⁻¹ * Real.log ((v_k k : ℝ) / d_k k))) :=
          ENNReal.ofReal_le_ofReal (hkkt.trans hamgm)
    _ = ∑ k : ιPos ⊕ ιPos, ENNReal.ofReal (max 0 (2⁻¹ * Real.log ((v_k k : ℝ) / d_k k))) :=
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ le_max_left _ _
    _ ≤ ∑ k : ιPos ⊕ ιPos, mutualInfo (ρ_R.map fun p ↦ (p.1 k, p.2 k)) :=
          Finset.sum_le_sum fun k _ ↦ (hcoord_bound k).2
    _ ≤ mutualInfo ρ := hmi_sum

private lemma diagonal_dirac_zero_dist {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    let P_diag := TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
      (Matrix.diagonal fun i ↦ (lam i : ℂ))
    let ρ₀ : Measure ((ι → ℂ) × (ι → ℂ)) := P_diag.prod (Measure.dirac 0)
    Integrable (fun q : (ι → ℂ) × (ι → ℂ) ↦ ∑ i : ι, ‖q.1 i - q.2 i‖ ^ 2) ρ₀ ∧
      (∫ q : (ι → ℂ) × (ι → ℂ), ∑ i : ι, ‖q.1 i - q.2 i‖ ^ 2 ∂ρ₀) = ∑ i : ι, lam i := by
  dsimp only
  let P_diag := TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
    (Matrix.diagonal fun i ↦ (lam i : ℂ))
  let ρ₀ : Measure ((ι → ℂ) × (ι → ℂ)) := P_diag.prod (Measure.dirac 0)
  have hint_P : Integrable (fun z : ι → ℂ ↦ ∑ i : ι, ‖z i‖ ^ 2) P_diag := by
    have hcoord : ∀ i : ι, Integrable (fun z : ι → ℂ ↦ ‖z i‖ ^ 2) P_diag := fun i ↦ by
      simpa only [Pi.zero_apply, sub_zero] using
        TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0 _ i
    simpa only [Finset.sum_apply] using integrable_finsetSum Finset.univ fun i _ ↦ hcoord i
  let f_z : (ι → ℂ) → (ι → ℂ) × (ι → ℂ) := fun z ↦ (z, 0)
  have hf_z : Measurable f_z := measurable_id.prodMk measurable_const
  have hprod : ρ₀ = P_diag.map f_z := Measure.prod_dirac (0 : ι → ℂ)
  refine ⟨?_, ?_⟩
  · change Integrable (fun q : (ι → ℂ) × (ι → ℂ) ↦ ∑ i : ι, ‖q.1 i - q.2 i‖ ^ 2) ρ₀
    rw [hprod, integrable_map_measure (by fun_prop) hf_z.aemeasurable]
    simpa [Function.comp_def, f_z] using hint_P
  · change (∫ q : (ι → ℂ) × (ι → ℂ), ∑ i : ι, ‖q.1 i - q.2 i‖ ^ 2 ∂ρ₀) = ∑ i : ι, lam i
    rw [hprod, integral_map hf_z.aemeasurable (by fun_prop)]
    simpa [Function.comp_def, f_z] using integral_sum_norm_sq_diagonal hlam

/-- **Proper Complex Gaussian Information Rate-Distortion Theorem**: for any mean `m : ι → ℂ`,
positive semidefinite Hermitian covariance `C : Matrix ι ι ℂ`, and positive distortion threshold
`Dq > 0`, the information rate-distortion function of `properComplexGaussianMeasure m C` under
squared Euclidean distortion `∑ i, ‖x i - y i‖ ^ 2` equals
`ENNReal.ofReal (gaussianRateDistortion hC.isHermitian.eigenvalues Dq * Real.log 2)` (in nats). -/
theorem infoRateDistortion_properComplexGaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℂ) {C : Matrix ι ι ℂ} (hC : C.PosSemidef) {Dq : ℝ} (hDq : 0 < Dq) :
    infoRateDistortion (TauCeti.Probability.properComplexGaussianMeasure m C)
        (fun x y : ι → ℂ ↦ ∑ i : ι, ‖x i - y i‖ ^ 2) Dq =
      ENNReal.ofReal (gaussianRateDistortion hC.isHermitian.eigenvalues Dq * Real.log 2) := by
  let lam : ι → ℝ := hC.isHermitian.eigenvalues
  have hlam : ∀ i, 0 ≤ lam i := hC.eigenvalues_nonneg
  obtain ⟨e, he_dist, he_map⟩ := spectral_unitary_equiv m hC
  rw [← infoRateDistortion_map_measurableEquiv
      (TauCeti.Probability.properComplexGaussianMeasure m C) e e
      measurable_sum_norm_sq measurable_sum_norm_sq he_dist Dq, he_map]
  rcases lt_or_ge Dq (∑ i : ι, lam i) with hDq_lt | hDq_ge
  · exact le_antisymm
      (infoRateDistortion_diagonal_achievability hlam hDq hDq_lt)
      (infoRateDistortion_diagonal_converse hlam hDq hDq_lt)
  · rw [gaussianRateDistortion_eq_zero_of_sum_le hlam hDq_ge, zero_mul, ENNReal.ofReal_zero]
    refine le_antisymm ?_ bot_le
    obtain ⟨hint₀, hdist₀⟩ := diagonal_dirac_zero_dist hlam
    let ρ₀ : Measure ((ι → ℂ) × (ι → ℂ)) :=
      (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
        (Matrix.diagonal fun i ↦ (lam i : ℂ))).prod (Measure.dirac 0)
    rw [infoRateDistortion_def]
    exact sInf_le
      ⟨ρ₀, inferInstance, by simp [ρ₀, lam], hint₀, hdist₀.trans_le hDq_ge, by simp [ρ₀]⟩

/-- For any strictly negative distortion threshold `Dq < 0`, `infoRateDistortion` under squared
Euclidean distortion is `⊤`. -/
theorem infoRateDistortion_properComplexGaussianMeasure_of_neg {ι : Type*} [Fintype ι]
    [DecidableEq ι] (m : ι → ℂ) (C : Matrix ι ι ℂ) {Dq : ℝ} (hDq : Dq < 0) :
    infoRateDistortion (TauCeti.Probability.properComplexGaussianMeasure m C)
        (fun x y : ι → ℂ ↦ ∑ i : ι, ‖x i - y i‖ ^ 2) Dq = ⊤ := by
  rw [infoRateDistortion_def]
  have hempty :
      { r : ℝ≥0∞ | ∃ ρ : Measure ((ι → ℂ) × (ι → ℂ)), IsProbabilityMeasure ρ ∧
        ρ.fst = TauCeti.Probability.properComplexGaussianMeasure m C ∧
        Integrable (fun z ↦ ∑ i : ι, ‖z.1 i - z.2 i‖ ^ 2) ρ ∧
        (∫ z, ∑ i : ι, ‖z.1 i - z.2 i‖ ^ 2 ∂ρ) ≤ Dq ∧ r = mutualInfo ρ } = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro ρ _ _ _ hle _
    have hnn : 0 ≤ ∫ z : (ι → ℂ) × (ι → ℂ), ∑ i : ι, ‖z.1 i - z.2 i‖ ^ 2 ∂ρ :=
      integral_nonneg fun z ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    linarith
  rw [hempty, sInf_empty]

private lemma gaussianDistortionRate_antiOn_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) :
    gaussianDistortionRate lam R₂ ≤ gaussianDistortionRate lam R₁ := by
  rcases eq_or_lt_of_le hR₁ with rfl | hR₁_pos
  · rw [gaussianDistortionRate_nonpos lam le_rfl, gaussianDistortionRate_def]
    split_ifs with hR₂
    · exact le_rfl
    · refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [max_eq_right (hlam i).le]
      exact min_le_right _ _
  · have hR₂_pos : 0 < R₂ := lt_of_lt_of_le hR₁_pos hR
    rw [gaussianDistortionRate_def, gaussianDistortionRate_def,
      ite_eq_right (not_le.mpr hR₂_pos), ite_eq_right (not_le.mpr hR₁_pos)]
    refine reverseWaterfillDist_mono lam (csInf_le_csInf ⟨0, fun _ h ↦ h.1.le⟩ ?_ ?_)
    · obtain ⟨γ₁, ⟨hγ₁, hγ₁_eq⟩, _⟩ := existsUnique_reverseWaterfillRate_eq hlam hR₁_pos
      exact ⟨γ₁, hγ₁, hγ₁_eq.le⟩
    · exact fun γ ⟨hγ0, hγle⟩ ↦ ⟨hγ0, hγle.trans hR⟩

/-- **Proper Complex Gaussian Information Distortion-Rate Theorem**: for any mean `m : ι → ℂ`,
positive semidefinite Hermitian covariance `C : Matrix ι ι ℂ`, and rate `R ≥ 0` (in nats), the
information distortion-rate function of `properComplexGaussianMeasure m C` under squared Euclidean
distortion equals `gaussianDistortionRate hC.isHermitian.eigenvalues (R / Real.log 2)`. -/
theorem infoDistortionRate_properComplexGaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℂ) {C : Matrix ι ι ℂ} (hC : C.PosSemidef) {R : ℝ} (hR : 0 ≤ R) :
    infoDistortionRate (TauCeti.Probability.properComplexGaussianMeasure m C)
        (fun x y : ι → ℂ ↦ ∑ i : ι, ‖x i - y i‖ ^ 2) R =
      gaussianDistortionRate hC.isHermitian.eigenvalues (R / Real.log 2) := by
  classical
  let lam : ι → ℝ := hC.isHermitian.eigenvalues
  have hlam : ∀ i, 0 ≤ lam i := hC.eigenvalues_nonneg
  obtain ⟨e, he_dist, he_map⟩ := spectral_unitary_equiv m hC
  rw [← infoDistortionRate_map_measurableEquiv
      (TauCeti.Probability.properComplexGaussianMeasure m C) e e
      measurable_sum_norm_sq measurable_sum_norm_sq he_dist R, he_map]
  let P_diag := TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
    (Matrix.diagonal fun i ↦ (lam i : ℂ))
  let d_eucl : (ι → ℂ) → (ι → ℂ) → ℝ := fun x y ↦ ∑ i : ι, ‖x i - y i‖ ^ 2
  let ιPos := { i : ι // 0 < lam i }
  let lamPos : ιPos → ℝ := fun i ↦ lam i.1
  have hlamPos : ∀ i : ιPos, 0 < lamPos i := fun i ↦ i.2
  obtain ⟨hint₀, hdist₀⟩ := diagonal_dirac_zero_dist hlam
  let ρ₀ : Measure ((ι → ℂ) × (ι → ℂ)) := P_diag.prod (Measure.dirac 0)
  have hbdd : BddBelow { D : ℝ | ∃ ρ : Measure ((ι → ℂ) × (ι → ℂ)), IsProbabilityMeasure ρ ∧
      ρ.fst = P_diag ∧ Integrable (fun z ↦ d_eucl z.1 z.2) ρ ∧
      mutualInfo ρ ≤ ENNReal.ofReal R ∧ D = ∫ z, d_eucl z.1 z.2 ∂ρ } :=
    ⟨0, by rintro _ ⟨ρ, _, _, _, _, rfl⟩; exact integral_nonneg fun z ↦
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _⟩
  by_cases hιPos : Nonempty ιPos
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    let R_bits : ℝ := R / Real.log 2
    have hR_bits : 0 ≤ R_bits := div_nonneg hR hlog2_pos.le
    let D_star : ℝ := gaussianDistortionRate lam R_bits
    have hD_star_pos_eq : D_star = gaussianDistortionRate lamPos R_bits :=
      (gaussianDistortionRate_subtype_pos hlam R_bits).symm
    have hsum_pos : (∑ i : ιPos, lamPos i) = ∑ i : ι, lam i :=
      sum_subtype_pos_eq hlam id rfl
    have hD_star_pos : 0 < D_star := by
      rw [hD_star_pos_eq, gaussianDistortionRate_def]
      split_ifs with hR0
      · exact Finset.sum_pos (fun i _ ↦ lt_max_of_lt_right (hlamPos i)) Finset.univ_nonempty
      · have hγ'_pos := sInf_reverseWaterfillRate_le_pos hlamPos (lt_of_not_ge hR0)
        exact Finset.sum_pos (fun i _ ↦ lt_min hγ'_pos (hlamPos i)) Finset.univ_nonempty
    have hD_star_le_sum : D_star ≤ ∑ i : ιPos, lamPos i := by
      rw [hD_star_pos_eq, gaussianDistortionRate_def]
      split_ifs
      · exact Finset.sum_le_sum fun i _ ↦ max_le (hlamPos i).le le_rfl
      · exact Finset.sum_le_sum fun i _ ↦ min_le_right _ _
    have hne : { D : ℝ | ∃ ρ : Measure ((ι → ℂ) × (ι → ℂ)), IsProbabilityMeasure ρ ∧
        ρ.fst = P_diag ∧ Integrable (fun z ↦ d_eucl z.1 z.2) ρ ∧
        mutualInfo ρ ≤ ENNReal.ofReal R ∧ D = ∫ z, d_eucl z.1 z.2 ∂ρ }.Nonempty :=
      ⟨∑ i : ι, lam i, ρ₀, inferInstance, by simp [ρ₀], hint₀, by simp [ρ₀], hdist₀.symm⟩
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rcases le_or_gt (∑ i : ιPos, lamPos i) (D_star + ε) with hge_sum | hlt_sum
      · rw [infoDistortionRate_def]
        have hle_sum : (∫ z, d_eucl z.1 z.2 ∂ρ₀) ≤ D_star + ε := by
          change (∫ q : (ι → ℂ) × (ι → ℂ), ∑ i : ι, ‖q.1 i - q.2 i‖ ^ 2 ∂ρ₀) ≤ D_star + ε
          rw [hdist₀, ← hsum_pos]
          exact hge_sum
        exact (csInf_le hbdd ⟨ρ₀, inferInstance, by simp [ρ₀], hint₀, by simp [ρ₀], rfl⟩).trans
          hle_sum
      · have hD'_pos : 0 < D_star + ε := by linarith
        have hR_strict : gaussianRateDistortion lamPos (D_star + ε) < R_bits := by
          by_contra! hle
          have hanti := gaussianDistortionRate_antiOn_nonneg hlamPos hR_bits hle
          rw [gaussianDistortionRate_gaussianRateDistortion hlamPos hD'_pos hlt_sum.le,
            ← hD_star_pos_eq] at hanti
          linarith
        have hgrd_nn : 0 ≤ gaussianRateDistortion lam (D_star + ε) := by
          rw [gaussianRateDistortion_def, reverseWaterfillRate_def]
          exact Finset.sum_nonneg fun i _ ↦ le_max_left _ _
        have hR_nat_strict : gaussianRateDistortion lam (D_star + ε) * Real.log 2 < R := by
          rw [← gaussianRateDistortion_subtype_pos hlam (D_star + ε)]
          exact (lt_div_iff₀ hlog2_pos).mp hR_strict
        have hlt_sum' : D_star + ε < ∑ i : ι, lam i := hsum_pos ▸ hlt_sum
        have hird_lt : infoRateDistortion P_diag d_eucl (D_star + ε) < ENNReal.ofReal R :=
          (infoRateDistortion_diagonal_achievability hlam hD'_pos hlt_sum').trans_lt
            ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt
              (mul_nonneg hgrd_nn hlog2_pos.le)
              hR_nat_strict)).mpr hR_nat_strict)
        rw [infoRateDistortion_def] at hird_lt
        obtain ⟨r, ⟨ρ, hρ, hfst, hint, hle, rfl⟩, hr_lt⟩ := sInf_lt_iff.mp hird_lt
        rw [infoDistortionRate_def]
        exact (csInf_le hbdd ⟨ρ, hρ, hfst, hint, hr_lt.le, rfl⟩).trans hle
    · rw [infoDistortionRate_def]
      refine le_csInf hne ?_
      rintro D ⟨ρ, hρ, hfst, hint, hmi, rfl⟩
      by_contra! hlt
      let D' : ℝ := max (∫ z, d_eucl z.1 z.2 ∂ρ) (D_star / 2)
      have hD'_pos : 0 < D' := lt_max_of_lt_right (half_pos hD_star_pos)
      have hD'_lt : D' < D_star := max_lt hlt (half_lt_self hD_star_pos)
      have hD'_lt_sum : D' < ∑ i : ι, lam i :=
        lt_of_lt_of_le hD'_lt (hsum_pos ▸ hD_star_le_sum)
      have hgrd_pos_nn : 0 ≤ gaussianRateDistortion lamPos D' := by
        rw [gaussianRateDistortion_def, reverseWaterfillRate_def]
        exact Finset.sum_nonneg fun i _ ↦ le_max_left _ _
      have hR_gt : R_bits < gaussianRateDistortion lamPos D' := by
        by_contra! hle
        have hanti := gaussianDistortionRate_antiOn_nonneg hlamPos hgrd_pos_nn hle
        rw [gaussianDistortionRate_gaussianRateDistortion hlamPos hD'_pos
          (lt_of_lt_of_le hD'_lt hD_star_le_sum).le, ← hD_star_pos_eq] at hanti
        linarith
      have hnat_gt : R < gaussianRateDistortion lam D' * Real.log 2 := by
        rw [← gaussianRateDistortion_subtype_pos hlam D']
        exact (div_lt_iff₀ hlog2_pos).mp hR_gt
      have h1 : ENNReal.ofReal R < ENNReal.ofReal (gaussianRateDistortion lam D' * Real.log 2) :=
        (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hR hnat_gt)).mpr hnat_gt
      have h2 : ENNReal.ofReal (gaussianRateDistortion lam D' * Real.log 2) ≤
          infoRateDistortion P_diag d_eucl D' :=
        infoRateDistortion_diagonal_converse hlam hD'_pos hD'_lt_sum
      have h3 : infoRateDistortion P_diag d_eucl D' ≤ mutualInfo ρ := by
        rw [infoRateDistortion_def]
        exact sInf_le ⟨ρ, hρ, hfst, hint, le_max_left _ _, rfl⟩
      exact not_le_of_gt (h1.trans_le (h2.trans h3)) hmi
  · have hzero : ∀ i, lam i = 0 := fun i ↦
      le_antisymm (not_lt.mp fun hlt ↦ hιPos ⟨⟨i, hlt⟩⟩) (hlam i)
    have hEmpty : IsEmpty ιPos := not_nonempty_iff.mp hιPos
    have hrhs : gaussianDistortionRate lam (R / Real.log 2) = 0 := by
      rw [← gaussianDistortionRate_subtype_pos hlam (R / Real.log 2),
        gaussianDistortionRate_of_isEmpty]
    rw [hrhs]
    refine le_antisymm ?_
      (infoDistortionRate_nonneg P_diag (fun x y ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) R)
    rw [infoDistortionRate_def]
    exact (csInf_le hbdd ⟨ρ₀, inferInstance, by simp [ρ₀], hint₀, by simp [ρ₀], hdist₀.symm⟩).trans
      (by simp [hzero])

end ComplexGaussianRD

end InformationTheory

end
