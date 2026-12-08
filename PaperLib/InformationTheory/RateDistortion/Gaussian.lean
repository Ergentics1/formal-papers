module

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.RateDistortion.Remote

import PaperLib.InformationTheory.Entropy.Differential
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Reverse Water-Filling Invariance, Remote MMSE Reduction, and 1D Real Gaussian Rate-Distortion

This module establishes three structural bridges connecting the reverse water-filling calculus,
remote indirect rate-distortion coding under additive independent error, and Shannon's closed-form
rate-distortion theorem for a real univariate Gaussian source:

1. **Reverse water-filling invariance and zero-eigenvalue reduction**: equivalence reindexing
   invariance (`reverseWaterfillRate_equiv`, `reverseWaterfillDist_equiv`,
   `reverseWaterfillLevel_equiv`, `gaussianRateDistortion_equiv`, `gaussianDistortionRate_equiv`),
   reduction of nonnegative eigenvalue profiles to strictly positive coordinates
   (`reverseWaterfillRate_subtype_pos`, `reverseWaterfillDist_subtype_pos`,
   `reverseWaterfillLevel_subtype_pos`, `gaussianRateDistortion_subtype_pos`,
   `gaussianDistortionRate_subtype_pos`), and empty-index evaluations
   (`gaussianRateDistortion_of_isEmpty`, `gaussianDistortionRate_of_isEmpty`).
2. **Remote-to-direct orthogonal reduction for squared Euclidean distortion**: for any observation
   law $P_Y$, square-integrable measurable estimator $g(Y)$, and independent zero-mean
   finite-variance error $E$ with $X = g(Y) + E$ and $D_{\mathrm{mmse}} = \mathbb{E}[\|E\|^2]$,
   exact reductions of `remoteInfoRateDistortion` and `remoteInfoDistortionRate` to `P_Y.map g`.
3. **1D real Gaussian rate-distortion theorem**: exact evaluation `infoRateDistortion_gaussianReal`
   for centered univariate Gaussian sources $\mathcal{N}(0, v)$ under squared error distortion.

## Main declarations

- `InformationTheory.reverseWaterfillRate_equiv`, `InformationTheory.reverseWaterfillDist_equiv`,
  `InformationTheory.reverseWaterfillLevel_equiv`, `InformationTheory.gaussianRateDistortion_equiv`,
  `InformationTheory.gaussianDistortionRate_equiv`.
- `InformationTheory.reverseWaterfillRate_subtype_pos`,
  `InformationTheory.reverseWaterfillDist_subtype_pos`,
  `InformationTheory.reverseWaterfillLevel_subtype_pos`,
  `InformationTheory.gaussianRateDistortion_subtype_pos`,
  `InformationTheory.gaussianDistortionRate_subtype_pos`.
- `InformationTheory.gaussianRateDistortion_of_isEmpty`,
  `InformationTheory.gaussianDistortionRate_of_isEmpty`.
- `InformationTheory.sqEuclideanDist`, `InformationTheory.sqEuclideanDist_def`,
  `InformationTheory.sqEuclideanDist_apply`, `InformationTheory.measurable_sqEuclideanDist`.
- `InformationTheory.remoteInfoRateDistortion_eq_infoRateDistortion_add_indep`,
  `InformationTheory.remoteInfoDistortionRate_eq_infoDistortionRate_add_indep`.
- `InformationTheory.infoRateDistortion_gaussianReal`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

noncomputable section

namespace InformationTheory

/-! ### Reverse water-filling reindexing, zero-eigenvalue reduction, and empty index sets -/

section WaterfillInvariance

/-- Reindexing a finite variance profile by an equivalence preserves `reverseWaterfillRate`. -/
theorem reverseWaterfillRate_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (lam : ι → ℝ) (γ : ℝ) :
    reverseWaterfillRate (lam ∘ e) γ = reverseWaterfillRate lam γ := by
  rw [reverseWaterfillRate_def, reverseWaterfillRate_def]
  exact e.sum_comp fun i ↦ max 0 (Real.logb 2 (lam i / γ))

/-- Reindexing a finite variance profile by an equivalence preserves `reverseWaterfillDist`. -/
theorem reverseWaterfillDist_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (lam : ι → ℝ) (γ : ℝ) :
    reverseWaterfillDist (lam ∘ e) γ = reverseWaterfillDist lam γ := by
  rw [reverseWaterfillDist_def, reverseWaterfillDist_def]
  exact e.sum_comp fun i ↦ min γ (lam i)

/-- Reindexing a finite variance profile by an equivalence preserves `reverseWaterfillLevel`. -/
theorem reverseWaterfillLevel_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (lam : ι → ℝ) (Dq : ℝ) :
    reverseWaterfillLevel (lam ∘ e) Dq = reverseWaterfillLevel lam Dq := by
  have hsup : (Finset.univ.sup fun j : κ ↦ Real.toNNReal ((lam ∘ e) j)) =
      Finset.univ.sup fun i : ι ↦ Real.toNNReal (lam i) := by
    refine le_antisymm ?_ ?_
    · exact Finset.sup_le fun j _ ↦ Finset.le_sup (f := fun i ↦ Real.toNNReal (lam i))
        (Finset.mem_univ (e j))
    · exact Finset.sup_le fun i _ ↦ by
        simpa [Function.comp_apply] using
          Finset.le_sup (f := fun j : κ ↦ Real.toNNReal ((lam ∘ e) j)) (Finset.mem_univ (e.symm i))
  simp_rw [reverseWaterfillLevel_def, hsup, reverseWaterfillDist_equiv]

/-- Reindexing a finite variance profile by an equivalence preserves `gaussianRateDistortion`. -/
theorem gaussianRateDistortion_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (lam : ι → ℝ) (Dq : ℝ) :
    gaussianRateDistortion (lam ∘ e) Dq = gaussianRateDistortion lam Dq := by
  rw [gaussianRateDistortion_def, gaussianRateDistortion_def,
    reverseWaterfillLevel_equiv, reverseWaterfillRate_equiv]

/-- Reindexing a finite variance profile by an equivalence preserves `gaussianDistortionRate`. -/
theorem gaussianDistortionRate_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (lam : ι → ℝ) (R : ℝ) :
    gaussianDistortionRate (lam ∘ e) R = gaussianDistortionRate lam R := by
  rw [gaussianDistortionRate_def, gaussianDistortionRate_def]
  dsimp only [Function.comp_apply]
  rw [e.sum_comp fun i ↦ max 0 (lam i)]
  simp_rw [reverseWaterfillRate_equiv, reverseWaterfillDist_equiv]

/-- Restricting a nonnegative variance profile to `{ i : ι // 0 < lam i }` preserves
`reverseWaterfillRate` for all water levels `γ : ℝ`. -/
theorem reverseWaterfillRate_subtype_pos {ι : Type*} [Fintype ι] {lam : ι → ℝ}
    [Fintype { i : ι // 0 < lam i }] (hlam : ∀ i, 0 ≤ lam i) (γ : ℝ) :
    reverseWaterfillRate (fun i : { i : ι // 0 < lam i } ↦ lam i.1) γ =
      reverseWaterfillRate lam γ := by
  classical
  rw [reverseWaterfillRate_def, reverseWaterfillRate_def]
  have hsplit := Fintype.sum_subtype_add_sum_subtype
    (fun i : ι ↦ 0 < lam i) (fun i : ι ↦ max 0 (Real.logb 2 (lam i / γ)))
  have hzero : ∑ i : { i : ι // ¬ 0 < lam i }, max 0 (Real.logb 2 (lam i.1 / γ)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hi : lam i.1 = 0 := le_antisymm (not_lt.mp i.2) (hlam i.1)
      simp [hi]
  rw [hzero, add_zero] at hsplit
  convert hsplit

/-- Restricting a nonnegative variance profile to `{ i : ι // 0 < lam i }` preserves
`reverseWaterfillDist` for all nonnegative water levels `0 ≤ γ`. -/
theorem reverseWaterfillDist_subtype_pos {ι : Type*} [Fintype ι] {lam : ι → ℝ}
    [Fintype { i : ι // 0 < lam i }] (hlam : ∀ i, 0 ≤ lam i) {γ : ℝ} (hγ : 0 ≤ γ) :
    reverseWaterfillDist (fun i : { i : ι // 0 < lam i } ↦ lam i.1) γ =
      reverseWaterfillDist lam γ := by
  classical
  rw [reverseWaterfillDist_def, reverseWaterfillDist_def]
  have hsplit := Fintype.sum_subtype_add_sum_subtype
    (fun i : ι ↦ 0 < lam i) (fun i : ι ↦ min γ (lam i))
  have hzero : ∑ i : { i : ι // ¬ 0 < lam i }, min γ (lam i.1) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hi : lam i.1 = 0 := le_antisymm (not_lt.mp i.2) (hlam i.1)
      rw [hi, min_eq_right hγ]
  rw [hzero, add_zero] at hsplit
  convert hsplit

/-- Restricting a nonnegative variance profile to `{ i : ι // 0 < lam i }` preserves
`reverseWaterfillLevel` for every distortion threshold `Dq : ℝ`. -/
theorem reverseWaterfillLevel_subtype_pos {ι : Type*} [Fintype ι] {lam : ι → ℝ}
    [Fintype { i : ι // 0 < lam i }] (hlam : ∀ i, 0 ≤ lam i) (Dq : ℝ) :
    reverseWaterfillLevel (fun i : { i : ι // 0 < lam i } ↦ lam i.1) Dq =
      reverseWaterfillLevel lam Dq := by
  have hsup : (Finset.univ.sup fun i : { i : ι // 0 < lam i } ↦ Real.toNNReal (lam i.1)) =
      Finset.univ.sup fun i : ι ↦ Real.toNNReal (lam i) := by
    refine le_antisymm ?_ ?_
    · exact Finset.sup_le fun i _ ↦ Finset.le_sup (f := fun j ↦ Real.toNNReal (lam j))
        (Finset.mem_univ i.1)
    · refine Finset.sup_le fun i _ ↦ ?_
      by_cases hi : 0 < lam i
      · exact Finset.le_sup
          (f := fun j : { j : ι // 0 < lam j } ↦ Real.toNNReal (lam j.1))
          (Finset.mem_univ ⟨i, hi⟩)
      · have hi0 : lam i = 0 := le_antisymm (not_lt.mp hi) (hlam i)
        simp [hi0]
  rw [reverseWaterfillLevel_def, reverseWaterfillLevel_def, hsup]
  congr 1
  ext γ
  exact and_congr_right fun hγ ↦ and_congr_right fun _ ↦ by
    rw [reverseWaterfillDist_subtype_pos hlam hγ]

/-- Restricting a nonnegative variance profile to `{ i : ι // 0 < lam i }` preserves
`gaussianRateDistortion` for every distortion threshold `Dq : ℝ`. -/
theorem gaussianRateDistortion_subtype_pos {ι : Type*} [Fintype ι] {lam : ι → ℝ}
    [Fintype { i : ι // 0 < lam i }] (hlam : ∀ i, 0 ≤ lam i) (Dq : ℝ) :
    gaussianRateDistortion (fun i : { i : ι // 0 < lam i } ↦ lam i.1) Dq =
      gaussianRateDistortion lam Dq := by
  rw [gaussianRateDistortion_def, gaussianRateDistortion_def,
    reverseWaterfillLevel_subtype_pos hlam Dq, reverseWaterfillRate_subtype_pos hlam]

/-- Restricting a nonnegative variance profile to `{ i : ι // 0 < lam i }` preserves
`gaussianDistortionRate` for every rate threshold `R : ℝ`. -/
theorem gaussianDistortionRate_subtype_pos {ι : Type*} [Fintype ι] {lam : ι → ℝ}
    [Fintype { i : ι // 0 < lam i }] (hlam : ∀ i, 0 ≤ lam i) (R : ℝ) :
    gaussianDistortionRate (fun i : { i : ι // 0 < lam i } ↦ lam i.1) R =
      gaussianDistortionRate lam R := by
  classical
  rw [gaussianDistortionRate_def, gaussianDistortionRate_def]
  split_ifs with hR
  · have hsplit := Fintype.sum_subtype_add_sum_subtype
      (fun i : ι ↦ 0 < lam i) (fun i : ι ↦ max 0 (lam i))
    have hzero : ∑ i : { i : ι // ¬ 0 < lam i }, max 0 (lam i.1) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hi : lam i.1 = 0 := le_antisymm (not_lt.mp i.2) (hlam i.1)
        simp [hi]
    rw [hzero, add_zero] at hsplit
    convert hsplit
  · have hset :
        { γ : ℝ | 0 < γ ∧ reverseWaterfillRate (fun i : { i : ι // 0 < lam i } ↦ lam i.1) γ ≤ R } =
          { γ : ℝ | 0 < γ ∧ reverseWaterfillRate lam γ ≤ R } := by
      ext γ
      simp only [Set.mem_ofPred_eq, reverseWaterfillRate_subtype_pos hlam]
    rw [hset]
    have hsInf_nonneg : 0 ≤ sInf { γ : ℝ | 0 < γ ∧ reverseWaterfillRate lam γ ≤ R } :=
      Real.sInf_nonneg fun _ hγ ↦ hγ.1.le
    exact reverseWaterfillDist_subtype_pos hlam hsInf_nonneg

/-- On an empty index type, `gaussianRateDistortion` vanishes for every distortion threshold. -/
@[simp]
theorem gaussianRateDistortion_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (lam : ι → ℝ) (Dq : ℝ) :
    gaussianRateDistortion lam Dq = 0 := by
  rw [gaussianRateDistortion_def, reverseWaterfillRate_def]
  simp

/-- On an empty index type, `gaussianDistortionRate` vanishes for every rate threshold. -/
@[simp]
theorem gaussianDistortionRate_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (lam : ι → ℝ) (R : ℝ) :
    gaussianDistortionRate lam R = 0 := by
  rw [gaussianDistortionRate_def, reverseWaterfillDist_def]
  split_ifs <;> simp

end WaterfillInvariance

/-! ### Remote-to-direct orthogonal reduction for squared Euclidean distortion -/

section RemoteMMSE

/-- Squared Euclidean distance on `Fin n → ℂ`:
`sqEuclideanDist n x y = ∑ i : Fin n, ‖x i - y i‖ ^ 2`. -/
def sqEuclideanDist (n : ℕ) (x y : Fin n → ℂ) : ℝ :=
  ∑ i : Fin n, ‖x i - y i‖ ^ 2

/-- Definitional unfolding of `InformationTheory.sqEuclideanDist`. -/
lemma sqEuclideanDist_def (n : ℕ) (x y : Fin n → ℂ) :
    sqEuclideanDist n x y = ∑ i : Fin n, ‖x i - y i‖ ^ 2 := rfl

/-- Evaluation of `InformationTheory.sqEuclideanDist`. -/
@[simp]
theorem sqEuclideanDist_apply (n : ℕ) (x y : Fin n → ℂ) :
    sqEuclideanDist n x y = ∑ i : Fin n, ‖x i - y i‖ ^ 2 := rfl

/-- `Function.uncurry (sqEuclideanDist n)` is Borel measurable on `(Fin n → ℂ) × (Fin n → ℂ)`. -/
@[fun_prop]
theorem measurable_sqEuclideanDist (n : ℕ) :
    Measurable (Function.uncurry (sqEuclideanDist n)) := by
  unfold Function.uncurry sqEuclideanDist
  fun_prop

private lemma norm_add_sq_complex (u v : ℂ) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (u.re * v.re + u.im * v.im) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
  ring

private lemma norm_add_sq_le_complex (u v : ℂ) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_complex, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply]
  nlinarith [sq_nonneg (u.re - v.re), sq_nonneg (u.im - v.im)]

private lemma snd_map_add_indep_eq {γ : Type*} [MeasurableSpace γ] {n : ℕ}
    (P_Y : Measure γ) [SFinite P_Y] (μ_err : Measure (Fin n → ℂ)) [IsProbabilityMeasure μ_err]
    {g : γ → Fin n → ℂ} (hg : Measurable g) :
    ((μ_err.prod P_Y).map (fun q ↦ (g q.2 + q.1, q.2))).snd = P_Y := by
  have hφ : Measurable (fun q : (Fin n → ℂ) × γ ↦ (g q.2 + q.1, q.2)) :=
    ((hg.comp measurable_snd).add measurable_fst).prodMk measurable_snd
  ext s hs
  rw [Measure.snd_apply hs, Measure.map_apply hφ (measurable_snd hs),
    show (fun q : (Fin n → ℂ) × γ ↦ (g q.2 + q.1, q.2)) ⁻¹' (Prod.snd ⁻¹' s) =
      Set.univ ×ˢ s from by ext ⟨e, y⟩; simp,
    Measure.prod_prod, measure_univ, one_mul]

private lemma remoteJointMeasure_add_indep_eq {γ : Type*} [MeasurableSpace γ] {n : ℕ}
    (P_Y : Measure γ) [IsProbabilityMeasure P_Y] {g : γ → Fin n → ℂ} (hg : Measurable g)
    (μ_err : Measure (Fin n → ℂ)) [IsProbabilityMeasure μ_err]
    (κ : ProbabilityTheory.Kernel γ (Fin n → ℂ)) [IsMarkovKernel κ] :
    remoteJointMeasure ((μ_err.prod P_Y).map (fun q ↦ (g q.2 + q.1, q.2))) κ =
      (μ_err.prod (P_Y ⊗ₘ κ)).map (fun w ↦ ((g w.2.1 + w.1, w.2.1), w.2.2)) := by
  let φ : (Fin n → ℂ) × γ → (Fin n → ℂ) × γ := fun q ↦ (g q.2 + q.1, q.2)
  let ψ : (Fin n → ℂ) × (γ × (Fin n → ℂ)) → ((Fin n → ℂ) × γ) × (Fin n → ℂ) :=
    fun w ↦ ((g w.2.1 + w.1, w.2.1), w.2.2)
  have hφ : Measurable φ := ((hg.comp measurable_snd).add measurable_fst).prodMk measurable_snd
  have hψ : Measurable ψ :=
    (((hg.comp (measurable_fst.comp measurable_snd)).add measurable_fst).prodMk
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [remoteJointMeasure_def, Measure.lintegral_compProd hf]
  simp_rw [ProbabilityTheory.Kernel.comap_apply]
  have hmeas_inner : Measurable fun p : (Fin n → ℂ) × γ ↦ ∫⁻ z, f (p, z) ∂(κ p.2) :=
    Measurable.lintegral_kernel_prod_right'
      (κ := κ.comap Prod.snd measurable_snd) hf
  rw [lintegral_map hmeas_inner hφ]
  have hmeas_prod :
      Measurable fun q : (Fin n → ℂ) × γ ↦ ∫⁻ z, f (φ q, z) ∂(κ q.2) :=
    hmeas_inner.comp hφ
  rw [lintegral_prod _ hmeas_prod.aemeasurable]
  have hmeas_psi : Measurable (f ∘ ψ) := hf.comp hψ
  conv_rhs =>
    rw [lintegral_map hf hψ, show (fun z ↦ f (ψ z)) = f ∘ ψ from rfl,
      lintegral_prod _ hmeas_psi.aemeasurable]
  refine lintegral_congr fun e ↦ ?_
  have hmeas_e : Measurable fun yz : γ × (Fin n → ℂ) ↦ f (ψ (e, yz)) :=
    hmeas_psi.comp (measurable_const.prodMk measurable_id)
  rw [show (fun yz : γ × (Fin n → ℂ) ↦ (f ∘ ψ) (e, yz)) = fun yz ↦ f (ψ (e, yz)) from rfl,
    Measure.lintegral_compProd hmeas_e]

private lemma integrable_sqEuclideanDist_remoteJointMeasure_iff
    {γ : Type*} [MeasurableSpace γ] {n : ℕ}
    (P_Y : Measure γ) [IsProbabilityMeasure P_Y] {g : γ → Fin n → ℂ} (hg : Measurable g)
    (μ_err : Measure (Fin n → ℂ)) [IsProbabilityMeasure μ_err]
    (herr_lp : ∀ i, MemLp (fun e ↦ e i) 2 μ_err) (herr_mean : ∀ i, ∫ e, e i ∂μ_err = 0)
    (κ : ProbabilityTheory.Kernel γ (Fin n → ℂ)) [IsMarkovKernel κ] :
    (Integrable (fun w ↦ sqEuclideanDist n w.1.1 w.2)
        (remoteJointMeasure ((μ_err.prod P_Y).map (fun q ↦ (g q.2 + q.1, q.2))) κ) ↔
      Integrable (fun w ↦ sqEuclideanDist n w.1 w.2)
        ((P_Y ⊗ₘ κ).map (Prod.map g id))) ∧
    (Integrable (fun w ↦ sqEuclideanDist n w.1 w.2) ((P_Y ⊗ₘ κ).map (Prod.map g id)) →
      ∫ w, sqEuclideanDist n w.1.1 w.2
          ∂(remoteJointMeasure ((μ_err.prod P_Y).map (fun q ↦ (g q.2 + q.1, q.2))) κ) =
        (∫ e, ∑ i : Fin n, ‖e i‖ ^ 2 ∂μ_err) +
          ∫ w, sqEuclideanDist n w.1 w.2 ∂((P_Y ⊗ₘ κ).map (Prod.map g id))) := by
  let Q : Measure (γ × (Fin n → ℂ)) := P_Y ⊗ₘ κ
  let ρ : Measure ((Fin n → ℂ) × (Fin n → ℂ)) := Q.map (Prod.map g id)
  let ψ : (Fin n → ℂ) × (γ × (Fin n → ℂ)) → ((Fin n → ℂ) × γ) × (Fin n → ℂ) :=
    fun w ↦ ((g w.2.1 + w.1, w.2.1), w.2.2)
  have hψ : Measurable ψ :=
    (((hg.comp (measurable_fst.comp measurable_snd)).add measurable_fst).prodMk
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
  have hrem_eq :
      remoteJointMeasure ((μ_err.prod P_Y).map (fun q ↦ (g q.2 + q.1, q.2))) κ =
        (μ_err.prod Q).map ψ :=
    remoteJointMeasure_add_indep_eq P_Y hg μ_err κ
  have herr_sq_int : ∀ i : Fin n, Integrable (fun e : Fin n → ℂ ↦ ‖e i‖ ^ 2) μ_err :=
    fun i ↦ (herr_lp i).norm.integrable_sq
  have herr_re_int : ∀ i : Fin n, Integrable (fun e : Fin n → ℂ ↦ (e i).re) μ_err :=
    fun i ↦ ((herr_lp i).integrable one_le_two).re
  have herr_im_int : ∀ i : Fin n, Integrable (fun e : Fin n → ℂ ↦ (e i).im) μ_err :=
    fun i ↦ ((herr_lp i).integrable one_le_two).im
  have herr_re_zero : ∀ i : Fin n, ∫ e : Fin n → ℂ, (e i).re ∂μ_err = 0 := fun i ↦ by
    rw [← RCLike.re_eq_complex_re, integral_re ((herr_lp i).integrable one_le_two),
      herr_mean i, RCLike.zero_re]
  have herr_im_zero : ∀ i : Fin n, ∫ e : Fin n → ℂ, (e i).im ∂μ_err = 0 := fun i ↦ by
    rw [← RCLike.im_eq_complex_im, integral_im ((herr_lp i).integrable one_le_two),
      herr_mean i, RCLike.zero_im]
  have hmeas_g : ∀ i : Fin n, Measurable fun yz : γ × (Fin n → ℂ) ↦ g yz.1 i :=
    fun i ↦ (measurable_pi_apply i).comp (hg.comp measurable_fst)
  have hmeas_z : ∀ i : Fin n, Measurable fun yz : γ × (Fin n → ℂ) ↦ yz.2 i :=
    fun i ↦ (measurable_pi_apply i).comp measurable_snd
  have hmeas_diff : ∀ i : Fin n,
      Measurable fun yz : γ × (Fin n → ℂ) ↦ g yz.1 i - yz.2 i :=
    fun i ↦ (hmeas_g i).sub (hmeas_z i)
  have hmeas_err : ∀ i : Fin n, Measurable fun e : Fin n → ℂ ↦ e i :=
    fun i ↦ measurable_pi_apply i
  have hint_ρ_iff :
      Integrable (fun w ↦ sqEuclideanDist n w.1 w.2) ρ ↔
        Integrable (fun yz : γ × (Fin n → ℂ) ↦ ∑ i : Fin n, ‖g yz.1 i - yz.2 i‖ ^ 2) Q := by
    dsimp only [ρ]
    rw [integrable_map_measure (g := fun w : (Fin n → ℂ) × (Fin n → ℂ) ↦ sqEuclideanDist n w.1 w.2)
      ((measurable_sqEuclideanDist n).comp
        (measurable_fst.prodMk measurable_snd)).aestronglyMeasurable
      (hg.prodMap measurable_id).aemeasurable]
    rfl
  have hint_rem_iff :
      Integrable (fun w ↦ sqEuclideanDist n w.1.1 w.2) (remoteJointMeasure
          ((μ_err.prod P_Y).map (fun q ↦ (g q.2 + q.1, q.2))) κ) ↔
        Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
          ∑ i : Fin n, ‖(g w.2.1 i - w.2.2 i) + w.1 i‖ ^ 2) (μ_err.prod Q) := by
    rw [hrem_eq]
    have hmem_iff := integrable_map_measure (μ := μ_err.prod Q)
      (g := fun w : ((Fin n → ℂ) × γ) × (Fin n → ℂ) ↦ sqEuclideanDist n w.1.1 w.2)
      ((measurable_sqEuclideanDist n).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
      hψ.aemeasurable
    refine hmem_iff.trans (integrable_congr (ae_of_all _ fun w ↦ ?_))
    simp only [Function.comp_apply, ψ, sqEuclideanDist_apply, Pi.add_apply, add_sub_right_comm]
  have hsnd_prod : (μ_err.prod Q).map Prod.snd = Q := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hiff :
      Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
          ∑ i : Fin n, ‖(g w.2.1 i - w.2.2 i) + w.1 i‖ ^ 2) (μ_err.prod Q) ↔
        Integrable (fun yz : γ × (Fin n → ℂ) ↦ ∑ i : Fin n, ‖g yz.1 i - yz.2 i‖ ^ 2) Q := by
    constructor
    · intro hsum
      refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
      have hterm : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
          ‖(g w.2.1 i - w.2.2 i) + w.1 i‖ ^ 2) (μ_err.prod Q) := by
        refine hsum.mono' (((((hmeas_diff i).comp measurable_snd).add
          ((hmeas_err i).comp measurable_fst)).norm.pow_const 2).aestronglyMeasurable)
          (ae_of_all _ fun w ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖(g w.2.1 j - w.2.2 j) + w.1 j‖)
          (Finset.mem_univ i)
      have herr_w : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦ ‖w.1 i‖ ^ 2)
          (μ_err.prod Q) := by
        simpa using (herr_sq_int i).mul_prod (integrable_const (1 : ℝ) : Integrable _ Q)
      have hdiff_w : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
          ‖g w.2.1 i - w.2.2 i‖ ^ 2) (μ_err.prod Q) := by
        refine ((hterm.const_mul 2).add (herr_w.const_mul 2)).mono'
          ((((hmeas_diff i).comp measurable_snd).norm.pow_const 2).aestronglyMeasurable)
          (ae_of_all _ fun w ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hle := norm_add_sq_le_complex ((g w.2.1 i - w.2.2 i) + w.1 i) (-w.1 i)
        simpa [add_assoc, norm_neg] using hle
      rw [← hsnd_prod, integrable_map_measure
        ((hmeas_diff i).norm.pow_const 2).aestronglyMeasurable measurable_snd.aemeasurable]
      exact hdiff_w
    · intro hsum
      refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
      have hterm : Integrable (fun yz : γ × (Fin n → ℂ) ↦ ‖g yz.1 i - yz.2 i‖ ^ 2) Q := by
        refine hsum.mono' ((hmeas_diff i).norm.pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun yz ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖g yz.1 j - yz.2 j‖) (Finset.mem_univ i)
      have hdiff_w : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
          ‖g w.2.1 i - w.2.2 i‖ ^ 2) (μ_err.prod Q) := by
        simpa using (integrable_const (1 : ℝ) : Integrable _ μ_err).mul_prod hterm
      have herr_w : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦ ‖w.1 i‖ ^ 2)
          (μ_err.prod Q) := by
        simpa using (herr_sq_int i).mul_prod (integrable_const (1 : ℝ) : Integrable _ Q)
      refine ((hdiff_w.const_mul 2).add (herr_w.const_mul 2)).mono'
        (((((hmeas_diff i).comp measurable_snd).add
          ((hmeas_err i).comp measurable_fst)).norm.pow_const 2).aestronglyMeasurable)
        (ae_of_all _ fun w ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact norm_add_sq_le_complex (g w.2.1 i - w.2.2 i) (w.1 i)
  refine ⟨hint_rem_iff.trans (hiff.trans hint_ρ_iff.symm), fun hρ_int ↦ ?_⟩
  have hQ_int : Integrable (fun yz : γ × (Fin n → ℂ) ↦ ∑ i : Fin n, ‖g yz.1 i - yz.2 i‖ ^ 2) Q :=
    hint_ρ_iff.mp hρ_int
  have hQ_term : ∀ i : Fin n,
      Integrable (fun yz : γ × (Fin n → ℂ) ↦ ‖g yz.1 i - yz.2 i‖ ^ 2) Q := fun i ↦ by
    refine hQ_int.mono' ((hmeas_diff i).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun yz ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖g yz.1 j - yz.2 j‖) (Finset.mem_univ i)
  have hQ_lp : ∀ i : Fin n, MemLp (fun yz : γ × (Fin n → ℂ) ↦ g yz.1 i - yz.2 i) 2 Q :=
    fun i ↦ (memLp_two_iff_integrable_sq_norm (hmeas_diff i).aestronglyMeasurable).mpr (hQ_term i)
  have hQ_re : ∀ i : Fin n, Integrable (fun yz : γ × (Fin n → ℂ) ↦ (g yz.1 i - yz.2 i).re) Q :=
    fun i ↦ ((hQ_lp i).integrable one_le_two).re
  have hQ_im : ∀ i : Fin n, Integrable (fun yz : γ × (Fin n → ℂ) ↦ (g yz.1 i - yz.2 i).im) Q :=
    fun i ↦ ((hQ_lp i).integrable one_le_two).im
  rw [hrem_eq, integral_map
    (f := fun w : ((Fin n → ℂ) × γ) × (Fin n → ℂ) ↦ sqEuclideanDist n w.1.1 w.2)
    hψ.aemeasurable
    ((measurable_sqEuclideanDist n).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable]
  have hψ_eq :
      (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦ sqEuclideanDist n (ψ w).1.1 (ψ w).2) =
        fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
          ∑ i : Fin n, (‖g w.2.1 i - w.2.2 i‖ ^ 2 + ‖w.1 i‖ ^ 2 +
            2 * ((g w.2.1 i - w.2.2 i).re * (w.1 i).re +
              (g w.2.1 i - w.2.2 i).im * (w.1 i).im)) := by
    ext w
    simp only [ψ, sqEuclideanDist_apply, Pi.add_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_sub_right_comm, norm_add_sq_complex]
  rw [hψ_eq]
  have hterm_int : ∀ i : Fin n, Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
      ‖g w.2.1 i - w.2.2 i‖ ^ 2 + ‖w.1 i‖ ^ 2 +
        2 * ((g w.2.1 i - w.2.2 i).re * (w.1 i).re +
          (g w.2.1 i - w.2.2 i).im * (w.1 i).im)) (μ_err.prod Q) := fun i ↦ by
    have h1 : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
        ‖g w.2.1 i - w.2.2 i‖ ^ 2) (μ_err.prod Q) := by
      simpa using (integrable_const (1 : ℝ) : Integrable _ μ_err).mul_prod (hQ_term i)
    have h2 : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦ ‖w.1 i‖ ^ 2)
        (μ_err.prod Q) := by
      simpa using (herr_sq_int i).mul_prod (integrable_const (1 : ℝ) : Integrable _ Q)
    have h3 : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
        (g w.2.1 i - w.2.2 i).re * (w.1 i).re) (μ_err.prod Q) := by
      simpa only [mul_comm] using (herr_re_int i).mul_prod (hQ_re i)
    have h4 : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
        (g w.2.1 i - w.2.2 i).im * (w.1 i).im) (μ_err.prod Q) := by
      simpa only [mul_comm] using (herr_im_int i).mul_prod (hQ_im i)
    exact (h1.add h2).add ((h3.add h4).const_mul 2)
  rw [integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
  have hterm_eval : ∀ i : Fin n,
      (∫ w : (Fin n → ℂ) × (γ × (Fin n → ℂ)),
        (‖g w.2.1 i - w.2.2 i‖ ^ 2 + ‖w.1 i‖ ^ 2 +
          2 * ((g w.2.1 i - w.2.2 i).re * (w.1 i).re +
            (g w.2.1 i - w.2.2 i).im * (w.1 i).im)) ∂(μ_err.prod Q)) =
        (∫ e : Fin n → ℂ, ‖e i‖ ^ 2 ∂μ_err) +
          ∫ yz : γ × (Fin n → ℂ), ‖g yz.1 i - yz.2 i‖ ^ 2 ∂Q := fun i ↦ by
    have h1 : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
        ‖g w.2.1 i - w.2.2 i‖ ^ 2) (μ_err.prod Q) := by
      simpa using (integrable_const (1 : ℝ) : Integrable _ μ_err).mul_prod (hQ_term i)
    have h2 : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦ ‖w.1 i‖ ^ 2)
        (μ_err.prod Q) := by
      simpa using (herr_sq_int i).mul_prod (integrable_const (1 : ℝ) : Integrable _ Q)
    have h3 : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
        (w.1 i).re * (g w.2.1 i - w.2.2 i).re) (μ_err.prod Q) :=
      (herr_re_int i).mul_prod (hQ_re i)
    have h4 : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
        (w.1 i).im * (g w.2.1 i - w.2.2 i).im) (μ_err.prod Q) :=
      (herr_im_int i).mul_prod (hQ_im i)
    have h3' : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
        (g w.2.1 i - w.2.2 i).re * (w.1 i).re) (μ_err.prod Q) := by
      simpa only [mul_comm] using h3
    have h4' : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
        (g w.2.1 i - w.2.2 i).im * (w.1 i).im) (μ_err.prod Q) := by
      simpa only [mul_comm] using h4
    have h12 : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
        ‖g w.2.1 i - w.2.2 i‖ ^ 2 + ‖w.1 i‖ ^ 2) (μ_err.prod Q) := h1.add h2
    have h34 : Integrable (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
        2 * ((g w.2.1 i - w.2.2 i).re * (w.1 i).re +
          (g w.2.1 i - w.2.2 i).im * (w.1 i).im)) (μ_err.prod Q) :=
      (h3'.add h4').const_mul 2
    have h3_eq : (∫ w : (Fin n → ℂ) × (γ × (Fin n → ℂ)),
        (g w.2.1 i - w.2.2 i).re * (w.1 i).re ∂(μ_err.prod Q)) = 0 := by
      have hcomm :
          (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
            (g w.2.1 i - w.2.2 i).re * (w.1 i).re) =
            fun w ↦ (w.1 i).re * (g w.2.1 i - w.2.2 i).re := by ext w; ring
      rw [hcomm, integral_prod_mul (f := fun e : Fin n → ℂ ↦ (e i).re)
        (g := fun yz : γ × (Fin n → ℂ) ↦ (g yz.1 i - yz.2 i).re), herr_re_zero i, zero_mul]
    have h4_eq : (∫ w : (Fin n → ℂ) × (γ × (Fin n → ℂ)),
        (g w.2.1 i - w.2.2 i).im * (w.1 i).im ∂(μ_err.prod Q)) = 0 := by
      have hcomm :
          (fun w : (Fin n → ℂ) × (γ × (Fin n → ℂ)) ↦
            (g w.2.1 i - w.2.2 i).im * (w.1 i).im) =
            fun w ↦ (w.1 i).im * (g w.2.1 i - w.2.2 i).im := by ext w; ring
      rw [hcomm, integral_prod_mul (f := fun e : Fin n → ℂ ↦ (e i).im)
        (g := fun yz : γ × (Fin n → ℂ) ↦ (g yz.1 i - yz.2 i).im), herr_im_zero i, zero_mul]
    have h1_eq : (∫ w : (Fin n → ℂ) × (γ × (Fin n → ℂ)),
        ‖g w.2.1 i - w.2.2 i‖ ^ 2 ∂(μ_err.prod Q)) =
        ∫ yz : γ × (Fin n → ℂ), ‖g yz.1 i - yz.2 i‖ ^ 2 ∂Q := by
      simpa using integral_prod_mul (f := fun _ : Fin n → ℂ ↦ (1 : ℝ))
        (g := fun yz : γ × (Fin n → ℂ) ↦ ‖g yz.1 i - yz.2 i‖ ^ 2) (μ := μ_err) (ν := Q)
    have h2_eq : (∫ w : (Fin n → ℂ) × (γ × (Fin n → ℂ)), ‖w.1 i‖ ^ 2 ∂(μ_err.prod Q)) =
        ∫ e : Fin n → ℂ, ‖e i‖ ^ 2 ∂μ_err := by
      simpa using integral_prod_mul (f := fun e : Fin n → ℂ ↦ ‖e i‖ ^ 2)
        (g := fun _ : γ × (Fin n → ℂ) ↦ (1 : ℝ)) (μ := μ_err) (ν := Q)
    rw [integral_add h12 h34, integral_add h1 h2, integral_const_mul, integral_add h3' h4',
      h1_eq, h2_eq, h3_eq, h4_eq]
    ring
  simp_rw [hterm_eval, Finset.sum_add_distrib,
    ← integral_finsetSum Finset.univ fun i _ ↦ herr_sq_int i]
  congr 1
  rw [integral_map (f := fun w : (Fin n → ℂ) × (Fin n → ℂ) ↦ sqEuclideanDist n w.1 w.2)
    (hg.prodMap measurable_id).aemeasurable
    ((measurable_sqEuclideanDist n).comp
      (measurable_fst.prodMk measurable_snd)).aestronglyMeasurable,
    ← integral_finsetSum Finset.univ fun i _ ↦ hQ_term i]
  rfl

private lemma exists_kernel_comap_eq {γ : Type*} [MeasurableSpace γ] {n : ℕ}
    (P_Y : Measure γ) [IsProbabilityMeasure P_Y] {g : γ → Fin n → ℂ} (hg : Measurable g)
    (ρ : Measure ((Fin n → ℂ) × (Fin n → ℂ))) [IsProbabilityMeasure ρ]
    (hfst : ρ.fst = P_Y.map g) :
    ∃ κ : ProbabilityTheory.Kernel γ (Fin n → ℂ), IsMarkovKernel κ ∧
      (P_Y ⊗ₘ κ).map (Prod.map g id) = ρ ∧
      mutualInfo (P_Y ⊗ₘ κ) = mutualInfo ρ := by
  let κ : ProbabilityTheory.Kernel γ (Fin n → ℂ) := ρ.condKernel.comap g hg
  have hκ : IsMarkovKernel κ := inferInstance
  have hmap : (P_Y ⊗ₘ κ).map (Prod.map g id) = ρ := by
    refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    rw [lintegral_map hf (hg.prodMap measurable_id),
      show (fun x ↦ f (Prod.map g id x)) = f ∘ Prod.map g id from rfl,
      Measure.lintegral_compProd (hf.comp (hg.prodMap measurable_id))]
    simp_rw [κ, ProbabilityTheory.Kernel.comap_apply, Function.comp_apply, Prod.map_apply, id_eq]
    have hmeas : Measurable fun x : Fin n → ℂ ↦ ∫⁻ z, f (x, z) ∂(ρ.condKernel x) :=
      Measurable.lintegral_kernel_prod_right' hf
    rw [← lintegral_map hmeas hg, ← hfst, ← Measure.lintegral_compProd hf,
      ρ.disintegrate ρ.condKernel]
  refine ⟨κ, hκ, hmap, ?_⟩
  let ν₂ : Measure (Fin n → ℂ) := (P_Y ⊗ₘ κ).snd
  have hν₂ : ρ.snd = ν₂ := by
    dsimp only [ν₂]
    rw [← hmap, Measure.snd, Measure.map_map measurable_snd (hg.prodMap measurable_id)]
    rfl
  have hmi_left : mutualInfo (P_Y ⊗ₘ κ) = ∫⁻ x, klDiv (ρ.condKernel x) ν₂ ∂(P_Y.map g) := by
    rw [mutualInfo_def, Measure.fst_compProd, ← Measure.compProd_const]
    have hconst : ProbabilityTheory.Kernel.const γ ν₂ =
        (ProbabilityTheory.Kernel.const (Fin n → ℂ) ν₂).comap g hg := rfl
    rw [hconst, TauCeti.klDiv_compProd_right]
    simp_rw [κ, ProbabilityTheory.Kernel.comap_apply]
    exact (lintegral_map
      (ProbabilityTheory.Kernel.measurable_klDiv ρ.condKernel
        (ProbabilityTheory.Kernel.const (Fin n → ℂ) ν₂)) hg).symm
  have hmi_right : mutualInfo ρ = ∫⁻ x, klDiv (ρ.condKernel x) ν₂ ∂(P_Y.map g) := by
    have hdis : ρ.fst ⊗ₘ ρ.condKernel = ρ := ρ.disintegrate ρ.condKernel
    rw [mutualInfo_def, ← hν₂]
    conv_lhs => rw [← hdis]
    rw [← Measure.compProd_const, Measure.fst_compProd, TauCeti.klDiv_compProd_right, hdis, hfst]
    rfl
  exact hmi_left.trans hmi_right.symm

private lemma integrable_sqEuclideanDist_prod_dirac {n : ℕ}
    (μ : Measure (Fin n → ℂ)) [IsProbabilityMeasure μ]
    (hμ : ∀ i, MemLp (fun x ↦ x i) 2 μ) :
    Integrable (fun w : (Fin n → ℂ) × (Fin n → ℂ) ↦ sqEuclideanDist n w.1 w.2)
      (μ.prod (Measure.dirac 0)) := by
  rw [Measure.prod_dirac 0]
  have hmeas : Measurable fun x : Fin n → ℂ ↦ (x, (0 : Fin n → ℂ)) :=
    measurable_id.prodMk measurable_const
  refine (integrable_map_measure
    (g := fun w : (Fin n → ℂ) × (Fin n → ℂ) ↦ sqEuclideanDist n w.1 w.2)
    ((measurable_sqEuclideanDist n).comp
      (measurable_fst.prodMk measurable_snd)).aestronglyMeasurable
    hmeas.aemeasurable).mpr ?_
  have hfn : ((fun w : (Fin n → ℂ) × (Fin n → ℂ) ↦ sqEuclideanDist n w.1 w.2) ∘
      fun x : Fin n → ℂ ↦ (x, (0 : Fin n → ℂ))) = fun x : Fin n → ℂ ↦ ∑ i : Fin n, ‖x i‖ ^ 2 := by
    ext x
    simp [sqEuclideanDist_apply]
  rw [hfn]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hμ i).norm.integrable_sq

/-- **Remote-to-direct orthogonal reduction for information rate-distortion**: when the source
decomposes as $X = g(Y) + E$ with $E \perp Y$, $\mathbb{E}[E] = 0$, and
$D_{\mathrm{mmse}} = \mathbb{E}[\|E\|^2]$, the remote information rate-distortion function of
$(X, Y)$ at threshold $D$ equals the direct information rate-distortion function of $g(Y)$ at
threshold $D - D_{\mathrm{mmse}}$. -/
theorem remoteInfoRateDistortion_eq_infoRateDistortion_add_indep
    {γ : Type*} [MeasurableSpace γ] {n : ℕ} (P_Y : Measure γ) [IsProbabilityMeasure P_Y]
    {g : γ → Fin n → ℂ} (hg : Measurable g)
    (μ_err : Measure (Fin n → ℂ)) [IsProbabilityMeasure μ_err]
    (herr_lp : ∀ i, MemLp (fun e ↦ e i) 2 μ_err) (herr_mean : ∀ i, ∫ e, e i ∂μ_err = 0)
    (D : ℝ) :
    remoteInfoRateDistortion ((μ_err.prod P_Y).map (fun q ↦ (g q.2 + q.1, q.2)))
        (sqEuclideanDist n) D =
      infoRateDistortion (P_Y.map g) (sqEuclideanDist n)
        (D - ∫ e, ∑ i : Fin n, ‖e i‖ ^ 2 ∂μ_err) := by
  let P : Measure ((Fin n → ℂ) × γ) := (μ_err.prod P_Y).map (fun q ↦ (g q.2 + q.1, q.2))
  let D_mmse : ℝ := ∫ e, ∑ i : Fin n, ‖e i‖ ^ 2 ∂μ_err
  have hPsnd : P.snd = P_Y := snd_map_add_indep_eq P_Y μ_err hg
  rw [remoteInfoRateDistortion_def, infoRateDistortion_def]
  refine le_antisymm ?_ ?_
  · refine le_sInf fun r ⟨ρ, hρ, hfst, hint, hle, h_eq⟩ ↦ ?_
    obtain ⟨κ, hκ, hmap, hmi⟩ := exists_kernel_comap_eq P_Y hg ρ hfst
    have hbridge := integrable_sqEuclideanDist_remoteJointMeasure_iff
      P_Y hg μ_err herr_lp herr_mean κ
    rw [hmap] at hbridge
    refine sInf_le ⟨κ, hκ, hbridge.1.mpr hint, ?_, h_eq.trans (by rw [hPsnd, hmi])⟩
    rw [hbridge.2 hint]
    linarith
  · refine le_sInf fun r ⟨κ, hκ, hint, hle, h_eq⟩ ↦ ?_
    have hbridge := integrable_sqEuclideanDist_remoteJointMeasure_iff
      P_Y hg μ_err herr_lp herr_mean κ
    have hint_ρ : Integrable (fun w ↦ sqEuclideanDist n w.1 w.2)
        ((P_Y ⊗ₘ κ).map (Prod.map g id)) := hbridge.1.mp hint
    have hfst_ρ : ((P_Y ⊗ₘ κ).map (Prod.map g id)).fst = P_Y.map g := by
      rw [Measure.fst, Measure.map_map measurable_fst (hg.prodMap measurable_id),
        show Prod.fst ∘ Prod.map g id = g ∘ Prod.fst from rfl,
        ← Measure.map_map hg measurable_fst, ← Measure.fst, Measure.fst_compProd]
    refine sInf_le_of_le ⟨(P_Y ⊗ₘ κ).map (Prod.map g id), inferInstance, hfst_ρ, hint_ρ, ?_, rfl⟩ ?_
    · have heq := hbridge.2 hint_ρ
      linarith
    · rw [h_eq, hPsnd]
      exact mutualInfo_map_prodMap_le (P_Y ⊗ₘ κ) hg measurable_id

/-- **Remote-to-direct orthogonal reduction for information distortion-rate**: when
$X = g(Y) + E$ with $E \perp Y$, $\mathbb{E}[E] = 0$, and $D_{\mathrm{mmse}} = \mathbb{E}[\|E\|^2]$,
the remote information distortion-rate function at rate $R$ equals $D_{\mathrm{mmse}}$ plus the
direct information distortion-rate function of $g(Y)$ at rate $R$. -/
theorem remoteInfoDistortionRate_eq_infoDistortionRate_add_indep
    {γ : Type*} [MeasurableSpace γ] {n : ℕ} (P_Y : Measure γ) [IsProbabilityMeasure P_Y]
    {g : γ → Fin n → ℂ} (hg : Measurable g) (hg_lp : ∀ i, MemLp (fun y ↦ g y i) 2 P_Y)
    (μ_err : Measure (Fin n → ℂ)) [IsProbabilityMeasure μ_err]
    (herr_lp : ∀ i, MemLp (fun e ↦ e i) 2 μ_err) (herr_mean : ∀ i, ∫ e, e i ∂μ_err = 0)
    (R : ℝ) :
    remoteInfoDistortionRate ((μ_err.prod P_Y).map (fun q ↦ (g q.2 + q.1, q.2)))
        (sqEuclideanDist n) R =
      (∫ e, ∑ i : Fin n, ‖e i‖ ^ 2 ∂μ_err) +
        infoDistortionRate (P_Y.map g) (sqEuclideanDist n) R := by
  let P : Measure ((Fin n → ℂ) × γ) := (μ_err.prod P_Y).map (fun q ↦ (g q.2 + q.1, q.2))
  let D_mmse : ℝ := ∫ e, ∑ i : Fin n, ‖e i‖ ^ 2 ∂μ_err
  have hPsnd : P.snd = P_Y := snd_map_add_indep_eq P_Y μ_err hg
  have hg_map_lp : ∀ i, MemLp (fun x : Fin n → ℂ ↦ x i) 2 (P_Y.map g) := fun i ↦
    (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable hg.aemeasurable).mpr
      (hg_lp i)
  let κ₀ : ProbabilityTheory.Kernel γ (Fin n → ℂ) :=
    ProbabilityTheory.Kernel.const γ (Measure.dirac 0)
  have hκ₀_map : (P_Y ⊗ₘ κ₀).map (Prod.map g id) = (P_Y.map g).prod (Measure.dirac 0) := by
    rw [Measure.compProd_const, ← Measure.map_prod_map _ _ hg measurable_id, Measure.map_id]
  have hκ₀_int : Integrable (fun w ↦ sqEuclideanDist n w.1.1 w.2) (remoteJointMeasure P κ₀) :=
    (integrable_sqEuclideanDist_remoteJointMeasure_iff P_Y hg μ_err herr_lp herr_mean κ₀).1.mpr
      (hκ₀_map ▸ integrable_sqEuclideanDist_prod_dirac (P_Y.map g) hg_map_lp)
  have hκ₀_mi : mutualInfo (P.snd ⊗ₘ κ₀) ≤ ENNReal.ofReal R := by
    rw [hPsnd, Measure.compProd_const, mutualInfo_prod]
    exact bot_le
  let S_rem : Set ℝ := { D : ℝ | ∃ κ : ProbabilityTheory.Kernel γ (Fin n → ℂ),
    IsMarkovKernel κ ∧ Integrable (fun z : ((Fin n → ℂ) × γ) × (Fin n → ℂ) ↦
      sqEuclideanDist n z.1.1 z.2) (remoteJointMeasure P κ) ∧
    mutualInfo (P.snd ⊗ₘ κ) ≤ ENNReal.ofReal R ∧
    D = ∫ z : ((Fin n → ℂ) × γ) × (Fin n → ℂ),
      sqEuclideanDist n z.1.1 z.2 ∂(remoteJointMeasure P κ) }
  let S_dir : Set ℝ := { D : ℝ | ∃ ρ : Measure ((Fin n → ℂ) × (Fin n → ℂ)),
    IsProbabilityMeasure ρ ∧ ρ.fst = P_Y.map g ∧
    Integrable (fun z ↦ sqEuclideanDist n z.1 z.2) ρ ∧
    mutualInfo ρ ≤ ENNReal.ofReal R ∧ D = ∫ z, sqEuclideanDist n z.1 z.2 ∂ρ }
  have hS_rem_ne : S_rem.Nonempty := ⟨_, κ₀, inferInstance, hκ₀_int, hκ₀_mi, rfl⟩
  have hS_rem_bdd : BddBelow S_rem := ⟨0, fun _ ⟨_, _, _, _, h_eq⟩ ↦
    h_eq ▸ integral_nonneg fun w ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩
  have hS_dir_bdd : BddBelow S_dir := ⟨0, fun _ ⟨ρ, _, _, _, _, h_eq⟩ ↦
    h_eq ▸ integral_nonneg fun w ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩
  rw [remoteInfoDistortionRate_def, infoDistortionRate_def]
  change sInf S_rem = D_mmse + sInf S_dir
  refine le_antisymm ?_ ?_
  · have hle_dir : sInf S_rem - D_mmse ≤ sInf S_dir := by
      refine le_csInf ⟨_, (P_Y.map g).prod (Measure.dirac 0), inferInstance, by simp,
        integrable_sqEuclideanDist_prod_dirac (P_Y.map g) hg_map_lp, by simp, rfl⟩ ?_
      rintro D' ⟨ρ, hρ, hfst, hint, hmi, rfl⟩
      obtain ⟨κ, hκ, hmap, hmi_eq⟩ := exists_kernel_comap_eq P_Y hg ρ hfst
      have hbridge := integrable_sqEuclideanDist_remoteJointMeasure_iff
        P_Y hg μ_err herr_lp herr_mean κ
      rw [hmap] at hbridge
      have hmem : D_mmse + ∫ z, sqEuclideanDist n z.1 z.2 ∂ρ ∈ S_rem :=
        ⟨κ, hκ, hbridge.1.mpr hint, by rwa [hPsnd, hmi_eq], (hbridge.2 hint).symm⟩
      linarith [csInf_le hS_rem_bdd hmem]
    linarith
  · have hle_rem : D_mmse + sInf S_dir ≤ sInf S_rem := by
      refine le_csInf hS_rem_ne ?_
      rintro D ⟨κ, hκ, hint, hmi, rfl⟩
      have hbridge := integrable_sqEuclideanDist_remoteJointMeasure_iff
        P_Y hg μ_err herr_lp herr_mean κ
      have hint_ρ : Integrable (fun w ↦ sqEuclideanDist n w.1 w.2)
          ((P_Y ⊗ₘ κ).map (Prod.map g id)) := hbridge.1.mp hint
      have hfst_ρ : ((P_Y ⊗ₘ κ).map (Prod.map g id)).fst = P_Y.map g := by
        rw [Measure.fst, Measure.map_map measurable_fst (hg.prodMap measurable_id),
          show Prod.fst ∘ Prod.map g id = g ∘ Prod.fst from rfl,
          ← Measure.map_map hg measurable_fst, ← Measure.fst, Measure.fst_compProd]
      have hmi_ρ : mutualInfo ((P_Y ⊗ₘ κ).map (Prod.map g id)) ≤ ENNReal.ofReal R := by
        rw [hPsnd] at hmi
        exact (mutualInfo_map_prodMap_le (P_Y ⊗ₘ κ) hg measurable_id).trans hmi
      have hmem : ∫ z, sqEuclideanDist n z.1 z.2 ∂((P_Y ⊗ₘ κ).map (Prod.map g id)) ∈ S_dir :=
        ⟨(P_Y ⊗ₘ κ).map (Prod.map g id), inferInstance, hfst_ρ, hint_ρ, hmi_ρ, rfl⟩
      have hinf_le := csInf_le hS_dir_bdd hmem
      linarith [hbridge.2 hint_ρ]
    exact hle_rem

end RemoteMMSE

/-! ### Real 1D Gaussian rate-distortion and coordinate-splitting tensorization -/

section RealGaussianAndTensorization

private lemma exists_coupling_gaussianReal_eq {v : ℝ≥0} (hv : v ≠ 0) {Dq : ℝ}
    (hDq0 : 0 < Dq) (hDq : Dq < v) :
    ∃ ρ : Measure (ℝ × ℝ), IsProbabilityMeasure ρ ∧ ρ.fst = gaussianReal 0 v ∧
      Integrable (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2) ρ ∧
      (∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂ρ) = Dq ∧
      mutualInfo ρ = ENNReal.ofReal (2⁻¹ * Real.log ((v : ℝ) / Dq)) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let α : ℝ := 1 - Dq / v
  have hα_pos : 0 < α := sub_pos.mpr ((div_lt_one hv_pos).mpr hDq)
  let v_N : ℝ≥0 := (α * Dq).toNNReal
  have hv_N_coe : (v_N : ℝ) = α * Dq := Real.coe_toNNReal _ (mul_pos hα_pos hDq0).le
  have hv_N_ne : v_N ≠ 0 := (Real.toNNReal_pos.mpr (mul_pos hα_pos hDq0)).ne'
  let v_Y : ℝ≥0 := (α * v).toNNReal
  have hv_Y_coe : (v_Y : ℝ) = α * v := Real.coe_toNNReal _ (mul_pos hα_pos hv_pos).le
  have hv_Y_ne : v_Y ≠ 0 := (Real.toNNReal_pos.mpr (mul_pos hα_pos hv_pos)).ne'
  let κ : ProbabilityTheory.Kernel ℝ ℝ :=
    ⟨fun x ↦ gaussianReal (α * x) v_N,
      measurable_gaussianReal.comp ((measurable_const.mul measurable_id).prodMk measurable_const)⟩
  have hκ : IsMarkovKernel κ := ⟨fun x ↦ show IsProbabilityMeasure (gaussianReal (α * x) v_N) from
    inferInstance⟩
  let ρ : Measure (ℝ × ℝ) := (gaussianReal 0 v) ⊗ₘ κ
  have hfst : ρ.fst = gaussianReal 0 v := @Measure.fst_compProd _ _ _ _ _ _ κ hκ
  have hsnd : ρ.snd = gaussianReal 0 v_Y := by
    have hconv :
        ((gaussianReal 0 v).prod (gaussianReal 0 v_N)).map (fun p : ℝ × ℝ ↦ α * p.1 + p.2) =
          gaussianReal 0 v_Y := by
      have h1 :
          ((gaussianReal 0 v).prod (gaussianReal 0 v_N)).map (fun p : ℝ × ℝ ↦ α * p.1 + p.2) =
            ((gaussianReal 0 v).map (fun x : ℝ ↦ α * x)) ∗ (gaussianReal 0 v_N) := by
        rw [Measure.conv]
        conv_rhs =>
          rw [← Measure.map_id (μ := gaussianReal 0 v_N),
            Measure.map_prod_map (gaussianReal 0 v) (gaussianReal 0 v_N)
              (measurable_const_mul α) measurable_id,
            Measure.map_map (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2)
              ((measurable_const_mul α).prodMap measurable_id)]
        rfl
      rw [h1, gaussianReal_map_const_mul, mul_zero, gaussianReal_conv_gaussianReal, zero_add]
      congr 1
      apply NNReal.coe_injective
      push_cast
      rw [hv_N_coe, hv_Y_coe]
      dsimp only [α]
      field_simp [hv_pos.ne']
      ring
    rw [← hconv]
    refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    rw [Measure.snd, lintegral_map hf measurable_snd,
      show (fun a : ℝ × ℝ ↦ f a.2) = f ∘ Prod.snd from rfl,
      Measure.lintegral_compProd (hf.comp measurable_snd),
      lintegral_map hf (by fun_prop),
      show (fun p : ℝ × ℝ ↦ f (α * p.1 + p.2)) = f ∘ (fun p : ℝ × ℝ ↦ α * p.1 + p.2) from rfl,
      lintegral_prod _ (hf.comp (by fun_prop)).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    have hmap_x : (gaussianReal 0 v_N).map (fun n : ℝ ↦ α * x + n) = gaussianReal (α * x) v_N := by
      simpa [add_comm] using gaussianReal_map_const_add (μ := 0) (v := v_N) (α * x)
    have hκx : κ x = gaussianReal (α * x) v_N := rfl
    simp only [Function.comp_apply]
    rw [hκx, ← hmap_x, lintegral_map hf (by fun_prop)]
  have hint : Integrable (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2) ρ := by
    rw [Measure.integrable_compProd_iff (by fun_prop)]
    refine ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
    · change Integrable (fun y : ℝ ↦ (x - y) ^ 2) (gaussianReal (α * x) v_N)
      simpa only [sub_sq_comm] using
        integrable_sub_sq_of_memLp_two (memLp_id_gaussianReal 2) x
    · have hfn :
          (fun x : ℝ ↦ ∫ y : ℝ, ‖(x - y) ^ 2‖ ∂(κ x)) =
            fun x : ℝ ↦ α * Dq + (1 - α) ^ 2 * x ^ 2 := by
        ext x
        simp_rw [Real.norm_of_nonneg (sq_nonneg _), sub_sq_comm x]
        change (∫ y : ℝ, (y - x) ^ 2 ∂(gaussianReal (α * x) v_N)) = _
        rw [integral_sub_sq_eq_variance_add_sq (memLp_id_gaussianReal 2) x,
          variance_id_gaussianReal, integral_id_gaussianReal, hv_N_coe]
        ring
      rw [hfn]
      exact (integrable_const (α * Dq)).add
        ((memLp_id_gaussianReal 2).integrable_sq.const_mul ((1 - α) ^ 2))
  have hdist : (∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂ρ) = Dq := by
    rw [Measure.integral_compProd hint]
    have hinner :
        (fun x : ℝ ↦ ∫ y : ℝ, (x - y) ^ 2 ∂(κ x)) =
          fun x : ℝ ↦ α * Dq + (1 - α) ^ 2 * x ^ 2 := by
      ext x
      simp_rw [sub_sq_comm x]
      change (∫ y : ℝ, (y - x) ^ 2 ∂(gaussianReal (α * x) v_N)) = _
      rw [integral_sub_sq_eq_variance_add_sq (memLp_id_gaussianReal 2) x,
        variance_id_gaussianReal, integral_id_gaussianReal, hv_N_coe]
      ring
    rw [hinner, integral_add (f := fun _ : ℝ ↦ α * Dq)
      (g := fun x : ℝ ↦ (1 - α) ^ 2 * x ^ 2) (integrable_const _)
      ((memLp_id_gaussianReal 2).integrable_sq.const_mul _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      TauCeti.Probability.integral_sq_gaussianReal]
    dsimp only [α]
    field_simp [hv_pos.ne']
    ring
  have hmi : mutualInfo ρ = ENNReal.ofReal (2⁻¹ * Real.log ((v : ℝ) / Dq)) := by
    rw [mutualInfo_def, hfst, hsnd, ← Measure.compProd_const, TauCeti.klDiv_compProd_right]
    have hkl_eq :
        (fun x : ℝ ↦ klDiv (κ x) (gaussianReal 0 v_Y)) =
          fun x : ℝ ↦ ENNReal.ofReal (2⁻¹ * (Real.log ((v : ℝ) / Dq) +
            (Dq + α * x ^ 2) / v - 1)) := by
      ext x
      change klDiv (gaussianReal (α * x) v_N) (gaussianReal 0 v_Y) = _
      rw [klDiv_gaussianReal (α * x) 0 hv_N_ne hv_Y_ne]
      congr 1
      have hratio1 : (v_Y : ℝ) / v_N = (v : ℝ) / Dq := by
        rw [hv_Y_coe, hv_N_coe, mul_div_mul_left _ _ hα_pos.ne']
      have hratio2 : ((v_N : ℝ) + (α * x - 0) ^ 2) / v_Y = (Dq + α * x ^ 2) / v := by
        rw [hv_N_coe, hv_Y_coe]
        field_simp [hα_pos.ne', hv_pos.ne']
        ring
      rw [hratio1, hratio2]
    have hnonneg : ∀ x : ℝ,
        0 ≤ 2⁻¹ * (Real.log ((v : ℝ) / Dq) + (Dq + α * x ^ 2) / v - 1) := fun x ↦ by
      have h1 := toReal_klDiv_gaussianReal (α * x) 0 hv_N_ne hv_Y_ne
      have hratio1 : (v_Y : ℝ) / v_N = (v : ℝ) / Dq := by
        rw [hv_Y_coe, hv_N_coe, mul_div_mul_left _ _ hα_pos.ne']
      have hratio2 : ((v_N : ℝ) + (α * x - 0) ^ 2) / v_Y = (Dq + α * x ^ 2) / v := by
        rw [hv_N_coe, hv_Y_coe]
        field_simp [hα_pos.ne', hv_pos.ne']
        ring
      rw [hratio1, hratio2] at h1
      rw [← h1]
      exact ENNReal.toReal_nonneg
    have hint_ax2 : Integrable (fun x : ℝ ↦ α * x ^ 2) (gaussianReal 0 v) :=
      (memLp_id_gaussianReal 2).integrable_sq.const_mul α
    have hint_num : Integrable (fun x : ℝ ↦ Dq + α * x ^ 2) (gaussianReal 0 v) :=
      (integrable_const Dq).add hint_ax2
    have hint_div : Integrable (fun x : ℝ ↦ (Dq + α * x ^ 2) / v) (gaussianReal 0 v) :=
      hint_num.div_const v
    have hint_add :
        Integrable (fun x : ℝ ↦ Real.log ((v : ℝ) / Dq) + (Dq + α * x ^ 2) / v)
          (gaussianReal 0 v) :=
      (integrable_const _).add hint_div
    have hint_kl :
        Integrable (fun x : ℝ ↦ 2⁻¹ * (Real.log ((v : ℝ) / Dq) + (Dq + α * x ^ 2) / v - 1))
          (gaussianReal 0 v) :=
      (hint_add.sub (integrable_const 1)).const_mul 2⁻¹
    have hkl_fn :
        (fun a : ℝ ↦ klDiv (κ a) ((ProbabilityTheory.Kernel.const ℝ (gaussianReal 0 v_Y)) a)) =
          fun x : ℝ ↦ klDiv (κ x) (gaussianReal 0 v_Y) := rfl
    rw [hkl_fn, hkl_eq, ← ofReal_integral_eq_lintegral_ofReal hint_kl (ae_of_all _ hnonneg)]
    congr 1
    rw [integral_const_mul, integral_sub hint_add (integrable_const 1),
      integral_add (integrable_const _) hint_div, integral_div,
      integral_add (integrable_const Dq) hint_ax2,
      integral_const_mul, TauCeti.Probability.integral_sq_gaussianReal]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, zero_pow (by norm_num : 2 ≠ 0),
      add_zero]
    dsimp only [α]
    field_simp [hv_pos.ne']
    ring
  exact ⟨ρ, inferInstance, hfst, hint, hdist, hmi⟩

private lemma integrable_toReal_of_lintegral_ne_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ≥0∞} (hf : Measurable f) (hfin : ∫⁻ a, f a ∂μ ≠ ∞) :
    Integrable (fun a ↦ (f a).toReal) μ := by
  refine ⟨hf.ennreal_toReal.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine lt_of_le_of_lt (lintegral_mono fun a ↦ ?_) (lt_top_iff_ne_top.mpr hfin)
  rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

/-- **1D Real Gaussian Information Rate-Distortion Theorem**: for a centered univariate Gaussian
source $\mathcal{N}(0, v)$ with $v \neq 0$ and squared-error threshold $D_q > 0$,
$$R(D_q) = \max\Bigl(0,\, \frac{1}{2} \log \frac{v}{D_q}\Bigr)$$
in nats. -/
theorem infoRateDistortion_gaussianReal {v : ℝ≥0} (hv : v ≠ 0) {Dq : ℝ} (hDq : 0 < Dq) :
    infoRateDistortion (gaussianReal 0 v) (fun x y : ℝ ↦ (x - y) ^ 2) Dq =
      ENNReal.ofReal (max 0 (2⁻¹ * Real.log ((v : ℝ) / Dq))) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [infoRateDistortion_def]
  refine le_antisymm ?_ ?_
  · rcases le_or_gt (v : ℝ) Dq with hv_le | hDq_lt
    · have hlog_le : Real.log ((v : ℝ) / Dq) ≤ 0 :=
        Real.log_nonpos (div_pos hv_pos hDq).le ((div_le_one hDq).mpr hv_le)
      have hmax : max 0 (2⁻¹ * Real.log ((v : ℝ) / Dq)) = 0 := max_eq_left (by nlinarith)
      rw [hmax, ENNReal.ofReal_zero]
      let ρ₀ : Measure (ℝ × ℝ) := (gaussianReal 0 v).prod (Measure.dirac 0)
      have hρ₀ : ρ₀ = (gaussianReal 0 v).map fun x : ℝ ↦ (x, (0 : ℝ)) := by
        dsimp only [ρ₀]; rw [Measure.prod_dirac 0]
      have hint₀ : Integrable (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2) ρ₀ := by
        rw [hρ₀, integrable_map_measure (g := fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2)
          (by fun_prop) (by fun_prop)]
        simpa [Function.comp_def] using (memLp_id_gaussianReal 2 (μ := 0) (v := v)).integrable_sq
      have hdist₀ : (∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂ρ₀) ≤ Dq := by
        rw [hρ₀, integral_map (by fun_prop) (by fun_prop)]
        simpa [TauCeti.Probability.integral_sq_gaussianReal] using hv_le
      exact sInf_le ⟨ρ₀, inferInstance, by simp [ρ₀], hint₀, hdist₀, by simp [ρ₀]⟩
    · obtain ⟨ρ, hρ, hfst, hint, hdist, hmi⟩ := exists_coupling_gaussianReal_eq hv hDq hDq_lt
      have hlog_pos : 0 < Real.log ((v : ℝ) / Dq) :=
        Real.log_pos ((one_lt_div hDq).mpr hDq_lt)
      have hmax : max 0 (2⁻¹ * Real.log ((v : ℝ) / Dq)) = 2⁻¹ * Real.log ((v : ℝ) / Dq) :=
        max_eq_right (by positivity)
      rw [hmax]
      exact sInf_le ⟨ρ, hρ, hfst, hint, hdist.le, hmi.symm⟩
  · refine le_sInf fun r ⟨ρ, hρ, hfst, hint, hdist, h_eq⟩ ↦ ?_
    rw [h_eq]
    rcases le_or_gt (v : ℝ) Dq with hv_le | hDq_lt
    · have hlog_le : Real.log ((v : ℝ) / Dq) ≤ 0 :=
        Real.log_nonpos (div_pos hv_pos hDq).le ((div_le_one hDq).mpr hv_le)
      have hmax : max 0 (2⁻¹ * Real.log ((v : ℝ) / Dq)) = 0 := max_eq_left (by nlinarith)
      rw [hmax, ENNReal.ofReal_zero]
      exact bot_le
    · have hlog_pos : 0 < Real.log ((v : ℝ) / Dq) :=
        Real.log_pos ((one_lt_div hDq).mpr hDq_lt)
      have hmax : max 0 (2⁻¹ * Real.log ((v : ℝ) / Dq)) = 2⁻¹ * Real.log ((v : ℝ) / Dq) :=
        max_eq_right (by positivity)
      rw [hmax]
      by_cases hfin : mutualInfo ρ = ∞
      · rw [hfin]
        exact le_top
      let σ : Measure (ℝ × ℝ) := ρ.map Prod.swap
      have hσ_prob : IsProbabilityMeasure σ := inferInstance
      have hσ_snd : σ.snd = gaussianReal 0 v := by rw [Measure.snd_map_swap, hfst]
      have hmi_eq : mutualInfo σ = mutualInfo ρ := mutualInfo_swap ρ
      have hfin_σ : mutualInfo σ ≠ ∞ := hmi_eq ▸ hfin
      have hmi_int :
          mutualInfo σ = ∫⁻ xhat, klDiv (σ.condKernel xhat) (gaussianReal 0 v) ∂σ.fst := by
        rw [mutualInfo_def, hσ_snd]
        conv_lhs => rw [← σ.disintegrate σ.condKernel]
        rw [← Measure.compProd_const, Measure.fst_compProd, TauCeti.klDiv_compProd_right]
        rfl
      have hσ_sq : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) σ := by
        have h1 : Integrable (fun x : ℝ ↦ x ^ 2) σ.snd := by
          rw [hσ_snd]
          exact (memLp_id_gaussianReal 2).integrable_sq
        exact (integrable_map_measure (by fun_prop) measurable_snd.aemeasurable).mp h1
      have hσ_sq_val : (∫ z : ℝ × ℝ, z.2 ^ 2 ∂σ) = v := by
        have h1 : (∫ z : ℝ × ℝ, z.2 ^ 2 ∂σ) = ∫ x : ℝ, x ^ 2 ∂σ.snd :=
          (integral_map (f := fun x : ℝ ↦ x ^ 2) measurable_snd.aemeasurable
            (continuous_pow 2).measurable.aestronglyMeasurable).symm
        rw [h1, hσ_snd, TauCeti.Probability.integral_sq_gaussianReal]
        simp
      have hσ_dist : Integrable (fun z : ℝ × ℝ ↦ (z.2 - z.1) ^ 2) σ := by
        rw [integrable_map_measure (by fun_prop) measurable_swap.aemeasurable]
        simpa [Function.comp_def] using hint
      have hσ_dist_le : (∫ z : ℝ × ℝ, (z.2 - z.1) ^ 2 ∂σ) ≤ Dq := by
        rw [integral_map measurable_swap.aemeasurable (by fun_prop)]
        simpa [Function.comp_def] using hdist
      have hσ_dis_sq : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) (σ.fst ⊗ₘ σ.condKernel) := by
        rwa [σ.disintegrate σ.condKernel]
      have hσ_dis_dist :
          Integrable (fun z : ℝ × ℝ ↦ (z.2 - z.1) ^ 2) (σ.fst ⊗ₘ σ.condKernel) := by
        rwa [σ.disintegrate σ.condKernel]
      have hcomp_sq := (Measure.integrable_compProd_iff (by fun_prop)).mp hσ_dis_sq
      have hcomp_dist := (Measure.integrable_compProd_iff (by fun_prop)).mp hσ_dis_dist
      have hae_sq : ∀ᵐ xhat ∂σ.fst, Integrable (fun x : ℝ ↦ x ^ 2) (σ.condKernel xhat) :=
        hcomp_sq.1
      have hint_f1 : Integrable (fun xhat : ℝ ↦ ∫ x : ℝ, x ^ 2 ∂(σ.condKernel xhat)) σ.fst := by
        simpa [Real.norm_eq_abs, abs_pow, sq_abs] using hcomp_sq.2
      have hf1_val : (∫ xhat : ℝ, ∫ x : ℝ, x ^ 2 ∂(σ.condKernel xhat) ∂σ.fst) = v := by
        rw [← Measure.integral_compProd (f := fun z : ℝ × ℝ ↦ z.2 ^ 2) hσ_dis_sq,
          σ.disintegrate σ.condKernel, hσ_sq_val]
      have hint_f2 :
          Integrable (fun xhat : ℝ ↦ ∫ x : ℝ, (x - xhat) ^ 2 ∂(σ.condKernel xhat)) σ.fst := by
        simpa [Real.norm_eq_abs, abs_pow, sq_abs] using hcomp_dist.2
      have hf2_le : (∫ xhat : ℝ, ∫ x : ℝ, (x - xhat) ^ 2 ∂(σ.condKernel xhat) ∂σ.fst) ≤ Dq := by
        have htmp :
            (∫ xhat : ℝ, ∫ x : ℝ, (x - xhat) ^ 2 ∂(σ.condKernel xhat) ∂σ.fst) =
              ∫ z : ℝ × ℝ, (z.2 - z.1) ^ 2 ∂σ := by
          rw [← Measure.integral_compProd (f := fun z : ℝ × ℝ ↦ (z.2 - z.1) ^ 2) hσ_dis_dist,
            σ.disintegrate σ.condKernel]
        exact htmp ▸ hσ_dist_le
      have hmeas_kl :
          Measurable fun xhat : ℝ ↦ klDiv (σ.condKernel xhat) (gaussianReal 0 v) :=
        ProbabilityTheory.Kernel.measurable_klDiv σ.condKernel
          (ProbabilityTheory.Kernel.const ℝ (gaussianReal 0 v))
      have hae_kl_lt :
          ∀ᵐ xhat ∂σ.fst, klDiv (σ.condKernel xhat) (gaussianReal 0 v) < ∞ :=
        ae_lt_top hmeas_kl (hmi_int ▸ hfin_σ)
      have hint_kl :
          Integrable (fun xhat : ℝ ↦ (klDiv (σ.condKernel xhat) (gaussianReal 0 v)).toReal)
            σ.fst :=
        integrable_toReal_of_lintegral_ne_top hmeas_kl (hmi_int ▸ hfin_σ)
      have hkl_toReal_eq :
          ENNReal.ofReal
              (∫ xhat : ℝ, (klDiv (σ.condKernel xhat) (gaussianReal 0 v)).toReal ∂σ.fst) =
            mutualInfo σ := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_kl (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg),
          hmi_int]
        exact lintegral_congr_ae (hae_kl_lt.mono fun xhat hxhat ↦ ENNReal.ofReal_toReal hxhat.ne)
      have hae_le :
          (fun xhat : ℝ ↦ 2⁻¹ * (Real.log ((v : ℝ) / Dq) +
            (∫ x : ℝ, x ^ 2 ∂(σ.condKernel xhat)) / v -
            (∫ x : ℝ, (x - xhat) ^ 2 ∂(σ.condKernel xhat)) / Dq)) ≤ᵐ[σ.fst]
          fun xhat : ℝ ↦ (klDiv (σ.condKernel xhat) (gaussianReal 0 v)).toReal := by
        filter_upwards [hae_sq, hae_kl_lt] with xhat hsq_x hkl_x
        have h2_x : MemLp id 2 (σ.condKernel xhat) :=
          (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hsq_x
        have hvar_pos : 0 < Var[id; σ.condKernel xhat] := by
          refine lt_of_le_of_ne (variance_nonneg id (σ.condKernel xhat)) (fun hvar0 ↦ ?_)
          have hdirac := eq_dirac_of_variance_id_eq_zero h2_x hvar0.symm
          rw [← gaussianReal_zero_var] at hdirac
          have htop := klDiv_gaussianReal_zero_left (∫ x, x ∂(σ.condKernel xhat)) 0 hv
          rw [← hdirac] at htop
          exact hkl_x.ne htop
        let vx : ℝ≥0 := Real.toNNReal Var[id; σ.condKernel xhat]
        let mx : ℝ := ∫ x, x ∂(σ.condKernel xhat)
        have hvx : vx ≠ 0 := (Real.toNNReal_pos.mpr hvar_pos).ne'
        have hvx_coe : (vx : ℝ) = Var[id; σ.condKernel xhat] := Real.coe_toNNReal _ hvar_pos.le
        have hkl_lb := ENNReal.toReal_mono hkl_x.ne
          (klDiv_gaussianReal_variance_le_klDiv h2_x hvar_pos 0 hv)
        rw [toReal_klDiv_gaussianReal mx 0 hvx hv, hvx_coe, sub_zero] at hkl_lb
        have hmom0 :
            (∫ x : ℝ, x ^ 2 ∂(σ.condKernel xhat)) = Var[id; σ.condKernel xhat] + mx ^ 2 := by
          simpa [mx] using integral_sub_sq_eq_variance_add_sq h2_x 0
        have hmomx :
            (∫ x : ℝ, (x - xhat) ^ 2 ∂(σ.condKernel xhat)) =
              Var[id; σ.condKernel xhat] + (mx - xhat) ^ 2 :=
          integral_sub_sq_eq_variance_add_sq h2_x xhat
        let dx : ℝ := ∫ x : ℝ, (x - xhat) ^ 2 ∂(σ.condKernel xhat)
        have hvar_le_dx : Var[id; σ.condKernel xhat] ≤ dx := by
          dsimp only [dx]
          linarith [sq_nonneg (mx - xhat)]
        have hdx_pos : 0 < dx := lt_of_lt_of_le hvar_pos hvar_le_dx
        have hlog1 :
            Real.log ((v : ℝ) / dx) ≤ Real.log ((v : ℝ) / Var[id; σ.condKernel xhat]) :=
          Real.log_le_log (div_pos hv_pos hdx_pos)
            (div_le_div_of_nonneg_left hv_pos.le hvar_pos hvar_le_dx)
        have hlog2 : Real.log (dx / Dq) ≤ dx / Dq - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hdx_pos hDq)
        have hlog_split :
            Real.log ((v : ℝ) / dx) = Real.log ((v : ℝ) / Dq) - Real.log (dx / Dq) := by
          rw [← Real.log_div (div_pos hv_pos hDq).ne' (div_pos hdx_pos hDq).ne']
          congr 1
          field_simp [hv_pos.ne', hDq.ne', hdx_pos.ne']
        change 2⁻¹ * (Real.log ((v : ℝ) / Dq) +
          (∫ x : ℝ, x ^ 2 ∂(σ.condKernel xhat)) / v - dx / Dq) ≤
          (klDiv (σ.condKernel xhat) (gaussianReal 0 v)).toReal
        rw [hmom0]
        linarith
      have hint_sub :
          Integrable (fun xhat : ℝ ↦
            Real.log ((v : ℝ) / Dq) + (∫ x : ℝ, x ^ 2 ∂(σ.condKernel xhat)) / v) σ.fst :=
        (integrable_const (Real.log ((v : ℝ) / Dq))).add (hint_f1.div_const v)
      have hint_lhs :
          Integrable (fun xhat : ℝ ↦ 2⁻¹ * (Real.log ((v : ℝ) / Dq) +
            (∫ x : ℝ, x ^ 2 ∂(σ.condKernel xhat)) / v -
            (∫ x : ℝ, (x - xhat) ^ 2 ∂(σ.condKernel xhat)) / Dq)) σ.fst :=
        (hint_sub.sub (hint_f2.div_const Dq)).const_mul 2⁻¹
      have hint_mono := integral_mono_ae hint_lhs hint_kl hae_le
      have hint_add_f1 :
          (∫ xhat : ℝ, Real.log ((v : ℝ) / Dq) + (∫ x : ℝ, x ^ 2 ∂(σ.condKernel xhat)) / v
            ∂σ.fst) =
            Real.log ((v : ℝ) / Dq) +
              (∫ xhat : ℝ, ∫ x : ℝ, x ^ 2 ∂(σ.condKernel xhat) ∂σ.fst) / v := by
        rw [integral_add (integrable_const _) (hint_f1.div_const v),
          integral_const, probReal_univ, smul_eq_mul, one_mul, integral_div]
      rw [integral_const_mul, integral_sub hint_sub (hint_f2.div_const Dq),
        hint_add_f1, integral_div, hf1_val, div_self hv_pos.ne'] at hint_mono
      have hdiv_le : (∫ xhat : ℝ, ∫ x : ℝ, (x - xhat) ^ 2 ∂(σ.condKernel xhat) ∂σ.fst) / Dq ≤ 1 :=
        (div_le_one hDq).mpr hf2_le
      have hreal_le :
          2⁻¹ * Real.log ((v : ℝ) / Dq) ≤
            ∫ xhat : ℝ, (klDiv (σ.condKernel xhat) (gaussianReal 0 v)).toReal ∂σ.fst := by
        linarith
      rw [← hmi_eq, ← hkl_toReal_eq]
      exact ENNReal.ofReal_le_ofReal hreal_le

end RealGaussianAndTensorization

end InformationTheory

end
