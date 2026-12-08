module

public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Mathlib.Probability.Notation

import PaperLib.Probability.Moments.ConditionalCovariance
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Vector Additive Gaussian Channels and Donsker–Varadhan MMSE Bounds

This module develops two fundamental information-theoretic ingredients for vector additive Gaussian
noise channels `Y = X + W` on `EuclideanSpace ℝ ι`:

1. **Additive Gaussian Channel Mutual Information Upper Bound and Gaussian Optimality**:
   Kemperman–Golden Pythagorean identity, mutual information upper bound (including auxiliary
   variable joint bounds) and finiteness, and exact equality for Gaussian inputs.
2. **Gaussian Source MMSE Determinant Lower Bound via Donsker–Varadhan**:
   For `M ~ N(0, SigmaM)` (`SigmaM.PosDef`), observation `Y`, and square-integrable
   `σ(Y)`-measurable estimator `U` with error covariance
   `SigmaE = TauCeti.covMatrix (P.map (fun ω ↦ M ω - U ω))`,
   `SigmaE.det ≥ SigmaM.det * Real.exp (-2 * I_P(M; Y))`, alongside
   `SigmaM = TauCeti.covMatrix (P.map U) + SigmaE`.

## Main declarations

* `InformationTheory.additiveGaussianChannelKernel`,
  `InformationTheory.posDef_covMatrix_add_of_posDef`,
  `InformationTheory.mutualInfoRV_add_gaussian_add_klDiv_eq`,
  `InformationTheory.mutualInfoRV_add_gaussian_le`,
  `InformationTheory.mutualInfoRV_add_gaussian_ne_top`,
  `InformationTheory.toReal_mutualInfoRV_add_gaussian_le`,
  `InformationTheory.mutualInfoRV_prod_add_gaussian_le`,
  `InformationTheory.mutualInfoRV_add_gaussian_eq_of_isGaussian`,
  `InformationTheory.toReal_mutualInfoRV_add_gaussian_eq_of_isGaussian`.
* `InformationTheory.det_covMatrix_sub_ge_of_mutualInfoRV_le`,
  `InformationTheory.det_covMatrix_sub_ge_of_mutualInfoRV_ne_top`,
  `InformationTheory.memLp_condExp_comap`, `InformationTheory.aestronglyMeasurable_condExp_comap`,
  `InformationTheory.covMatrix_eq_covMatrix_condExp_add_covMatrix_sub`,
  `InformationTheory.posSemidef_covMatrix_sub_condExp`,
  `InformationTheory.trace_covMatrix_condExp_add_trace_covMatrix_sub`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open PaperLib.InformationTheory (channelMutualInfo channelMutualInfo_def)
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace InformationTheory

/-! ### 1. Additive Gaussian Channel Mutual Information Upper Bound and Optimality -/

section AdditiveGaussianMutualInfo

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace Ω]

/-- Markov kernel `x ↦ multivariateGaussian x SigmaW` of an additive Gaussian noise channel on
`EuclideanSpace ℝ ι` with noise covariance `SigmaW`. -/
@[expose]
noncomputable def additiveGaussianChannelKernel (SigmaW : Matrix ι ι ℝ) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) where
  toFun x := multivariateGaussian x SigmaW
  measurable' := measurable_multivariateGaussian.comp (measurable_id.prodMk measurable_const)

omit [Nonempty ι] in
lemma additiveGaussianChannelKernel_def (SigmaW : Matrix ι ι ℝ) :
    (additiveGaussianChannelKernel SigmaW : EuclideanSpace ℝ ι → Measure (EuclideanSpace ℝ ι)) =
      fun x ↦ multivariateGaussian x SigmaW := rfl

omit [Nonempty ι] in
@[simp, grind =]
lemma additiveGaussianChannelKernel_apply (SigmaW : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    additiveGaussianChannelKernel SigmaW x = multivariateGaussian x SigmaW := rfl

instance instIsMarkovKernelAdditiveGaussianChannelKernel (SigmaW : Matrix ι ι ℝ) :
    IsMarkovKernel (additiveGaussianChannelKernel SigmaW) :=
  ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure (multivariateGaussian x SigmaW))⟩

private lemma aemeasurable_of_map_eq_multivariateGaussian {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → EuclideanSpace ℝ ι} (mW : EuclideanSpace ℝ ι) {SigmaW : Matrix ι ι ℝ}
    (hSigmaW : SigmaW.PosDef) (hW : P.map W = multivariateGaussian mW SigmaW) :
    AEMeasurable W P := by
  by_contra hnot
  have hmap : P.map W = Measure.dirac (Classical.ofNonempty : EuclideanSpace ℝ ι) := by
    simp [hnot, IsProbabilityMeasure.ne_zero P]
  have h1 : multivariateGaussian mW SigmaW
      ({(Classical.ofNonempty : EuclideanSpace ℝ ι)} : Set (EuclideanSpace ℝ ι)) = 1 := by
    rw [← hW, hmap, Measure.dirac_apply' _ (MeasurableSet.singleton _)]; simp
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have : Nontrivial (EuclideanSpace ℝ ι) := ⟨⟨0, EuclideanSpace.single i₀ 1, fun h0 ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i₀) h0; simp at h⟩⟩
  exact one_ne_zero (h1.symm.trans
    (multivariateGaussian_absolutelyContinuous_volume mW hSigmaW (measure_singleton _)))

omit [Nonempty ι] in
private lemma map_pair_proj_add_eq_compProd {α : Type*} [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → α} {W : Ω → EuclideanSpace ℝ ι}
    (hZm : AEMeasurable Z P) (hWm : AEMeasurable W P) (hindep : IndepFun Z W P)
    (proj : α → EuclideanSpace ℝ ι) (hproj : Measurable proj)
    {SigmaW : Matrix ι ι ℝ} (hSigmaW : SigmaW.PosDef)
    (hW : P.map W = multivariateGaussian 0 SigmaW) :
    P.map (fun ω ↦ (Z ω, proj (Z ω) + W ω)) =
      (P.map Z) ⊗ₘ ((additiveGaussianChannelKernel SigmaW).comap proj hproj) := by
  let φ : α × EuclideanSpace ℝ ι → α × EuclideanSpace ℝ ι := fun p ↦ (p.1, proj p.1 + p.2)
  have hφ : Measurable φ := measurable_fst.prodMk ((hproj.comp measurable_fst).add measurable_snd)
  have hprod : (P.map Z).prod (multivariateGaussian 0 SigmaW) = P.map (fun ω ↦ (Z ω, W ω)) := by
    rw [← hW]; exact (hindep.map_prod_eq_prod_map_map hZm hWm).symm
  rw [show P.map (fun ω ↦ (Z ω, proj (Z ω) + W ω)) =
      ((P.map Z).prod (multivariateGaussian 0 SigmaW)).map φ by
    rw [hprod]; exact (AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable (hZm.prodMk hWm)).symm]
  refine (Measure.ext_prod fun {s t} hs ht ↦ ?_).symm
  rw [Measure.compProd_apply_prod hs ht, Measure.map_apply hφ (hs.prod ht),
    Measure.prod_apply (hφ (hs.prod ht))]
  have hker : ∀ z : α,
      (multivariateGaussian 0 SigmaW) (Prod.mk z ⁻¹' (φ ⁻¹' (s ×ˢ t))) =
        s.indicator (fun x ↦ ((additiveGaussianChannelKernel SigmaW).comap proj hproj) x t) z := by
    intro z; by_cases hz : z ∈ s
    · rw [Set.indicator_of_mem hz, show Prod.mk z ⁻¹' (φ ⁻¹' (s ×ˢ t)) =
        (fun w : EuclideanSpace ℝ ι ↦ proj z + w) ⁻¹' t by ext w; simp [φ, hz],
        ← Measure.map_apply (by fun_prop) ht]
      have hshift := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ ι)
        hSigmaW.posSemidef (proj z) 1
      simp only [smul_zero, add_zero, one_pow, one_smul] at hshift; rw [hshift]; rfl
    · rw [Set.indicator_of_notMem hz,
        show Prod.mk z ⁻¹' (φ ⁻¹' (s ×ˢ t)) = ∅ by ext w; simp [φ, hz], measure_empty]
  rw [← lintegral_indicator hs]; simp_rw [hker]

omit [DecidableEq ι] [Nonempty ι] in
/-- If `X : Ω → EuclideanSpace ℝ ι` has finite second moment (`MemLp X 2 P`) and `SigmaW.PosDef`,
then `TauCeti.covMatrix (P.map X) + SigmaW` is positive definite. -/
theorem posDef_covMatrix_add_of_posDef {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} (hX2 : MemLp X 2 P) {SigmaW : Matrix ι ι ℝ}
    (hSigmaW : SigmaW.PosDef) :
    (TauCeti.covMatrix (P.map X) + SigmaW).PosDef :=
  hSigmaW.posSemidef_add (TauCeti.posSemidef_covMatrix (P.map X)
    ((memLp_map_measure_iff aestronglyMeasurable_id hX2.aestronglyMeasurable.aemeasurable).2 hX2))

omit [Nonempty ι] in
private lemma lintegral_klDiv_gaussian_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} (hX2 : MemLp X 2 P) {SigmaW : Matrix ι ι ℝ}
    (hSigmaW : SigmaW.PosDef) :
    let SigmaX := TauCeti.covMatrix (P.map X)
    let mX := ∫ y, y ∂(P.map X)
    (∫⁻ x, klDiv (multivariateGaussian x SigmaW) (multivariateGaussian mX (SigmaX + SigmaW))
        ∂(P.map X) =
      ENNReal.ofReal (2⁻¹ * Real.log ((SigmaX + SigmaW).det / SigmaW.det))) ∧
      0 ≤ 2⁻¹ * Real.log ((SigmaX + SigmaW).det / SigmaW.det) := by
  intro SigmaX mX
  have hmapX : MemLp id 2 (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX2.aestronglyMeasurable.aemeasurable).2 hX2
  have hSigmaXW : (SigmaX + SigmaW).PosDef := posDef_covMatrix_add_of_posDef hX2 hSigmaW
  let g : EuclideanSpace ℝ ι → ℝ := fun x ↦ 2⁻¹ * (Real.log ((SigmaX + SigmaW).det / SigmaW.det) -
    (Fintype.card ι : ℝ) + ((SigmaX + SigmaW)⁻¹ * SigmaW).trace +
    ⟪mX - x, (SigmaX + SigmaW)⁻¹.toEuclideanLin (mX - x)⟫)
  have hg_nonneg : ∀ x : EuclideanSpace ℝ ι, 0 ≤ g x := fun x ↦ by
    have h1 := toReal_klDiv_multivariateGaussian x mX hSigmaW hSigmaXW
    change 0 ≤ 2⁻¹ * _; rw [← h1]; exact ENNReal.toReal_nonneg
  have hquad_symm : ∀ x : EuclideanSpace ℝ ι,
      ⟪mX - x, (SigmaX + SigmaW)⁻¹.toEuclideanLin (mX - x)⟫ =
        ⟪x - mX, (SigmaX + SigmaW)⁻¹.toEuclideanLin (x - mX)⟫ := fun x ↦ by
    rw [show mX - x = -(x - mX) from by abel, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hq : Integrable (fun x ↦ ⟪x - mX, (SigmaX + SigmaW)⁻¹.toEuclideanLin (x - mX)⟫)
      (P.map X) := integrable_inner_toEuclideanLin_sub_of_memLp_two hmapX (SigmaX + SigmaW)⁻¹ mX
  have hg_int : Integrable g (P.map X) :=
    ((integrable_const _).add (by simpa only [hquad_symm] using hq)).const_mul _
  have hint_eq : ∫ x, g x ∂(P.map X) = 2⁻¹ * Real.log ((SigmaX + SigmaW).det / SigmaW.det) := by
    dsimp only [g]; simp_rw [hquad_symm]
    rw [integral_const_mul, integral_add (integrable_const _) hq, integral_const, probReal_univ,
      one_smul, integral_inner_toEuclideanLin_sub_eq_trace_add hmapX hSigmaXW.inv.isHermitian mX]
    simp only [mX, sub_self, map_zero, inner_zero_right, add_zero]
    have hinv : (SigmaX + SigmaW)⁻¹ * (SigmaX + SigmaW) = 1 :=
      Matrix.nonsing_inv_mul (SigmaX + SigmaW) (isUnit_iff_ne_zero.mpr hSigmaXW.det_pos.ne')
    have htrace_sum : ((SigmaX + SigmaW)⁻¹ * SigmaW).trace +
        ((SigmaX + SigmaW)⁻¹ * SigmaX).trace = (Fintype.card ι : ℝ) := by
      rw [← Matrix.trace_add, ← Matrix.mul_add, add_comm SigmaW SigmaX, hinv, Matrix.trace_one]
    linarith
  refine ⟨?_, hint_eq ▸ integral_nonneg hg_nonneg⟩
  simp_rw [fun x ↦ klDiv_multivariateGaussian x mX hSigmaW hSigmaXW]
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (.of_forall hg_nonneg), hint_eq]

/-- **Kemperman–Golden Pythagorean identity for additive Gaussian channels**: for independent
square-integrable `X` (mean `mX = ∫ y, y ∂(P.map X)` and covariance `SigmaX = TauCeti.covMatrix
(P.map X)`) and zero-mean nondegenerate Gaussian noise `W ~ N(0, SigmaW)`,
`I_P(X; X + W) + D(P_{X+W} ‖ N(mX, SigmaX + SigmaW)) = ENNReal.ofReal (2⁻¹ * log
(det(SigmaX + SigmaW) / det SigmaW))`. -/
theorem mutualInfoRV_add_gaussian_add_klDiv_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {X W : Ω → EuclideanSpace ℝ ι} (hindep : IndepFun X W P) (hX2 : MemLp X 2 P)
    {SigmaW : Matrix ι ι ℝ} (hSigmaW : SigmaW.PosDef)
    (hW : P.map W = multivariateGaussian 0 SigmaW) :
    let SigmaX := TauCeti.covMatrix (P.map X)
    let mX := ∫ y, y ∂(P.map X)
    mutualInfoRV X (fun ω ↦ X ω + W ω) P +
        klDiv (P.map (fun ω ↦ X ω + W ω)) (multivariateGaussian mX (SigmaX + SigmaW)) =
      ENNReal.ofReal (2⁻¹ * Real.log ((SigmaX + SigmaW).det / SigmaW.det)) := by
  intro SigmaX mX
  have hXm : AEMeasurable X P := hX2.aestronglyMeasurable.aemeasurable
  have hWm : AEMeasurable W P := aemeasurable_of_map_eq_multivariateGaussian 0 hSigmaW hW
  let κ := additiveGaussianChannelKernel SigmaW
  have hpair : P.map (fun ω ↦ (X ω, X ω + W ω)) = (P.map X) ⊗ₘ κ := by
    simpa [κ] using map_pair_proj_add_eq_compProd hXm hWm hindep id measurable_id hSigmaW hW
  have hmi : mutualInfoRV X (fun ω ↦ X ω + W ω) P = channelMutualInfo (P.map X) κ := by
    rw [mutualInfoRV_def, channelMutualInfo_def, hpair]
  have hout : κ ∘ₘ (P.map X) = P.map (fun ω ↦ X ω + W ω) := by
    rw [← Measure.snd_compProd, ← hpair, Measure.snd]
    exact AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      (hXm.prodMk (hXm.add hWm))
  have hgolden := channelMutualInfo_add_klDiv_comp (P.map X) κ
    (multivariateGaussian mX (SigmaX + SigmaW))
  rw [← hmi, hout] at hgolden
  exact hgolden.trans (lintegral_klDiv_gaussian_eq hX2 hSigmaW).1

/-- **Additive Gaussian channel mutual information upper bound**: for any independent
square-integrable input `X` (covariance `SigmaX`) and zero-mean nondegenerate Gaussian noise
`W ~ N(0, SigmaW)`,
`I_P(X; X + W) ≤ ENNReal.ofReal (2⁻¹ * log (det(SigmaX + SigmaW) / det SigmaW))`. -/
theorem mutualInfoRV_add_gaussian_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X W : Ω → EuclideanSpace ℝ ι} (hindep : IndepFun X W P) (hX2 : MemLp X 2 P)
    {SigmaW : Matrix ι ι ℝ} (hSigmaW : SigmaW.PosDef)
    (hW : P.map W = multivariateGaussian 0 SigmaW) :
    mutualInfoRV X (fun ω ↦ X ω + W ω) P ≤
      ENNReal.ofReal (2⁻¹ * Real.log ((TauCeti.covMatrix (P.map X) + SigmaW).det / SigmaW.det)) :=
  le_self_add.trans_eq (mutualInfoRV_add_gaussian_add_klDiv_eq hindep hX2 hSigmaW hW)

/-- Finiteness of mutual information across a vector additive Gaussian channel with
square-integrable input and nondegenerate Gaussian noise. -/
theorem mutualInfoRV_add_gaussian_ne_top {P : Measure Ω} [IsProbabilityMeasure P]
    {X W : Ω → EuclideanSpace ℝ ι} (hindep : IndepFun X W P) (hX2 : MemLp X 2 P)
    {SigmaW : Matrix ι ι ℝ} (hSigmaW : SigmaW.PosDef)
    (hW : P.map W = multivariateGaussian 0 SigmaW) :
    mutualInfoRV X (fun ω ↦ X ω + W ω) P ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (mutualInfoRV_add_gaussian_le hindep hX2 hSigmaW hW)

/-- Real-valued mutual information upper bound across a vector additive Gaussian channel:
`(I_P(X; X + W)).toReal ≤ 2⁻¹ * log (det(SigmaX + SigmaW) / det SigmaW)`. -/
theorem toReal_mutualInfoRV_add_gaussian_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X W : Ω → EuclideanSpace ℝ ι} (hindep : IndepFun X W P) (hX2 : MemLp X 2 P)
    {SigmaW : Matrix ι ι ℝ} (hSigmaW : SigmaW.PosDef)
    (hW : P.map W = multivariateGaussian 0 SigmaW) :
    (mutualInfoRV X (fun ω ↦ X ω + W ω) P).toReal ≤
      2⁻¹ * Real.log ((TauCeti.covMatrix (P.map X) + SigmaW).det / SigmaW.det) :=
  ENNReal.toReal_le_of_le_ofReal (lintegral_klDiv_gaussian_eq hX2 hSigmaW).2
    (mutualInfoRV_add_gaussian_le hindep hX2 hSigmaW hW)

/-- **Auxiliary-variable additive Gaussian channel mutual information upper bound**: for any
measurable variable `Z : Ω → α` and random vector `X : Ω → EuclideanSpace ℝ ι` (`MemLp X 2 P`)
such that `(Z, X)` is independent of zero-mean nondegenerate Gaussian noise `W ~ N(0, SigmaW)`,
`I_P((Z, X); X + W) ≤ ENNReal.ofReal (2⁻¹ * log (det(SigmaX + SigmaW) / det SigmaW))`. -/
theorem mutualInfoRV_prod_add_gaussian_le {α : Type*} [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → α} {X W : Ω → EuclideanSpace ℝ ι}
    (hZ_meas : Measurable Z) (hX_meas : Measurable X) (hX2 : MemLp X 2 P)
    {SigmaW : Matrix ι ι ℝ} (hSigmaW : SigmaW.PosDef)
    (hW : P.map W = multivariateGaussian 0 SigmaW)
    (hindep : IndepFun (fun ω ↦ (Z ω, X ω)) W P) :
    mutualInfoRV (fun ω ↦ (Z ω, X ω)) (fun ω ↦ X ω + W ω) P ≤
      ENNReal.ofReal (2⁻¹ * Real.log
        ((TauCeti.covMatrix (P.map X) + SigmaW).det / SigmaW.det)) := by
  let ZX : Ω → α × EuclideanSpace ℝ ι := fun ω ↦ (Z ω, X ω)
  have hZX_meas : Measurable ZX := hZ_meas.prodMk hX_meas
  have hWm : AEMeasurable W P := aemeasurable_of_map_eq_multivariateGaussian 0 hSigmaW hW
  let κZX : Kernel (α × EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
    (additiveGaussianChannelKernel SigmaW).comap Prod.snd measurable_snd
  have hpair : P.map (fun ω ↦ (ZX ω, X ω + W ω)) = (P.map ZX) ⊗ₘ κZX := by
    simpa [κZX] using map_pair_proj_add_eq_compProd hZX_meas.aemeasurable hWm
      hindep Prod.snd measurable_snd hSigmaW hW
  set SigmaX := TauCeti.covMatrix (P.map X)
  set mX := ∫ y, y ∂(P.map X)
  let ν := multivariateGaussian mX (SigmaX + SigmaW)
  have hmi_le : mutualInfoRV ZX (fun ω ↦ X ω + W ω) P ≤
      ∫⁻ p, klDiv (multivariateGaussian p.2 SigmaW) ν ∂(P.map ZX) := by
    rw [mutualInfoRV_def, hpair, ← channelMutualInfo_def]
    exact channelMutualInfo_le_lintegral_klDiv (P.map ZX) κZX ν
  have hlint_eq : ∫⁻ p, klDiv (multivariateGaussian p.2 SigmaW) ν ∂(P.map ZX) =
      ENNReal.ofReal (2⁻¹ * Real.log ((SigmaX + SigmaW).det / SigmaW.det)) := by
    have hmeas_kl : Measurable (fun x : EuclideanSpace ℝ ι ↦
        klDiv (multivariateGaussian x SigmaW) ν) := by
      simpa only [additiveGaussianChannelKernel_apply, Kernel.const_apply] using
        ProbabilityTheory.Kernel.measurable_klDiv (additiveGaussianChannelKernel SigmaW)
          (Kernel.const (EuclideanSpace ℝ ι) ν)
    rw [← lintegral_map hmeas_kl measurable_snd,
      show (P.map ZX).map Prod.snd = P.map X by rw [Measure.map_map measurable_snd hZX_meas]; rfl]
    exact (lintegral_klDiv_gaussian_eq hX2 hSigmaW).1
  exact hmi_le.trans hlint_eq.le

/-- **Exact Gaussian mutual information equality**: when `X` is Gaussian
(`P.map X = N(mX, SigmaX)` with `SigmaX.PosSemidef`) and independent of `W ~ N(0, SigmaW)`
(`SigmaW.PosDef`),
`I_P(X; X + W) = ENNReal.ofReal (2⁻¹ * log (det(SigmaX + SigmaW) / det SigmaW))`. -/
theorem mutualInfoRV_add_gaussian_eq_of_isGaussian {P : Measure Ω} [IsProbabilityMeasure P]
    {X W : Ω → EuclideanSpace ℝ ι} (hindep : IndepFun X W P) (hX2 : MemLp X 2 P)
    {mX : EuclideanSpace ℝ ι} {SigmaX : Matrix ι ι ℝ} (hSigmaX : SigmaX.PosSemidef)
    (hX : P.map X = multivariateGaussian mX SigmaX) {SigmaW : Matrix ι ι ℝ}
    (hSigmaW : SigmaW.PosDef) (hW : P.map W = multivariateGaussian 0 SigmaW) :
    mutualInfoRV X (fun ω ↦ X ω + W ω) P =
      ENNReal.ofReal (2⁻¹ * Real.log ((SigmaX + SigmaW).det / SigmaW.det)) := by
  have hXm : AEMeasurable X P := hX2.aestronglyMeasurable.aemeasurable
  have hWm : AEMeasurable W P := aemeasurable_of_map_eq_multivariateGaussian 0 hSigmaW hW
  have hcovX : TauCeti.covMatrix (P.map X) = SigmaX := by
    rw [hX, covMatrix_multivariateGaussian mX hSigmaX]
  have hmX : ∫ y, y ∂(P.map X) = mX := by rw [hX, integral_id_multivariateGaussian]
  have hadd_map : P.map (fun ω ↦ X ω + W ω) =
      (P.map (fun ω ↦ (X ω, W ω))).map (fun p ↦ p.1 + p.2) :=
    (AEMeasurable.map_map_of_aemeasurable measurable_add.aemeasurable (hXm.prodMk hWm)).symm
  have hout : P.map (fun ω ↦ X ω + W ω) = multivariateGaussian mX (SigmaX + SigmaW) := by
    rw [hadd_map, hindep.map_prod_eq_prod_map_map hXm hWm, ← Measure.conv, hX, hW,
      multivariateGaussian_conv_multivariateGaussian mX 0 hSigmaX hSigmaW.posSemidef, add_zero]
  have heq := mutualInfoRV_add_gaussian_add_klDiv_eq hindep hX2 hSigmaW hW
  dsimp only at heq; rw [hcovX, hmX, hout, klDiv_self, add_zero] at heq; exact heq

/-- Real-valued exact mutual information identity when the input `X` is Gaussian. -/
theorem toReal_mutualInfoRV_add_gaussian_eq_of_isGaussian {P : Measure Ω} [IsProbabilityMeasure P]
    {X W : Ω → EuclideanSpace ℝ ι} (hindep : IndepFun X W P) (hX2 : MemLp X 2 P)
    {mX : EuclideanSpace ℝ ι} {SigmaX : Matrix ι ι ℝ} (hSigmaX : SigmaX.PosSemidef)
    (hX : P.map X = multivariateGaussian mX SigmaX) {SigmaW : Matrix ι ι ℝ}
    (hSigmaW : SigmaW.PosDef) (hW : P.map W = multivariateGaussian 0 SigmaW) :
    (mutualInfoRV X (fun ω ↦ X ω + W ω) P).toReal =
      2⁻¹ * Real.log ((SigmaX + SigmaW).det / SigmaW.det) := by
  have hcovX : TauCeti.covMatrix (P.map X) = SigmaX := by
    rw [hX, covMatrix_multivariateGaussian mX hSigmaX]
  have hnonneg : 0 ≤ 2⁻¹ * Real.log ((SigmaX + SigmaW).det / SigmaW.det) :=
    hcovX ▸ (lintegral_klDiv_gaussian_eq hX2 hSigmaW).2
  rw [mutualInfoRV_add_gaussian_eq_of_isGaussian hindep hX2 hSigmaX hX hSigmaW hW,
    ENNReal.toReal_ofReal hnonneg]

end AdditiveGaussianMutualInfo

/-! ### 2. Gaussian Source MMSE Determinant Lower Bound and Conditional Decomposition -/

section GaussianSourceMMSE

variable {ι β Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace β] [MeasurableSpace Ω]

private lemma lintegral_ofReal_exp_gaussian_quadratic (z : EuclideanSpace ℝ ι)
    {SigmaM Seps : Matrix ι ι ℝ} (hSigmaM : SigmaM.PosDef) (hSeps : Seps.PosDef) :
    ∫⁻ m, ENNReal.ofReal (Real.exp (2⁻¹ * (⟪m, SigmaM⁻¹.toEuclideanLin m⟫ -
        ⟪m - z, Seps⁻¹.toEuclideanLin (m - z)⟫))) ∂(multivariateGaussian 0 SigmaM) =
      ENNReal.ofReal ((Seps.det / SigmaM.det) ^ (1 / 2 : ℝ)) := by
  rw [multivariateGaussian_eq_withDensity hSigmaM,
    lintegral_withDensity_eq_lintegral_mul volume (measurable_multivariateGaussianPDF 0 SigmaM)
      (by fun_prop)]
  have hdetM : 0 < SigmaM.det := hSigmaM.det_pos
  have hdetE : 0 < Seps.det := hSeps.det_pos
  have hlin : ∀ a b : ℝ, -a / 2 + 2⁻¹ * (a - b) = -b / 2 := fun a b ↦ by ring
  have hrpow : (Seps.det / SigmaM.det) ^ (1 / 2 : ℝ) * Seps.det ^ (-1 / 2 : ℝ) =
      SigmaM.det ^ (-1 / 2 : ℝ) := by
    rw [Real.div_rpow hdetE.le hdetM.le, div_mul_eq_mul_div, ← Real.rpow_add hdetE,
      show (1 / 2 : ℝ) + (-1 / 2 : ℝ) = 0 by ring, Real.rpow_zero, one_div,
      ← Real.rpow_neg hdetM.le, show -(1 / 2 : ℝ) = -1 / 2 by ring]
  have hpt : ∀ m : EuclideanSpace ℝ ι,
      multivariateGaussianPDF 0 SigmaM m * ENNReal.ofReal (Real.exp (2⁻¹ *
        (⟪m, SigmaM⁻¹.toEuclideanLin m⟫ - ⟪m - z, Seps⁻¹.toEuclideanLin (m - z)⟫))) =
      ENNReal.ofReal ((Seps.det / SigmaM.det) ^ (1 / 2 : ℝ)) *
        multivariateGaussianPDF z Seps m := fun m ↦ by
    rw [multivariateGaussianPDF_def, multivariateGaussianPDF_def,
      ← ENNReal.ofReal_mul (multivariateGaussianPDFReal_pos hdetM 0 m).le,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]; dsimp only
    rw [sub_zero, ← hrpow]
    calc (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) *
          ((Seps.det / SigmaM.det) ^ (1 / 2 : ℝ) * Seps.det ^ (-1 / 2 : ℝ)) *
          Real.exp (-⟪m, SigmaM⁻¹.toEuclideanLin m⟫ / 2) *
          Real.exp (2⁻¹ * (⟪m, SigmaM⁻¹.toEuclideanLin m⟫ -
            ⟪m - z, Seps⁻¹.toEuclideanLin (m - z)⟫))
        = (Seps.det / SigmaM.det) ^ (1 / 2 : ℝ) *
            ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * Seps.det ^ (-1 / 2 : ℝ) *
              (Real.exp (-⟪m, SigmaM⁻¹.toEuclideanLin m⟫ / 2) *
                Real.exp (2⁻¹ * (⟪m, SigmaM⁻¹.toEuclideanLin m⟫ -
                  ⟪m - z, Seps⁻¹.toEuclideanLin (m - z)⟫)))) := by ring
      _ = _ := by rw [← Real.exp_add, hlin]
  simp only [Pi.mul_apply, hpt]
  rw [lintegral_const_mul _ (measurable_multivariateGaussianPDF z Seps), ← setLIntegral_univ,
    ← withDensity_apply _ MeasurableSet.univ, ← multivariateGaussian_eq_withDensity hSeps]
  have huniv : (multivariateGaussian z Seps) Set.univ = 1 := measure_univ
  rw [huniv, mul_one]

private lemma regularized_dv_det_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → EuclideanSpace ℝ ι} (hM_meas : Measurable M) {SigmaM : Matrix ι ι ℝ}
    (hSigmaM : SigmaM.PosDef) (hM : P.map M = multivariateGaussian 0 SigmaM)
    {Y : Ω → β} (hY_meas : Measurable Y) {U : Ω → EuclideanSpace ℝ ι}
    (hU_meas : Measurable[MeasurableSpace.comap Y inferInstance] U) (hU2 : MemLp U 2 P)
    {C : ℝ} (hC : 0 ≤ C) (hle : mutualInfoRV M Y P ≤ ENNReal.ofReal C)
    {ε : ℝ} (hε : 0 < ε) :
    SigmaM.det * Real.exp (-2 * C) ≤
      (TauCeti.covMatrix (P.map (fun ω ↦ M ω - U ω)) + ε • (1 : Matrix ι ι ℝ)).det := by
  have hM2 : MemLp M 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hM_meas.aemeasurable).mp
      (hM ▸ IsGaussian.memLp_two_id)
  let E : Ω → EuclideanSpace ℝ ι := fun ω ↦ M ω - U ω
  have hE_meas : Measurable E := hM_meas.sub (hU_meas.mono hY_meas.comap_le le_rfl)
  have hmapE : MemLp id 2 (P.map E) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hE_meas.aemeasurable).2 (hM2.sub hU2)
  let SigmaE := TauCeti.covMatrix (P.map E)
  have hSigmaE : SigmaE.PosSemidef := TauCeti.posSemidef_covMatrix (P.map E) hmapE
  let Seps : Matrix ι ι ℝ := SigmaE + ε • (1 : Matrix ι ι ℝ)
  have hSeps : Seps.PosDef := (Matrix.PosDef.one.smul hε).posSemidef_add hSigmaE
  obtain ⟨u, _, hu_eq⟩ := hU_meas.exists_eq_measurable_comp
  let mE : EuclideanSpace ℝ ι := ∫ ω, E ω ∂P
  let uTil : β → EuclideanSpace ℝ ι := fun y ↦ u y + mE
  let fε : EuclideanSpace ℝ ι × β → ℝ := fun p ↦
    2⁻¹ * (⟪p.1, SigmaM⁻¹.toEuclideanLin p.1⟫ -
      ⟪p.1 - uTil p.2, Seps⁻¹.toEuclideanLin (p.1 - uTil p.2)⟫)
  have hfε_meas : Measurable fε := by fun_prop
  let μ : Measure (EuclideanSpace ℝ ι × β) := P.map (fun ω ↦ (M ω, Y ω))
  let ν : Measure (EuclideanSpace ℝ ι × β) := μ.fst.prod μ.snd
  have hfst : μ.fst = multivariateGaussian 0 SigmaM := by
    rw [Measure.fst, Measure.map_map measurable_fst (hM_meas.prodMk hY_meas)]; exact hM
  have hsnd : μ.snd = P.map Y := by
    rw [Measure.snd, Measure.map_map measurable_snd (hM_meas.prodMk hY_meas)]; rfl
  have hlint_exp : ∫⁻ p, ENNReal.ofReal (Real.exp (fε p)) ∂ν =
      ENNReal.ofReal ((Seps.det / SigmaM.det) ^ (1 / 2 : ℝ)) := by
    have hsymm := lintegral_prod_symm (μ := μ.fst) (ν := μ.snd)
      (fun p : EuclideanSpace ℝ ι × β ↦ ENNReal.ofReal (Real.exp (fε p))) (by fun_prop)
    change ∫⁻ p, ENNReal.ofReal (Real.exp (fε p)) ∂(μ.fst.prod μ.snd) = _
    rw [hsymm, hfst, hsnd]; dsimp only [fε]
    simp_rw [fun y : β ↦ lintegral_ofReal_exp_gaussian_quadratic (uTil y) hSigmaM hSeps]
    rw [lintegral_const, measure_univ, mul_one]
  have hexp_int : Integrable (fun p ↦ Real.exp (fε p)) ν := by
    refine ⟨(Real.measurable_exp.comp hfε_meas).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def, show (fun p ↦ ‖Real.exp (fε p)‖ₑ) =
      fun p ↦ ENNReal.ofReal (Real.exp (fε p)) from
        funext fun p ↦ Real.eNorm_of_nonneg (Real.exp_pos _).le, hlint_exp]
    exact ENNReal.ofReal_lt_top
  have hint_exp_eq : ∫ p, Real.exp (fε p) ∂ν = (Seps.det / SigmaM.det) ^ (1 / 2 : ℝ) := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun p ↦ (Real.exp_pos (fε p)).le)
      (Real.measurable_exp.comp hfε_meas).aestronglyMeasurable, hlint_exp,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (div_pos hSeps.det_pos hSigmaM.det_pos).le _)]
  have hmapM : MemLp id 2 (P.map M) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hM_meas.aemeasurable).2 hM2
  have hqM : Integrable (fun ω ↦ ⟪M ω, SigmaM⁻¹.toEuclideanLin (M ω)⟫) P := by
    have h1 := integrable_inner_toEuclideanLin_sub_of_memLp_two hmapM SigmaM⁻¹ 0
    simp only [sub_zero] at h1
    exact (integrable_map_measure h1.aestronglyMeasurable hM_meas.aemeasurable).mp h1
  have hqE : Integrable (fun ω ↦ ⟪E ω - mE, Seps⁻¹.toEuclideanLin (E ω - mE)⟫) P :=
    (integrable_map_measure (integrable_inner_toEuclideanLin_sub_of_memLp_two
      hmapE Seps⁻¹ mE).aestronglyMeasurable hE_meas.aemeasurable).mp
      (integrable_inner_toEuclideanLin_sub_of_memLp_two hmapE Seps⁻¹ mE)
  have hfε_comp : ∀ ω, fε (M ω, Y ω) =
      2⁻¹ * (⟪M ω, SigmaM⁻¹.toEuclideanLin (M ω)⟫ -
        ⟪E ω - mE, Seps⁻¹.toEuclideanLin (E ω - mE)⟫) := fun ω ↦ by
    have huω : u (Y ω) = U ω := (congrFun hu_eq ω).symm
    have hdiff : M ω - uTil (Y ω) = E ω - mE := by dsimp only [E, uTil]; rw [huω]; abel
    simp only [fε, hdiff]
  have hfε_int : Integrable fε μ := by
    rw [integrable_map_measure hfε_meas.aestronglyMeasurable
      (hM_meas.prodMk hY_meas).aemeasurable]
    simp_rw [Function.comp_def, hfε_comp]; exact (hqM.sub hqE).const_mul _
  have hint_qM : ∫ ω, ⟪M ω, SigmaM⁻¹.toEuclideanLin (M ω)⟫ ∂P = (Fintype.card ι : ℝ) := by
    have h1 := integral_inner_toEuclideanLin_sub_eq_trace_add hmapM hSigmaM.inv.isHermitian 0
    simp only [sub_zero] at h1
    have hcont : Continuous fun x : EuclideanSpace ℝ ι ↦ ⟪x, SigmaM⁻¹.toEuclideanLin x⟫ := by
      fun_prop
    have hmap_eq : ∫ x, ⟪x, SigmaM⁻¹.toEuclideanLin x⟫ ∂(P.map M) =
        ∫ ω, ⟪M ω, SigmaM⁻¹.toEuclideanLin (M ω)⟫ ∂P :=
      integral_map hM_meas.aemeasurable hcont.aestronglyMeasurable
    rw [← hmap_eq, h1, hM, integral_id_multivariateGaussian,
      covMatrix_multivariateGaussian 0 hSigmaM.posSemidef, map_zero, inner_zero_right, add_zero,
      Matrix.nonsing_inv_mul SigmaM (isUnit_iff_ne_zero.mpr hSigmaM.det_pos.ne'), Matrix.trace_one]
  have hint_qE :
      ∫ ω, ⟪E ω - mE, Seps⁻¹.toEuclideanLin (E ω - mE)⟫ ∂P = (Seps⁻¹ * SigmaE).trace := by
    have hmE_eq : ∫ y, y ∂(P.map E) = mE :=
      integral_map hE_meas.aemeasurable aestronglyMeasurable_id
    have h1 := integral_inner_toEuclideanLin_sub_eq_trace_add hmapE hSeps.inv.isHermitian mE
    have hcont : Continuous fun x : EuclideanSpace ℝ ι ↦
        ⟪x - mE, Seps⁻¹.toEuclideanLin (x - mE)⟫ := by fun_prop
    have hmap_eq : ∫ x, ⟪x - mE, Seps⁻¹.toEuclideanLin (x - mE)⟫ ∂(P.map E) =
        ∫ ω, ⟪E ω - mE, Seps⁻¹.toEuclideanLin (E ω - mE)⟫ ∂P :=
      integral_map hE_meas.aemeasurable hcont.aestronglyMeasurable
    rw [← hmap_eq, h1, hmE_eq, sub_self, map_zero, inner_zero_right, add_zero]
  have hint_fε : ∫ p, fε p ∂μ = 2⁻¹ * ((Fintype.card ι : ℝ) - (Seps⁻¹ * SigmaE).trace) := by
    rw [integral_map (hM_meas.prodMk hY_meas).aemeasurable hfε_meas.aestronglyMeasurable,
      integral_congr_ae (.of_forall hfε_comp), integral_const_mul, integral_sub hqM hqE,
      hint_qM, hint_qE]
  have hdv : ENNReal.ofReal (∫ p, fε p ∂μ - Real.log (∫ p, Real.exp (fε p) ∂ν)) ≤
      mutualInfoRV M Y P := by
    rw [mutualInfoRV_def, mutualInfo_def]
    exact TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hfε_int hexp_int
  have hreal_le : ∫ p, fε p ∂μ - Real.log (∫ p, Real.exp (fε p) ∂ν) ≤ C :=
    (ENNReal.ofReal_le_ofReal_iff hC).mp (hdv.trans hle)
  have htrace_ge : 0 ≤ (Fintype.card ι : ℝ) - (Seps⁻¹ * SigmaE).trace := by
    have hinv : Seps⁻¹ * Seps = 1 :=
      Matrix.nonsing_inv_mul Seps (isUnit_iff_ne_zero.mpr hSeps.det_pos.ne')
    have h2 := congrArg Matrix.trace (show Seps⁻¹ * Seps - Seps⁻¹ * SigmaE = ε • Seps⁻¹ by
      dsimp only [Seps]; rw [Matrix.mul_add, add_sub_cancel_left, Matrix.mul_smul, Matrix.mul_one])
    rw [Matrix.trace_sub, hinv, Matrix.trace_one, Matrix.trace_smul, smul_eq_mul] at h2
    rw [h2]; exact mul_nonneg hε.le hSeps.inv.posSemidef.trace_nonneg
  have hlog_eq : Real.log (∫ p, Real.exp (fε p) ∂ν) = 2⁻¹ * Real.log (Seps.det / SigmaM.det) := by
    rw [hint_exp_eq, Real.log_rpow (div_pos hSeps.det_pos hSigmaM.det_pos), one_div]
  rw [hint_fε, hlog_eq] at hreal_le
  have hlog_ge : -2 * C ≤ Real.log (Seps.det / SigmaM.det) := by linarith
  rw [Real.log_div hSeps.det_pos.ne' hSigmaM.det_pos.ne'] at hlog_ge
  have hexp_le : Real.exp (Real.log SigmaM.det - 2 * C) ≤ Real.exp (Real.log Seps.det) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_sub, Real.exp_log hSigmaM.det_pos, Real.exp_log hSeps.det_pos,
    div_eq_mul_inv, ← Real.exp_neg] at hexp_le
  simpa [neg_mul] using hexp_le

/-- **Gaussian source MMSE determinant lower bound via Donsker–Varadhan** (real upper bound form):
for a zero-mean nondegenerate Gaussian vector `M ~ N(0, SigmaM)` (`SigmaM.PosDef`), observation `Y`,
and square-integrable `σ(Y)`-measurable estimator `U` with error covariance
`SigmaE = TauCeti.covMatrix (P.map (fun ω ↦ M ω - U ω))`, if `I_P(M; Y) ≤ ENNReal.ofReal C`
(`0 ≤ C`), then `SigmaM.det * Real.exp (-2 * C) ≤ SigmaE.det`. -/
theorem det_covMatrix_sub_ge_of_mutualInfoRV_le {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → EuclideanSpace ℝ ι} (hM_meas : Measurable M) {SigmaM : Matrix ι ι ℝ}
    (hSigmaM : SigmaM.PosDef) (hM : P.map M = multivariateGaussian 0 SigmaM)
    {Y : Ω → β} (hY_meas : Measurable Y) {U : Ω → EuclideanSpace ℝ ι}
    (hU_meas : Measurable[MeasurableSpace.comap Y inferInstance] U) (hU2 : MemLp U 2 P)
    {C : ℝ} (hC : 0 ≤ C) (hle : mutualInfoRV M Y P ≤ ENNReal.ofReal C) :
    SigmaM.det * Real.exp (-2 * C) ≤ (TauCeti.covMatrix (P.map (fun ω ↦ M ω - U ω))).det := by
  let F : ℝ → ℝ := fun ε ↦
    (TauCeti.covMatrix (P.map (fun ω ↦ M ω - U ω)) + ε • (1 : Matrix ι ι ℝ)).det
  have hcont : Continuous F :=
    Continuous.matrix_det (continuous_const.add (continuous_id.smul continuous_const))
  have htend : Tendsto F (nhdsWithin 0 (Set.Ioi (0 : ℝ))) (nhds (F 0)) :=
    (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi (0 : ℝ)), SigmaM.det * Real.exp (-2 * C) ≤ F ε :=
    eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦
      regularized_dv_det_bound hM_meas hSigmaM hM hY_meas hU_meas hU2 hC hle hε
  simpa only [F, zero_smul, add_zero] using ge_of_tendsto htend hev

/-- **Gaussian source MMSE determinant lower bound via Donsker–Varadhan** (finite mutual
information form): when `I_P(M; Y) ≠ ⊤`,
`SigmaM.det * Real.exp (-2 * (mutualInfoRV M Y P).toReal) ≤ SigmaE.det`. -/
theorem det_covMatrix_sub_ge_of_mutualInfoRV_ne_top {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → EuclideanSpace ℝ ι} (hM_meas : Measurable M) {SigmaM : Matrix ι ι ℝ}
    (hSigmaM : SigmaM.PosDef) (hM : P.map M = multivariateGaussian 0 SigmaM)
    {Y : Ω → β} (hY_meas : Measurable Y) {U : Ω → EuclideanSpace ℝ ι}
    (hU_meas : Measurable[MeasurableSpace.comap Y inferInstance] U) (hU2 : MemLp U 2 P)
    (hfin : mutualInfoRV M Y P ≠ ⊤) :
    SigmaM.det * Real.exp (-2 * (mutualInfoRV M Y P).toReal) ≤
      (TauCeti.covMatrix (P.map (fun ω ↦ M ω - U ω))).det :=
  det_covMatrix_sub_ge_of_mutualInfoRV_le hM_meas hSigmaM hM hY_meas hU_meas hU2
    ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hfin).ge

/-- Square-integrability of `P[M | MeasurableSpace.comap Y inferInstance]` for a zero-mean
Gaussian source `M ~ N(0, SigmaM)`. -/
theorem memLp_condExp_comap {P : Measure Ω}
    {M : Ω → EuclideanSpace ℝ ι} (hM_meas : Measurable M) {SigmaM : Matrix ι ι ℝ}
    (hM : P.map M = multivariateGaussian 0 SigmaM) (Y : Ω → β) :
    MemLp (P[M | MeasurableSpace.comap Y inferInstance]) 2 P :=
  ((memLp_map_measure_iff aestronglyMeasurable_id hM_meas.aemeasurable).mp
    (hM ▸ IsGaussian.memLp_two_id)).condExp one_le_two

omit [DecidableEq ι] in
/-- `σ(Y)`-a.e. strong measurability of `P[M | MeasurableSpace.comap Y inferInstance]`. -/
theorem aestronglyMeasurable_condExp_comap (P : Measure Ω)
    (M : Ω → EuclideanSpace ℝ ι) (Y : Ω → β) :
    AEStronglyMeasurable[MeasurableSpace.comap Y inferInstance]
      (P[M | MeasurableSpace.comap Y inferInstance]) P :=
  stronglyMeasurable_condExp.aestronglyMeasurable

/-- **Conditional expectation covariance decomposition**: for a zero-mean Gaussian source
`M ~ N(0, SigmaM)` (`SigmaM.PosDef`) and `U = P[M | MeasurableSpace.comap Y inferInstance]`,
`SigmaM = TauCeti.covMatrix (P.map U) + TauCeti.covMatrix (P.map (fun ω ↦ M ω - U ω))`. -/
theorem covMatrix_eq_covMatrix_condExp_add_covMatrix_sub {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → EuclideanSpace ℝ ι} (hM_meas : Measurable M) {SigmaM : Matrix ι ι ℝ}
    (hSigmaM : SigmaM.PosDef) (hM : P.map M = multivariateGaussian 0 SigmaM)
    {Y : Ω → β} (hY_meas : Measurable Y) :
    let U := P[M | MeasurableSpace.comap Y inferInstance]
    SigmaM = TauCeti.covMatrix (P.map U) + TauCeti.covMatrix (P.map (fun ω ↦ M ω - U ω)) := by
  intro U
  have hmY : MeasurableSpace.comap Y inferInstance ≤ ‹MeasurableSpace Ω› := hY_meas.comap_le
  have hM2 : MemLp M 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hM_meas.aemeasurable).mp
      (hM ▸ IsGaussian.memLp_two_id)
  have hU2 : MemLp U 2 P := hM2.condExp one_le_two
  have hU_meas : Measurable U := stronglyMeasurable_condExp.measurable.mono hmY le_rfl
  have hE_meas : Measurable (fun ω ↦ M ω - U ω) := hM_meas.sub hU_meas
  have hM_coord : ∀ i : ι, MemLp (fun ω ↦ (EuclideanSpace.proj i) (M ω)) 2 P := fun i ↦
    hM2.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hU_coord : ∀ i : ι, MemLp (fun ω ↦ (EuclideanSpace.proj i) (U ω)) 2 P := fun i ↦
    hU2.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hE_coord : ∀ i : ι, MemLp (fun ω ↦ (EuclideanSpace.proj i) (M ω - U ω)) 2 P := fun i ↦
    (hM2.sub hU2).continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hproj_comm : ∀ i : ι, (fun ω ↦ (EuclideanSpace.proj i) (U ω)) =ᵐ[P]
      P[fun ω ↦ (EuclideanSpace.proj i) (M ω) | MeasurableSpace.comap Y inferInstance] :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).comp_condExp_comm
      (m := MeasurableSpace.comap Y inferInstance) (hM2.integrable one_le_two)
  ext i j
  have hcovU_map : TauCeti.covMatrix (P.map U) i j =
      cov[fun ω ↦ (EuclideanSpace.proj i) (U ω), fun ω ↦ (EuclideanSpace.proj j) (U ω); P] :=
    TauCeti.covMatrix_apply (P.map U) i j ▸ covariance_map (μ := P)
      (EuclideanSpace.proj i).continuous.aestronglyMeasurable
      (EuclideanSpace.proj j).continuous.aestronglyMeasurable hU_meas.aemeasurable
  have hcovE_map : TauCeti.covMatrix (P.map (fun ω ↦ M ω - U ω)) i j =
      cov[fun ω ↦ (EuclideanSpace.proj i) (M ω - U ω),
        fun ω ↦ (EuclideanSpace.proj j) (M ω - U ω); P] :=
    TauCeti.covMatrix_apply (P.map (fun ω ↦ M ω - U ω)) i j ▸ covariance_map (μ := P)
      (EuclideanSpace.proj i).continuous.aestronglyMeasurable
      (EuclideanSpace.proj j).continuous.aestronglyMeasurable hE_meas.aemeasurable
  have hcovM : SigmaM i j =
      cov[fun ω ↦ (EuclideanSpace.proj i) (M ω), fun ω ↦ (EuclideanSpace.proj j) (M ω); P] := by
    have h1 : cov[⇑(EuclideanSpace.proj i), ⇑(EuclideanSpace.proj j); P.map M] =
        cov[fun ω ↦ (EuclideanSpace.proj i) (M ω), fun ω ↦ (EuclideanSpace.proj j) (M ω); P] :=
      covariance_map (μ := P) (EuclideanSpace.proj i).continuous.aestronglyMeasurable
        (EuclideanSpace.proj j).continuous.aestronglyMeasurable hM_meas.aemeasurable
    rw [← h1, hM]; exact (covariance_eval_multivariateGaussian hSigmaM.posSemidef i j).symm
  have htot := integral_condCov_add_covariance_condExp hmY (hM_coord i) (hM_coord j)
  have hcovU : cov[P[fun ω ↦ (EuclideanSpace.proj i) (M ω) | MeasurableSpace.comap Y inferInstance],
      P[fun ω ↦ (EuclideanSpace.proj j) (M ω) | MeasurableSpace.comap Y inferInstance]; P] =
      cov[fun ω ↦ (EuclideanSpace.proj i) (U ω), fun ω ↦ (EuclideanSpace.proj j) (U ω); P] :=
    TauCeti.covariance_congr_ae (hproj_comm i).symm (hproj_comm j).symm
  have hcovE : P[cov[fun ω ↦ (EuclideanSpace.proj i) (M ω),
      fun ω ↦ (EuclideanSpace.proj j) (M ω); P | MeasurableSpace.comap Y inferInstance]] =
      cov[fun ω ↦ (EuclideanSpace.proj i) (M ω - U ω),
        fun ω ↦ (EuclideanSpace.proj j) (M ω - U ω); P] := by
    rw [integral_condCov hmY, covariance_eq_sub (hE_coord i) (hE_coord j)]
    have hmean0 : ∀ k : ι, ∫ ω, (EuclideanSpace.proj k) (M ω - U ω) ∂P = 0 := fun k ↦ by
      simp_rw [map_sub]
      rw [integral_sub ((hM_coord k).integrable one_le_two) ((hU_coord k).integrable one_le_two),
        integral_congr_ae (hproj_comm k), integral_condExp hmY, sub_self]
    rw [hmean0 i, hmean0 j, mul_zero, sub_zero]
    refine integral_congr_ae ?_
    filter_upwards [hproj_comm i, hproj_comm j] with ω hi hj
    simp only [Pi.mul_apply, map_sub, hi, hj]
  rw [Matrix.add_apply, hcovU_map, hcovE_map, hcovM, ← htot, hcovU, hcovE, add_comm]

/-- Positive semidefiniteness of `SigmaM - TauCeti.covMatrix (P.map U)` for
`U = P[M | MeasurableSpace.comap Y inferInstance]`. -/
theorem posSemidef_covMatrix_sub_condExp {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → EuclideanSpace ℝ ι} (hM_meas : Measurable M) {SigmaM : Matrix ι ι ℝ}
    (hSigmaM : SigmaM.PosDef) (hM : P.map M = multivariateGaussian 0 SigmaM)
    {Y : Ω → β} (hY_meas : Measurable Y) :
    (SigmaM -
      TauCeti.covMatrix (P.map (P[M | MeasurableSpace.comap Y inferInstance]))).PosSemidef := by
  let U := P[M | MeasurableSpace.comap Y inferInstance]
  have hM2 : MemLp M 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hM_meas.aemeasurable).mp
      (hM ▸ IsGaussian.memLp_two_id)
  have hU_meas : Measurable U := stronglyMeasurable_condExp.measurable.mono hY_meas.comap_le le_rfl
  have hmapE : MemLp id 2 (P.map (fun ω ↦ M ω - U ω)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hM_meas.sub hU_meas).aemeasurable).2
      (hM2.sub (hM2.condExp one_le_two))
  have hdecomp := covMatrix_eq_covMatrix_condExp_add_covMatrix_sub hM_meas hSigmaM hM hY_meas
  dsimp only at hdecomp
  rw [show SigmaM - TauCeti.covMatrix (P.map U) =
    TauCeti.covMatrix (P.map (fun ω ↦ M ω - U ω)) from by rw [hdecomp, add_sub_cancel_left]]
  exact TauCeti.posSemidef_covMatrix _ hmapE

/-- Trace decomposition `(TauCeti.covMatrix (P.map U)).trace + (TauCeti.covMatrix (P.map (fun ω ↦
M ω - U ω))).trace = SigmaM.trace` for `U = P[M | MeasurableSpace.comap Y inferInstance]`. -/
theorem trace_covMatrix_condExp_add_trace_covMatrix_sub {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → EuclideanSpace ℝ ι} (hM_meas : Measurable M) {SigmaM : Matrix ι ι ℝ}
    (hSigmaM : SigmaM.PosDef) (hM : P.map M = multivariateGaussian 0 SigmaM)
    {Y : Ω → β} (hY_meas : Measurable Y) :
    let U := P[M | MeasurableSpace.comap Y inferInstance]
    (TauCeti.covMatrix (P.map U)).trace +
        (TauCeti.covMatrix (P.map (fun ω ↦ M ω - U ω))).trace =
      SigmaM.trace := by
  intro U
  have hdecomp := covMatrix_eq_covMatrix_condExp_add_covMatrix_sub hM_meas hSigmaM hM hY_meas
  dsimp only at hdecomp; rw [← Matrix.trace_add, ← hdecomp]

end GaussianSourceMMSE

end InformationTheory
