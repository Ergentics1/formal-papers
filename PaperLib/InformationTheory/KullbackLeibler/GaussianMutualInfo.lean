module

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Multivariate Gaussian Differential Entropy and Additive Gaussian Mutual Information

This module establishes the closed-form Lebesgue differential entropy of nondegenerate multivariate
Gaussian distributions and the exact mutual information of independent additive Gaussian channels
on `EuclideanSpace ℝ ι` and `ι → ℝ`:

1. **Multivariate Gaussian differential entropy**: for any finite index type `ι`, mean
   `m : EuclideanSpace ℝ ι`, and positive-definite covariance matrix `S : Matrix ι ι ℝ`,
   `relDiffEntropy volume (multivariateGaussian m S)` equals
   `2⁻¹ * log ((2 * π * exp 1) ^ |ι| * det S)`, together with its real-valued form and
   invariance under coordinate pushforward along `WithLp.ofLp`.
2. **Independent additive multivariate Gaussian mutual information**: if `X` and `N` are
   independent random vectors with laws `multivariateGaussian mX SX` (`SX.PosSemidef`) and
   `multivariateGaussian mN SN` (`SN.PosSemidef`), then `X + N` has law
   `multivariateGaussian (mX + mN) (SX + SN)`. When `SN.PosDef`, the mutual information satisfies
   `mutualInfoRV X (fun ω ↦ X ω + N ω) P = ENNReal.ofReal ((1 / 2) * log (det (SX + SN) / det SN))`,
   agrees with the differential entropy difference `h(X + N) - h(N)`, specializes to
   `(1 / 2) * log det (1 + σ2⁻¹ • SX)` for isotropic noise `SN = σ2 • 1` (`0 < σ2`), and transfers
   to coordinate-valued random variables `X, N : Ω → ι → ℝ`.
3. **Non-vacuity and sharpness witnesses**: concrete bivariate standard-Gaussian witness with
   `0 < mutualInfoRV X (fun ω ↦ X ω + N ω) P = ENNReal.ofReal (Real.log 2) < ∞` and zero-signal
   singular-covariance witness (`SX = 0`, `SN = 1`) with `mutualInfoRV X (fun ω ↦ X ω + N ω) P = 0`.

## Main declarations

* `InformationTheory.relDiffEntropy_volume_multivariateGaussian`,
  `InformationTheory.toReal_relDiffEntropy_volume_multivariateGaussian`,
  `InformationTheory.relDiffEntropy_volume_map_ofLp_multivariateGaussian`,
  `InformationTheory.toReal_relDiffEntropy_volume_map_ofLp_multivariateGaussian`: extended-real and
  real Lebesgue differential entropy of nondegenerate multivariate Gaussians on `EuclideanSpace ℝ ι`
  and `ι → ℝ`.
* `InformationTheory.hasLaw_add_of_indepFun_multivariateGaussian`: convolution law of sums of
  independent multivariate Gaussian random vectors with positive-semidefinite covariances.
* `InformationTheory.mutualInfoRV_add_multivariateGaussian`,
  `InformationTheory.toReal_mutualInfoRV_add_multivariateGaussian`,
  `InformationTheory.toReal_mutualInfoRV_add_eq_sub_relDiffEntropy`,
  `InformationTheory.toReal_mutualInfoRV_add_smul_one_multivariateGaussian`,
  `InformationTheory.toReal_mutualInfoRV_add_pi_gaussian`: closed-form mutual information for
  independent additive multivariate Gaussian channels, differential entropy difference identity,
  isotropic noise specialization, and coordinate-space formulation.
* `InformationTheory.mutualInfoRV_add_stdGaussian_finTwo_witness`,
  `InformationTheory.mutualInfoRV_add_zero_signal_witness`: intended-domain non-vacuity and
  boundary-sharpness witnesses.
-/

public section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace InformationTheory

/-! ### 1. Multivariate Gaussian differential entropy -/

section DifferentialEntropy

private lemma log_multivariateGaussianPDFReal_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    Real.log (multivariateGaussianPDFReal m S x) =
      -2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi) + Real.log S.det +
        ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) := by
  have hdet : 0 < S.det := hS.det_pos
  rw [multivariateGaussianPDFReal_def]
  dsimp only
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdet _).ne',
    Real.log_exp, Real.log_rpow (by positivity), Real.log_rpow hdet]
  ring

private lemma relDiffEntropy_map_measurableEmbedding {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {m μ : Measure X} [SigmaFinite m] [SigmaFinite μ]
    {f : X → Y} (hf : MeasurableEmbedding f) :
    relDiffEntropy (m.map f) (μ.map f) = relDiffEntropy m μ := by
  have := hf.sigmaFinite_map (μ := m)
  have := hf.sigmaFinite_map (μ := μ)
  rw [relDiffEntropy_def, relDiffEntropy_def]
  congr 1
  by_cases hac : μ ≪ m
  · rw [TauCeti.boltzmannEntropy_of_absolutelyContinuous (hf.absolutelyContinuous_map hac),
      TauCeti.boltzmannEntropy_of_absolutelyContinuous hac,
      TauCeti.potentialEnergy_map (by fun_prop) hf.measurable.aemeasurable]
    exact TauCeti.potentialEnergy_congr_ae
      ((hf.rnDeriv_map μ m).mono fun x hx ↦ by simp [hx])
  · have hac' : ¬ μ.map f ≪ m.map f := fun h ↦ hac fun s hs ↦ by
      have hμs := h (by rw [hf.map_apply, hf.injective.preimage_image]; exact hs)
      rwa [hf.map_apply, hf.injective.preimage_image] at hμs
    rw [TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac',
      TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac]

/-- **Closed-form multivariate Gaussian differential entropy**: for any finite index type `ι`,
mean `m : EuclideanSpace ℝ ι`, and positive-definite covariance matrix `S : Matrix ι ι ℝ`, the
Lebesgue differential entropy of `multivariateGaussian m S` equals
`((2⁻¹ * Real.log ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι * S.det) : ℝ) : EReal)`. -/
theorem relDiffEntropy_volume_multivariateGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    relDiffEntropy volume (multivariateGaussian m S) =
      ((2⁻¹ * Real.log ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι * S.det) : ℝ) : EReal) := by
  set μ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian m S
  set g : EuclideanSpace ℝ ι → ℝ := fun x ↦ Real.log (multivariateGaussianPDFReal m S x)
  have hg_eq : g = fun x ↦ -2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi) +
      Real.log S.det + ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) :=
    funext (log_multivariateGaussianPDFReal_eq m hS)
  have hquad_int : Integrable (fun x ↦ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) μ :=
    integrable_inner_toEuclideanLin_sub_of_memLp_two IsGaussian.memLp_two_id S⁻¹ m
  have hg_int : Integrable g μ := by
    rw [hg_eq]
    exact ((integrable_const _).add hquad_int).const_mul _
  have hwd : μ = volume.withDensity (multivariateGaussianPDF m S) :=
    multivariateGaussian_eq_withDensity hS m
  have hg_int_wd : Integrable g (volume.withDensity (multivariateGaussianPDF m S)) := by
    rwa [← hwd]
  have hpdf_int : Integrable
      (fun x ↦ multivariateGaussianPDFReal m S x * Real.log (multivariateGaussianPDFReal m S x))
      volume := by
    have hint := (integrable_withDensity_iff (measurable_multivariateGaussianPDF m S)
      (ae_of_all _ (multivariateGaussianPDF_lt_top m S))).mp hg_int_wd
    refine hint.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [g]
    rw [toReal_multivariateGaussianPDF, mul_comm]
  have hrn_ae : (fun x ↦ (μ.rnDeriv volume x).toReal * Real.log (μ.rnDeriv volume x).toReal)
      =ᵐ[volume]
      fun x ↦ multivariateGaussianPDFReal m S x * Real.log (multivariateGaussianPDFReal m S x) := by
    filter_upwards [rnDeriv_multivariateGaussian hS m] with x hx
    rw [hx, toReal_multivariateGaussianPDF]
  have hrn_int : Integrable
      (fun x ↦ (μ.rnDeriv volume x).toReal * Real.log (μ.rnDeriv volume x).toReal) volume :=
    hpdf_int.congr hrn_ae.symm
  have hint_eq : ∫ x, (μ.rnDeriv volume x).toReal * Real.log (μ.rnDeriv volume x).toReal ∂volume =
      ∫ x, g x ∂μ := by
    rw [integral_congr_ae hrn_ae, hwd,
      integral_withDensity_eq_integral_toReal_smul (measurable_multivariateGaussianPDF m S)
        (ae_of_all _ (multivariateGaussianPDF_lt_top m S))]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [toReal_multivariateGaussianPDF, smul_eq_mul]
  have hinv : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hg_integral : ∫ x, g x ∂μ =
      -(2⁻¹ * Real.log ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι * S.det)) := by
    rw [hg_eq, integral_const_mul,
      integral_add (integrable_const _) hquad_int,
      integral_const, probReal_univ, one_smul,
      integral_inner_toEuclideanLin_sub_eq_trace_add IsGaussian.memLp_two_id hS.inv.isHermitian m,
      integral_id_multivariateGaussian, covMatrix_multivariateGaussian m hS.posSemidef,
      hinv, Matrix.trace_one, sub_self, map_zero, inner_zero_right, add_zero]
    have hlog_card : Real.log ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι * S.det) =
        (Fintype.card ι : ℝ) * (Real.log (2 * Real.pi) + 1) + Real.log S.det := by
      rw [Real.log_mul (by positivity) hS.det_pos.ne', Real.log_pow,
        Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    rw [hlog_card]
    ring
  rw [relDiffEntropy_of_integrable (multivariateGaussian_absolutelyContinuous_volume m hS) hrn_int,
    hint_eq, hg_integral, neg_neg]

/-- Real-valued closed-form Lebesgue differential entropy of a nondegenerate multivariate Gaussian
measure `multivariateGaussian m S` on `EuclideanSpace ℝ ι`. -/
theorem toReal_relDiffEntropy_volume_multivariateGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (relDiffEntropy volume (multivariateGaussian m S)).toReal =
      (1 / 2 : ℝ) * Real.log ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι * S.det) := by
  rw [relDiffEntropy_volume_multivariateGaussian m hS, EReal.toReal_coe, one_div]

/-- Extended-real closed-form Lebesgue differential entropy of a nondegenerate multivariate Gaussian
law pushed forward to `ι → ℝ` along `WithLp.ofLp`. -/
theorem relDiffEntropy_volume_map_ofLp_multivariateGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    relDiffEntropy volume ((multivariateGaussian m S).map WithLp.ofLp) =
      ((2⁻¹ * Real.log ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι * S.det) : ℝ) : EReal) := by
  have hemb : MeasurableEmbedding (@WithLp.ofLp 2 (ι → ℝ)) :=
    (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurableEmbedding
  rw [← (PiLp.volume_preserving_ofLp ι).map_eq,
    relDiffEntropy_map_measurableEmbedding hemb,
    relDiffEntropy_volume_multivariateGaussian m hS]

/-- Real-valued closed-form Lebesgue differential entropy of a nondegenerate multivariate Gaussian
law pushed forward to `ι → ℝ` along `WithLp.ofLp`. -/
theorem toReal_relDiffEntropy_volume_map_ofLp_multivariateGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (relDiffEntropy volume ((multivariateGaussian m S).map WithLp.ofLp)).toReal =
      (1 / 2 : ℝ) * Real.log ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι * S.det) := by
  rw [relDiffEntropy_volume_map_ofLp_multivariateGaussian m hS, EReal.toReal_coe, one_div]

end DifferentialEntropy

/-! ### 2. Independent additive multivariate Gaussian mutual information -/

section AdditiveGaussianMutualInfo

/-- The sum of two independent multivariate Gaussian random vectors with means `mX, mN` and
positive-semidefinite covariances `SX, SN` is multivariate Gaussian with mean `mX + mN` and
covariance `SX + SN`. -/
theorem hasLaw_add_of_indepFun_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X N : Ω → EuclideanSpace ℝ ι} {mX mN : EuclideanSpace ℝ ι}
    {SX SN : Matrix ι ι ℝ} (hSX : SX.PosSemidef) (hSN : SN.PosSemidef)
    (hX : HasLaw X (multivariateGaussian mX SX) P)
    (hN : HasLaw N (multivariateGaussian mN SN) P)
    (hXN : IndepFun X N P) :
    HasLaw (fun ω ↦ X ω + N ω) (multivariateGaussian (mX + mN) (SX + SN)) P := by
  have hconv := TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian mX mN hSX hSN
  simpa only [hconv] using hXN.hasLaw_fun_add hX hN

private noncomputable def addGaussianKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mN : EuclideanSpace ℝ ι) (SN : Matrix ι ι ℝ) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) where
  toFun x := multivariateGaussian (x + mN) SN
  measurable' := measurable_multivariateGaussian.comp
    ((measurable_id.add_const mN).prodMk measurable_const)

@[simp]
private lemma addGaussianKernel_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mN : EuclideanSpace ℝ ι) (SN : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    addGaussianKernel mN SN x = multivariateGaussian (x + mN) SN := rfl

private instance instIsMarkovKernelAddGaussianKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mN : EuclideanSpace ℝ ι) (SN : Matrix ι ι ℝ) :
    IsMarkovKernel (addGaussianKernel mN SN) where
  isProbabilityMeasure x := by
    rw [addGaussianKernel_apply]
    infer_instance

private lemma compProd_addGaussianKernel_eq_map {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mX mN : EuclideanSpace ℝ ι) (SX : Matrix ι ι ℝ) {SN : Matrix ι ι ℝ} (hSN : SN.PosSemidef) :
    (multivariateGaussian mX SX) ⊗ₘ (addGaussianKernel mN SN) =
      ((multivariateGaussian mX SX).prod (multivariateGaussian mN SN)).map
        (fun p ↦ (p.1, p.1 + p.2)) := by
  ext s hs
  have hmap_add : ∀ x : EuclideanSpace ℝ ι,
      (multivariateGaussian mN SN).map (fun z ↦ x + z) =
        multivariateGaussian (x + mN) SN := fun x ↦ by
    have haff := TauCeti.Probability.map_affine_multivariateGaussian mN hSN 1 x
    have h1 : ∀ z : EuclideanSpace ℝ ι,
        (1 : Matrix ι ι ℝ).toEuclideanLin z + x = x + z := fun z ↦ by
      simp [add_comm]
    have h2 : (1 : Matrix ι ι ℝ).toEuclideanLin mN + x = x + mN := by
      simp [add_comm]
    have h3 : (1 : Matrix ι ι ℝ) * SN * (1 : Matrix ι ι ℝ).transpose = SN := by simp
    simpa only [h1, h2, h3] using haff
  rw [Measure.compProd_apply hs, Measure.map_apply (by fun_prop) hs,
    Measure.prod_apply (hs.preimage (by fun_prop))]
  refine lintegral_congr fun x ↦ ?_
  rw [addGaussianKernel_apply, ← hmap_add x,
    Measure.map_apply (by fun_prop) (hs.preimage measurable_prodMk_left)]
  rfl

private lemma lintegral_klDiv_addGaussian_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mX mN : EuclideanSpace ℝ ι) {SX SN : Matrix ι ι ℝ} (hSX : SX.PosSemidef) (hSN : SN.PosDef) :
    (∫⁻ x, klDiv (multivariateGaussian (x + mN) SN)
        (multivariateGaussian (mX + mN) (SX + SN)) ∂(multivariateGaussian mX SX) =
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log ((SX + SN).det / SN.det))) ∧
    (0 ≤ (1 / 2 : ℝ) * Real.log ((SX + SN).det / SN.det)) := by
  have hSXN : (SX + SN).PosDef := Matrix.PosDef.posSemidef_add hSX hSN
  set f : EuclideanSpace ℝ ι → ℝ := fun x ↦
    2⁻¹ * (Real.log ((SX + SN).det / SN.det) - (Fintype.card ι : ℝ) +
      ((SX + SN)⁻¹ * SN).trace + ⟪x - mX, (SX + SN)⁻¹.toEuclideanLin (x - mX)⟫)
  have hquad_symm : ∀ x : EuclideanSpace ℝ ι,
      ⟪(mX + mN) - (x + mN), (SX + SN)⁻¹.toEuclideanLin ((mX + mN) - (x + mN))⟫ =
        ⟪x - mX, (SX + SN)⁻¹.toEuclideanLin (x - mX)⟫ := fun x ↦ by
    have hsub : (mX + mN) - (x + mN) = -(x - mX) := by abel
    rw [hsub, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hf_kl : ∀ x : EuclideanSpace ℝ ι,
      klDiv (multivariateGaussian (x + mN) SN) (multivariateGaussian (mX + mN) (SX + SN)) =
        ENNReal.ofReal (f x) := fun x ↦ by
    rw [klDiv_multivariateGaussian (x + mN) (mX + mN) hSN hSXN, hquad_symm x]
  have hf_nonneg : ∀ x : EuclideanSpace ℝ ι, 0 ≤ f x := fun x ↦ by
    have htr := toReal_klDiv_multivariateGaussian (x + mN) (mX + mN) hSN hSXN
    rw [hquad_symm x] at htr
    change (klDiv (multivariateGaussian (x + mN) SN)
      (multivariateGaussian (mX + mN) (SX + SN))).toReal = f x at htr
    rw [← htr]
    exact ENNReal.toReal_nonneg
  have hf_int : Integrable f (multivariateGaussian mX SX) :=
    ((integrable_const _).add (integrable_inner_toEuclideanLin_sub_of_memLp_two
      IsGaussian.memLp_two_id (SX + SN)⁻¹ mX)).const_mul 2⁻¹
  have hinv : (SX + SN)⁻¹ * (SN + SX) = 1 := by
    rw [add_comm SN SX]
    exact Matrix.nonsing_inv_mul (SX + SN) (isUnit_iff_ne_zero.mpr hSXN.det_pos.ne')
  have hf_integral : ∫ x, f x ∂(multivariateGaussian mX SX) =
      (1 / 2 : ℝ) * Real.log ((SX + SN).det / SN.det) := by
    dsimp only [f]
    rw [integral_const_mul,
      integral_add (integrable_const _)
        (integrable_inner_toEuclideanLin_sub_of_memLp_two IsGaussian.memLp_two_id (SX + SN)⁻¹ mX),
      integral_const, probReal_univ, one_smul,
      integral_inner_toEuclideanLin_sub_eq_trace_add IsGaussian.memLp_two_id
        hSXN.inv.isHermitian mX,
      integral_id_multivariateGaussian, covMatrix_multivariateGaussian mX hSX,
      sub_self, map_zero, inner_zero_right, add_zero,
      add_assoc (Real.log ((SX + SN).det / SN.det) - (Fintype.card ι : ℝ)),
      ← Matrix.trace_add, ← Matrix.mul_add, hinv, Matrix.trace_one,
      sub_add_cancel, one_div]
  refine ⟨?_, ?_⟩
  · simp_rw [hf_kl]
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nonneg), hf_integral]
  · rw [← hf_integral]
    exact integral_nonneg hf_nonneg

/-- **Closed-form mutual information for independent additive multivariate Gaussians**
(`ℝ≥0∞`-valued): if `X` and `N` are independent with laws `multivariateGaussian mX SX`
(`SX.PosSemidef`) and `multivariateGaussian mN SN` (`SN.PosDef`), then
`mutualInfoRV X (fun ω ↦ X ω + N ω) P` equals
`ENNReal.ofReal ((1 / 2 : ℝ) * Real.log ((SX + SN).det / SN.det))`. -/
theorem mutualInfoRV_add_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X N : Ω → EuclideanSpace ℝ ι} {mX mN : EuclideanSpace ℝ ι}
    {SX SN : Matrix ι ι ℝ} (hSX : SX.PosSemidef) (hSN : SN.PosDef)
    (hX : HasLaw X (multivariateGaussian mX SX) P)
    (hN : HasLaw N (multivariateGaussian mN SN) P)
    (hXN : IndepFun X N P) :
    mutualInfoRV X (fun ω ↦ X ω + N ω) P =
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log ((SX + SN).det / SN.det)) := by
  have hpair_prod : P.map (fun ω ↦ (X ω, N ω)) =
      (multivariateGaussian mX SX).prod (multivariateGaussian mN SN) := by
    rw [hXN.map_prod_eq_prod_map_map hX.aemeasurable hN.aemeasurable, hX.map_eq, hN.map_eq]
  have hjoint_map : P.map (fun ω ↦ (X ω, X ω + N ω)) =
      ((multivariateGaussian mX SX).prod (multivariateGaussian mN SN)).map
        (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (p.1, p.1 + p.2)) := by
    have hcomp : (fun ω ↦ (X ω, X ω + N ω)) =
        (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (p.1, p.1 + p.2)) ∘
          (fun ω ↦ (X ω, N ω)) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      (hX.aemeasurable.prodMk hN.aemeasurable), hpair_prod]
  have hjoint : P.map (fun ω ↦ (X ω, X ω + N ω)) =
      (multivariateGaussian mX SX) ⊗ₘ (addGaussianKernel mN SN) :=
    hjoint_map.trans (compProd_addGaussianKernel_eq_map mX mN SX hSN.posSemidef).symm
  have hcomp_eq : (addGaussianKernel mN SN) ∘ₘ (multivariateGaussian mX SX) =
      multivariateGaussian (mX + mN) (SX + SN) := by
    have hpair_meas : AEMeasurable (fun ω ↦ (X ω, X ω + N ω)) P :=
      hX.aemeasurable.prodMk (hX.aemeasurable.fun_add hN.aemeasurable)
    rw [← Measure.snd_compProd, ← hjoint, Measure.snd,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hpair_meas]
    exact (hasLaw_add_of_indepFun_multivariateGaussian hSX hSN.posSemidef hX hN hXN).map_eq
  rw [mutualInfoRV_def, hjoint, ← PaperLib.InformationTheory.channelMutualInfo_def,
    channelMutualInfo_eq_lintegral_klDiv, hcomp_eq]
  simp only [addGaussianKernel_apply]
  exact (lintegral_klDiv_addGaussian_eq mX mN hSX hSN).1

/-- **Closed-form mutual information for independent additive multivariate Gaussians**
(real-valued): if `X` and `N` are independent with laws `multivariateGaussian mX SX`
(`SX.PosSemidef`) and `multivariateGaussian mN SN` (`SN.PosDef`), then
`(mutualInfoRV X (fun ω ↦ X ω + N ω) P).toReal` equals
`(1 / 2 : ℝ) * Real.log ((SX + SN).det / SN.det)`. -/
theorem toReal_mutualInfoRV_add_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X N : Ω → EuclideanSpace ℝ ι} {mX mN : EuclideanSpace ℝ ι}
    {SX SN : Matrix ι ι ℝ} (hSX : SX.PosSemidef) (hSN : SN.PosDef)
    (hX : HasLaw X (multivariateGaussian mX SX) P)
    (hN : HasLaw N (multivariateGaussian mN SN) P)
    (hXN : IndepFun X N P) :
    (mutualInfoRV X (fun ω ↦ X ω + N ω) P).toReal =
      (1 / 2 : ℝ) * Real.log ((SX + SN).det / SN.det) := by
  rw [mutualInfoRV_add_multivariateGaussian hSX hSN hX hN hXN,
    ENNReal.toReal_ofReal (lintegral_klDiv_addGaussian_eq mX mN hSX hSN).2]

/-- **Differential-entropy difference formula** for independent additive multivariate Gaussians:
`(mutualInfoRV X (fun ω ↦ X ω + N ω) P).toReal` equals `h(X + N) - h(N)`, i.e.,
`(relDiffEntropy volume (multivariateGaussian (mX + mN) (SX + SN))).toReal -`
`(relDiffEntropy volume (multivariateGaussian mN SN)).toReal`. -/
theorem toReal_mutualInfoRV_add_eq_sub_relDiffEntropy
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X N : Ω → EuclideanSpace ℝ ι} {mX mN : EuclideanSpace ℝ ι}
    {SX SN : Matrix ι ι ℝ} (hSX : SX.PosSemidef) (hSN : SN.PosDef)
    (hX : HasLaw X (multivariateGaussian mX SX) P)
    (hN : HasLaw N (multivariateGaussian mN SN) P)
    (hXN : IndepFun X N P) :
    (mutualInfoRV X (fun ω ↦ X ω + N ω) P).toReal =
      (relDiffEntropy volume (multivariateGaussian (mX + mN) (SX + SN))).toReal -
        (relDiffEntropy volume (multivariateGaussian mN SN)).toReal := by
  have hSXN : (SX + SN).PosDef := Matrix.PosDef.posSemidef_add hSX hSN
  rw [toReal_mutualInfoRV_add_multivariateGaussian hSX hSN hX hN hXN,
    toReal_relDiffEntropy_volume_multivariateGaussian (mX + mN) hSXN,
    toReal_relDiffEntropy_volume_multivariateGaussian mN hSN,
    Real.log_mul (by positivity) hSXN.det_pos.ne',
    Real.log_mul (by positivity) hSN.det_pos.ne',
    Real.log_div hSXN.det_pos.ne' hSN.det_pos.ne']
  ring

/-- **Isotropic additive white Gaussian noise specialization**: when `SN = σ2 • (1 : Matrix ι ι ℝ)`
with `0 < σ2`, `(mutualInfoRV X (fun ω ↦ X ω + N ω) P).toReal` equals
`(1 / 2 : ℝ) * Real.log ((1 : Matrix ι ι ℝ) + σ2⁻¹ • SX).det`. -/
theorem toReal_mutualInfoRV_add_smul_one_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X N : Ω → EuclideanSpace ℝ ι} {mX mN : EuclideanSpace ℝ ι}
    {SX : Matrix ι ι ℝ} {σ2 : ℝ} (hσ2 : 0 < σ2) (hSX : SX.PosSemidef)
    (hX : HasLaw X (multivariateGaussian mX SX) P)
    (hN : HasLaw N (multivariateGaussian mN (σ2 • (1 : Matrix ι ι ℝ))) P)
    (hXN : IndepFun X N P) :
    (mutualInfoRV X (fun ω ↦ X ω + N ω) P).toReal =
      (1 / 2 : ℝ) * Real.log ((1 : Matrix ι ι ℝ) + σ2⁻¹ • SX).det := by
  have hSN : (σ2 • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hσ2
  have hfactor : SX + σ2 • (1 : Matrix ι ι ℝ) = σ2 • ((1 : Matrix ι ι ℝ) + σ2⁻¹ • SX) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hσ2.ne', one_smul, add_comm]
  have hdet_num : (SX + σ2 • (1 : Matrix ι ι ℝ)).det =
      σ2 ^ Fintype.card ι * ((1 : Matrix ι ι ℝ) + σ2⁻¹ • SX).det := by
    rw [hfactor, Matrix.det_smul]
  have hdet_den : (σ2 • (1 : Matrix ι ι ℝ)).det = σ2 ^ Fintype.card ι := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
  rw [toReal_mutualInfoRV_add_multivariateGaussian hSX hSN hX hN hXN, hdet_num, hdet_den,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hσ2.ne')]

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma mutualInfoRV_comp_measurableEquiv {Ω α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSpace β₁] [MeasurableSpace β₂] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α₁} {Y : Ω → α₂} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (e₁ : α₁ ≃ᵐ β₁) (e₂ : α₂ ≃ᵐ β₂) :
    mutualInfoRV (fun ω ↦ e₁ (X ω)) (fun ω ↦ e₂ (Y ω)) P = mutualInfoRV X Y P := by
  let ρ : Measure (α₁ × α₂) := P.map (fun ω ↦ (X ω, Y ω))
  let e : α₁ × α₂ ≃ᵐ β₁ × β₂ := e₁.prodCongr e₂
  have hmap : P.map (fun ω ↦ (e₁ (X ω), e₂ (Y ω))) = ρ.map e := by
    rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable (hX.prodMk hY)]
    rfl
  have hfst : (ρ.map e).fst = ρ.fst.map e₁ := by
    rw [Measure.fst, Measure.map_map measurable_fst e.measurable,
      show Prod.fst ∘ e = e₁ ∘ Prod.fst from rfl, ← Measure.map_map e₁.measurable measurable_fst,
      ← Measure.fst]
  have hsnd : (ρ.map e).snd = ρ.snd.map e₂ := by
    rw [Measure.snd, Measure.map_map measurable_snd e.measurable,
      show Prod.snd ∘ e = e₂ ∘ Prod.snd from rfl, ← Measure.map_map e₂.measurable measurable_snd,
      ← Measure.snd]
  rw [mutualInfoRV_def, mutualInfoRV_def]
  change mutualInfo (P.map fun ω ↦ (e₁ (X ω), e₂ (Y ω))) = mutualInfo ρ
  rw [hmap, mutualInfo_def, mutualInfo_def, hfst, hsnd,
    Measure.map_prod_map _ _ e₁.measurable e₂.measurable]
  exact klDiv_map_measurableEquiv ρ (ρ.fst.prod ρ.snd) e

/-- **Coordinate-space additive multivariate Gaussian mutual information**: for independent
coordinate-valued random variables `X, N : Ω → ι → ℝ` whose `WithLp.toLp 2` lifts have laws
`multivariateGaussian mX SX` (`SX.PosSemidef`) and `multivariateGaussian mN SN` (`SN.PosDef`),
`(mutualInfoRV X (fun ω ↦ X ω + N ω) P).toReal` equals
`(1 / 2 : ℝ) * Real.log ((SX + SN).det / SN.det)`. -/
theorem toReal_mutualInfoRV_add_pi_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X N : Ω → ι → ℝ} {mX mN : EuclideanSpace ℝ ι} {SX SN : Matrix ι ι ℝ}
    (hSX : SX.PosSemidef) (hSN : SN.PosDef)
    (hX : HasLaw (fun ω ↦ WithLp.toLp 2 (X ω)) (multivariateGaussian mX SX) P)
    (hN : HasLaw (fun ω ↦ WithLp.toLp 2 (N ω)) (multivariateGaussian mN SN) P)
    (hXN : IndepFun X N P) :
    (mutualInfoRV X (fun ω ↦ X ω + N ω) P).toReal =
      (1 / 2 : ℝ) * Real.log ((SX + SN).det / SN.det) := by
  let e : (ι → ℝ) ≃ᵐ EuclideanSpace ℝ ι := MeasurableEquiv.toLp 2 (ι → ℝ)
  have hX_meas : AEMeasurable X P := by
    have hcomp : X = fun ω ↦ e.symm (WithLp.toLp 2 (X ω)) := funext fun ω ↦ by
      simp [e]
    rw [hcomp]
    exact e.symm.measurable.comp_aemeasurable hX.aemeasurable
  have hN_meas : AEMeasurable N P := by
    have hcomp : N = fun ω ↦ e.symm (WithLp.toLp 2 (N ω)) := funext fun ω ↦ by
      simp [e]
    rw [hcomp]
    exact e.symm.measurable.comp_aemeasurable hN.aemeasurable
  have hXN_lp : IndepFun (fun ω ↦ WithLp.toLp 2 (X ω)) (fun ω ↦ WithLp.toLp 2 (N ω)) P :=
    hXN.comp e.measurable e.measurable
  have hmi : mutualInfoRV X (fun ω ↦ X ω + N ω) P =
      mutualInfoRV (fun ω ↦ WithLp.toLp 2 (X ω))
        (fun ω ↦ WithLp.toLp 2 (X ω) + WithLp.toLp 2 (N ω)) P := by
    rw [← mutualInfoRV_comp_measurableEquiv hX_meas (hX_meas.fun_add hN_meas) e e]
    congr 1
  rw [hmi, toReal_mutualInfoRV_add_multivariateGaussian hSX hSN hX hN hXN_lp]

end AdditiveGaussianMutualInfo

/-! ### 3. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Intended-domain non-vacuity witness** on `EuclideanSpace ℝ (Fin 2)`: there exist a probability
space `(Ω, P)` and independent standard bivariate Gaussian random vectors `X, N` (`SX = 1`,
`SN = 1`) with strictly positive finite mutual information
`mutualInfoRV X (fun ω ↦ X ω + N ω) P = ENNReal.ofReal (Real.log 2)`. -/
theorem mutualInfoRV_add_stdGaussian_finTwo_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X N : Ω → EuclideanSpace ℝ (Fin 2)),
      HasLaw X (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) P ∧
      HasLaw N (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) P ∧
      IndepFun X N P ∧
      mutualInfoRV X (fun ω ↦ X ω + N ω) P = ENNReal.ofReal (Real.log 2) ∧
      (mutualInfoRV X (fun ω ↦ X ω + N ω) P).toReal = Real.log 2 ∧
      0 < mutualInfoRV X (fun ω ↦ X ω + N ω) P ∧
      mutualInfoRV X (fun ω ↦ X ω + N ω) P ≠ ∞ := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let P : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := μ.prod μ
  have hX : HasLaw Prod.fst μ P := measurePreserving_fst.hasLaw
  have hN : HasLaw Prod.snd μ P := measurePreserving_snd.hasLaw
  have hXN : IndepFun Prod.fst Prod.snd P :=
    (indepFun_iff_hasLaw_prodMk_prod hX hN).mpr HasLaw.id
  have hdet : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + 1).det /
      (1 : Matrix (Fin 2) (Fin 2) ℝ).det = 2 ^ 2 := by
    have htwo : (1 : Matrix (Fin 2) (Fin 2) ℝ) + 1 =
        (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      simp [two_mul]
    rw [htwo, Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
    norm_num
  have hval : (1 / 2 : ℝ) * Real.log (((1 : Matrix (Fin 2) (Fin 2) ℝ) + 1).det /
      (1 : Matrix (Fin 2) (Fin 2) ℝ).det) = Real.log 2 := by
    rw [hdet, Real.log_pow]
    norm_num
    ring
  have hmi : mutualInfoRV Prod.fst (fun p ↦ p.1 + p.2) P = ENNReal.ofReal (Real.log 2) := by
    have h := mutualInfoRV_add_multivariateGaussian
      Matrix.PosSemidef.one Matrix.PosDef.one hX hN hXN
    rwa [hval] at h
  refine ⟨EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), inferInstance, P, inferInstance,
    Prod.fst, Prod.snd, hX, hN, hXN, hmi, ?_, ?_, ?_⟩
  · rw [hmi, ENNReal.toReal_ofReal (Real.log_pos one_lt_two).le]
  · rw [hmi, ENNReal.ofReal_pos]
    exact Real.log_pos one_lt_two
  · rw [hmi]
    exact ENNReal.ofReal_ne_top

/-- **Boundary sharpness witness for singular signal covariance**: for any finite index type `ι`,
taking degenerate signal covariance `SX = 0` (`PosSemidef`, not `PosDef` when `Nonempty ι`) and
identity noise covariance `SN = 1` gives `mutualInfoRV X (fun ω ↦ X ω + N ω) P = 0`. -/
theorem mutualInfoRV_add_zero_signal_witness.{u}
    (ι : Type u) [Fintype ι] [DecidableEq ι] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X N : Ω → EuclideanSpace ℝ ι),
      HasLaw X (multivariateGaussian 0 (0 : Matrix ι ι ℝ)) P ∧
      HasLaw N (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) P ∧
      IndepFun X N P ∧
      mutualInfoRV X (fun ω ↦ X ω + N ω) P = 0 ∧
      (mutualInfoRV X (fun ω ↦ X ω + N ω) P).toReal = 0 := by
  let μX : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 (0 : Matrix ι ι ℝ)
  let μN : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 (1 : Matrix ι ι ℝ)
  let P : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) := μX.prod μN
  have hX : HasLaw Prod.fst μX P := measurePreserving_fst.hasLaw
  have hN : HasLaw Prod.snd μN P := measurePreserving_snd.hasLaw
  have hXN : IndepFun Prod.fst Prod.snd P :=
    (indepFun_iff_hasLaw_prodMk_prod hX hN).mpr HasLaw.id
  have hmi : mutualInfoRV Prod.fst (fun p ↦ p.1 + p.2) P = 0 := by
    rw [mutualInfoRV_add_multivariateGaussian Matrix.PosSemidef.zero Matrix.PosDef.one hX hN hXN]
    simp
  refine ⟨EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, inferInstance, P, inferInstance,
    Prod.fst, Prod.snd, hX, hN, hXN, hmi, ?_⟩
  simp [hmi]

end Witnesses

end InformationTheory
