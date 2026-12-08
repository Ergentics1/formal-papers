module

public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Group.Convolution
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Complex Scalar Gaussian Channels and AWGN Capacity

This module formalizes the scalar complex additive white Gaussian noise (AWGN) channel and proves
its Shannon capacity theorem under an average second-moment input power constraint via Kemperman's
variational identity and multivariate Gaussian relative entropy.

## Main declarations

* `InformationTheory.complexToR2`, `InformationTheory.complexToR2_def`,
  `InformationTheory.complexToR2_apply`, `InformationTheory.complexToR2_symm_apply`,
  `InformationTheory.norm_complexToR2`, `InformationTheory.inner_complexToR2_self`:
  measurable isomorphism between `ℂ` and `EuclideanSpace ℝ (Fin 2)` preserving the Euclidean
  inner product and norm.
* `InformationTheory.complexGaussian1D`, `InformationTheory.complexGaussian1D_def`,
  `InformationTheory.isProbabilityMeasure_complexGaussian1D`,
  `InformationTheory.isGaussian_complexGaussian1D`,
  `InformationTheory.complexGaussian1D_zero_var`,
  `InformationTheory.complexGaussian1D_of_nonpos`,
  `InformationTheory.memLp_id_complexGaussian1D`,
  `InformationTheory.integrable_norm_sq_complexGaussian1D`,
  `InformationTheory.integral_id_complexGaussian1D`,
  `InformationTheory.integral_norm_sq_sub_complexGaussian1D`,
  `InformationTheory.integral_norm_sq_complexGaussian1D`,
  `InformationTheory.map_complexToR2_complexGaussian1D`,
  `InformationTheory.map_const_mul_complexGaussian1D`:
  scalar proper complex Gaussian probability measure $\mathcal{CN}(m, v)$ on `ℂ` with variance
  split `(v / 2) • 1` in planar coordinates.
* `InformationTheory.complexAWGNKernel`, `InformationTheory.complexAWGNKernel_def`,
  `InformationTheory.complexAWGNKernel_apply`,
  `InformationTheory.isMarkovKernel_complexAWGNKernel`,
  `InformationTheory.map_complexToR2_comp_complexAWGNKernel`,
  `InformationTheory.comp_complexAWGNKernel_complexGaussian1D`:
  complex scalar AWGN Markov kernel $x \mapsto \mathcal{CN}(g x, \sigma^2)$ and exact Gaussian
  output convolution law.
* `InformationTheory.klDiv_complexGaussian1D_ne_top`,
  `InformationTheory.toReal_klDiv_complexGaussian1D`,
  `InformationTheory.klDiv_complexGaussian1D`,
  `InformationTheory.toReal_klDiv_complexGaussian1D_awgn`,
  `InformationTheory.klDiv_complexGaussian1D_awgn`:
  closed-form Kullback–Leibler divergence between nondegenerate scalar complex Gaussian laws.
* `InformationTheory.complexAWGNCapacityNats`, `InformationTheory.complexAWGNCapacityBits`:
  complex AWGN channel capacity $\log(1 + P \|g\|^2 / \sigma^2)$ in nats and
  $\log_2(1 + P \|g\|^2 / \sigma^2)$ in bits, with zero, nonnegativity, positivity, and
  monotonicity API.
* `InformationTheory.channelMutualInfo_add_klDiv_comp_complexAWGNKernel`,
  `InformationTheory.channelMutualInfo_complexAWGNKernel_le`,
  `InformationTheory.toReal_channelMutualInfo_complexAWGNKernel_div_log_two_le`,
  `InformationTheory.channelMutualInfo_complexGaussian1D_complexAWGNKernel`,
  `InformationTheory.toReal_channelMutualInfo_complexGaussian1D_complexAWGNKernel_div_log_two`:
  Kemperman converse under $\int \|x\|^2\,d\mu \le P$ and exact attainment at
  $\mathcal{CN}(0, P)$.
* `InformationTheory.complexAWGNCapacityBits_one_one_one`,
  `InformationTheory.channelMutualInfo_complexGaussian1D_zero_one_awgn_one_one`,
  `InformationTheory.complexAWGN_sharp_witness`:
  concrete non-vacuity and sharpness witnesses at $g = 1, P = 1, \sigma^2 = 1$ alongside a
  strictly sub-capacity deterministic Dirac input.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open PaperLib.InformationTheory (channelMutualInfo)
open scoped ENNReal NNReal ComplexOrder Matrix RealInnerProductSpace

namespace InformationTheory

/-! ### Planar real equivalence on `ℂ` -/

section PlanarEquivalence

/-- Measurable equivalence identifying `ℂ` with `EuclideanSpace ℝ (Fin 2)` via
`z ↦ WithLp.toLp 2 ![z.re, z.im]`. -/
noncomputable def complexToR2 : ℂ ≃ᵐ EuclideanSpace ℝ (Fin 2) where
  toFun z := WithLp.toLp 2 ![z.re, z.im]
  invFun x := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
  left_inv z := by simp
  right_inv x := by
    ext i
    fin_cases i <;> simp
  measurable_toFun := by
    have hpi : Measurable fun z : ℂ ↦ ![z.re, z.im] :=
      Measurable.of_eval fun i ↦ by fin_cases i <;> dsimp <;> fun_prop
    exact (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp hpi
  measurable_invFun := by
    have h0 : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 := by fun_prop
    have h1 : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 := by fun_prop
    exact (Complex.continuous_ofReal.measurable.comp h0).add
      ((Complex.continuous_ofReal.measurable.comp h1).mul measurable_const)

/-- Definitional unfolding of `complexToR2`. -/
theorem complexToR2_def :
    (complexToR2 : ℂ → EuclideanSpace ℝ (Fin 2)) = fun z ↦ WithLp.toLp 2 ![z.re, z.im] :=
  (rfl)

/-- Forward evaluation of `complexToR2` on `z : ℂ`. -/
theorem complexToR2_apply (z : ℂ) :
    complexToR2 z = WithLp.toLp 2 ![z.re, z.im] :=
  (rfl)

/-- Zeroth real coordinate of `complexToR2 z`. -/
@[simp, grind =]
theorem complexToR2_eval_zero (z : ℂ) : complexToR2 z 0 = z.re :=
  (rfl)

/-- First real coordinate of `complexToR2 z`. -/
@[simp, grind =]
theorem complexToR2_eval_one (z : ℂ) : complexToR2 z 1 = z.im :=
  (rfl)

/-- Inverse evaluation of `complexToR2` on `x : EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem complexToR2_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    complexToR2.symm x = (x 0 : ℂ) + (x 1 : ℂ) * Complex.I :=
  (rfl)

/-- `complexToR2` preserves zero. -/
@[simp, grind =]
theorem complexToR2_zero : complexToR2 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- `complexToR2` is additive. -/
@[simp, grind =]
theorem complexToR2_add (z w : ℂ) :
    complexToR2 (z + w) = complexToR2 z + complexToR2 w := by
  ext i
  fin_cases i <;> simp

/-- `complexToR2` preserves subtraction. -/
@[simp, grind =]
theorem complexToR2_sub (z w : ℂ) :
    complexToR2 (z - w) = complexToR2 z - complexToR2 w := by
  ext i
  fin_cases i <;> simp

/-- `complexToR2` preserves negation. -/
@[simp, grind =]
theorem complexToR2_neg (z : ℂ) : complexToR2 (-z) = -complexToR2 z := by
  ext i
  fin_cases i <;> simp

/-- `complexToR2` is `ℝ`-homogeneous. -/
theorem complexToR2_smul (c : ℝ) (z : ℂ) :
    complexToR2 (c • z) = c • complexToR2 z := by
  ext i
  fin_cases i <;> simp

/-- Real Euclidean inner product on `complexToR2` images. -/
theorem inner_complexToR2 (z w : ℂ) :
    ⟪complexToR2 z, complexToR2 w⟫ = z.re * w.re + z.im * w.im := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

/-- Self inner product of `complexToR2 z` equals `‖z‖ ^ 2`. -/
theorem inner_complexToR2_self (z : ℂ) :
    ⟪complexToR2 z, complexToR2 z⟫ = ‖z‖ ^ 2 := by
  rw [inner_complexToR2, Complex.sq_norm, Complex.normSq_apply]

/-- `complexToR2` is norm-preserving. -/
@[simp, grind =]
theorem norm_complexToR2 (z : ℂ) : ‖complexToR2 z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    inner_complexToR2_self]

end PlanarEquivalence

/-! ### Scalar proper complex Gaussian measure -/

section ComplexGaussian1D

/-- The scalar **proper complex Gaussian measure** $\mathcal{CN}(m, v)$ on `ℂ` with mean
`m : ℂ` and complex variance `v : ℝ`, defined as the singleton coordinate marginal of
`TauCeti.Probability.properComplexGaussianMeasure`. When `v ≤ 0`, it reduces to `Measure.dirac m`.
-/
noncomputable def complexGaussian1D (m : ℂ) (v : ℝ) : Measure ℂ :=
  (TauCeti.Probability.properComplexGaussianMeasure
    (fun _ : Unit ↦ m) (Matrix.of fun _ _ ↦ (v : ℂ))).map (· ())

/-- Definitional unfolding of `complexGaussian1D`. -/
theorem complexGaussian1D_def (m : ℂ) (v : ℝ) :
    complexGaussian1D m v =
      (TauCeti.Probability.properComplexGaussianMeasure
        (fun _ : Unit ↦ m) (Matrix.of fun _ _ ↦ (v : ℂ))).map (· ()) :=
  (rfl)

/-- Every `complexGaussian1D m v` is a Borel probability measure on `ℂ`. -/
instance isProbabilityMeasure_complexGaussian1D (m : ℂ) (v : ℝ) :
    IsProbabilityMeasure (complexGaussian1D m v) := by
  rw [complexGaussian1D_def]
  infer_instance

/-- Every `complexGaussian1D m v` is a Gaussian measure on `ℂ` regarded as a real Banach space. -/
instance isGaussian_complexGaussian1D (m : ℂ) (v : ℝ) :
    IsGaussian (complexGaussian1D m v) := by
  rw [complexGaussian1D_def]
  change IsGaussian
    ((TauCeti.Probability.properComplexGaussianMeasure (fun _ : Unit ↦ m)
        (Matrix.of fun _ _ ↦ (v : ℂ))).map
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℂ) ()))
  infer_instance

/-- Zero-variance `complexGaussian1D m 0` equals the point mass `Measure.dirac m`. -/
@[simp, grind =]
theorem complexGaussian1D_zero_var (m : ℂ) :
    complexGaussian1D m 0 = Measure.dirac m := by
  have hzero : (Matrix.of fun _ _ : Unit ↦ ((0 : ℝ) : ℂ)) = 0 := by
    ext i j
    simp
  rw [complexGaussian1D_def, hzero, TauCeti.Probability.properComplexGaussianMeasure_zero,
    Measure.map_dirac' (measurable_pi_apply ())]

/-- Nonpositive-variance `complexGaussian1D m v` (`v ≤ 0`) equals the point mass
`Measure.dirac m`. -/
theorem complexGaussian1D_of_nonpos (m : ℂ) {v : ℝ} (hv : v ≤ 0) :
    complexGaussian1D m v = Measure.dirac m := by
  rcases hv.eq_or_lt with rfl | hneg
  · exact complexGaussian1D_zero_var m
  · have hnot : ¬ (Matrix.of fun _ _ : Unit ↦ (v : ℂ)).PosSemidef := by
      have hdiag : (Matrix.of fun _ _ : Unit ↦ (v : ℂ)) =
          Matrix.diagonal (fun _ : Unit ↦ (v : ℂ)) := by
        ext i j
        simp
      rw [hdiag, Matrix.posSemidef_diagonal_iff]
      intro hpos
      have hv0 : 0 ≤ v := (Complex.nonneg_iff.mp (hpos ())).1
      linarith
    rw [complexGaussian1D_def,
      TauCeti.Probability.properComplexGaussianMeasure_of_not_posSemidef (fun _ : Unit ↦ m) hnot,
      Measure.map_dirac' (measurable_pi_apply ())]

private lemma posSemidef_unitMatrix_ofReal {v : ℝ} (hv : 0 ≤ v) :
    (Matrix.of fun _ _ : Unit ↦ (v : ℂ)).PosSemidef := by
  have hdiag : (Matrix.of fun _ _ : Unit ↦ (v : ℂ)) =
      Matrix.diagonal (fun _ : Unit ↦ (v : ℂ)) := by
    ext i j
    simp
  rw [hdiag]
  exact Matrix.PosSemidef.diagonal fun _ ↦ Complex.nonneg_iff.mpr ⟨hv, rfl⟩

/-- The identity map on `ℂ` belongs to `L^p(complexGaussian1D m v)` for all finite `p`. -/
theorem memLp_id_complexGaussian1D (m : ℂ) (v : ℝ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp id p (complexGaussian1D m v) :=
  IsGaussian.memLp_id (complexGaussian1D m v) p hp

/-- The squared modulus `z ↦ ‖z‖ ^ 2` is integrable under `complexGaussian1D m v`. -/
theorem integrable_norm_sq_complexGaussian1D (m : ℂ) (v : ℝ) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (complexGaussian1D m v) :=
  (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp
    (memLp_id_complexGaussian1D m v 2 (by simp))

/-- The Bochner mean of `complexGaussian1D m v` equals `m`. -/
@[simp, grind =]
theorem integral_id_complexGaussian1D (m : ℂ) (v : ℝ) :
    ∫ z, z ∂complexGaussian1D m v = m := by
  let L : (Unit → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℂ) ()
  have hL_eval : (fun z : Unit → ℂ ↦ z ()) = L := rfl
  have hm : Measurable (fun z : Unit → ℂ ↦ z ()) := measurable_pi_apply ()
  rw [complexGaussian1D_def, integral_map hm.aemeasurable (by fun_prop)]
  simp only [hL_eval]
  rw [L.integral_comp_id_comm IsGaussian.integrable_id,
    TauCeti.Probability.integral_id_properComplexGaussianMeasure]
  rfl

/-- Centered second moment of `complexGaussian1D m v`: for `0 ≤ v`,
`∫ z, ‖z - m‖ ^ 2 ∂complexGaussian1D m v = v`. -/
@[simp, grind =]
theorem integral_norm_sq_sub_complexGaussian1D (m : ℂ) {v : ℝ} (hv : 0 ≤ v) :
    ∫ z, ‖z - m‖ ^ 2 ∂complexGaussian1D m v = v := by
  have hm : Measurable (fun z : Unit → ℂ ↦ z ()) := measurable_pi_apply ()
  rw [complexGaussian1D_def, integral_map hm.aemeasurable (by fun_prop)]
  simpa using TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
    (fun _ : Unit ↦ m) (posSemidef_unitMatrix_ofReal hv) ()

/-- Second moment of a centered scalar proper complex Gaussian: for `0 ≤ v`,
`∫ z, ‖z‖ ^ 2 ∂complexGaussian1D 0 v = v`. -/
@[simp, grind =]
theorem integral_norm_sq_complexGaussian1D {v : ℝ} (hv : 0 ≤ v) :
    ∫ z, ‖z‖ ^ 2 ∂complexGaussian1D 0 v = v := by
  simpa using integral_norm_sq_sub_complexGaussian1D 0 hv

/-- Pushing forward `complexGaussian1D m v` (`0 ≤ v`) by `complexToR2` produces the bivariate
real Gaussian `multivariateGaussian (complexToR2 m) ((v / 2) • 1)`. -/
theorem map_complexToR2_complexGaussian1D (m : ℂ) {v : ℝ} (hv : 0 ≤ v) :
    (complexGaussian1D m v).map complexToR2 =
      multivariateGaussian (complexToR2 m) ((v / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have hm : Measurable (fun z : Unit → ℂ ↦ z ()) := measurable_pi_apply ()
  rw [complexGaussian1D_def, Measure.map_map complexToR2.measurable hm]
  simpa [Function.comp_def, complexToR2_apply] using
    TauCeti.Probability.map_finTwo_re_im_eval_properComplexGaussianMeasure
      (fun _ : Unit ↦ m) (posSemidef_unitMatrix_ofReal hv) ()

/-- Multiplying a scalar proper complex Gaussian by `g : ℂ` yields
`complexGaussian1D (g * m) (v * ‖g‖ ^ 2)`. -/
theorem map_const_mul_complexGaussian1D (g m : ℂ) {v : ℝ} (hv : 0 ≤ v) :
    (complexGaussian1D m v).map (g * ·) = complexGaussian1D (g * m) (v * ‖g‖ ^ 2) := by
  let C : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (v : ℂ)
  let L : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ g
  have hC : C.PosSemidef := posSemidef_unitMatrix_ofReal hv
  have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure
    (fun _ : Unit ↦ m) hC L 0
  have hmap : (fun x : ℂ ↦ g * x) ∘ (fun z : Unit → ℂ ↦ z ()) =
      (fun z : Unit → ℂ ↦ z ()) ∘ (fun z : Unit → ℂ ↦ L *ᵥ z + 0) := by
    funext z
    simp [L, Matrix.mulVec, dotProduct]
  have hmean : L *ᵥ (fun _ : Unit ↦ m) + 0 = fun _ : Unit ↦ g * m := by
    ext ⟨⟩
    simp [L, Matrix.mulVec, dotProduct]
  have hcov : L * C * Lᴴ = Matrix.of fun _ _ : Unit ↦ ((v * ‖g‖ ^ 2 : ℝ) : ℂ) := by
    ext ⟨⟩ ⟨⟩
    simp only [L, C, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
      Fintype.sum_unique, Complex.star_def]
    calc
      g * (v : ℂ) * starRingEnd ℂ g = (v : ℂ) * (g * starRingEnd ℂ g) := by ring
      _ = (v : ℂ) * (Complex.normSq g : ℂ) := by rw [Complex.mul_conj]
      _ = ((v * ‖g‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  have hm : Measurable (fun z : Unit → ℂ ↦ z ()) := measurable_pi_apply ()
  rw [complexGaussian1D_def, Measure.map_map (by fun_prop) hm, hmap,
    ← Measure.map_map hm (by fun_prop), haff, hmean, hcov, ← complexGaussian1D_def]

end ComplexGaussian1D

/-! ### Complex scalar AWGN Markov kernel and output convolution law -/

section ComplexAWGNKernel

/-- The **complex scalar AWGN Markov kernel** with channel gain `g : ℂ` and noise variance
`σSq : ℝ`, sending an input symbol `x : ℂ` to `complexGaussian1D (g * x) σSq`. -/
noncomputable def complexAWGNKernel (g : ℂ) (σSq : ℝ) : Kernel ℂ ℂ where
  toFun x := complexGaussian1D (g * x) σSq
  measurable' := by
    have hparam : Measurable fun x : ℂ ↦
        ((fun _ : Unit ↦ g * x), (fun _ _ : Unit ↦ (σSq : ℂ))) :=
      (Measurable.of_eval fun _ ↦ by fun_prop).prodMk measurable_const
    have hcomp := TauCeti.Probability.measurable_properComplexGaussianMeasure.comp hparam
    exact (Measure.measurable_map (fun z : Unit → ℂ ↦ z ()) (measurable_pi_apply ())).comp hcomp

/-- Definitional unfolding of `complexAWGNKernel`. -/
theorem complexAWGNKernel_def (g : ℂ) (σSq : ℝ) :
    (complexAWGNKernel g σSq : ℂ → Measure ℂ) = fun x ↦ complexGaussian1D (g * x) σSq :=
  (rfl)

/-- Application of `complexAWGNKernel` at an input symbol `x : ℂ`. -/
@[simp, grind =]
theorem complexAWGNKernel_apply (g : ℂ) (σSq : ℝ) (x : ℂ) :
    complexAWGNKernel g σSq x = complexGaussian1D (g * x) σSq :=
  (rfl)

/-- `complexAWGNKernel g σSq` is a Markov kernel on `ℂ`. -/
instance isMarkovKernel_complexAWGNKernel (g : ℂ) (σSq : ℝ) :
    IsMarkovKernel (complexAWGNKernel g σSq) :=
  ⟨fun x ↦ by rw [complexAWGNKernel_apply]; infer_instance⟩

private lemma posSemidef_finTwo_scale {a : ℝ} (ha : 0 ≤ a) :
    (a • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
  have hdiag : a • (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ ↦ a) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hdiag]
  exact Matrix.PosSemidef.diagonal fun _ ↦ ha

private lemma posDef_finTwo_scale {a : ℝ} (ha : 0 < a) :
    (a • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
  have hdiag : a • (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ ↦ a) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hdiag]
  exact Matrix.PosDef.diagonal fun _ ↦ ha

/-- In planar `EuclideanSpace ℝ (Fin 2)` coordinates, the output law of `complexAWGNKernel g σSq`
(`0 ≤ σSq`) on any measure `μ` is the additive convolution of `μ.map (fun x ↦
complexToR2 (g * x))` with the centered noise Gaussian `multivariateGaussian 0 ((σSq / 2) • 1)`. -/
theorem map_complexToR2_comp_complexAWGNKernel (μ : Measure ℂ)
    (g : ℂ) {σSq : ℝ} (hσ : 0 ≤ σSq) :
    ((complexAWGNKernel g σSq) ∘ₘ μ).map complexToR2 =
      (μ.map (fun x ↦ complexToR2 (g * x))) ∗
        multivariateGaussian 0 ((σSq / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := (σSq / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hS : S.PosSemidef := posSemidef_finTwo_scale (div_nonneg hσ (by norm_num))
  ext s hs
  rw [Measure.map_apply complexToR2.measurable hs,
    Measure.bind_apply (complexToR2.measurable hs) (Kernel.aemeasurable _),
    ← lintegral_indicator_one hs, Measure.lintegral_conv (measurable_one.indicator hs),
    lintegral_map (by fun_prop) (by fun_prop)]
  refine lintegral_congr fun x ↦ ?_
  rw [← Measure.map_apply complexToR2.measurable hs, complexAWGNKernel_apply,
    map_complexToR2_complexGaussian1D (g * x) hσ]
  have hshift := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin 2)) hS (complexToR2 (g * x)) 1
  simp only [one_smul, add_zero, one_pow] at hshift
  rw [← hshift, ← lintegral_indicator_one hs,
    lintegral_map (measurable_one.indicator hs) (by fun_prop)]

/-- Exact output distribution of `complexAWGNKernel g σSq` under a scalar proper complex Gaussian
input `complexGaussian1D m P` (`0 ≤ P`, `0 ≤ σSq`):
`(complexAWGNKernel g σSq) ∘ₘ (complexGaussian1D m P) =
  complexGaussian1D (g * m) (P * ‖g‖ ^ 2 + σSq)`. -/
theorem comp_complexAWGNKernel_complexGaussian1D (g m : ℂ) {P σSq : ℝ}
    (hP : 0 ≤ P) (hσ : 0 ≤ σSq) :
    (complexAWGNKernel g σSq) ∘ₘ (complexGaussian1D m P) =
      complexGaussian1D (g * m) (P * ‖g‖ ^ 2 + σSq) := by
  apply MeasurableEquiv.map_measurableEquiv_injective complexToR2
  rw [map_complexToR2_comp_complexAWGNKernel (complexGaussian1D m P) g hσ,
    map_complexToR2_complexGaussian1D (g * m) (by positivity)]
  have hmap_mul : (complexGaussian1D m P).map (fun x ↦ complexToR2 (g * x)) =
      multivariateGaussian (complexToR2 (g * m))
        (((P * ‖g‖ ^ 2) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    have hcomp : (fun x : ℂ ↦ complexToR2 (g * x)) = complexToR2 ∘ (g * ·) := rfl
    rw [hcomp, ← Measure.map_map complexToR2.measurable (by fun_prop),
      map_const_mul_complexGaussian1D g m hP,
      map_complexToR2_complexGaussian1D (g * m) (mul_nonneg hP (sq_nonneg _))]
  rw [hmap_mul, TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian
    (complexToR2 (g * m)) 0
    (posSemidef_finTwo_scale (div_nonneg (mul_nonneg hP (sq_nonneg _)) (by norm_num)))
    (posSemidef_finTwo_scale (div_nonneg hσ (by norm_num))), add_zero, ← add_smul,
    ← add_div]

/-- Centered specialization of `comp_complexAWGNKernel_complexGaussian1D`:
`(complexAWGNKernel g σSq) ∘ₘ (complexGaussian1D 0 P) =
  complexGaussian1D 0 (P * ‖g‖ ^ 2 + σSq)`. -/
theorem comp_complexAWGNKernel_complexGaussian1D_zero (g : ℂ) {P σSq : ℝ}
    (hP : 0 ≤ P) (hσ : 0 ≤ σSq) :
    (complexAWGNKernel g σSq) ∘ₘ (complexGaussian1D 0 P) =
      complexGaussian1D 0 (P * ‖g‖ ^ 2 + σSq) := by
  simpa only [mul_zero] using comp_complexAWGNKernel_complexGaussian1D g 0 hP hσ

end ComplexAWGNKernel

/-! ### Complex Gaussian KL divergence, AWGN capacity, converse, and attainment -/

section CapacityAndConverse

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- Relative entropy between two nondegenerate scalar proper complex Gaussian measures on `ℂ` is
finite. -/
theorem klDiv_complexGaussian1D_ne_top (m₁ m₂ : ℂ) {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    klDiv (complexGaussian1D m₁ v₁) (complexGaussian1D m₂ v₂) ≠ ∞ := by
  rw [← klDiv_map_measurableEquiv _ _ complexToR2,
    map_complexToR2_complexGaussian1D m₁ hv₁.le,
    map_complexToR2_complexGaussian1D m₂ hv₂.le]
  exact klDiv_multivariateGaussian_ne_top
    (posDef_finTwo_scale (div_pos hv₁ (by norm_num)))
    (posDef_finTwo_scale (div_pos hv₂ (by norm_num)))

/-- Real-valued closed form for the Kullback–Leibler divergence between two nondegenerate scalar
proper complex Gaussian measures on `ℂ`:
`(klDiv (complexGaussian1D m₁ v₁) (complexGaussian1D m₂ v₂)).toReal =
  Real.log (v₂ / v₁) + (v₁ + ‖m₁ - m₂‖ ^ 2) / v₂ - 1`. -/
theorem toReal_klDiv_complexGaussian1D (m₁ m₂ : ℂ) {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    (klDiv (complexGaussian1D m₁ v₁) (complexGaussian1D m₂ v₂)).toReal =
      Real.log (v₂ / v₁) + (v₁ + ‖m₁ - m₂‖ ^ 2) / v₂ - 1 := by
  let S₁ : Matrix (Fin 2) (Fin 2) ℝ := (v₁ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let S₂ : Matrix (Fin 2) (Fin 2) ℝ := (v₂ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hS₁ : S₁.PosDef := posDef_finTwo_scale (div_pos hv₁ (by norm_num))
  have hS₂ : S₂.PosDef := posDef_finTwo_scale (div_pos hv₂ (by norm_num))
  have hdet₁ : S₁.det = (v₁ / 2) ^ 2 := by
    simp [S₁, Fintype.card_fin]
  have hdet₂ : S₂.det = (v₂ / 2) ^ 2 := by
    simp [S₂, Fintype.card_fin]
  have hdet_div : S₂.det / S₁.det = (v₂ / v₁) ^ 2 := by
    rw [hdet₁, hdet₂]
    field_simp [hv₁.ne', hv₂.ne']
  have hS₂_inv : S₂⁻¹ = (v₂ / 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [S₂]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ (div_pos hv₂ (by norm_num)).ne', one_smul]
  have htrace : (S₂⁻¹ * S₁).trace = 2 * (v₁ / v₂) := by
    dsimp only [S₁]
    rw [hS₂_inv, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    norm_num
    field_simp [hv₂.ne']
  have hlin : S₂⁻¹.toEuclideanLin (complexToR2 (m₂ - m₁)) =
      (v₂ / 2)⁻¹ • complexToR2 (m₂ - m₁) := by
    rw [hS₂_inv]
    simp
  have hquad : ⟪complexToR2 m₂ - complexToR2 m₁,
      S₂⁻¹.toEuclideanLin (complexToR2 m₂ - complexToR2 m₁)⟫ =
      (2 / v₂) * ‖m₁ - m₂‖ ^ 2 := by
    rw [← complexToR2_sub, hlin, real_inner_smul_right, inner_complexToR2_self, norm_sub_rev]
    field_simp [hv₂.ne']
  rw [← klDiv_map_measurableEquiv _ _ complexToR2,
    map_complexToR2_complexGaussian1D m₁ hv₁.le,
    map_complexToR2_complexGaussian1D m₂ hv₂.le,
    toReal_klDiv_multivariateGaussian (complexToR2 m₁) (complexToR2 m₂) hS₁ hS₂,
    hdet_div, Real.log_pow, htrace, hquad]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  field_simp [hv₂.ne']
  ring

/-- Extended-nonnegative closed form for the Kullback–Leibler divergence between two nondegenerate
scalar proper complex Gaussian measures on `ℂ`. -/
theorem klDiv_complexGaussian1D (m₁ m₂ : ℂ) {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    klDiv (complexGaussian1D m₁ v₁) (complexGaussian1D m₂ v₂) =
      ENNReal.ofReal (Real.log (v₂ / v₁) + (v₁ + ‖m₁ - m₂‖ ^ 2) / v₂ - 1) := by
  rw [← ENNReal.ofReal_toReal (klDiv_complexGaussian1D_ne_top m₁ m₂ hv₁ hv₂),
    toReal_klDiv_complexGaussian1D m₁ m₂ hv₁ hv₂]

/-- Real-valued pointwise KL divergence between the AWGN output at input `x` and the centered
capacity-achieving Gaussian output `complexGaussian1D 0 (P * ‖g‖ ^ 2 + σSq)`. -/
theorem toReal_klDiv_complexGaussian1D_awgn (g x : ℂ) {P σSq : ℝ}
    (hP : 0 ≤ P) (hσ : 0 < σSq) :
    (klDiv (complexGaussian1D (g * x) σSq)
        (complexGaussian1D 0 (P * ‖g‖ ^ 2 + σSq))).toReal =
      Real.log (1 + P * ‖g‖ ^ 2 / σSq) +
        ‖g‖ ^ 2 * (‖x‖ ^ 2 - P) / (P * ‖g‖ ^ 2 + σSq) := by
  have hden : 0 < P * ‖g‖ ^ 2 + σSq := by positivity
  rw [toReal_klDiv_complexGaussian1D (g * x) 0 hσ hden, sub_zero, norm_mul, mul_pow]
  have hratio : (P * ‖g‖ ^ 2 + σSq) / σSq = 1 + P * ‖g‖ ^ 2 / σSq := by
    field_simp [hσ.ne']
    ring
  rw [hratio]
  field_simp [hden.ne']
  ring

/-- Extended-nonnegative pointwise KL divergence between the AWGN output at input `x` and the
centered capacity-achieving Gaussian output `complexGaussian1D 0 (P * ‖g‖ ^ 2 + σSq)`. -/
theorem klDiv_complexGaussian1D_awgn (g x : ℂ) {P σSq : ℝ}
    (hP : 0 ≤ P) (hσ : 0 < σSq) :
    klDiv (complexGaussian1D (g * x) σSq)
        (complexGaussian1D 0 (P * ‖g‖ ^ 2 + σSq)) =
      ENNReal.ofReal (Real.log (1 + P * ‖g‖ ^ 2 / σSq) +
        ‖g‖ ^ 2 * (‖x‖ ^ 2 - P) / (P * ‖g‖ ^ 2 + σSq)) := by
  have hden : 0 < P * ‖g‖ ^ 2 + σSq := by positivity
  rw [← ENNReal.ofReal_toReal (klDiv_complexGaussian1D_ne_top (g * x) 0 hσ hden),
    toReal_klDiv_complexGaussian1D_awgn g x hP hσ]

/-- **Complex AWGN channel capacity in nats** per channel use,
`Real.log (1 + P * ‖g‖ ^ 2 / σSq)`, for channel gain `g : ℂ`, input power budget `P : ℝ`,
and noise variance `σSq : ℝ`. -/
noncomputable def complexAWGNCapacityNats (g : ℂ) (P σSq : ℝ) : ℝ :=
  Real.log (1 + P * ‖g‖ ^ 2 / σSq)

/-- Definitional unfolding of `complexAWGNCapacityNats`. -/
theorem complexAWGNCapacityNats_def (g : ℂ) (P σSq : ℝ) :
    complexAWGNCapacityNats g P σSq = Real.log (1 + P * ‖g‖ ^ 2 / σSq) :=
  (rfl)

/-- **Complex AWGN channel capacity in bits** per channel use,
`Real.logb 2 (1 + P * ‖g‖ ^ 2 / σSq)`, for channel gain `g : ℂ`, input power budget `P : ℝ`,
and noise variance `σSq : ℝ`. -/
noncomputable def complexAWGNCapacityBits (g : ℂ) (P σSq : ℝ) : ℝ :=
  Real.logb 2 (1 + P * ‖g‖ ^ 2 / σSq)

/-- Definitional unfolding of `complexAWGNCapacityBits`. -/
theorem complexAWGNCapacityBits_def (g : ℂ) (P σSq : ℝ) :
    complexAWGNCapacityBits g P σSq = Real.logb 2 (1 + P * ‖g‖ ^ 2 / σSq) :=
  (rfl)

/-- Conversion between bit and nat capacities of the complex AWGN channel. -/
theorem complexAWGNCapacityBits_eq_div_log_two (g : ℂ) (P σSq : ℝ) :
    complexAWGNCapacityBits g P σSq = complexAWGNCapacityNats g P σSq / Real.log 2 :=
  (rfl)

/-- Zero channel gain gives zero nat capacity. -/
@[simp, grind =]
theorem complexAWGNCapacityNats_zero_gain (P σSq : ℝ) :
    complexAWGNCapacityNats 0 P σSq = 0 := by
  simp [complexAWGNCapacityNats_def]

/-- Zero input power budget gives zero nat capacity. -/
@[simp, grind =]
theorem complexAWGNCapacityNats_zero_power (g : ℂ) (σSq : ℝ) :
    complexAWGNCapacityNats g 0 σSq = 0 := by
  simp [complexAWGNCapacityNats_def]

/-- Zero channel gain gives zero bit capacity. -/
@[simp, grind =]
theorem complexAWGNCapacityBits_zero_gain (P σSq : ℝ) :
    complexAWGNCapacityBits 0 P σSq = 0 := by
  simp [complexAWGNCapacityBits_eq_div_log_two]

/-- Zero input power budget gives zero bit capacity. -/
@[simp, grind =]
theorem complexAWGNCapacityBits_zero_power (g : ℂ) (σSq : ℝ) :
    complexAWGNCapacityBits g 0 σSq = 0 := by
  simp [complexAWGNCapacityBits_eq_div_log_two]

/-- Nat capacity is nonnegative whenever `0 ≤ P` and `0 ≤ σSq`. -/
theorem complexAWGNCapacityNats_nonneg {g : ℂ} {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 ≤ σSq) :
    0 ≤ complexAWGNCapacityNats g P σSq := by
  rw [complexAWGNCapacityNats_def]
  exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))

/-- Bit capacity is nonnegative whenever `0 ≤ P` and `0 ≤ σSq`. -/
theorem complexAWGNCapacityBits_nonneg {g : ℂ} {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 ≤ σSq) :
    0 ≤ complexAWGNCapacityBits g P σSq := by
  rw [complexAWGNCapacityBits_eq_div_log_two]
  exact div_nonneg (complexAWGNCapacityNats_nonneg hP hσ) (Real.log_pos one_lt_two).le

/-- Nat capacity is strictly positive when `g ≠ 0`, `0 < P`, and `0 < σSq`. -/
theorem complexAWGNCapacityNats_pos {g : ℂ} {P σSq : ℝ}
    (hg : g ≠ 0) (hP : 0 < P) (hσ : 0 < σSq) :
    0 < complexAWGNCapacityNats g P σSq := by
  rw [complexAWGNCapacityNats_def]
  have hsnr : 0 < P * ‖g‖ ^ 2 / σSq := div_pos (mul_pos hP (sq_pos_of_pos (norm_pos_iff.mpr hg))) hσ
  exact Real.log_pos (by linarith)

/-- Bit capacity is strictly positive when `g ≠ 0`, `0 < P`, and `0 < σSq`. -/
theorem complexAWGNCapacityBits_pos {g : ℂ} {P σSq : ℝ}
    (hg : g ≠ 0) (hP : 0 < P) (hσ : 0 < σSq) :
    0 < complexAWGNCapacityBits g P σSq := by
  rw [complexAWGNCapacityBits_eq_div_log_two]
  exact div_pos (complexAWGNCapacityNats_pos hg hP hσ) (Real.log_pos one_lt_two)

/-- Nat capacity is monotone nondecreasing in the power budget `P` for `0 ≤ P₁ ≤ P₂` and
`0 ≤ σSq`. -/
theorem complexAWGNCapacityNats_mono_power {g : ℂ} {P₁ P₂ σSq : ℝ}
    (hP₁ : 0 ≤ P₁) (hP : P₁ ≤ P₂) (hσ : 0 ≤ σSq) :
    complexAWGNCapacityNats g P₁ σSq ≤ complexAWGNCapacityNats g P₂ σSq := by
  rw [complexAWGNCapacityNats_def, complexAWGNCapacityNats_def]
  exact Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (by positivity)) (by gcongr)

/-- Bit capacity is monotone nondecreasing in the power budget `P` for `0 ≤ P₁ ≤ P₂` and
`0 ≤ σSq`. -/
theorem complexAWGNCapacityBits_mono_power {g : ℂ} {P₁ P₂ σSq : ℝ}
    (hP₁ : 0 ≤ P₁) (hP : P₁ ≤ P₂) (hσ : 0 ≤ σSq) :
    complexAWGNCapacityBits g P₁ σSq ≤ complexAWGNCapacityBits g P₂ σSq := by
  rw [complexAWGNCapacityBits_eq_div_log_two, complexAWGNCapacityBits_eq_div_log_two]
  exact div_le_div_of_nonneg_right (complexAWGNCapacityNats_mono_power hP₁ hP hσ)
    (Real.log_pos one_lt_two).le

/-- Nat capacity is antitone in the noise variance `σSq` for `0 ≤ P` and `0 < σ₁ ≤ σ₂`. -/
theorem complexAWGNCapacityNats_anti_noise {g : ℂ} {P σ₁ σ₂ : ℝ}
    (hP : 0 ≤ P) (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₂) :
    complexAWGNCapacityNats g P σ₂ ≤ complexAWGNCapacityNats g P σ₁ := by
  rw [complexAWGNCapacityNats_def, complexAWGNCapacityNats_def]
  have hσ₂ : 0 < σ₂ := hσ₁.trans_le hσ
  exact Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (by positivity)) (by gcongr)

/-- Bit capacity is antitone in the noise variance `σSq` for `0 ≤ P` and `0 < σ₁ ≤ σ₂`. -/
theorem complexAWGNCapacityBits_anti_noise {g : ℂ} {P σ₁ σ₂ : ℝ}
    (hP : 0 ≤ P) (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₂) :
    complexAWGNCapacityBits g P σ₂ ≤ complexAWGNCapacityBits g P σ₁ := by
  rw [complexAWGNCapacityBits_eq_div_log_two, complexAWGNCapacityBits_eq_div_log_two]
  exact div_le_div_of_nonneg_right (complexAWGNCapacityNats_anti_noise hP hσ₁ hσ)
    (Real.log_pos one_lt_two).le

/-- Nat capacity is monotone nondecreasing in the gain modulus `‖g‖` for `0 ≤ P` and
`0 ≤ σSq`. -/
theorem complexAWGNCapacityNats_mono_norm_gain {g₁ g₂ : ℂ} {P σSq : ℝ}
    (hP : 0 ≤ P) (hg : ‖g₁‖ ≤ ‖g₂‖) (hσ : 0 ≤ σSq) :
    complexAWGNCapacityNats g₁ P σSq ≤ complexAWGNCapacityNats g₂ P σSq := by
  rw [complexAWGNCapacityNats_def, complexAWGNCapacityNats_def]
  exact Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (by positivity)) (by gcongr)

/-- Bit capacity is monotone nondecreasing in the gain modulus `‖g‖` for `0 ≤ P` and
`0 ≤ σSq`. -/
theorem complexAWGNCapacityBits_mono_norm_gain {g₁ g₂ : ℂ} {P σSq : ℝ}
    (hP : 0 ≤ P) (hg : ‖g₁‖ ≤ ‖g₂‖) (hσ : 0 ≤ σSq) :
    complexAWGNCapacityBits g₁ P σSq ≤ complexAWGNCapacityBits g₂ P σSq := by
  rw [complexAWGNCapacityBits_eq_div_log_two, complexAWGNCapacityBits_eq_div_log_two]
  exact div_le_div_of_nonneg_right (complexAWGNCapacityNats_mono_norm_gain hP hg hσ)
    (Real.log_pos one_lt_two).le

/-- **Exact Kemperman power-slack identity** for the complex scalar AWGN channel: for any input
probability measure `μ : Measure ℂ` with finite second moment (`Integrable (fun x ↦ ‖x‖ ^ 2) μ`),
`0 ≤ P`, and `0 < σSq`,
`channelMutualInfo μ (complexAWGNKernel g σSq) +
  klDiv ((complexAWGNKernel g σSq) ∘ₘ μ) (complexGaussian1D 0 (P * ‖g‖ ^ 2 + σSq)) =
  ENNReal.ofReal (complexAWGNCapacityNats g P σSq +
    ‖g‖ ^ 2 * ((∫ x, ‖x‖ ^ 2 ∂μ) - P) / (P * ‖g‖ ^ 2 + σSq))`. -/
theorem channelMutualInfo_add_klDiv_comp_complexAWGNKernel (μ : Measure ℂ)
    [IsProbabilityMeasure μ] (hμ : Integrable (fun x ↦ ‖x‖ ^ 2) μ)
    (g : ℂ) {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq) :
    channelMutualInfo μ (complexAWGNKernel g σSq) +
        klDiv ((complexAWGNKernel g σSq) ∘ₘ μ) (complexGaussian1D 0 (P * ‖g‖ ^ 2 + σSq)) =
      ENNReal.ofReal (complexAWGNCapacityNats g P σSq +
        ‖g‖ ^ 2 * ((∫ x, ‖x‖ ^ 2 ∂μ) - P) / (P * ‖g‖ ^ 2 + σSq)) := by
  let ν : Measure ℂ := complexGaussian1D 0 (P * ‖g‖ ^ 2 + σSq)
  let c : ℝ := ‖g‖ ^ 2 / (P * ‖g‖ ^ 2 + σSq)
  let f : ℂ → ℝ := fun x ↦
    complexAWGNCapacityNats g P σSq + ‖g‖ ^ 2 * (‖x‖ ^ 2 - P) / (P * ‖g‖ ^ 2 + σSq)
  have hf_eq : f = fun x ↦ (complexAWGNCapacityNats g P σSq - c * P) + c * ‖x‖ ^ 2 := by
    funext x
    dsimp only [f, c]
    ring
  have hf_int : Integrable f μ := by
    rw [hf_eq]
    exact (integrable_const _).add (hμ.const_mul c)
  have hf_nn : ∀ x : ℂ, 0 ≤ f x := fun x ↦ by
    have hkl : f x = (klDiv (complexGaussian1D (g * x) σSq) ν).toReal :=
      (toReal_klDiv_complexGaussian1D_awgn g x hP hσ).symm
    rw [hkl]
    exact ENNReal.toReal_nonneg
  have hf_int_eq : ∫ x, f x ∂μ =
      complexAWGNCapacityNats g P σSq +
        ‖g‖ ^ 2 * ((∫ x, ‖x‖ ^ 2 ∂μ) - P) / (P * ‖g‖ ^ 2 + σSq) := by
    rw [hf_eq, integral_add (integrable_const _) (hμ.const_mul c), integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_const_mul]
    dsimp only [c]
    ring
  rw [channelMutualInfo_add_klDiv_comp μ (complexAWGNKernel g σSq) ν]
  have hkl_congr : (fun x ↦ klDiv (complexAWGNKernel g σSq x) ν) =
      fun x ↦ ENNReal.ofReal (f x) := by
    funext x
    rw [complexAWGNKernel_apply, klDiv_complexGaussian1D_awgn g x hP hσ]
    rfl
  rw [hkl_congr, ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn), hf_int_eq]

/-- **Converse theorem for the complex scalar AWGN channel** (in nats): for every input
probability measure `μ : Measure ℂ` with `Integrable (fun x ↦ ‖x‖ ^ 2) μ` and average power
`∫ x, ‖x‖ ^ 2 ∂μ ≤ P` (with `0 ≤ P` and `0 < σSq`),
`channelMutualInfo μ (complexAWGNKernel g σSq) ≤ ENNReal.ofReal (complexAWGNCapacityNats g P σSq)`.
-/
theorem channelMutualInfo_complexAWGNKernel_le (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x ↦ ‖x‖ ^ 2) μ) (g : ℂ) {P σSq : ℝ}
    (hP : 0 ≤ P) (hσ : 0 < σSq) (hpow : ∫ x, ‖x‖ ^ 2 ∂μ ≤ P) :
    channelMutualInfo μ (complexAWGNKernel g σSq) ≤
      ENNReal.ofReal (complexAWGNCapacityNats g P σSq) := by
  have hid := channelMutualInfo_add_klDiv_comp_complexAWGNKernel μ hμ g hP hσ
  have hslack : ‖g‖ ^ 2 * ((∫ x, ‖x‖ ^ 2 ∂μ) - P) / (P * ‖g‖ ^ 2 + σSq) ≤ 0 := by
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hpow)
  calc
    channelMutualInfo μ (complexAWGNKernel g σSq)
      ≤ channelMutualInfo μ (complexAWGNKernel g σSq) +
          klDiv ((complexAWGNKernel g σSq) ∘ₘ μ) (complexGaussian1D 0 (P * ‖g‖ ^ 2 + σSq)) :=
        le_self_add
    _ = ENNReal.ofReal (complexAWGNCapacityNats g P σSq +
          ‖g‖ ^ 2 * ((∫ x, ‖x‖ ^ 2 ∂μ) - P) / (P * ‖g‖ ^ 2 + σSq)) := hid
    _ ≤ ENNReal.ofReal (complexAWGNCapacityNats g P σSq) :=
        ENNReal.ofReal_le_ofReal (by linarith)

/-- **Converse theorem for the complex scalar AWGN channel** (in bits): under `∫ x, ‖x‖ ^ 2 ∂μ ≤ P`
(`0 ≤ P`, `0 < σSq`),
`(channelMutualInfo μ (complexAWGNKernel g σSq)).toReal / Real.log 2 ≤
  complexAWGNCapacityBits g P σSq`. -/
theorem toReal_channelMutualInfo_complexAWGNKernel_div_log_two_le (μ : Measure ℂ)
    [IsProbabilityMeasure μ] (hμ : Integrable (fun x ↦ ‖x‖ ^ 2) μ) (g : ℂ) {P σSq : ℝ}
    (hP : 0 ≤ P) (hσ : 0 < σSq) (hpow : ∫ x, ‖x‖ ^ 2 ∂μ ≤ P) :
    (channelMutualInfo μ (complexAWGNKernel g σSq)).toReal / Real.log 2 ≤
      complexAWGNCapacityBits g P σSq := by
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (channelMutualInfo_complexAWGNKernel_le μ hμ g hP hσ hpow)
  rw [ENNReal.toReal_ofReal (complexAWGNCapacityNats_nonneg hP hσ.le)] at hle
  rw [complexAWGNCapacityBits_eq_div_log_two]
  exact div_le_div_of_nonneg_right hle (Real.log_pos one_lt_two).le

/-- **Shannon capacity attainment for the complex scalar AWGN channel** (in nats): for `0 ≤ P` and
`0 < σSq`, the centered proper complex Gaussian input `complexGaussian1D 0 P` achieves
`channelMutualInfo (complexGaussian1D 0 P) (complexAWGNKernel g σSq) =
  ENNReal.ofReal (complexAWGNCapacityNats g P σSq)`. -/
theorem channelMutualInfo_complexGaussian1D_complexAWGNKernel (g : ℂ) {P σSq : ℝ}
    (hP : 0 ≤ P) (hσ : 0 < σSq) :
    channelMutualInfo (complexGaussian1D 0 P) (complexAWGNKernel g σSq) =
      ENNReal.ofReal (complexAWGNCapacityNats g P σSq) := by
  have hid := channelMutualInfo_add_klDiv_comp_complexAWGNKernel (complexGaussian1D 0 P)
    (integrable_norm_sq_complexGaussian1D 0 P) g hP hσ
  rw [comp_complexAWGNKernel_complexGaussian1D_zero g hP hσ.le, klDiv_self, add_zero,
    integral_norm_sq_complexGaussian1D hP, sub_self, mul_zero, zero_div, add_zero] at hid
  exact hid

/-- **Shannon capacity attainment for the complex scalar AWGN channel** (in bits): for `0 ≤ P` and
`0 < σSq`,
`(channelMutualInfo (complexGaussian1D 0 P) (complexAWGNKernel g σSq)).toReal / Real.log 2 =
  complexAWGNCapacityBits g P σSq`. -/
theorem toReal_channelMutualInfo_complexGaussian1D_complexAWGNKernel_div_log_two (g : ℂ)
    {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq) :
    (channelMutualInfo (complexGaussian1D 0 P) (complexAWGNKernel g σSq)).toReal / Real.log 2 =
      complexAWGNCapacityBits g P σSq := by
  rw [channelMutualInfo_complexGaussian1D_complexAWGNKernel g hP hσ,
    ENNReal.toReal_ofReal (complexAWGNCapacityNats_nonneg hP hσ.le),
    complexAWGNCapacityBits_eq_div_log_two]

end CapacityAndConverse

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Unit-SNR complex AWGN channel capacity equals `1` bit per channel use when `g = 1`, `P = 1`,
and `σSq = 1`. -/
@[simp, grind =]
theorem complexAWGNCapacityBits_one_one_one :
    complexAWGNCapacityBits 1 1 1 = 1 := by
  rw [complexAWGNCapacityBits_def]
  norm_num [Real.logb_self_eq_one one_lt_two]

/-- At `g = 1`, `P = 1`, and `σSq = 1`, `complexGaussian1D 0 1` achieves `Real.log 2` nats (`1` bit)
of mutual information across `complexAWGNKernel 1 1`. -/
theorem channelMutualInfo_complexGaussian1D_zero_one_awgn_one_one :
    channelMutualInfo (complexGaussian1D 0 1) (complexAWGNKernel 1 1) =
        ENNReal.ofReal (Real.log 2) ∧
      (channelMutualInfo (complexGaussian1D 0 1) (complexAWGNKernel 1 1)).toReal / Real.log 2 =
        1 := by
  refine ⟨?_, ?_⟩
  · rw [channelMutualInfo_complexGaussian1D_complexAWGNKernel 1 zero_le_one zero_lt_one,
      complexAWGNCapacityNats_def]
    norm_num
  · rw [toReal_channelMutualInfo_complexGaussian1D_complexAWGNKernel_div_log_two 1
      zero_le_one zero_lt_one, complexAWGNCapacityBits_one_one_one]

/-- **Non-vacuity and sharpness witness for complex AWGN channel capacity** at `g = 1`, `P = 1`,
`σSq = 1`:
1. the capacity is `1` bit (`complexAWGNCapacityBits 1 1 1 = 1`);
2. every admissible input probability measure with average power at most `1` has mutual information
   at most `1` bit;
3. the centered Gaussian input `complexGaussian1D 0 1` satisfies the power budget with equality
   `∫ x, ‖x‖ ^ 2 ∂complexGaussian1D 0 1 = 1` and attains `1` bit exactly; and
4. the deterministic Dirac input `Measure.dirac 0` satisfies the power budget (`0 ≤ 1`) while
   achieving strictly sub-capacity mutual information `0 < 1`. -/
theorem complexAWGN_sharp_witness :
    complexAWGNCapacityBits 1 1 1 = 1 ∧
      (∀ μ : Measure ℂ, IsProbabilityMeasure μ →
        Integrable (fun x : ℂ ↦ ‖x‖ ^ 2) μ → ∫ x : ℂ, ‖x‖ ^ 2 ∂μ ≤ 1 →
        (channelMutualInfo μ (complexAWGNKernel 1 1)).toReal / Real.log 2 ≤ 1) ∧
      Integrable (fun x : ℂ ↦ ‖x‖ ^ 2) (complexGaussian1D 0 1) ∧
      ∫ x : ℂ, ‖x‖ ^ 2 ∂complexGaussian1D 0 1 = 1 ∧
      (channelMutualInfo (complexGaussian1D 0 1) (complexAWGNKernel 1 1)).toReal / Real.log 2 = 1 ∧
      Integrable (fun x : ℂ ↦ ‖x‖ ^ 2) (Measure.dirac (0 : ℂ)) ∧
      ∫ x : ℂ, ‖x‖ ^ 2 ∂Measure.dirac (0 : ℂ) ≤ 1 ∧
      channelMutualInfo (Measure.dirac 0) (complexAWGNKernel 1 1) = 0 ∧
      (channelMutualInfo (Measure.dirac 0) (complexAWGNKernel 1 1)).toReal / Real.log 2 < 1 := by
  refine ⟨complexAWGNCapacityBits_one_one_one, ?_,
    integrable_norm_sq_complexGaussian1D 0 1,
    integral_norm_sq_complexGaussian1D zero_le_one,
    channelMutualInfo_complexGaussian1D_zero_one_awgn_one_one.2,
    integrable_dirac (by simp), ?_, channelMutualInfo_dirac 0 (complexAWGNKernel 1 1), ?_⟩
  · intro μ _ hμ hpow
    simpa only [complexAWGNCapacityBits_one_one_one] using
      toReal_channelMutualInfo_complexAWGNKernel_div_log_two_le μ hμ 1
        zero_le_one zero_lt_one hpow
  · simp
  · simp

end Witnesses

end InformationTheory
