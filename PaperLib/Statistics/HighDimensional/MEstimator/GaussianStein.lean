module

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic
import TauCeti.Probability.Concentration.Poincare.Lipschitz
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Poincare

/-!
# Standard Gaussian Matrix Second Moment, Second-Order Stein, and Column Utilities

This file proves:
1. The standard Gaussian matrix operator-norm second-moment bound
   `𝔼[‖G‖_op^2] ≤ 1 + 2 (n + p)` for `G ~ stdGaussianMatrix n p`.
2. The standard Gaussian second-order Stein identity on `Fin n → ℝ` for bounded `C²` vector fields,
   together with its Frobenius-norm upper bound.
3. Column-resampling `MeasurePreserving` lemmas and centered Gaussian cross-quadratic moment
   bounds used by `PaperLib.Statistics.HighDimensional.MEstimator.GaussianChiSquare`.

## Main declarations

* `ProbabilityTheory.integral_opNorm_sq_stdGaussianMatrix_le`
* `ProbabilityTheory.secondOrderStein_pi_gaussianReal`
* `ProbabilityTheory.secondOrderStein_pi_gaussianReal_le`
* `ProbabilityTheory.measurePreserving_updateCol_stdGaussianMatrix`
* `ProbabilityTheory.integral_updateCol_stdGaussianMatrix`
* `ProbabilityTheory.integral_centered_inner_mul_sq_le`
* `ProbabilityTheory.integral_sq_centered_col`
* `ProbabilityTheory.memLp_apply_stdGaussianMatrix`
* `ProbabilityTheory.integral_mul_le_sqrt_sq_mul_sq`
* `ProbabilityTheory.integral_abs_le_sqrt_sq_of_memLp`
* `ProbabilityTheory.sum_sqrt_le_sqrt_card_mul_sum`
* `PaperLib.Statistics.HighDimensional.MEstimator.memLp_eval_pi_gaussianReal`
* `ProbabilityTheory.integral_eval_mul_eq_integral_fderiv_pi_gaussianReal`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Matrix NNReal Topology

namespace ProbabilityTheory

private abbrev γ : Measure ℝ := gaussianReal 0 1

private abbrev γn (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ γ

private abbrev μG (n p : ℕ) : Measure (Matrix (Fin n) (Fin p) ℝ) :=
  TauCeti.Probability.stdGaussianMatrix n p

/-! ### 1. Gaussian matrix operator-norm second moment -/

/-- **Operator-norm second moment of a standard Gaussian matrix.** For `G ~ stdGaussianMatrix n p`,
`𝔼[‖G‖_op^2] ≤ 1 + 2 * (n + p)`. -/
theorem integral_opNorm_sq_stdGaussianMatrix_le (n p : ℕ) :
    ∫ G : Matrix (Fin n) (Fin p) ℝ,
        ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2 ∂(TauCeti.Probability.stdGaussianMatrix n p) ≤
      1 + 2 * ((n : ℝ) + p) := by
  let E := EuclideanSpace ℝ (Fin n × Fin p)
  let μ : Measure E := stdGaussian E
  let toMat : E → Matrix (Fin n) (Fin p) ℝ := fun v ↦ Matrix.of fun i j ↦ v.ofLp (i, j)
  let f : E → ℝ := fun v ↦ ‖(toMat v).toEuclideanLin.toContinuousLinearMap‖
  have hop_le (v : E) : f v ≤ ‖v‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun x ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg v) (norm_nonneg x)),
      mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    have hmul (i : Fin n) :
        ((toMat v).toEuclideanLin.toContinuousLinearMap x).ofLp i =
          ∑ j : Fin p, v.ofLp (i, j) * x.ofLp j := by
      simp [toMat, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    simp_rw [hmul]
    calc ∑ i : Fin n, (∑ j : Fin p, v.ofLp (i, j) * x.ofLp j) ^ 2
        ≤ ∑ i : Fin n, (∑ j : Fin p, (v.ofLp (i, j)) ^ 2) * (∑ j : Fin p, (x.ofLp j) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ v.ofLp (i, j)) (fun j ↦ x.ofLp j)
      _ = (∑ i : Fin n, ∑ j : Fin p, (v.ofLp (i, j)) ^ 2) * (∑ j : Fin p, (x.ofLp j) ^ 2) := by
          rw [← Finset.sum_mul]
  have hlip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have hsub : (toMat u).toEuclideanLin.toContinuousLinearMap -
        (toMat v).toEuclideanLin.toContinuousLinearMap =
        (toMat (u - v)).toEuclideanLin.toContinuousLinearMap := by
      ext x i
      change ((toMat u).toEuclideanLin.toContinuousLinearMap x).ofLp i -
          ((toMat v).toEuclideanLin.toContinuousLinearMap x).ofLp i =
        ((toMat (u - v)).toEuclideanLin.toContinuousLinearMap x).ofLp i
      simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Matrix.of_apply, toMat]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [PiLp.sub_apply]
      ring
    rw [hsub]
    exact hop_le (u - v)
  have hf_mem : MemLp f 2 μ := by
    refine (IsGaussian.memLp_two_id (μ := μ)).norm.mono'
      hlip.continuous.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hop_le v
  have hvar : variance f μ ≤ 1 := by
    have h1 := (TauCeti.Probability.poincareInequality_stdGaussian E).variance_le_of_lipschitzWith
      zero_le_one hlip hf_mem
    simpa using h1
  have hvar_eq := variance_eq_sub hf_mem
  have hmp : MeasurePreserving
      (fun G : Matrix (Fin n) (Fin p) ℝ ↦ WithLp.toLp 2 fun q : Fin n × Fin p ↦ G q.1 q.2)
      (TauCeti.Probability.stdGaussianMatrix n p) μ :=
    TauCeti.Probability.measurePreserving_toEuclidean_stdGaussianMatrix n p
  have h_comp (G : Matrix (Fin n) (Fin p) ℝ) :
      f (WithLp.toLp 2 fun q : Fin n × Fin p ↦ G q.1 q.2) =
        ‖G.toEuclideanLin.toContinuousLinearMap‖ := by
    have hmat : toMat (WithLp.toLp 2 fun q : Fin n × Fin p ↦ G q.1 q.2) = G := by ext i j; rfl
    simp [f, hmat]
  have h_int_sq :
      ∫ G : Matrix (Fin n) (Fin p) ℝ,
          ‖G.toEuclideanLin.toContinuousLinearMap‖ ^ 2
            ∂(TauCeti.Probability.stdGaussianMatrix n p) =
        ∫ v, f v ^ 2 ∂μ := by
    have hf2_cont : Continuous (fun v ↦ f v ^ 2) := hlip.continuous.pow 2
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf2_cont.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun G ↦ by simp [h_comp G])
  have h_int_mean :
      ∫ G : Matrix (Fin n) (Fin p) ℝ,
          ‖G.toEuclideanLin.toContinuousLinearMap‖ ∂(TauCeti.Probability.stdGaussianMatrix n p) =
        ∫ v, f v ∂μ := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hlip.continuous.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun G ↦ by simp [h_comp G])
  have hgordon :=
    TauCeti.Probability.integral_opNorm_mul_mul_stdGaussianMatrix_le
      (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin p) (Fin p) ℝ)
  have hop1 (k : ℕ) :
      ‖(1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    have hv : (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin.toContinuousLinearMap v = v := by
      ext i; simp
    rw [hv, one_mul]
  have h1n := hop1 n
  have h1p := hop1 p
  have htrn : (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ.trace = (n : ℝ) := by
    simp [Matrix.trace, Matrix.diag]
  have htrp : (1 : Matrix (Fin p) (Fin p) ℝ)ᵀ.trace = (p : ℝ) := by
    simp [Matrix.trace, Matrix.diag]
  simp only [Matrix.one_mul, Matrix.mul_one] at hgordon
  rw [htrn, htrp] at hgordon
  have hmean_le : ∫ v, f v ∂μ ≤ Real.sqrt (p : ℝ) + Real.sqrt (n : ℝ) := by
    rw [← h_int_mean]
    exact hgordon.trans (by nlinarith [Real.sqrt_nonneg (p : ℝ), Real.sqrt_nonneg (n : ℝ)])
  have hmean_nn : 0 ≤ ∫ v, f v ∂μ := integral_nonneg fun v ↦ norm_nonneg _
  have hmean_sq : (∫ v, f v ∂μ) ^ 2 ≤ 2 * ((n : ℝ) + p) := by
    have h1 := pow_le_pow_left₀ hmean_nn hmean_le 2
    have h2 : (Real.sqrt (p : ℝ) + Real.sqrt (n : ℝ)) ^ 2 ≤ 2 * ((n : ℝ) + p) := by
      nlinarith [sq_nonneg (Real.sqrt (p : ℝ) - Real.sqrt (n : ℝ)),
        Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p), Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
    exact h1.trans h2
  change variance f μ = (∫ v, f v ^ 2 ∂μ) - (∫ v, f v ∂μ) ^ 2 at hvar_eq
  linarith

/-! ### 2. Standard Gaussian second-order Stein identity on `Fin n → ℝ` -/

end ProbabilityTheory

namespace PaperLib.Statistics.HighDimensional.MEstimator

/-- Coordinate evaluation `x ↦ x a` lies in `L^q` of the product standard Gaussian measure
for every finite exponent `q ≠ ∞`. -/
theorem memLp_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (a : ι) (q : ℝ≥0∞)
    (hq : q ≠ (∞ : ℝ≥0∞)) :
    MemLp (fun x : ι → ℝ ↦ x a) q (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  (memLp_id_gaussianReal' q hq).comp_measurePreserving
    (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a)

end PaperLib.Statistics.HighDimensional.MEstimator

namespace ProbabilityTheory

section SecondOrderStein

private lemma integrable_eval_mul_of_bdd {ι : Type*} [Fintype ι] (a : ι) {F : (ι → ℝ) → ℝ} {M : ℝ}
    (hFm : AEStronglyMeasurable F (Measure.pi fun _ : ι ↦ γ)) (hFb : ∀ x, |F x| ≤ M) :
    Integrable (fun x : ι → ℝ ↦ x a * F x) (Measure.pi fun _ : ι ↦ γ) := by
  have hx : Integrable (fun x : ι → ℝ ↦ |x a|) (Measure.pi fun _ : ι ↦ γ) :=
    ((PaperLib.Statistics.HighDimensional.MEstimator.memLp_eval_pi_gaussianReal a 1
      ENNReal.one_ne_top).integrable le_rfl).norm
  refine (hx.const_mul M).mono' (((continuous_apply a).aestronglyMeasurable).mul hFm)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hFb x) (abs_nonneg _)

private lemma integrable_eval_mul_eval_mul_of_bdd {ι : Type*} [Fintype ι] (a b : ι)
    {F : (ι → ℝ) → ℝ} {M : ℝ}
    (hFm : AEStronglyMeasurable F (Measure.pi fun _ : ι ↦ γ)) (hFb : ∀ x, |F x| ≤ M) :
    Integrable (fun x : ι → ℝ ↦ x a * (x b * F x)) (Measure.pi fun _ : ι ↦ γ) := by
  have hab : Integrable (fun x : ι → ℝ ↦ |x a * x b|) (Measure.pi fun _ : ι ↦ γ) :=
    ((PaperLib.Statistics.HighDimensional.MEstimator.memLp_eval_pi_gaussianReal a 2
      ENNReal.ofNat_ne_top).integrable_mul
      (PaperLib.Statistics.HighDimensional.MEstimator.memLp_eval_pi_gaussianReal b 2
        ENNReal.ofNat_ne_top)).norm
  refine (hab.const_mul M).mono'
    (((continuous_apply a).aestronglyMeasurable).mul
      (((continuous_apply b).aestronglyMeasurable).mul hFm))
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, ← mul_assoc, abs_mul, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hFb x) (abs_nonneg _)

theorem integral_eval_mul_eq_integral_fderiv_pi_gaussianReal
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) {F : (ι → ℝ) → ℝ}
    (hF : Differentiable ℝ F)
    (hxf : Integrable (fun x : ι → ℝ ↦ x a * F x) (Measure.pi fun _ : ι ↦ gaussianReal 0 1))
    (hdf : Integrable (fun x : ι → ℝ ↦ fderiv ℝ F x (Pi.single a 1))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1)) :
    ∫ x, x a * F x ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∫ x, fderiv ℝ F x (Pi.single a 1) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ γ
  have hmp : MeasurePreserving (fun q : (ι → ℝ) × ℝ ↦ Function.update q.1 a q.2) (μ.prod γ) μ :=
    TauCeti.measurePreserving_update_prod_pi (fun _ : ι ↦ γ) a
  have hxf_prod : Integrable (fun q : (ι → ℝ) × ℝ ↦ q.2 * F (Function.update q.1 a q.2))
      (μ.prod γ) :=
    (hmp.integrable_comp_of_integrable hxf).congr
      (ae_of_all _ fun q ↦ by simp [Function.update_self])
  have hdf_prod : Integrable
      (fun q : (ι → ℝ) × ℝ ↦ fderiv ℝ F (Function.update q.1 a q.2) (Pi.single a 1)) (μ.prod γ) :=
    hmp.integrable_comp_of_integrable hdf
  have hder (x : ι → ℝ) (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ F (Function.update x a s))
        (fderiv ℝ F (Function.update x a t) (Pi.single a 1)) t :=
    (hF (Function.update x a t)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update x a t)
  have hLHS : ∫ x, x a * F x ∂μ = ∫ x, (∫ t, t * F (Function.update x a t) ∂γ) ∂μ := by
    rw [← TauCeti.integral_integral_update_pi (fun _ : ι ↦ γ) a hxf]
    exact integral_congr_ae (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun t ↦ by simp))
  have hRHS : ∫ x, fderiv ℝ F x (Pi.single a 1) ∂μ =
      ∫ x, (∫ t, fderiv ℝ F (Function.update x a t) (Pi.single a 1) ∂γ) ∂μ :=
    (TauCeti.integral_integral_update_pi (fun _ : ι ↦ γ) a hdf).symm
  rw [hLHS, hRHS]
  refine integral_congr_ae ?_
  filter_upwards [hxf_prod.prod_right_ae, hdf_prod.prod_right_ae] with x hxf_x hdf_x
  have hder_eq : deriv (fun s : ℝ ↦ F (Function.update x a s)) =
      fun t ↦ fderiv ℝ F (Function.update x a t) (Pi.single a 1) := funext fun t ↦ (hder x t).deriv
  rw [← hder_eq]
  exact TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
    (fun s ↦ F (Function.update x a s)) (fun t ↦ (hder x t).differentiableAt) hxf_x
    (by rwa [hder_eq])

private lemma hasFDerivAt_coord_eval {n : ℕ} {h : (Fin n → ℝ) → (Fin n → ℝ)}
    (hh : ContDiff ℝ 2 h) (i : Fin n) (x : Fin n → ℝ) :
    HasFDerivAt (fun g ↦ h g i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp (fderiv ℝ h x)) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp x
    (hh.differentiable (by norm_num) x).hasFDerivAt

private lemma fderiv_coord_eval_apply {n : ℕ} {h : (Fin n → ℝ) → (Fin n → ℝ)}
    (hh : ContDiff ℝ 2 h) (i : Fin n) (x v : Fin n → ℝ) :
    fderiv ℝ (fun g ↦ h g i) x v = fderiv ℝ h x v i := by
  rw [(hasFDerivAt_coord_eval hh i x).fderiv]; rfl

private lemma second_partial_comm {n : ℕ} {h : (Fin n → ℝ) → (Fin n → ℝ)}
    (hh : ContDiff ℝ 2 h) (r i j : Fin n) (x : Fin n → ℝ) :
    fderiv ℝ (fun g ↦ fderiv ℝ h g (Pi.single i 1) r) x (Pi.single j 1) =
      fderiv ℝ (fun g ↦ fderiv ℝ h g (Pi.single j 1) r) x (Pi.single i 1) := by
  have hhr : ContDiff ℝ 2 (fun g : Fin n → ℝ ↦ h g r) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r).contDiff.comp hh
  have hsym := (hhr.contDiffAt (x := x)).isSymmSndFDerivAt (n := 2) (by norm_num)
    (Pi.single j 1) (Pi.single i 1)
  have hf1 : (fun g ↦ fderiv ℝ h g (Pi.single i 1) r) =
      fun g ↦ fderiv ℝ (fun y ↦ h y r) g (Pi.single i 1) :=
    funext fun g ↦ (fderiv_coord_eval_apply hh r g (Pi.single i 1)).symm
  have hf2 : (fun g ↦ fderiv ℝ h g (Pi.single j 1) r) =
      fun g ↦ fderiv ℝ (fun y ↦ h y r) g (Pi.single j 1) :=
    funext fun g ↦ (fderiv_coord_eval_apply hh r g (Pi.single j 1)).symm
  have heval (v w : Fin n → ℝ) :
      fderiv ℝ (fun g ↦ fderiv ℝ (fun y ↦ h y r) g v) x w =
        fderiv ℝ (fderiv ℝ (fun y ↦ h y r)) x w v := by
    have hd : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ h y r)) x :=
      (hhr.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    exact congrArg (fun L ↦ L w)
      ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [hf1, hf2, heval, heval]; exact hsym

/-- **Standard Gaussian second-order Stein identity on `Fin n → ℝ`.** For a `C²` vector field
`h : (Fin n → ℝ) → (Fin n → ℝ)` with uniformly bounded values, first derivatives, and second
derivatives,
`𝔼[(⟨g, h(g)⟩ - div h(g))²] = 𝔼[‖h(g)‖² + tr((Jh(g))²)]`. -/
theorem secondOrderStein_pi_gaussianReal {n : ℕ} {h : (Fin n → ℝ) → (Fin n → ℝ)}
    (hh : ContDiff ℝ 2 h)
    (hA : ∃ A, ∀ g i, |h g i| ≤ A)
    (hB : ∃ B, ∀ g i j, |fderiv ℝ h g (Pi.single j 1) i| ≤ B)
    (hC : ∃ C, ∀ g i j k,
      |fderiv ℝ (fun x ↦ fderiv ℝ h x (Pi.single j 1) i) g (Pi.single k 1)| ≤ C) :
    ∫ g, (∑ i : Fin n, g i * h g i - ∑ i : Fin n, fderiv ℝ h g (Pi.single i 1) i) ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) =
      ∫ g, (∑ i : Fin n, (h g i) ^ 2 +
        ∑ i : Fin n, ∑ j : Fin n,
          fderiv ℝ h g (Pi.single j 1) i * fderiv ℝ h g (Pi.single i 1) j)
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  obtain ⟨A, hA⟩ := hA; obtain ⟨B, hB⟩ := hB; obtain ⟨C, hC⟩ := hC
  let i₀ : Fin n := ⟨0, hn_pos⟩
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 i₀)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 i₀ i₀)
  set μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ γ
  let dh : Fin n → Fin n → (Fin n → ℝ) → ℝ := fun i j g ↦ fderiv ℝ h g (Pi.single j 1) i
  have hhi_cd (i : Fin n) : ContDiff ℝ 2 (fun g ↦ h g i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.comp hh
  have hdh_cd (i j : Fin n) : ContDiff ℝ 1 (dh i j) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.comp
      ((hh.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
  have hbdd_prod {f₁ f₂ : (Fin n → ℝ) → ℝ} {M₁ M₂ : ℝ} (hc₁ : Continuous f₁) (hc₂ : Continuous f₂)
      (h₁ : ∀ g, |f₁ g| ≤ M₁) (h₂ : ∀ g, |f₂ g| ≤ M₂) (hM₁ : 0 ≤ M₁) :
      Integrable (fun g ↦ f₁ g * f₂ g) μ :=
    Integrable.of_bound (hc₁.mul hc₂).aestronglyMeasurable (M₁ * M₂)
      (ae_of_all _ fun g ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (h₁ g) (h₂ g) (abs_nonneg _) hM₁)
  have hpair (i j : Fin n) :
      ∫ g, (g i * h g i - dh i i g) * (g j * h g j - dh j j g) ∂μ =
        ∫ g, ((if i = j then (1 : ℝ) else 0) * (h g i * h g j) + dh i j g * dh j i g) ∂μ := by
    let ψ : (Fin n → ℝ) → ℝ := fun g ↦ h g i * (g j * h g j - dh j j g)
    have hψ_diff : Differentiable ℝ ψ := ((hhi_cd i).differentiable (by norm_num)).mul
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).differentiable.mul
        ((hhi_cd j).differentiable (by norm_num))).sub ((hdh_cd j j).differentiable one_ne_zero))
    have hψ_fderiv (g : Fin n → ℝ) :
        fderiv ℝ ψ g (Pi.single i 1) =
          dh i i g * (g j * h g j - dh j j g) +
            h g i * ((if i = j then (1 : ℝ) else 0) * h g j +
              g j * dh j i g - fderiv ℝ (dh j j) g (Pi.single i 1)) := by
      have hprod : HasFDerivAt ψ _ g := (hasFDerivAt_coord_eval hh i g).mul
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt.mul
          (hasFDerivAt_coord_eval hh j g)).sub
          (((hdh_cd j j).differentiable one_ne_zero g).hasFDerivAt))
      have hv := congrArg (fun L ↦ L (Pi.single i 1)) hprod.fderiv
      simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul] at hv
      have hsing : (Pi.single i (1 : ℝ) : Fin n → ℝ) j = if i = j then 1 else 0 := by
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hv, hsing]; dsimp only [dh, Pi.mul_apply, Pi.sub_apply]; ring
    have hgi_ψ : Integrable (fun g ↦ g i * ψ g) μ := by
      have h1 := integrable_eval_mul_eval_mul_of_bdd i j
        ((hhi_cd i).continuous.mul (hhi_cd j).continuous).aestronglyMeasurable
        (fun g ↦ by
          dsimp only [Pi.mul_apply]; rw [abs_mul]
          exact mul_le_mul (hA g i) (hA g j) (abs_nonneg _) hA0)
      have h2 := integrable_eval_mul_of_bdd i
        ((hhi_cd i).continuous.mul (hdh_cd j j).continuous).aestronglyMeasurable
        (fun g ↦ by
          dsimp only [Pi.mul_apply]; rw [abs_mul]
          exact mul_le_mul (hA g i) (hB g j j) (abs_nonneg _) hA0)
      exact (h1.sub h2).congr (ae_of_all _ fun g ↦ by
        dsimp only [ψ, Pi.sub_apply, Pi.mul_apply]; ring)
    have hdhi_term : Integrable (fun g ↦ dh i i g * (g j * h g j - dh j j g)) μ := by
      have h1 := integrable_eval_mul_of_bdd j
        ((hdh_cd i i).continuous.mul (hhi_cd j).continuous).aestronglyMeasurable
        (fun g ↦ by
          dsimp only [Pi.mul_apply]; rw [abs_mul]
          exact mul_le_mul (hB g i i) (hA g j) (abs_nonneg _) hB0)
      have h2 := hbdd_prod (hdh_cd i i).continuous (hdh_cd j j).continuous
        (fun g ↦ hB g i i) (fun g ↦ hB g j j) hB0
      exact (h1.sub h2).congr (ae_of_all _ fun g ↦ by
        dsimp only [Pi.sub_apply, Pi.mul_apply]; ring)
    have hdiag_int : Integrable
        (fun g : Fin n → ℝ ↦ (if i = j then (1 : ℝ) else 0) * (h g i * h g j)) μ :=
      (hbdd_prod (hhi_cd i).continuous (hhi_cd j).continuous (fun g ↦ hA g i) (fun g ↦ hA g j)
        hA0).const_mul _
    have hcross_int : Integrable (fun g ↦ g j * (h g i * dh j i g)) μ :=
      integrable_eval_mul_of_bdd j
        ((hhi_cd i).continuous.mul (hdh_cd j i).continuous).aestronglyMeasurable
        (fun g ↦ by rw [abs_mul]; exact mul_le_mul (hA g i) (hB g j i) (abs_nonneg _) hA0)
    have hsec_int :
        Integrable (fun g ↦ h g i * fderiv ℝ (dh j j) g (Pi.single i 1)) μ :=
      hbdd_prod (hhi_cd i).continuous
        (((hdh_cd j j).continuous_fderiv one_ne_zero).clm_apply continuous_const)
        (fun g ↦ hA g i) (fun g ↦ hC g j j i) hA0
    have hψ_fderiv_int : Integrable (fun g ↦ fderiv ℝ ψ g (Pi.single i 1)) μ :=
      ((hdhi_term.add (hdiag_int.add hcross_int)).sub hsec_int).congr (ae_of_all _ fun g ↦ by
        dsimp only [Pi.add_apply, Pi.sub_apply]; rw [hψ_fderiv g]; ring)
    have hibp1 := integral_eval_mul_eq_integral_fderiv_pi_gaussianReal i hψ_diff hgi_ψ hψ_fderiv_int
    let φ : (Fin n → ℝ) → ℝ := fun g ↦ h g i * dh j i g
    have hφ_diff : Differentiable ℝ φ :=
      ((hhi_cd i).differentiable (by norm_num)).mul ((hdh_cd j i).differentiable one_ne_zero)
    have hφ_fderiv (g : Fin n → ℝ) :
        fderiv ℝ φ g (Pi.single j 1) =
          dh i j g * dh j i g + h g i * fderiv ℝ (dh j j) g (Pi.single i 1) := by
      have h1 : HasFDerivAt φ _ g :=
        (hasFDerivAt_coord_eval hh i g).mul
          (((hdh_cd j i).differentiable one_ne_zero g).hasFDerivAt)
      have hv := congrArg (fun L ↦ L (Pi.single j 1)) h1.fderiv
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul] at hv
      have hcomm := second_partial_comm hh j i j g
      rw [hv]; dsimp only [dh]; rw [hcomm]; ring
    have hdh_prod_int := hbdd_prod (hdh_cd i j).continuous (hdh_cd j i).continuous
      (fun g ↦ hB g i j) (fun g ↦ hB g j i) hB0
    have hφ_fderiv_int : Integrable (fun g ↦ fderiv ℝ φ g (Pi.single j 1)) μ :=
      (hdh_prod_int.add hsec_int).congr (ae_of_all _ fun g ↦ by
        dsimp only [Pi.add_apply]; exact (hφ_fderiv g).symm)
    have hibp2 :=
      integral_eval_mul_eq_integral_fderiv_pi_gaussianReal j hφ_diff hcross_int hφ_fderiv_int
    have hsub : ∫ g, (g i * h g i - dh i i g) * (g j * h g j - dh j j g) ∂μ =
        ∫ g, g i * ψ g ∂μ - ∫ g, dh i i g * (g j * h g j - dh j j g) ∂μ := by
      rw [← integral_sub hgi_ψ hdhi_term]
      exact integral_congr_ae (ae_of_all _ fun g ↦ by dsimp only [ψ, Pi.sub_apply]; ring)
    have hi123 : Integrable (fun g ↦ dh i i g * (g j * h g j - dh j j g) +
        ((if i = j then (1 : ℝ) else 0) * (h g i * h g j) + g j * (h g i * dh j i g))) μ :=
      hdhi_term.add (hdiag_int.add hcross_int)
    have hi23 : Integrable (fun g ↦
        (if i = j then (1 : ℝ) else 0) * (h g i * h g j) + g j * (h g i * dh j i g)) μ :=
      hdiag_int.add hcross_int
    have hexp1 : ∫ g, fderiv ℝ ψ g (Pi.single i 1) ∂μ =
        ∫ g, dh i i g * (g j * h g j - dh j j g) ∂μ +
          ∫ g, (if i = j then (1 : ℝ) else 0) * (h g i * h g j) ∂μ +
          ∫ g, g j * (h g i * dh j i g) ∂μ -
          ∫ g, h g i * fderiv ℝ (dh j j) g (Pi.single i 1) ∂μ := by
      have hcongr : ∫ g, fderiv ℝ ψ g (Pi.single i 1) ∂μ =
          ∫ g, ((dh i i g * (g j * h g j - dh j j g) +
            ((if i = j then (1 : ℝ) else 0) * (h g i * h g j) +
              g j * (h g i * dh j i g))) -
            h g i * fderiv ℝ (dh j j) g (Pi.single i 1)) ∂μ :=
        integral_congr_ae (ae_of_all _ fun g ↦ by dsimp only; rw [hψ_fderiv g]; ring)
      rw [hcongr, integral_sub hi123 hsec_int, integral_add hdhi_term hi23,
        integral_add hdiag_int hcross_int]
      ring
    have hexp2 : ∫ g, fderiv ℝ φ g (Pi.single j 1) ∂μ =
        ∫ g, dh i j g * dh j i g ∂μ +
          ∫ g, h g i * fderiv ℝ (dh j j) g (Pi.single i 1) ∂μ := by
      rw [integral_congr_ae (ae_of_all _ fun g ↦ hφ_fderiv g), integral_add hdh_prod_int hsec_int]
    have hibp1' : ∫ g, g i * ψ g ∂μ = ∫ g, fderiv ℝ ψ g (Pi.single i 1) ∂μ := hibp1
    have hibp2' : ∫ g, g j * (h g i * dh j i g) ∂μ =
        ∫ g, fderiv ℝ φ g (Pi.single j 1) ∂μ := hibp2
    rw [hsub, hibp1', hexp1, hibp2', hexp2, integral_add hdiag_int hdh_prod_int]; ring
  have hterm_int (i j : Fin n) :
      Integrable (fun g : Fin n → ℝ ↦ (g i * h g i - dh i i g) * (g j * h g j - dh j j g)) μ := by
    have h1 := integrable_eval_mul_eval_mul_of_bdd i j
      ((hhi_cd i).continuous.mul (hhi_cd j).continuous).aestronglyMeasurable
      (fun g ↦ by
        dsimp only [Pi.mul_apply]; rw [abs_mul]
        exact mul_le_mul (hA g i) (hA g j) (abs_nonneg _) hA0)
    have h2 := integrable_eval_mul_of_bdd i
      ((hhi_cd i).continuous.mul (hdh_cd j j).continuous).aestronglyMeasurable
      (fun g ↦ by
        dsimp only [Pi.mul_apply]; rw [abs_mul]
        exact mul_le_mul (hA g i) (hB g j j) (abs_nonneg _) hA0)
    have h3 := integrable_eval_mul_of_bdd j
      ((hdh_cd i i).continuous.mul (hhi_cd j).continuous).aestronglyMeasurable
      (fun g ↦ by
        dsimp only [Pi.mul_apply]; rw [abs_mul]
        exact mul_le_mul (hB g i i) (hA g j) (abs_nonneg _) hB0)
    have h4 := hbdd_prod (hdh_cd i i).continuous (hdh_cd j j).continuous
      (fun g ↦ hB g i i) (fun g ↦ hB g j j) hB0
    exact (((h1.sub h2).sub h3).add h4).congr (ae_of_all _ fun g ↦ by
      dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring)
  have hrhs_int (i j : Fin n) :
      Integrable (fun g : Fin n → ℝ ↦
        (if i = j then (1 : ℝ) else 0) * (h g i * h g j) + dh i j g * dh j i g) μ :=
    ((hbdd_prod (hhi_cd i).continuous (hhi_cd j).continuous (fun g ↦ hA g i) (fun g ↦ hA g j)
      hA0).const_mul _).add (hbdd_prod (hdh_cd i j).continuous (hdh_cd j i).continuous
        (fun g ↦ hB g i j) (fun g ↦ hB g j i) hB0)
  have hlhs_eq :
      (fun g : Fin n → ℝ ↦ (∑ i : Fin n, g i * h g i - ∑ i : Fin n, dh i i g) ^ 2) =
        fun g ↦ ∑ i : Fin n, ∑ j : Fin n,
          (g i * h g i - dh i i g) * (g j * h g j - dh j j g) := by
    funext g; rw [← Finset.sum_sub_distrib, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have hrhs_eq :
      (fun g : Fin n → ℝ ↦ ∑ i : Fin n, (h g i) ^ 2 +
          ∑ i : Fin n, ∑ j : Fin n, dh i j g * dh j i g) =
        fun g ↦ ∑ i : Fin n, ∑ j : Fin n,
          ((if i = j then (1 : ℝ) else 0) * (h g i * h g j) + dh i j g * dh j i g) := by
    funext g; simp_rw [Finset.sum_add_distrib]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]
  change ∫ g, (∑ i : Fin n, g i * h g i - ∑ i : Fin n, dh i i g) ^ 2 ∂μ =
    ∫ g, (∑ i : Fin n, (h g i) ^ 2 + ∑ i : Fin n, ∑ j : Fin n, dh i j g * dh j i g) ∂μ
  rw [hlhs_eq, hrhs_eq,
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j,
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hrhs_int i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hterm_int i j,
    integral_finsetSum Finset.univ fun j _ ↦ hrhs_int i j]
  exact Finset.sum_congr rfl fun j _ ↦ hpair i j

/-- **Frobenius-norm upper bound for the second-order Stein identity on `Fin n → ℝ`.**
`𝔼[(⟨g, h(g)⟩ - div h(g))²] ≤ 𝔼[‖h(g)‖² + ‖Jh(g)‖_F²]`. -/
theorem secondOrderStein_pi_gaussianReal_le {n : ℕ} {h : (Fin n → ℝ) → (Fin n → ℝ)}
    (hh : ContDiff ℝ 2 h)
    (hA : ∃ A, ∀ g i, |h g i| ≤ A)
    (hB : ∃ B, ∀ g i j, |fderiv ℝ h g (Pi.single j 1) i| ≤ B)
    (hC : ∃ C, ∀ g i j k,
      |fderiv ℝ (fun x ↦ fderiv ℝ h x (Pi.single j 1) i) g (Pi.single k 1)| ≤ C) :
    ∫ g, (∑ i : Fin n, g i * h g i - ∑ i : Fin n, fderiv ℝ h g (Pi.single i 1) i) ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) ≤
      ∫ g, (∑ i : Fin n, (h g i) ^ 2 +
        ∑ i : Fin n, ∑ j : Fin n, (fderiv ℝ h g (Pi.single j 1) i) ^ 2)
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  rw [secondOrderStein_pi_gaussianReal hh hA hB hC]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  obtain ⟨A, hA⟩ := hA; obtain ⟨B, hB⟩ := hB
  let i₀ : Fin n := ⟨0, hn_pos⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 i₀ i₀)
  set μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ γ
  have hcont_h (i : Fin n) : Continuous (fun g : Fin n → ℝ ↦ h g i) :=
    (continuous_apply i).comp hh.continuous
  have hcont_dh (i j : Fin n) : Continuous (fun g : Fin n → ℝ ↦ fderiv ℝ h g (Pi.single j 1) i) :=
    (continuous_apply i).comp (((hh.continuous_fderiv (by norm_num)).clm_apply continuous_const))
  have hint_h : Integrable (fun g : Fin n → ℝ ↦ ∑ i : Fin n, (h g i) ^ 2) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦
      Integrable.of_bound ((hcont_h i).pow 2).aestronglyMeasurable (A ^ 2)
        (ae_of_all _ fun g ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hA g i) 2)
  have hint_tr : Integrable (fun g : Fin n → ℝ ↦
      ∑ i : Fin n, ∑ j : Fin n,
        fderiv ℝ h g (Pi.single j 1) i * fderiv ℝ h g (Pi.single i 1) j) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      Integrable.of_bound (((hcont_dh i j).mul (hcont_dh j i)).aestronglyMeasurable) (B * B)
        (ae_of_all _ fun g ↦ by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hB g i j) (hB g j i) (abs_nonneg _) hB0)
  have hint_frob : Integrable (fun g : Fin n → ℝ ↦
      ∑ i : Fin n, ∑ j : Fin n, (fderiv ℝ h g (Pi.single j 1) i) ^ 2) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      Integrable.of_bound ((hcont_dh i j).pow 2).aestronglyMeasurable (B ^ 2)
        (ae_of_all _ fun g ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hB g i j) 2)
  refine integral_mono (hint_h.add hint_tr) (hint_h.add hint_frob) fun g ↦ ?_
  dsimp only; refine add_le_add le_rfl ?_
  have h1 : ∑ i : Fin n, ∑ j : Fin n,
      fderiv ℝ h g (Pi.single j 1) i * fderiv ℝ h g (Pi.single i 1) j ≤
      ∑ i : Fin n, ∑ j : Fin n,
        ((fderiv ℝ h g (Pi.single j 1) i) ^ 2 + (fderiv ℝ h g (Pi.single i 1) j) ^ 2) / 2 :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      nlinarith [sq_nonneg (fderiv ℝ h g (Pi.single j 1) i - fderiv ℝ h g (Pi.single i 1) j)]
  refine h1.trans_eq ?_
  simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
  have hswap : ∑ i : Fin n, ∑ j : Fin n, (fderiv ℝ h g (Pi.single i 1) j) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (fderiv ℝ h g (Pi.single j 1) i) ^ 2 := Finset.sum_comm
  rw [hswap]; ring

end SecondOrderStein

/-! ### 3. Gaussian column-resampling and quadratic moment helpers -/

section ColumnAndMomentHelpers

theorem integral_mul_le_sqrt_sq_mul_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {X Y : α → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    ∫ x, X x * Y x ∂μ ≤ Real.sqrt (∫ x, (X x) ^ 2 ∂μ) * Real.sqrt (∫ x, (Y x) ^ 2 ∂μ) := by
  set a := Real.sqrt (∫ x, (X x) ^ 2 ∂μ)
  set b := Real.sqrt (∫ x, (Y x) ^ 2 ∂μ)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = ∫ x, (X x) ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hb2 : b ^ 2 = ∫ x, (Y x) ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hXY : Integrable (fun x ↦ X x * Y x) μ := hX.integrable_mul hY
  by_cases ha : a = 0
  · have hX2 : ∫ x, (X x) ^ 2 ∂μ = 0 := by rw [← ha2, ha, sq, mul_zero]
    have hXae : (fun x ↦ (X x) ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hX.integrable_sq).mp hX2
    have hXY0 : ∫ x, X x * Y x ∂μ = 0 :=
      integral_eq_zero_of_ae (hXae.mono fun x hx ↦ by simp [sq_eq_zero_iff.mp hx])
    rw [hXY0, ha, zero_mul]
  · by_cases hb : b = 0
    · have hY2 : ∫ x, (Y x) ^ 2 ∂μ = 0 := by rw [← hb2, hb, sq, mul_zero]
      have hYae : (fun x ↦ (Y x) ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hY.integrable_sq).mp hY2
      have hXY0 : ∫ x, X x * Y x ∂μ = 0 :=
        integral_eq_zero_of_ae (hYae.mono fun x hx ↦ by simp [sq_eq_zero_iff.mp hx])
      rw [hXY0, hb, mul_zero]
    · have hapos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
      have hbpos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb)
      have hdom : Integrable (fun x ↦ (b / (2 * a)) * (X x) ^ 2 + (a / (2 * b)) * (Y x) ^ 2) μ :=
        (hX.integrable_sq.const_mul _).add (hY.integrable_sq.const_mul _)
      have hle : ∫ x, X x * Y x ∂μ ≤
          ∫ x, ((b / (2 * a)) * (X x) ^ 2 + (a / (2 * b)) * (Y x) ^ 2) ∂μ := by
        refine integral_mono hXY hdom fun x ↦ ?_
        dsimp only
        have hsq : 0 ≤ (b * X x - a * Y x) ^ 2 := sq_nonneg _
        have hab_pos : 0 < 2 * a * b := by positivity
        rw [← mul_le_mul_iff_right₀ hab_pos]
        have hrhs : 2 * a * b * ((b / (2 * a)) * (X x) ^ 2 + (a / (2 * b)) * (Y x) ^ 2) =
            b ^ 2 * (X x) ^ 2 + a ^ 2 * (Y x) ^ 2 := by
          field_simp [ha, hb]
        rw [hrhs]; nlinarith
      rw [integral_add (hX.integrable_sq.const_mul _) (hY.integrable_sq.const_mul _),
        integral_const_mul, integral_const_mul, ← ha2, ← hb2] at hle
      have hrhs : (b / (2 * a)) * a ^ 2 + (a / (2 * b)) * b ^ 2 = a * b := by
        field_simp [ha, hb]; ring
      rwa [hrhs] at hle

theorem integral_abs_le_sqrt_sq_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {X : α → ℝ} (hX : MemLp X 2 μ) :
    ∫ x, |X x| ∂μ ≤ Real.sqrt (∫ x, (X x) ^ 2 ∂μ) := by
  have h1 := integral_mul_le_sqrt_sq_mul_sq hX.abs (memLp_const (1 : ℝ))
  have hsq : ∫ x, |X x| ^ 2 ∂μ = ∫ x, (X x) ^ 2 ∂μ :=
    integral_congr_ae (ae_of_all _ fun x ↦ sq_abs (X x))
  simpa [hsq] using h1

theorem sum_sqrt_le_sqrt_card_mul_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, Real.sqrt (f i) ≤ Real.sqrt (s.card : ℝ) * Real.sqrt (∑ i ∈ s, f i) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ Real.sqrt (f i))
  have hsq : (∑ i ∈ s, Real.sqrt (f i)) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i := by
    have h1 : ∑ i ∈ s, 1 * Real.sqrt (f i) = ∑ i ∈ s, Real.sqrt (f i) := by simp
    have h2 : ∑ i ∈ s, (1 : ℝ) ^ 2 = s.card := by simp
    have h3 : ∑ i ∈ s, (Real.sqrt (f i)) ^ 2 = ∑ i ∈ s, f i :=
      Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hf i hi)
    rw [h1, h2, h3] at hcs
    exact hcs
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _),
    Real.sqrt_mul (Nat.cast_nonneg _)] at hsqrt

private lemma measurePreserving_ofCols_pi {n p : ℕ} :
    MeasurePreserving (fun c : Fin p → Fin n → ℝ ↦ Matrix.of fun i j ↦ c j i)
      (Measure.pi fun _ : Fin p ↦ γn n) (μG n p) := by
  let e : (Fin p → Fin n → ℝ) ≃ᵐ (Fin n × Fin p → ℝ) :=
    { toFun := fun c q ↦ c q.2 q.1
      invFun := fun x j i ↦ x (i, j)
      left_inv := fun c ↦ by funext j i; rfl
      right_inv := fun x ↦ by funext ⟨i, j⟩; rfl
      measurable_toFun := measurable_pi_iff.mpr fun q ↦
        (measurable_pi_apply q.1).comp (measurable_pi_apply q.2)
      measurable_invFun := measurable_pi_iff.mpr fun j ↦
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i, j) }
  have he : MeasurePreserving e (Measure.pi fun _ : Fin p ↦ γn n)
      (Measure.pi fun _ : Fin n × Fin p ↦ γ) := by
    refine ⟨e.measurable, ?_⟩
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e ⁻¹' Set.univ.pi s =
        Set.univ.pi fun j : Fin p ↦ Set.univ.pi fun i : Fin n ↦ s (i, j) := by
      ext c
      simp only [e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Set.mem_preimage, Set.mem_univ_pi,
        Prod.forall]
      exact forall_comm
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi, ← Fintype.prod_prod_type', Fintype.prod_prod_type]
    exact Finset.prod_comm
  exact (TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix n p).comp he

/-- Updating column `j` of a standard Gaussian matrix with an independent `γn n` vector preserves
`stdGaussianMatrix n p`. -/
theorem measurePreserving_updateCol_stdGaussianMatrix {n p : ℕ} (j : Fin p) :
    MeasurePreserving (fun q : Matrix (Fin n) (Fin p) ℝ × (Fin n → ℝ) ↦ q.1.updateCol j q.2)
      ((TauCeti.Probability.stdGaussianMatrix n p).prod
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1))
      (TauCeti.Probability.stdGaussianMatrix n p) := by
  let toCols : Matrix (Fin n) (Fin p) ℝ → (Fin p → Fin n → ℝ) := fun G k i ↦ G i k
  have hmp_cols : MeasurePreserving toCols (μG n p) (Measure.pi fun _ : Fin p ↦ γn n) :=
    measurePreserving_ofCols_pi.symm
      { toFun := fun c ↦ Matrix.of fun i k ↦ c k i
        invFun := toCols
        left_inv := fun c ↦ by funext k i; rfl
        right_inv := fun G ↦ by ext i k; rfl
        measurable_toFun := measurePreserving_ofCols_pi.measurable
        measurable_invFun :=
          measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun i ↦ Matrix.measurable_apply }
  have hcomp := measurePreserving_ofCols_pi.comp
    ((TauCeti.measurePreserving_update_prod_pi (fun _ : Fin p ↦ γn n) j).comp
      (hmp_cols.prod (MeasurePreserving.id (γn n))))
  have hmeas_target : Measurable
      (fun q : Matrix (Fin n) (Fin p) ℝ × (Fin n → ℝ) ↦ q.1.updateCol j q.2) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun k ↦ ?_
    have heq : (fun q : Matrix (Fin n) (Fin p) ℝ × (Fin n → ℝ) ↦ q.1.updateCol j q.2 i k) =
        if k = j then fun q ↦ q.2 i else fun q ↦ q.1 i k := by
      funext q
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    rw [heq]; split_ifs
    · fun_prop
    · exact Matrix.measurable_apply.comp measurable_fst
  refine hcomp.congr hmeas_target (ae_of_all _ fun q ↦ ?_)
  ext i k
  by_cases hkj : k = j
  · subst hkj; simp [toCols]
  · simp [toCols, hkj]

theorem integral_updateCol_stdGaussianMatrix {n p : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (j : Fin p) {h : Matrix (Fin n) (Fin p) ℝ → E}
    (hh : Integrable h (TauCeti.Probability.stdGaussianMatrix n p)) :
    ∫ G, (∫ col, h (G.updateCol j col) ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1))
        ∂(TauCeti.Probability.stdGaussianMatrix n p) =
      ∫ G, h G ∂(TauCeti.Probability.stdGaussianMatrix n p) := by
  have hmp := measurePreserving_updateCol_stdGaussianMatrix (n := n) j
  exact (integral_prod _ (hmp.integrable_comp_of_integrable hh)).symm.trans
    (hmp.hasLaw.integral_comp hh.aestronglyMeasurable)

private lemma integral_sq_centered_sq_inner_stdGaussian {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    ∫ y, (⟪w, y⟫_ℝ ^ 2 - ‖w‖ ^ 2) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 2 * ‖w‖ ^ 4 := by
  have hm4 := TauCeti.Probability.integral_pow_four_inner_stdGaussian w
  have hm2 := TauCeti.Probability.integral_sq_inner_stdGaussian w
  have hi4 : Integrable (fun y ↦ ⟪w, y⟫_ℝ ^ 4) (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
      (TauCeti.Probability.memLp_inner_stdGaussian w 4 ENNReal.ofNat_ne_top).integrable_norm_pow
        (by norm_num)
  have hi2c : Integrable (fun y ↦ 2 * ‖w‖ ^ 2 * ⟪w, y⟫_ℝ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    (TauCeti.Probability.memLp_inner_stdGaussian w 2 ENNReal.ofNat_ne_top).integrable_sq.const_mul _
  have hi_diff : Integrable (fun y ↦ ⟪w, y⟫_ℝ ^ 4 - 2 * ‖w‖ ^ 2 * ⟪w, y⟫_ℝ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := hi4.sub hi2c
  have hexp : ∫ y, (⟪w, y⟫_ℝ ^ 2 - ‖w‖ ^ 2) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ y, ((⟪w, y⟫_ℝ ^ 4 - 2 * ‖w‖ ^ 2 * ⟪w, y⟫_ℝ ^ 2) + ‖w‖ ^ 4)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  rw [hexp, integral_add hi_diff (integrable_const _), integral_sub hi4 hi2c,
    integral_const_mul, integral_const, hm4, hm2]
  simp only [probReal_univ, smul_eq_mul, one_mul]; ring

/-- Second moment of a centered Gaussian quadratic cross-form: for fixed `a, b : Fin n → ℝ`,
`∫ g, ((∑ i, g i * a i) * (∑ i, g i * b i) - ∑ i, a i * b i)^2 ∂γ^n ≤ 4 ‖a‖_2^2 ‖b‖_2^2`. -/
theorem integral_centered_inner_mul_sq_le {n : ℕ} (a b : Fin n → ℝ) :
    ∫ g, ((∑ i : Fin n, g i * a i) * (∑ i : Fin n, g i * b i) - ∑ i : Fin n, a i * b i) ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) ≤
      4 * (∑ i : Fin n, (a i) ^ 2) * (∑ i : Fin n, (b i) ^ 2) := by
  let aE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 a
  let bE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 b
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
      (γn n) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    ⟨WithLp.measurable_toLp 2 _, map_pi_eq_stdGaussian⟩
  have hna : ‖aE‖ ^ 2 = ∑ i : Fin n, (a i) ^ 2 := EuclideanSpace.real_norm_sq_eq aE
  have hnb : ‖bE‖ ^ 2 = ∑ i : Fin n, (b i) ^ 2 := EuclideanSpace.real_norm_sq_eq bE
  by_cases h0 : ‖aE‖ = 0 ∨ ‖bE‖ = 0
  · rcases h0 with ha0 | hb0
    · have ha_all : ∀ i, a i = 0 := fun i ↦ sq_eq_zero_iff.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (a j))).mp
          (by rw [← hna, ha0, sq, mul_zero]) i (Finset.mem_univ i)
      simp [ha_all]
    · have hb_all : ∀ i, b i = 0 := fun i ↦ sq_eq_zero_iff.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (b j))).mp
          (by rw [← hnb, hb0, sq, mul_zero]) i (Finset.mem_univ i)
      simp [hb_all]
  push Not at h0
  rcases h0 with ⟨ha_ne, hb_ne⟩
  let u : EuclideanSpace ℝ (Fin n) := ‖aE‖⁻¹ • aE
  let v : EuclideanSpace ℝ (Fin n) := ‖bE‖⁻¹ • bE
  have hu : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha_ne]
  have hv : ‖v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hb_ne]
  have hunit : ∫ y, (⟪u, y⟫_ℝ * ⟪v, y⟫_ℝ - ⟪u, v⟫_ℝ) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤ 4 := by
    have hpol (y : EuclideanSpace ℝ (Fin n)) :
        (⟪u, y⟫_ℝ * ⟪v, y⟫_ℝ - ⟪u, v⟫_ℝ) ^ 2 ≤
          ((⟪u + v, y⟫_ℝ ^ 2 - ‖u + v‖ ^ 2) ^ 2 + (⟪u - v, y⟫_ℝ ^ 2 - ‖u - v‖ ^ 2) ^ 2) / 8 := by
      have hid1 : ⟪u + v, y⟫_ℝ ^ 2 - ‖u + v‖ ^ 2 - (⟪u - v, y⟫_ℝ ^ 2 - ‖u - v‖ ^ 2) =
          4 * (⟪u, y⟫_ℝ * ⟪v, y⟫_ℝ - ⟪u, v⟫_ℝ) := by
        rw [inner_add_left, inner_sub_left, norm_add_sq_real, norm_sub_sq_real]; ring
      have hcs : (4 * (⟪u, y⟫_ℝ * ⟪v, y⟫_ℝ - ⟪u, v⟫_ℝ)) ^ 2 ≤
          2 * ((⟪u + v, y⟫_ℝ ^ 2 - ‖u + v‖ ^ 2) ^ 2 +
            (⟪u - v, y⟫_ℝ ^ 2 - ‖u - v‖ ^ 2) ^ 2) := by
        rw [← hid1]
        nlinarith [sq_nonneg ((⟪u + v, y⟫_ℝ ^ 2 - ‖u + v‖ ^ 2) + (⟪u - v, y⟫_ℝ ^ 2 - ‖u - v‖ ^ 2))]
      linarith
    have hint_lhs : Integrable (fun y ↦ (⟪u, y⟫_ℝ * ⟪v, y⟫_ℝ - ⟪u, v⟫_ℝ) ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
      let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
      exact ((TauCeti.Probability.memLp_inner_stdGaussian u 4 ENNReal.ofNat_ne_top).fun_mul
        (TauCeti.Probability.memLp_inner_stdGaussian v 4 ENNReal.ofNat_ne_top)).sub
          (memLp_const _) |>.integrable_sq
    have hint_q (w : EuclideanSpace ℝ (Fin n)) :
        Integrable (fun y ↦ (⟪w, y⟫_ℝ ^ 2 - ‖w‖ ^ 2) ^ 2)
          (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
      let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
      have h1 : MemLp (fun y ↦ ⟪w, y⟫_ℝ ^ 2) 2 (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
        simpa [sq] using
          (TauCeti.Probability.memLp_inner_stdGaussian w 4 ENNReal.ofNat_ne_top).fun_mul
            (TauCeti.Probability.memLp_inner_stdGaussian w 4 ENNReal.ofNat_ne_top)
      exact (h1.sub (memLp_const _)).integrable_sq
    have hq_sum : Integrable (fun y ↦ (⟪u + v, y⟫_ℝ ^ 2 - ‖u + v‖ ^ 2) ^ 2 +
        (⟪u - v, y⟫_ℝ ^ 2 - ‖u - v‖ ^ 2) ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
      (hint_q (u + v)).add (hint_q (u - v))
    have hint_rhs := hq_sum.div_const 8
    refine (integral_mono hint_lhs hint_rhs hpol).trans ?_
    rw [integral_div, integral_add (hint_q (u + v)) (hint_q (u - v)),
      integral_sq_centered_sq_inner_stdGaussian (u + v),
      integral_sq_centered_sq_inner_stdGaussian (u - v)]
    have hcs_uv : |⟪u, v⟫_ℝ| ≤ 1 := by simpa [hu, hv] using abs_real_inner_le_norm u v
    have hsq_uv : (⟪u, v⟫_ℝ : ℝ) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (⟪u, v⟫_ℝ : ℝ)]
    have hp4 : 2 * ‖u + v‖ ^ 4 + 2 * ‖u - v‖ ^ 4 = 16 + 16 * (⟪u, v⟫_ℝ : ℝ) ^ 2 := by
      have h1 : ‖u + v‖ ^ 2 = 2 + 2 * (⟪u, v⟫_ℝ : ℝ) := by rw [norm_add_sq_real, hu, hv]; ring
      have h2 : ‖u - v‖ ^ 2 = 2 - 2 * (⟪u, v⟫_ℝ : ℝ) := by rw [norm_sub_sq_real, hu, hv]; ring
      calc 2 * ‖u + v‖ ^ 4 + 2 * ‖u - v‖ ^ 4
          = 2 * (‖u + v‖ ^ 2) ^ 2 + 2 * (‖u - v‖ ^ 2) ^ 2 := by ring
        _ = 2 * (2 + 2 * (⟪u, v⟫_ℝ : ℝ)) ^ 2 + 2 * (2 - 2 * (⟪u, v⟫_ℝ : ℝ)) ^ 2 := by rw [h1, h2]
        _ = 16 + 16 * (⟪u, v⟫_ℝ : ℝ) ^ 2 := by ring
    linarith
  have htrans : ∫ g, ((∑ i : Fin n, g i * a i) * (∑ i : Fin n, g i * b i) -
        ∑ i : Fin n, a i * b i) ^ 2 ∂γn n =
      (‖aE‖ ^ 2 * ‖bE‖ ^ 2) *
        ∫ y, (⟪u, y⟫_ℝ * ⟪v, y⟫_ℝ - ⟪u, v⟫_ℝ) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
        (⟪u, y⟫_ℝ * ⟪v, y⟫_ℝ - ⟪u, v⟫_ℝ) ^ 2) := by fun_prop
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hcont.aestronglyMeasurable,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    have hga : (⟪u, WithLp.toLp 2 g⟫_ℝ : ℝ) = ‖aE‖⁻¹ * ∑ i : Fin n, g i * a i := by
      simp only [u, PiLp.inner_apply, PiLp.smul_apply, aE, RCLike.inner_apply, conj_trivial,
        smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hgb : (⟪v, WithLp.toLp 2 g⟫_ℝ : ℝ) = ‖bE‖⁻¹ * ∑ i : Fin n, g i * b i := by
      simp only [v, PiLp.inner_apply, PiLp.smul_apply, bE, RCLike.inner_apply, conj_trivial,
        smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have huv : (⟪u, v⟫_ℝ : ℝ) = ‖aE‖⁻¹ * ‖bE‖⁻¹ * ∑ i : Fin n, a i * b i := by
      simp only [u, v, PiLp.inner_apply, PiLp.smul_apply, aE, bE, RCLike.inner_apply,
        conj_trivial, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    dsimp only; rw [hga, hgb, huv]; field_simp [ha_ne, hb_ne]
  rw [htrans, ← hna, ← hnb]
  have hmul := mul_le_mul_of_nonneg_left hunit (by positivity : 0 ≤ ‖aE‖ ^ 2 * ‖bE‖ ^ 2)
  linarith

theorem integral_sq_centered_col {n : ℕ} (aE : EuclideanSpace ℝ (Fin n)) :
    ∫ col, (∑ i : Fin n, col i * aE.ofLp i) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) =
      ‖aE‖ ^ 2 := by
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
      (γn n) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    ⟨WithLp.measurable_toLp 2 _, map_pi_eq_stdGaussian⟩
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪aE, y⟫_ℝ ^ 2) := by fun_prop
  have h1 := TauCeti.Probability.integral_sq_inner_stdGaussian aE
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hcont.aestronglyMeasurable] at h1
  have h2 : (fun col : Fin n → ℝ ↦ ⟪aE, WithLp.toLp 2 col⟫_ℝ ^ 2) =
      fun col ↦ (∑ i : Fin n, col i * aE.ofLp i) ^ 2 := by
    funext col; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rwa [h2] at h1

theorem memLp_apply_stdGaussianMatrix {n p : ℕ} (i : Fin n) (j : Fin p) (q : ℝ≥0) :
    MemLp (fun G : Matrix (Fin n) (Fin p) ℝ ↦ G i j) q
      (TauCeti.Probability.stdGaussianMatrix n p) := by
  simpa [TauCeti.Probability.stdGaussianMatrix_def] using
    TauCeti.Probability.memLp_apply_matrixNormalMeasure (0 : Matrix (Fin n) (Fin p) ℝ) 1 1 i j q

end ColumnAndMomentHelpers

end ProbabilityTheory
