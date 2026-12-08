module

public import PaperLib.Probability.RandomMatrixUniversality.AiryHankelOperator

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Fredholm Determinant Series and Bordered Minors

This module develops the Fredholm determinant series
$D_K(z) = \sum_{k=0}^\infty \frac{(-z)^k}{k!} d_k(K)$ and the Fredholm first-minor series
$N_K(z; x, y) = \sum_{k=0}^\infty \frac{(-z)^k}{k!} B_k(K; x, y)$ for any continuous kernel
$K : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ on $[0, \infty)^2$ with exponential decay
$|K(x, y)| \le M e^{-c(x + y)}$ ($M \ge 0$, $c > 0$).

Main results:
1. Row/column exponential rescaling and Hadamard's inequality
   (`OrthonormalBasis.norm_det_le_prod_norm`) yield super-exponential bounds on both principal
   minors $d_k(K)$ (`abs_fredholmTerm_le`) and bordered minors $B_k(K; x, y)$
   (`abs_borderedMinor_le`), giving summability of $D_K(z)$ and $N_K(z; x, y)$ for all
   $z \in \mathbb{C}$ and exponential decay of $N_K(z; x, y)$ (`norm_fredholmMinorC_le`).
2. Column-zero Laplace expansion with cyclic column permutation yields the exact recursion
   $B_{k+1}(x, y) = d_{k+1} K(x, y) - (k + 1) \int_0^\infty B_k(x, u) K(u, y)\,du$
   (`borderedMinor_succ`), hence Fredholm's first-minor integral equation
   $N_K(z; x, y) = D_K(z) K(x, y) + z \int_0^\infty N_K(z; x, u) K(u, y)\,du$
   (`fredholmMinorC_eq`).
3. Integrating on the diagonal gives $\int_0^\infty B_k(K; x, x)\,dx = d_{k+1}(K)$
   (`integral_borderedMinor_diag`) and term-by-term complex differentiation yields
   $\frac{d}{dz} D_K(z) = -\int_0^\infty N_K(z; x, x)\,dx$ for every $z \in \mathbb{C}$
   (`hasDerivAt_fredholmDetC`).
-/

public section
noncomputable section

open MeasureTheory Filter Topology Real Complex InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace PaperLib.Probability.RandomMatrixUniversality

open ProbabilityTheory

/-! ### Core Fredholm determinant and bordered minor definitions -/

/-- The `k`-th Fredholm determinant integral term
$d_k(K) = \int_{(0, \infty)^k} \det[K(t_i, t_j)]_{i,j}\,dt$. -/
@[expose] def fredholmTerm (K : ℝ × ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ t : Fin k → ℝ, (Matrix.of fun i j : Fin k ↦ K (t i, t j)).det
    ∂Measure.pi (fun _ : Fin k ↦ airyPosMeasure)

/-- Definitional unfolding of `fredholmTerm`. -/
theorem fredholmTerm_def (K : ℝ × ℝ → ℝ) (k : ℕ) :
    fredholmTerm K k =
      ∫ t : Fin k → ℝ, (Matrix.of fun i j : Fin k ↦ K (t i, t j)).det
        ∂Measure.pi (fun _ : Fin k ↦ airyPosMeasure) := rfl

/-- Base case `fredholmTerm K 0 = 1`. -/
@[simp]
theorem fredholmTerm_zero (K : ℝ × ℝ → ℝ) : fredholmTerm K 0 = 1 := by
  rw [fredholmTerm_def, Measure.pi_of_empty]
  simp [Matrix.det_isEmpty]

end PaperLib.Probability.RandomMatrixUniversality

namespace ProbabilityTheory

open PaperLib.Probability.RandomMatrixUniversality

/-- The `(k + 1) × (k + 1)` bordered kernel matrix with border `(x, y)` and interior nodes `t`. -/
@[expose] def borderedMatrix (K : ℝ × ℝ → ℝ) {k : ℕ} (x y : ℝ) (t : Fin k → ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j ↦ K (Fin.cons (α := fun _ ↦ ℝ) x t i, Fin.cons (α := fun _ ↦ ℝ) y t j)

/-- Definitional unfolding of `borderedMatrix`. -/
theorem borderedMatrix_def (K : ℝ × ℝ → ℝ) {k : ℕ} (x y : ℝ) (t : Fin k → ℝ) :
    borderedMatrix K x y t =
      Matrix.of fun i j ↦ K (Fin.cons (α := fun _ ↦ ℝ) x t i, Fin.cons (α := fun _ ↦ ℝ) y t j) :=
  rfl

/-- The `k`-th Fredholm bordered minor integral
$B_k(K; x, y) = \int_{(0, \infty)^k} \det(\mathrm{borderedMatrix}\,K\,x\,y\,t)\,dt$. -/
@[expose] def borderedMinor (K : ℝ × ℝ → ℝ) (k : ℕ) (x y : ℝ) : ℝ :=
  ∫ t : Fin k → ℝ, (borderedMatrix K x y t).det
    ∂Measure.pi (fun _ : Fin k ↦ airyPosMeasure)

/-- Definitional unfolding of `borderedMinor`. -/
theorem borderedMinor_def (K : ℝ × ℝ → ℝ) (k : ℕ) (x y : ℝ) :
    borderedMinor K k x y =
      ∫ t : Fin k → ℝ, (borderedMatrix K x y t).det
        ∂Measure.pi (fun _ : Fin k ↦ airyPosMeasure) := rfl

/-- The entire Fredholm determinant power series
$D_K(z) = \sum_{k=0}^\infty \frac{(-z)^k}{k!} d_k(K)$. -/
@[expose] def fredholmDetC (K : ℝ × ℝ → ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (-z) ^ k / (k.factorial : ℂ) * (fredholmTerm K k : ℂ)

/-- Definitional unfolding of `fredholmDetC`. -/
theorem fredholmDetC_def (K : ℝ × ℝ → ℝ) (z : ℂ) :
    fredholmDetC K z = ∑' k : ℕ, (-z) ^ k / (k.factorial : ℂ) * (fredholmTerm K k : ℂ) := rfl

/-- The Fredholm first minor series
$N_K(z; x, y) = \sum_{k=0}^\infty \frac{(-z)^k}{k!} B_k(K; x, y)$. -/
@[expose] def fredholmMinorC (K : ℝ × ℝ → ℝ) (z : ℂ) (x y : ℝ) : ℂ :=
  ∑' k : ℕ, (-z) ^ k / (k.factorial : ℂ) * (borderedMinor K k x y : ℂ)

/-- Definitional unfolding of `fredholmMinorC`. -/
theorem fredholmMinorC_def (K : ℝ × ℝ → ℝ) (z : ℂ) (x y : ℝ) :
    fredholmMinorC K z x y =
      ∑' k : ℕ, (-z) ^ k / (k.factorial : ℂ) * (borderedMinor K k x y : ℂ) := rfl

/-- Base case `borderedMinor K 0 x y = K (x, y)`. -/
@[simp]
theorem borderedMinor_zero (K : ℝ × ℝ → ℝ) (x y : ℝ) : borderedMinor K 0 x y = K (x, y) := by
  rw [borderedMinor_def, Measure.pi_of_empty, integral_dirac, borderedMatrix_def,
    Matrix.det_fin_one]
  simp

/-! ### Hadamard bounds and super-exponential summability -/

private lemma integral_exp_neg_mul_Ioi_zero {a : ℝ} (ha : 0 < a) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x) = a⁻¹ := by
  have h1 := integral_comp_mul_left_Ioi (fun x : ℝ ↦ Real.exp (-x)) (0 : ℝ) ha
  simp only [mul_zero, integral_exp_neg_Ioi_zero, smul_eq_mul, mul_one] at h1
  convert h1 using 1
  congr 1; ext x; congr 1; ring

private lemma integrableOn_exp_neg_mul_Ioi_zero {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ Real.exp (-a * x)) airyPosMeasure :=
  integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0

private lemma hadamard_det_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ i j, |A i j| ≤ M) :
    |A.det| ≤ (M * Real.sqrt n) ^ n := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let v : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ A i j)
  have hdet_eq : b.toBasis.det v = A.det := by
    rw [Module.Basis.det_apply]
    congr 1
  have hv_norm : ∀ j : Fin n, ‖v j‖ ≤ M * Real.sqrt n := fun j ↦ by
    have hsq : ‖v j‖ ^ 2 ≤ (M * Real.sqrt n) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin n, ‖v j i‖ ^ 2
          = ∑ i : Fin n, |A i j| ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [v, Real.norm_eq_abs]
        _ ≤ ∑ _ : Fin n, M ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hA i j) 2
        _ = (n : ℝ) * M ^ 2 := by simp
        _ = (M * Real.sqrt n) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
    nlinarith [norm_nonneg (v j), mul_nonneg hM (Real.sqrt_nonneg n)]
  calc |A.det| = ‖b.toBasis.det v‖ := by rw [hdet_eq, Real.norm_eq_abs]
    _ ≤ ∏ j : Fin n, ‖v j‖ := b.norm_det_le_prod_norm v
    _ ≤ ∏ _ : Fin n, (M * Real.sqrt n) := by
        gcongr with j
        exact hv_norm j
    _ = (M * Real.sqrt n) ^ n := by simp

private lemma det_exp_decay_bound {K : ℝ × ℝ → ℝ} {M c : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x, 0 ≤ x → ∀ y, 0 ≤ y → |K (x, y)| ≤ M * Real.exp (-c * (x + y)))
    {m : ℕ} (u v : Fin m → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) :
    |(Matrix.of fun i j : Fin m ↦ K (u i, v j)).det| ≤
      (M * Real.sqrt m) ^ m * (∏ i : Fin m, Real.exp (-c * u i)) *
        (∏ j : Fin m, Real.exp (-c * v j)) := by
  let B : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j ↦ Real.exp (c * u i) * K (u i, v j) * Real.exp (c * v j)
  have hB : ∀ i j, |B i j| ≤ M := fun i j ↦ by
    simp only [B, Matrix.of_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (c * u i) * |K (u i, v j)| * Real.exp (c * v j)
        ≤ Real.exp (c * u i) * (M * Real.exp (-c * (u i + v j))) * Real.exp (c * v j) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hbound _ (hu i) _ (hv j)) (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = M * (Real.exp (c * u i) * Real.exp (-c * (u i + v j)) * Real.exp (c * v j)) := by ring
      _ = M := by
          rw [← Real.exp_add, ← Real.exp_add]
          have h0 : c * u i + -c * (u i + v j) + c * v j = 0 := by ring
          rw [h0, Real.exp_zero, mul_one]
  have hfac : (Matrix.of fun i j : Fin m ↦ K (u i, v j)) =
      Matrix.diagonal (fun i ↦ Real.exp (-c * u i)) * B *
        Matrix.diagonal (fun j ↦ Real.exp (-c * v j)) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, B]
    calc K (u i, v j)
        = (Real.exp (-c * u i) * Real.exp (c * u i)) * K (u i, v j) *
            (Real.exp (c * v j) * Real.exp (-c * v j)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          have h1 : -c * u i + c * u i = 0 := by ring
          have h2 : c * v j + -c * v j = 0 := by ring
          rw [h1, h2, Real.exp_zero, one_mul, mul_one]
      _ = Real.exp (-c * u i) * (Real.exp (c * u i) * K (u i, v j) * Real.exp (c * v j)) *
            Real.exp (-c * v j) := by ring
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    abs_mul, abs_mul,
    abs_of_pos (Finset.prod_pos fun i _ ↦ Real.exp_pos _),
    abs_of_pos (Finset.prod_pos fun j _ ↦ Real.exp_pos _)]
  calc (∏ i, Real.exp (-c * u i)) * |B.det| * (∏ j, Real.exp (-c * v j))
      = |B.det| * (∏ i, Real.exp (-c * u i)) * (∏ j, Real.exp (-c * v j)) := by ring
    _ ≤ (M * Real.sqrt m) ^ m * (∏ i, Real.exp (-c * u i)) * (∏ j, Real.exp (-c * v j)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hadamard_det_le B hM hB)
            (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))
          (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)

private lemma summable_hadamard_series (R : ℝ) (hR : 0 ≤ R) :
    Summable fun k : ℕ ↦ R ^ k * Real.sqrt (k + 1 : ℝ) ^ (k + 1) / (k.factorial : ℝ) := by
  have hlim : Tendsto (fun k : ℕ ↦ Real.exp 1 * ((8 * R ^ 2 * Real.exp 1) ^ k / (k.factorial : ℝ)))
      atTop (𝓝 0) := by
    have h0 := (Real.summable_pow_div_factorial (8 * R ^ 2 * Real.exp 1)).tendsto_atTop_zero
    simpa using h0.const_mul (Real.exp 1)
  have hev : ∀ᶠ k : ℕ in atTop,
      R ^ k * Real.sqrt (k + 1 : ℝ) ^ (k + 1) / (k.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ k := by
    filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with k hk
    have hsq : (2 ^ k * (R ^ k * Real.sqrt (k + 1 : ℝ) ^ (k + 1) / (k.factorial : ℝ))) ^ 2 ≤ 1 := by
      have hsqrt_sq : (Real.sqrt (k + 1 : ℝ) ^ (k + 1)) ^ 2 = ((k + 1 : ℝ) ^ (k + 1)) := by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by positivity)]
      have hpow_fac : (k + 1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ Real.exp (k + 1 : ℝ) := by
        simpa using Real.pow_div_factorial_le_exp (k + 1 : ℝ) (by positivity) (k + 1)
      have hk_le : (k + 1 : ℝ) ≤ 2 ^ k := by
        have hnat : k + 1 ≤ 2 ^ k := Nat.succ_le_of_lt Nat.lt_two_pow_self
        exact_mod_cast hnat
      have hfac_succ : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      calc (2 ^ k * (R ^ k * Real.sqrt (k + 1 : ℝ) ^ (k + 1) / (k.factorial : ℝ))) ^ 2
          = (k + 1 : ℝ) * ((k + 1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) *
              ((4 * R ^ 2) ^ k / (k.factorial : ℝ)) := by
            rw [mul_pow, div_pow, mul_pow, hsqrt_sq, hfac_succ]
            have h4 : (4 * R ^ 2) ^ k = (2 ^ k) ^ 2 * (R ^ k) ^ 2 := by
              rw [mul_pow, ← pow_mul, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
              ring
            rw [h4]
            field_simp [hfac_pos.ne', hk1_pos.ne']
        _ ≤ 2 ^ k * Real.exp (k + 1 : ℝ) * ((4 * R ^ 2) ^ k / (k.factorial : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul hk_le hpow_fac (by positivity) (by positivity)
        _ = Real.exp 1 * ((8 * R ^ 2 * Real.exp 1) ^ k / (k.factorial : ℝ)) := by
            rw [Real.exp_add, show (k : ℝ) = (k : ℝ) * 1 by ring, Real.exp_nat_mul, mul_pow,
              mul_pow]
            have h8 : (8 : ℝ) ^ k = 2 ^ k * 4 ^ k := by rw [← mul_pow]; norm_num
            rw [mul_pow, h8]
            ring
        _ ≤ 1 := hk.le
    have hnonneg : 0 ≤ 2 ^ k * (R ^ k * Real.sqrt (k + 1 : ℝ) ^ (k + 1) / (k.factorial : ℝ)) := by
      positivity
    have hle1 : 2 ^ k * (R ^ k * Real.sqrt (k + 1 : ℝ) ^ (k + 1) / (k.factorial : ℝ)) ≤ 1 := by
      nlinarith
    have h2pos : (0 : ℝ) < 2 ^ k := by positivity
    calc R ^ k * Real.sqrt (k + 1 : ℝ) ^ (k + 1) / (k.factorial : ℝ)
        ≤ 1 / 2 ^ k := (le_div_iff₀' h2pos).mpr hle1
      _ = (1 / 2 : ℝ) ^ k := by rw [one_div_pow]
  have hhalf : (1 / 2 : ℝ) < 1 := by norm_num
  refine Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (by positivity) hhalf) ?_
  filter_upwards [hev] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact hk

private lemma summable_hadamard_term_series (R : ℝ) (hR : 0 ≤ R) :
    Summable fun k : ℕ ↦ R ^ k * Real.sqrt (k : ℝ) ^ k / (k.factorial : ℝ) := by
  refine (summable_hadamard_series R hR).of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
  gcongr
  calc Real.sqrt (k : ℝ) ^ k ≤ Real.sqrt (k + 1 : ℝ) ^ k :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by linarith)) k
    _ ≤ Real.sqrt (k + 1 : ℝ) ^ (k + 1) := by
        rw [pow_succ]
        have hge : 1 ≤ Real.sqrt (k + 1 : ℝ) := by
          rw [Real.one_le_sqrt]; linarith
        exact le_mul_of_one_le_right (by positivity) hge

private lemma integrable_principal_det {K : ℝ × ℝ → ℝ} {M c : ℝ} (hcont : Continuous K)
    (hM : 0 ≤ M) (hc : 0 < c)
    (hbound : ∀ x, 0 ≤ x → ∀ y, 0 ≤ y → |K (x, y)| ≤ M * Real.exp (-c * (x + y))) (k : ℕ) :
    Integrable (fun t : Fin k → ℝ ↦ (Matrix.of fun i j : Fin k ↦ K (t i, t j)).det)
      (Measure.pi fun _ : Fin k ↦ airyPosMeasure) := by
  have hcont_det : Continuous fun t : Fin k → ℝ ↦
      (Matrix.of fun i j : Fin k ↦ K (t i, t j)).det :=
    Continuous.matrix_det <| continuous_pi fun i ↦ continuous_pi fun j ↦
      hcont.comp ((continuous_apply i).prodMk (continuous_apply j))
  have hdom : Integrable (fun t : Fin k → ℝ ↦
      (M * Real.sqrt k) ^ k * ∏ i : Fin k, Real.exp (-(2 * c) * t i))
      (Measure.pi fun _ : Fin k ↦ airyPosMeasure) :=
    (Integrable.fintype_prod fun _ ↦
      integrableOn_exp_neg_mul_Ioi_zero (by linarith : 0 < 2 * c)).const_mul _
  refine hdom.mono' hcont_det.aestronglyMeasurable ?_
  have hae : ∀ᵐ t : Fin k → ℝ ∂Measure.pi (fun _ : Fin k ↦ airyPosMeasure),
      ∀ i : Fin k, 0 ≤ t i := by
    rw [ae_all_iff]
    intro i
    exact (Measure.tendsto_eval_ae_ae (i := i)).eventually
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact (Set.mem_Ioi.mp hx).le)
  filter_upwards [hae] with t ht
  rw [Real.norm_eq_abs]
  calc |(Matrix.of fun i j : Fin k ↦ K (t i, t j)).det|
      ≤ (M * Real.sqrt k) ^ k * (∏ i : Fin k, Real.exp (-c * t i)) *
          (∏ j : Fin k, Real.exp (-c * t j)) := det_exp_decay_bound hM hbound t t ht ht
    _ = (M * Real.sqrt k) ^ k * ∏ i : Fin k, Real.exp (-(2 * c) * t i) := by
        rw [mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← Real.exp_add]; congr 1; ring

/-- Hadamard bound on `fredholmTerm K k`:
`|fredholmTerm K k| ≤ (M / (2 * c)) ^ k * Real.sqrt k ^ k`. -/
theorem abs_fredholmTerm_le {K : ℝ × ℝ → ℝ} {M c : ℝ} (hcont : Continuous K)
    (hM : 0 ≤ M) (hc : 0 < c)
    (hbound : ∀ x, 0 ≤ x → ∀ y, 0 ≤ y → |K (x, y)| ≤ M * Real.exp (-c * (x + y))) (k : ℕ) :
    |fredholmTerm K k| ≤ (M / (2 * c)) ^ k * Real.sqrt k ^ k := by
  have hint_prod : Integrable (fun t : Fin k → ℝ ↦
      (M * Real.sqrt k) ^ k * ∏ i : Fin k, Real.exp (-(2 * c) * t i))
      (Measure.pi fun _ : Fin k ↦ airyPosMeasure) :=
    (Integrable.fintype_prod fun _ ↦
      integrableOn_exp_neg_mul_Ioi_zero (by linarith : 0 < 2 * c)).const_mul _
  have hae : ∀ᵐ t : Fin k → ℝ ∂Measure.pi (fun _ : Fin k ↦ airyPosMeasure),
      ∀ i : Fin k, 0 ≤ t i := by
    rw [ae_all_iff]
    intro i
    exact (Measure.tendsto_eval_ae_ae (i := i)).eventually
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact (Set.mem_Ioi.mp hx).le)
  rw [fredholmTerm_def]
  calc |∫ t : Fin k → ℝ, (Matrix.of fun i j : Fin k ↦ K (t i, t j)).det
          ∂Measure.pi (fun _ : Fin k ↦ airyPosMeasure)|
      ≤ ∫ t : Fin k → ℝ, |(Matrix.of fun i j : Fin k ↦ K (t i, t j)).det|
          ∂Measure.pi (fun _ : Fin k ↦ airyPosMeasure) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ t : Fin k → ℝ, (M * Real.sqrt k) ^ k * ∏ i : Fin k, Real.exp (-(2 * c) * t i)
          ∂Measure.pi (fun _ : Fin k ↦ airyPosMeasure) := by
        refine integral_mono_ae (integrable_principal_det hcont hM hc hbound k).abs hint_prod ?_
        filter_upwards [hae] with t ht
        calc |(Matrix.of fun i j : Fin k ↦ K (t i, t j)).det|
            ≤ (M * Real.sqrt k) ^ k * (∏ i : Fin k, Real.exp (-c * t i)) *
                (∏ j : Fin k, Real.exp (-c * t j)) := det_exp_decay_bound hM hbound t t ht ht
          _ = (M * Real.sqrt k) ^ k * ∏ i : Fin k, Real.exp (-(2 * c) * t i) := by
              rw [mul_assoc, ← Finset.prod_mul_distrib]
              congr 1
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [← Real.exp_add]; congr 1; ring
    _ = (M * Real.sqrt k) ^ k * (2 * c)⁻¹ ^ k := by
        rw [integral_const_mul, integral_fintype_prod_eq_pow (f := fun a ↦ Real.exp (-(2 * c) * a)),
          Fintype.card_fin,
          integral_exp_neg_mul_Ioi_zero (by linarith : 0 < 2 * c)]
    _ = (M / (2 * c)) ^ k * Real.sqrt k ^ k := by
        rw [mul_pow, div_eq_mul_inv, mul_pow]; ring

private lemma ae_pi_nonneg_airyPosMeasure (k : ℕ) :
    ∀ᵐ t : Fin k → ℝ ∂Measure.pi (fun _ : Fin k ↦ airyPosMeasure), ∀ i : Fin k, 0 ≤ t i := by
  rw [ae_all_iff]
  intro i
  exact (Measure.tendsto_eval_ae_ae (i := i)).eventually
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      exact (Set.mem_Ioi.mp ha).le)

private lemma integrable_bordered_det {K : ℝ × ℝ → ℝ} {M c : ℝ} (hcont : Continuous K)
    (hM : 0 ≤ M) (hc : 0 < c)
    (hbound : ∀ x, 0 ≤ x → ∀ y, 0 ≤ y → |K (x, y)| ≤ M * Real.exp (-c * (x + y)))
    (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Integrable (fun t : Fin k → ℝ ↦ (borderedMatrix K x y t).det)
      (Measure.pi fun _ : Fin k ↦ airyPosMeasure) := by
  have hcont_det : Continuous fun t : Fin k → ℝ ↦ (borderedMatrix K x y t).det := by
    refine Continuous.matrix_det <| continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have h1 : Continuous fun t : Fin k → ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) x t i :=
      Fin.cases continuous_const (fun a ↦ continuous_apply a) i
    have h2 : Continuous fun t : Fin k → ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) y t j :=
      Fin.cases continuous_const (fun a ↦ continuous_apply a) j
    exact hcont.comp (h1.prodMk h2)
  have hdom : Integrable (fun t : Fin k → ℝ ↦
      ((M * Real.sqrt (k + 1 : ℝ)) ^ (k + 1) * Real.exp (-c * (x + y))) *
        ∏ i : Fin k, Real.exp (-(2 * c) * t i))
      (Measure.pi fun _ : Fin k ↦ airyPosMeasure) :=
    (Integrable.fintype_prod fun _ ↦
      integrableOn_exp_neg_mul_Ioi_zero (by linarith : 0 < 2 * c)).const_mul _
  refine hdom.mono' hcont_det.aestronglyMeasurable ?_
  filter_upwards [ae_pi_nonneg_airyPosMeasure k] with t ht
  rw [Real.norm_eq_abs, borderedMatrix_def]
  have hcons_x : ∀ i : Fin (k + 1), 0 ≤ Fin.cons (α := fun _ ↦ ℝ) x t i := Fin.cases hx ht
  have hcons_y : ∀ j : Fin (k + 1), 0 ≤ Fin.cons (α := fun _ ↦ ℝ) y t j := Fin.cases hy ht
  have hdet := det_exp_decay_bound hM hbound
    (Fin.cons (α := fun _ ↦ ℝ) x t) (Fin.cons (α := fun _ ↦ ℝ) y t) hcons_x hcons_y
  simp only [Nat.cast_add, Nat.cast_one, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at hdet
  calc |(Matrix.of fun i j ↦
        K (Fin.cons (α := fun _ ↦ ℝ) x t i, Fin.cons (α := fun _ ↦ ℝ) y t j)).det|
      ≤ (M * Real.sqrt (k + 1 : ℝ)) ^ (k + 1) *
          (Real.exp (-c * x) * ∏ i : Fin k, Real.exp (-c * t i)) *
          (Real.exp (-c * y) * ∏ j : Fin k, Real.exp (-c * t j)) := hdet
    _ = ((M * Real.sqrt (k + 1 : ℝ)) ^ (k + 1) * Real.exp (-c * (x + y))) *
          ∏ i : Fin k, Real.exp (-(2 * c) * t i) := by
        have hxy : Real.exp (-c * x) * Real.exp (-c * y) = Real.exp (-c * (x + y)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hprod : (∏ i : Fin k, Real.exp (-c * t i)) *
            (∏ j : Fin k, Real.exp (-c * t j)) = ∏ i : Fin k, Real.exp (-(2 * c) * t i) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← Real.exp_add]; congr 1; ring
        calc (M * Real.sqrt (k + 1 : ℝ)) ^ (k + 1) *
              (Real.exp (-c * x) * ∏ i : Fin k, Real.exp (-c * t i)) *
              (Real.exp (-c * y) * ∏ j : Fin k, Real.exp (-c * t j))
            = (M * Real.sqrt (k + 1 : ℝ)) ^ (k + 1) *
                (Real.exp (-c * x) * Real.exp (-c * y)) *
                ((∏ i : Fin k, Real.exp (-c * t i)) * (∏ j : Fin k, Real.exp (-c * t j))) := by
              ring
          _ = _ := by rw [hxy, hprod]

/-- Hadamard bound on `borderedMinor K k x y` for `0 ≤ x`, `0 ≤ y`:
`|borderedMinor K k x y| ≤ M * (M / (2 * c)) ^ k * √(k + 1) ^ (k + 1) * exp (-c * (x + y))`. -/
theorem abs_borderedMinor_le {K : ℝ × ℝ → ℝ} {M c : ℝ} (hcont : Continuous K)
    (hM : 0 ≤ M) (hc : 0 < c)
    (hbound : ∀ x, 0 ≤ x → ∀ y, 0 ≤ y → |K (x, y)| ≤ M * Real.exp (-c * (x + y)))
    (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |borderedMinor K k x y| ≤
      M * (M / (2 * c)) ^ k * Real.sqrt (k + 1 : ℝ) ^ (k + 1) * Real.exp (-c * (x + y)) := by
  have hint_prod : Integrable (fun t : Fin k → ℝ ↦
      ((M * Real.sqrt (k + 1 : ℝ)) ^ (k + 1) * Real.exp (-c * (x + y))) *
        ∏ i : Fin k, Real.exp (-(2 * c) * t i))
      (Measure.pi fun _ : Fin k ↦ airyPosMeasure) :=
    (Integrable.fintype_prod fun _ ↦
      integrableOn_exp_neg_mul_Ioi_zero (by linarith : 0 < 2 * c)).const_mul _
  have hae := ae_pi_nonneg_airyPosMeasure k
  rw [borderedMinor_def]
  calc |∫ t : Fin k → ℝ, (borderedMatrix K x y t).det ∂Measure.pi (fun _ : Fin k ↦ airyPosMeasure)|
      ≤ ∫ t : Fin k → ℝ, |(borderedMatrix K x y t).det|
          ∂Measure.pi (fun _ : Fin k ↦ airyPosMeasure) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ t : Fin k → ℝ, ((M * Real.sqrt (k + 1 : ℝ)) ^ (k + 1) * Real.exp (-c * (x + y))) *
          ∏ i : Fin k, Real.exp (-(2 * c) * t i)
          ∂Measure.pi (fun _ : Fin k ↦ airyPosMeasure) := by
        refine integral_mono_ae
          (integrable_bordered_det hcont hM hc hbound k hx hy).abs hint_prod ?_
        filter_upwards [hae] with t ht
        rw [borderedMatrix_def]
        have hdet := det_exp_decay_bound hM hbound
          (Fin.cons (α := fun _ ↦ ℝ) x t) (Fin.cons (α := fun _ ↦ ℝ) y t)
          (Fin.cases hx ht) (Fin.cases hy ht)
        simp only [Nat.cast_add, Nat.cast_one, Fin.prod_univ_succ, Fin.cons_zero,
          Fin.cons_succ] at hdet
        have hxy : Real.exp (-c * x) * Real.exp (-c * y) = Real.exp (-c * (x + y)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hprod : (∏ i : Fin k, Real.exp (-c * t i)) *
            (∏ j : Fin k, Real.exp (-c * t j)) = ∏ i : Fin k, Real.exp (-(2 * c) * t i) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← Real.exp_add]; congr 1; ring
        calc |(Matrix.of fun i j ↦
        K (Fin.cons (α := fun _ ↦ ℝ) x t i, Fin.cons (α := fun _ ↦ ℝ) y t j)).det|
            ≤ (M * Real.sqrt (k + 1 : ℝ)) ^ (k + 1) *
                (Real.exp (-c * x) * ∏ i : Fin k, Real.exp (-c * t i)) *
                (Real.exp (-c * y) * ∏ j : Fin k, Real.exp (-c * t j)) := hdet
          _ = ((M * Real.sqrt (k + 1 : ℝ)) ^ (k + 1) * Real.exp (-c * (x + y))) *
                ∏ i : Fin k, Real.exp (-(2 * c) * t i) := by
              rw [← hxy, ← hprod]; ring
    _ = ((M * Real.sqrt (k + 1 : ℝ)) ^ (k + 1) * Real.exp (-c * (x + y))) * (2 * c)⁻¹ ^ k := by
        rw [integral_const_mul, integral_fintype_prod_eq_pow (f := fun a ↦ Real.exp (-(2 * c) * a)),
          Fintype.card_fin,
          integral_exp_neg_mul_Ioi_zero (by linarith : 0 < 2 * c)]
    _ = M * (M / (2 * c)) ^ k * Real.sqrt (k + 1 : ℝ) ^ (k + 1) * Real.exp (-c * (x + y)) := by
        rw [mul_pow, pow_succ', div_eq_mul_inv, mul_pow]; ring

/-! ### Bordered minor Laplace recursion and diagonal integral -/

private lemma det_borderedMatrix_expand (K : ℝ × ℝ → ℝ) {k : ℕ} (x y : ℝ)
    (t : Fin (k + 1) → ℝ) :
    (borderedMatrix K x y t).det =
      K (x, y) * (Matrix.of fun i j : Fin (k + 1) ↦ K (t i, t j)).det -
        ∑ r : Fin (k + 1),
          (borderedMatrix K x (t r) (r.removeNth t)).det * K (t r, y) := by
  have hsub : ∀ r : Fin (k + 1),
      ((borderedMatrix K x y t).submatrix r.succ.succAbove Fin.succ).det =
        (-1 : ℝ) ^ r.val * (borderedMatrix K x (t r) (r.removeNth t)).det := fun r ↦ by
    have hperm : ((borderedMatrix K x y t).submatrix r.succ.succAbove Fin.succ).det =
        (-1 : ℝ) ^ r.val *
          (((borderedMatrix K x y t).submatrix r.succ.succAbove Fin.succ).submatrix id
            (Fin.cycleRange r).symm).det := by
      rw [Matrix.det_permute', Equiv.Perm.sign_symm, Fin.sign_cycleRange]
      simp [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    rw [hperm]
    congr 2
    ext i j
    simp only [Matrix.submatrix_apply, borderedMatrix_def, Matrix.of_apply, id_eq]
    have hrow : Fin.cons (α := fun _ ↦ ℝ) x t (r.succ.succAbove i) =
        Fin.cons (α := fun _ ↦ ℝ) x (r.removeNth t) i := by
      refine Fin.cases ?_ ?_ i
      · simp
      · intro a
        simp [Fin.succ_succAbove_succ, Fin.removeNth]
    have hcol : Fin.cons (α := fun _ ↦ ℝ) y t (Fin.succ ((Fin.cycleRange r).symm j)) =
        Fin.cons (α := fun _ ↦ ℝ) (t r) (r.removeNth t) j := by
      simp only [Fin.cons_succ]
      exact (congrFun (Fin.cons_removeNth_eq_comp_cycleRange_symm t r) j).symm
    rw [hrow, hcol]
  calc (borderedMatrix K x y t).det
      = ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) * borderedMatrix K x y t i 0 *
          ((borderedMatrix K x y t).submatrix i.succAbove Fin.succ).det :=
        Matrix.det_succ_column_zero _
    _ = K (x, y) * (Matrix.of fun i j : Fin (k + 1) ↦ K (t i, t j)).det +
          ∑ r : Fin (k + 1), (-1 : ℝ) ^ (r.val + 1) * K (t r, y) *
            ((borderedMatrix K x y t).submatrix r.succ.succAbove Fin.succ).det := by
        rw [Fin.sum_univ_succ]
        congr 1
        have h0 : (borderedMatrix K x y t).submatrix (0 : Fin (k + 2)).succAbove Fin.succ =
            Matrix.of fun i j : Fin (k + 1) ↦ K (t i, t j) := by
          ext i j; simp [borderedMatrix_def]
        rw [h0]
        simp [borderedMatrix_def]
    _ = K (x, y) * (Matrix.of fun i j : Fin (k + 1) ↦ K (t i, t j)).det +
          ∑ r : Fin (k + 1), -((borderedMatrix K x (t r) (r.removeNth t)).det * K (t r, y)) := by
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hsub r]
        have hsign : (-1 : ℝ) ^ (r.val + 1) * (-1 : ℝ) ^ r.val = -1 := by
          rw [← pow_add, show r.val + 1 + r.val = 2 * r.val + 1 by ring, pow_succ, pow_mul]
          norm_num
        calc (-1 : ℝ) ^ (r.val + 1) * K (t r, y) *
              ((-1 : ℝ) ^ r.val * (borderedMatrix K x (t r) (r.removeNth t)).det)
            = ((-1 : ℝ) ^ (r.val + 1) * (-1 : ℝ) ^ r.val) *
                ((borderedMatrix K x (t r) (r.removeNth t)).det * K (t r, y)) := by ring
          _ = -((borderedMatrix K x (t r) (r.removeNth t)).det * K (t r, y)) := by
              rw [hsign, neg_one_mul]
    _ = K (x, y) * (Matrix.of fun i j : Fin (k + 1) ↦ K (t i, t j)).det -
          ∑ r : Fin (k + 1),
            (borderedMatrix K x (t r) (r.removeNth t)).det * K (t r, y) := by
        rw [Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Diagonal integral of the bordered minor equals the next Fredholm term:
$\int_0^\infty B_k(K; x, x)\,dx = d_{k+1}(K)$. -/
theorem integral_borderedMinor_diag {K : ℝ × ℝ → ℝ} {M c : ℝ} (hcont : Continuous K)
    (hM : 0 ≤ M) (hc : 0 < c)
    (hbound : ∀ x, 0 ≤ x → ∀ y, 0 ≤ y → |K (x, y)| ≤ M * Real.exp (-c * (x + y))) (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), borderedMinor K k x x = fredholmTerm K (k + 1) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
  have hmp : MeasurePreserving e.symm
      (airyPosMeasure.prod (Measure.pi fun _ : Fin k ↦ airyPosMeasure))
      (Measure.pi fun _ : Fin (k + 1) ↦ airyPosMeasure) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ airyPosMeasure) 0).symm
  have hint_pi := integrable_principal_det hcont hM hc hbound (k + 1)
  have hint_prod : Integrable (fun p : ℝ × (Fin k → ℝ) ↦
      (borderedMatrix K p.1 p.1 p.2).det)
      (airyPosMeasure.prod (Measure.pi fun _ : Fin k ↦ airyPosMeasure)) := by
    have hcomp := hmp.integrable_comp_of_integrable hint_pi
    refine hcomp.congr (.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_apply, e]
    congr 1
    ext i j
    simp [borderedMatrix_def, MeasurableEquiv.piFinSuccAbove_symm_apply]
  rw [fredholmTerm_def, ← hmp.integral_comp']
  have hrewrite : (∫ p : ℝ × (Fin k → ℝ),
      (Matrix.of fun i j : Fin (k + 1) ↦ K (e.symm p i, e.symm p j)).det
        ∂airyPosMeasure.prod (Measure.pi fun _ : Fin k ↦ airyPosMeasure)) =
      ∫ p : ℝ × (Fin k → ℝ), (borderedMatrix K p.1 p.1 p.2).det
        ∂airyPosMeasure.prod (Measure.pi fun _ : Fin k ↦ airyPosMeasure) := by
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only
    rw [borderedMatrix_def]
    congr 1
    ext i j
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  rw [hrewrite, integral_prod _ hint_prod]
  rfl

/-- Fredholm's bordered minor recursion for `0 ≤ x`, `0 ≤ y`:
$B_{k+1}(K; x, y) = d_{k+1}(K) K(x, y) - (k + 1) \int_0^\infty B_k(K; x, u) K(u, y)\,du$. -/
theorem borderedMinor_succ {K : ℝ × ℝ → ℝ} {M c : ℝ} (hcont : Continuous K)
    (hM : 0 ≤ M) (hc : 0 < c)
    (hbound : ∀ x, 0 ≤ x → ∀ y, 0 ≤ y → |K (x, y)| ≤ M * Real.exp (-c * (x + y)))
    (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    borderedMinor K (k + 1) x y =
      fredholmTerm K (k + 1) * K (x, y) -
        ((k + 1 : ℕ) : ℝ) * ∫ u in Set.Ioi (0 : ℝ), borderedMinor K k x u * K (u, y) := by
  let μk := Measure.pi (fun _ : Fin k ↦ airyPosMeasure)
  let μk1 := Measure.pi (fun _ : Fin (k + 1) ↦ airyPosMeasure)
  have hterm0 : Integrable (fun t : Fin (k + 1) → ℝ ↦
      K (x, y) * (Matrix.of fun i j : Fin (k + 1) ↦ K (t i, t j)).det) μk1 :=
    (integrable_principal_det hcont hM hc hbound (k + 1)).const_mul _
  have hterm_r : ∀ r : Fin (k + 1),
      Integrable (fun t : Fin (k + 1) → ℝ ↦
        (borderedMatrix K x (t r) (r.removeNth t)).det * K (t r, y)) μk1 := fun r ↦ by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) r
    have hmp : MeasurePreserving e μk1 (airyPosMeasure.prod μk) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ airyPosMeasure) r
    have hprod_int : Integrable (fun p : ℝ × (Fin k → ℝ) ↦
        (borderedMatrix K x p.1 p.2).det * K (p.1, y)) (airyPosMeasure.prod μk) := by
      have hcont_f : Continuous fun p : ℝ × (Fin k → ℝ) ↦
          (borderedMatrix K x p.1 p.2).det * K (p.1, y) := by
        refine Continuous.mul ?_ (hcont.comp (continuous_fst.prodMk continuous_const))
        refine Continuous.matrix_det <| continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
        have h1 : Continuous fun p : ℝ × (Fin k → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) x p.2 i :=
          Fin.cases continuous_const (fun a ↦ (continuous_apply a).comp continuous_snd) i
        have h2 : Continuous fun p : ℝ × (Fin k → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2 j :=
          Fin.cases continuous_fst (fun a ↦ (continuous_apply a).comp continuous_snd) j
        exact hcont.comp (h1.prodMk h2)
      have hdom : Integrable (fun p : ℝ × (Fin k → ℝ) ↦
          ((M * Real.sqrt (k + 1 : ℝ)) ^ (k + 1) * M * Real.exp (-c * (x + y))) *
            (Real.exp (-(2 * c) * p.1) * ∏ i : Fin k, Real.exp (-(2 * c) * p.2 i)))
          (airyPosMeasure.prod μk) :=
        ((integrableOn_exp_neg_mul_Ioi_zero (by linarith : 0 < 2 * c)).mul_prod
          (Integrable.fintype_prod fun _ ↦
            integrableOn_exp_neg_mul_Ioi_zero (by linarith : 0 < 2 * c))).const_mul _
      refine hdom.mono' hcont_f.aestronglyMeasurable ?_
      have hae_u : ∀ᵐ u : ℝ ∂airyPosMeasure, 0 ≤ u := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; exact (Set.mem_Ioi.mp hu).le
      have hae_t : ∀ᵐ t : Fin k → ℝ ∂μk, ∀ i : Fin k, 0 ≤ t i := by
        rw [ae_all_iff]
        intro i
        exact (Measure.tendsto_eval_ae_ae (i := i)).eventually
          (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
        exact (Set.mem_Ioi.mp ha).le)
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_u,
        Measure.quasiMeasurePreserving_snd.ae hae_t] with p hu ht
      rw [Real.norm_eq_abs, abs_mul, borderedMatrix_def]
      have hdet := det_exp_decay_bound hM hbound
        (Fin.cons (α := fun _ ↦ ℝ) x p.2) (Fin.cons (α := fun _ ↦ ℝ) p.1 p.2)
        (Fin.cases hx ht) (Fin.cases hu ht)
      simp only [Nat.cast_add, Nat.cast_one, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ] at hdet
      have hKuy := hbound p.1 hu y hy
      calc |(Matrix.of fun i j ↦
            K (Fin.cons (α := fun _ ↦ ℝ) x p.2 i, Fin.cons (α := fun _ ↦ ℝ) p.1 p.2 j)).det| *
            |K (p.1, y)|
          ≤ ((M * Real.sqrt (k + 1 : ℝ)) ^ (k + 1) *
              (Real.exp (-c * x) * ∏ i : Fin k, Real.exp (-c * p.2 i)) *
              (Real.exp (-c * p.1) * ∏ j : Fin k, Real.exp (-c * p.2 j))) *
              (M * Real.exp (-c * (p.1 + y))) :=
            mul_le_mul hdet hKuy (abs_nonneg _) (by positivity)
        _ = ((M * Real.sqrt (k + 1 : ℝ)) ^ (k + 1) * M * Real.exp (-c * (x + y))) *
              (Real.exp (-(2 * c) * p.1) * ∏ i : Fin k, Real.exp (-(2 * c) * p.2 i)) := by
            have h1 : Real.exp (-c * x) * Real.exp (-c * p.1) * Real.exp (-c * (p.1 + y)) =
                Real.exp (-c * (x + y)) * Real.exp (-(2 * c) * p.1) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
            have h2 : (∏ i : Fin k, Real.exp (-c * p.2 i)) *
                (∏ j : Fin k, Real.exp (-c * p.2 j)) =
                ∏ i : Fin k, Real.exp (-(2 * c) * p.2 i) := by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [← Real.exp_add]; congr 1; ring
            calc ((M * Real.sqrt (k + 1 : ℝ)) ^ (k + 1) *
                  (Real.exp (-c * x) * ∏ i : Fin k, Real.exp (-c * p.2 i)) *
                  (Real.exp (-c * p.1) * ∏ j : Fin k, Real.exp (-c * p.2 j))) *
                  (M * Real.exp (-c * (p.1 + y)))
                = (M * Real.sqrt (k + 1 : ℝ)) ^ (k + 1) * M *
                    (Real.exp (-c * x) * Real.exp (-c * p.1) * Real.exp (-c * (p.1 + y))) *
                    ((∏ i : Fin k, Real.exp (-c * p.2 i)) *
                      (∏ j : Fin k, Real.exp (-c * p.2 j))) := by ring
              _ = _ := by rw [h1, h2]; ring
    exact hmp.integrable_comp_of_integrable hprod_int
  have hint_r : ∀ r : Fin (k + 1),
      (∫ t : Fin (k + 1) → ℝ, (borderedMatrix K x (t r) (r.removeNth t)).det * K (t r, y) ∂μk1) =
        ∫ u in Set.Ioi (0 : ℝ), borderedMinor K k x u * K (u, y) := fun r ↦ by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) r
    have hmp : MeasurePreserving e μk1 (airyPosMeasure.prod μk) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ airyPosMeasure) r
    have hprod_int : Integrable (fun p : ℝ × (Fin k → ℝ) ↦
        (borderedMatrix K x p.1 p.2).det * K (p.1, y)) (airyPosMeasure.prod μk) :=
      (hmp.symm.integrable_comp_of_integrable (hterm_r r)).congr (.of_forall fun p ↦ by
        simp [e])
    have heq := hmp.integral_comp' (g := fun p : ℝ × (Fin k → ℝ) ↦
      (borderedMatrix K x p.1 p.2).det * K (p.1, y))
    change (∫ t, (borderedMatrix K x (e t).1 (e t).2).det * K ((e t).1, y) ∂μk1) = _ at heq
    have hlhs : (∫ t : Fin (k + 1) → ℝ,
        (borderedMatrix K x (t r) (r.removeNth t)).det * K (t r, y) ∂μk1) =
        ∫ p : ℝ × (Fin k → ℝ), (borderedMatrix K x p.1 p.2).det * K (p.1, y)
          ∂airyPosMeasure.prod μk := heq
    rw [hlhs, integral_prod _ hprod_int]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [borderedMinor_def, integral_mul_const]
  rw [borderedMinor_def]
  have h1 : (∫ t : Fin (k + 1) → ℝ, (borderedMatrix K x y t).det ∂μk1) =
      ∫ t : Fin (k + 1) → ℝ,
        (K (x, y) * (Matrix.of fun i j : Fin (k + 1) ↦ K (t i, t j)).det -
          ∑ r : Fin (k + 1), (borderedMatrix K x (t r) (r.removeNth t)).det * K (t r, y)) ∂μk1 :=
    integral_congr_ae (.of_forall fun t ↦ det_borderedMatrix_expand K x y t)
  rw [h1, integral_sub hterm0 (integrable_finsetSum Finset.univ fun r _ ↦ hterm_r r),
    integral_const_mul, integral_finsetSum Finset.univ fun r _ ↦ hterm_r r,
    Finset.sum_congr rfl fun r _ ↦ hint_r r]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_comm (K (x, y))]
  rw [fredholmTerm_def]

/-! ### Entirety of `fredholmDetC`, Fredholm first-minor equation, and diagonal derivative -/

/-- Summability of the Fredholm determinant series for every `z : ℂ`. -/
theorem summable_fredholmDetC_terms {K : ℝ × ℝ → ℝ} {M c : ℝ} (hcont : Continuous K)
    (hM : 0 ≤ M) (hc : 0 < c)
    (hbound : ∀ x, 0 ≤ x → ∀ y, 0 ≤ y → |K (x, y)| ≤ M * Real.exp (-c * (x + y))) (z : ℂ) :
    Summable fun k : ℕ ↦ (-z) ^ k / (k.factorial : ℂ) * (fredholmTerm K k : ℂ) := by
  refine Summable.of_norm_bounded
    (g := fun k : ℕ ↦ (‖z‖ * (M / (2 * c))) ^ k * Real.sqrt k ^ k / (k.factorial : ℝ))
    (summable_hadamard_term_series (‖z‖ * (M / (2 * c))) (by positivity)) fun k ↦ ?_
  rw [norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, mul_pow]
  calc ‖z‖ ^ k / (k.factorial : ℝ) * |fredholmTerm K k|
      ≤ ‖z‖ ^ k / (k.factorial : ℝ) * ((M / (2 * c)) ^ k * Real.sqrt k ^ k) :=
        mul_le_mul_of_nonneg_left (abs_fredholmTerm_le hcont hM hc hbound k) (by positivity)
    _ = ‖z‖ ^ k * (M / (2 * c)) ^ k * Real.sqrt k ^ k / (k.factorial : ℝ) := by ring

/-- Summability of the Fredholm first-minor series for every `z : ℂ` and `0 ≤ x, y`. -/
theorem summable_fredholmMinorC_terms {K : ℝ × ℝ → ℝ} {M c : ℝ} (hcont : Continuous K)
    (hM : 0 ≤ M) (hc : 0 < c)
    (hbound : ∀ x, 0 ≤ x → ∀ y, 0 ≤ y → |K (x, y)| ≤ M * Real.exp (-c * (x + y)))
    (z : ℂ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Summable fun k : ℕ ↦ (-z) ^ k / (k.factorial : ℂ) * (borderedMinor K k x y : ℂ) := by
  refine Summable.of_norm_bounded
    (g := fun k : ℕ ↦ (M * Real.exp (-c * (x + y))) *
      ((‖z‖ * (M / (2 * c))) ^ k * Real.sqrt (k + 1 : ℝ) ^ (k + 1) / (k.factorial : ℝ)))
    ((summable_hadamard_series (‖z‖ * (M / (2 * c))) (by positivity)).mul_left _) fun k ↦ ?_
  rw [norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, mul_pow]
  calc ‖z‖ ^ k / (k.factorial : ℝ) * |borderedMinor K k x y|
      ≤ ‖z‖ ^ k / (k.factorial : ℝ) *
          (M * (M / (2 * c)) ^ k * Real.sqrt (k + 1 : ℝ) ^ (k + 1) * Real.exp (-c * (x + y))) :=
        mul_le_mul_of_nonneg_left (abs_borderedMinor_le hcont hM hc hbound k hx hy) (by positivity)
    _ = _ := by ring

/-- Exponential decay bound on the entire Fredholm first-minor series `fredholmMinorC`. -/
theorem norm_fredholmMinorC_le {K : ℝ × ℝ → ℝ} {M c : ℝ} (hcont : Continuous K)
    (hM : 0 ≤ M) (hc : 0 < c)
    (hbound : ∀ x, 0 ≤ x → ∀ y, 0 ≤ y → |K (x, y)| ≤ M * Real.exp (-c * (x + y)))
    (z : ℂ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖fredholmMinorC K z x y‖ ≤
      (M * ∑' k : ℕ, (‖z‖ * (M / (2 * c))) ^ k *
        Real.sqrt (k + 1 : ℝ) ^ (k + 1) / (k.factorial : ℝ)) * Real.exp (-c * (x + y)) := by
  have hsum := summable_hadamard_series (‖z‖ * (M / (2 * c))) (by positivity)
  have hnorm_sum : Summable fun k : ℕ ↦
      ‖(-z) ^ k / (k.factorial : ℂ) * (borderedMinor K k x y : ℂ)‖ :=
    (summable_fredholmMinorC_terms hcont hM hc hbound z hx hy).norm
  rw [fredholmMinorC_def]
  calc ‖∑' k : ℕ, (-z) ^ k / (k.factorial : ℂ) * (borderedMinor K k x y : ℂ)‖
      ≤ ∑' k : ℕ, ‖(-z) ^ k / (k.factorial : ℂ) * (borderedMinor K k x y : ℂ)‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, (M * Real.exp (-c * (x + y))) *
          ((‖z‖ * (M / (2 * c))) ^ k * Real.sqrt (k + 1 : ℝ) ^ (k + 1) / (k.factorial : ℝ)) := by
        refine hnorm_sum.tsum_le_tsum (fun k ↦ ?_) (hsum.mul_left _)
        rw [norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_natCast, Complex.norm_real,
          Real.norm_eq_abs, mul_pow]
        calc ‖z‖ ^ k / (k.factorial : ℝ) * |borderedMinor K k x y|
            ≤ ‖z‖ ^ k / (k.factorial : ℝ) *
                (M * (M / (2 * c)) ^ k * Real.sqrt (k + 1 : ℝ) ^ (k + 1) *
                  Real.exp (-c * (x + y))) :=
              mul_le_mul_of_nonneg_left (abs_borderedMinor_le hcont hM hc hbound k hx hy)
                (by positivity)
          _ = _ := by ring
    _ = (M * ∑' k : ℕ, (‖z‖ * (M / (2 * c))) ^ k *
          Real.sqrt (k + 1 : ℝ) ^ (k + 1) / (k.factorial : ℝ)) * Real.exp (-c * (x + y)) := by
        rw [tsum_mul_left]; ring

/-- Continuity of `y ↦ borderedMinor K k x y` on `[0, ∞)` for `0 ≤ x`. -/
theorem continuousOn_borderedMinor_snd {K : ℝ × ℝ → ℝ} {M c : ℝ} (hcont : Continuous K)
    (hM : 0 ≤ M) (hc : 0 < c)
    (hbound : ∀ x, 0 ≤ x → ∀ y, 0 ≤ y → |K (x, y)| ≤ M * Real.exp (-c * (x + y)))
    (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ContinuousOn (fun y ↦ borderedMinor K k x y) (Set.Ici 0) := by
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  refine continuous_of_dominated (μ := Measure.pi fun _ : Fin k ↦ airyPosMeasure)
    (F := fun y : Set.Ici (0 : ℝ) ↦ fun t : Fin k → ℝ ↦ (borderedMatrix K x y.1 t).det)
    (bound := fun t : Fin k → ℝ ↦ (M * Real.sqrt (k + 1 : ℝ)) ^ (k + 1) *
      ∏ i : Fin k, Real.exp (-(2 * c) * t i)) ?_ ?_ ?_ ?_
  · intro y
    exact (integrable_bordered_det hcont hM hc hbound k hx y.2).aestronglyMeasurable
  · intro y
    filter_upwards [ae_pi_nonneg_airyPosMeasure k] with t ht
    rw [Real.norm_eq_abs, borderedMatrix_def]
    have hdet := det_exp_decay_bound hM hbound
      (Fin.cons (α := fun _ ↦ ℝ) x t) (Fin.cons (α := fun _ ↦ ℝ) y.1 t)
      (Fin.cases hx ht) (Fin.cases y.2 ht)
    simp only [Nat.cast_add, Nat.cast_one, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ] at hdet
    have hexp_le : Real.exp (-c * x) * Real.exp (-c * y.1) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]
      have hy0 : 0 ≤ y.1 := y.2
      nlinarith
    have hprod : (∏ i : Fin k, Real.exp (-c * t i)) * (∏ j : Fin k, Real.exp (-c * t j)) =
        ∏ i : Fin k, Real.exp (-(2 * c) * t i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Real.exp_add]; congr 1; ring
    calc |(Matrix.of fun i j ↦
          K (Fin.cons (α := fun _ ↦ ℝ) x t i, Fin.cons (α := fun _ ↦ ℝ) y.1 t j)).det|
        ≤ (M * Real.sqrt (k + 1 : ℝ)) ^ (k + 1) *
            (Real.exp (-c * x) * Real.exp (-c * y.1)) *
            ((∏ i : Fin k, Real.exp (-c * t i)) * (∏ j : Fin k, Real.exp (-c * t j))) := by
          linarith [hdet]
      _ ≤ (M * Real.sqrt (k + 1 : ℝ)) ^ (k + 1) * 1 * ∏ i : Fin k, Real.exp (-(2 * c) * t i) := by
          rw [hprod]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_le (by positivity))
            (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      _ = _ := by ring
  · exact (Integrable.fintype_prod fun _ ↦
      integrableOn_exp_neg_mul_Ioi_zero (by linarith : 0 < 2 * c)).const_mul _
  · refine .of_forall fun t ↦ Continuous.matrix_det <|
      continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have h2 : Continuous fun y : Set.Ici (0 : ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) y.1 t j :=
      Fin.cases continuous_subtype_val (fun _ ↦ continuous_const) j
    exact hcont.comp (continuous_const.prodMk h2)

private lemma continuousOn_borderedMinor_diag {K : ℝ × ℝ → ℝ} {M c : ℝ} (hcont : Continuous K)
    (hM : 0 ≤ M) (hc : 0 < c)
    (hbound : ∀ x, 0 ≤ x → ∀ y, 0 ≤ y → |K (x, y)| ≤ M * Real.exp (-c * (x + y))) (k : ℕ) :
    ContinuousOn (fun x ↦ borderedMinor K k x x) (Set.Ici 0) := by
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  refine continuous_of_dominated (μ := Measure.pi fun _ : Fin k ↦ airyPosMeasure)
    (F := fun x : Set.Ici (0 : ℝ) ↦ fun t : Fin k → ℝ ↦ (borderedMatrix K x.1 x.1 t).det)
    (bound := fun t : Fin k → ℝ ↦ (M * Real.sqrt (k + 1 : ℝ)) ^ (k + 1) *
      ∏ i : Fin k, Real.exp (-(2 * c) * t i)) ?_ ?_ ?_ ?_
  · intro x
    exact (integrable_bordered_det hcont hM hc hbound k x.2 x.2).aestronglyMeasurable
  · intro x
    filter_upwards [ae_pi_nonneg_airyPosMeasure k] with t ht
    rw [Real.norm_eq_abs, borderedMatrix_def]
    have hdet := det_exp_decay_bound hM hbound
      (Fin.cons (α := fun _ ↦ ℝ) x.1 t) (Fin.cons (α := fun _ ↦ ℝ) x.1 t)
      (Fin.cases x.2 ht) (Fin.cases x.2 ht)
    simp only [Nat.cast_add, Nat.cast_one, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ] at hdet
    have hexp_le : Real.exp (-c * x.1) * Real.exp (-c * x.1) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]
      have hx0 : 0 ≤ x.1 := x.2
      nlinarith
    have hprod : (∏ i : Fin k, Real.exp (-c * t i)) * (∏ j : Fin k, Real.exp (-c * t j)) =
        ∏ i : Fin k, Real.exp (-(2 * c) * t i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Real.exp_add]; congr 1; ring
    calc |(Matrix.of fun i j ↦
          K (Fin.cons (α := fun _ ↦ ℝ) x.1 t i, Fin.cons (α := fun _ ↦ ℝ) x.1 t j)).det|
        ≤ (M * Real.sqrt (k + 1 : ℝ)) ^ (k + 1) *
            (Real.exp (-c * x.1) * Real.exp (-c * x.1)) *
            ((∏ i : Fin k, Real.exp (-c * t i)) * (∏ j : Fin k, Real.exp (-c * t j))) := by
          linarith [hdet]
      _ ≤ (M * Real.sqrt (k + 1 : ℝ)) ^ (k + 1) * 1 * ∏ i : Fin k, Real.exp (-(2 * c) * t i) := by
          rw [hprod]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_le (by positivity))
            (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      _ = _ := by ring
  · exact (Integrable.fintype_prod fun _ ↦
      integrableOn_exp_neg_mul_Ioi_zero (by linarith : 0 < 2 * c)).const_mul _
  · refine .of_forall fun t ↦ Continuous.matrix_det <|
      continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have h1 : Continuous fun x : Set.Ici (0 : ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) x.1 t i :=
      Fin.cases continuous_subtype_val (fun _ ↦ continuous_const) i
    have h2 : Continuous fun x : Set.Ici (0 : ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) x.1 t j :=
      Fin.cases continuous_subtype_val (fun _ ↦ continuous_const) j
    exact hcont.comp (h1.prodMk h2)

/-- Fredholm's first-minor integral equation for every `z : ℂ` and `0 ≤ x, y`:
$N_K(z; x, y) = D_K(z) K(x, y) + z \int_0^\infty N_K(z; x, u) K(u, y)\,du$. -/
theorem fredholmMinorC_eq {K : ℝ × ℝ → ℝ} {M c : ℝ} (hcont : Continuous K)
    (hM : 0 ≤ M) (hc : 0 < c)
    (hbound : ∀ x, 0 ≤ x → ∀ y, 0 ≤ y → |K (x, y)| ≤ M * Real.exp (-c * (x + y)))
    (z : ℂ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    fredholmMinorC K z x y =
      fredholmDetC K z * (K (x, y) : ℂ) +
        z * ∫ u in Set.Ioi (0 : ℝ), fredholmMinorC K z x u * (K (u, y) : ℂ) := by
  have hsumN := summable_fredholmMinorC_terms hcont hM hc hbound z hx hy
  have hsumD := (summable_fredholmDetC_terms hcont hM hc hbound z).mul_right (K (x, y) : ℂ)
  have hF_int : ∀ k : ℕ, Integrable
      (fun u : ℝ ↦ ((-z) ^ k / (k.factorial : ℂ) * (borderedMinor K k x u : ℂ)) * (K (u, y) : ℂ))
      airyPosMeasure := fun k ↦ by
    have hmeas : AEStronglyMeasurable
        (fun u : ℝ ↦ ((-z) ^ k / (k.factorial : ℂ) * (borderedMinor K k x u : ℂ)) * (K (u, y) : ℂ))
        airyPosMeasure := by
      have h1 : ContinuousOn (fun u ↦ ((borderedMinor K k x u : ℂ))) (Set.Ioi 0) :=
        (Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_borderedMinor_snd hcont hM hc hbound k hx)).mono Set.Ioi_subset_Ici_self
      have h2 : ContinuousOn (fun u ↦ (K (u, y) : ℂ)) (Set.Ioi 0) :=
        (Complex.continuous_ofReal.comp
          (hcont.comp (continuous_id.prodMk continuous_const))).continuousOn
      exact (((continuousOn_const.mul h1).mul h2)).aestronglyMeasurable measurableSet_Ioi
    refine ((integrableOn_exp_neg_mul_Ioi_zero (by linarith : 0 < 2 * c)).const_mul
      ((‖z‖ ^ k / (k.factorial : ℝ)) *
        (M * (M / (2 * c)) ^ k * Real.sqrt (k + 1 : ℝ) ^ (k + 1)) * M *
          Real.exp (-c * (x + y)))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_natCast,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    calc ‖z‖ ^ k / (k.factorial : ℝ) * |borderedMinor K k x u| * |K (u, y)|
        ≤ ‖z‖ ^ k / (k.factorial : ℝ) *
            (M * (M / (2 * c)) ^ k * Real.sqrt (k + 1 : ℝ) ^ (k + 1) *
              Real.exp (-c * (x + u))) * (M * Real.exp (-c * (u + y))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (abs_borderedMinor_le hcont hM hc hbound k hx hu0)
            (by positivity)) (hbound u hu0 y hy) (abs_nonneg _) (by positivity)
      _ = _ := by
          have hexp : Real.exp (-c * (x + u)) * Real.exp (-c * (u + y)) =
              Real.exp (-c * (x + y)) * Real.exp (-(2 * c) * u) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc ‖z‖ ^ k / (k.factorial : ℝ) *
                (M * (M / (2 * c)) ^ k * Real.sqrt (k + 1 : ℝ) ^ (k + 1) *
                  Real.exp (-c * (x + u))) * (M * Real.exp (-c * (u + y)))
              = (‖z‖ ^ k / (k.factorial : ℝ) *
                  (M * (M / (2 * c)) ^ k * Real.sqrt (k + 1 : ℝ) ^ (k + 1)) * M) *
                  (Real.exp (-c * (x + u)) * Real.exp (-c * (u + y))) := by ring
            _ = _ := by rw [hexp]; ring
  have hF_sum : Summable fun k : ℕ ↦
      ∫ u in Set.Ioi (0 : ℝ),
        ‖((-z) ^ k / (k.factorial : ℂ) * (borderedMinor K k x u : ℂ)) * (K (u, y) : ℂ)‖ := by
    refine ((summable_hadamard_series (‖z‖ * (M / (2 * c))) (by positivity)).mul_left
      (M * M * Real.exp (-c * (x + y)) * (2 * c)⁻¹)).of_nonneg_of_le
      (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    calc ∫ u in Set.Ioi (0 : ℝ),
            ‖((-z) ^ k / (k.factorial : ℂ) * (borderedMinor K k x u : ℂ)) * (K (u, y) : ℂ)‖
        ≤ ∫ u in Set.Ioi (0 : ℝ),
            ((‖z‖ ^ k / (k.factorial : ℝ)) *
              (M * (M / (2 * c)) ^ k * Real.sqrt (k + 1 : ℝ) ^ (k + 1)) * M *
                Real.exp (-c * (x + y))) * Real.exp (-(2 * c) * u) := by
          refine integral_mono_ae (hF_int k).norm
            ((integrableOn_exp_neg_mul_Ioi_zero (by linarith : 0 < 2 * c)).const_mul _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
          rw [norm_mul, norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_natCast,
            Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          calc ‖z‖ ^ k / (k.factorial : ℝ) * |borderedMinor K k x u| * |K (u, y)|
              ≤ ‖z‖ ^ k / (k.factorial : ℝ) *
                  (M * (M / (2 * c)) ^ k * Real.sqrt (k + 1 : ℝ) ^ (k + 1) *
                    Real.exp (-c * (x + u))) * (M * Real.exp (-c * (u + y))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left
                  (abs_borderedMinor_le hcont hM hc hbound k hx hu0) (by positivity))
                  (hbound u hu0 y hy) (abs_nonneg _) (by positivity)
            _ = _ := by
                have hexp : Real.exp (-c * (x + u)) * Real.exp (-c * (u + y)) =
                    Real.exp (-c * (x + y)) * Real.exp (-(2 * c) * u) := by
                  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
                calc ‖z‖ ^ k / (k.factorial : ℝ) *
                      (M * (M / (2 * c)) ^ k * Real.sqrt (k + 1 : ℝ) ^ (k + 1) *
                        Real.exp (-c * (x + u))) * (M * Real.exp (-c * (u + y)))
                    = (‖z‖ ^ k / (k.factorial : ℝ) *
                        (M * (M / (2 * c)) ^ k * Real.sqrt (k + 1 : ℝ) ^ (k + 1)) * M) *
                        (Real.exp (-c * (x + u)) * Real.exp (-c * (u + y))) := by ring
                  _ = _ := by rw [hexp]; ring
      _ = M * M * Real.exp (-c * (x + y)) * (2 * c)⁻¹ *
            ((‖z‖ * (M / (2 * c))) ^ k * Real.sqrt (k + 1 : ℝ) ^ (k + 1) / (k.factorial : ℝ)) := by
          rw [integral_const_mul, integral_exp_neg_mul_Ioi_zero (by linarith : 0 < 2 * c),
            mul_pow]; ring
  have hswap : (∫ u in Set.Ioi (0 : ℝ), fredholmMinorC K z x u * (K (u, y) : ℂ)) =
      ∑' k : ℕ, (-z) ^ k / (k.factorial : ℂ) *
        ((∫ u in Set.Ioi (0 : ℝ), borderedMinor K k x u * K (u, y) : ℝ) : ℂ) := by
    have h1 : (∫ u in Set.Ioi (0 : ℝ), fredholmMinorC K z x u * (K (u, y) : ℂ)) =
        ∫ u in Set.Ioi (0 : ℝ),
          ∑' k : ℕ,
            ((-z) ^ k / (k.factorial : ℂ) * (borderedMinor K k x u : ℂ)) * (K (u, y) : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      rw [fredholmMinorC_def, tsum_mul_right]
    rw [h1, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
    refine tsum_congr fun k ↦ ?_
    simp_rw [mul_assoc, integral_const_mul, ← Complex.ofReal_mul]
    rw [integral_complex_ofReal]
  have hdiff : fredholmMinorC K z x y - fredholmDetC K z * (K (x, y) : ℂ) =
      z * ∫ u in Set.Ioi (0 : ℝ), fredholmMinorC K z x u * (K (u, y) : ℂ) := by
    rw [fredholmMinorC_def, fredholmDetC_def, ← tsum_mul_right, ← hsumN.tsum_sub hsumD,
      (hsumN.sub hsumD).tsum_eq_zero_add]
    have h0 : (-z) ^ 0 / ((0 : ℕ).factorial : ℂ) * (borderedMinor K 0 x y : ℂ) -
        (-z) ^ 0 / ((0 : ℕ).factorial : ℂ) * (fredholmTerm K 0 : ℂ) * (K (x, y) : ℂ) = 0 := by
      simp
    rw [h0, zero_add, hswap, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [borderedMinor_succ hcont hM hc hbound k hx hy]
    push_cast
    have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hfac : ((k + 1).factorial : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac, pow_succ]
    field_simp [hk1, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
    push_cast
    ring
  exact eq_add_of_sub_eq' hdiff

/-- Complex derivative of `fredholmDetC K` at every `z : ℂ`:
$\frac{d}{dz} D_K(z) = -\int_0^\infty N_K(z; x, x)\,dx$. -/
theorem hasDerivAt_fredholmDetC {K : ℝ × ℝ → ℝ} {M c : ℝ} (hcont : Continuous K)
    (hM : 0 ≤ M) (hc : 0 < c)
    (hbound : ∀ x, 0 ≤ x → ∀ y, 0 ≤ y → |K (x, y)| ≤ M * Real.exp (-c * (x + y))) (z₀ : ℂ) :
    HasDerivAt (fredholmDetC K)
      (-∫ x in Set.Ioi (0 : ℝ), fredholmMinorC K z₀ x x) z₀ := by
  let R : ℝ := ‖z₀‖ + 1
  have hR : 0 ≤ R := by positivity
  have ht_open : IsOpen (Metric.ball (0 : ℂ) R) := Metric.isOpen_ball
  have ht_conn : IsPreconnected (Metric.ball (0 : ℂ) R) := (convex_ball (0 : ℂ) R).isPreconnected
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) R := by simp [R]
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    simp only [Metric.mem_ball, dist_self, R]
    positivity
  let g : ℕ → ℂ → ℂ := fun k z ↦ (-z) ^ k / (k.factorial : ℂ) * (fredholmTerm K k : ℂ)
  let g' : ℕ → ℂ → ℂ := fun k z ↦
    match k with
    | 0 => 0
    | n + 1 => -((-z) ^ n / (n.factorial : ℂ) * (fredholmTerm K (n + 1) : ℂ))
  have hg_deriv : ∀ k z, z ∈ Metric.ball (0 : ℂ) R → HasDerivAt (g k) (g' k z) z := fun k z _ ↦ by
    cases k with
    | zero => simpa [g, g'] using hasDerivAt_const z (1 : ℂ)
    | succ n =>
      have h1 : HasDerivAt (fun w : ℂ ↦ (-w) ^ (n + 1))
          (((n + 1 : ℕ) : ℂ) * (-z) ^ n * (-1)) z := by
        simpa [Function.comp_def] using
          ((hasDerivAt_pow (n + 1) (-z)).comp z (hasDerivAt_id z).neg)
      have h2 := (h1.div_const ((n + 1).factorial : ℂ)).mul_const (fredholmTerm K (n + 1) : ℂ)
      refine h2.congr_deriv ?_
      have hfac : ((n + 1).factorial : ℂ) = ((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      simp only [g', hfac]
      have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      field_simp [hn1, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  let u : ℕ → ℝ := fun k ↦
    match k with
    | 0 => 0
    | n + 1 => (M / (2 * c)) * ((R * (M / (2 * c))) ^ n *
        Real.sqrt (n + 1 : ℝ) ^ (n + 1) / (n.factorial : ℝ))
  have hu_sum : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (summable_hadamard_series (R * (M / (2 * c))) (by positivity)).mul_left (M / (2 * c))
  have hg'_bound : ∀ k z, z ∈ Metric.ball (0 : ℂ) R → ‖g' k z‖ ≤ u k := fun k z hz ↦ by
    cases k with
    | zero => simp [g', u]
    | succ n =>
      have hzR : ‖z‖ ≤ R := (mem_ball_zero_iff.mp hz).le
      simp only [g', u, norm_neg, norm_mul, norm_div, norm_pow, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs]
      calc ‖z‖ ^ n / (n.factorial : ℝ) * |fredholmTerm K (n + 1)|
          ≤ R ^ n / (n.factorial : ℝ) *
              ((M / (2 * c)) ^ (n + 1) * Real.sqrt (n + 1 : ℝ) ^ (n + 1)) :=
            mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hzR n)
              (by positivity)) (by simpa using abs_fredholmTerm_le hcont hM hc hbound (n + 1))
              (abs_nonneg _) (by positivity)
        _ = (M / (2 * c)) * ((R * (M / (2 * c))) ^ n *
              Real.sqrt (n + 1 : ℝ) ^ (n + 1) / (n.factorial : ℝ)) := by
            rw [pow_succ', mul_pow]; ring
  have hd := hasDerivAt_tsum_of_isPreconnected hu_sum ht_open ht_conn hg_deriv hg'_bound h0_mem
    (summable_fredholmDetC_terms hcont hM hc hbound 0) hz₀_mem
  have hsum_g' : (∑' k : ℕ, g' k z₀) = -∫ x in Set.Ioi (0 : ℝ), fredholmMinorC K z₀ x x := by
    have hsum_g'_all : Summable fun k : ℕ ↦ g' k z₀ :=
      Summable.of_norm_bounded hu_sum fun k ↦ hg'_bound k z₀ hz₀_mem
    rw [hsum_g'_all.tsum_eq_zero_add]
    simp only [g', zero_add, tsum_neg]
    congr 1
    have hF_int : ∀ n : ℕ, Integrable
        (fun x : ℝ ↦ (-z₀) ^ n / (n.factorial : ℂ) * (borderedMinor K n x x : ℂ))
        airyPosMeasure := fun n ↦ by
      have hmeas : AEStronglyMeasurable
          (fun x : ℝ ↦ (-z₀) ^ n / (n.factorial : ℂ) * (borderedMinor K n x x : ℂ))
          airyPosMeasure := by
        have h1 : ContinuousOn (fun x ↦ (borderedMinor K n x x : ℂ)) (Set.Ioi 0) :=
          (Complex.continuous_ofReal.comp_continuousOn
            (continuousOn_borderedMinor_diag hcont hM hc hbound n)).mono Set.Ioi_subset_Ici_self
        exact (continuousOn_const.mul h1).aestronglyMeasurable measurableSet_Ioi
      refine ((integrableOn_exp_neg_mul_Ioi_zero (by linarith : 0 < 2 * c)).const_mul
        ((‖z₀‖ ^ n / (n.factorial : ℝ)) *
          (M * (M / (2 * c)) ^ n * Real.sqrt (n + 1 : ℝ) ^ (n + 1)))).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
      rw [norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_natCast, Complex.norm_real,
        Real.norm_eq_abs]
      calc ‖z₀‖ ^ n / (n.factorial : ℝ) * |borderedMinor K n x x|
          ≤ ‖z₀‖ ^ n / (n.factorial : ℝ) *
              (M * (M / (2 * c)) ^ n * Real.sqrt (n + 1 : ℝ) ^ (n + 1) *
                Real.exp (-c * (x + x))) :=
            mul_le_mul_of_nonneg_left (abs_borderedMinor_le hcont hM hc hbound n hx0 hx0)
              (by positivity)
        _ = _ := by rw [show -c * (x + x) = -(2 * c) * x by ring]; ring
    have hF_sum : Summable fun n : ℕ ↦
        ∫ x in Set.Ioi (0 : ℝ), ‖(-z₀) ^ n / (n.factorial : ℂ) * (borderedMinor K n x x : ℂ)‖ := by
      refine ((summable_hadamard_series (‖z₀‖ * (M / (2 * c))) (by positivity)).mul_left
        (M * (2 * c)⁻¹)).of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
      calc ∫ x in Set.Ioi (0 : ℝ), ‖(-z₀) ^ n / (n.factorial : ℂ) * (borderedMinor K n x x : ℂ)‖
          ≤ ∫ x in Set.Ioi (0 : ℝ),
              ((‖z₀‖ ^ n / (n.factorial : ℝ)) *
                (M * (M / (2 * c)) ^ n * Real.sqrt (n + 1 : ℝ) ^ (n + 1))) *
                Real.exp (-(2 * c) * x) := by
            refine integral_mono_ae (hF_int n).norm
              ((integrableOn_exp_neg_mul_Ioi_zero (by linarith : 0 < 2 * c)).const_mul _) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
            rw [norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_natCast, Complex.norm_real,
              Real.norm_eq_abs]
            calc ‖z₀‖ ^ n / (n.factorial : ℝ) * |borderedMinor K n x x|
                ≤ ‖z₀‖ ^ n / (n.factorial : ℝ) *
                    (M * (M / (2 * c)) ^ n * Real.sqrt (n + 1 : ℝ) ^ (n + 1) *
                      Real.exp (-c * (x + x))) :=
                  mul_le_mul_of_nonneg_left (abs_borderedMinor_le hcont hM hc hbound n hx0 hx0)
                    (by positivity)
              _ = _ := by rw [show -c * (x + x) = -(2 * c) * x by ring]; ring
        _ = M * (2 * c)⁻¹ * ((‖z₀‖ * (M / (2 * c))) ^ n *
              Real.sqrt (n + 1 : ℝ) ^ (n + 1) / (n.factorial : ℝ)) := by
            rw [integral_const_mul, integral_exp_neg_mul_Ioi_zero (by linarith : 0 < 2 * c),
            mul_pow]; ring
    rw [show (fun x ↦ fredholmMinorC K z₀ x x) =
      fun x ↦ ∑' n : ℕ, (-z₀) ^ n / (n.factorial : ℂ) * (borderedMinor K n x x : ℂ) from rfl,
      ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
    refine tsum_congr fun n ↦ ?_
    rw [integral_const_mul, integral_complex_ofReal,
      integral_borderedMinor_diag hcont hM hc hbound n]
  exact hd.congr_deriv hsum_g'


end ProbabilityTheory
