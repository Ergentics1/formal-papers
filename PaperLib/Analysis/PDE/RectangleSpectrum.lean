module

public import PaperLib.Analysis.PDE.DirichletSpectrum
public import TauCeti.Analysis.PDE.ClassicalSolution
public import TauCeti.Analysis.PDE.Spectrum.Box

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Exact Dirichlet Laplacian Spectra on Open Boxes and the Nonconvex L-Shaped Domain

This module computes the exact Dirichlet Laplacian spectrum and $L^2$-orthonormal product sine
eigenfunctions on arbitrary $d$-dimensional open coordinate boxes
$Q = \prod_{i \in \iota} (a_i, b_i) \subset \mathbb{R}^\iota$ (including $(0, 1)^2$), and
establishes an explicit Dirichlet eigenvalue and domain-monotonicity spectral bounds on the
nonconvex planar L-shaped domain $L = (0, 2)^2 \setminus [1, 2]^2$.

## Main declarations

* `TauCeti.PDE.openBox`, `TauCeti.PDE.unitSquareDomain`: open coordinate boxes
  $\prod_{i \in \iota} (a_i, b_i)$ in `EuclideanSpace ℝ ι` and $(0, 1)^2$, with boundedness,
  nonemptiness, and frontier characterization.
* `TauCeti.PDE.normalizedBoxSineMode`: $L^2(Q)$-normalized product sine modes
  $\left(\prod_i \sqrt{2/(b_i - a_i)}\right) \prod_i \sin(k_i \pi (x_i - a_i)/(b_i - a_i))$
  (built on `TauCeti.PDE.boxSineMode` from `TauCeti.Analysis.PDE.Spectrum.Box`), with
  smoothness, boundary vanishing, exact pointwise Laplacian, $L^2$-norm, and orthogonality.
* `TauCeti.PDE.isDirichletEigenvalue_laplacian_openBox`,
  `TauCeti.PDE.isDirichletEigenvalue_laplacian_openBox_iff`,
  `TauCeti.PDE.firstDirichletEigenvalue_laplacian_openBox`,
  `TauCeti.PDE.isDirichletEigenvalue_laplacian_unitSquare`: exact Dirichlet spectrum
  $\{\sum_i (k_i \pi / (b_i - a_i))^2 \mid \forall i,\, k_i \ge 1\}$ and principal eigenvalue
  $\sum_i (\pi / (b_i - a_i))^2$ on open boxes and $(0, 1)^2$.
* `TauCeti.PDE.lShapedDomain`, `TauCeti.PDE.lShapedModeThree`: the nonconvex planar L-shaped
  domain $(0, 2)^2 \setminus [1, 2]^2$ of area $3$, its exact normalized Dirichlet eigenmode
  $\frac{2}{\sqrt{3}} \sin(\pi x_0) \sin(\pi x_1)$ for eigenvalue $2\pi^2$, and the
  domain-monotonicity enclosure $\pi^2 / 2 \le \lambda_1(L) \le \frac{5}{4} \pi^2 < 2 \pi^2$.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Bornology Filter InnerProductSpace Laplacian _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Real

/-! ### Open coordinate boxes and product sine modes -/

section OpenBoxDefs

variable {ι : Type*} [Fintype ι]

/-- The open coordinate box $\prod_{i \in \iota} (a_i, b_i)$ in `EuclideanSpace ℝ ι`. -/
@[expose] def openBox (a b : ι → ℝ) : Opens (EuclideanSpace ℝ ι) :=
  boxDomain a b

/-- Carrier description of `TauCeti.PDE.openBox`. -/
@[simp, grind =]
theorem coe_openBox (a b : ι → ℝ) :
    (openBox a b : Set (EuclideanSpace ℝ ι)) = {x | ∀ i, a i < x i ∧ x i < b i} := by
  ext x; simp [openBox]

/-- Membership characterization for `TauCeti.PDE.openBox`. -/
@[simp, grind =]
theorem mem_openBox_iff (a b : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    x ∈ openBox a b ↔ ∀ i, a i < x i ∧ x i < b i := by
  simp [openBox]

/-- Every open coordinate box $\prod_{i \in \iota} (a_i, b_i)$ is bounded. -/
theorem isBounded_openBox (a b : ι → ℝ) :
    IsBounded (openBox a b : Set (EuclideanSpace ℝ ι)) :=
  isBounded_boxDomain a b

/-- An open coordinate box $\prod_{i \in \iota} (a_i, b_i)$ is nonempty iff $a_i < b_i$ for all
$i \in \iota$. -/
theorem nonempty_openBox_iff (a b : ι → ℝ) :
    (openBox a b : Set (EuclideanSpace ℝ ι)).Nonempty ↔ ∀ i, a i < b i :=
  ⟨fun ⟨x, hx⟩ i ↦ ((mem_openBox_iff a b x).1 hx i).1.trans ((mem_openBox_iff a b x).1 hx i).2,
    fun hab ↦ ⟨WithLp.toLp 2 fun i ↦ (a i + b i) / 2, (mem_openBox_iff a b _).2 fun i ↦ by
      change a i < (a i + b i) / 2 ∧ (a i + b i) / 2 < b i; constructor <;> linarith [hab i]⟩⟩

/-- Every point on the frontier of $\prod_{i \in \iota} (a_i, b_i)$ satisfies $x_i = a_i$ or
$x_i = b_i$ for some coordinate $i$. -/
theorem mem_frontier_openBox_exists_eq (a b : ι → ℝ) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ frontier (openBox a b : Set (EuclideanSpace ℝ ι))) :
    ∃ i, x i = a i ∨ x i = b i :=
  exists_eq_endpoint_of_mem_frontier_boxDomain hx

/-- The planar unit square $(0, 1)^2$ in `EuclideanSpace ℝ (Fin 2)`. -/
def unitSquareDomain : Opens (EuclideanSpace ℝ (Fin 2)) :=
  openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1)

/-- Definitional expansion of `TauCeti.PDE.unitSquareDomain`. -/
theorem unitSquareDomain_def :
    unitSquareDomain = openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) := (rfl)

/-- Pointwise evaluation of `TauCeti.PDE.boxSineMode`. -/
@[simp]
theorem boxSineMode_apply (a b : ι → ℝ) (k : ι → ℕ) (x : EuclideanSpace ℝ ι) :
    boxSineMode a b k x = ∏ i : ι, Real.sin ((k i : ℝ) * π * (x i - a i) / (b i - a i)) := by
  rw [boxSineMode_def]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [div_mul_eq_mul_div]

/-- The $L^2$-normalized product Dirichlet sine mode on `openBox a b`:
$\hat{\varphi}_k(x) = \left(\prod_i \sqrt{2/(b_i - a_i)}\right) \varphi_k(x)$. -/
def normalizedBoxSineMode (a b : ι → ℝ) (k : ι → ℕ) (x : EuclideanSpace ℝ ι) : ℝ :=
  (∏ i : ι, Real.sqrt (2 / (b i - a i))) * boxSineMode a b k x

/-- Definitional expansion of `TauCeti.PDE.normalizedBoxSineMode`. -/
theorem normalizedBoxSineMode_def (a b : ι → ℝ) (k : ι → ℕ) :
    normalizedBoxSineMode a b k =
      fun x ↦ (∏ i : ι, Real.sqrt (2 / (b i - a i))) * boxSineMode a b k x := (rfl)

/-- Pointwise evaluation of `TauCeti.PDE.normalizedBoxSineMode`. -/
@[simp]
theorem normalizedBoxSineMode_apply (a b : ι → ℝ) (k : ι → ℕ) (x : EuclideanSpace ℝ ι) :
    normalizedBoxSineMode a b k x =
      (∏ i : ι, Real.sqrt (2 / (b i - a i))) * boxSineMode a b k x := (rfl)

/-- Every normalized product sine mode `TauCeti.PDE.normalizedBoxSineMode` is globally $C^\infty$.
-/
theorem contDiff_normalizedBoxSineMode (a b : ι → ℝ) (k : ι → ℕ) :
    ContDiff ℝ ⊤ (normalizedBoxSineMode a b k) :=
  contDiff_const.mul (contDiff_boxSineMode a b k)

/-- Every product sine mode vanishes on `frontier (openBox a b)` when $a_i < b_i$ for all $i$. -/
theorem boxSineMode_eq_zero_on_frontier {a b : ι → ℝ} (hab : ∀ i, a i < b i) (k : ι → ℕ)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ frontier (openBox a b : Set (EuclideanSpace ℝ ι))) :
    boxSineMode a b k x = 0 :=
  boxSineMode_eq_zero_of_mem_frontier hab k hx

/-- Every normalized product sine mode vanishes on `frontier (openBox a b)` when $a_i < b_i$. -/
theorem normalizedBoxSineMode_eq_zero_on_frontier {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    (k : ι → ℕ) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ frontier (openBox a b : Set (EuclideanSpace ℝ ι))) :
    normalizedBoxSineMode a b k x = 0 := by
  rw [normalizedBoxSineMode_apply, boxSineMode_eq_zero_on_frontier hab k hx, mul_zero]

/-- Exact pointwise Laplacian of `TauCeti.PDE.normalizedBoxSineMode`. -/
theorem laplacian_normalizedBoxSineMode (a b : ι → ℝ) (k : ι → ℕ) (x : EuclideanSpace ℝ ι) :
    Δ (normalizedBoxSineMode a b k) x =
      -(∑ i : ι, ((k i : ℝ) * π / (b i - a i)) ^ 2) * normalizedBoxSineMode a b k x := by
  have hsmul : normalizedBoxSineMode a b k =
      (∏ i : ι, Real.sqrt (2 / (b i - a i))) • boxSineMode a b k := rfl
  rw [hsmul, laplacian_smul _ ((contDiff_boxSineMode a b k).of_le le_top).contDiffAt,
    laplacian_boxSineMode]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

end OpenBoxDefs

/-! ### Fubini integration, $L^2$-orthonormality, and completeness on open boxes -/

section OpenBoxIntegration

variable {ι : Type*} [Fintype ι]

private lemma mp_toLp_symm_openBox (a b : ι → ℝ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (ι → ℝ)).symm
      (volume.restrict (openBox a b : Set (EuclideanSpace ℝ ι)))
      (Measure.pi fun i : ι ↦ volume.restrict (Ioo (a i) (b i))) := by
  have hpre : (MeasurableEquiv.toLp 2 (ι → ℝ)).symm ⁻¹' (univ.pi fun i ↦ Ioo (a i) (b i)) =
      (openBox a b : Set (EuclideanSpace ℝ ι)) := by ext x; simp
  rw [← Measure.restrict_pi_pi, ← volume_pi, ← hpre]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).restrict_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)

private lemma setIntegral_openBox_prod (a b : ι → ℝ) (f : ι → ℝ → ℝ) :
    ∫ x in (openBox a b : Set (EuclideanSpace ℝ ι)), ∏ i : ι, f i (x i) =
      ∏ i : ι, ∫ t in Ioo (a i) (b i), f i t := by
  rw [← integral_fintype_prod_eq_prod (μ := fun i ↦ volume.restrict (Ioo (a i) (b i))) f,
    ← (mp_toLp_symm_openBox a b).integral_comp
      (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurableEmbedding]
  rfl

private lemma setIntegral_Ioo_sin_mul_sin {a b : ℝ} (hab : a < b) {k k' : ℕ}
    (hk : 0 < k) (hk' : 0 < k') :
    ∫ t in Ioo a b,
        Real.sin ((k : ℝ) * π * (t - a) / (b - a)) *
          Real.sin ((k' : ℝ) * π * (t - a) / (b - a)) =
      if k = k' then (b - a) / 2 else 0 := by
  have hba_ne : b - a ≠ 0 := (sub_pos.2 hab).ne'
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  let g : ℝ → ℝ := fun θ ↦ Real.sin ((k : ℝ) * θ) * Real.sin ((k' : ℝ) * θ)
  have hrew : (fun t : ℝ ↦ Real.sin ((k : ℝ) * π * (t - a) / (b - a)) *
      Real.sin ((k' : ℝ) * π * (t - a) / (b - a))) =
      fun t : ℝ ↦ g ((π / (b - a)) * t + (-(π * a / (b - a)))) := by
    ext t; simp only [g]; congr 2 <;> field_simp <;> ring
  rw [hrew, intervalIntegral.integral_comp_mul_add g (div_ne_zero Real.pi_ne_zero hba_ne),
    show π / (b - a) * a + -(π * a / (b - a)) = 0 by field_simp; ring,
    show π / (b - a) * b + -(π * a / (b - a)) = π by field_simp; ring, smul_eq_mul]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk'.ne'
  rw [show ∫ θ in (0 : ℝ)..π, g θ = if m = n then π / 2 else 0 by
    simpa [g, Nat.cast_succ] using TauCeti.integral_sin_succ_mul_sin_succ m n]
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte]; field_simp
  · simp [hmn]

/-- Exact $L^2$ inner product and orthogonality of product sine modes on `TauCeti.PDE.openBox a b`:
$\int_Q \varphi_k(x) \varphi_{k'}(x)\,dx = \delta_{k, k'} \prod_i \frac{b_i - a_i}{2}$. -/
theorem setIntegral_boxSineMode_mul {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    {k k' : ι → ℕ} (hk : ∀ i, 0 < k i) (hk' : ∀ i, 0 < k' i) :
    ∫ x in (openBox a b : Set (EuclideanSpace ℝ ι)),
        boxSineMode a b k x * boxSineMode a b k' x =
      if k = k' then ∏ i : ι, (b i - a i) / 2 else 0 := by
  classical
  have hmul : ∀ x : EuclideanSpace ℝ ι, boxSineMode a b k x * boxSineMode a b k' x =
      ∏ i : ι, (Real.sin ((k i : ℝ) * π * (x i - a i) / (b i - a i)) *
        Real.sin ((k' i : ℝ) * π * (x i - a i) / (b i - a i))) := fun x ↦ by
    rw [boxSineMode_apply, boxSineMode_apply, ← Finset.prod_mul_distrib]
  simp_rw [hmul]
  rw [setIntegral_openBox_prod a b (fun i t ↦
      Real.sin ((k i : ℝ) * π * (t - a i) / (b i - a i)) *
        Real.sin ((k' i : ℝ) * π * (t - a i) / (b i - a i))),
    Finset.prod_congr rfl fun i _ ↦ setIntegral_Ioo_sin_mul_sin (hab i) (hk i) (hk' i)]
  by_cases hkk' : k = k'
  · subst hkk'; rw [ite_eq_left rfl]; exact Finset.prod_congr rfl fun _ _ ↦ ite_eq_left rfl
  · rw [ite_eq_right hkk']
    have ⟨i, hi⟩ : ∃ i, k i ≠ k' i := by by_contra hall; push Not at hall; exact hkk' (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Exact squared $L^2$ norm of `TauCeti.PDE.boxSineMode` on `TauCeti.PDE.openBox a b`:
$\int_Q \varphi_k(x)^2\,dx = \prod_{i \in \iota} \frac{b_i - a_i}{2}$. -/
theorem setIntegral_sq_boxSineMode {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    {k : ι → ℕ} (hk : ∀ i, 0 < k i) :
    ∫ x in (openBox a b : Set (EuclideanSpace ℝ ι)), boxSineMode a b k x ^ 2 =
      ∏ i : ι, (b i - a i) / 2 := by
  simpa [sq] using setIntegral_boxSineMode_mul hab hk hk

/-- Unit $L^2$ normalization of `TauCeti.PDE.normalizedBoxSineMode` on `TauCeti.PDE.openBox a b`:
$\int_Q \hat{\varphi}_k(x)^2\,dx = 1$. -/
theorem setIntegral_sq_normalizedBoxSineMode {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    {k : ι → ℕ} (hk : ∀ i, 0 < k i) :
    ∫ x in (openBox a b : Set (EuclideanSpace ℝ ι)), normalizedBoxSineMode a b k x ^ 2 = 1 := by
  have hsq : ∀ x : EuclideanSpace ℝ ι, normalizedBoxSineMode a b k x ^ 2 =
      (∏ i : ι, (2 / (b i - a i))) * boxSineMode a b k x ^ 2 := fun x ↦ by
    rw [normalizedBoxSineMode_apply, mul_pow, ← Finset.prod_pow]
    exact congrArg (· * _) (Finset.prod_congr rfl fun i _ ↦
      Real.sq_sqrt (div_nonneg zero_le_two (sub_pos.2 (hab i)).le))
  simp_rw [hsq, integral_const_mul, setIntegral_sq_boxSineMode hab hk, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hba : b i - a i ≠ 0 := (sub_pos.2 (hab i)).ne'; field_simp

/-- Pairwise $L^2$-orthogonality of distinct normalized product sine modes on
`TauCeti.PDE.openBox a b`. -/
theorem setIntegral_normalizedBoxSineMode_mul_eq_zero {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    {k k' : ι → ℕ} (hk : ∀ i, 0 < k i) (hk' : ∀ i, 0 < k' i) (hne : k ≠ k') :
    ∫ x in (openBox a b : Set (EuclideanSpace ℝ ι)),
        normalizedBoxSineMode a b k x * normalizedBoxSineMode a b k' x = 0 := by
  have hmul : ∀ x : EuclideanSpace ℝ ι,
      normalizedBoxSineMode a b k x * normalizedBoxSineMode a b k' x =
        (∏ i : ι, Real.sqrt (2 / (b i - a i))) ^ 2 *
          (boxSineMode a b k x * boxSineMode a b k' x) := fun x ↦ by
    simp only [normalizedBoxSineMode_apply]; ring
  simp_rw [hmul, integral_const_mul, setIntegral_boxSineMode_mul hab hk hk', ite_eq_right hne,
    mul_zero]

private def sineHilbertBasis1D {a b : ℝ} (hab : a < b) :
    {B : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo a b))) //
      ∀ m, ⇑(B m) =ᵐ[volume.restrict (Ioo a b)] fun t ↦ Real.sqrt (2 / (b - a)) *
        Real.sin (((m + 1 : ℕ) : ℝ) * π * (t - a) / (b - a))} := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  let fn : ℕ → ℝ → ℝ := fun m t ↦ Real.sqrt (2 / (b - a)) *
    Real.sin (((m + 1 : ℕ) : ℝ) * π * (t - a) / (b - a))
  have hm : ∀ m, MemLp (fn m) 2 (volume.restrict (Ioo a b)) := fun m ↦
    MemLp.of_bound (by fun_prop) |Real.sqrt (2 / (b - a))| (Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot (v := fun m ↦ (hm m).toLp (fn m)) ?_ ?_, fun m ↦ by
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]; exact (hm m).coeFn_toLp⟩
  · rw [orthonormal_iff_ite]; intro m n; rw [L2.inner_def]
    have hba : 0 < b - a := sub_pos.2 hab
    have hcongr : ∫ t in Ioo a b, inner ℝ ((hm m).toLp (fn m) t) ((hm n).toLp (fn n) t) =
        (2 / (b - a)) * ∫ t in Ioo a b,
          Real.sin (((m + 1 : ℕ) : ℝ) * π * (t - a) / (b - a)) *
            Real.sin (((n + 1 : ℕ) : ℝ) * π * (t - a) / (b - a)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [(hm m).coeFn_toLp, (hm n).coeFn_toLp] with t h1 h2
      rw [RCLike.inner_apply, conj_trivial, h1, h2]; dsimp only [fn]
      linear_combination (Real.sin (((m + 1 : ℕ) : ℝ) * π * (t - a) / (b - a)) *
        Real.sin (((n + 1 : ℕ) : ℝ) * π * (t - a) / (b - a))) *
        Real.mul_self_sqrt (div_nonneg zero_le_two hba.le)
    rw [hcongr, setIntegral_Ioo_sin_mul_sin hab (Nat.succ_pos m) (Nat.succ_pos n)]
    by_cases hmn : m = n
    · subst hmn; simp only [↓reduceIte]; field_simp [hba.ne']
    · simp [hmn]
  · rw [Submodule.eq_bot_iff]; intro f hf
    have hf_oc : MemLp f 2 (volume.restrict (Ioc a b)) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact Lp.memLp f
    have : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp⟩
    have h0 := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero
        (hf_oc.integrable one_le_two) fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hin := (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨m, rfl⟩)
      rw [L2.inner_def] at hin
      have hmul0 : Real.sqrt (2 / (b - a)) * ∫ t in Ioo a b,
          f t * Real.sin (((m + 1 : ℕ) : ℝ) * π * (t - a) / (b - a)) = 0 := by
        rw [← integral_const_mul]
        refine (integral_congr_ae ((hm m).coeFn_toLp.mono fun t ht ↦ ?_)).trans hin
        rw [RCLike.inner_apply, conj_trivial, ht]; dsimp only [fn]; ring
      rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
      exact (mul_eq_zero.1 hmul0).resolve_left
        (Real.sqrt_pos.2 (div_pos two_pos (sub_pos.2 hab))).ne'
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h0
    exact Lp.ext (h0.trans (Lp.coeFn_zero ℝ 2 _).symm)

private def sineHilbertBasisFin :
    ∀ {n : ℕ} {a b : Fin n → ℝ}, (∀ m, a m < b m) →
      {B : HilbertBasis (Fin n → ℕ) ℝ
          (Lp ℝ 2 (Measure.pi fun m : Fin n ↦ volume.restrict (Ioo (a m) (b m)))) //
        ∀ k, ⇑(B k) =ᵐ[Measure.pi fun m : Fin n ↦ volume.restrict (Ioo (a m) (b m))]
          fun x ↦ ∏ m : Fin n, Real.sqrt (2 / (b m - a m)) *
            Real.sin (((k m + 1 : ℕ) : ℝ) * π * (x m - a m) / (b m - a m))}
  | 0, a, b, _ => by
      let μ := Measure.pi fun m : Fin 0 ↦ volume.restrict (Ioo (a m) (b m))
      have huniv : (univ : Set (Fin 0 → ℝ)) = {0} := by ext x; simp [Subsingleton.elim x 0]
      have hvol : μ {0} = 1 := by
        rw [← huniv, show (univ : Set (Fin 0 → ℝ)) = univ.pi fun _ ↦ univ by simp, Measure.pi_pi]
        simp
      have : IsFiniteMeasure μ := ⟨by rw [huniv, hvol]; exact ENNReal.one_lt_top⟩
      have hm : MemLp (fun _ : Fin 0 → ℝ ↦ (1 : ℝ)) 2 μ := memLp_const 1
      refine ⟨HilbertBasis.mkOfOrthogonalEqBot (v := fun _ : Fin 0 → ℕ ↦ hm.toLp _) ?_ ?_,
        fun _ ↦ by
          rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
          exact hm.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]; simp⟩
      · rw [orthonormal_iff_ite]; intro k k'
        rw [Subsingleton.elim k k', ite_eq_left rfl, L2.inner_def]
        have hint : ∫ x, inner ℝ (hm.toLp _ x) (hm.toLp _ x) ∂μ = ∫ _ : Fin 0 → ℝ, (1 : ℝ) ∂μ :=
          integral_congr_ae (hm.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]; simp)
        rw [hint, ← setIntegral_univ, huniv, integral_singleton]
        simp only [Measure.real, hvol, ENNReal.toReal_one, smul_eq_mul, mul_one]
      · rw [Submodule.eq_bot_iff]; intro f hf
        have hin := (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨Fin.elim0, rfl⟩)
        rw [L2.inner_def] at hin
        have h0 : f 0 = 0 := by
          have hint : ∫ x, f x ∂μ = 0 :=
            (integral_congr_ae (hm.coeFn_toLp.mono fun x hx ↦ by
              rw [RCLike.inner_apply, conj_trivial, hx, mul_one])).trans hin
          rwa [← setIntegral_univ, huniv, integral_singleton, Measure.real, hvol,
            ENNReal.toReal_one, one_smul] at hint
        exact Lp.ext ((Lp.coeFn_zero ℝ 2 μ).mono fun x hx ↦ by
          rw [hx, Subsingleton.elim x 0]; exact h0)
  | n + 1, a, b, hab => by
      let μ₀ := volume.restrict (Ioo (a 0) (b 0))
      let μ' := Measure.pi fun m : Fin n ↦ volume.restrict (Ioo (a m.succ) (b m.succ))
      let μ := Measure.pi fun m : Fin (n + 1) ↦ volume.restrict (Ioo (a m) (b m))
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have hmp : MeasurePreserving e μ (μ₀.prod μ') := measurePreserving_piFinSuccAbove _ 0
      obtain ⟨B₀, hB₀⟩ := sineHilbertBasis1D (hab 0)
      obtain ⟨B', hB'⟩ := sineHilbertBasisFin (a := fun m ↦ a m.succ) (b := fun m ↦ b m.succ)
        (fun m ↦ hab m.succ)
      let U : Lp ℝ 2 (μ₀.prod μ') ≃ₗᵢ[ℝ] Lp ℝ 2 μ :=
        Lp.compMeasurePreservingₗᵢEquiv ℝ hmp hmp.symm (Eventually.of_forall e.apply_symm_apply)
      let v : (Fin (n + 1) → ℕ) → Lp ℝ 2 μ := fun k ↦ U ((B₀.prod B') (k 0, fun m ↦ k m.succ))
      have hv_orth : Orthonormal ℝ v := by
        rw [orthonormal_iff_ite]; intro k k'
        rw [LinearIsometryEquiv.inner_map_map, (orthonormal_iff_ite.1 (B₀.prod B').orthonormal)]
        have hiff : (k 0, fun m : Fin n ↦ k m.succ) = (k' 0, fun m : Fin n ↦ k' m.succ) ↔ k = k' :=
          ⟨fun h ↦ funext fun m ↦ Fin.cases (congrArg Prod.fst h)
            (fun j ↦ congrFun (congrArg Prod.snd h) j) m, fun h ↦ by subst h; rfl⟩
        exact if_congr hiff rfl rfl
      have hv_bot : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro f hf
        apply U.symm.injective; rw [map_zero]
        apply (B₀.prod B').repr.injective; rw [map_zero]; ext p
        rw [lp.coeFn_zero, Pi.zero_apply, (B₀.prod B').repr_apply_apply,
          ← LinearIsometryEquiv.inner_map_map U, LinearIsometryEquiv.apply_symm_apply]
        exact (Submodule.mem_orthogonal _ _).1 hf _
          (Submodule.subset_span ⟨Fin.cases p.1 p.2, by dsimp [v]⟩)
      refine ⟨HilbertBasis.mkOfOrthogonalEqBot hv_orth hv_bot, fun k ↦ ?_⟩
      rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
      have h1 := (Measure.quasiMeasurePreserving_fst (μ := μ₀) (ν := μ')).tendsto_ae.eventually
        (hB₀ (k 0))
      have h2 := (Measure.quasiMeasurePreserving_snd (μ := μ₀) (ν := μ')).tendsto_ae.eventually
        (hB' (fun m ↦ k m.succ))
      have hprod := (HilbertBasis.coeFn_prod B₀ B' (k 0, fun m ↦ k m.succ)).trans (by
        filter_upwards [h1, h2] with p hp1 hp2; exact congrArg₂ (· * ·) hp1 hp2)
      filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ hmp hmp.symm
          (Eventually.of_forall e.apply_symm_apply) ((B₀.prod B') (k 0, fun m ↦ k m.succ)),
        hmp.quasiMeasurePreserving.ae_eq_comp hprod] with x hx1 hx2
      change (U ((B₀.prod B') (k 0, fun m ↦ k m.succ))) x = _
      rw [hx1, hx2, Function.comp_apply, Fin.prod_univ_succ]; rfl

private lemma eq_zero_lp_openBox_of_forall_setIntegral_mul_boxSineMode
    {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    (g : Lp ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ ι))))
    (horth : ∀ k : ι → ℕ, (∀ i, 0 < k i) →
      ∫ x in (openBox a b : Set (EuclideanSpace ℝ ι)), g x * boxSineMode a b k x = 0) :
    g = 0 := by
  let σ := Fintype.equivFin ι
  let Φ : EuclideanSpace ℝ ι ≃ᵐ (Fin (Fintype.card ι) → ℝ) :=
    (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ ℝ) σ)
  have hmp_congr : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ ℝ) σ)
      (Measure.pi fun i : ι ↦ volume.restrict (Ioo (a i) (b i)))
      (Measure.pi fun m : Fin (Fintype.card ι) ↦
        volume.restrict (Ioo (a (σ.symm m)) (b (σ.symm m)))) := by
    have h := measurePreserving_piCongrLeft
      (μ := fun m : Fin (Fintype.card ι) ↦ volume.restrict (Ioo (a (σ.symm m)) (b (σ.symm m)))) σ
    simpa only [Equiv.symm_apply_apply] using h
  have hmp : MeasurePreserving Φ (volume.restrict (openBox a b : Set (EuclideanSpace ℝ ι)))
      (Measure.pi fun m : Fin (Fintype.card ι) ↦
        volume.restrict (Ioo (a (σ.symm m)) (b (σ.symm m)))) :=
    hmp_congr.comp (mp_toLp_symm_openBox a b)
  let G := Lp.compMeasurePreserving Φ.symm hmp.symm g
  obtain ⟨B, hB⟩ := sineHilbertBasisFin (a := fun m ↦ a (σ.symm m)) (b := fun m ↦ b (σ.symm m))
    (fun m ↦ hab (σ.symm m))
  have hG0 : G = 0 := by
    apply B.repr.injective; rw [map_zero]; ext k
    rw [lp.coeFn_zero, Pi.zero_apply, B.repr_apply_apply, L2.inner_def]
    have hscale : ∫ y, inner ℝ (B k y) (G y)
          ∂(Measure.pi fun m ↦ volume.restrict (Ioo (a (σ.symm m)) (b (σ.symm m)))) =
        (∏ m, Real.sqrt (2 / (b (σ.symm m) - a (σ.symm m)))) *
          ∫ y, g (Φ.symm y) * ∏ m, Real.sin (((k m + 1 : ℕ) : ℝ) * π *
            (y m - a (σ.symm m)) / (b (σ.symm m) - a (σ.symm m)))
          ∂(Measure.pi fun m ↦ volume.restrict (Ioo (a (σ.symm m)) (b (σ.symm m)))) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hB k, Lp.coeFn_compMeasurePreserving g hmp.symm] with y hy hg
      rw [RCLike.inner_apply, conj_trivial, hy, hg, Function.comp_apply, Finset.prod_mul_distrib]
      ring
    rw [hscale, ← hmp.integral_comp Φ.measurableEmbedding _,
      show ∫ x in (openBox a b : Set (EuclideanSpace ℝ ι)),
          g (Φ.symm (Φ x)) * ∏ m, Real.sin (((k m + 1 : ℕ) : ℝ) * π *
            (Φ x m - a (σ.symm m)) / (b (σ.symm m) - a (σ.symm m))) = 0 by
        rw [← horth (fun i ↦ k (σ i) + 1) (fun i ↦ Nat.succ_pos _)]
        refine setIntegral_congr_fun (openBox a b).isOpen.measurableSet fun x _ ↦ ?_
        simp only [Φ.symm_apply_apply, boxSineMode_apply]
        refine congrArg (g x * ·) ((σ.prod_comp _).symm.trans (Finset.prod_congr rfl fun i _ ↦ ?_))
        have hΦ : Φ x (σ i) = x i := by
          change MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ ℝ) σ x.ofLp (σ i) = x i
          simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
        simp [hΦ], mul_zero]
  have hg_back : Lp.compMeasurePreserving Φ hmp G = g := by
    dsimp only [G]; rw [← Lp.compMeasurePreserving_comp_apply g hmp.symm hmp]
    simp only [show Φ.symm ∘ Φ = id from funext Φ.symm_apply_apply,
      Lp.compMeasurePreserving_id_apply]
  exact hg_back ▸ by rw [hG0, map_zero]

end OpenBoxIntegration

/-! ### Exact Dirichlet spectrum and first eigenvalue on open boxes -/

section OpenBoxSpectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isDirichletEigenvalue_of_contDiff_ne_zero {Ω : Opens (EuclideanSpace ℝ ι)}
    {w : EuclideanSpace ℝ ι → ℝ} {kappa : ℝ}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ ι))) (hw : ContDiff ℝ ⊤ w)
    (hw0 : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ ι)), w x = 0)
    (hΔ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ ι)), Δ w x = -kappa * w x)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ ι))) (hwx₀ : w x₀ ≠ 0) :
    IsDirichletEigenvalue volume Ω (fun _ ↦ 1) 0 0 kappa := by
  obtain ⟨u, hu, heq⟩ := exists_value_ae_eq_and_energyFormH1_eq_of_laplacian_eq (mu := volume)
    hb (hw.of_le le_top).contDiffOn hw.continuous.continuousOn hw0 hΔ
  refine (isDirichletEigenvalue_iff _).2 ⟨u, fun h0 ↦ hwx₀ ?_, heq⟩
  have hval : W1p.value (u : W1p volume Ω 2) = 0 := by rw [← W1p0.valueL_apply, h0, map_zero]
  have hae : w =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ ι))] (0 : EuclideanSpace ℝ ι → ℝ) := by
    filter_upwards [hu, Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))]
      with x h1 h2
    rw [← h1, hval, h2]
  exact Measure.eqOn_open_of_ae_eq (μ := volume) hae Ω.isOpen hw.continuous.continuousOn
    continuousOn_const hx₀

/-- Every $\sum_i (k_i \pi / (b_i - a_i))^2$ with $k_i \ge 1$ is a Dirichlet eigenvalue of
$-\Delta$ on `TauCeti.PDE.openBox a b`. -/
theorem isDirichletEigenvalue_laplacian_openBox {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    {k : ι → ℕ} (hk : ∀ i, 0 < k i) :
    IsDirichletEigenvalue volume (openBox a b) (fun _ ↦ 1) 0 0
      (∑ i : ι, ((k i : ℝ) * π / (b i - a i)) ^ 2) :=
  isDirichletEigenvalue_laplacian_boxDomain hab hk

/-- **Exact Dirichlet spectrum of $-\Delta$ on an open coordinate box.** The Dirichlet eigenvalues
of $-\Delta$ on $\prod_{i \in \iota} (a_i, b_i)$ are precisely
$\sum_{i \in \iota} (k_i \pi / (b_i - a_i))^2$ with $k_i \ge 1$ for all $i \in \iota$. -/
theorem isDirichletEigenvalue_laplacian_openBox_iff {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    {kappa : ℝ} :
    IsDirichletEigenvalue volume (openBox a b) (fun _ ↦ 1) 0 0 kappa ↔
      ∃ k : ι → ℕ, (∀ i, 0 < k i) ∧ kappa = ∑ i : ι, ((k i : ℝ) * π / (b i - a i)) ^ 2 := by
  refine ⟨fun hkappa ↦ ?_, fun ⟨k, hk, hkappa⟩ ↦
    hkappa ▸ isDirichletEigenvalue_laplacian_openBox hab hk⟩
  by_contra hne; push Not at hne
  obtain ⟨u, hu0, hu⟩ := (isDirichletEigenvalue_iff_setIntegral kappa).1 hkappa
  refine hu0 (Subtype.ext (W1p.ext_value ?_))
  rw [show W1p.value ((0 : W1p0 volume (openBox a b) 2) : W1p volume (openBox a b) 2) = 0 by
    rw [← W1p0.valueL_apply, map_zero]]
  refine eq_zero_lp_openBox_of_forall_setIntegral_mul_boxSineMode hab _ fun k hk ↦ ?_
  obtain ⟨s, hs, hseq⟩ :=
    exists_value_ae_eq_boxSineMode_and_energyFormH1_eq (mu := volume) hab k
  have hsymm := energyFormH1_comm_of_isSymm_ae (mu := volume) (Omega := openBox a b)
    (c := 0) (ae_of_all _ fun _ ↦ Matrix.isSymm_one) (u : W1p volume (openBox a b) 2)
    (s : W1p volume (boxDomain a b) 2)
  have key := (hu s).symm.trans (hsymm.trans (hseq u))
  rw [real_inner_comm, W1p.inner_value_eq_setIntegral] at key
  have hsub := sub_eq_zero.2 key
  dsimp only [openBox] at hsub
  rw [← sub_mul, mul_eq_zero] at hsub
  exact (integral_congr_ae (hs.mono fun x hx ↦ by rw [hx]; rfl)).trans
    (hsub.resolve_left (sub_ne_zero.2 (hne k hk)))

/-- The least Dirichlet eigenvalue of $-\Delta$ on $\prod_{i \in \iota} (a_i, b_i)$ is
$\sum_{i \in \iota} (\pi / (b_i - a_i))^2$. -/
theorem isLeast_isDirichletEigenvalue_laplacian_openBox {a b : ι → ℝ} (hab : ∀ i, a i < b i) :
    IsLeast {kappa | IsDirichletEigenvalue volume (openBox a b) (fun _ ↦ 1) 0 0 kappa}
      (∑ i : ι, (π / (b i - a i)) ^ 2) := by
  refine ⟨?_, fun kappa hkappa ↦ ?_⟩
  · simpa using isDirichletEigenvalue_laplacian_openBox hab (k := fun _ ↦ 1) (fun _ ↦ one_pos)
  · obtain ⟨k, hk, rfl⟩ := (isDirichletEigenvalue_laplacian_openBox_iff hab).1 hkappa
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hba : 0 < b i - a i := sub_pos.2 (hab i)
    gcongr; exact le_mul_of_one_le_left Real.pi_pos.le (Nat.one_le_cast.2 (hk i))

/-- **First Dirichlet eigenvalue of $-\Delta$ on an open coordinate box.** For any boundedness
and coercivity witnesses on $\prod_{i \in \iota} (a_i, b_i)$,
$\lambda_1(\prod_i (a_i, b_i)) = \sum_i (\pi / (b_i - a_i))^2$. -/
theorem firstDirichletEigenvalue_laplacian_openBox {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    (hcoeff : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix ι ι ℝ)) x)
        ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x)
        ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤
        (volume.restrict (openBox a b : Set (EuclideanSpace ℝ ι))))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) :
    firstDirichletEigenvalue hcoeff hcoercive = ∑ i : ι, (π / (b i - a i)) ^ 2 :=
  le_antisymm
    (firstDirichletEigenvalue_le hcoeff hcoercive
      (isLeast_isDirichletEigenvalue_laplacian_openBox hab).1)
    ((isLeast_isDirichletEigenvalue_laplacian_openBox hab).2
      (isDirichletEigenvalue_first hcoeff hcoercive (isBounded_openBox a b)
        (fun _ _ ↦ energyFormH1_comm_of_isSymm_ae (ae_of_all _ fun _ ↦ Matrix.isSymm_one) _ _)
        ((nonempty_openBox_iff a b).2 hab)))

/-- Every $(m^2 + n^2)\pi^2$ with $m, n \ge 1$ is a Dirichlet eigenvalue of $-\Delta$ on
`TauCeti.PDE.unitSquareDomain`. -/
theorem isDirichletEigenvalue_laplacian_unitSquare {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    IsDirichletEigenvalue volume unitSquareDomain (fun _ ↦ 1) 0 0
      (((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * π ^ 2) := by
  have h := isDirichletEigenvalue_laplacian_openBox (a := fun _ : Fin 2 ↦ (0 : ℝ))
    (b := fun _ ↦ 1) (fun _ ↦ zero_lt_one) (k := ![m, n])
    (fun i ↦ by fin_cases i <;> assumption)
  have heq : ∑ i : Fin 2, ((![m, n] i : ℝ) * π / (1 - 0)) ^ 2 =
      ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * π ^ 2 := by
    rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, div_one]
    ring
  rwa [unitSquareDomain_def, ← heq]

end OpenBoxSpectrum

/-! ### Nonconvex planar L-shaped domain $(0, 2)^2 \setminus [1, 2]^2$ -/

section LShapedDomain

/-- The classical nonconvex planar L-shaped domain $(0, 2)^2 \setminus [1, 2]^2$ in
`EuclideanSpace ℝ (Fin 2)`. -/
def lShapedDomain : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | 0 < x 0 ∧ x 0 < 2 ∧ 0 < x 1 ∧ x 1 < 2 ∧ ¬(1 ≤ x 0 ∧ 1 ≤ x 1)}, by
    have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := PiLp.continuous_apply 2 _ 0
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := PiLp.continuous_apply 2 _ 1
    have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 2) |
        (0 < x 0 ∧ x 0 < 2) ∧ (0 < x 1 ∧ x 1 < 2) ∧ ¬(1 ≤ x 0 ∧ 1 ≤ x 1)} :=
      ((isOpen_lt continuous_const hc0).inter (isOpen_lt hc0 continuous_const)).inter
        (((isOpen_lt continuous_const hc1).inter (isOpen_lt hc1 continuous_const)).inter
          ((isClosed_le continuous_const hc0).inter
            (isClosed_le continuous_const hc1)).isOpen_compl)
    convert hopen using 1; ext x; simp [and_assoc]⟩

/-- Carrier description of `TauCeti.PDE.lShapedDomain`. -/
@[simp, grind =]
theorem coe_lShapedDomain :
    (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2))) =
      {x | 0 < x 0 ∧ x 0 < 2 ∧ 0 < x 1 ∧ x 1 < 2 ∧ ¬(1 ≤ x 0 ∧ 1 ≤ x 1)} := (rfl)

/-- Membership characterization for `TauCeti.PDE.lShapedDomain`. -/
@[simp, grind =]
theorem mem_lShapedDomain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ lShapedDomain ↔ 0 < x 0 ∧ x 0 < 2 ∧ 0 < x 1 ∧ x 1 < 2 ∧ ¬(1 ≤ x 0 ∧ 1 ≤ x 1) := Iff.rfl

private lemma lShapedDomain_le_twoSquare :
    lShapedDomain ≤ openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 2) := fun x hx ↦
  (mem_openBox_iff _ _ x).2 fun i ↦ by
    fin_cases i
    · exact ⟨hx.1, hx.2.1⟩
    · exact ⟨hx.2.2.1, hx.2.2.2.1⟩

private lemma bottomSlab_le_lShapedDomain :
    openBox ![0, 0] ![2, 1] ≤ lShapedDomain := fun x hx ↦ by
  rw [mem_openBox_iff] at hx
  have h0 := hx 0; have h1 := hx 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact ⟨h0.1, h0.2, h1.1, by linarith, fun h ↦ by linarith [h.2]⟩

/-- The L-shaped domain $(0, 2)^2 \setminus [1, 2]^2$ is bounded. -/
theorem isBounded_lShapedDomain :
    IsBounded (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2))) :=
  (isBounded_openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 2)).subset lShapedDomain_le_twoSquare

/-- The L-shaped domain $(0, 2)^2 \setminus [1, 2]^2$ is nonempty. -/
theorem nonempty_lShapedDomain :
    (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨WithLp.toLp 2 ![1 / 2, 1 / 2], by
    change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 2 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 2 ∧
      ¬((1 : ℝ) ≤ 1 / 2 ∧ (1 : ℝ) ≤ 1 / 2)
    norm_num⟩

private lemma disjoint_lShaped_squares :
    Disjoint (openBox ![0, 0] ![1, 1] : Set (EuclideanSpace ℝ (Fin 2)))
      (openBox ![1, 0] ![2, 1] : Set (EuclideanSpace ℝ (Fin 2))) ∧
    Disjoint ((openBox ![0, 0] ![1, 1] : Set (EuclideanSpace ℝ (Fin 2))) ∪
      (openBox ![1, 0] ![2, 1] : Set (EuclideanSpace ℝ (Fin 2))))
      (openBox ![0, 1] ![1, 2] : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨Set.disjoint_left.2 fun _ hx1 hx2 ↦ ?_, Set.disjoint_left.2 fun _ hx12 hx3 ↦ ?_⟩
  · have h1 := ((mem_openBox_iff _ _ _).1 hx1 0).2
    have h2 := ((mem_openBox_iff _ _ _).1 hx2 0).1
    simp only [Matrix.cons_val_zero] at h1 h2; linarith
  · have h3 := ((mem_openBox_iff _ _ _).1 hx3 1).1; simp only [Matrix.cons_val_one] at h3
    rcases hx12 with hx1 | hx2
    · have h1 := ((mem_openBox_iff _ _ _).1 hx1 1).2
      simp only [Matrix.cons_val_one] at h1; linarith
    · have h2 := ((mem_openBox_iff _ _ _).1 hx2 1).2
      simp only [Matrix.cons_val_one] at h2; linarith

private lemma lShapedDomain_ae_eq_union_three_squares :
    (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[volume]
      ((openBox ![0, 0] ![1, 1] : Set (EuclideanSpace ℝ (Fin 2))) ∪
        (openBox ![1, 0] ![2, 1] : Set (EuclideanSpace ℝ (Fin 2))) ∪
        (openBox ![0, 1] ![1, 2] : Set (EuclideanSpace ℝ (Fin 2)))) := by
  let Q₁ : Set (EuclideanSpace ℝ (Fin 2)) := openBox ![0, 0] ![1, 1]
  let Q₂ : Set (EuclideanSpace ℝ (Fin 2)) := openBox ![1, 0] ![2, 1]
  let Q₃ : Set (EuclideanSpace ℝ (Fin 2)) := openBox ![0, 1] ![1, 2]
  have hsub : Q₁ ∪ Q₂ ∪ Q₃ ⊆ (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro x ((hx | hx) | hx)
    · have h0 := (mem_openBox_iff _ _ x).1 hx 0; have h1 := (mem_openBox_iff _ _ x).1 hx 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      exact ⟨h0.1, by linarith, h1.1, by linarith, fun h ↦ by linarith [h.1]⟩
    · have h0 := (mem_openBox_iff _ _ x).1 hx 0; have h1 := (mem_openBox_iff _ _ x).1 hx 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      exact ⟨by linarith, h0.2, h1.1, by linarith, fun h ↦ by linarith [h.2]⟩
    · have h0 := (mem_openBox_iff _ _ x).1 hx 0; have h1 := (mem_openBox_iff _ _ x).1 hx 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      exact ⟨h0.1, by linarith, by linarith, h1.2, fun h ↦ by linarith [h.1]⟩
  have hdiff : (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2))) \ (Q₁ ∪ Q₂ ∪ Q₃) ⊆
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = 1} ∪ {x : EuclideanSpace ℝ (Fin 2) | x 1 = 1} := by
    rintro x ⟨hxL, hxn⟩; simp only [mem_union, mem_ofPred_eq]; by_contra hne; push Not at hne
    rcases lt_or_gt_of_ne hne.1 with h0 | h0 <;> rcases lt_or_gt_of_ne hne.2 with h1 | h1
    · refine hxn (Or.inl (Or.inl ((mem_openBox_iff _ _ x).2 fun i ↦ ?_))); fin_cases i
      · exact ⟨hxL.1, h0⟩
      · exact ⟨hxL.2.2.1, h1⟩
    · refine hxn (Or.inr ((mem_openBox_iff _ _ x).2 fun i ↦ ?_)); fin_cases i
      · exact ⟨hxL.1, h0⟩
      · exact ⟨h1, hxL.2.2.2.1⟩
    · refine hxn (Or.inl (Or.inr ((mem_openBox_iff _ _ x).2 fun i ↦ ?_))); fin_cases i
      · exact ⟨h0, hxL.2.1⟩
      · exact ⟨hxL.2.2.1, h1⟩
    · exact hxL.2.2.2.2 ⟨h0.le, h1.le⟩
  have hnull : ∀ j : Fin 2, volume {x : EuclideanSpace ℝ (Fin 2) | x j = 1} = 0 := fun j ↦ by
    let Φ : EuclideanSpace ℝ (Fin 2) ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) j
    have hmpe : MeasurePreserving e volume
        ((volume : Measure ℝ).prod (volume : Measure (Fin 1 → ℝ))) := by
      rw [← Measure.volume_eq_prod]
      exact volume_preserving_piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) j
    have hpre : {x : EuclideanSpace ℝ (Fin 2) | x j = 1} =
        Φ ⁻¹' (e ⁻¹' ({(1 : ℝ)} ×ˢ univ)) := by ext x; simp [Φ, e]
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
    rw [hpre, hmp.measure_preimage
        (((measurableSet_singleton _).prod MeasurableSet.univ).preimage
          e.measurable).nullMeasurableSet,
      hmpe.measure_preimage
        ((measurableSet_singleton _).prod MeasurableSet.univ).nullMeasurableSet,
      Measure.prod_prod, Real.volume_singleton, zero_mul]
  exact ae_eq_set.2 ⟨measure_mono_null hdiff (measure_union_null (hnull 0) (hnull 1)),
    by rw [sdiff_eq_empty.2 hsub, measure_empty]⟩

/-- The Lebesgue area of the L-shaped domain $(0, 2)^2 \setminus [1, 2]^2$ equals $3$. -/
theorem volume_lShapedDomain :
    volume (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2))) = 3 := by
  obtain ⟨hd12, hd12_3⟩ := disjoint_lShaped_squares
  have hvol : ∀ (a b : Fin 2 → ℝ), (∀ i, a i ≤ b i) →
      volume (openBox a b : Set (EuclideanSpace ℝ (Fin 2))) =
        ENNReal.ofReal ((b 0 - a 0) * (b 1 - a 1)) := fun a b hab ↦ by
    have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' (univ.pi fun i ↦ Ioo (a i) (b i)) =
        (openBox a b : Set (EuclideanSpace ℝ (Fin 2))) := by ext x; simp
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
    rw [← hpre, hmp.measure_preimage
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
      volume_pi_pi, Fin.prod_univ_two, Real.volume_Ioo, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (sub_nonneg.2 (hab 0))]
  rw [measure_congr lShapedDomain_ae_eq_union_three_squares,
    measure_union hd12_3 (openBox ![0, 1] ![1, 2]).isOpen.measurableSet,
    measure_union hd12 (openBox ![1, 0] ![2, 1]).isOpen.measurableSet,
    hvol _ _ (fun i ↦ by fin_cases i <;> norm_num),
    hvol _ _ (fun i ↦ by fin_cases i <;> norm_num),
    hvol _ _ (fun i ↦ by fin_cases i <;> norm_num)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

/-- The exact $L^2$-normalized Dirichlet eigenmode
$\psi(x) = \frac{2}{\sqrt{3}} \sin(\pi x_0) \sin(\pi x_1)$ of $-\Delta$ on
`TauCeti.PDE.lShapedDomain` with eigenvalue $2\pi^2$. -/
def lShapedModeThree (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 / Real.sqrt 3) * Real.sin (π * x 0) * Real.sin (π * x 1)

/-- Definitional expansion of `TauCeti.PDE.lShapedModeThree`. -/
theorem lShapedModeThree_def :
    lShapedModeThree =
      fun x ↦ (2 / Real.sqrt 3) * Real.sin (π * x 0) * Real.sin (π * x 1) := (rfl)

/-- Pointwise evaluation of `TauCeti.PDE.lShapedModeThree`. -/
@[simp]
theorem lShapedModeThree_apply (x : EuclideanSpace ℝ (Fin 2)) :
    lShapedModeThree x = (2 / Real.sqrt 3) * Real.sin (π * x 0) * Real.sin (π * x 1) := (rfl)

private lemma lShapedModeThree_eq_smul_boxSineMode :
    lShapedModeThree =
      (2 / Real.sqrt 3) • boxSineMode (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1) := by
  ext x; simp [lShapedModeThree_apply, boxSineMode_apply, Fin.prod_univ_two, mul_assoc]

/-- `TauCeti.PDE.lShapedModeThree` is globally $C^\infty$. -/
theorem contDiff_lShapedModeThree : ContDiff ℝ ⊤ lShapedModeThree := by
  rw [lShapedModeThree_eq_smul_boxSineMode]; exact contDiff_const.smul (contDiff_boxSineMode _ _ _)

/-- `TauCeti.PDE.lShapedModeThree` vanishes on `frontier lShapedDomain`. -/
theorem lShapedModeThree_eq_zero_on_frontier {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2)))) :
    lShapedModeThree x = 0 := by
  have hcl : closure (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {z | 0 ≤ z 0 ∧ z 0 ≤ 2 ∧ 0 ≤ z 1 ∧ z 1 ≤ 2 ∧ ¬(1 < z 0 ∧ 1 < z 1)} := by
    refine closure_minimal (fun z hz ↦ ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.1.le,
      fun h ↦ hz.2.2.2.2 ⟨h.1.le, h.2.le⟩⟩) ?_
    have hc0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) := PiLp.continuous_apply 2 _ 0
    have hc1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) := PiLp.continuous_apply 2 _ 1
    have hclosed : IsClosed {z : EuclideanSpace ℝ (Fin 2) |
        (0 ≤ z 0 ∧ z 0 ≤ 2) ∧ (0 ≤ z 1 ∧ z 1 ≤ 2) ∧ ¬(1 < z 0 ∧ 1 < z 1)} :=
      ((isClosed_le continuous_const hc0).inter (isClosed_le hc0 continuous_const)).inter
        (((isClosed_le continuous_const hc1).inter (isClosed_le hc1 continuous_const)).inter
          ((isOpen_lt continuous_const hc0).inter (isOpen_lt continuous_const hc1)).isClosed_compl)
    convert hclosed using 1; ext z; simp [and_assoc]
  rw [lShapedDomain.isOpen.frontier_eq] at hx; have hle := hcl hx.1
  have hsin : ∀ t : ℝ, t = 0 ∨ t = 1 ∨ t = 2 → Real.sin (π * t) = 0 := by
    rintro t (rfl | rfl | rfl)
    · simp
    · simp
    · simpa [mul_comm] using Real.sin_nat_mul_pi 2
  have hcase : (x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2) ∨ (x 1 = 0 ∨ x 1 = 1 ∨ x 1 = 2) := by
    by_cases h00 : x 0 = 0; · exact Or.inl (Or.inl h00)
    by_cases h02 : x 0 = 2; · exact Or.inl (Or.inr (Or.inr h02))
    by_cases h10 : x 1 = 0; · exact Or.inr (Or.inl h10)
    by_cases h12 : x 1 = 2; · exact Or.inr (Or.inr (Or.inr h12))
    have hge : 1 ≤ x 0 ∧ 1 ≤ x 1 := by
      by_contra h
      exact hx.2 ⟨lt_of_le_of_ne hle.1 (Ne.symm h00), lt_of_le_of_ne hle.2.1 h02,
        lt_of_le_of_ne hle.2.2.1 (Ne.symm h10), lt_of_le_of_ne hle.2.2.2.1 h12, h⟩
    by_cases h01 : x 0 = 1
    · exact Or.inl (Or.inr (Or.inl h01))
    · exact Or.inr (Or.inr (Or.inl (le_antisymm (by
        by_contra h1g1; exact hle.2.2.2.2 ⟨lt_of_le_of_ne hge.1 (Ne.symm h01), not_le.1 h1g1⟩)
        hge.2)))
  rcases hcase with h0 | h1
  · rw [lShapedModeThree_apply, hsin _ h0, mul_zero, zero_mul]
  · rw [lShapedModeThree_apply, hsin _ h1, mul_zero]

/-- Exact pointwise Laplacian of `TauCeti.PDE.lShapedModeThree`:
$\Delta \psi(x) = -2\pi^2 \psi(x)$. -/
theorem laplacian_lShapedModeThree (x : EuclideanSpace ℝ (Fin 2)) :
    Δ lShapedModeThree x = -(2 * π ^ 2) * lShapedModeThree x := by
  rw [lShapedModeThree_eq_smul_boxSineMode,
    laplacian_smul _ ((contDiff_boxSineMode _ _ _).of_le le_top).contDiffAt,
    laplacian_boxSineMode]
  simp only [Fin.sum_univ_two, Nat.cast_one, one_mul, sub_zero, div_one, Pi.smul_apply, smul_eq_mul]
  ring

/-- Unit $L^2$ normalization of `TauCeti.PDE.lShapedModeThree` on `TauCeti.PDE.lShapedDomain`:
$\int_L \psi(x)^2\,dx = 1$. -/
theorem setIntegral_sq_lShapedModeThree :
    ∫ x in (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2))), lShapedModeThree x ^ 2 = 1 := by
  obtain ⟨hd12, hd12_3⟩ := disjoint_lShaped_squares
  have hint_on : ∀ {a b : Fin 2 → ℝ},
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ lShapedModeThree x ^ 2)
        (openBox a b : Set (EuclideanSpace ℝ (Fin 2))) volume := fun {a b} ↦
    ((contDiff_lShapedModeThree.continuous.pow 2).continuousOn.integrableOn_compact
      (isBounded_openBox a b).isCompact_closure).mono_set subset_closure
  have hunit : ∀ (a b : Fin 2 → ℝ), (∀ i, b i = a i + 1) → (∀ i, a i = 0 ∨ a i = 1) →
      ∫ x in (openBox a b : Set (EuclideanSpace ℝ (Fin 2))),
        (Real.sin (π * x 0) * Real.sin (π * x 1)) ^ 2 = 1 / 4 := fun a b hlen ha ↦ by
    have hsq_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
        (Real.sin (π * x 0) * Real.sin (π * x 1)) ^ 2 = boxSineMode a b (fun _ ↦ 1) x ^ 2 :=
      fun x ↦ by
        rw [boxSineMode_apply, Fin.prod_univ_two, mul_pow, mul_pow]
        have hfac : ∀ i : Fin 2,
            Real.sin ((1 : ℕ) * π * (x i - a i) / (b i - a i)) ^ 2 = Real.sin (π * x i) ^ 2 :=
          fun i ↦ by
            rw [show b i - a i = 1 by linarith [hlen i], Nat.cast_one, one_mul, div_one]
            rcases ha i with hi | hi
            · simp [hi]
            · rw [hi, mul_sub, mul_one, Real.sin_sub_pi, neg_sq]
        rw [hfac 0, hfac 1]
    simp_rw [hsq_eq]
    rw [setIntegral_sq_boxSineMode (fun i ↦ by linarith [hlen i]) (fun _ ↦ one_pos),
      Fin.prod_univ_two, show b 0 - a 0 = 1 by linarith [hlen 0],
      show b 1 - a 1 = 1 by linarith [hlen 1]]; norm_num
  have hmode_sq : ∀ x : EuclideanSpace ℝ (Fin 2),
      lShapedModeThree x ^ 2 = (4 / 3 : ℝ) * (Real.sin (π * x 0) * Real.sin (π * x 1)) ^ 2 :=
    fun x ↦ by
      rw [lShapedModeThree_apply, mul_assoc, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [setIntegral_congr_set lShapedDomain_ae_eq_union_three_squares,
    setIntegral_union hd12_3 (openBox ![0, 1] ![1, 2]).isOpen.measurableSet
      (hint_on.union hint_on) hint_on,
    setIntegral_union hd12 (openBox ![1, 0] ![2, 1]).isOpen.measurableSet hint_on hint_on]
  simp_rw [hmode_sq, integral_const_mul]
  rw [hunit ![0, 0] ![1, 1] (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> simp),
    hunit ![1, 0] ![2, 1] (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> simp),
    hunit ![0, 1] ![1, 2] (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> simp)]
  norm_num

/-- **$2\pi^2$ is an exact Dirichlet eigenvalue of $-\Delta$ on `TauCeti.PDE.lShapedDomain`**,
realized by the smooth eigenfunction `TauCeti.PDE.lShapedModeThree`. -/
theorem isDirichletEigenvalue_laplacian_lShapedDomain_two_pi_sq :
    IsDirichletEigenvalue volume lShapedDomain (fun _ ↦ 1) 0 0 (2 * π ^ 2) :=
  isDirichletEigenvalue_of_contDiff_ne_zero isBounded_lShapedDomain contDiff_lShapedModeThree
    (fun _ hx ↦ lShapedModeThree_eq_zero_on_frontier hx) (fun x _ ↦ laplacian_lShapedModeThree x)
    (x₀ := WithLp.toLp 2 ![1 / 2, 1 / 2]) (by
      change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 2 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 2 ∧
        ¬((1 : ℝ) ≤ 1 / 2 ∧ (1 : ℝ) ≤ 1 / 2); norm_num) (by
      rw [lShapedModeThree_apply]
      change (2 / Real.sqrt 3) * Real.sin (π * (1 / 2 : ℝ)) * Real.sin (π * (1 / 2 : ℝ)) ≠ 0
      rw [show π * (1 / 2 : ℝ) = π / 2 by ring, Real.sin_pi_div_two, mul_one, mul_one]
      exact div_ne_zero two_ne_zero (Real.sqrt_pos.2 (by norm_num)).ne')

/-- **Domain-monotonicity enclosure for the principal Dirichlet eigenvalue of the L-shaped domain.**
Using $(0, 2) \times (0, 1) \subset L \subset (0, 2)^2$, one has
$\pi^2 / 2 \le \lambda_1(L) \le \frac{5}{4} \pi^2 < 2 \pi^2$. -/
theorem firstDirichletEigenvalue_laplacian_lShapedDomain_bounds
    (hcoeff : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x)
        ((0 : EuclideanSpace ℝ (Fin 2) → ℝ) x)) ⊤
        (volume.restrict (lShapedDomain : Set (EuclideanSpace ℝ (Fin 2)))))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) :
    π ^ 2 / 2 ≤ firstDirichletEigenvalue hcoeff hcoercive ∧
      firstDirichletEigenvalue hcoeff hcoercive ≤ (5 / 4 : ℝ) * π ^ 2 ∧
      (5 / 4 : ℝ) * π ^ 2 < 2 * π ^ 2 := by
  have hbig_ab : ∀ i : Fin 2, (0 : ℝ) < 2 := fun _ ↦ by norm_num
  have hsmall_ab : ∀ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i < (![2, 1] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  obtain ⟨hcoeff_big, hcoercive_big⟩ :=
    exists_isCoercive_laplacian_of_isBounded (n := 1) (isBounded_openBox (fun _ ↦ 0) (fun _ ↦ 2))
  obtain ⟨hcoeff_small, hcoercive_small⟩ :=
    exists_isCoercive_laplacian_of_isBounded (n := 1) (isBounded_openBox ![0, 0] ![2, 1])
  have hsymm : ∀ (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (u v : W1p0 volume Ω 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
        energyFormH1 (fun _ ↦ 1) 0 0 (v : W1p volume Ω 2) (u : W1p volume Ω 2) :=
    fun _ _ _ ↦ energyFormH1_comm_of_isSymm_ae (ae_of_all _ fun _ ↦ Matrix.isSymm_one) _ _
  have hlow := firstDirichletEigenvalue_le_of_le lShapedDomain_le_twoSquare
    nonempty_lShapedDomain hcoeff hcoercive hcoeff_big hcoercive_big (hsymm _)
  have hhigh := firstDirichletEigenvalue_le_of_le bottomSlab_le_lShapedDomain
    ((nonempty_openBox_iff ![0, 0] ![2, 1]).2 hsmall_ab)
    hcoeff_small hcoercive_small hcoeff hcoercive (hsymm _)
  rw [firstDirichletEigenvalue_laplacian_openBox hbig_ab hcoeff_big hcoercive_big,
    Fin.sum_univ_two] at hlow
  rw [firstDirichletEigenvalue_laplacian_openBox hsmall_ab hcoeff_small hcoercive_small,
    Fin.sum_univ_two] at hhigh
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hhigh
  refine ⟨by linarith, by linarith, by nlinarith [sq_pos_of_pos Real.pi_pos]⟩

end LShapedDomain

end TauCeti.PDE

end
