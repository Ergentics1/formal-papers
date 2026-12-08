module

public import PaperLib.Analysis.InnerProductSpace.KatoInequality
public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import PaperLib.Analysis.PositiveOperator.Basic
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Superquadratic Functions and Operator Jensen Improvements

This module develops the theory of superquadratic and subquadratic functions on `[0, ∞)` in the
sense of Abramovich–Jameson–Sinnamon, establishes their structural regularity properties, proves
improved positive-operator and numerical-radius Jensen inequalities via the continuous functional
calculus, and exhibits two-dimensional strict-improvement and non-superquadratic witnesses.

A function `f : ℝ → ℝ` is *superquadratic* (`Real.IsSuperquadratic f`) if at every `x ≥ 0` there
exists `C : ℝ` such that `f x + C * (t - x) + f |t - x| ≤ f t` for all `t ≥ 0`, and *subquadratic*
(`Real.IsSubquadratic f`) if `-f` is superquadratic. Nonnegative superquadratic functions satisfy
`f 0 = 0`, have nonnegative supporting slopes `C ≥ 2 * f x / x ≥ 0` for `x > 0`, and are
monotone, convex, and continuous on `[0, ∞)`. Power functions `t ↦ t ^ r` with `2 ≤ r` are
superquadratic, while `t ↦ √t` fails to be superquadratic.

On a complete complex Hilbert space `E`, lifting the defining inequality through the real
continuous functional calculus gives a positive-operator Jensen refinement with an explicit
nonnegative spectral-dispersion remainder `‖cfc (fun t ↦ √(ψ t)) (CFC.abs (P - c • 1)) x‖ ^ 2`,
together with operator-modulus and numerical-radius corollaries.

## Main declarations

* `Real.IsSuperquadratic`, `Real.IsSubquadratic`, `Real.isSuperquadratic_def`,
  `Real.isSubquadratic_def`, `Real.isSubquadratic_iff`: predicates for superquadratic and
  subquadratic functions on `[0, ∞)`.
* `Real.IsSuperquadratic.smul`, `Real.IsSuperquadratic.add`, `Real.isSuperquadratic_rpow`,
  `Real.isSuperquadratic_sq`: cone closure under nonnegative scaling and addition, and power
  examples for `2 ≤ r`.
* `Real.IsSuperquadratic.map_zero_eq_zero`,
  `Real.IsSuperquadratic.two_mul_div_le_const_of_pos`,
  `Real.IsSuperquadratic.const_nonneg_of_pos`, `Real.IsSuperquadratic.monotoneOn`,
  `Real.IsSuperquadratic.convexOn`, `Real.IsSuperquadratic.continuousOn`: structural properties
  of nonnegative superquadratic functions on `[0, ∞)`.
* `ContinuousLinearMap.re_inner_cfc_abs_sub_eq_norm_cfc_sqrt_sq`: quadratic-form dispersion
  identity `re ⟪x, cfc (fun t ↦ ψ |t - c|) P x⟫ = ‖cfc (√ψ) (CFC.abs (P - c • 1)) x‖ ^ 2`.
* `ContinuousLinearMap.map_re_inner_add_cfc_le_re_inner_cfc_of_isSuperquadratic`,
  `ContinuousLinearMap.map_re_inner_add_norm_cfc_sqrt_le_re_inner_cfc`: positive-operator Jensen
  improvement for nonnegative superquadratic functions.
* `ContinuousLinearMap.map_opNorm_add_le_re_inner_cfc_modulus_of_isSuperquadratic`: modulus
  supporting-slope inequality at `‖A‖`.
* `ContinuousLinearMap.map_numericalRadius_add_iInf_le_norm_cfc_modulus`,
  `ContinuousLinearMap.numericalRadius_rpow_add_iInf_le_opNorm_rpow`,
  `ContinuousLinearMap.map_numericalRadius_add_half_iInf_le_half_norm_cfc_modulus_add`,
  `ContinuousLinearMap.numericalRadius_rpow_add_half_iInf_le_half_norm_rpow_modulus_add`:
  superquadratic numerical-radius refinements centered at `w(A)`.
* `ContinuousLinearMap.exists_re_inner_cfc_superquadratic_witness_finTwo`,
  `ContinuousLinearMap.exists_numericalRadius_superquadratic_witness_finTwo`,
  `Real.not_isSuperquadratic_sqrt`: `Fin 2` strict-improvement witnesses over Hölder–McCarthy and
  Kittaneh bounds, and non-superquadratic counterexample `Real.sqrt`.
-/

public section

open Filter Set Topology
open scoped InnerProduct InnerProductSpace ComplexConjugate

/-! ### Superquadratic and Subquadratic Functions -/

namespace Real

/-- A function `f : ℝ → ℝ` is *superquadratic* on `[0, ∞)` if for every `x ≥ 0` there exists
`C : ℝ` such that `f x + C * (t - x) + f |t - x| ≤ f t` for all `t ≥ 0`. -/
def IsSuperquadratic (f : ℝ → ℝ) : Prop :=
  ∀ x ≥ 0, ∃ C : ℝ, ∀ t ≥ 0, f x + C * (t - x) + f |t - x| ≤ f t

/-- A function `f : ℝ → ℝ` is *subquadratic* on `[0, ∞)` if `-f` is superquadratic. -/
def IsSubquadratic (f : ℝ → ℝ) : Prop :=
  IsSuperquadratic (-f)

theorem isSuperquadratic_def (f : ℝ → ℝ) :
    IsSuperquadratic f ↔ ∀ x ≥ 0, ∃ C : ℝ, ∀ t ≥ 0, f x + C * (t - x) + f |t - x| ≤ f t :=
  Iff.rfl

theorem isSubquadratic_def (f : ℝ → ℝ) :
    IsSubquadratic f ↔ IsSuperquadratic (-f) :=
  Iff.rfl

@[simp]
theorem isSubquadratic_iff (f : ℝ → ℝ) :
    IsSubquadratic f ↔ IsSuperquadratic (-f) :=
  Iff.rfl

/-- Negating a superquadratic function produces a subquadratic function. -/
theorem IsSuperquadratic.neg_isSubquadratic {f : ℝ → ℝ} (hf : IsSuperquadratic f) :
    IsSubquadratic (-f) := by
  simpa [isSubquadratic_def] using hf

/-- Negating a subquadratic function produces a superquadratic function. -/
theorem IsSubquadratic.neg_isSuperquadratic {f : ℝ → ℝ} (hf : IsSubquadratic f) :
    IsSuperquadratic (-f) :=
  hf

/-- Nonnegative scalar multiples of superquadratic functions are superquadratic. -/
theorem IsSuperquadratic.smul {c : ℝ} {f : ℝ → ℝ} (hc : 0 ≤ c) (hf : IsSuperquadratic f) :
    IsSuperquadratic (c • f) := by
  intro x hx
  obtain ⟨C, hC⟩ := hf x hx
  refine ⟨c * C, fun t ht ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left (hC t ht) hc
  linarith

/-- Sums of superquadratic functions are superquadratic. -/
theorem IsSuperquadratic.add {f g : ℝ → ℝ} (hf : IsSuperquadratic f) (hg : IsSuperquadratic g) :
    IsSuperquadratic (f + g) := by
  intro x hx
  obtain ⟨C₁, hC₁⟩ := hf x hx
  obtain ⟨C₂, hC₂⟩ := hg x hx
  refine ⟨C₁ + C₂, fun t ht ↦ ?_⟩
  simp only [Pi.add_apply]
  linarith [hC₁ t ht, hC₂ t ht]

/-- Every power function `t ↦ t ^ r` with `2 ≤ r` is superquadratic on `[0, ∞)`. -/
theorem isSuperquadratic_rpow {r : ℝ} (hr : 2 ≤ r) :
    IsSuperquadratic (fun t : ℝ ↦ t ^ r) := by
  have hr₁ : 1 ≤ r := by linarith
  have hr₀ : 0 < r := by linarith
  have hr_sub₁ : 1 ≤ r - 1 := by linarith
  have hr_sub₂ : 0 ≤ r - 2 := by linarith
  intro x hx
  refine ⟨r * x ^ (r - 1), fun t ht ↦ ?_⟩
  rcases le_or_gt x t with hxt | htx
  · set g : ℝ → ℝ := fun u ↦ (x + u) ^ r - x ^ r - r * x ^ (r - 1) * u - u ^ r
    have hg0 : g 0 = 0 := by simp [g, Real.zero_rpow hr₀.ne']
    have hg_cont : ContinuousOn g (Set.Ici 0) :=
      (((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr hr₀.le).sub
        continuous_const |>.sub (continuous_const.mul continuous_id) |>.sub
        (continuous_id.rpow_const fun _ ↦ Or.inr hr₀.le)).continuousOn
    have hg_deriv : ∀ u ∈ interior (Set.Ici (0 : ℝ)),
        HasDerivWithinAt g (r * ((x + u) ^ (r - 1) - x ^ (r - 1) - u ^ (r - 1)))
          (interior (Set.Ici (0 : ℝ))) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun v : ℝ ↦ (x + v) ^ r) (r * (x + u) ^ (r - 1) * 1) u :=
        (Real.hasDerivAt_rpow_const (Or.inr hr₁)).comp u ((hasDerivAt_id u).const_add x)
      have h2 : HasDerivAt (fun v : ℝ ↦ r * x ^ (r - 1) * v) (r * x ^ (r - 1)) u := by
        simpa using (hasDerivAt_id u).const_mul (r * x ^ (r - 1))
      have h3 : HasDerivAt (fun v : ℝ ↦ v ^ r) (r * u ^ (r - 1)) u :=
        Real.hasDerivAt_rpow_const (Or.inr hr₁)
      have hd : HasDerivAt g (r * ((x + u) ^ (r - 1) - x ^ (r - 1) - u ^ (r - 1))) u := by
        convert ((h1.sub_const (x ^ r)).sub h2).sub h3 using 1
        ring
      exact hd.hasDerivWithinAt
    have hg_nonneg : ∀ u ∈ interior (Set.Ici (0 : ℝ)),
        0 ≤ r * ((x + u) ^ (r - 1) - x ^ (r - 1) - u ^ (r - 1)) := fun u hu ↦ by
      rw [interior_Ici, Set.mem_Ioi] at hu
      have hadd := Real.add_rpow_le_rpow_add hx hu.le hr_sub₁
      exact mul_nonneg hr₀.le (by linarith)
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hg_cont hg_deriv hg_nonneg
    have hval := hmono (Set.mem_Ici.mpr le_rfl) (sub_nonneg.mpr hxt) (sub_nonneg.mpr hxt)
    rw [hg0] at hval
    dsimp only [g] at hval
    rw [add_sub_cancel] at hval
    dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr hxt)]
    linarith
  · set h : ℝ → ℝ := fun u ↦ t ^ r - (t + u) ^ r + r * (t + u) ^ (r - 1) * u - u ^ r
    have hh0 : h 0 = 0 := by simp [h, Real.zero_rpow hr₀.ne']
    have hh_cont : ContinuousOn h (Set.Ici 0) :=
      ((continuous_const.sub ((continuous_const.add continuous_id).rpow_const fun _ ↦
        Or.inr hr₀.le)).add ((continuous_const.mul ((continuous_const.add continuous_id).rpow_const
          fun _ ↦ Or.inr (by linarith))).mul continuous_id) |>.sub
        (continuous_id.rpow_const fun _ ↦ Or.inr hr₀.le)).continuousOn
    have hh_deriv : ∀ u ∈ interior (Set.Ici (0 : ℝ)),
        HasDerivWithinAt h (r * ((r - 1) * (t + u) ^ (r - 2) * u - u ^ (r - 1)))
          (interior (Set.Ici (0 : ℝ))) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun v : ℝ ↦ (t + v) ^ r) (r * (t + u) ^ (r - 1) * 1) u :=
        (Real.hasDerivAt_rpow_const (Or.inr hr₁)).comp u ((hasDerivAt_id u).const_add t)
      have h2_base : HasDerivAt (fun v : ℝ ↦ (t + v) ^ (r - 1))
          ((r - 1) * (t + u) ^ (r - 1 - 1) * 1) u :=
        (Real.hasDerivAt_rpow_const (Or.inr hr_sub₁)).comp u ((hasDerivAt_id u).const_add t)
      have h2 : HasDerivAt (fun v : ℝ ↦ r * (t + v) ^ (r - 1) * v)
          (r * ((r - 1) * (t + u) ^ (r - 1 - 1) * 1) * u + r * (t + u) ^ (r - 1) * 1) u :=
        (h2_base.const_mul r).mul (hasDerivAt_id u)
      have h3 : HasDerivAt (fun v : ℝ ↦ v ^ r) (r * u ^ (r - 1)) u :=
        Real.hasDerivAt_rpow_const (Or.inr hr₁)
      have hd : HasDerivAt h (r * ((r - 1) * (t + u) ^ (r - 2) * u - u ^ (r - 1))) u := by
        convert ((h1.const_sub (t ^ r)).add h2).sub h3 using 1
        rw [show r - 1 - 1 = r - 2 by ring]
        ring
      exact hd.hasDerivWithinAt
    have hh_nonneg : ∀ u ∈ interior (Set.Ici (0 : ℝ)),
        0 ≤ r * ((r - 1) * (t + u) ^ (r - 2) * u - u ^ (r - 1)) := fun u hu ↦ by
      rw [interior_Ici, Set.mem_Ioi] at hu
      have hrpow_le : u ^ (r - 2) ≤ (t + u) ^ (r - 2) :=
        Real.rpow_le_rpow hu.le (by linarith) hr_sub₂
      have hu_mul : u ^ (r - 2) * u = u ^ (r - 1) := by
        rw [← Real.rpow_add_one hu.ne', show r - 2 + 1 = r - 1 by ring]
      have hstep : u ^ (r - 1) ≤ (t + u) ^ (r - 2) * u := by
        rw [← hu_mul]
        exact mul_le_mul_of_nonneg_right hrpow_le hu.le
      have hstep2 : (t + u) ^ (r - 2) * u ≤ (r - 1) * ((t + u) ^ (r - 2) * u) :=
        le_mul_of_one_le_left (mul_nonneg (Real.rpow_nonneg (by linarith) _) hu.le) hr_sub₁
      exact mul_nonneg hr₀.le (by linarith)
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hh_cont hh_deriv hh_nonneg
    have hval := hmono (Set.mem_Ici.mpr le_rfl) (sub_nonneg.mpr htx.le) (sub_nonneg.mpr htx.le)
    rw [hh0] at hval
    dsimp only [h] at hval
    rw [add_sub_cancel] at hval
    dsimp only
    rw [abs_of_neg (sub_neg.mpr htx)]
    have hneg : -(t - x) = x - t := by ring
    rw [hneg]
    linarith

/-- The squaring function `t ↦ t ^ 2` is superquadratic on `[0, ∞)`. -/
theorem isSuperquadratic_sq : IsSuperquadratic (fun t : ℝ ↦ t ^ 2) := by
  simpa only [Real.rpow_two] using isSuperquadratic_rpow (r := 2) le_rfl

/-! ### Structural Properties of Nonnegative Superquadratic Functions -/

namespace IsSuperquadratic

/-- Every nonnegative superquadratic function vanishes at `0`. -/
theorem map_zero_eq_zero {f : ℝ → ℝ} (hf : IsSuperquadratic f) (hf_nn : ∀ t ≥ 0, 0 ≤ f t) :
    f 0 = 0 := by
  obtain ⟨C, hC⟩ := hf 0 le_rfl
  have h0 := hC 0 le_rfl
  simp only [sub_self, mul_zero, add_zero, abs_zero] at h0
  exact le_antisymm (by linarith) (hf_nn 0 le_rfl)

/-- Any supporting slope `C` for a nonnegative superquadratic function at `x > 0` satisfies
`2 * f x / x ≤ C`. -/
theorem two_mul_div_le_const_of_pos {f : ℝ → ℝ} (hf : IsSuperquadratic f)
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t) {x C : ℝ} (hx : 0 < x)
    (hC : ∀ t ≥ 0, f x + C * (t - x) + f |t - x| ≤ f t) :
    2 * f x / x ≤ C := by
  have h0 := hC 0 le_rfl
  rw [hf.map_zero_eq_zero hf_nn, zero_sub, abs_neg, abs_of_pos hx] at h0
  exact (div_le_iff₀ hx).mpr (by linarith)

/-- Any supporting slope `C` for a nonnegative superquadratic function at `x > 0` is
nonnegative. -/
theorem const_nonneg_of_pos {f : ℝ → ℝ} (hf : IsSuperquadratic f) (hf_nn : ∀ t ≥ 0, 0 ≤ f t)
    {x C : ℝ} (hx : 0 < x) (hC : ∀ t ≥ 0, f x + C * (t - x) + f |t - x| ≤ f t) :
    0 ≤ C :=
  (div_nonneg (mul_nonneg zero_le_two (hf_nn x hx.le)) hx.le).trans
    (hf.two_mul_div_le_const_of_pos hf_nn hx hC)

/-- Every nonnegative superquadratic function is monotone on `[0, ∞)`. -/
theorem monotoneOn {f : ℝ → ℝ} (hf : IsSuperquadratic f) (hf_nn : ∀ t ≥ 0, 0 ≤ f t) :
    MonotoneOn f (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx_pos
  · rw [hf.map_zero_eq_zero hf_nn]
    exact hf_nn y hy
  · obtain ⟨C, hC⟩ := hf x hx
    have hC_nn := hf.const_nonneg_of_pos hf_nn hx_pos hC
    have hstep := hC y hy
    have hprod_nn : 0 ≤ C * (y - x) := mul_nonneg hC_nn (sub_nonneg.mpr hxy)
    have hf_abs_nn : 0 ≤ f |y - x| := hf_nn _ (abs_nonneg _)
    linarith

/-- Every nonnegative superquadratic function is convex on `[0, ∞)`. -/
theorem convexOn {f : ℝ → ℝ} (hf : IsSuperquadratic f) (hf_nn : ∀ t ≥ 0, 0 ≤ f t) :
    ConvexOn ℝ (Set.Ici 0) f := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set z : ℝ := a • x + b • y
  have hz_nn : 0 ≤ z := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  obtain ⟨C, hC⟩ := hf z hz_nn
  have h1 := hC x hx
  have h2 := hC y hy
  have hfx_nn : 0 ≤ f |x - z| := hf_nn _ (abs_nonneg _)
  have hfy_nn : 0 ≤ f |y - z| := hf_nn _ (abs_nonneg _)
  have hl1 : a * (f z + C * (x - z)) ≤ a * f x := mul_le_mul_of_nonneg_left (by linarith) ha
  have hl2 : b * (f z + C * (y - z)) ≤ b * f y := mul_le_mul_of_nonneg_left (by linarith) hb
  have hsum_eq : a * (f z + C * (x - z)) + b * (f z + C * (y - z)) = f z := by
    have hz_eq : a * x + b * y = z := rfl
    calc a * (f z + C * (x - z)) + b * (f z + C * (y - z))
        = (a + b) * f z + C * ((a * x + b * y) - (a + b) * z) := by ring
      _ = f z := by rw [hab, hz_eq]; ring
  simpa only [smul_eq_mul] using le_trans (le_of_eq hsum_eq.symm) (add_le_add hl1 hl2)

/-- Every nonnegative superquadratic function is continuous on `[0, ∞)`. -/
theorem continuousOn {f : ℝ → ℝ} (hf : IsSuperquadratic f) (hf_nn : ∀ t ≥ 0, 0 ≤ f t) :
    ContinuousOn f (Set.Ici 0) := by
  have hconv_ioi : ConvexOn ℝ (Set.Ioi 0) f :=
    (hf.convexOn hf_nn).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  have hcont_ioi : ContinuousOn f (Set.Ioi 0) := hconv_ioi.continuousOn isOpen_Ioi
  intro x hx
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx_pos
  · have hconv := hf.convexOn hf_nn
    have hf0 : f 0 = 0 := hf.map_zero_eq_zero hf_nn
    have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ f t ∧ f t ≤ t * f 1 := fun t ht ↦ by
      refine ⟨hf_nn t ht.1, ?_⟩
      have hmem : (1 - t) • (0 : ℝ) + t • (1 : ℝ) = t := by simp [smul_eq_mul]
      have hle := hconv.2 (Set.mem_Ici.mpr le_rfl) (by norm_num : (1 : ℝ) ∈ Set.Ici 0)
        (sub_nonneg.mpr ht.2.le) ht.1 (by ring)
      rw [hmem, hf0, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hle
      exact hle
    have hev : ∀ᶠ t in 𝓝[Set.Ici (0 : ℝ)] 0, t ∈ Set.Ico (0 : ℝ) 1 := by
      have hmem : Set.Ici (0 : ℝ) ∩ Set.Iio 1 ∈ 𝓝[Set.Ici (0 : ℝ)] 0 :=
        Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos))
      rw [Set.Ici_inter_Iio] at hmem
      exact hmem
    have htend_rhs : Tendsto (fun t : ℝ ↦ t * f 1) (𝓝[Set.Ici (0 : ℝ)] 0) (𝓝 (f 0)) := by
      have hcont_lin : Continuous (fun t : ℝ ↦ t * f 1) := continuous_id.mul continuous_const
      simpa only [hf0, zero_mul] using (hcont_lin.tendsto 0).mono_left nhdsWithin_le_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simp [hf0]) htend_rhs
      (hev.mono fun t ht ↦ (hbound t ht).1) (hev.mono fun t ht ↦ (hbound t ht).2)
  · exact (hcont_ioi.continuousAt (Ioi_mem_nhds hx_pos)).continuousWithinAt

end IsSuperquadratic

end Real

/-! ### Positive-Operator and Numerical-Radius Inequalities -/

namespace ContinuousLinearMap

section OperatorSuperquadratic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma re_inner_le_of_le {A B : E →L[ℂ] E} (hab : A ≤ B) (x : E) :
    RCLike.re ⟪x, A x⟫_ℂ ≤ RCLike.re ⟪x, B x⟫_ℂ := by
  have h := (le_def.mp hab).re_inner_nonneg_right x
  rw [sub_apply, inner_sub_right, map_sub] at h
  linarith

omit [CompleteSpace E] in
private lemma re_inner_real_smul_right (a : ℝ) (T : E →L[ℂ] E) (x : E) :
    RCLike.re ⟪x, (a • T) x⟫_ℂ = a * RCLike.re ⟪x, T x⟫_ℂ := by
  rw [← Complex.coe_smul, smul_apply, inner_smul_right, RCLike.re_to_complex,
    Complex.re_ofReal_mul, RCLike.re_to_complex]

private lemma norm_cfc_apply_sq_eq_re_inner {A : E →L[ℂ] E} {h : ℝ → ℝ}
    (hh : ContinuousOn h (spectrum ℝ A)) (x : E) :
    ‖cfc h A x‖ ^ 2 = RCLike.re ⟪x, cfc (fun t ↦ h t ^ 2) A x⟫_ℂ := by
  have hsa : IsSelfAdjoint (cfc h A) := cfc_predicate h A
  have hmul : cfc h A ∘L cfc h A = cfc (fun t ↦ h t ^ 2) A := by
    rw [← mul_def, ← cfc_mul h h A hh hh]
    exact cfc_congr fun r _ ↦ (sq (h r)).symm
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← hsa.isSymmetric.apply_clm _ _,
    ← comp_apply (f := cfc h A), hmul, inner_re_symm]

private lemma cfc_sub_const_eq {P : E →L[ℂ] E} (hPsa : IsSelfAdjoint P) (c : ℝ) :
    cfc (fun t : ℝ ↦ t - c) P = P - c • (1 : E →L[ℂ] E) := by
  rw [cfc_sub (fun t ↦ t) (fun _ ↦ c) P continuousOn_id continuousOn_const, cfc_id' ℝ P hPsa,
    cfc_const c P, Algebra.algebraMap_eq_smul_one]

private lemma cfc_affine_sub_eq {P : E →L[ℂ] E} (hPsa : IsSelfAdjoint P) (a C c : ℝ) :
    cfc (fun t : ℝ ↦ a + C * (t - c)) P =
      a • (1 : E →L[ℂ] E) + C • (P - c • (1 : E →L[ℂ] E)) := by
  have hconst_mul : cfc (fun t : ℝ ↦ C * (t - c)) P = C • (P - c • (1 : E →L[ℂ] E)) := by
    rw [cfc_const_mul C (fun t : ℝ ↦ t - c) P (by fun_prop), cfc_sub_const_eq hPsa c]
  rw [cfc_const_add a (fun t : ℝ ↦ C * (t - c)) P (by fun_prop) hPsa, hconst_mul,
    Algebra.algebraMap_eq_smul_one]

/-- Dispersion-remainder identity connecting `re ⟪x, cfc (fun t ↦ ψ |t - c|) P x⟫_ℂ` with the
squared norm of `cfc (fun t ↦ √(ψ t)) (CFC.abs (P - c • 1)) x`. -/
theorem re_inner_cfc_abs_sub_eq_norm_cfc_sqrt_sq {P : E →L[ℂ] E} (hPsa : IsSelfAdjoint P)
    (c : ℝ) {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hψ_nn : ∀ t ≥ 0, 0 ≤ ψ t) (x : E) :
    RCLike.re ⟪x, cfc (fun t ↦ ψ |t - c|) P x⟫_ℂ =
      ‖cfc (fun t ↦ √(ψ t)) (CFC.abs (P - c • (1 : E →L[ℂ] E))) x‖ ^ 2 := by
  set T : E →L[ℂ] E := P - c • (1 : E →L[ℂ] E)
  set S : E →L[ℂ] E := CFC.abs T
  have hS_nn : 0 ≤ S := CFC.abs_nonneg T
  have hS_spec : spectrum ℝ S ⊆ Set.Ici 0 := fun _ hr ↦ spectrum_nonneg_of_nonneg hS_nn hr
  have hg_cont : ContinuousOn (fun t : ℝ ↦ √(ψ t)) (spectrum ℝ S) :=
    (hψ_cont.sqrt).mono hS_spec
  rw [norm_cfc_apply_sq_eq_re_inner hg_cont x]
  have hsq : cfc (fun t ↦ √(ψ t) ^ 2) S = cfc ψ S :=
    cfc_congr fun t ht ↦ Real.sq_sqrt (hψ_nn t (hS_spec ht))
  have hT_sa : IsSelfAdjoint T := by
    simpa [T, ← Algebra.algebraMap_eq_smul_one] using
      hPsa.sub (IsSelfAdjoint.algebraMap (E →L[ℂ] E) (.all c))
  have hT_eq : T = cfc (fun t : ℝ ↦ t - c) P := (cfc_sub_const_eq hPsa c).symm
  have hS_eq : S = cfc (fun t : ℝ ↦ |t - c|) P := by
    rw [show S = CFC.abs T from rfl, CFC.abs_eq_cfc_norm T hT_sa, hT_eq,
      ← cfc_comp' (‖·‖) (fun t : ℝ ↦ t - c) P continuous_norm.continuousOn (by fun_prop) hPsa]
    exact cfc_congr fun t _ ↦ Real.norm_eq_abs _
  have hcomp : cfc ψ S = cfc (fun t ↦ ψ |t - c|) P := by
    rw [hS_eq, ← cfc_comp' ψ (fun t : ℝ ↦ |t - c|) P
      (hψ_cont.mono (by rintro _ ⟨t, _, rfl⟩; exact abs_nonneg _))
      (continuous_abs.comp (continuous_id.sub continuous_const)).continuousOn hPsa]
  rw [hsq, hcomp]

private lemma map_re_inner_add_cfc_le_re_inner_cfc_at {P : E →L[ℂ] E} (hP : 0 ≤ P)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    {c C : ℝ} (hC : ∀ t ≥ 0, ψ c + C * (t - c) + ψ |t - c| ≤ ψ t) {x : E} :
    ψ c * ‖x‖ ^ 2 + C * (RCLike.re ⟪x, P x⟫_ℂ - c * ‖x‖ ^ 2) +
        RCLike.re ⟪x, cfc (fun t ↦ ψ |t - c|) P x⟫_ℂ ≤
      RCLike.re ⟪x, cfc ψ P x⟫_ℂ := by
  have hPsa : IsSelfAdjoint P := (nonneg_iff_isPositive.mp hP).isSelfAdjoint
  have hP_spec : spectrum ℝ P ⊆ Set.Ici 0 := fun _ hr ↦ spectrum_nonneg_of_nonneg hP hr
  have habs_cont : ContinuousOn (fun t : ℝ ↦ ψ |t - c|) (spectrum ℝ P) :=
    hψ_cont.comp (continuous_abs.comp (continuous_id.sub continuous_const)).continuousOn
      fun _ _ ↦ abs_nonneg _
  have haff_cont : ContinuousOn (fun t : ℝ ↦ ψ c + C * (t - c)) (spectrum ℝ P) := by fun_prop
  have hle_op : cfc (fun t : ℝ ↦ ψ c + C * (t - c)) P + cfc (fun t ↦ ψ |t - c|) P ≤
      cfc ψ P := by
    rw [← cfc_add (a := P) (fun t ↦ ψ c + C * (t - c)) (fun t ↦ ψ |t - c|) haff_cont habs_cont]
    exact cfc_mono (fun t ht ↦ hC t (hP_spec ht)) (haff_cont.add habs_cont)
      (hψ_cont.mono hP_spec)
  rw [cfc_affine_sub_eq hPsa (ψ c) C c] at hle_op
  have hre := re_inner_le_of_le hle_op x
  have h1x : RCLike.re ⟪x, (1 : E →L[ℂ] E) x⟫_ℂ = ‖x‖ ^ 2 := by
    rw [one_def, id_apply, inner_self_eq_norm_sq]
  have hterm1 : RCLike.re ⟪x, (ψ c • (1 : E →L[ℂ] E)) x⟫_ℂ = ψ c * ‖x‖ ^ 2 := by
    rw [re_inner_real_smul_right, h1x]
  have hterm2 : RCLike.re ⟪x, (C • (P - c • (1 : E →L[ℂ] E))) x⟫_ℂ =
      C * (RCLike.re ⟪x, P x⟫_ℂ - c * ‖x‖ ^ 2) := by
    rw [re_inner_real_smul_right, sub_apply, inner_sub_right, map_sub, re_inner_real_smul_right,
      h1x]
  rw [add_apply, add_apply, inner_add_right, inner_add_right, map_add, map_add, hterm1, hterm2]
    at hre
  exact hre

/-- **Positive-operator superquadratic Jensen improvement**: for a positive operator `0 ≤ P`, a
nonnegative superquadratic function `ψ`, and a unit vector `‖x‖ = 1`,
`ψ (re ⟪x, P x⟫_ℂ) + re ⟪x, cfc (fun t ↦ ψ |t - re ⟪x, P x⟫_ℂ|) P x⟫_ℂ ≤ re ⟪x, cfc ψ P x⟫_ℂ`. -/
theorem map_re_inner_add_cfc_le_re_inner_cfc_of_isSuperquadratic {P : E →L[ℂ] E} (hP : 0 ≤ P)
    {ψ : ℝ → ℝ} (hψ : Real.IsSuperquadratic ψ) (hψ_nn : ∀ t ≥ 0, 0 ≤ ψ t)
    {x : E} (hx : ‖x‖ = 1) :
    ψ (RCLike.re ⟪x, P x⟫_ℂ) +
        RCLike.re ⟪x, cfc (fun t ↦ ψ |t - RCLike.re ⟪x, P x⟫_ℂ|) P x⟫_ℂ ≤
      RCLike.re ⟪x, cfc ψ P x⟫_ℂ := by
  set c : ℝ := RCLike.re ⟪x, P x⟫_ℂ
  have hc_nn : 0 ≤ c := (nonneg_iff_isPositive.mp hP).re_inner_nonneg_right x
  obtain ⟨C, hC⟩ := hψ c hc_nn
  have h := map_re_inner_add_cfc_le_re_inner_cfc_at hP (hψ.continuousOn hψ_nn) hC (x := x)
  rw [hx, one_pow, mul_one, mul_one, sub_self, mul_zero, add_zero] at h
  exact h

/-- Square-root norm form of `map_re_inner_add_cfc_le_re_inner_cfc_of_isSuperquadratic`. -/
theorem map_re_inner_add_norm_cfc_sqrt_le_re_inner_cfc {P : E →L[ℂ] E} (hP : 0 ≤ P)
    {ψ : ℝ → ℝ} (hψ : Real.IsSuperquadratic ψ) (hψ_nn : ∀ t ≥ 0, 0 ≤ ψ t)
    {x : E} (hx : ‖x‖ = 1) :
    ψ (RCLike.re ⟪x, P x⟫_ℂ) +
        ‖cfc (fun t ↦ √(ψ t)) (CFC.abs (P - (RCLike.re ⟪x, P x⟫_ℂ) • (1 : E →L[ℂ] E))) x‖ ^ 2 ≤
      RCLike.re ⟪x, cfc ψ P x⟫_ℂ := by
  rw [← re_inner_cfc_abs_sub_eq_norm_cfc_sqrt_sq (nonneg_iff_isPositive.mp hP).isSelfAdjoint
    (RCLike.re ⟪x, P x⟫_ℂ) (hψ.continuousOn hψ_nn) hψ_nn x]
  exact map_re_inner_add_cfc_le_re_inner_cfc_of_isSuperquadratic hP hψ hψ_nn hx

/-- **Operator-modulus supporting-slope inequality at `‖A‖`**: for any `A : E →L[ℂ] E`,
nonnegative superquadratic `ψ`, and unit vector `‖x‖ = 1`, there exists `C ≥ 0` such that
`ψ ‖A‖ + C * (re ⟪x, A.modulus x⟫_ℂ - ‖A‖) + ‖cfc (√ψ) (CFC.abs (A.modulus - ‖A‖ • 1)) x‖ ^ 2 ≤
re ⟪x, cfc ψ A.modulus x⟫_ℂ`. -/
theorem map_opNorm_add_le_re_inner_cfc_modulus_of_isSuperquadratic (A : E →L[ℂ] E) {ψ : ℝ → ℝ}
    (hψ : Real.IsSuperquadratic ψ) (hψ_nn : ∀ t ≥ 0, 0 ≤ ψ t) {x : E} (hx : ‖x‖ = 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ψ ‖A‖ + C * (RCLike.re ⟪x, A.modulus x⟫_ℂ - ‖A‖) +
          ‖cfc (fun t ↦ √(ψ t)) (CFC.abs (A.modulus - ‖A‖ • (1 : E →L[ℂ] E))) x‖ ^ 2 ≤
        RCLike.re ⟪x, cfc ψ A.modulus x⟫_ℂ := by
  have hC_ex : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ψ ‖A‖ + C * (t - ‖A‖) + ψ |t - ‖A‖| ≤ ψ t := by
    by_cases hA : A = 0
    · refine ⟨0, le_rfl, fun t ht ↦ ?_⟩
      rw [hA, norm_zero, hψ.map_zero_eq_zero hψ_nn, sub_zero, zero_mul, add_zero, zero_add,
        abs_of_nonneg ht]
    · obtain ⟨C, hC⟩ := hψ ‖A‖ (norm_nonneg A)
      exact ⟨C, hψ.const_nonneg_of_pos hψ_nn (norm_pos_iff.mpr hA) hC, hC⟩
  obtain ⟨C, hC_nn, hC⟩ := hC_ex
  refine ⟨C, hC_nn, ?_⟩
  have h := map_re_inner_add_cfc_le_re_inner_cfc_at A.modulus_nonneg (hψ.continuousOn hψ_nn)
    hC (x := x)
  rw [hx, one_pow, mul_one, mul_one, re_inner_cfc_abs_sub_eq_norm_cfc_sqrt_sq
    A.isSelfAdjoint_modulus ‖A‖ (hψ.continuousOn hψ_nn) hψ_nn x] at h
  exact h

private lemma iInf_norm_apply_sq_le_sq_of_mem_spectrum
    {B : E →L[ℂ] E} (hBsa : IsSelfAdjoint B) {μ : ℝ} (hμ : μ ∈ spectrum ℝ B) :
    ⨅ x : Metric.sphere (0 : E) 1, ‖B (x : E)‖ ^ 2 ≤ μ ^ 2 := by
  set m : ℝ := ⨅ x : Metric.sphere (0 : E) 1, ‖B (x : E)‖ ^ 2
  by_contra! hm_gt
  have hδ_pos : 0 < m - μ ^ 2 := sub_pos.mpr hm_gt
  have hbdd : BddBelow (Set.range fun x : Metric.sphere (0 : E) 1 ↦ ‖B (x : E)‖ ^ 2) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact sq_nonneg _⟩
  have hlow : ∀ y : E, m * ‖y‖ ^ 2 ≤ ‖B y‖ ^ 2 := fun y ↦ by
    by_cases hy : y = 0
    · simp [hy]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      set u : E := ((‖y‖ : ℂ)⁻¹) • y
      have hu : u ∈ Metric.sphere (0 : E) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hy_pos.ne']
      have hle := ciInf_le hbdd ⟨u, hu⟩
      have hBu : ‖B u‖ ^ 2 = (‖y‖ ^ 2)⁻¹ * ‖B y‖ ^ 2 := by
        rw [show B u = ((‖y‖ : ℂ)⁻¹) • B y from B.map_smul _ _, norm_smul, norm_inv,
          Complex.norm_real, Real.norm_eq_abs, abs_norm, mul_pow, inv_pow]
      rw [hBu] at hle
      have hmul := (le_inv_mul_iff₀ (sq_pos_of_pos hy_pos)).mp hle
      simpa only [mul_comm, m] using hmul
  have hTdiff_sa : IsSelfAdjoint (B ^ 2 - m • (1 : E →L[ℂ] E)) := by
    simpa [← Algebra.algebraMap_eq_smul_one] using
      (hBsa.pow 2).sub (IsSelfAdjoint.algebraMap (E →L[ℂ] E) (.all m))
  have hpos_diff : 0 ≤ B ^ 2 - m • (1 : E →L[ℂ] E) := by
    rw [nonneg_iff_isPositive, isPositive_iff']
    refine ⟨hTdiff_sa, fun y ↦ ?_⟩
    have hBy : ‖B y‖ ^ 2 = RCLike.re ⟪y, (B ^ 2) y⟫_ℂ := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← hBsa.isSymmetric.apply_clm _ _,
        ← comp_apply (f := B), ← mul_def, ← sq, inner_re_symm]
    have hmy : m * ‖y‖ ^ 2 = RCLike.re ⟪y, (m • (1 : E →L[ℂ] E)) y⟫_ℂ := by
      rw [re_inner_real_smul_right, one_def, id_apply, inner_self_eq_norm_sq]
    have hre_nonneg : 0 ≤ RCLike.re ⟪(B ^ 2 - m • (1 : E →L[ℂ] E)) y, y⟫_ℂ := by
      rw [inner_re_symm, sub_apply, inner_sub_right, map_sub, ← hBy, ← hmy]
      linarith [hlow y]
    have hreal : ((RCLike.re ⟪(B ^ 2 - m • (1 : E →L[ℂ] E)) y, y⟫_ℂ : ℝ) : ℂ) =
        ⟪(B ^ 2 - m • (1 : E →L[ℂ] E)) y, y⟫_ℂ :=
      RCLike.conj_eq_iff_re.mp <| by
        rw [inner_conj_symm, hTdiff_sa.isSymmetric.apply_clm y y]
    rw [← hreal]
    exact (RCLike.ofReal_nonneg (K := ℂ)).mpr hre_nonneg
  have hδ_sp : IsStrictlyPositive ((m - μ ^ 2) • (1 : E →L[ℂ] E)) := by
    refine ⟨smul_nonneg hδ_pos.le zero_le_one,
      isUnit_iff_exists.mpr ⟨(m - μ ^ 2)⁻¹ • (1 : E →L[ℂ] E), ?_, ?_⟩⟩
    · rw [smul_mul_smul_comm, mul_inv_cancel₀ hδ_pos.ne', mul_one, one_smul]
    · rw [smul_mul_smul_comm, inv_mul_cancel₀ hδ_pos.ne', mul_one, one_smul]
  have hB2_sp : IsStrictlyPositive (B ^ 2 - (μ ^ 2) • (1 : E →L[ℂ] E)) := by
    have heq : (m - μ ^ 2) • (1 : E →L[ℂ] E) + (B ^ 2 - m • (1 : E →L[ℂ] E)) =
        B ^ 2 - (μ ^ 2) • (1 : E →L[ℂ] E) := by
      rw [sub_smul]; abel
    simpa only [heq] using hδ_sp.add_nonneg hpos_diff
  have hcomm_μ : Commute (algebraMap ℝ (E →L[ℂ] E) μ) B := Algebra.commute_algebraMap_left μ B
  have hprod : (algebraMap ℝ (E →L[ℂ] E) μ - B) * (algebraMap ℝ (E →L[ℂ] E) μ + B) =
      -(B ^ 2 - (μ ^ 2) • (1 : E →L[ℂ] E)) := by
    have hsq_map : algebraMap ℝ (E →L[ℂ] E) μ * algebraMap ℝ (E →L[ℂ] E) μ =
        (μ ^ 2) • (1 : E →L[ℂ] E) := by
      rw [← map_mul, ← sq, Algebra.algebraMap_eq_smul_one]
    calc (algebraMap ℝ (E →L[ℂ] E) μ - B) * (algebraMap ℝ (E →L[ℂ] E) μ + B)
        = algebraMap ℝ (E →L[ℂ] E) μ * algebraMap ℝ (E →L[ℂ] E) μ +
            algebraMap ℝ (E →L[ℂ] E) μ * B - B * algebraMap ℝ (E →L[ℂ] E) μ - B * B := by
          rw [sub_mul, mul_add, mul_add, sub_sub]
      _ = (μ ^ 2) • (1 : E →L[ℂ] E) - B ^ 2 := by
          rw [hsq_map, hcomm_μ.eq, add_sub_cancel_right, ← sq]
      _ = -(B ^ 2 - (μ ^ 2) • (1 : E →L[ℂ] E)) := by abel
  have hcomm_fac : Commute (algebraMap ℝ (E →L[ℂ] E) μ - B)
      (algebraMap ℝ (E →L[ℂ] E) μ + B) := by
    rw [Commute, SemiconjBy]
    have h1 : (algebraMap ℝ (E →L[ℂ] E) μ - B) * (algebraMap ℝ (E →L[ℂ] E) μ + B) =
        algebraMap ℝ (E →L[ℂ] E) μ * algebraMap ℝ (E →L[ℂ] E) μ +
          algebraMap ℝ (E →L[ℂ] E) μ * B - B * algebraMap ℝ (E →L[ℂ] E) μ - B * B := by
      rw [sub_mul, mul_add, mul_add, sub_sub]
    have h2 : (algebraMap ℝ (E →L[ℂ] E) μ + B) * (algebraMap ℝ (E →L[ℂ] E) μ - B) =
        algebraMap ℝ (E →L[ℂ] E) μ * algebraMap ℝ (E →L[ℂ] E) μ -
          algebraMap ℝ (E →L[ℂ] E) μ * B + B * algebraMap ℝ (E →L[ℂ] E) μ - B * B := by
      rw [add_mul, mul_sub, mul_sub, add_sub_assoc]
    rw [h1, h2, hcomm_μ.eq]
    abel
  have hunit_prod :
      IsUnit ((algebraMap ℝ (E →L[ℂ] E) μ - B) * (algebraMap ℝ (E →L[ℂ] E) μ + B)) := by
    rw [hprod]
    exact hB2_sp.isUnit.neg
  exact hμ (hcomm_fac.isUnit_mul_iff.mp hunit_prod).1

/-- **Superquadratic numerical-radius norm bound**: for any `A : E →L[ℂ] E` and nonnegative
superquadratic `ψ`,
`ψ w(A) + ⨅ x : Metric.sphere 0 1, ‖cfc (√ψ) (CFC.abs (A.modulus - w(A) • 1)) x‖ ^ 2 ≤
‖cfc ψ A.modulus‖`. -/
theorem map_numericalRadius_add_iInf_le_norm_cfc_modulus (A : E →L[ℂ] E) {ψ : ℝ → ℝ}
    (hψ : Real.IsSuperquadratic ψ) (hψ_nn : ∀ t ≥ 0, 0 ≤ ψ t) :
    ψ A.numericalRadius +
        ⨅ x : Metric.sphere (0 : E) 1,
          ‖cfc (fun t ↦ √(ψ t))
            (CFC.abs (A.modulus - A.numericalRadius • (1 : E →L[ℂ] E))) (x : E)‖ ^ 2 ≤
      ‖cfc ψ A.modulus‖ := by
  by_cases hE : Subsingleton E
  · have hA0 : A = 0 := Subsingleton.elim A 0
    have : IsEmpty (Metric.sphere (0 : E) 1) := ⟨fun ⟨x, hx⟩ ↦ by
      rw [Metric.mem_sphere, dist_zero_right, Subsingleton.elim x 0, norm_zero] at hx
      exact zero_ne_one hx⟩
    rw [hA0, numericalRadius_zero, hψ.map_zero_eq_zero hψ_nn, Real.iInf_of_isEmpty, add_zero]
    exact norm_nonneg _
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hE
    set c : ℝ := A.numericalRadius
    set T : E →L[ℂ] E := A.modulus - c • (1 : E →L[ℂ] E)
    set S : E →L[ℂ] E := CFC.abs T
    set g : ℝ → ℝ := fun t ↦ √(ψ t)
    set B : E →L[ℂ] E := cfc g S
    have hS_nn : 0 ≤ S := CFC.abs_nonneg T
    have hS_sa : IsSelfAdjoint S := hS_nn.isSelfAdjoint
    have hS_spec : spectrum ℝ S ⊆ Set.Ici 0 := fun _ hr ↦ spectrum_nonneg_of_nonneg hS_nn hr
    have hg_cont : ContinuousOn g (spectrum ℝ S) := ((hψ.continuousOn hψ_nn).sqrt).mono hS_spec
    have hnorm_mem : ‖A‖ ∈ spectrum ℝ A.modulus := by
      simpa [norm_modulus] using CStarAlgebra.norm_mem_spectrum_of_nonneg A.modulus A.modulus_nonneg
    have hT_eq : T = cfc (fun t : ℝ ↦ t - c) A.modulus :=
      (cfc_sub_const_eq A.isSelfAdjoint_modulus c).symm
    have hT_sa : IsSelfAdjoint T := by
      simpa [T, ← Algebra.algebraMap_eq_smul_one] using
        A.isSelfAdjoint_modulus.sub (IsSelfAdjoint.algebraMap (E →L[ℂ] E) (.all c))
    have hgap_nn : 0 ≤ ‖A‖ - c := sub_nonneg.mpr A.numericalRadius_le_opNorm
    have hgap_T : ‖A‖ - c ∈ spectrum ℝ T := by
      rw [hT_eq, cfc_map_spectrum (ha := A.isSelfAdjoint_modulus) (hf := by fun_prop)]
      exact ⟨‖A‖, hnorm_mem, rfl⟩
    have hgap_S : ‖A‖ - c ∈ spectrum ℝ S := by
      rw [show S = CFC.abs T from rfl, CFC.abs_eq_cfc_norm T hT_sa,
        cfc_map_spectrum (ha := hT_sa) (hf := continuous_norm.continuousOn)]
      exact ⟨‖A‖ - c, hgap_T, by simpa only [Real.norm_eq_abs] using abs_of_nonneg hgap_nn⟩
    have hgap_B : g (‖A‖ - c) ∈ spectrum ℝ B := by
      rw [show B = cfc g S from rfl, cfc_map_spectrum (ha := hS_sa) (hf := hg_cont)]
      exact ⟨‖A‖ - c, hgap_S, rfl⟩
    have hinf_le : ⨅ x : Metric.sphere (0 : E) 1, ‖B (x : E)‖ ^ 2 ≤ ψ (‖A‖ - c) := by
      have hspec := iInf_norm_apply_sq_le_sq_of_mem_spectrum (cfc_predicate g S) hgap_B
      simpa only [g, Real.sq_sqrt (hψ_nn (‖A‖ - c) hgap_nn)] using hspec
    have hsuper : ψ c + ψ (‖A‖ - c) ≤ ψ ‖A‖ := by
      rcases eq_or_lt_of_le A.numericalRadius_nonneg with hc0 | hc_pos
      · have hA0 : A = 0 := A.numericalRadius_eq_zero_iff.mp hc0.symm
        rw [show c = 0 from hc0.symm, hA0, norm_zero, sub_zero, hψ.map_zero_eq_zero hψ_nn,
          add_zero]
      · obtain ⟨C, hC⟩ := hψ c hc_pos.le
        have hC_nn := hψ.const_nonneg_of_pos hψ_nn hc_pos hC
        have hstep := hC ‖A‖ (norm_nonneg A)
        rw [abs_of_nonneg hgap_nn] at hstep
        have hprod_nn : 0 ≤ C * (‖A‖ - c) := mul_nonneg hC_nn hgap_nn
        linarith
    rw [norm_cfc_modulus_of_monotoneOn A (hψ.continuousOn hψ_nn) (hψ.monotoneOn hψ_nn)
      (fun t ht ↦ hψ_nn t ht)]
    linarith

/-- **Power specialization of the superquadratic numerical-radius bound (`2 ≤ r`)**:
`A.numericalRadius ^ r + ⨅ x : Metric.sphere 0 1, ‖(CFC.abs (A.modulus - w(A) • 1) ^ (r / 2)) x‖ ^ 2
≤ ‖A‖ ^ r`. -/
theorem numericalRadius_rpow_add_iInf_le_opNorm_rpow (A : E →L[ℂ] E) {r : ℝ} (hr : 2 ≤ r) :
    A.numericalRadius ^ r +
        ⨅ x : Metric.sphere (0 : E) 1,
          ‖(CFC.abs (A.modulus - A.numericalRadius • (1 : E →L[ℂ] E)) ^ (r / 2)) (x : E)‖ ^ 2 ≤
      ‖A‖ ^ r := by
  have hψ := Real.isSuperquadratic_rpow hr
  have hψ_nn : ∀ t ≥ (0 : ℝ), 0 ≤ t ^ r := fun t ht ↦ Real.rpow_nonneg ht r
  have hbase := A.map_numericalRadius_add_iInf_le_norm_cfc_modulus hψ hψ_nn
  set S : E →L[ℂ] E := CFC.abs (A.modulus - A.numericalRadius • (1 : E →L[ℂ] E))
  have hS_nn : 0 ≤ S := CFC.abs_nonneg _
  have hcfc_rpow : cfc (fun t : ℝ ↦ √(t ^ r)) S = S ^ (r / 2) := by
    rw [CFC.rpow_eq_cfc_real hS_nn]
    refine cfc_congr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hS_nn ht
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0, mul_one_div]
  rw [hcfc_rpow] at hbase
  by_cases hE : Subsingleton E
  · have hA0 : A = 0 := Subsingleton.elim A 0
    have : IsEmpty (Metric.sphere (0 : E) 1) := ⟨fun ⟨x, hx⟩ ↦ by
      rw [Metric.mem_sphere, dist_zero_right, Subsingleton.elim x 0, norm_zero] at hx
      exact zero_ne_one hx⟩
    rw [hA0, numericalRadius_zero, norm_zero, Real.iInf_of_isEmpty, add_zero]
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hE
    rw [norm_cfc_modulus_of_monotoneOn A (hψ.continuousOn hψ_nn) (hψ.monotoneOn hψ_nn)
      (fun t ht ↦ hψ_nn t ht)] at hbase
    exact hbase

/-- **Symmetrized superquadratic numerical-radius refinement**: for any `A : E →L[ℂ] E` and
nonnegative superquadratic `ψ`, combining Kato's mixed Cauchy–Schwarz inequality with the
operator superquadratic inequality at `w(A)` yields
`ψ w(A) + (1 / 2) * ⨅ x : Metric.sphere 0 1, (‖√ψ(| |A| - w(A) 1 |) x‖ ^ 2 +
‖√ψ(| |A†| - w(A) 1 |) x‖ ^ 2) ≤ (1 / 2) * ‖cfc ψ |A| + cfc ψ |A†|‖`. -/
theorem map_numericalRadius_add_half_iInf_le_half_norm_cfc_modulus_add (A : E →L[ℂ] E)
    {ψ : ℝ → ℝ} (hψ : Real.IsSuperquadratic ψ) (hψ_nn : ∀ t ≥ 0, 0 ≤ ψ t) :
    ψ A.numericalRadius +
        (1 / 2 : ℝ) * ⨅ x : Metric.sphere (0 : E) 1,
          (‖cfc (fun t ↦ √(ψ t))
            (CFC.abs (A.modulus - A.numericalRadius • (1 : E →L[ℂ] E))) (x : E)‖ ^ 2 +
           ‖cfc (fun t ↦ √(ψ t))
            (CFC.abs ((A†).modulus - A.numericalRadius • (1 : E →L[ℂ] E))) (x : E)‖ ^ 2) ≤
      (1 / 2 : ℝ) * ‖cfc ψ A.modulus + cfc ψ (A†).modulus‖ := by
  by_cases hE : Subsingleton E
  · have hA0 : A = 0 := Subsingleton.elim A 0
    have : IsEmpty (Metric.sphere (0 : E) 1) := ⟨fun ⟨x, hx⟩ ↦ by
      rw [Metric.mem_sphere, dist_zero_right, Subsingleton.elim x 0, norm_zero] at hx
      exact zero_ne_one hx⟩
    rw [hA0, numericalRadius_zero, hψ.map_zero_eq_zero hψ_nn, Real.iInf_of_isEmpty, mul_zero,
      add_zero]
    positivity
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hE
    by_cases hA : A = 0
    · subst hA
      have hψ0 : ψ 0 = 0 := hψ.map_zero_eq_zero hψ_nn
      have hcfc0 : cfc (fun t ↦ √(ψ t)) (CFC.abs (0 : E →L[ℂ] E)) = 0 := by
        rw [CFC.abs_zero]
        calc cfc (fun t ↦ √(ψ t)) (0 : E →L[ℂ] E)
            = cfc (fun _ : ℝ ↦ (0 : ℝ)) (0 : E →L[ℂ] E) := cfc_congr fun t ht ↦ by
              rw [spectrum.zero_eq] at ht
              rw [Set.mem_singleton_iff.mp ht, hψ0, Real.sqrt_zero]
          _ = 0 := cfc_zero ℝ (0 : E →L[ℂ] E)
      have : Nonempty (Metric.sphere (0 : E) 1) := by
        obtain ⟨v, hv⟩ := exists_ne (0 : E)
        refine ⟨⟨((‖v‖ : ℂ)⁻¹) • v, ?_⟩⟩
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      simp only [numericalRadius_zero, zero_smul, sub_zero, map_zero, modulus_zero, hψ0, hcfc0,
        zero_apply, norm_zero, zero_pow two_ne_zero, add_zero, ciInf_const, mul_zero]
      positivity
    · set c : ℝ := A.numericalRadius
      have hc_pos : 0 < c := lt_of_le_of_ne A.numericalRadius_nonneg
        (Ne.symm (mt A.numericalRadius_eq_zero_iff.mp hA))
      obtain ⟨C, hC⟩ := hψ c hc_pos.le
      have hC_nn : 0 ≤ C := hψ.const_nonneg_of_pos hψ_nn hc_pos hC
      set D₁ : E →L[ℂ] E :=
        cfc (fun t ↦ √(ψ t)) (CFC.abs (A.modulus - c • (1 : E →L[ℂ] E)))
      set D₂ : E →L[ℂ] E :=
        cfc (fun t ↦ √(ψ t)) (CFC.abs ((A†).modulus - c • (1 : E →L[ℂ] E)))
      set m : ℝ := ⨅ x : Metric.sphere (0 : E) 1, (‖D₁ (x : E)‖ ^ 2 + ‖D₂ (x : E)‖ ^ 2)
      have hbdd : BddBelow (Set.range fun x : Metric.sphere (0 : E) 1 ↦
          ‖D₁ (x : E)‖ ^ 2 + ‖D₂ (x : E)‖ ^ 2) :=
        ⟨0, by rintro _ ⟨_, rfl⟩; positivity⟩
      obtain ⟨x, hx_norm, hx_tend⟩ := exists_norm_eq_one_tendsto_numericalRadius A
      have hstep : ∀ n : ℕ,
          ψ c + C * (‖⟪A (x n), x n⟫_ℂ‖ - c) + (1 / 2 : ℝ) * m ≤
            (1 / 2 : ℝ) * ‖cfc ψ A.modulus + cfc ψ (A†).modulus‖ := fun n ↦ by
        set u : E := x n
        have hu : ‖u‖ = 1 := hx_norm n
        have h1 := map_re_inner_add_cfc_le_re_inner_cfc_at A.modulus_nonneg
          (hψ.continuousOn hψ_nn) hC (x := u)
        rw [hu, one_pow, mul_one, mul_one, re_inner_cfc_abs_sub_eq_norm_cfc_sqrt_sq
          A.isSelfAdjoint_modulus c (hψ.continuousOn hψ_nn) hψ_nn u] at h1
        have h2 := map_re_inner_add_cfc_le_re_inner_cfc_at (A†).modulus_nonneg
          (hψ.continuousOn hψ_nn) hC (x := u)
        rw [hu, one_pow, mul_one, mul_one, re_inner_cfc_abs_sub_eq_norm_cfc_sqrt_sq
          (A†).isSelfAdjoint_modulus c (hψ.continuousOn hψ_nn) hψ_nn u] at h2
        have hkato := norm_inner_le_norm_rpow_modulus_mul A (t := (1 / 2 : ℝ))
          (by norm_num) u u
        have ham : ‖(A.modulus ^ (1 / 2 : ℝ)) u‖ * ‖((A†).modulus ^ (1 - 1 / 2 : ℝ)) u‖ ≤
            (1 / 2 : ℝ) * (‖(A.modulus ^ (1 / 2 : ℝ)) u‖ ^ 2 +
              ‖((A†).modulus ^ (1 - 1 / 2 : ℝ)) u‖ ^ 2) := by
          nlinarith [sq_nonneg
            (‖(A.modulus ^ (1 / 2 : ℝ)) u‖ - ‖((A†).modulus ^ (1 - 1 / 2 : ℝ)) u‖)]
        have hsq1 : ‖(A.modulus ^ (1 / 2 : ℝ)) u‖ ^ 2 = RCLike.re ⟪u, A.modulus u⟫_ℂ := by
          rw [norm_rpow_apply_sq A.modulus_nonneg (by norm_num) u,
            show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
            CFC.rpow_one A.modulus A.modulus_nonneg, inner_re_symm]
        have hsq2 : ‖((A†).modulus ^ (1 - 1 / 2 : ℝ)) u‖ ^ 2 =
            RCLike.re ⟪u, (A†).modulus u⟫_ℂ := by
          rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
            norm_rpow_apply_sq (A†).modulus_nonneg (by norm_num) u,
            show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
            CFC.rpow_one (A†).modulus (A†).modulus_nonneg, inner_re_symm]
        have hquad_ge : ‖⟪A u, u⟫_ℂ‖ ≤
            (1 / 2 : ℝ) * (RCLike.re ⟪u, A.modulus u⟫_ℂ + RCLike.re ⟪u, (A†).modulus u⟫_ℂ) := by
          rw [hsq1, hsq2] at ham
          exact hkato.trans ham
        have hC_ge : C * (‖⟪A u, u⟫_ℂ‖ - c) ≤
            C * ((1 / 2 : ℝ) * (RCLike.re ⟪u, A.modulus u⟫_ℂ + RCLike.re ⟪u, (A†).modulus u⟫_ℂ) -
              c) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right hquad_ge c) hC_nn
        have hm_le : m ≤ ‖D₁ u‖ ^ 2 + ‖D₂ u‖ ^ 2 :=
          ciInf_le hbdd ⟨u, by simpa [Metric.mem_sphere, dist_zero_right] using hu⟩
        have hrhs : RCLike.re ⟪u, cfc ψ A.modulus u⟫_ℂ + RCLike.re ⟪u, cfc ψ (A†).modulus u⟫_ℂ ≤
            ‖cfc ψ A.modulus + cfc ψ (A†).modulus‖ := by
          have hsum : RCLike.re ⟪u, cfc ψ A.modulus u⟫_ℂ +
              RCLike.re ⟪u, cfc ψ (A†).modulus u⟫_ℂ =
              RCLike.re ⟪u, (cfc ψ A.modulus + cfc ψ (A†).modulus) u⟫_ℂ := by
            rw [add_apply, inner_add_right, map_add]
          rw [hsum]
          refine (RCLike.re_le_norm _).trans <| (norm_inner_le_norm u _).trans ?_
          simpa [hu] using
            mul_le_mul_of_nonneg_left ((cfc ψ A.modulus + cfc ψ (A†).modulus).le_opNorm u)
              (norm_nonneg u)
        linarith
      have htend : Tendsto (fun n ↦ ψ c + C * (‖⟪A (x n), x n⟫_ℂ‖ - c) + (1 / 2 : ℝ) * m)
          atTop (𝓝 (ψ c + (1 / 2 : ℝ) * m)) := by
        have hlim : Tendsto (fun n ↦ ψ c + C * (‖⟪A (x n), x n⟫_ℂ‖ - c) + (1 / 2 : ℝ) * m)
            atTop (𝓝 (ψ c + C * (c - c) + (1 / 2 : ℝ) * m)) :=
          ((tendsto_const_nhds.add
            (tendsto_const_nhds.mul (hx_tend.sub tendsto_const_nhds))).add tendsto_const_nhds)
        simpa only [sub_self, mul_zero, add_zero] using hlim
      exact le_of_tendsto htend (Eventually.of_forall hstep)

/-- **Power specialization of the symmetrized superquadratic numerical-radius refinement**
(`2 ≤ r`):
`A.numericalRadius ^ r + (1 / 2) * ⨅ x : Metric.sphere 0 1,
(‖(CFC.abs (|A| - w(A) 1) ^ (r / 2)) x‖ ^ 2 + ‖(CFC.abs (|A†| - w(A) 1) ^ (r / 2)) x‖ ^ 2)
≤ (1 / 2) * ‖|A| ^ r + |A†| ^ r‖`. -/
theorem numericalRadius_rpow_add_half_iInf_le_half_norm_rpow_modulus_add (A : E →L[ℂ] E)
    {r : ℝ} (hr : 2 ≤ r) :
    A.numericalRadius ^ r +
        (1 / 2 : ℝ) * ⨅ x : Metric.sphere (0 : E) 1,
          (‖(CFC.abs (A.modulus - A.numericalRadius • (1 : E →L[ℂ] E)) ^ (r / 2)) (x : E)‖ ^ 2 +
           ‖(CFC.abs ((A†).modulus - A.numericalRadius • (1 : E →L[ℂ] E)) ^ (r / 2)) (x : E)‖ ^ 2) ≤
      (1 / 2 : ℝ) * ‖A.modulus ^ r + (A†).modulus ^ r‖ := by
  have hψ := Real.isSuperquadratic_rpow hr
  have hψ_nn : ∀ t ≥ (0 : ℝ), 0 ≤ t ^ r := fun t ht ↦ Real.rpow_nonneg ht r
  have hbase := A.map_numericalRadius_add_half_iInf_le_half_norm_cfc_modulus_add hψ hψ_nn
  have hcfc_rpow : ∀ {S : E →L[ℂ] E}, 0 ≤ S → cfc (fun t : ℝ ↦ √(t ^ r)) S = S ^ (r / 2) := by
    intro S hS
    rw [CFC.rpow_eq_cfc_real hS]
    refine cfc_congr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hS ht
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0, mul_one_div]
  rw [hcfc_rpow (CFC.abs_nonneg _), hcfc_rpow (CFC.abs_nonneg _),
    ← CFC.rpow_eq_cfc_real A.modulus_nonneg, ← CFC.rpow_eq_cfc_real (A†).modulus_nonneg] at hbase
  exact hbase

end OperatorSuperquadratic

/-! ### Two-Dimensional Strict-Improvement Witness and Negative Example -/

section Witnesses

/-- Strict improvement over Mond–Pečarić / Hölder–McCarthy on `EuclideanSpace ℂ (Fin 2)` for
`ψ t = t ^ 2`: for the orthogonal rank-one projection `P = e₀ ⊗ e₀^*` and the `45°` unit vector
`x = (e₀ + e₁) / √2`, the superquadratic dispersion term equals `1 / 4 > 0`, closing the gap
`1 / 4 + 1 / 4 = 1 / 2`. -/
theorem exists_re_inner_cfc_superquadratic_witness_finTwo :
    ∃ (P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (x : EuclideanSpace ℂ (Fin 2)),
      0 ≤ P ∧ ‖x‖ = 1 ∧ RCLike.re ⟪x, P x⟫_ℂ = 1 / 2 ∧
        0 < RCLike.re ⟪x, cfc (fun t : ℝ ↦ |t - RCLike.re ⟪x, P x⟫_ℂ| ^ 2) P x⟫_ℂ ∧
        RCLike.re ⟪x, cfc (fun t : ℝ ↦ |t - RCLike.re ⟪x, P x⟫_ℂ| ^ 2) P x⟫_ℂ = 1 / 4 ∧
        ‖cfc (fun t : ℝ ↦ √(t ^ 2)) (CFC.abs (P - (RCLike.re ⟪x, P x⟫_ℂ) • 1)) x‖ ^ 2 = 1 / 4 ∧
        (RCLike.re ⟪x, P x⟫_ℂ) ^ 2 +
            RCLike.re ⟪x, cfc (fun t : ℝ ↦ |t - RCLike.re ⟪x, P x⟫_ℂ| ^ 2) P x⟫_ℂ =
          RCLike.re ⟪x, cfc (fun t : ℝ ↦ t ^ 2) P x⟫_ℂ := by
  set e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have he₀ : ‖e₀‖ = 1 := horth.1 0
  have he₁ : ‖e₁‖ = 1 := horth.1 1
  have he₀₀ : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₀, RCLike.ofReal_one, one_pow]
  have he₁₁ : ⟪e₁, e₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₁, RCLike.ofReal_one, one_pow]
  have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := horth.2 (by decide)
  have he₁₀ : ⟪e₁, e₀⟫_ℂ = 0 := horth.2 (by decide)
  set P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₀ e₀
  have hP : 0 ≤ P := nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self e₀)
  have hPsa : IsSelfAdjoint P := (nonneg_iff_isPositive.mp hP).isSelfAdjoint
  have hP_sq : P ^ 2 = P := by
    rw [sq, mul_def]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change P (P v) = P v
    simp only [P, InnerProductSpace.rankOne_apply, inner_smul_right, he₀₀, mul_one]
  set s : ℝ := (Real.sqrt 2)⁻¹
  have hs_pos : 0 < s := by positivity
  have hs_sq : s ^ 2 = 1 / 2 := by
    dsimp only [s]
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  set x : EuclideanSpace ℂ (Fin 2) := (s : ℂ) • (e₀ + e₁)
  have hx_norm : ‖x‖ = 1 := by
    have hsum_sq : ‖e₀ + e₁‖ ^ 2 = 2 := by
      have hinner : ⟪e₀ + e₁, e₀ + e₁⟫_ℂ = 2 := by
        simp only [inner_add_left, inner_add_right, he₀₀, he₁₁, he₀₁, he₁₀]
        norm_num
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hinner]
      norm_num
    have hsum_norm : ‖e₀ + e₁‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg (e₀ + e₁)), hsum_sq]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos, hsum_norm]
    exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hxPx : RCLike.re ⟪x, P x⟫_ℂ = 1 / 2 := by
    have hPx : P x = (s : ℂ) • e₀ := by
      simp only [P, x, InnerProductSpace.rankOne_apply, inner_smul_right, inner_add_right,
        he₀₀, he₀₁, add_zero, mul_one]
    have hinner : ⟪x, P x⟫_ℂ = ((s ^ 2 : ℝ) : ℂ) := by
      rw [hPx, show x = (s : ℂ) • (e₀ + e₁) from rfl, inner_smul_left, inner_smul_right,
        inner_add_left, Complex.conj_ofReal, he₀₀, he₁₀, add_zero, mul_one, ← Complex.ofReal_mul,
        ← sq]
    rw [hinner, RCLike.re_to_complex, Complex.ofReal_re, hs_sq]
  have hcfc_sq : cfc (fun t : ℝ ↦ t ^ 2) P = P := by
    rw [cfc_pow_id P 2 hPsa, hP_sq]
  have hcfc_disp : cfc (fun t : ℝ ↦ |t - 1 / 2| ^ 2) P = (1 / 4 : ℝ) • (1 : _ →L[ℂ] _) := by
    have hfn : (fun t : ℝ ↦ |t - 1 / 2| ^ 2) = fun t : ℝ ↦ t ^ 2 - t + 1 / 4 := by
      ext t; rw [sq_abs]; ring
    rw [hfn]
    have h1 : ContinuousOn (fun t : ℝ ↦ t ^ 2 - t) (spectrum ℝ P) := by fun_prop
    have h2 : ContinuousOn (fun _ : ℝ ↦ (1 / 4 : ℝ)) (spectrum ℝ P) := continuousOn_const
    rw [cfc_add (a := P) (fun t : ℝ ↦ t ^ 2 - t) (fun _ : ℝ ↦ 1 / 4) h1 h2,
      cfc_sub (fun t : ℝ ↦ t ^ 2) (fun t : ℝ ↦ t) P (by fun_prop) continuousOn_id,
      cfc_pow_id P 2 hPsa, cfc_id' ℝ P hPsa, cfc_const (1 / 4 : ℝ) P,
      Algebra.algebraMap_eq_smul_one, hP_sq, sub_self, zero_add]
  have hdisp_re :
      RCLike.re ⟪x, cfc (fun t : ℝ ↦ |t - RCLike.re ⟪x, P x⟫_ℂ| ^ 2) P x⟫_ℂ = 1 / 4 := by
    rw [hxPx, hcfc_disp, re_inner_real_smul_right, one_def, id_apply, inner_self_eq_norm_sq,
      hx_norm, one_pow, mul_one]
  have hnorm_disp :
      ‖cfc (fun t : ℝ ↦ √(t ^ 2)) (CFC.abs (P - (RCLike.re ⟪x, P x⟫_ℂ) • 1)) x‖ ^ 2 = 1 / 4 := by
    rw [← re_inner_cfc_abs_sub_eq_norm_cfc_sqrt_sq hPsa (RCLike.re ⟪x, P x⟫_ℂ)
      (continuous_pow 2).continuousOn (fun _ _ ↦ sq_nonneg _) x, hdisp_re]
  refine ⟨P, x, hP, hx_norm, hxPx, ?_, hdisp_re, hnorm_disp, ?_⟩
  · rw [hdisp_re]; norm_num
  · rw [hdisp_re, hxPx, hcfc_sq, hxPx]; norm_num

/-- Strict non-vanishing dispersion and exact-equality witness on `EuclideanSpace ℂ (Fin 2)` for
the `w(A)`-centered superquadratic numerical-radius bounds: for `A = jordanShiftFinTwo` and
`r = 2`, `w(A) = 1 / 2`, `‖A‖ = 1`, the single-modulus and symmetrized dispersion infima both
equal `1 / 4 > 0`, and the symmetrized bound achieves exact equality
`1 / 4 + 1 / 4 = 1 / 2 < 1 = ‖A‖ ^ 2`. -/
theorem exists_numericalRadius_superquadratic_witness_finTwo :
    ∃ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      A.numericalRadius = 1 / 2 ∧ ‖A‖ = 1 ∧
        0 < ⨅ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
          ‖(CFC.abs (A.modulus - A.numericalRadius • 1) ^ ((2 : ℝ) / 2)) (x : _)‖ ^ 2 ∧
        ⨅ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
          ‖(CFC.abs (A.modulus - A.numericalRadius • 1) ^ ((2 : ℝ) / 2)) (x : _)‖ ^ 2 = 1 / 4 ∧
        (1 / 2 : ℝ) * ⨅ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
          (‖(CFC.abs (A.modulus - A.numericalRadius • 1) ^ ((2 : ℝ) / 2)) (x : _)‖ ^ 2 +
           ‖(CFC.abs ((A†).modulus - A.numericalRadius • 1) ^ ((2 : ℝ) / 2)) (x : _)‖ ^ 2) =
          1 / 4 ∧
        A.numericalRadius ^ (2 : ℝ) +
          (1 / 2 : ℝ) * ⨅ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
            (‖(CFC.abs (A.modulus - A.numericalRadius • 1) ^ ((2 : ℝ) / 2)) (x : _)‖ ^ 2 +
             ‖(CFC.abs ((A†).modulus - A.numericalRadius • 1) ^ ((2 : ℝ) / 2)) (x : _)‖ ^ 2) =
          (1 / 2 : ℝ) * ‖A.modulus ^ (2 : ℝ) + (A†).modulus ^ (2 : ℝ)‖ ∧
        (1 / 2 : ℝ) * ‖A.modulus ^ (2 : ℝ) + (A†).modulus ^ (2 : ℝ)‖ < ‖A‖ ^ (2 : ℝ) := by
  set e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have he₀ : ‖e₀‖ = 1 := horth.1 0
  have he₁ : ‖e₁‖ = 1 := horth.1 1
  have he₀₀ : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₀, RCLike.ofReal_one, one_pow]
  have he₁₁ : ⟪e₁, e₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₁, RCLike.ofReal_one, one_pow]
  set P₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₀ e₀
  set P₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₁ e₁
  have hP₀_pos : P₀.IsPositive := InnerProductSpace.isPositive_rankOne_self e₀
  have hP₁_pos : P₁.IsPositive := InnerProductSpace.isPositive_rankOne_self e₁
  have hP₀_sq : P₀ ∘L P₀ = P₀ := by
    ext v
    simp only [P₀, comp_apply, InnerProductSpace.rankOne_apply, inner_smul_right, he₀₀, mul_one]
  have hP₁_sq : P₁ ∘L P₁ = P₁ := by
    ext v
    simp only [P₁, comp_apply, InnerProductSpace.rankOne_apply, inner_smul_right, he₁₁, mul_one]
  have hJ : jordanShiftFinTwo = InnerProductSpace.rankOne ℂ e₀ e₁ := jordanShiftFinTwo_def
  have hA_adj : jordanShiftFinTwo† = InnerProductSpace.rankOne ℂ e₁ e₀ := by
    rw [hJ, InnerProductSpace.adjoint_rankOne]
  have hmod : jordanShiftFinTwo.modulus = P₁ :=
    (eq_modulus_iff.mpr ⟨hP₁_pos, by
      rw [hP₁_sq, hA_adj, hJ]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [P₁, comp_apply, InnerProductSpace.rankOne_apply, inner_smul_right, he₀₀,
        mul_one]⟩).symm
  have hmod_adj : (jordanShiftFinTwo†).modulus = P₀ :=
    (eq_modulus_iff.mpr ⟨hP₀_pos, by
      rw [hP₀_sq, adjoint_adjoint, hA_adj, hJ]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [P₀, comp_apply, InnerProductSpace.rankOne_apply, inner_smul_right, he₁₁,
        mul_one]⟩).symm
  have habs_proj : ∀ {P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)},
      P.IsPositive → P ∘L P = P →
        CFC.abs (P - (1 / 2 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) =
          (1 / 2 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    intro P hP hP2
    rw [← modulus_eq_abs]
    refine (eq_modulus_iff.mpr ⟨?_, ?_⟩).symm
    · rw [← Complex.coe_smul]
      exact isPositive_one.smul_of_nonneg (RCLike.ofReal_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
    · have hhalf_adj :
          ((1 / 2 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))† =
            (1 / 2 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
        rw [← Complex.coe_smul, map_smulₛₗ, adjoint_one, starRingEnd_apply]
        simp
      rw [map_sub, hP.isSelfAdjoint.adjoint_eq, hhalf_adj]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have hPv : P ((1 / 2 : ℝ) • v) = (1 / 2 : ℝ) • P v := by
        rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
      simp only [comp_apply, sub_apply, smul_apply, one_apply_eq_self, map_sub, hPv,
        show P (P v) = P v from congrFun (congrArg DFunLike.coe hP2) v]
      have hhalf_add : (1 / 2 : ℝ) • P v + (1 / 2 : ℝ) • P v = P v := by
        rw [← add_smul]; norm_num
      have hdiff : P v - (1 / 2 : ℝ) • P v = (1 / 2 : ℝ) • P v := by
        rw [sub_eq_iff_eq_add, hhalf_add]
      rw [hdiff]
      abel
  have habs₁ : CFC.abs (jordanShiftFinTwo.modulus - jordanShiftFinTwo.numericalRadius • 1) =
      (1 / 2 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    rw [hmod, numericalRadius_jordanShiftFinTwo]
    exact habs_proj hP₁_pos hP₁_sq
  have habs₀ : CFC.abs ((jordanShiftFinTwo†).modulus - jordanShiftFinTwo.numericalRadius • 1) =
      (1 / 2 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    rw [hmod_adj, numericalRadius_jordanShiftFinTwo]
    exact habs_proj hP₀_pos hP₀_sq
  have hhalf_nn : (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤
      (1 / 2 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    smul_nonneg (by norm_num) zero_le_one
  have hrpow_one :
      ((1 / 2 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ^
          ((2 : ℝ) / 2) =
        (1 / 2 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    rw [div_self two_ne_zero, CFC.rpow_one _ hhalf_nn]
  have hnorm_half : ∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      ‖((1 / 2 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
        (x : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 / 4 := fun x ↦ by
    have hx : ‖(x : EuclideanSpace ℂ (Fin 2))‖ = 1 := by
      have hmem := x.2
      simp only [Metric.mem_sphere, dist_zero_right] at hmem
      exact hmem
    rw [smul_apply, one_apply_eq_self, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num),
      hx, mul_one]
    norm_num
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    ⟨⟨e₀, by simpa [Metric.mem_sphere, dist_zero_right] using he₀⟩⟩
  have hinf₁ : ⨅ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      ‖(CFC.abs (jordanShiftFinTwo.modulus - jordanShiftFinTwo.numericalRadius • 1) ^
        ((2 : ℝ) / 2)) (x : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 / 4 := by
    simp only [habs₁, hrpow_one, hnorm_half, ciInf_const]
  have hinf_sym : (1 / 2 : ℝ) * ⨅ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      (‖(CFC.abs (jordanShiftFinTwo.modulus - jordanShiftFinTwo.numericalRadius • 1) ^
          ((2 : ℝ) / 2)) (x : EuclideanSpace ℂ (Fin 2))‖ ^ 2 +
       ‖(CFC.abs ((jordanShiftFinTwo†).modulus - jordanShiftFinTwo.numericalRadius • 1) ^
          ((2 : ℝ) / 2)) (x : EuclideanSpace ℂ (Fin 2))‖ ^ 2) = 1 / 4 := by
    simp only [habs₁, habs₀, hrpow_one, hnorm_half, ciInf_const]
    norm_num
  have hsum_one : P₁ + P₀ = 1 := by
    have h0 : ∀ v : EuclideanSpace ℂ (Fin 2), ⟪e₀, v⟫_ℂ = v.ofLp 0 := fun v ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [e₀]
    have h1 : ∀ v : EuclideanSpace ℂ (Fin 2), ⟪e₁, v⟫_ℂ = v.ofLp 1 := fun v ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [e₁]
    ext v i; fin_cases i <;>
      · simp only [P₁, P₀, add_apply, InnerProductSpace.rankOne_apply, h0, h1, one_apply_eq_self,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₀, e₁]
        simp
  have hP₁_rpow : P₁ ^ (2 : ℝ) = P₁ := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      CFC.rpow_natCast P₁ 2 (nonneg_iff_isPositive.mpr hP₁_pos), sq, mul_def, hP₁_sq]
  have hP₀_rpow : P₀ ^ (2 : ℝ) = P₀ := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      CFC.rpow_natCast P₀ 2 (nonneg_iff_isPositive.mpr hP₀_pos), sq, mul_def, hP₀_sq]
  have hnorm_sum : (1 / 2 : ℝ) *
      ‖jordanShiftFinTwo.modulus ^ (2 : ℝ) + (jordanShiftFinTwo†).modulus ^ (2 : ℝ)‖ = 1 / 2 := by
    rw [hmod, hmod_adj, hP₁_rpow, hP₀_rpow, hsum_one, norm_one]
    norm_num
  refine ⟨jordanShiftFinTwo, numericalRadius_jordanShiftFinTwo, norm_jordanShiftFinTwo, ?_,
    hinf₁, hinf_sym, ?_, ?_⟩
  · rw [hinf₁]; norm_num
  · rw [hinf_sym, numericalRadius_jordanShiftFinTwo, hnorm_sum]; norm_num
  · rw [hnorm_sum, norm_jordanShiftFinTwo]; norm_num

end Witnesses

end ContinuousLinearMap

namespace Real

/-- `Real.sqrt` is not superquadratic on `[0, ∞)`. -/
theorem not_isSuperquadratic_sqrt : ¬ IsSuperquadratic Real.sqrt := by
  intro h
  obtain ⟨C, hC⟩ := h 1 zero_le_one
  have h0 := hC 0 le_rfl
  have h4 := hC 4 (by norm_num)
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  norm_num at h0 h4
  linarith [Real.sqrt_nonneg 3, hsqrt4]

end Real
