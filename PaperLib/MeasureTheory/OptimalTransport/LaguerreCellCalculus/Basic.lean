module

public import PaperLib.Geometry.Euclidean.PowerDiagram
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Semi-Discrete Laguerre Potential, Affine Power Cells, and Sub-Gaussian Densities

Core objects and elementary properties for semi-discrete optimal transport on a finite-dimensional
real inner product space $E$: finite-product telescoping, positive continuous sub-Gaussian
probability densities, piecewise-affine Laguerre potentials $u_{c,y}(x) = \max_i (\langle x, y_i
\rangle + c_i)$, closed and open affine power cells $P_i(c, y)$ and $P_i^\circ(c, y)$, the
bridge to `Metric.powerCell`, cell masses $M_i$, first moments $B_i$, barycenters $b_i$,
the distinct-site set $\mathcal{Y}_N$, and the positive-mass configuration set $\Omega_N$.

## Main declarations

- `MeasureTheory.prod_sub_prod_fin`: finite-product telescoping identity over `Fin n`.
- `MeasureTheory.IsSubgaussianPositiveDensity`: predicate for positive continuous probability
  densities on $E$ dominated by a Gaussian envelope $C e^{-\alpha \|x\|^2}$.
- `MeasureTheory.IsSubgaussianPositiveDensity.integrable`,
  `MeasureTheory.IsSubgaussianPositiveDensity.integrable_norm_pow_mul`,
  `MeasureTheory.IsSubgaussianPositiveDensity.integrable_smul_id`,
  `MeasureTheory.IsSubgaussianPositiveDensity.of_strongConvexOn`: integrability of moments and
  bridge from strongly convex potentials $V$.
- `MeasureTheory.affinePowerPotential`, `MeasureTheory.affinePowerCell`,
  `MeasureTheory.openAffinePowerCell`, `MeasureTheory.distinctSites`,
  `MeasureTheory.cellMass`, `MeasureTheory.cellMoment`, `MeasureTheory.cellBarycenter`,
  `MeasureTheory.posMassConfigs`.
- `MeasureTheory.affinePowerCell_eq_powerCell`,
  `MeasureTheory.openAffinePowerCell_eq_openPowerCell`: exact bridge to `Metric.powerCell` and
  `Metric.openPowerCell`.
- `MeasureTheory.convexOn_affinePowerPotential`,
  `MeasureTheory.hasGradientAt_affinePowerPotential`,
  `MeasureTheory.volume_affinePowerCell_inter_eq_zero`,
  `MeasureTheory.map_gradient_affinePowerPotential_withDensity`: convexity, gradient on open cells,
  Lebesgue-null pairwise overlap, and semi-discrete Brenier pushforward identity.
- `MeasureTheory.continuousOn_cellMass`, `MeasureTheory.continuousOn_cellMoment`,
  `MeasureTheory.isOpen_posMassConfigs`: continuity of masses and moments on $\mathbb{R}^N \times
  \mathcal{Y}_N$ and openness of $\Omega_N$.
-/

public section

open Filter Finset Function MeasureTheory Set
open scoped ENNReal RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### Finite-Product Telescoping Identity -/

section ProductTelescope

/-- **Finite-product telescoping identity**: for any commutative ring $R$ and functions
$a, b : \mathrm{Fin}\,n \to R$,
$\prod_j a_j - \prod_j b_j = \sum_j (a_j - b_j) \left(\prod_{k < j} a_k\right)
\left(\prod_{k > j} b_k\right)$. -/
theorem prod_sub_prod_fin {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R) :
    (∏ j : Fin n, a j) - (∏ j : Fin n, b j) =
      ∑ j : Fin n,
        (a j - b j) * (∏ k ∈ Finset.univ.filter (· < j), a k) *
          (∏ k ∈ Finset.univ.filter (j < ·), b k) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hsplit :
        (∏ j : Fin m, a j.castSucc) * a (Fin.last m) -
          (∏ j : Fin m, b j.castSucc) * b (Fin.last m) =
        ((∏ j : Fin m, a j.castSucc) - (∏ j : Fin m, b j.castSucc)) * b (Fin.last m) +
          (a (Fin.last m) - b (Fin.last m)) * (∏ j : Fin m, a j.castSucc) := by
      ring
    rw [hsplit, ih (fun j ↦ a j.castSucc) (fun j ↦ b j.castSucc), Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlt :
          (∏ k ∈ Finset.univ.filter (· < j.castSucc), a k) =
            ∏ k ∈ Finset.univ.filter (· < j), a k.castSucc := by
        refine (Finset.prod_nbij (fun k ↦ k.castSucc) ?_ ?_ ?_ ?_).symm
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact Fin.castSucc_lt_castSucc_iff.mpr hk
        · intro k₁ _ k₂ _ h; exact Fin.castSucc_inj.mp h
        · intro k hk
          have hlt' : k < j.castSucc := (Finset.mem_filter.mp hk).2
          have hne : k ≠ Fin.last m := ne_of_lt (hlt'.trans (Fin.castSucc_lt_last j))
          refine ⟨k.castPred hne, ?_, Fin.castSucc_castPred k hne⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rwa [← Fin.castSucc_lt_castSucc_iff, Fin.castSucc_castPred]
        · intro k _; rfl
      have hgt :
          (∏ k ∈ Finset.univ.filter (j.castSucc < ·), b k) =
            (∏ k ∈ Finset.univ.filter (j < ·), b k.castSucc) * b (Fin.last m) := by
        have hlast : Fin.last m ∈ Finset.univ.filter (j.castSucc < ·) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last j⟩
        rw [← Finset.prod_erase_mul _ _ hlast]
        congr 1
        refine (Finset.prod_nbij (fun k ↦ k.castSucc) ?_ ?_ ?_ ?_).symm
        · intro k hk
          have hgt' : j < k := (Finset.mem_filter.mp hk).2
          exact Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last k).ne,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_castSucc_iff.mpr hgt'⟩⟩
        · intro k₁ _ k₂ _ h; exact Fin.castSucc_inj.mp h
        · intro k hk
          have hne : k ≠ Fin.last m := (Finset.mem_erase.mp hk).1
          have hgt' : j.castSucc < k := (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2
          refine ⟨k.castPred hne, ?_, Fin.castSucc_castPred k hne⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rwa [← Fin.castSucc_lt_castSucc_iff, Fin.castSucc_castPred]
        · intro k _; rfl
      rw [hlt, hgt]
      ring
    · have hlt_last :
          (∏ k ∈ Finset.univ.filter (· < Fin.last m), a k) =
            ∏ j : Fin m, a j.castSucc := by
        refine (Finset.prod_nbij (fun j : Fin m ↦ j.castSucc) ?_ ?_ ?_ ?_).symm
        · intro j _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last j⟩
        · intro j₁ _ j₂ _ h; exact Fin.castSucc_inj.mp h
        · intro k hk
          have hlt' : k < Fin.last m := (Finset.mem_filter.mp hk).2
          exact ⟨k.castPred hlt'.ne, Finset.mem_univ _, Fin.castSucc_castPred k hlt'.ne⟩
        · intro j _; rfl
      have hgt_last :
          (Finset.univ.filter (Fin.last m < ·)) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_lt]
        exact Fin.le_last k
      rw [hlt_last, hgt_last, Finset.prod_empty, mul_one]

end ProductTelescope

end MeasureTheory

namespace PaperLib.OptimalTransport

/-- On a finite-dimensional real inner product space, `x ↦ exp (-α * ‖x‖ ^ 2)` is integrable
against Lebesgue measure for every `α > 0`. -/
theorem integrable_exp_neg_mul_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {α : ℝ} (hα : 0 < α) :
    Integrable (fun x : E ↦ Real.exp (-α * ‖x‖ ^ 2)) volume := by
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := E) (b := (α : ℂ)) (show 0 < (α : ℂ).re from hα) 0 0
  have hnorm : ∀ x : E, ‖Complex.exp (-(α : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * (⟪(0 : E), x⟫ : ℂ))‖ =
      Real.exp (-α * ‖x‖ ^ 2) := fun x ↦ by
    rw [zero_mul, add_zero, Complex.norm_exp]
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sq]
  simpa only [hnorm] using hc.norm

end PaperLib.OptimalTransport

namespace MeasureTheory

/-! ### Sub-Gaussian Positive Probability Densities -/

section SubgaussianDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A probability density $f : E \to \mathbb{R}$ is a *positive continuous sub-Gaussian density* if
$f$ is continuous, strictly positive everywhere, integrates to $1$ against Lebesgue measure, and
admits a Gaussian envelope $f(x) \le C e^{-\alpha \|x\|^2}$ for constants $C, \alpha > 0$. -/
def IsSubgaussianPositiveDensity (f : E → ℝ) : Prop :=
  Continuous f ∧ (∀ x, 0 < f x) ∧ ∫ x, f x ∂volume = 1 ∧
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ x, f x ≤ C * Real.exp (-α * ‖x‖ ^ 2)

/-- Definitional unfolding of `MeasureTheory.IsSubgaussianPositiveDensity`. -/
lemma isSubgaussianPositiveDensity_def (f : E → ℝ) :
    IsSubgaussianPositiveDensity f =
      (Continuous f ∧ (∀ x, 0 < f x) ∧ ∫ x, f x ∂volume = 1 ∧
        ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ x, f x ≤ C * Real.exp (-α * ‖x‖ ^ 2)) := by
  rfl

/-- Characterization equivalence for `MeasureTheory.IsSubgaussianPositiveDensity`. -/
@[simp, grind =]
lemma isSubgaussianPositiveDensity_iff {f : E → ℝ} :
    IsSubgaussianPositiveDensity f ↔
      Continuous f ∧ (∀ x, 0 < f x) ∧ ∫ x, f x ∂volume = 1 ∧
        ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ x, f x ≤ C * Real.exp (-α * ‖x‖ ^ 2) :=
  Iff.rfl

/-- For any `k : ℕ` and `α > 0`, `x ↦ ‖x‖ ^ k * exp (-α * ‖x‖ ^ 2)` is integrable against
Lebesgue measure on a finite-dimensional real inner product space. -/
theorem integrable_norm_pow_mul_exp_neg_mul_norm_sq (k : ℕ) {α : ℝ} (hα : 0 < α) :
    Integrable (fun x : E ↦ ‖x‖ ^ k * Real.exp (-α * ‖x‖ ^ 2)) volume := by
  have hhalf : 0 < α / 2 := half_pos hα
  have hdom : Integrable (fun x : E ↦ (1 + (k.factorial : ℝ) / (α / 2) ^ k) *
      Real.exp (-(α / 2) * ‖x‖ ^ 2)) volume :=
    (PaperLib.OptimalTransport.integrable_exp_neg_mul_norm_sq hhalf).const_mul _
  have hcont : Continuous (fun x : E ↦ ‖x‖ ^ k * Real.exp (-α * ‖x‖ ^ 2)) :=
    (continuous_norm.pow k).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))
  refine Integrable.mono' hdom hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg x) k) (Real.exp_pos _).le)]
  have hu : 0 ≤ (α / 2) * ‖x‖ ^ 2 := mul_nonneg hhalf.le (sq_nonneg _)
  have hexp_ge : ((α / 2) * ‖x‖ ^ 2) ^ k / (k.factorial : ℝ) ≤
      Real.exp ((α / 2) * ‖x‖ ^ 2) := Real.pow_div_factorial_le_exp _ hu k
  have hpow_le : ‖x‖ ^ k ≤ 1 + ‖x‖ ^ (2 * k) := by
    by_cases hx : ‖x‖ ≤ 1
    · exact (pow_le_one₀ (norm_nonneg x) hx).trans
        (by linarith [pow_nonneg (norm_nonneg x) (2 * k)])
    · push Not at hx
      have h1 : ‖x‖ ^ k ≤ ‖x‖ ^ (2 * k) :=
        pow_le_pow_right₀ hx.le (Nat.le_mul_of_pos_left k two_pos)
      linarith
  have h2k : ‖x‖ ^ (2 * k) = (‖x‖ ^ 2) ^ k := by rw [← pow_mul, mul_comm]
  have hpoly : ‖x‖ ^ k ≤ (1 + (k.factorial : ℝ) / (α / 2) ^ k) *
      Real.exp ((α / 2) * ‖x‖ ^ 2) := by
    have h2 : 1 ≤ Real.exp ((α / 2) * ‖x‖ ^ 2) := Real.one_le_exp hu
    have h3 : ‖x‖ ^ (2 * k) ≤ ((k.factorial : ℝ) / (α / 2) ^ k) *
        Real.exp ((α / 2) * ‖x‖ ^ 2) := by
      rw [h2k, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hhalf k), mul_comm _ ((α / 2) ^ k),
        ← mul_pow]
      have hfac := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp hexp_ge
      linarith
    linarith
  have hsplit : Real.exp (-α * ‖x‖ ^ 2) =
      Real.exp (-(α / 2) * ‖x‖ ^ 2) * Real.exp (-(α / 2) * ‖x‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, ← mul_assoc]
  have hmul := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos (-(α / 2) * ‖x‖ ^ 2)).le
  have hcancel : Real.exp ((α / 2) * ‖x‖ ^ 2) * Real.exp (-(α / 2) * ‖x‖ ^ 2) = 1 := by
    rw [← Real.exp_add]; simp
  rw [mul_assoc, hcancel, mul_one] at hmul
  exact mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le

namespace IsSubgaussianPositiveDensity

/-- Continuity of a positive continuous sub-Gaussian probability density. -/
lemma continuous {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f) : Continuous f := hf.1

/-- Strict pointwise positivity of a positive continuous sub-Gaussian probability density. -/
lemma pos {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f) (x : E) : 0 < f x := hf.2.1 x

/-- Pointwise nonnegativity of a positive continuous sub-Gaussian probability density. -/
lemma nonneg {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f) (x : E) : 0 ≤ f x :=
  (hf.pos x).le

/-- Unit total Lebesgue integral of a positive continuous sub-Gaussian probability density. -/
lemma integral_eq_one {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f) :
    ∫ x, f x ∂volume = 1 := hf.2.2.1

/-- Every positive continuous sub-Gaussian density has finite polynomial moments of all orders. -/
theorem integrable_norm_pow_mul {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f) (k : ℕ) :
    Integrable (fun x : E ↦ ‖x‖ ^ k * f x) volume := by
  obtain ⟨C, α, hC, hα, hbound⟩ := hf.2.2.2
  refine Integrable.mono' ((integrable_norm_pow_mul_exp_neg_mul_norm_sq k hα).const_mul C)
    ((continuous_norm.pow k).mul hf.continuous).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg x) k) (hf.nonneg x))]
  have h1 := mul_le_mul_of_nonneg_left (hbound x) (pow_nonneg (norm_nonneg x) k)
  linarith

/-- Every positive continuous sub-Gaussian density is Lebesgue integrable. -/
theorem integrable {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f) :
    Integrable f volume := by
  simpa using hf.integrable_norm_pow_mul 0

/-- Every positive continuous sub-Gaussian density has finite vector first moment
`x ↦ f x • x`. -/
theorem integrable_smul_id {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f) :
    Integrable (fun x : E ↦ f x • x) volume := by
  refine Integrable.mono' (hf.integrable_norm_pow_mul 1)
    (hf.continuous.smul continuous_id).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (hf.nonneg x), pow_one, mul_comm]

/-- **Bridge from strongly convex potentials**: if $V : E \to \mathbb{R}$ is $\kappa$-strongly
convex on `Set.univ` with $\kappa > 0$, then the Gibbs density $f(x) = Z^{-1} e^{-V(x)}$ with
$Z = \int e^{-V(x)}\,dx$ satisfies `MeasureTheory.IsSubgaussianPositiveDensity`. -/
theorem of_strongConvexOn {V : E → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hV : StrongConvexOn Set.univ κ V) :
    IsSubgaussianPositiveDensity
      (fun x : E ↦ (∫ y : E, Real.exp (-V y) ∂volume)⁻¹ * Real.exp (-V x)) := by
  let φ : E → ℝ := fun x ↦ V x - (κ / 2) * ‖x‖ ^ 2
  have hφ : ConvexOn ℝ Set.univ φ := strongConvexOn_iff_convex.mp hV
  have hφ_cont : Continuous φ := continuousOn_univ.mp (hφ.continuousOn isOpen_univ)
  have hV_cont : Continuous V := by
    have heq : V = fun x ↦ φ x + (κ / 2) * ‖x‖ ^ 2 := by ext x; dsimp [φ]; ring
    rw [heq]
    exact hφ_cont.add (continuous_const.mul (continuous_norm.pow 2))
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) 1).bddAbove_image
    (continuous_abs.comp hφ_cont).continuousOn
  have hB0 : 0 ≤ B := (abs_nonneg (φ 0)).trans
    (hB (mem_image_of_mem _ (Metric.mem_closedBall_self zero_le_one)))
  let a : ℝ := B + |φ 0|
  have ha0 : 0 ≤ a := by positivity
  have hlin : ∀ x : E, φ 0 - a * (‖x‖ + 1) ≤ φ x := fun x ↦ by
    by_cases hx : ‖x‖ ≤ 1
    · have hxb : |φ x| ≤ B := hB (mem_image_of_mem _ (by simpa [dist_zero_right] using hx))
      linarith [mul_nonneg ha0 (norm_nonneg x), (abs_le.mp hxb).1, le_abs_self (φ 0)]
    · push Not at hx
      have hxpos : 0 < ‖x‖ := zero_lt_one.trans hx
      let t : ℝ := ‖x‖⁻¹
      have huK : t • x ∈ Metric.closedBall (0 : E) 1 := by
        simp only [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (by positivity : 0 ≤ t), t, inv_mul_cancel₀ hxpos.ne', le_refl]
      have hconv := hφ.2 (mem_univ (0 : E)) (mem_univ x)
        (sub_nonneg.mpr (inv_le_one_of_one_le₀ hx.le)) (by positivity : 0 ≤ t) (by ring)
      rw [smul_zero, zero_add] at hconv
      change φ (t • x) ≤ (1 - t) * φ 0 + t * φ x at hconv
      have hmul := mul_le_mul_of_nonneg_left hconv hxpos.le
      have hrhs : ‖x‖ * ((1 - t) * φ 0 + t * φ x) = (‖x‖ - 1) * φ 0 + φ x := by
        dsimp [t]; field_simp
      rw [hrhs] at hmul
      have hub : |φ (t • x)| ≤ B := hB (mem_image_of_mem _ huK)
      have h1 : -(B * ‖x‖) ≤ ‖x‖ * φ (t • x) := by nlinarith [(abs_le.mp hub).1]
      have h2 : ‖x‖ * φ 0 ≤ |φ 0| * ‖x‖ := by nlinarith [le_abs_self (φ 0)]
      linarith
  let C₀ : ℝ := Real.exp (-(φ 0 - a - a ^ 2 / κ))
  have hexp_bound : ∀ x : E, Real.exp (-V x) ≤ C₀ * Real.exp (-(κ / 4) * ‖x‖ ^ 2) := fun x ↦ by
    dsimp [C₀]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hcomp : a * ‖x‖ ≤ (κ / 4) * ‖x‖ ^ 2 + a ^ 2 / κ := by
      have hnn : 0 ≤ (κ / 4) * (‖x‖ - 2 * a / κ) ^ 2 := by positivity
      have hsq : (κ / 4) * (‖x‖ - 2 * a / κ) ^ 2 = (κ / 4) * ‖x‖ ^ 2 - a * ‖x‖ + a ^ 2 / κ := by
        field_simp; ring
      linarith
    have hVeq : V x = φ x + (κ / 2) * ‖x‖ ^ 2 := by dsimp [φ]; ring
    linarith [hlin x]
  have hint_exp : Integrable (fun x : E ↦ Real.exp (-V x)) volume := by
    refine Integrable.mono'
      ((PaperLib.OptimalTransport.integrable_exp_neg_mul_norm_sq
        (by positivity : 0 < κ / 4)).const_mul C₀)
      (Real.continuous_exp.comp hV_cont.neg).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hexp_bound x
  have hZ_pos : 0 < ∫ y : E, Real.exp (-V y) ∂volume := by
    have hball_pos : 0 < volume (Metric.ball (0 : E) 1) :=
      Metric.measure_ball_pos volume 0 one_pos
    have hball_lt_top : volume (Metric.ball (0 : E) 1) < ⊤ :=
      MeasureTheory.measure_ball_lt_top
    obtain ⟨m, _, hm_min⟩ :=
      (isCompact_closedBall (0 : E) 1).exists_isMinOn
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩
        (Real.continuous_exp.comp hV_cont.neg).continuousOn
    have hm_pos : 0 < Real.exp (-V m) := Real.exp_pos _
    have hset : ∫ y in Metric.ball (0 : E) 1, Real.exp (-V y) ∂volume ≤
        ∫ y : E, Real.exp (-V y) ∂volume :=
      setIntegral_le_integral hint_exp (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    have hconst : (volume (Metric.ball (0 : E) 1)).toReal * Real.exp (-V m) ≤
        ∫ y in Metric.ball (0 : E) 1, Real.exp (-V y) ∂volume := by
      calc
        (volume (Metric.ball (0 : E) 1)).toReal * Real.exp (-V m)
            = ∫ _ in Metric.ball (0 : E) 1, Real.exp (-V m) ∂volume := by
              rw [setIntegral_const, smul_eq_mul, Measure.real]
        _ ≤ ∫ y in Metric.ball (0 : E) 1, Real.exp (-V y) ∂volume := by
              refine setIntegral_mono_on (integrableOn_const (hs := hball_lt_top.ne))
                hint_exp.integrableOn measurableSet_ball
                fun y hy ↦ hm_min (Metric.ball_subset_closedBall hy)
    have hpos_lhs : 0 < (volume (Metric.ball (0 : E) 1)).toReal * Real.exp (-V m) :=
      mul_pos (ENNReal.toReal_pos hball_pos.ne' hball_lt_top.ne) hm_pos
    linarith
  refine ⟨continuous_const.mul (Real.continuous_exp.comp hV_cont.neg),
    fun x ↦ mul_pos (inv_pos.mpr hZ_pos) (Real.exp_pos _), ?_,
    (∫ y : E, Real.exp (-V y) ∂volume)⁻¹ * C₀, κ / 4,
    mul_pos (inv_pos.mpr hZ_pos) (Real.exp_pos _), by positivity, fun x ↦ ?_⟩
  · rw [integral_const_mul, inv_mul_cancel₀ hZ_pos.ne']
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hexp_bound x) (inv_nonneg.mpr hZ_pos.le)

end IsSubgaussianPositiveDensity

end SubgaussianDensity

/-! ### Affine Power Potential, Power Cells, Masses, Moments, and Barycenters -/

section AffinePowerCells

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The piecewise-affine Laguerre (Brenier) potential
$u_{c,y}(x) = \max_{i \in \mathrm{Fin}\,N} (\langle x, y_i \rangle + c_i)$ for $N \ge 1$. -/
def affinePowerPotential {N : ℕ} [NeZero N] (c : Fin N → ℝ) (y : Fin N → E) (x : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦ ⟪x, y i⟫ + c i

/-- Definitional unfolding of `MeasureTheory.affinePowerPotential`. -/
lemma affinePowerPotential_def {N : ℕ} [NeZero N] (c : Fin N → ℝ) (y : Fin N → E) (x : E) :
    affinePowerPotential c y x =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦ ⟪x, y i⟫ + c i := by
  rfl

/-- Each affine branch $\langle x, y_i \rangle + c_i$ is bounded above by
`affinePowerPotential c y x`. -/
lemma le_affinePowerPotential {N : ℕ} [NeZero N] (c : Fin N → ℝ) (y : Fin N → E) (x : E)
    (i : Fin N) : ⟪x, y i⟫ + c i ≤ affinePowerPotential c y x :=
  Finset.le_sup' (fun j : Fin N ↦ ⟪x, y j⟫ + c j) (Finset.mem_univ i)

/-- The closed affine power (Laguerre) cell
$P_i(c, y) = \{x \in E \mid \forall j,\, \langle x, y_i \rangle + c_i \ge
\langle x, y_j \rangle + c_j\}$. -/
def affinePowerCell {N : ℕ} (c : Fin N → ℝ) (y : Fin N → E) (i : Fin N) : Set E :=
  {x : E | ∀ j : Fin N, ⟪x, y j⟫ + c j ≤ ⟪x, y i⟫ + c i}

/-- Definitional unfolding of `MeasureTheory.affinePowerCell`. -/
lemma affinePowerCell_def {N : ℕ} (c : Fin N → ℝ) (y : Fin N → E) (i : Fin N) :
    affinePowerCell c y i = {x : E | ∀ j : Fin N, ⟪x, y j⟫ + c j ≤ ⟪x, y i⟫ + c i} := by
  rfl

/-- Membership characterization of `MeasureTheory.affinePowerCell`. -/
@[simp, grind =]
lemma mem_affinePowerCell_iff {N : ℕ} {c : Fin N → ℝ} {y : Fin N → E} {i : Fin N} {x : E} :
    x ∈ affinePowerCell c y i ↔ ∀ j : Fin N, ⟪x, y j⟫ + c j ≤ ⟪x, y i⟫ + c i :=
  Iff.rfl

/-- The open affine power (Laguerre) cell
$P_i^\circ(c, y) = \{x \in E \mid \forall j \ne i,\, \langle x, y_j \rangle + c_j <
\langle x, y_i \rangle + c_i\}$. -/
def openAffinePowerCell {N : ℕ} (c : Fin N → ℝ) (y : Fin N → E) (i : Fin N) : Set E :=
  {x : E | ∀ j : Fin N, j ≠ i → ⟪x, y j⟫ + c j < ⟪x, y i⟫ + c i}

/-- Definitional unfolding of `MeasureTheory.openAffinePowerCell`. -/
lemma openAffinePowerCell_def {N : ℕ} (c : Fin N → ℝ) (y : Fin N → E) (i : Fin N) :
    openAffinePowerCell c y i =
      {x : E | ∀ j : Fin N, j ≠ i → ⟪x, y j⟫ + c j < ⟪x, y i⟫ + c i} := by
  rfl

/-- Membership characterization of `MeasureTheory.openAffinePowerCell`. -/
@[simp, grind =]
lemma mem_openAffinePowerCell_iff {N : ℕ} {c : Fin N → ℝ} {y : Fin N → E} {i : Fin N} {x : E} :
    x ∈ openAffinePowerCell c y i ↔ ∀ j : Fin N, j ≠ i → ⟪x, y j⟫ + c j < ⟪x, y i⟫ + c i :=
  Iff.rfl

/-- **Bridge to `Metric.powerCell`**: the closed affine power cell $P_i(c, y)$ coincides with the
metric Laguerre power cell `Metric.powerCell y w i` with quadratic weights
$w_j = \|y_j\|^2 + 2 c_j$. -/
theorem affinePowerCell_eq_powerCell {N : ℕ} (c : Fin N → ℝ) (y : Fin N → E) (i : Fin N) :
    affinePowerCell c y i = Metric.powerCell y (fun j ↦ ‖y j‖ ^ 2 + 2 * c j) i := by
  ext x
  simp only [mem_affinePowerCell_iff, Metric.mem_powerCell_iff, Metric.laguerrePower_eq_norm_sub_sq]
  refine forall_congr' fun j ↦ ?_
  rw [norm_sub_sq_real x (y i), norm_sub_sq_real x (y j)]
  constructor <;> intro h <;> linarith

/-- **Bridge to `Metric.openPowerCell`**: the open affine power cell $P_i^\circ(c, y)$ coincides
with `Metric.openPowerCell y w i` with quadratic weights $w_j = \|y_j\|^2 + 2 c_j$. -/
theorem openAffinePowerCell_eq_openPowerCell {N : ℕ} (c : Fin N → ℝ) (y : Fin N → E) (i : Fin N) :
    openAffinePowerCell c y i = Metric.openPowerCell y (fun j ↦ ‖y j‖ ^ 2 + 2 * c j) i := by
  ext x
  simp only [mem_openAffinePowerCell_iff, Metric.mem_openPowerCell_iff,
    Metric.laguerrePower_eq_norm_sub_sq]
  refine forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  rw [norm_sub_sq_real x (y i), norm_sub_sq_real x (y j)]
  constructor <;> intro h <;> linarith

/-- Every open affine power cell is contained in the corresponding closed affine power cell. -/
lemma openAffinePowerCell_subset_affinePowerCell {N : ℕ} (c : Fin N → ℝ) (y : Fin N → E)
    (i : Fin N) : openAffinePowerCell c y i ⊆ affinePowerCell c y i := by
  rw [openAffinePowerCell_eq_openPowerCell, affinePowerCell_eq_powerCell]
  exact Metric.openPowerCell_subset_powerCell y _ i

/-- Adding a common constant to all intercepts leaves closed affine power cells unchanged. -/
@[simp]
lemma affinePowerCell_add_const {N : ℕ} (c : Fin N → ℝ) (y : Fin N → E) (t : ℝ) (i : Fin N) :
    affinePowerCell (fun j ↦ c j + t) y i = affinePowerCell c y i := by
  ext x; simp only [mem_affinePowerCell_iff]
  exact forall_congr' fun j ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Adding a common constant to all intercepts leaves open affine power cells unchanged. -/
@[simp]
lemma openAffinePowerCell_add_const {N : ℕ} (c : Fin N → ℝ) (y : Fin N → E) (t : ℝ) (i : Fin N) :
    openAffinePowerCell (fun j ↦ c j + t) y i = openAffinePowerCell c y i := by
  ext x; simp only [mem_openAffinePowerCell_iff]
  exact forall_congr' fun j ↦ imp_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Every closed affine power cell is closed. -/
theorem isClosed_affinePowerCell {N : ℕ} (c : Fin N → ℝ) (y : Fin N → E) (i : Fin N) :
    IsClosed (affinePowerCell c y i) := by
  rw [affinePowerCell_eq_powerCell]; exact Metric.isClosed_powerCell y _ i

/-- Every open affine power cell is open. -/
theorem isOpen_openAffinePowerCell {N : ℕ} (c : Fin N → ℝ) (y : Fin N → E) (i : Fin N) :
    IsOpen (openAffinePowerCell c y i) := by
  rw [openAffinePowerCell_eq_openPowerCell]; exact Metric.isOpen_openPowerCell y _ i

/-- Every closed affine power cell is convex. -/
theorem convex_affinePowerCell {N : ℕ} (c : Fin N → ℝ) (y : Fin N → E) (i : Fin N) :
    Convex ℝ (affinePowerCell c y i) := by
  rw [affinePowerCell_eq_powerCell]; exact Metric.convex_powerCell y _ i

/-- Open affine power cells of distinct indices are disjoint. -/
theorem disjoint_openAffinePowerCell {N : ℕ} (c : Fin N → ℝ) (y : Fin N → E) {i j : Fin N}
    (hij : i ≠ j) : Disjoint (openAffinePowerCell c y i) (openAffinePowerCell c y j) := by
  rw [openAffinePowerCell_eq_openPowerCell, openAffinePowerCell_eq_openPowerCell]
  exact Metric.disjoint_openPowerCell y _ hij

/-- For $N \ge 1$, the closed affine power cells cover the entire space $E$. -/
theorem iUnion_affinePowerCell {N : ℕ} [NeZero N] (c : Fin N → ℝ) (y : Fin N → E) :
    ⋃ i : Fin N, affinePowerCell c y i = Set.univ := by
  simp_rw [affinePowerCell_eq_powerCell]
  exact Metric.iUnion_powerCell y _

/-- On `affinePowerCell c y i`, the Laguerre potential equals `⟪x, y i⟫ + c i`. -/
lemma affinePowerPotential_eq_of_mem_affinePowerCell {N : ℕ} [NeZero N] {c : Fin N → ℝ}
    {y : Fin N → E} {i : Fin N} {x : E} (hx : x ∈ affinePowerCell c y i) :
    affinePowerPotential c y x = ⟪x, y i⟫ + c i :=
  le_antisymm (Finset.sup'_le _ _ fun j _ ↦ mem_affinePowerCell_iff.mp hx j)
    (le_affinePowerPotential c y x i)

/-- The piecewise-affine Laguerre potential `affinePowerPotential c y` is convex on `Set.univ`. -/
theorem convexOn_affinePowerPotential {N : ℕ} [NeZero N] (c : Fin N → ℝ) (y : Fin N → E) :
    ConvexOn ℝ Set.univ (affinePowerPotential c y) := by
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
  rw [affinePowerPotential_def]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  have hlin : ⟪a • x + b • z, y i⟫ + c i = a * (⟪x, y i⟫ + c i) + b * (⟪z, y i⟫ + c i) := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    linear_combination c i * hab.symm
  rw [hlin, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_affinePowerPotential c y x i) ha)
    (mul_le_mul_of_nonneg_left (le_affinePowerPotential c y z i) hb)

/-- The piecewise-affine Laguerre potential is Lipschitz with constant `max_i ‖y i‖`. -/
theorem abs_affinePowerPotential_sub_le {N : ℕ} [NeZero N] (c : Fin N → ℝ) (y : Fin N → E)
    (x z : E) :
    |affinePowerPotential c y x - affinePowerPotential c y z| ≤
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦ ‖y i‖) * ‖x - z‖ := by
  set M := Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦ ‖y i‖
  have hstep : ∀ u v : E, affinePowerPotential c y u - affinePowerPotential c y v ≤ M * ‖u - v‖ :=
    fun u v ↦ by
      rw [sub_le_iff_le_add, affinePowerPotential_def]
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have h1 : ⟪u, y i⟫ + c i - (⟪v, y i⟫ + c i) = ⟪u - v, y i⟫ := by
        rw [inner_sub_left]; ring
      have h2 : ⟪u - v, y i⟫ ≤ ‖u - v‖ * ‖y i‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm (u - v) (y i))
      have h3 : ‖y i‖ ≤ M := Finset.le_sup' (fun j : Fin N ↦ ‖y j‖) (Finset.mem_univ i)
      have h4 : ⟪v, y i⟫ + c i ≤ affinePowerPotential c y v := le_affinePowerPotential c y v i
      nlinarith [norm_nonneg (u - v)]
  rw [abs_le]
  refine ⟨?_, hstep x z⟩
  have h := hstep z x
  rw [norm_sub_rev] at h
  linarith

/-- On the open affine power cell $P_i^\circ(c, y)$, the Laguerre potential $u_{c,y}$ is
differentiable with gradient equal to $y_i$. -/
theorem hasGradientAt_affinePowerPotential [CompleteSpace E] {N : ℕ} [NeZero N]
    (c : Fin N → ℝ) (y : Fin N → E) {i : Fin N} {x : E} (hx : x ∈ openAffinePowerCell c y i) :
    HasGradientAt (affinePowerPotential c y) (y i) x := by
  have hev : affinePowerPotential c y =ᶠ[𝓝 x] fun z : E ↦ ⟪z, y i⟫ + c i := by
    filter_upwards [(isOpen_openAffinePowerCell c y i).mem_nhds hx] with z hz
    exact affinePowerPotential_eq_of_mem_affinePowerCell
      (openAffinePowerCell_subset_affinePowerCell c y i hz)
  have hlin : HasFDerivAt (fun z : E ↦ ⟪z, y i⟫ + c i) (innerSL ℝ (y i)) x := by
    have h1 : (fun z : E ↦ ⟪z, y i⟫ + c i) = fun z : E ↦ (innerSL ℝ (y i)) z + c i := by
      ext z; simp [innerSL_apply_apply, real_inner_comm]
    rw [h1]
    exact (innerSL ℝ (y i)).hasFDerivAt.add_const (c i)
  exact (hasGradientAt_iff_hasFDerivAt.mpr hlin).congr_of_eventuallyEq hev

/-- The open set $\mathcal{Y}_N = \{y \in E^N \mid \forall i \ne j,\, y_i \ne y_j\}$ of pairwise
distinct site configurations. -/
def distinctSites (N : ℕ) (E : Type*) : Set (Fin N → E) :=
  {y : Fin N → E | Function.Injective y}

/-- Definitional unfolding of `MeasureTheory.distinctSites`. -/
lemma distinctSites_def (N : ℕ) (E : Type*) :
    distinctSites N E = {y : Fin N → E | Function.Injective y} := by
  rfl

/-- Membership characterization of `MeasureTheory.distinctSites`. -/
@[simp, grind =]
lemma mem_distinctSites_iff {N : ℕ} {X : Type*} {y : Fin N → X} :
    y ∈ distinctSites N X ↔ Function.Injective y :=
  Iff.rfl

/-- For a Hausdorff space $X$, the set `distinctSites N X` of pairwise distinct $N$-tuples is
open. -/
theorem isOpen_distinctSites (N : ℕ) (X : Type*) [TopologicalSpace X] [T2Space X] :
    IsOpen (distinctSites N X) := by
  have heq : distinctSites N X =
      ⋂ p ∈ (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2),
        {y : Fin N → X | y p.1 ≠ y p.2} := by
    ext y
    simp only [mem_distinctSites_iff, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_ofPred_eq, Function.Injective]
    exact ⟨fun h p hp hEq ↦ hp (h hEq), fun h i j hEq ↦ by_contra fun hne ↦ h (i, j) hne hEq⟩
  rw [heq]
  exact isOpen_biInter_finset fun p _ ↦
    isOpen_ne_fun (continuous_apply p.1) (continuous_apply p.2)

/-- For distinct sites $y_i \ne y_j$, the interior of `affinePowerCell c y i` coincides with
`openAffinePowerCell c y i`. -/
theorem interior_affinePowerCell_eq_openAffinePowerCell {N : ℕ} (c : Fin N → ℝ) {y : Fin N → E}
    (hy : y ∈ distinctSites N E) (i : Fin N) :
    interior (affinePowerCell c y i) = openAffinePowerCell c y i := by
  refine subset_antisymm ?_
    (interior_maximal (openAffinePowerCell_subset_affinePowerCell c y i)
      (isOpen_openAffinePowerCell c y i))
  intro x hx j hji
  have hmem : x ∈ affinePowerCell c y i := interior_subset hx
  have hle : ⟪x, y j⟫ + c j ≤ ⟪x, y i⟫ + c i := mem_affinePowerCell_iff.mp hmem j
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hnhds : affinePowerCell c y i ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hne : y j - y i ≠ 0 := sub_ne_zero.mpr (hy.ne hji)
  have hnorm_pos : 0 < ‖y j - y i‖ := norm_pos_iff.mpr hne
  let t : ℝ := r / (2 * ‖y j - y i‖)
  have ht_pos : 0 < t := div_pos hr_pos (mul_pos two_pos hnorm_pos)
  have hx' : x + t • (y j - y i) ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    dsimp [t]
    have heq_mul : r / (2 * ‖y j - y i‖) * ‖y j - y i‖ = r / 2 := by
      field_simp [hnorm_pos.ne']
    linarith
  have hmem' := mem_affinePowerCell_iff.mp (hball hx') j
  have hcalc : ⟪x + t • (y j - y i), y j⟫ + c j - (⟪x + t • (y j - y i), y i⟫ + c i) =
      t * ‖y j - y i‖ ^ 2 := by
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hdiff : ⟪y j - y i, y j⟫ - ⟪y j - y i, y i⟫ = ‖y j - y i‖ ^ 2 := by
      rw [← inner_sub_right, real_inner_self_eq_norm_sq]
    nlinarith [heq]
  have hpos : 0 < t * ‖y j - y i‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hnorm_pos)
  linarith

end AffinePowerCells

/-! ### Measure-Theoretic Cell Masses, Moments, Barycenters, and Continuity -/

section CellMeasures

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Any hyperplane `{x : E | ⟪x, v⟫ = a}` with `v ≠ 0` has Lebesgue measure zero. -/
theorem volume_setOf_inner_eq_zero {v : E} (hv : v ≠ 0) (a : ℝ) :
    volume {x : E | ⟪x, v⟫ = a} = 0 := by
  let x₀ : E := (a / ‖v‖ ^ 2) • v
  have hx₀ : ⟪x₀, v⟫ = a := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact div_mul_cancel₀ a (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))
  let H : AffineSubspace ℝ E := AffineSubspace.mk' x₀ (ℝ ∙ v)ᗮ
  have hH_eq : (H : Set E) = {x : E | ⟪x, v⟫ = a} := by
    ext x
    simp only [H, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
      Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, hx₀,
      Set.mem_ofPred_eq, sub_eq_zero]
  rw [← hH_eq]
  refine Measure.addHaar_affineSubspace volume H ?_
  intro htop
  have hmem : v ∈ (ℝ ∙ v)ᗮ := by
    have hdir : H.direction = ⊤ := by rw [htop]; simp
    have : v ∈ H.direction := hdir.symm ▸ Submodule.mem_top
    simpa [H] using this
  have h0 : ⟪v, v⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hmem
  exact hv (inner_self_eq_zero.mp h0)

/-- When $y_i \ne y_j$, the facet $P_i(c, y) \cap P_j(c, y)$ lies in a proper hyperplane and hence
has Lebesgue measure zero. -/
theorem volume_affinePowerCell_inter_eq_zero {N : ℕ} (c : Fin N → ℝ) {y : Fin N → E}
    {i j : Fin N} (hy : y i ≠ y j) :
    volume (affinePowerCell c y i ∩ affinePowerCell c y j) = 0 := by
  have hsub : affinePowerCell c y i ∩ affinePowerCell c y j ⊆
      {x : E | ⟪x, y i - y j⟫ = c j - c i} := fun x ⟨hi, hj⟩ ↦ by
    have h1 := mem_affinePowerCell_iff.mp hi j
    have h2 := mem_affinePowerCell_iff.mp hj i
    rw [Set.mem_ofPred_eq, inner_sub_right]
    linarith
  exact measure_mono_null hsub (volume_setOf_inner_eq_zero (sub_ne_zero.mpr hy) (c j - c i))

/-- When $y \in \mathcal{Y}_N$, the boundary complement $E \setminus \bigcup_i P_i^\circ(c, y)$
has Lebesgue measure zero. -/
theorem volume_compl_iUnion_openAffinePowerCell_eq_zero {N : ℕ} [NeZero N] (c : Fin N → ℝ)
    {y : Fin N → E} (hy : y ∈ distinctSites N E) :
    volume (⋃ i : Fin N, openAffinePowerCell c y i)ᶜ = 0 := by
  have hsub : (⋃ i : Fin N, openAffinePowerCell c y i)ᶜ ⊆
      ⋃ (i : Fin N) (j : Fin N) (_ : i ≠ j), {x : E | ⟪x, y i - y j⟫ = c j - c i} := by
    intro x hx
    obtain ⟨i, hi⟩ : ∃ i : Fin N, x ∈ affinePowerCell c y i := by
      have h := iUnion_affinePowerCell c y
      exact Set.mem_iUnion.mp (h.symm ▸ Set.mem_univ x)
    have hnot : x ∉ openAffinePowerCell c y i := fun hopen ↦
      hx (Set.mem_iUnion.mpr ⟨i, hopen⟩)
    simp only [mem_openAffinePowerCell_iff, not_forall, not_lt] at hnot
    obtain ⟨j, hji, hge⟩ := hnot
    have hle := mem_affinePowerCell_iff.mp hi j
    refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hji.symm, ?_⟩⟩⟩
    rw [Set.mem_ofPred_eq, inner_sub_right]
    linarith
  refine measure_mono_null hsub ?_
  refine measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ measure_iUnion_null fun hij ↦ ?_
  exact volume_setOf_inner_eq_zero (sub_ne_zero.mpr (hy.ne hij)) (c j - c i)

/-- The mass $M_i(c, y) = \int_{P_i(c, y)} f(x)\,dx$ of the $i$-th affine power cell under density
$f$. -/
noncomputable def cellMass (f : E → ℝ) {N : ℕ} (c : Fin N → ℝ) (y : Fin N → E) (i : Fin N) : ℝ :=
  ∫ x in affinePowerCell c y i, f x ∂volume

/-- Definitional unfolding of `MeasureTheory.cellMass`. -/
lemma cellMass_def (f : E → ℝ) {N : ℕ} (c : Fin N → ℝ) (y : Fin N → E) (i : Fin N) :
    cellMass f c y i = ∫ x in affinePowerCell c y i, f x ∂volume := by
  rfl

/-- The first moment $B_i(c, y) = \int_{P_i(c, y)} f(x)\, x\,dx$ of the $i$-th affine power cell
under density $f$. -/
noncomputable def cellMoment (f : E → ℝ) {N : ℕ} (c : Fin N → ℝ) (y : Fin N → E) (i : Fin N) : E :=
  ∫ x in affinePowerCell c y i, f x • x ∂volume

/-- Definitional unfolding of `MeasureTheory.cellMoment`. -/
lemma cellMoment_def (f : E → ℝ) {N : ℕ} (c : Fin N → ℝ) (y : Fin N → E) (i : Fin N) :
    cellMoment f c y i = ∫ x in affinePowerCell c y i, f x • x ∂volume := by
  rfl

/-- The barycenter $b_i(c, y) = M_i(c, y)^{-1} B_i(c, y)$ of the $i$-th affine power cell, guarded
to return $0$ when $M_i(c, y) = 0$. -/
noncomputable def cellBarycenter (f : E → ℝ) {N : ℕ} (c : Fin N → ℝ) (y : Fin N → E)
    (i : Fin N) : E :=
  if cellMass f c y i = 0 then 0 else (cellMass f c y i)⁻¹ • cellMoment f c y i

/-- Definitional unfolding of `MeasureTheory.cellBarycenter`. -/
lemma cellBarycenter_def (f : E → ℝ) {N : ℕ} (c : Fin N → ℝ) (y : Fin N → E) (i : Fin N) :
    cellBarycenter f c y i =
      if cellMass f c y i = 0 then 0 else (cellMass f c y i)⁻¹ • cellMoment f c y i := by
  rfl

/-- When the cell mass is nonzero, `cellBarycenter` equals `(cellMass f c y i)⁻¹ • cellMoment`. -/
lemma cellBarycenter_of_cellMass_ne_zero {f : E → ℝ} {N : ℕ} {c : Fin N → ℝ} {y : Fin N → E}
    {i : Fin N} (hm : cellMass f c y i ≠ 0) :
    cellBarycenter f c y i = (cellMass f c y i)⁻¹ • cellMoment f c y i := by
  simp [cellBarycenter_def, hm]

/-- Shifting all intercepts by a common constant leaves `cellMass` unchanged. -/
@[simp]
lemma cellMass_add_const (f : E → ℝ) {N : ℕ} (c : Fin N → ℝ) (y : Fin N → E) (t : ℝ) (i : Fin N) :
    cellMass f (fun j ↦ c j + t) y i = cellMass f c y i := by
  simp [cellMass_def]

/-- Shifting all intercepts by a common constant leaves `cellMoment` unchanged. -/
@[simp]
lemma cellMoment_add_const (f : E → ℝ) {N : ℕ} (c : Fin N → ℝ) (y : Fin N → E) (t : ℝ)
    (i : Fin N) : cellMoment f (fun j ↦ c j + t) y i = cellMoment f c y i := by
  simp [cellMoment_def]

/-- Cell masses are nonnegative for a nonnegative density. -/
lemma cellMass_nonneg {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f) {N : ℕ}
    (c : Fin N → ℝ) (y : Fin N → E) (i : Fin N) : 0 ≤ cellMass f c y i :=
  setIntegral_nonneg (isClosed_affinePowerCell c y i).measurableSet fun x _ ↦ hf.nonneg x

/-- For distinct sites $y \in \mathcal{Y}_N$, `cellMass f c y i` equals the integral of `f` over
the open affine power cell $P_i^\circ(c, y)$. -/
lemma cellMass_eq_setIntegral_openAffinePowerCell {f : E → ℝ} {N : ℕ} (c : Fin N → ℝ)
    {y : Fin N → E} (hy : y ∈ distinctSites N E) (i : Fin N) :
    cellMass f c y i = ∫ x in openAffinePowerCell c y i, f x ∂volume := by
  rw [cellMass_def]
  refine setIntegral_congr_set ?_
  refine (ae_eq_set.mpr ⟨?_, measure_mono_null (Set.sdiff_eq_empty.mpr
    (openAffinePowerCell_subset_affinePowerCell c y i) ▸ Set.Subset.rfl) measure_empty⟩)
  have hsub : affinePowerCell c y i \ openAffinePowerCell c y i ⊆
      ⋃ (j : Fin N) (_ : j ≠ i), {x : E | ⟪x, y i - y j⟫ = c j - c i} := by
    intro x ⟨hmem, hnot⟩
    simp only [mem_openAffinePowerCell_iff, not_forall, not_lt] at hnot
    obtain ⟨j, hji, hge⟩ := hnot
    have hle := mem_affinePowerCell_iff.mp hmem j
    refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hji, ?_⟩⟩
    rw [Set.mem_ofPred_eq, inner_sub_right]
    linarith
  exact measure_mono_null hsub (measure_iUnion_null fun j ↦ measure_iUnion_null fun hji ↦
    volume_setOf_inner_eq_zero (sub_ne_zero.mpr (hy.ne hji.symm)) (c j - c i))

/-- For distinct sites $y \in \mathcal{Y}_N$, `cellMass f c y i > 0` if and only if the open
affine power cell $P_i^\circ(c, y)$ is nonempty. -/
theorem cellMass_pos_iff_nonempty_openAffinePowerCell {f : E → ℝ}
    (hf : IsSubgaussianPositiveDensity f) {N : ℕ} (c : Fin N → ℝ) {y : Fin N → E}
    (hy : y ∈ distinctSites N E) (i : Fin N) :
    0 < cellMass f c y i ↔ (openAffinePowerCell c y i).Nonempty := by
  rw [cellMass_eq_setIntegral_openAffinePowerCell c hy i]
  constructor
  · intro hpos
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, setIntegral_empty] at hpos
    exact lt_irrefl 0 hpos
  · intro hne
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun x ↦ hf.nonneg x) hf.integrable.integrableOn]
    have hsupp : Function.support f = Set.univ := by
      ext x; simp [(hf.pos x).ne']
    rw [hsupp, Set.univ_inter]
    exact (isOpen_openAffinePowerCell c y i).measure_pos volume hne

/-- For distinct sites $y \in \mathcal{Y}_N$ with $N \ge 1$, the cell masses sum to $1$. -/
theorem sum_cellMass_eq_one {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f) {N : ℕ} [NeZero N]
    (c : Fin N → ℝ) {y : Fin N → E} (hy : y ∈ distinctSites N E) :
    ∑ i : Fin N, cellMass f c y i = 1 := by
  simp_rw [cellMass_eq_setIntegral_openAffinePowerCell c hy]
  rw [← integral_iUnion_fintype (fun i ↦ (isOpen_openAffinePowerCell c y i).measurableSet)
    (fun i j hij ↦ disjoint_openAffinePowerCell c y hij) (fun _ ↦ hf.integrable.integrableOn)]
  have hae : (⋃ i : Fin N, openAffinePowerCell c y i : Set E) =ᵐ[volume] Set.univ := by
    rw [ae_eq_set]
    exact ⟨measure_mono_null (Set.sdiff_eq_empty.mpr (Set.subset_univ _) ▸ Set.Subset.rfl)
      measure_empty,
      by simpa [Set.sdiff_eq, Set.univ_inter] using
        volume_compl_iUnion_openAffinePowerCell_eq_zero c hy⟩
  rw [setIntegral_congr_set hae, setIntegral_univ, hf.integral_eq_one]

/-- **Semi-discrete Brenier pushforward identity**: for $y \in \mathcal{Y}_N$ and a positive
continuous sub-Gaussian density $f$ with associated probability measure $\rho = f\,dx$, the
pushforward of $\rho$ by $\nabla u_{c,y}$ is the discrete measure
$\sum_i M_i(c, y)\,\delta_{y_i}$. -/
theorem map_gradient_affinePowerPotential_withDensity {f : E → ℝ}
    (hf : IsSubgaussianPositiveDensity f) {N : ℕ} [NeZero N] (c : Fin N → ℝ) {y : Fin N → E}
    (hy : y ∈ distinctSites N E) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).map
        (gradient (affinePowerPotential c y)) =
      ∑ i : Fin N, ENNReal.ofReal (cellMass f c y i) • Measure.dirac (y i) := by
  classical
  set ρ : Measure E := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
  have hgrad_ae : ∀ᵐ x ∂volume, x ∈ ⋃ i : Fin N, openAffinePowerCell c y i := by
    rw [ae_iff]
    exact volume_compl_iUnion_openAffinePowerCell_eq_zero c hy
  let g : E → E := fun x ↦ ∑ i : Fin N, (openAffinePowerCell c y i).indicator (fun _ ↦ y i) x
  have hg_meas : Measurable g :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.indicator (isOpen_openAffinePowerCell c y i).measurableSet
  have hgrad_meas : AEMeasurable (gradient (affinePowerPotential c y)) ρ := by
    refine ⟨g, hg_meas, ?_⟩
    have hρ_ac : ρ ≪ volume := withDensity_absolutelyContinuous volume _
    refine hρ_ac.ae_eq ?_
    filter_upwards [hgrad_ae] with x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    rw [(hasGradientAt_affinePowerPotential c y hi).gradient]
    dsimp [g]
    symm
    rw [Finset.sum_eq_single i]
    · exact Set.indicator_of_mem hi _
    · intro j _ hji
      have hj : x ∉ openAffinePowerCell c y j := fun hxj ↦
        Set.disjoint_left.mp (disjoint_openAffinePowerCell c y hji) hxj hi
      exact Set.indicator_of_notMem hj _
    · intro hni; exact (hni (Finset.mem_univ _)).elim
  have hsum_apply : ∀ (t : Finset (Fin N)) (μ : Fin N → Measure E) (s : Set E),
      (∑ i ∈ t, μ i) s = ∑ i ∈ t, μ i s := fun t μ s ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]
  ext s hs
  rw [Measure.map_apply_of_aemeasurable hgrad_meas hs, hsum_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  have hpiece : ∀ i : Fin N,
      openAffinePowerCell c y i ∩ gradient (affinePowerPotential c y) ⁻¹' s =
        if y i ∈ s then openAffinePowerCell c y i else ∅ := fun i ↦ by
    ext x
    split_ifs with hys
    · simp only [Set.mem_inter_iff, Set.mem_preimage, and_iff_left_iff_imp]
      intro hx; rwa [(hasGradientAt_affinePowerPotential c y hx).gradient]
    · simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_and]
      intro hx; rwa [(hasGradientAt_affinePowerPotential c y hx).gradient]
  have hρ_pre : ρ (gradient (affinePowerPotential c y) ⁻¹' s) =
      ∑ i : Fin N, ρ (openAffinePowerCell c y i ∩ gradient (affinePowerPotential c y) ⁻¹' s) := by
    have hdisj : Pairwise (Disjoint on fun i : Fin N ↦
        openAffinePowerCell c y i ∩ gradient (affinePowerPotential c y) ⁻¹' s) :=
      fun i j hij ↦ (disjoint_openAffinePowerCell c y hij).mono Set.inter_subset_left
        Set.inter_subset_left
    have hmeas_piece : ∀ i : Fin N, MeasurableSet
        (openAffinePowerCell c y i ∩ gradient (affinePowerPotential c y) ⁻¹' s) := fun i ↦ by
      rw [hpiece i]
      split_ifs
      · exact (isOpen_openAffinePowerCell c y i).measurableSet
      · exact MeasurableSet.empty
    have hfin : ∑ i : Fin N, ρ (openAffinePowerCell c y i ∩
        gradient (affinePowerPotential c y) ⁻¹' s) =
        ρ (⋃ i ∈ (Finset.univ : Finset (Fin N)),
          openAffinePowerCell c y i ∩ gradient (affinePowerPotential c y) ⁻¹' s) := by
      rw [measure_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) (fun i _ ↦ hmeas_piece i)]
    rw [hfin]
    have hρ_ac : ρ ≪ volume := withDensity_absolutelyContinuous volume _
    refine measure_congr ?_
    filter_upwards [hρ_ac.ae_le hgrad_ae] with x hx
    constructor
    · intro hxs
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_biUnion (Finset.mem_univ i) ⟨hi, hxs⟩
    · intro hmem
      obtain ⟨i, _, _, hxs⟩ := Set.mem_iUnion₂.mp hmem
      exact hxs
  rw [hρ_pre]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hpiece i]
  split_ifs with hys
  · rw [Set.indicator_of_mem hys, Pi.one_apply, mul_one,
      withDensity_apply _ (isOpen_openAffinePowerCell c y i).measurableSet,
      cellMass_eq_setIntegral_openAffinePowerCell c hy i,
      ← ofReal_integral_eq_lintegral_ofReal hf.integrable.integrableOn
        (Eventually.of_forall fun x ↦ hf.nonneg x)]
  · simp [Set.indicator_of_notMem hys]

/-- The open configuration space
$\Omega_N = \{(c, y) \in \mathbb{R}^N \times \mathcal{Y}_N \mid \forall i,\, M_i(c, y) > 0\}$. -/
def posMassConfigs (f : E → ℝ) (N : ℕ) : Set ((Fin N → ℝ) × (Fin N → E)) :=
  {p | p.2 ∈ distinctSites N E ∧ ∀ i : Fin N, 0 < cellMass f p.1 p.2 i}

/-- Definitional unfolding of `MeasureTheory.posMassConfigs`. -/
lemma posMassConfigs_def (f : E → ℝ) (N : ℕ) :
    posMassConfigs f N = {p | p.2 ∈ distinctSites N E ∧ ∀ i : Fin N, 0 < cellMass f p.1 p.2 i} := by
  rfl

/-- Membership characterization of `MeasureTheory.posMassConfigs`. -/
@[simp, grind =]
lemma mem_posMassConfigs_iff {f : E → ℝ} {N : ℕ} {p : (Fin N → ℝ) × (Fin N → E)} :
    p ∈ posMassConfigs f N ↔ p.2 ∈ distinctSites N E ∧ ∀ i : Fin N, 0 < cellMass f p.1 p.2 i :=
  Iff.rfl

/-- Helper: indicator functions of `affinePowerCell p.1 p.2 i` converge pointwise away from the
null boundary as `p → (c, y)` for `y ∈ distinctSites N E`. -/
lemma tendsto_indicator_affinePowerCell {N : ℕ} {c : Fin N → ℝ} {y : Fin N → E}
    (hy : y ∈ distinctSites N E) (i : Fin N) {G : Type*} [NormedAddCommGroup G]
    (g : E → G) :
    ∀ᵐ x ∂volume, Tendsto (fun p : (Fin N → ℝ) × (Fin N → E) ↦
        (affinePowerCell p.1 p.2 i).indicator g x)
      (𝓝 (c, y)) (𝓝 ((affinePowerCell c y i).indicator g x)) := by
  have hnull : volume (⋃ (j : Fin N) (_ : j ≠ i), {x : E | ⟪x, y i - y j⟫ = c j - c i}) = 0 :=
    measure_iUnion_null fun j ↦ measure_iUnion_null fun hji ↦
      volume_setOf_inner_eq_zero (sub_ne_zero.mpr (hy.ne hji.symm)) (c j - c i)
  have hae : ∀ᵐ x ∂volume, ∀ j : Fin N, j ≠ i → ⟪x, y j⟫ + c j ≠ ⟪x, y i⟫ + c i := by
    rw [ae_iff]
    refine measure_mono_null ?_ hnull
    intro x hx
    simp only [Set.mem_ofPred_eq, not_forall, Classical.not_not] at hx
    obtain ⟨j, hji, heq⟩ := hx
    refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hji, ?_⟩⟩
    rw [Set.mem_ofPred_eq, inner_sub_right]
    linarith
  filter_upwards [hae] with x hx
  by_cases hmem : x ∈ affinePowerCell c y i
  · have hopen : ∀ j : Fin N, j ≠ i → ⟪x, y j⟫ + c j < ⟪x, y i⟫ + c i := fun j hji ↦
      lt_of_le_of_ne (mem_affinePowerCell_iff.mp hmem j) (hx j hji)
    have hev : ∀ᶠ p : (Fin N → ℝ) × (Fin N → E) in 𝓝 (c, y), x ∈ affinePowerCell p.1 p.2 i := by
      have hall : ∀ j : Fin N, ∀ᶠ p : (Fin N → ℝ) × (Fin N → E) in 𝓝 (c, y),
          ⟪x, p.2 j⟫ + p.1 j ≤ ⟪x, p.2 i⟫ + p.1 i := fun j ↦ by
        by_cases hji : j = i
        · subst hji; exact Eventually.of_forall fun _ ↦ le_rfl
        · have hcont : Continuous fun p : (Fin N → ℝ) × (Fin N → E) ↦
              (⟪x, p.2 i⟫ + p.1 i) - (⟪x, p.2 j⟫ + p.1 j) :=
            ((continuous_const.inner ((continuous_apply i).comp continuous_snd)).add
              ((continuous_apply i).comp continuous_fst)).sub
            ((continuous_const.inner ((continuous_apply j).comp continuous_snd)).add
              ((continuous_apply j).comp continuous_fst))
          have hpos : 0 < (⟪x, y i⟫ + c i) - (⟪x, y j⟫ + c j) := sub_pos.mpr (hopen j hji)
          filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds hpos] with p hp
          linarith
      filter_upwards [Filter.eventually_all.mpr hall] with p hp j
      exact hp j
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with p hp
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hp]
  · simp only [mem_affinePowerCell_iff, not_forall, not_le] at hmem
    obtain ⟨j, hj⟩ := hmem
    have hcont : Continuous fun p : (Fin N → ℝ) × (Fin N → E) ↦
        (⟪x, p.2 j⟫ + p.1 j) - (⟪x, p.2 i⟫ + p.1 i) :=
      ((continuous_const.inner ((continuous_apply j).comp continuous_snd)).add
        ((continuous_apply j).comp continuous_fst)).sub
      ((continuous_const.inner ((continuous_apply i).comp continuous_snd)).add
        ((continuous_apply i).comp continuous_fst))
    have hev : ∀ᶠ p : (Fin N → ℝ) × (Fin N → E) in 𝓝 (c, y), x ∉ affinePowerCell p.1 p.2 i := by
      filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds (sub_pos.mpr hj)] with p hp hpi
      have := mem_affinePowerCell_iff.mp hpi j
      linarith
    have hnot : x ∉ affinePowerCell c y i := fun h ↦
      (not_le_of_gt hj) (mem_affinePowerCell_iff.mp h j)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with p hp
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hp]

/-- For a positive continuous sub-Gaussian density $f$, the cell mass $(c, y) \mapsto M_i(c, y)$ is
continuous on $\mathbb{R}^N \times \mathcal{Y}_N$. -/
theorem continuousOn_cellMass {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f) (N : ℕ)
    (i : Fin N) :
    ContinuousOn (fun p : (Fin N → ℝ) × (Fin N → E) ↦ cellMass f p.1 p.2 i)
      (Set.univ ×ˢ distinctSites N E) := by
  rintro ⟨c, y⟩ ⟨_, hy⟩
  refine ContinuousAt.continuousWithinAt ?_
  have hpt : ∀ p : (Fin N → ℝ) × (Fin N → E),
      cellMass f p.1 p.2 i = ∫ x, (affinePowerCell p.1 p.2 i).indicator f x ∂volume := fun p ↦ by
    rw [cellMass_def, integral_indicator (isClosed_affinePowerCell p.1 p.2 i).measurableSet]
  have hmeas : ∀ᶠ p : (Fin N → ℝ) × (Fin N → E) in 𝓝 (c, y),
      AEStronglyMeasurable (fun x ↦ (affinePowerCell p.1 p.2 i).indicator f x) volume :=
    Eventually.of_forall fun p ↦
      hf.continuous.aestronglyMeasurable.indicator
        (isClosed_affinePowerCell p.1 p.2 i).measurableSet
  have hbd : ∀ᶠ p : (Fin N → ℝ) × (Fin N → E) in 𝓝 (c, y), ∀ᵐ x ∂volume,
      ‖(affinePowerCell p.1 p.2 i).indicator f x‖ ≤ f x :=
    Eventually.of_forall fun p ↦ Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ affinePowerCell p.1 p.2 i
      · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (hf.nonneg x)]
      · rw [Set.indicator_of_notMem hx, norm_zero]; exact hf.nonneg x
  rw [ContinuousAt, hpt (c, y)]
  simp_rw [hpt]
  exact tendsto_integral_filter_of_dominated_convergence f hmeas hbd hf.integrable
    (tendsto_indicator_affinePowerCell hy i f)

/-- For a positive continuous sub-Gaussian density $f$, the first moment
$(c, y) \mapsto B_i(c, y)$ is continuous on $\mathbb{R}^N \times \mathcal{Y}_N$. -/
theorem continuousOn_cellMoment {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f) (N : ℕ)
    (i : Fin N) :
    ContinuousOn (fun p : (Fin N → ℝ) × (Fin N → E) ↦ cellMoment f p.1 p.2 i)
      (Set.univ ×ˢ distinctSites N E) := by
  rintro ⟨c, y⟩ ⟨_, hy⟩
  refine ContinuousAt.continuousWithinAt ?_
  have hpt : ∀ p : (Fin N → ℝ) × (Fin N → E),
      cellMoment f p.1 p.2 i =
        ∫ x, (affinePowerCell p.1 p.2 i).indicator (fun z ↦ f z • z) x ∂volume := fun p ↦ by
    rw [cellMoment_def, integral_indicator (isClosed_affinePowerCell p.1 p.2 i).measurableSet]
  have hmeas : ∀ᶠ p : (Fin N → ℝ) × (Fin N → E) in 𝓝 (c, y),
      AEStronglyMeasurable (fun x ↦ (affinePowerCell p.1 p.2 i).indicator (fun z ↦ f z • z) x)
        volume :=
    Eventually.of_forall fun p ↦
      (hf.continuous.smul continuous_id).aestronglyMeasurable.indicator
        (isClosed_affinePowerCell p.1 p.2 i).measurableSet
  have hbd : ∀ᶠ p : (Fin N → ℝ) × (Fin N → E) in 𝓝 (c, y), ∀ᵐ x ∂volume,
      ‖(affinePowerCell p.1 p.2 i).indicator (fun z ↦ f z • z) x‖ ≤ ‖x‖ ^ 1 * f x :=
    Eventually.of_forall fun p ↦ Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ affinePowerCell p.1 p.2 i
      · rw [Set.indicator_of_mem hx, norm_smul, Real.norm_of_nonneg (hf.nonneg x), pow_one,
          mul_comm]
      · rw [Set.indicator_of_notMem hx, norm_zero]
        exact mul_nonneg (pow_nonneg (norm_nonneg x) 1) (hf.nonneg x)
  rw [ContinuousAt, hpt (c, y)]
  simp_rw [hpt]
  exact tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ ‖x‖ ^ 1 * f x) hmeas hbd (hf.integrable_norm_pow_mul 1)
    (tendsto_indicator_affinePowerCell hy i fun z ↦ f z • z)

/-- The positive-mass configuration set $\Omega_N$ is open in $\mathbb{R}^N \times E^N$. -/
theorem isOpen_posMassConfigs {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f) (N : ℕ) :
    IsOpen (posMassConfigs f N) := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨c, y⟩ ⟨hy, hpos⟩
  have hopenY : IsOpen (Set.univ ×ˢ distinctSites N E : Set ((Fin N → ℝ) × (Fin N → E))) :=
    isOpen_univ.prod (isOpen_distinctSites N E)
  have hY_nhds : (Set.univ ×ˢ distinctSites N E : Set ((Fin N → ℝ) × (Fin N → E))) ∈ 𝓝 (c, y) :=
    hopenY.mem_nhds ⟨Set.mem_univ c, hy⟩
  have hmass_nhds : ∀ i : Fin N, ∀ᶠ p : (Fin N → ℝ) × (Fin N → E) in 𝓝 (c, y),
      0 < cellMass f p.1 p.2 i := fun i ↦ by
    have hcontAt : ContinuousAt (fun p : (Fin N → ℝ) × (Fin N → E) ↦ cellMass f p.1 p.2 i) (c, y) :=
      (continuousOn_cellMass hf N i).continuousAt hY_nhds
    exact hcontAt.eventually (Ioi_mem_nhds (hpos i))
  filter_upwards [hY_nhds, Filter.eventually_all.mpr hmass_nhds] with p hpY hpm
  exact ⟨hpY.2, hpm⟩

end CellMeasures

end MeasureTheory
