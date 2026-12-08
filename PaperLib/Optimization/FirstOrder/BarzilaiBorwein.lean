module

public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import Mathlib.Analysis.Normed.Lp.PiLp

import PaperLib.Optimization.FirstOrder.HeavyBall
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-!
# Barzilai–Borwein Quasi-Newton Step Sizes

Coordinate-free variational foundations, spectral Rayleigh-quotient brackets, Q-linear convergence
theory, and quadratic sharpness witnesses for the Barzilai–Borwein (BB1/long and BB2/short)
two-point quasi-Newton gradient step sizes over arbitrary real inner product spaces:

1. **BB step sizes and variational secant optimality (`Optimization.bbStepLong`,
   `Optimization.bbStepShort`)**: long step size `α₁(s, y) = ‖s‖ ^ 2 / ⟪s, y⟫_ℝ` and short step
   size `α₂(s, y) = ⟪s, y⟫_ℝ / ‖y‖ ^ 2`, zero/sign/scale laws, positivity under strict curvature
   `0 < ⟪s, y⟫_ℝ`, Cauchy–Schwarz ordering `bbStepShort s y ≤ bbStepLong s y`, and exact
   least-squares optimality for the secant (`(1 / α) • s - y`) and inverse secant (`α • y - s`)
   residuals.
2. **Spectral bracket (`Optimization.bbStep_mem_Icc`)**: for `μ`-strongly convex (`μ > 0`) and
   `L`-smooth potentials, Baillon–Haddad gradient cocoercivity and strong gradient monotonicity
   confine both BB step sizes to `[1 / L, 1 / μ]` (`1 / L ≤ α₂ ≤ α₁ ≤ 1 / μ`) whenever `x ≠ z`.
3. **Gradient and BB sequences (`Optimization.gradStepSeq`, `Optimization.bbLongState`,
   `Optimization.bbLongSeq`, `Optimization.bbLongStep`, `Optimization.bbShortState`,
   `Optimization.bbShortSeq`, `Optimization.bbShortStep`)**: Nesterov step-norm contraction,
   Q-linear convergence at rate `1 - μ / L` for variable step sizes in `[1 / L, 2 / (μ + L)]`,
   Q-linear convergence of `bbLongSeq` and `bbShortSeq` at rate `L / μ - 1` in the
   well-conditioned regime `L < 2 * μ`, and two-step exact convergence when `μ = L`.
4. **Anisotropic quadratic witness (`Optimization.bb_anisotropic_quadratic_witness`)**: explicit
   `EuclideanSpace ℝ (Fin 2)` witness exhibiting strict interior ordering, sharpness of both
   spectral endpoints `1 / L` and `1 / μ`, non-monotone second-step error growth when `L > 2 * μ`,
   and finite three-step termination.

## Main declarations

- **Step sizes & variational laws**: `Optimization.bbStepLong` (`_def`, `_zero_left`, `_zero_right`,
  `_neg`, `_smul`, `_pos`, `_minimizes_secant`), `Optimization.bbStepShort` (`_def`, `_zero_left`,
  `_zero_right`, `_neg`, `_smul`, `_pos`, `_le_bbStepLong`, `_minimizes_invSecant`).
- **Spectral bracket**: `Optimization.one_div_le_bbStepLong`, `Optimization.bbStepLong_le_one_div`,
  `Optimization.one_div_le_bbStepShort`, `Optimization.bbStepShort_le_one_div`,
  `Optimization.bbStep_mem_Icc`.
- **Sequences & convergence**: `Optimization.gradStepSeq` (`_def`, `_zero`, `_succ`),
  `Optimization.bbLongState` (`_def`, `_zero`, `_succ`), `Optimization.bbLongSeq` (`_def`, `_zero`,
  `_one`, `_succ`, `_eq_gradStepSeq`), `Optimization.bbLongStep` (`_def`, `_zero`, `_succ`),
  `Optimization.bbShortState` (`_def`, `_zero`, `_succ`), `Optimization.bbShortSeq` (`_def`,
  `_zero`, `_one`, `_succ`, `_eq_gradStepSeq`), `Optimization.bbShortStep` (`_def`, `_zero`,
  `_succ`), `Optimization.norm_gradStep_sub_sq_le_nesterov`,
  `Optimization.norm_gradStep_sub_sq_le_ratio`, `Optimization.norm_gradStep_sub_le_ratio`,
  `Optimization.norm_gradStepSeq_sub_le`, `Optimization.tendsto_gradStepSeq`,
  `Optimization.norm_bbLongSeq_sub_le`, `Optimization.tendsto_bbLongSeq`,
  `Optimization.norm_bbShortSeq_sub_le`, `Optimization.tendsto_bbShortSeq`,
  `Optimization.grad_eq_smul_sub_of_strongConvex_eq_smooth`,
  `Optimization.bbLongSeq_eq_of_strongConvex_eq_smooth`,
  `Optimization.bbShortSeq_eq_of_strongConvex_eq_smooth`.
- **Witness**: `Optimization.bb_anisotropic_quadratic_witness`.
-/

@[expose] public section

namespace Optimization

open Filter Set
open scoped InnerProductSpace RealInnerProductSpace

/-! ### 1. Barzilai–Borwein Step Sizes and Variational Secant Optimality -/

section BBStepSizes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Long Barzilai–Borwein (BB1) step size `‖s‖ ^ 2 / ⟪s, y⟫_ℝ` associated with displacement `s`
and gradient difference `y` (following totalized real division `· / 0 = 0`). -/
noncomputable def bbStepLong (s y : E) : ℝ :=
  ‖s‖ ^ 2 / ⟪s, y⟫_ℝ

/-- Short Barzilai–Borwein (BB2) step size `⟪s, y⟫_ℝ / ‖y‖ ^ 2` associated with displacement `s`
and gradient difference `y` (following totalized real division `· / 0 = 0`). -/
noncomputable def bbStepShort (s y : E) : ℝ :=
  ⟪s, y⟫_ℝ / ‖y‖ ^ 2

/-- Definitional unfolding of `Optimization.bbStepLong`. -/
theorem bbStepLong_def (s y : E) :
    bbStepLong s y = ‖s‖ ^ 2 / ⟪s, y⟫_ℝ := rfl

/-- Definitional unfolding of `Optimization.bbStepShort`. -/
theorem bbStepShort_def (s y : E) :
    bbStepShort s y = ⟪s, y⟫_ℝ / ‖y‖ ^ 2 := rfl

/-- Zero left displacement gives `bbStepLong 0 y = 0`. -/
@[simp, grind =]
theorem bbStepLong_zero_left (y : E) : bbStepLong 0 y = 0 := by
  simp [bbStepLong_def]

/-- Zero right gradient difference gives `bbStepLong s 0 = 0`. -/
@[simp, grind =]
theorem bbStepLong_zero_right (s : E) : bbStepLong s 0 = 0 := by
  simp [bbStepLong_def]

/-- Zero left displacement gives `bbStepShort 0 y = 0`. -/
@[simp, grind =]
theorem bbStepShort_zero_left (y : E) : bbStepShort 0 y = 0 := by
  simp [bbStepShort_def]

/-- Zero right gradient difference gives `bbStepShort s 0 = 0`. -/
@[simp, grind =]
theorem bbStepShort_zero_right (s : E) : bbStepShort s 0 = 0 := by
  simp [bbStepShort_def]

/-- Simultaneous sign negation invariance of `Optimization.bbStepLong`. -/
theorem bbStepLong_neg (s y : E) : bbStepLong (-s) (-y) = bbStepLong s y := by
  simp [bbStepLong_def]

/-- Simultaneous sign negation invariance of `Optimization.bbStepShort`. -/
theorem bbStepShort_neg (s y : E) : bbStepShort (-s) (-y) = bbStepShort s y := by
  simp [bbStepShort_def]

/-- Simultaneous nonzero scalar scaling invariance of `Optimization.bbStepLong`. -/
theorem bbStepLong_smul {c : ℝ} (hc : c ≠ 0) (s y : E) :
    bbStepLong (c • s) (c • y) = bbStepLong s y := by
  rw [bbStepLong_def, bbStepLong_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hc)

/-- Simultaneous nonzero scalar scaling invariance of `Optimization.bbStepShort`. -/
theorem bbStepShort_smul {c : ℝ} (hc : c ≠ 0) (s y : E) :
    bbStepShort (c • s) (c • y) = bbStepShort s y := by
  rw [bbStepShort_def, bbStepShort_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hc)

/-- Strict positivity of `Optimization.bbStepLong` under the strict curvature condition
`0 < ⟪s, y⟫_ℝ`. -/
theorem bbStepLong_pos {s y : E} (h : 0 < ⟪s, y⟫_ℝ) : 0 < bbStepLong s y := by
  have hs : s ≠ 0 := fun hs0 ↦ by simp [hs0] at h
  have hs2 : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs)
  rw [bbStepLong_def]
  exact div_pos hs2 h

/-- Strict positivity of `Optimization.bbStepShort` under the strict curvature condition
`0 < ⟪s, y⟫_ℝ`. -/
theorem bbStepShort_pos {s y : E} (h : 0 < ⟪s, y⟫_ℝ) : 0 < bbStepShort s y := by
  have hy : y ≠ 0 := fun hy0 ↦ by simp [hy0] at h
  have hy2 : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
  rw [bbStepShort_def]
  exact div_pos h hy2

/-- Cauchy–Schwarz ordering `bbStepShort s y ≤ bbStepLong s y` whenever `0 ≤ ⟪s, y⟫_ℝ`. -/
theorem bbStepShort_le_bbStepLong {s y : E} (h : 0 ≤ ⟪s, y⟫_ℝ) :
    bbStepShort s y ≤ bbStepLong s y := by
  rcases h.eq_or_lt with h0 | hpos
  · simp [bbStepShort_def, bbStepLong_def, ← h0]
  · have hy : y ≠ 0 := fun hy0 ↦ by simp [hy0] at hpos
    have hy2 : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
    have hcs : ⟪s, y⟫_ℝ ^ 2 ≤ ‖s‖ ^ 2 * ‖y‖ ^ 2 := by
      have h1 : ⟪s, y⟫_ℝ ≤ ‖s‖ * ‖y‖ := real_inner_le_norm s y
      have hsq := sq_le_sq₀ hpos.le (mul_nonneg (norm_nonneg s) (norm_nonneg y)) |>.mpr h1
      simpa only [mul_pow] using hsq
    rw [bbStepShort_def, bbStepLong_def, div_le_div_iff₀ hy2 hpos]
    linarith

private lemma norm_smul_sub_sq (σ : ℝ) (u v : E) :
    ‖σ • u - v‖ ^ 2 = σ ^ 2 * ‖u‖ ^ 2 - 2 * (σ * ⟪u, v⟫_ℝ) + ‖v‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]

private lemma sq_sub_sq_min {a : ℝ} (ha : 0 < a) (b σ : ℝ) :
    (b / a) ^ 2 * a - 2 * ((b / a) * b) ≤ σ ^ 2 * a - 2 * (σ * b) := by
  have hnn : 0 ≤ a * (σ - b / a) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
  have hid :
      a * (σ - b / a) ^ 2 =
        (σ ^ 2 * a - 2 * (σ * b)) - ((b / a) ^ 2 * a - 2 * ((b / a) * b)) := by
    field_simp [ha.ne']
    ring
  linarith

/-- Variational secant optimality of `Optimization.bbStepLong`: `(1 / bbStepLong s y) • s` is the
closest scalar multiple of `s` to `y` in squared norm, minimizing `‖(1 / α) • s - y‖ ^ 2` over all
`α : ℝ`. -/
theorem bbStepLong_minimizes_secant (s y : E) (α : ℝ) :
    ‖(1 / bbStepLong s y) • s - y‖ ^ 2 ≤ ‖(1 / α) • s - y‖ ^ 2 := by
  by_cases hs : s = 0
  · subst hs; simp
  · have hs2 : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs)
    by_cases hsy : ⟪s, y⟫_ℝ = 0
    · have hbb0 : bbStepLong s y = 0 := by simp [bbStepLong_def, hsy]
      rw [hbb0, div_zero, norm_smul_sub_sq, norm_smul_sub_sq, hsy]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero,
        sub_zero, zero_add, le_add_iff_nonneg_left]
      positivity
    · have hinv : 1 / bbStepLong s y = ⟪s, y⟫_ℝ / ‖s‖ ^ 2 := by
        rw [bbStepLong_def, one_div, inv_div]
      rw [hinv, norm_smul_sub_sq, norm_smul_sub_sq]
      linarith [sq_sub_sq_min hs2 ⟪s, y⟫_ℝ (1 / α)]

/-- Variational inverse-secant optimality of `Optimization.bbStepShort`: `bbStepShort s y • y` is
the closest scalar multiple of `y` to `s` in squared norm, minimizing `‖α • y - s‖ ^ 2` over all
`α : ℝ`. -/
theorem bbStepShort_minimizes_invSecant (s y : E) (α : ℝ) :
    ‖bbStepShort s y • y - s‖ ^ 2 ≤ ‖α • y - s‖ ^ 2 := by
  by_cases hy : y = 0
  · subst hy; simp
  · have hy2 : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
    rw [bbStepShort_def, norm_smul_sub_sq, norm_smul_sub_sq]
    simp only [real_inner_comm s y]
    linarith [sq_sub_sq_min hy2 ⟪s, y⟫_ℝ α]

end BBStepSizes

/-! ### 2. Spectral Bracket for Strongly Convex Smooth Potentials -/

section SpectralBracket

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma convexOn_of_strongConvexOn {μ : ℝ} {f : E → ℝ} (hμ : 0 ≤ μ)
    (hf : StrongConvexOn Set.univ μ f) : ConvexOn ℝ Set.univ f := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := hf.2 hx hy ha hb hab
  have hnn : 0 ≤ μ / 2 * a * b * ‖x - y‖ ^ 2 := by positivity
  simp only [smul_eq_mul] at h ⊢
  linarith

/-- Smoothness lower bound `1 / L ≤ bbStepShort (x - z) (g x - g z)` for a convex `L`-smooth
potential (`0 < L`) under strict directional curvature `0 < ⟪g x - g z, x - z⟫_ℝ`. -/
theorem one_div_le_bbStepShort {L : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {x z : E} (hinner : 0 < ⟪g x - g z, x - z⟫_ℝ) :
    1 / L ≤ bbStepShort (x - z) (g x - g z) := by
  have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound
    hL hf hsmooth.hasFDerivAt hsmooth.apply_le_add_inner_add_div_norm_sq x z
  have hy : g x - g z ≠ 0 := fun hy0 ↦ by simp [hy0] at hinner
  have hy2 : 0 < ‖g x - g z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
  have hcomm : ⟪x - z, g x - g z⟫_ℝ = ⟪g x - g z, x - z⟫_ℝ := real_inner_comm _ _
  rw [bbStepShort_def, hcomm, div_le_div_iff₀ hL hy2]
  linarith

/-- Smoothness lower bound `1 / L ≤ bbStepLong (x - z) (g x - g z)` for a convex `L`-smooth
potential (`0 < L`) under strict directional curvature `0 < ⟪g x - g z, x - z⟫_ℝ`. -/
theorem one_div_le_bbStepLong {L : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {x z : E} (hinner : 0 < ⟪g x - g z, x - z⟫_ℝ) :
    1 / L ≤ bbStepLong (x - z) (g x - g z) := by
  have hshort := one_div_le_bbStepShort hL hf hsmooth hinner
  have hle := bbStepShort_le_bbStepLong (s := x - z) (y := g x - g z)
    (by rw [real_inner_comm]; exact hinner.le)
  exact hshort.trans hle

/-- Strong-convexity upper bound `bbStepLong (x - z) (g x - g z) ≤ 1 / μ` for a `μ`-strongly
convex differentiable potential (`0 < μ`) at distinct points `x ≠ z`. -/
theorem bbStepLong_le_one_div {μ : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    (hd : ∀ u : E, HasFDerivAt f (innerSL ℝ (g u)) u) {x z : E} (hxz : x ≠ z) :
    bbStepLong (x - z) (g x - g z) ≤ 1 / μ := by
  have hmono := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hf hd x z
  have hs : x - z ≠ 0 := sub_ne_zero.mpr hxz
  have hs2 : 0 < ‖x - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs)
  have hinner : 0 < ⟪x - z, g x - g z⟫_ℝ := by
    rw [real_inner_comm]
    exact lt_of_lt_of_le (mul_pos hμ hs2) hmono
  rw [bbStepLong_def, div_le_div_iff₀ hinner hμ]
  rw [real_inner_comm] at hmono
  linarith

/-- Strong-convexity upper bound `bbStepShort (x - z) (g x - g z) ≤ 1 / μ` for a `μ`-strongly
convex differentiable potential (`0 < μ`) at distinct points `x ≠ z`. -/
theorem bbStepShort_le_one_div {μ : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    (hd : ∀ u : E, HasFDerivAt f (innerSL ℝ (g u)) u) {x z : E} (hxz : x ≠ z) :
    bbStepShort (x - z) (g x - g z) ≤ 1 / μ := by
  have hmono := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hf hd x z
  have hs : x - z ≠ 0 := sub_ne_zero.mpr hxz
  have hs2 : 0 < ‖x - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs)
  have hinner : 0 < ⟪x - z, g x - g z⟫_ℝ := by
    rw [real_inner_comm]
    exact lt_of_lt_of_le (mul_pos hμ hs2) hmono
  exact (bbStepShort_le_bbStepLong hinner.le).trans (bbStepLong_le_one_div hμ hf hd hxz)

/-- Combined spectral bracket for `μ`-strongly convex (`0 < μ`) and `L`-smooth potentials at
distinct points `x ≠ z`: strict curvature `0 < ⟪g x - g z, x - z⟫_ℝ`, distinct gradients
`g x ≠ g z`, and
`1 / L ≤ bbStepShort (x - z) (g x - g z) ≤ bbStepLong (x - z) (g x - g z) ≤ 1 / μ`. -/
theorem bbStep_mem_Icc {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {x z : E} (hxz : x ≠ z) :
    0 < ⟪g x - g z, x - z⟫_ℝ ∧
      g x ≠ g z ∧
      1 / L ≤ bbStepShort (x - z) (g x - g z) ∧
      bbStepShort (x - z) (g x - g z) ≤ bbStepLong (x - z) (g x - g z) ∧
      bbStepLong (x - z) (g x - g z) ≤ 1 / μ := by
  have hnt : Nontrivial E := ⟨⟨x, z, hxz⟩⟩
  have hL : 0 < L := lt_of_lt_of_le hμ (hf.le_of_hasLipschitzGrad hsmooth)
  have hmono := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hf hsmooth.hasFDerivAt x z
  have hs2 : 0 < ‖x - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxz))
  have hinner : 0 < ⟪g x - g z, x - z⟫_ℝ := lt_of_lt_of_le (mul_pos hμ hs2) hmono
  have hgnz : g x ≠ g z := fun hgx ↦ by simp [hgx] at hinner
  have hconv : ConvexOn ℝ Set.univ f := convexOn_of_strongConvexOn hμ.le hf
  have hshort_lo := one_div_le_bbStepShort hL hconv hsmooth hinner
  have hord := bbStepShort_le_bbStepLong (s := x - z) (y := g x - g z)
    (by rw [real_inner_comm]; exact hinner.le)
  have hlong_hi := bbStepLong_le_one_div hμ hf hsmooth.hasFDerivAt hxz
  exact ⟨hinner, hgnz, hshort_lo, hord, hlong_hi⟩

end SpectralBracket

/-! ### 3. Gradient and Barzilai–Borwein Sequences and Q-Linear Convergence -/

section SequencesAndConvergence

section SeqDefs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Variable-step gradient descent sequence `x_{k+1} = x_k - α_k • g(x_k)` initialized at `x₀`. -/
def gradStepSeq (g : E → E) (α : ℕ → ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => gradStepSeq g α x₀ k - α k • g (gradStepSeq g α x₀ k)

/-- Definitional unfolding of `Optimization.gradStepSeq`. -/
theorem gradStepSeq_def (g : E → E) (α : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    gradStepSeq g α x₀ k = match k with
      | 0 => x₀
      | j + 1 => gradStepSeq g α x₀ j - α j • g (gradStepSeq g α x₀ j) := by
  cases k <;> rfl

/-- Base case `k = 0` of `Optimization.gradStepSeq`. -/
@[simp, grind =]
theorem gradStepSeq_zero (g : E → E) (α : ℕ → ℝ) (x₀ : E) :
    gradStepSeq g α x₀ 0 = x₀ := rfl

/-- Inductive step `k + 1` of `Optimization.gradStepSeq`. -/
@[simp, grind =]
theorem gradStepSeq_succ (g : E → E) (α : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    gradStepSeq g α x₀ (k + 1) =
      gradStepSeq g α x₀ k - α k • g (gradStepSeq g α x₀ k) := rfl

end SeqDefs

section BBSeqDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- State-pair sequence `(x_{k+1}, x_k)` generated by the long Barzilai–Borwein (BB1) method
from initial point `x₀` and initial step size `α₀`. -/
noncomputable def bbLongState (g : E → E) (α₀ : ℝ) (x₀ : E) : ℕ → E × E
  | 0 => (x₀ - α₀ • g x₀, x₀)
  | k + 1 =>
    let p := bbLongState g α₀ x₀ k
    let α := bbStepLong (p.1 - p.2) (g p.1 - g p.2)
    (p.1 - α • g p.1, p.1)

/-- Definitional unfolding of `Optimization.bbLongState`. -/
theorem bbLongState_def (g : E → E) (α₀ : ℝ) (x₀ : E) (k : ℕ) :
    bbLongState g α₀ x₀ k = match k with
      | 0 => (x₀ - α₀ • g x₀, x₀)
      | j + 1 =>
        let p := bbLongState g α₀ x₀ j
        let α := bbStepLong (p.1 - p.2) (g p.1 - g p.2)
        (p.1 - α • g p.1, p.1) := by
  cases k <;> rfl

/-- Base case `k = 0` of `Optimization.bbLongState`. -/
@[simp, grind =]
theorem bbLongState_zero (g : E → E) (α₀ : ℝ) (x₀ : E) :
    bbLongState g α₀ x₀ 0 = (x₀ - α₀ • g x₀, x₀) := rfl

/-- Inductive step `k + 1` of `Optimization.bbLongState`. -/
@[simp, grind =]
theorem bbLongState_succ (g : E → E) (α₀ : ℝ) (x₀ : E) (k : ℕ) :
    bbLongState g α₀ x₀ (k + 1) =
      let p := bbLongState g α₀ x₀ k
      let α := bbStepLong (p.1 - p.2) (g p.1 - g p.2)
      (p.1 - α • g p.1, p.1) := rfl

/-- The `k`-th iterate `x_k` of the long Barzilai–Borwein (BB1) method. -/
noncomputable def bbLongSeq (g : E → E) (α₀ : ℝ) (x₀ : E) (k : ℕ) : E :=
  (bbLongState g α₀ x₀ k).2

/-- Definitional unfolding of `Optimization.bbLongSeq`. -/
theorem bbLongSeq_def (g : E → E) (α₀ : ℝ) (x₀ : E) (k : ℕ) :
    bbLongSeq g α₀ x₀ k = (bbLongState g α₀ x₀ k).2 := rfl

/-- Step-size sequence `(α_k)` generated by the long Barzilai–Borwein (BB1) method. -/
noncomputable def bbLongStep (g : E → E) (α₀ : ℝ) (x₀ : E) : ℕ → ℝ
  | 0 => α₀
  | k + 1 =>
    let p := bbLongState g α₀ x₀ k
    bbStepLong (p.1 - p.2) (g p.1 - g p.2)

/-- Definitional unfolding of `Optimization.bbLongStep`. -/
theorem bbLongStep_def (g : E → E) (α₀ : ℝ) (x₀ : E) (k : ℕ) :
    bbLongStep g α₀ x₀ k = match k with
      | 0 => α₀
      | j + 1 =>
        let p := bbLongState g α₀ x₀ j
        bbStepLong (p.1 - p.2) (g p.1 - g p.2) := by
  cases k <;> rfl

/-- Base case `k = 0` of `Optimization.bbLongSeq`. -/
@[simp, grind =]
theorem bbLongSeq_zero (g : E → E) (α₀ : ℝ) (x₀ : E) :
    bbLongSeq g α₀ x₀ 0 = x₀ := rfl

/-- First iterate `k = 1` of `Optimization.bbLongSeq`. -/
@[simp, grind =]
theorem bbLongSeq_one (g : E → E) (α₀ : ℝ) (x₀ : E) :
    bbLongSeq g α₀ x₀ 1 = x₀ - α₀ • g x₀ := rfl

/-- Base case `k = 0` of `Optimization.bbLongStep`. -/
@[simp, grind =]
theorem bbLongStep_zero (g : E → E) (α₀ : ℝ) (x₀ : E) :
    bbLongStep g α₀ x₀ 0 = α₀ := rfl

/-- Step size `k + 1` of `Optimization.bbLongStep` in terms of consecutive iterates. -/
@[simp, grind =]
theorem bbLongStep_succ (g : E → E) (α₀ : ℝ) (x₀ : E) (k : ℕ) :
    bbLongStep g α₀ x₀ (k + 1) =
      bbStepLong (bbLongSeq g α₀ x₀ (k + 1) - bbLongSeq g α₀ x₀ k)
        (g (bbLongSeq g α₀ x₀ (k + 1)) - g (bbLongSeq g α₀ x₀ k)) := rfl

/-- Inductive step `k + 1` of `Optimization.bbLongSeq`. -/
@[simp, grind =]
theorem bbLongSeq_succ (g : E → E) (α₀ : ℝ) (x₀ : E) (k : ℕ) :
    bbLongSeq g α₀ x₀ (k + 1) =
      bbLongSeq g α₀ x₀ k - bbLongStep g α₀ x₀ k • g (bbLongSeq g α₀ x₀ k) := by
  cases k <;> rfl

/-- Representation of `Optimization.bbLongSeq` as a variable-step gradient sequence
`Optimization.gradStepSeq` with step sizes `Optimization.bbLongStep`. -/
theorem bbLongSeq_eq_gradStepSeq (g : E → E) (α₀ : ℝ) (x₀ : E) (k : ℕ) :
    bbLongSeq g α₀ x₀ k = gradStepSeq g (bbLongStep g α₀ x₀) x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [bbLongSeq_succ, gradStepSeq_succ, ih]

/-- State-pair sequence `(x_{k+1}, x_k)` generated by the short Barzilai–Borwein (BB2) method
from initial point `x₀` and initial step size `α₀`. -/
noncomputable def bbShortState (g : E → E) (α₀ : ℝ) (x₀ : E) : ℕ → E × E
  | 0 => (x₀ - α₀ • g x₀, x₀)
  | k + 1 =>
    let p := bbShortState g α₀ x₀ k
    let α := bbStepShort (p.1 - p.2) (g p.1 - g p.2)
    (p.1 - α • g p.1, p.1)

/-- Definitional unfolding of `Optimization.bbShortState`. -/
theorem bbShortState_def (g : E → E) (α₀ : ℝ) (x₀ : E) (k : ℕ) :
    bbShortState g α₀ x₀ k = match k with
      | 0 => (x₀ - α₀ • g x₀, x₀)
      | j + 1 =>
        let p := bbShortState g α₀ x₀ j
        let α := bbStepShort (p.1 - p.2) (g p.1 - g p.2)
        (p.1 - α • g p.1, p.1) := by
  cases k <;> rfl

/-- Base case `k = 0` of `Optimization.bbShortState`. -/
@[simp, grind =]
theorem bbShortState_zero (g : E → E) (α₀ : ℝ) (x₀ : E) :
    bbShortState g α₀ x₀ 0 = (x₀ - α₀ • g x₀, x₀) := rfl

/-- Inductive step `k + 1` of `Optimization.bbShortState`. -/
@[simp, grind =]
theorem bbShortState_succ (g : E → E) (α₀ : ℝ) (x₀ : E) (k : ℕ) :
    bbShortState g α₀ x₀ (k + 1) =
      let p := bbShortState g α₀ x₀ k
      let α := bbStepShort (p.1 - p.2) (g p.1 - g p.2)
      (p.1 - α • g p.1, p.1) := rfl

/-- The `k`-th iterate `x_k` of the short Barzilai–Borwein (BB2) method. -/
noncomputable def bbShortSeq (g : E → E) (α₀ : ℝ) (x₀ : E) (k : ℕ) : E :=
  (bbShortState g α₀ x₀ k).2

/-- Definitional unfolding of `Optimization.bbShortSeq`. -/
theorem bbShortSeq_def (g : E → E) (α₀ : ℝ) (x₀ : E) (k : ℕ) :
    bbShortSeq g α₀ x₀ k = (bbShortState g α₀ x₀ k).2 := rfl

/-- Step-size sequence `(α_k)` generated by the short Barzilai–Borwein (BB2) method. -/
noncomputable def bbShortStep (g : E → E) (α₀ : ℝ) (x₀ : E) : ℕ → ℝ
  | 0 => α₀
  | k + 1 =>
    let p := bbShortState g α₀ x₀ k
    bbStepShort (p.1 - p.2) (g p.1 - g p.2)

/-- Definitional unfolding of `Optimization.bbShortStep`. -/
theorem bbShortStep_def (g : E → E) (α₀ : ℝ) (x₀ : E) (k : ℕ) :
    bbShortStep g α₀ x₀ k = match k with
      | 0 => α₀
      | j + 1 =>
        let p := bbShortState g α₀ x₀ j
        bbStepShort (p.1 - p.2) (g p.1 - g p.2) := by
  cases k <;> rfl

/-- Base case `k = 0` of `Optimization.bbShortSeq`. -/
@[simp, grind =]
theorem bbShortSeq_zero (g : E → E) (α₀ : ℝ) (x₀ : E) :
    bbShortSeq g α₀ x₀ 0 = x₀ := rfl

/-- First iterate `k = 1` of `Optimization.bbShortSeq`. -/
@[simp, grind =]
theorem bbShortSeq_one (g : E → E) (α₀ : ℝ) (x₀ : E) :
    bbShortSeq g α₀ x₀ 1 = x₀ - α₀ • g x₀ := rfl

/-- Base case `k = 0` of `Optimization.bbShortStep`. -/
@[simp, grind =]
theorem bbShortStep_zero (g : E → E) (α₀ : ℝ) (x₀ : E) :
    bbShortStep g α₀ x₀ 0 = α₀ := rfl

/-- Step size `k + 1` of `Optimization.bbShortStep` in terms of consecutive iterates. -/
@[simp, grind =]
theorem bbShortStep_succ (g : E → E) (α₀ : ℝ) (x₀ : E) (k : ℕ) :
    bbShortStep g α₀ x₀ (k + 1) =
      bbStepShort (bbShortSeq g α₀ x₀ (k + 1) - bbShortSeq g α₀ x₀ k)
        (g (bbShortSeq g α₀ x₀ (k + 1)) - g (bbShortSeq g α₀ x₀ k)) := rfl

/-- Inductive step `k + 1` of `Optimization.bbShortSeq`. -/
@[simp, grind =]
theorem bbShortSeq_succ (g : E → E) (α₀ : ℝ) (x₀ : E) (k : ℕ) :
    bbShortSeq g α₀ x₀ (k + 1) =
      bbShortSeq g α₀ x₀ k - bbShortStep g α₀ x₀ k • g (bbShortSeq g α₀ x₀ k) := by
  cases k <;> rfl

/-- Representation of `Optimization.bbShortSeq` as a variable-step gradient sequence
`Optimization.gradStepSeq` with step sizes `Optimization.bbShortStep`. -/
theorem bbShortSeq_eq_gradStepSeq (g : E → E) (α₀ : ℝ) (x₀ : E) (k : ℕ) :
    bbShortSeq g α₀ x₀ k = gradStepSeq g (bbShortStep g α₀ x₀) x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [bbShortSeq_succ, gradStepSeq_succ, ih]

end BBSeqDefs

section Convergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Nesterov coercivity step-norm inequality for a gradient step with nonnegative step size
`0 ≤ α` on a `μ`-strongly convex (`0 < μ`), `L`-smooth (`0 < L`) potential. -/
theorem norm_gradStep_sub_sq_le_nesterov {μ L α : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hL : 0 < L) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hα : 0 ≤ α) (x y : E) :
    ‖(x - α • g x) - (y - α • g y)‖ ^ 2 ≤
      (1 - 2 * α * μ * L / (μ + L)) * ‖x - y‖ ^ 2 +
        α * (α - 2 / (μ + L)) * ‖g x - g y‖ ^ 2 := by
  have hsum : 0 < μ + L := add_pos hμ hL
  have hnest := TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad
    hμ hL hf hsmooth x y
  have hstep_eq : (x - α • g x) - (y - α • g y) = (x - y) - α • (g x - g y) := by
    rw [smul_sub]
    abel
  have hexp : ‖(x - α • g x) - (y - α • g y)‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * α * ⟪g x - g y, x - y⟫_ℝ + α ^ 2 * ‖g x - g y‖ ^ 2 := by
    rw [hstep_eq, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hα, real_inner_smul_right,
      real_inner_comm, mul_pow]
    ring
  have hmul : 2 * α * (μ * L / (μ + L) * ‖x - y‖ ^ 2 + 1 / (μ + L) * ‖g x - g y‖ ^ 2) ≤
      2 * α * ⟪g x - g y, x - y⟫_ℝ :=
    mul_le_mul_of_nonneg_left hnest (by positivity)
  have hid :
      ‖x - y‖ ^ 2 - 2 * α * (μ * L / (μ + L) * ‖x - y‖ ^ 2 + 1 / (μ + L) * ‖g x - g y‖ ^ 2) +
        α ^ 2 * ‖g x - g y‖ ^ 2 =
      (1 - 2 * α * μ * L / (μ + L)) * ‖x - y‖ ^ 2 +
        α * (α - 2 / (μ + L)) * ‖g x - g y‖ ^ 2 := by
    field_simp [hsum.ne']
    ring
  linarith

/-- Squared gradient-step contraction with ratio `(1 - μ / L) ^ 2` for step sizes
`α ∈ [1 / L, 2 / (μ + L)]`. -/
theorem norm_gradStep_sub_sq_le_ratio {μ L α : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hL : 0 < L) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hα_lo : 1 / L ≤ α) (hα_hi : α ≤ 2 / (μ + L)) (x y : E) :
    ‖(x - α • g x) - (y - α • g y)‖ ^ 2 ≤ (1 - μ / L) ^ 2 * ‖x - y‖ ^ 2 := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hnt : Nontrivial E := ⟨⟨x, y, hxy⟩⟩
    have hμL : μ ≤ L := hf.le_of_hasLipschitzGrad hsmooth
    have hα0 : 0 ≤ α := (one_div_pos.mpr hL).le.trans hα_lo
    have hsq := TauCeti.norm_gradStep_sub_sq_le_of_strongConvexOn_of_hasLipschitzGrad
      hμ hL hf hsmooth hα0 hα_hi x y
    have hsum : 0 < μ + L := add_pos hμ hL
    have h1 : μ * α ≤ 1 := by
      have hmul := (le_div_iff₀ hsum).1 hα_hi
      nlinarith
    have h2 : μ / L ≤ μ * α := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hα_lo hμ.le
    have hfactor : (1 - μ * α) ^ 2 ≤ (1 - μ / L) ^ 2 :=
      sq_le_sq₀ (by linarith) (by linarith) |>.mpr (by linarith)
    exact hsq.trans (mul_le_mul_of_nonneg_right hfactor (sq_nonneg _))

/-- Gradient-step contraction with ratio `1 - μ / L` for step sizes `α ∈ [1 / L, 2 / (μ + L)]`. -/
theorem norm_gradStep_sub_le_ratio {μ L α : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hL : 0 < L) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hα_lo : 1 / L ≤ α) (hα_hi : α ≤ 2 / (μ + L)) (x y : E) :
    ‖(x - α • g x) - (y - α • g y)‖ ≤ (1 - μ / L) * ‖x - y‖ := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hnt : Nontrivial E := ⟨⟨x, y, hxy⟩⟩
    have hμL : μ ≤ L := hf.le_of_hasLipschitzGrad hsmooth
    have hsq := norm_gradStep_sub_sq_le_ratio hμ hL hf hsmooth hα_lo hα_hi x y
    have hrhs_nn : 0 ≤ (1 - μ / L) * ‖x - y‖ := by
      have hdiv : μ / L ≤ 1 := (div_le_one hL).mpr hμL
      exact mul_nonneg (sub_nonneg.mpr hdiv) (norm_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) hrhs_nn).1 (by simpa [mul_pow] using hsq)

private lemma norm_gradStep_sub_le_condRatio {μ L α : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hL : 0 < L) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hα_lo : 1 / L ≤ α) (hα_hi : α ≤ 1 / μ) (x y : E) :
    ‖(x - α • g x) - (y - α • g y)‖ ≤ (L / μ - 1) * ‖x - y‖ := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hnt : Nontrivial E := ⟨⟨x, y, hxy⟩⟩
    have hμL : μ ≤ L := hf.le_of_hasLipschitzGrad hsmooth
    have hratio_le : 1 - μ / L ≤ L / μ - 1 := by
      rw [← sub_nonneg,
        show (L / μ - 1) - (1 - μ / L) = (L - μ) ^ 2 / (μ * L) by
          field_simp [hμ.ne', hL.ne']]
      positivity
    rcases le_total α (2 / (μ + L)) with hle | hge
    · have h1 := norm_gradStep_sub_le_ratio hμ hL hf hsmooth hα_lo hle x y
      exact h1.trans (mul_le_mul_of_nonneg_right hratio_le (norm_nonneg _))
    · have hα0 : 0 ≤ α := (one_div_pos.mpr hL).le.trans hα_lo
      have hnes := norm_gradStep_sub_sq_le_nesterov hμ hL hf hsmooth hα0 x y
      have hcoeff_nn : 0 ≤ α * (α - 2 / (μ + L)) := mul_nonneg hα0 (sub_nonneg.mpr hge)
      have hlip_sq : ‖g x - g y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 := by
        have hl := hsmooth.lipschitz x y
        simpa [mul_pow] using sq_le_sq₀ (norm_nonneg _)
          (mul_nonneg hL.le (norm_nonneg _)) |>.mpr hl
      have hmul_lip : α * (α - 2 / (μ + L)) * ‖g x - g y‖ ^ 2 ≤
          α * (α - 2 / (μ + L)) * (L ^ 2 * ‖x - y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hlip_sq hcoeff_nn
      have hsum : 0 < μ + L := add_pos hμ hL
      have hid :
          (1 - 2 * α * μ * L / (μ + L)) * ‖x - y‖ ^ 2 +
            α * (α - 2 / (μ + L)) * (L ^ 2 * ‖x - y‖ ^ 2) =
          (α * L - 1) ^ 2 * ‖x - y‖ ^ 2 := by
        field_simp [hsum.ne']
        ring
      have hsq1 : ‖(x - α • g x) - (y - α • g y)‖ ^ 2 ≤ (α * L - 1) ^ 2 * ‖x - y‖ ^ 2 := by
        linarith
      have h1L : 1 ≤ α * L := by
        have hmul := mul_le_mul_of_nonneg_right hα_lo hL.le
        rwa [one_div_mul_cancel hL.ne'] at hmul
      have hαμ : α * L ≤ L / μ := by
        have hmul := mul_le_mul_of_nonneg_right hα_hi hL.le
        rwa [one_div_mul_eq_div] at hmul
      have hsq2 : (α * L - 1) ^ 2 ≤ (L / μ - 1) ^ 2 :=
        sq_le_sq₀ (by linarith) (by linarith) |>.mpr (by linarith)
      have hsq3 : ‖(x - α • g x) - (y - α • g y)‖ ^ 2 ≤
          ((L / μ - 1) * ‖x - y‖) ^ 2 := by
        rw [mul_pow]
        exact hsq1.trans (mul_le_mul_of_nonneg_right hsq2 (sq_nonneg _))
      have hrhs_nn : 0 ≤ (L / μ - 1) * ‖x - y‖ :=
        mul_nonneg (by linarith) (norm_nonneg _)
      exact (sq_le_sq₀ (norm_nonneg _) hrhs_nn).1 hsq3

/-- Q-linear error bound `‖gradStepSeq g α x₀ k - xStar‖ ≤ (1 - μ / L) ^ k * ‖x₀ - xStar‖`
for variable-step gradient descent with step sizes `α k ∈ [1 / L, 2 / (μ + L)]`. -/
theorem norm_gradStepSeq_sub_le {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hL : 0 < L) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) {xStar : E}
    (hmin : IsMinOn f Set.univ xStar) {α : ℕ → ℝ}
    (hα_lo : ∀ k : ℕ, 1 / L ≤ α k) (hα_hi : ∀ k : ℕ, α k ≤ 2 / (μ + L))
    (x₀ : E) (k : ℕ) :
    ‖gradStepSeq g α x₀ k - xStar‖ ≤ (1 - μ / L) ^ k * ‖x₀ - xStar‖ := by
  have hgstar : g xStar = 0 := hsmooth.grad_eq_zero_of_isMin hmin
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hsub : Subsingleton E
    · rw [Subsingleton.elim (gradStepSeq g α x₀ (k + 1)) xStar, Subsingleton.elim x₀ xStar]
      simp
    · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.1 hsub
      have hμL : μ ≤ L := hf.le_of_hasLipschitzGrad hsmooth
      have hratio_nn : 0 ≤ 1 - μ / L := sub_nonneg.mpr ((div_le_one hL).mpr hμL)
      have hstep : gradStepSeq g α x₀ (k + 1) - xStar =
          (gradStepSeq g α x₀ k - α k • g (gradStepSeq g α x₀ k)) -
            (xStar - α k • g xStar) := by
        rw [gradStepSeq_succ, hgstar, smul_zero, sub_zero]
      rw [hstep]
      have hcontr := norm_gradStep_sub_le_ratio hμ hL hf hsmooth
        (hα_lo k) (hα_hi k) (gradStepSeq g α x₀ k) xStar
      calc ‖(gradStepSeq g α x₀ k - α k • g (gradStepSeq g α x₀ k)) -
              (xStar - α k • g xStar)‖
          ≤ (1 - μ / L) * ‖gradStepSeq g α x₀ k - xStar‖ := hcontr
        _ ≤ (1 - μ / L) * ((1 - μ / L) ^ k * ‖x₀ - xStar‖) :=
            mul_le_mul_of_nonneg_left ih hratio_nn
        _ = (1 - μ / L) ^ (k + 1) * ‖x₀ - xStar‖ := by ring

/-- Q-linear convergence `gradStepSeq g α x₀ k → xStar` as `k → ∞` whenever
`α k ∈ [1 / L, 2 / (μ + L)]` for all `k`. -/
theorem tendsto_gradStepSeq {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hL : 0 < L) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) {xStar : E}
    (hmin : IsMinOn f Set.univ xStar) {α : ℕ → ℝ}
    (hα_lo : ∀ k : ℕ, 1 / L ≤ α k) (hα_hi : ∀ k : ℕ, α k ≤ 2 / (μ + L))
    (x₀ : E) :
    Filter.Tendsto (fun k ↦ gradStepSeq g α x₀ k) Filter.atTop (nhds xStar) := by
  by_cases hsub : Subsingleton E
  · have hconst : (fun k ↦ gradStepSeq g α x₀ k) = fun _ ↦ xStar :=
      funext fun k ↦ Subsingleton.elim _ _
    rw [hconst]
    exact tendsto_const_nhds
  · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.1 hsub
    have hμL : μ ≤ L := hf.le_of_hasLipschitzGrad hsmooth
    have hratio_nn : 0 ≤ 1 - μ / L := sub_nonneg.mpr ((div_le_one hL).mpr hμL)
    have hratio_lt : 1 - μ / L < 1 := sub_lt_self 1 (div_pos hμ hL)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (norm_gradStepSeq_sub_le hμ hL hf hsmooth hmin hα_lo hα_hi x₀) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt).mul_const
      ‖x₀ - xStar‖

private lemma norm_bbSeq_sub_le_of_step {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) {xStar : E}
    (hmin : IsMinOn f Set.univ xStar) (x : ℕ → E) (α : ℕ → ℝ) (x₀ : E)
    (hx0 : x 0 = x₀) (hxsucc : ∀ k : ℕ, x (k + 1) = x k - α k • g (x k))
    (hα0 : 1 / L ≤ α 0 ∧ α 0 ≤ 1 / μ)
    (hαsucc : ∀ k : ℕ, x (k + 1) ≠ x k → 1 / L ≤ α (k + 1) ∧ α (k + 1) ≤ 1 / μ)
    (k : ℕ) :
    ‖x k - xStar‖ ≤ (L / μ - 1) ^ k * ‖x₀ - xStar‖ := by
  by_cases hsub : Subsingleton E
  · rw [Subsingleton.elim (x k) xStar, Subsingleton.elim x₀ xStar]
    simp
  · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.1 hsub
    have hμL : μ ≤ L := hf.le_of_hasLipschitzGrad hsmooth
    have hL : 0 < L := lt_of_lt_of_le hμ hμL
    have hgstar : g xStar = 0 := hsmooth.grad_eq_zero_of_isMin hmin
    have hratio_nn : 0 ≤ L / μ - 1 := sub_nonneg.mpr ((one_le_div hμ).mpr hμL)
    have hinv : ∀ j : ℕ, (x j = xStar ∧ x (j + 1) = xStar) ∨
        (1 / L ≤ α j ∧ α j ≤ 1 / μ) := by
      intro j
      induction j with
      | zero => exact Or.inr hα0
      | succ j ih =>
        rcases ih with ⟨_, hj1⟩ | ⟨hj_lo, hj_hi⟩
        · refine Or.inl ⟨hj1, ?_⟩
          rw [hxsucc (j + 1), hj1, hgstar, smul_zero, sub_zero]
        · by_cases hsame : x (j + 1) = x j
          · have hαj_ne : α j ≠ 0 := ((one_div_pos.mpr hL).trans_le hj_lo).ne'
            have hsmul0 : α j • g (x j) = 0 := by
              have hsub0 : x j - α j • g (x j) = x j := by rw [← hxsucc j, hsame]
              exact sub_eq_self.mp hsub0
            have hgxj : g (x j) = 0 := (smul_eq_zero.mp hsmul0).resolve_left hαj_ne
            have hmono := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn
              hf hsmooth.hasFDerivAt (x j) xStar
            rw [hgxj, hgstar, sub_zero, inner_zero_left] at hmono
            have hnsq0 : ‖x j - xStar‖ ^ 2 = 0 := le_antisymm
              (nonpos_of_mul_nonpos_right hmono hμ) (sq_nonneg _)
            have hxj_star : x j = xStar :=
              sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq0))
            have hj1_star : x (j + 1) = xStar := hsame.trans hxj_star
            refine Or.inl ⟨hj1_star, ?_⟩
            rw [hxsucc (j + 1), hj1_star, hgstar, smul_zero, sub_zero]
          · exact Or.inr (hαsucc j hsame)
    induction k with
    | zero => rw [hx0]; simp
    | succ k ih =>
      rcases hinv k with ⟨_, hk1⟩ | ⟨hk_lo, hk_hi⟩
      · rw [hk1, sub_self, norm_zero]
        exact mul_nonneg (pow_nonneg hratio_nn _) (norm_nonneg _)
      · have hstep : x (k + 1) - xStar =
            (x k - α k • g (x k)) - (xStar - α k • g xStar) := by
          rw [hxsucc k, hgstar, smul_zero, sub_zero]
        rw [hstep]
        have hcontr := norm_gradStep_sub_le_condRatio hμ hL hf hsmooth hk_lo hk_hi (x k) xStar
        calc ‖(x k - α k • g (x k)) - (xStar - α k • g xStar)‖
            ≤ (L / μ - 1) * ‖x k - xStar‖ := hcontr
          _ ≤ (L / μ - 1) * ((L / μ - 1) ^ k * ‖x₀ - xStar‖) :=
              mul_le_mul_of_nonneg_left ih hratio_nn
          _ = (L / μ - 1) ^ (k + 1) * ‖x₀ - xStar‖ := by ring

private lemma tendsto_bbSeq_of_bound {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hL2 : L < 2 * μ) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x : ℕ → E) (x₀ xStar : E)
    (hbound : ∀ k : ℕ, ‖x k - xStar‖ ≤ (L / μ - 1) ^ k * ‖x₀ - xStar‖) :
    Filter.Tendsto x Filter.atTop (nhds xStar) := by
  by_cases hsub : Subsingleton E
  · have hconst : x = fun _ ↦ xStar := funext fun k ↦ Subsingleton.elim _ _
    rw [hconst]
    exact tendsto_const_nhds
  · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.1 hsub
    have hμL : μ ≤ L := hf.le_of_hasLipschitzGrad hsmooth
    have hratio_nn : 0 ≤ L / μ - 1 := sub_nonneg.mpr ((one_le_div hμ).mpr hμL)
    have hratio_lt : L / μ - 1 < 1 := by
      have hdiv : L / μ < 2 := (div_lt_iff₀ hμ).mpr (by linarith)
      linarith
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt).mul_const
      ‖x₀ - xStar‖

/-- Q-linear error bound `‖bbLongSeq g α₀ x₀ k - xStar‖ ≤ (L / μ - 1) ^ k * ‖x₀ - xStar‖`
for the long Barzilai–Borwein sequence in the well-conditioned regime `L < 2 * μ` with
`α₀ ∈ [1 / L, 1 / μ]`. -/
theorem norm_bbLongSeq_sub_le {μ L α₀ : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) {xStar : E}
    (hmin : IsMinOn f Set.univ xStar)
    (hα₀_lo : 1 / L ≤ α₀) (hα₀_hi : α₀ ≤ 1 / μ) (x₀ : E) (k : ℕ) :
    ‖bbLongSeq g α₀ x₀ k - xStar‖ ≤ (L / μ - 1) ^ k * ‖x₀ - xStar‖ := by
  refine norm_bbSeq_sub_le_of_step hμ hf hsmooth hmin
    (bbLongSeq g α₀ x₀) (bbLongStep g α₀ x₀) x₀ rfl (bbLongSeq_succ g α₀ x₀)
    ⟨hα₀_lo, hα₀_hi⟩ (fun j hj ↦ ?_) k
  obtain ⟨_, _, hshort_lo, hord, hhi⟩ := bbStep_mem_Icc hμ hf hsmooth hj
  exact ⟨hshort_lo.trans hord, hhi⟩

/-- Q-linear convergence `bbLongSeq g α₀ x₀ k → xStar` as `k → ∞` in the well-conditioned regime
`L < 2 * μ` with `α₀ ∈ [1 / L, 1 / μ]`. -/
theorem tendsto_bbLongSeq {μ L α₀ : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hL2 : L < 2 * μ) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) {xStar : E}
    (hmin : IsMinOn f Set.univ xStar)
    (hα₀_lo : 1 / L ≤ α₀) (hα₀_hi : α₀ ≤ 1 / μ) (x₀ : E) :
    Filter.Tendsto (fun k ↦ bbLongSeq g α₀ x₀ k) Filter.atTop (nhds xStar) :=
  tendsto_bbSeq_of_bound hμ hL2 hf hsmooth (bbLongSeq g α₀ x₀) x₀ xStar
    (norm_bbLongSeq_sub_le hμ hf hsmooth hmin hα₀_lo hα₀_hi x₀)

/-- Q-linear error bound `‖bbShortSeq g α₀ x₀ k - xStar‖ ≤ (L / μ - 1) ^ k * ‖x₀ - xStar‖`
for the short Barzilai–Borwein sequence in the well-conditioned regime `L < 2 * μ` with
`α₀ ∈ [1 / L, 1 / μ]`. -/
theorem norm_bbShortSeq_sub_le {μ L α₀ : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) {xStar : E}
    (hmin : IsMinOn f Set.univ xStar)
    (hα₀_lo : 1 / L ≤ α₀) (hα₀_hi : α₀ ≤ 1 / μ) (x₀ : E) (k : ℕ) :
    ‖bbShortSeq g α₀ x₀ k - xStar‖ ≤ (L / μ - 1) ^ k * ‖x₀ - xStar‖ := by
  refine norm_bbSeq_sub_le_of_step hμ hf hsmooth hmin
    (bbShortSeq g α₀ x₀) (bbShortStep g α₀ x₀) x₀ rfl (bbShortSeq_succ g α₀ x₀)
    ⟨hα₀_lo, hα₀_hi⟩ (fun j hj ↦ ?_) k
  obtain ⟨_, _, hshort_lo, hord, hhi⟩ := bbStep_mem_Icc hμ hf hsmooth hj
  exact ⟨hshort_lo, hord.trans hhi⟩

/-- Q-linear convergence `bbShortSeq g α₀ x₀ k → xStar` as `k → ∞` in the well-conditioned regime
`L < 2 * μ` with `α₀ ∈ [1 / L, 1 / μ]`. -/
theorem tendsto_bbShortSeq {μ L α₀ : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hL2 : L < 2 * μ) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) {xStar : E}
    (hmin : IsMinOn f Set.univ xStar)
    (hα₀_lo : 1 / L ≤ α₀) (hα₀_hi : α₀ ≤ 1 / μ) (x₀ : E) :
    Filter.Tendsto (fun k ↦ bbShortSeq g α₀ x₀ k) Filter.atTop (nhds xStar) :=
  tendsto_bbSeq_of_bound hμ hL2 hf hsmooth (bbShortSeq g α₀ x₀) x₀ xStar
    (norm_bbShortSeq_sub_le hμ hf hsmooth hmin hα₀_lo hα₀_hi x₀)

/-- Gradient rigidity for isotropic (`μ`-strongly convex and `μ`-smooth) potentials:
`g x = μ • (x - xStar)` at every global minimizer `xStar`. -/
theorem grad_eq_smul_sub_of_strongConvex_eq_smooth {μ : ℝ} {f : E → ℝ} {g : E → E}
    (hf : StrongConvexOn Set.univ μ f) (hsmooth : TauCeti.HasLipschitzGrad μ f g)
    {xStar : E} (hmin : IsMinOn f Set.univ xStar) (x : E) :
    g x = μ • (x - xStar) := by
  have hgstar : g xStar = 0 := hsmooth.grad_eq_zero_of_isMin hmin
  have hmono := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn
    hf hsmooth.hasFDerivAt x xStar
  have hlip := hsmooth.lipschitz x xStar
  rw [hgstar, sub_zero] at hmono hlip
  have hμ0 : 0 ≤ μ := hsmooth.nonneg
  have hlip_sq : ‖g x‖ ^ 2 ≤ μ ^ 2 * ‖x - xStar‖ ^ 2 := by
    simpa [mul_pow] using sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg hμ0 (norm_nonneg _)) |>.mpr hlip
  have hsq : ‖g x - μ • (x - xStar)‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hμ0, real_inner_smul_right,
      mul_pow]
    nlinarith
  have hnorm0 : ‖g x - μ • (x - xStar)‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

private lemma bbSeq_eq_of_strongConvex_eq_smooth {μ α₀ : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad μ f g) {xStar : E}
    (hmin : IsMinOn f Set.univ xStar) (hα₀ : α₀ ≠ 0)
    (x : ℕ → E) (α : ℕ → ℝ) (x₀ : E)
    (hx0 : x 0 = x₀) (hα0 : α 0 = α₀)
    (hxsucc : ∀ k : ℕ, x (k + 1) = x k - α k • g (x k))
    (hstep1 : x 1 ≠ x₀ → α 1 = 1 / μ)
    {k : ℕ} (hk : 2 ≤ k) :
    x k = xStar := by
  have hg : ∀ z : E, g z = μ • (z - xStar) :=
    grad_eq_smul_sub_of_strongConvex_eq_smooth hf hsmooth hmin
  have hx2 : x 2 = xStar := by
    by_cases hx0_star : x₀ = xStar
    · have hx1 : x 1 = xStar := by
        rw [hxsucc 0, hx0, hx0_star, hg xStar, sub_self, smul_zero, smul_zero, sub_zero]
      rw [hxsucc 1, hx1, hg xStar, sub_self, smul_zero, smul_zero, sub_zero]
    · have hx1_ne : x 1 ≠ x₀ := by
        rw [hxsucc 0, hx0, hα0, hg x₀, smul_smul]
        intro heq
        have h0 : (α₀ * μ) • (x₀ - xStar) = 0 := sub_eq_self.mp heq
        rcases smul_eq_zero.mp h0 with hcoeff | hvec
        · exact mul_ne_zero hα₀ hμ.ne' hcoeff
        · exact sub_ne_zero.mpr hx0_star hvec
      rw [hxsucc 1, hstep1 hx1_ne, hg (x 1), smul_smul, one_div_mul_cancel hμ.ne', one_smul]
      abel
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => exact hx2
  | succ m ih =>
    have ih2 : x (m + 2) = xStar := ih (by omega)
    rw [Nat.add_assoc, hxsucc (m + 2), ih2, hg xStar, sub_self, smul_zero, smul_zero, sub_zero]

/-- Two-step exact convergence of `Optimization.bbLongSeq` when `μ = L` (`0 < μ`) for any
nonzero initial step size `α₀ ≠ 0`. -/
theorem bbLongSeq_eq_of_strongConvex_eq_smooth {μ α₀ : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad μ f g) {xStar : E}
    (hmin : IsMinOn f Set.univ xStar) (hα₀ : α₀ ≠ 0) (x₀ : E)
    {k : ℕ} (hk : 2 ≤ k) :
    bbLongSeq g α₀ x₀ k = xStar := by
  refine bbSeq_eq_of_strongConvex_eq_smooth hμ hf hsmooth hmin hα₀
    (bbLongSeq g α₀ x₀) (bbLongStep g α₀ x₀) x₀ rfl rfl (bbLongSeq_succ g α₀ x₀)
    (fun hx1 ↦ ?_) hk
  have hg : ∀ z : E, g z = μ • (z - xStar) :=
    grad_eq_smul_sub_of_strongConvex_eq_smooth hf hsmooth hmin
  rw [bbLongStep_succ g α₀ x₀ 0, bbLongSeq_zero,
    hg (bbLongSeq g α₀ x₀ (0 + 1)), hg x₀, ← smul_sub, sub_sub_sub_cancel_right,
    bbStepLong_def, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hs_ne : ‖bbLongSeq g α₀ x₀ (0 + 1) - x₀‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx1)
  field_simp [hμ.ne', hs_ne]

/-- Two-step exact convergence of `Optimization.bbShortSeq` when `μ = L` (`0 < μ`) for any
nonzero initial step size `α₀ ≠ 0`. -/
theorem bbShortSeq_eq_of_strongConvex_eq_smooth {μ α₀ : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad μ f g) {xStar : E}
    (hmin : IsMinOn f Set.univ xStar) (hα₀ : α₀ ≠ 0) (x₀ : E)
    {k : ℕ} (hk : 2 ≤ k) :
    bbShortSeq g α₀ x₀ k = xStar := by
  refine bbSeq_eq_of_strongConvex_eq_smooth hμ hf hsmooth hmin hα₀
    (bbShortSeq g α₀ x₀) (bbShortStep g α₀ x₀) x₀ rfl rfl (bbShortSeq_succ g α₀ x₀)
    (fun hx1 ↦ ?_) hk
  have hg : ∀ z : E, g z = μ • (z - xStar) :=
    grad_eq_smul_sub_of_strongConvex_eq_smooth hf hsmooth hmin
  rw [bbShortStep_succ g α₀ x₀ 0, bbShortSeq_zero,
    hg (bbShortSeq g α₀ x₀ (0 + 1)), hg x₀, ← smul_sub, sub_sub_sub_cancel_right,
    bbStepShort_def, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hμ.le, mul_pow,
    real_inner_self_eq_norm_sq]
  have hs_ne : ‖bbShortSeq g α₀ x₀ (0 + 1) - x₀‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx1)
  field_simp [hμ.ne', hs_ne]

end Convergence

end SequencesAndConvergence

/-! ### 4. Anisotropic Quadratic Bracket and Sharpness Witness -/

section Witnesses

open scoped MatrixOrder

private lemma fin2_inner_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma fin2_norm_sq_eq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fin2_inner_eq, sq, sq]

private lemma fin2_ext_ofLp {u v : EuclideanSpace ℝ (Fin 2)}
    (h0 : u.ofLp 0 = v.ofLp 0) (h1 : u.ofLp 1 = v.ofLp 1) : u = v := by
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i <;> assumption

/-- Nontrivial `EuclideanSpace ℝ (Fin 2)` witness for `PaperLib.Optimization.FirstOrder.quadObj`
with `μ = 1` and `L = 9` (`A = diag(1, 9)`, `b = (1, 9)`):
1. Strict interior spectral bracket `1 / 9 < bbStepShort < bbStepLong < 1` (`5 / 41 < 1 / 5`) on
   an oblique displacement.
2. Exact attainment of both endpoints `1 / 9 = 1 / L` and `1 = 1 / μ` along the two eigenmodes.
3. Non-monotone second-step error growth `‖x₁ - qStar‖ < ‖x₂ - qStar‖` for both `bbLongSeq` and
   `bbShortSeq` when `L = 9 > 2 * 1` (refuting unconditional monotone contraction outside
   `L < 2 * μ`), together with finite three-step termination `x₃ = qStar`. -/
theorem bb_anisotropic_quadratic_witness :
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun q ↦ WithLp.toLp 2 ![q.ofLp 0 - 1, 9 * q.ofLp 1 - 9]
    let qStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let xObl : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 101 / 100]
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      StrongConvexOn Set.univ 1 f ∧
      TauCeti.HasLipschitzGrad 9 f g ∧
      IsMinOn f Set.univ qStar ∧
      bbStepShort (xObl - qStar) (g xObl - g qStar) = 5 / 41 ∧
      bbStepLong (xObl - qStar) (g xObl - g qStar) = 1 / 5 ∧
      1 / 9 < bbStepShort (xObl - qStar) (g xObl - g qStar) ∧
      bbStepShort (xObl - qStar) (g xObl - g qStar) <
        bbStepLong (xObl - qStar) (g xObl - g qStar) ∧
      bbStepLong (xObl - qStar) (g xObl - g qStar) < 1 / 1 ∧
      bbStepShort e₀ (g (qStar + e₀) - g qStar) = 1 / 1 ∧
      bbStepLong e₀ (g (qStar + e₀) - g qStar) = 1 / 1 ∧
      bbStepShort e₁ (g (qStar + e₁) - g qStar) = 1 / 9 ∧
      bbStepLong e₁ (g (qStar + e₁) - g qStar) = 1 / 9 ∧
      ‖bbLongSeq g 1 x₀ 1 - qStar‖ < ‖bbLongSeq g 1 x₀ 2 - qStar‖ ∧
      ‖bbShortSeq g 1 x₀ 1 - qStar‖ < ‖bbShortSeq g 1 x₀ 2 - qStar‖ ∧
      bbLongSeq g 1 x₀ 3 = qStar ∧
      bbShortSeq g 1 x₀ 3 = qStar := by
  intro g qStar xObl e₀ e₁ x₀
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 9]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 9]
  have hA_pd : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have h1A : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ A := by
    rw [Matrix.le_iff, show A - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal ![0, 8] by ext i j; fin_cases i <;> fin_cases j <;> simp [A]; norm_num]
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hA9 : A ≤ (9 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.le_iff, show (9 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A =
      Matrix.diagonal ![8, 0] by ext i j; fin_cases i <;> fin_cases j <;> simp [A]; norm_num]
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hg_eq : g = fun q ↦ A.toEuclideanLin q - b := by
    ext q i
    fin_cases i <;> simp [g, A, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hAqStar : A.toEuclideanLin qStar = b := by
    refine fin2_ext_ofLp ?_ ?_ <;>
      simp [A, b, qStar, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hAinvb : A⁻¹.toEuclideanLin b = qStar := by
    have hunit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA_pd.isUnit
    calc A⁻¹.toEuclideanLin b = A⁻¹.toEuclideanLin (A.toEuclideanLin qStar) := by rw [hAqStar]
      _ = qStar := by
        simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
          Matrix.nonsing_inv_mul A hunit, Matrix.toLpLin_one, LinearMap.id_apply]
  have hshort_obl : bbStepShort (xObl - qStar) (g xObl - g qStar) = 5 / 41 := by
    rw [bbStepShort_def, fin2_inner_eq, fin2_norm_sq_eq]; simp [xObl, qStar, g]; norm_num
  have hlong_obl : bbStepLong (xObl - qStar) (g xObl - g qStar) = 1 / 5 := by
    rw [bbStepLong_def, fin2_norm_sq_eq, fin2_inner_eq]; simp [xObl, qStar, g]; norm_num
  have hshort_e0 : bbStepShort e₀ (g (qStar + e₀) - g qStar) = 1 / 1 := by
    rw [bbStepShort_def, fin2_inner_eq, fin2_norm_sq_eq]; simp [e₀, qStar, g]
  have hlong_e0 : bbStepLong e₀ (g (qStar + e₀) - g qStar) = 1 / 1 := by
    rw [bbStepLong_def, fin2_norm_sq_eq, fin2_inner_eq]; simp [e₀, qStar, g]
  have hshort_e1 : bbStepShort e₁ (g (qStar + e₁) - g qStar) = 1 / 9 := by
    rw [bbStepShort_def, fin2_inner_eq, fin2_norm_sq_eq]; simp [e₁, qStar, g]; norm_num
  have hlong_e1 : bbStepLong e₁ (g (qStar + e₁) - g qStar) = 1 / 9 := by
    rw [bbStepLong_def, fin2_norm_sq_eq, fin2_inner_eq]; simp [e₁, qStar, g]; norm_num
  have hlong_x1 : bbLongSeq g 1 x₀ 1 = WithLp.toLp 2 ![1, 92 / 100] := by
    refine fin2_ext_ofLp (by simp [x₀, g]) (by simp [x₀, g]; norm_num)
  have hlong_step1 : bbLongStep g 1 x₀ 1 = 10081 / 10729 := by
    rw [bbLongStep_succ g 1 x₀ 0, bbLongSeq_zero, hlong_x1,
      bbStepLong_def, fin2_norm_sq_eq, fin2_inner_eq]
    simp [x₀, g]; norm_num
  have hlong_x2 : bbLongSeq g 1 x₀ 2 = WithLp.toLp 2 ![1, 1 + 6400 / 10729] := by
    rw [bbLongSeq_succ g 1 x₀ 1, hlong_x1, hlong_step1]
    refine fin2_ext_ofLp (by simp [g]) (by simp [g]; norm_num)
  have hlong_growth : ‖bbLongSeq g 1 x₀ 1 - qStar‖ < ‖bbLongSeq g 1 x₀ 2 - qStar‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), fin2_norm_sq_eq, fin2_norm_sq_eq,
      hlong_x1, hlong_x2]
    simp [qStar]; norm_num
  have hlong_step2 : bbLongStep g 1 x₀ 2 = 1 / 9 := by
    rw [bbLongStep_succ g 1 x₀ 1, hlong_x1, hlong_x2,
      bbStepLong_def, fin2_norm_sq_eq, fin2_inner_eq]
    simp [g]; norm_num
  have hlong_x3 : bbLongSeq g 1 x₀ 3 = qStar := by
    rw [bbLongSeq_succ g 1 x₀ 2, hlong_x2, hlong_step2]
    refine fin2_ext_ofLp (by simp [g, qStar]) (by simp [g, qStar]; norm_num)
  have hshort_x1 : bbShortSeq g 1 x₀ 1 = WithLp.toLp 2 ![1, 92 / 100] := by
    refine fin2_ext_ofLp (by simp [x₀, g]) (by simp [x₀, g]; norm_num)
  have hshort_step1 : bbShortStep g 1 x₀ 1 = 10729 / 16561 := by
    rw [bbShortStep_succ g 1 x₀ 0, bbShortSeq_zero, hshort_x1,
      bbStepShort_def, fin2_inner_eq, fin2_norm_sq_eq]
    simp [x₀, g]; norm_num
  have hshort_x2 : bbShortSeq g 1 x₀ 2 = WithLp.toLp 2 ![1, 1 + 6400 / 16561] := by
    rw [bbShortSeq_succ g 1 x₀ 1, hshort_x1, hshort_step1]
    refine fin2_ext_ofLp (by simp [g]) (by simp [g]; norm_num)
  have hshort_growth : ‖bbShortSeq g 1 x₀ 1 - qStar‖ < ‖bbShortSeq g 1 x₀ 2 - qStar‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), fin2_norm_sq_eq, fin2_norm_sq_eq,
      hshort_x1, hshort_x2]
    simp [qStar]; norm_num
  have hshort_step2 : bbShortStep g 1 x₀ 2 = 1 / 9 := by
    rw [bbShortStep_succ g 1 x₀ 1, hshort_x1, hshort_x2,
      bbStepShort_def, fin2_inner_eq, fin2_norm_sq_eq]
    simp [g]; norm_num
  have hshort_x3 : bbShortSeq g 1 x₀ 3 = qStar := by
    rw [bbShortSeq_succ g 1 x₀ 2, hshort_x2, hshort_step2]
    refine fin2_ext_ofLp (by simp [g, qStar]) (by simp [g, qStar]; norm_num)
  refine ⟨PaperLib.Optimization.FirstOrder.quadObj A b, strongConvexOn_quadObj h1A b,
    hg_eq ▸ hasLipschitzGrad_quadObj (by norm_num) hA_pd.posSemidef hA9 b,
    (isMinOn_quadObj_iff_eq hA_pd b qStar).mpr hAinvb.symm,
    hshort_obl, hlong_obl, ?_, ?_, ?_, hshort_e0, hlong_e0, hshort_e1, hlong_e1,
    hlong_growth, hshort_growth, hlong_x3, hshort_x3⟩
  · rw [hshort_obl]; norm_num
  · rw [hshort_obl, hlong_obl]; norm_num
  · rw [hlong_obl]; norm_num

end Witnesses

end Optimization
