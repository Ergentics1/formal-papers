module

public import CslibFrontier.Foundations.Analysis.SpecialFunctions.Hyperbolic
public import PaperLib.Probability.Martingale.Concentration

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Hyperbolic Difference Quotient and Pinelis's Deterministic Cosh Increment Inequality

This module develops the deterministic smooth $2$-uniform convexity machinery underlying Pinelis's
dimension-free concentration inequalities in arbitrary real inner product spaces:

1. **Hyperbolic difference quotient (`Real.sincosh`)**: the removable-singularity quotient
   $\mathrm{sincosh}(u) = (\sinh u) / u$ ($\mathrm{sincosh}(0) = 1$), together with continuity,
   evenness, algebraic recovery $u \, \mathrm{sincosh}(u) = \sinh u$, two-sided hyperbolic bounds
   $0 < 1 \le \mathrm{sincosh}(u) \le \cosh u$, and the multiplicative shift estimate
   $\cosh(u + v) \le e^{|v|} \cosh u$.
2. **Pinelis's deterministic hyperbolic-cosine increment inequality
   (`InnerProductSpace.cosh_mul_norm_add_le`)**: for every real inner product space $H$, every
   $\lambda \ge 0$, and every $x, d \in H$,
   $$\cosh(\lambda \|x + d\|) \le \cosh(\lambda \|x\|)
     + \lambda^2 \, \mathrm{sincosh}(\lambda \|x\|) \, \langle x, d \rangle_{\mathbb{R}}
     + \bigl(e^{\lambda \|d\|} - 1 - \lambda \|d\|\bigr) \cosh(\lambda \|x\|),$$
   proved in full infinite-dimensional generality via twice-differentiable radial regularization
   $r_\eta(s) = \sqrt{\|x + s \cdot d\|^2 + \eta^2}$ and passage to the limit $\eta \to 0^+$.
3. **Bernstein–Freedman cumulant specializations
   (`InnerProductSpace.exp_mul_norm_sub_one_sub_le_freedmanCumulant`,
   `InnerProductSpace.cosh_mul_norm_add_le_freedmanCumulant`)**: bounding the exponential remainder
   $e^{\lambda \|d\|} - 1 - \lambda \|d\| \le \psi_R(\lambda) \|d\|^2$ for $\|d\| \le R$,
   $0 \le \lambda$, and $\lambda R < 3$.

## Main declarations

* `Real.sincosh`, `Real.sincosh_def`, `Real.sincosh_zero`, `Real.sincosh_of_ne_zero`,
  `Real.mul_sincosh`, `Real.sincosh_mul`, `Real.sincosh_neg`, `Real.sincosh_abs`,
  `Real.one_le_sincosh`, `Real.sincosh_pos`, `Real.sincosh_nonneg`,
  `Real.sincosh_le_cosh`, `Real.continuous_sincosh`, `Real.cosh_add_le_exp_abs_mul_cosh`.
* `InnerProductSpace.exp_mul_norm_sub_one_sub_le_freedmanCumulant`,
  `InnerProductSpace.cosh_mul_norm_add_le`,
  `InnerProductSpace.cosh_mul_norm_add_le_freedmanCumulant`.
-/

public section

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

namespace Real

/-! ### Hyperbolic difference quotient `Real.sincosh` and elementary hyperbolic bounds -/

/-- The hyperbolic difference quotient $\mathrm{sincosh}(u) = (\sinh u) / u$ for $u \neq 0$,
continuously extended by $\mathrm{sincosh}(0) = 1$. -/
noncomputable def sincosh (u : ℝ) : ℝ :=
  if u = 0 then 1 else Real.sinh u / u

/-- Definitional equation for `Real.sincosh`. -/
theorem sincosh_def (u : ℝ) :
    sincosh u = if u = 0 then 1 else Real.sinh u / u :=
  (rfl)

@[simp, grind =]
theorem sincosh_zero : sincosh 0 = 1 := by
  simp [sincosh_def]

theorem sincosh_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    sincosh u = Real.sinh u / u := by
  simp [sincosh_def, hu]

@[simp, grind =]
theorem mul_sincosh (u : ℝ) : u * sincosh u = Real.sinh u := by
  by_cases hu : u = 0
  · subst hu; simp
  · rw [sincosh_of_ne_zero hu, mul_div_cancel₀ _ hu]

@[simp, grind =]
theorem sincosh_mul (u : ℝ) : sincosh u * u = Real.sinh u := by
  rw [mul_comm, mul_sincosh]

@[simp, grind =]
theorem sincosh_neg (u : ℝ) : sincosh (-u) = sincosh u := by
  by_cases hu : u = 0
  · subst hu; simp
  · rw [sincosh_of_ne_zero (neg_ne_zero.mpr hu), sincosh_of_ne_zero hu, Real.sinh_neg,
      neg_div_neg_eq]

@[simp, grind =]
theorem sincosh_abs (u : ℝ) : sincosh |u| = sincosh u := by
  rcases abs_choice u with h | h <;> simp [h]

/-- For every nonnegative real `u`, `u ≤ Real.sinh u`. -/
private lemma self_le_sinh_of_nonneg {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  let α : ℝ → ℝ := fun t ↦ Real.sinh t - t
  have hα_deriv : ∀ t, HasDerivAt α (Real.cosh t - 1) t := fun t ↦
    (Real.hasDerivAt_sinh t).fun_sub (hasDerivAt_id' t)
  have hmono : Monotone α := monotone_of_deriv_nonneg
    (fun t ↦ (hα_deriv t).differentiableAt)
    (fun t ↦ by rw [(hα_deriv t).deriv]; linarith [Real.one_le_cosh t])
  have h0 : α 0 ≤ α u := hmono hu
  simp only [α, Real.sinh_zero, sub_zero] at h0
  linarith

/-- Lower bound `1 ≤ Real.sincosh u` for every real number `u`. -/
theorem one_le_sincosh (u : ℝ) : 1 ≤ sincosh u := by
  rw [← sincosh_abs]
  rcases eq_or_lt_of_le (abs_nonneg u) with h0 | hpos
  · rw [← h0, sincosh_zero]
  · rw [sincosh_of_ne_zero hpos.ne', one_le_div hpos]
    exact self_le_sinh_of_nonneg hpos.le

/-- Strict positivity `0 < Real.sincosh u` for every real number `u`. -/
theorem sincosh_pos (u : ℝ) : 0 < sincosh u :=
  zero_lt_one.trans_le (one_le_sincosh u)

/-- Nonnegativity `0 ≤ Real.sincosh u` for every real number `u`. -/
theorem sincosh_nonneg (u : ℝ) : 0 ≤ sincosh u :=
  (sincosh_pos u).le

/-- Upper bound `Real.sincosh u ≤ Real.cosh u` for every real number `u`. -/
theorem sincosh_le_cosh (u : ℝ) : sincosh u ≤ Real.cosh u := by
  rw [← sincosh_abs, ← Real.cosh_abs]
  rcases eq_or_lt_of_le (abs_nonneg u) with h0 | hpos
  · rw [← h0, sincosh_zero, Real.cosh_zero]
  · rw [sincosh_of_ne_zero hpos.ne', div_le_iff₀ hpos, mul_comm]
    exact sinh_le_mul_cosh hpos.le

/-- Continuity of `Real.sincosh` across the removable singularity at `0`. -/
theorem continuous_sincosh : Continuous sincosh := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u = 0
  · subst hu
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt, sincosh_zero]
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (Real.sinh (0 + t) - Real.sinh 0))
        (𝓝[≠] 0) (𝓝 (Real.cosh 0)) :=
      hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sinh 0)
    simp only [zero_add, Real.sinh_zero, sub_zero, Real.cosh_zero, smul_eq_mul] at hslope
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Set.mem_compl_singleton_iff] at ht
    rw [sincosh_of_ne_zero ht, div_eq_inv_mul]
  · have hcont : ContinuousAt (fun x : ℝ ↦ Real.sinh x / x) u :=
      Real.continuous_sinh.continuousAt.div continuousAt_id hu
    refine hcont.congr ?_
    filter_upwards [eventually_ne_nhds hu] with x hx
    exact (sincosh_of_ne_zero hx).symm

/-- Multiplicative shift upper bound for the hyperbolic cosine:
$\cosh(u + v) \le e^{|v|} \cosh u$ for all $u, v \in \mathbb{R}$. -/
theorem cosh_add_le_exp_abs_mul_cosh (u v : ℝ) :
    Real.cosh (u + v) ≤ Real.exp |v| * Real.cosh u := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp (u + v) ≤ Real.exp |v| * Real.exp u := by
    rw [Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_abs_self v)) (Real.exp_pos u).le
  have h2 : Real.exp (-(u + v)) ≤ Real.exp |v| * Real.exp (-u) := by
    rw [neg_add, Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_abs v)) (Real.exp_pos (-u)).le
  linarith

end Real

namespace InnerProductSpace

/-! ### Pinelis's deterministic hyperbolic-cosine increment inequality -/

section SeminormedRemainder

variable {H : Type*} [SeminormedAddCommGroup H]

/-- **Bernstein–Freedman remainder bound for normed increments**: if $\|d\| \le R$, $0 \le R$,
$0 \le \lambda$, and $\lambda R < 3$, then
$e^{\lambda \|d\|} - 1 - \lambda \|d\| \le \mathrm{freedmanCumulant}(R, \lambda) \, \|d\|^2$. -/
theorem exp_mul_norm_sub_one_sub_le_freedmanCumulant {R lam : ℝ} (hR : 0 ≤ R) (hlam : 0 ≤ lam)
    (hlamR : lam * R < 3) {d : H} (hd : ‖d‖ ≤ R) :
    Real.exp (lam * ‖d‖) - 1 - lam * ‖d‖ ≤ freedmanCumulant R lam * ‖d‖ ^ 2 := by
  have hle : lam * ‖d‖ ≤ lam * R := mul_le_mul_of_nonneg_left hd hlam
  have hexp := Real.exp_le_one_add_add_sq_div_of_le hle (mul_nonneg hlam hR) hlamR
  have hsq : (lam * ‖d‖) ^ 2 / (2 * (1 - lam * R / 3)) = freedmanCumulant R lam * ‖d‖ ^ 2 := by
    rw [freedmanCumulant_def]
    ring
  linarith

end SeminormedRemainder

section DeterministicBound

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma antitoneOn_Ici_of_hasDerivAt_nonpos {f f' : ℝ → ℝ}
    (hf : ∀ s, HasDerivAt f (f' s) s) (hnonpos : ∀ s, 0 ≤ s → f' s ≤ 0) :
    AntitoneOn f (Set.Ici 0) := by
  have hdiff : Differentiable ℝ f := fun s ↦ (hf s).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hdiff.continuous.continuousOn
    hdiff.differentiableOn fun s hs ↦ ?_
  rw [(hf s).deriv]
  exact hnonpos s (interior_subset hs)

private lemma abs_sqrt_norm_add_sq_sub_le (x d : H) {η : ℝ} (hη : 0 < η) (s : ℝ) :
    |Real.sqrt (‖x + s • d‖ ^ 2 + η ^ 2) - Real.sqrt (‖x‖ ^ 2 + η ^ 2)| ≤ |s| * ‖d‖ := by
  set u : H := x + s • d
  have hq_u : 0 ≤ ‖u‖ ^ 2 + η ^ 2 := by positivity
  have hq_x : 0 ≤ ‖x‖ ^ 2 + η ^ 2 := by positivity
  have hcs : ⟪u, x⟫_ℝ ≤ ‖u‖ * ‖x‖ := (le_abs_self _).trans (abs_real_inner_le_norm u x)
  have hamgm : 2 * (‖u‖ * ‖x‖) ≤ ‖u‖ ^ 2 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖u‖ - ‖x‖)]
  have hprod : η ^ 2 + ⟪u, x⟫_ℝ ≤
      Real.sqrt (‖u‖ ^ 2 + η ^ 2) * Real.sqrt (‖x‖ ^ 2 + η ^ 2) := by
    by_cases hneg : η ^ 2 + ⟪u, x⟫_ℝ ≤ 0
    · exact hneg.trans (by positivity)
    · push Not at hneg
      rw [← Real.sqrt_mul hq_u]
      refine Real.le_sqrt_of_sq_le ?_
      have hcs2 : ⟪u, x⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
        have habs := abs_real_inner_le_norm u x
        nlinarith [abs_nonneg ⟪u, x⟫_ℝ, sq_abs ⟪u, x⟫_ℝ, norm_nonneg u, norm_nonneg x]
      nlinarith
  have hdiff_sq : (Real.sqrt (‖u‖ ^ 2 + η ^ 2) - Real.sqrt (‖x‖ ^ 2 + η ^ 2)) ^ 2 ≤
      (|s| * ‖d‖) ^ 2 := by
    have hnorm_sub : ‖u - x‖ ^ 2 = (|s| * ‖d‖) ^ 2 := by
      have hux : u - x = s • d := add_sub_cancel_left x (s • d)
      rw [hux, norm_smul, Real.norm_eq_abs]
    have hexp := norm_sub_sq_real u x
    nlinarith [Real.sq_sqrt hq_u, Real.sq_sqrt hq_x]
  have hrhs_nonneg : 0 ≤ |s| * ‖d‖ := by positivity
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg hrhs_nonneg] using Real.sqrt_le_sqrt hdiff_sq

private lemma cosh_mul_sqrt_norm_add_sq_le {lam η : ℝ} (hlam : 0 ≤ lam) (hη : 0 < η) (x d : H) :
    Real.cosh (lam * Real.sqrt (‖x + d‖ ^ 2 + η ^ 2)) ≤
      Real.cosh (lam * Real.sqrt (‖x‖ ^ 2 + η ^ 2)) +
        lam ^ 2 * Real.sincosh (lam * Real.sqrt (‖x‖ ^ 2 + η ^ 2)) * ⟪x, d⟫_ℝ +
        (Real.exp (lam * ‖d‖) - 1 - lam * ‖d‖) *
          Real.cosh (lam * Real.sqrt (‖x‖ ^ 2 + η ^ 2)) := by
  let q : ℝ → ℝ := fun s ↦ ‖x‖ ^ 2 + 2 * s * ⟪x, d⟫_ℝ + s ^ 2 * ‖d‖ ^ 2 + η ^ 2
  have hq_eq : ∀ s, q s = ‖x + s • d‖ ^ 2 + η ^ 2 := fun s ↦ by
    dsimp only [q]
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hq_pos : ∀ s, 0 < q s := fun s ↦ by rw [hq_eq]; positivity
  let r : ℝ → ℝ := fun s ↦ Real.sqrt (q s)
  have hr_pos : ∀ s, 0 < r s := fun s ↦ Real.sqrt_pos.mpr (hq_pos s)
  let a : ℝ → ℝ := fun s ↦ ⟪x, d⟫_ℝ + s * ‖d‖ ^ 2
  have ha_eq : ∀ s, a s = ⟪x + s • d, d⟫_ℝ := fun s ↦ by
    dsimp only [a]
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have hq_deriv : ∀ s, HasDerivAt q (2 * a s) s := fun s ↦ by
    have h1 : HasDerivAt (fun _ : ℝ ↦ ‖x‖ ^ 2) 0 s := hasDerivAt_const s _
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t * ⟪x, d⟫_ℝ) (2 * 1 * ⟪x, d⟫_ℝ) s :=
      ((hasDerivAt_id' s).const_mul 2).mul_const ⟪x, d⟫_ℝ
    have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * ‖d‖ ^ 2) ((2 * s ^ (2 - 1)) * ‖d‖ ^ 2) s :=
      (hasDerivAt_pow 2 s).mul_const (‖d‖ ^ 2)
    have h4 : HasDerivAt (fun _ : ℝ ↦ η ^ 2) 0 s := hasDerivAt_const s _
    exact (((h1.fun_add h2).fun_add h3).fun_add h4).congr_deriv (by dsimp only [a]; ring)
  let r' : ℝ → ℝ := fun s ↦ a s / r s
  have hr_deriv : ∀ s, HasDerivAt r (r' s) s := fun s ↦ by
    have h1 := (Real.hasDerivAt_sqrt (hq_pos s).ne').comp s (hq_deriv s)
    refine h1.congr_deriv ?_
    dsimp only [r', r]
    have hne : Real.sqrt (q s) ≠ 0 := (hr_pos s).ne'
    field_simp
  have hr'_sq_le : ∀ s, r' s ^ 2 ≤ ‖d‖ ^ 2 := fun s ↦ by
    dsimp only [r']
    rw [div_pow, Real.sq_sqrt (hq_pos s).le, div_le_iff₀ (hq_pos s), ha_eq, hq_eq]
    have hcs := abs_real_inner_le_norm (x + s • d) d
    have hcs2 : ⟪x + s • d, d⟫_ℝ ^ 2 ≤ ‖x + s • d‖ ^ 2 * ‖d‖ ^ 2 := by
      nlinarith [abs_nonneg ⟪x + s • d, d⟫_ℝ, sq_abs ⟪x + s • d, d⟫_ℝ,
        norm_nonneg (x + s • d), norm_nonneg d]
    nlinarith [sq_nonneg η, sq_nonneg ‖d‖]
  let r'' : ℝ → ℝ := fun s ↦ (‖d‖ ^ 2 - r' s ^ 2) / r s
  have hr'_deriv : ∀ s, HasDerivAt r' (r'' s) s := fun s ↦ by
    have ha_deriv : HasDerivAt a (‖d‖ ^ 2) s :=
      ((hasDerivAt_const s ⟪x, d⟫_ℝ).fun_add
        ((hasDerivAt_id' s).mul_const (‖d‖ ^ 2))).congr_deriv (by ring)
    refine (ha_deriv.fun_div (hr_deriv s) (hr_pos s).ne').congr_deriv ?_
    dsimp only [r'', r']
    have hne : r s ≠ 0 := (hr_pos s).ne'
    field_simp
  have hr''_nonneg : ∀ s, 0 ≤ r'' s := fun s ↦
    div_nonneg (sub_nonneg.mpr (hr'_sq_le s)) (hr_pos s).le
  have hcurv : ∀ s, r' s ^ 2 + r s * r'' s = ‖d‖ ^ 2 := fun s ↦ by
    dsimp only [r'']
    rw [mul_div_cancel₀ _ (hr_pos s).ne']
    ring
  let g : ℝ → ℝ := fun s ↦ Real.cosh (lam * r s)
  let g' : ℝ → ℝ := fun s ↦ lam * Real.sinh (lam * r s) * r' s
  let g'' : ℝ → ℝ := fun s ↦
    lam ^ 2 * Real.cosh (lam * r s) * r' s ^ 2 + lam * Real.sinh (lam * r s) * r'' s
  have hg_deriv : ∀ s, HasDerivAt g (g' s) s := fun s ↦
    (((hr_deriv s).const_mul lam).cosh).congr_deriv (by dsimp only [g']; ring)
  have hg'_deriv : ∀ s, HasDerivAt g' (g'' s) s := fun s ↦ by
    have hsinh : HasDerivAt (fun t ↦ lam * Real.sinh (lam * r t))
        (lam ^ 2 * Real.cosh (lam * r s) * r' s) s :=
      ((((hr_deriv s).const_mul lam).sinh).const_mul lam).congr_deriv (by ring)
    exact (hsinh.fun_mul (hr'_deriv s)).congr_deriv (by dsimp only [g'']; ring)
  have hg''_le : ∀ s, 0 ≤ s → g'' s ≤ lam ^ 2 * ‖d‖ ^ 2 * Real.exp (lam * s * ‖d‖) * g 0 := by
    intro s hs
    have hsinh_le : Real.sinh (lam * r s) ≤ (lam * r s) * Real.cosh (lam * r s) :=
      Real.sinh_le_mul_cosh (mul_nonneg hlam (hr_pos s).le)
    have hstep1 : g'' s ≤ lam ^ 2 * ‖d‖ ^ 2 * Real.cosh (lam * r s) := by
      have hmul : lam * Real.sinh (lam * r s) * r'' s ≤
          lam * ((lam * r s) * Real.cosh (lam * r s)) * r'' s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsinh_le hlam) (hr''_nonneg s)
      calc g'' s
          ≤ lam ^ 2 * Real.cosh (lam * r s) * r' s ^ 2 +
              lam * ((lam * r s) * Real.cosh (lam * r s)) * r'' s := by
            dsimp only [g'']; linarith
        _ = lam ^ 2 * Real.cosh (lam * r s) * (r' s ^ 2 + r s * r'' s) := by ring
        _ = lam ^ 2 * ‖d‖ ^ 2 * Real.cosh (lam * r s) := by rw [hcurv]; ring
    have hcosh_le : Real.cosh (lam * r s) ≤ Real.exp (lam * s * ‖d‖) * g 0 := by
      have hsplit : lam * r s = lam * r 0 + lam * (r s - r 0) := by ring
      rw [hsplit]
      refine (Real.cosh_add_le_exp_abs_mul_cosh _ _).trans ?_
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.cosh_pos _).le
      rw [abs_mul, abs_of_nonneg hlam]
      have hlip : |r s - r 0| ≤ s * ‖d‖ := by
        simpa only [r, hq_eq, zero_smul, add_zero, abs_of_nonneg hs] using
          abs_sqrt_norm_add_sq_sub_le x d hη s
      calc lam * |r s - r 0| ≤ lam * (s * ‖d‖) := mul_le_mul_of_nonneg_left hlip hlam
        _ = lam * s * ‖d‖ := by ring
    calc g'' s
        ≤ lam ^ 2 * ‖d‖ ^ 2 * Real.cosh (lam * r s) := hstep1
      _ ≤ lam ^ 2 * ‖d‖ ^ 2 * (Real.exp (lam * s * ‖d‖) * g 0) :=
          mul_le_mul_of_nonneg_left hcosh_le (by positivity)
      _ = lam ^ 2 * ‖d‖ ^ 2 * Real.exp (lam * s * ‖d‖) * g 0 := by ring
  let c : ℝ := lam * ‖d‖
  let h : ℝ → ℝ := fun s ↦ g 0 + s * g' 0 + (Real.exp (c * s) - 1 - c * s) * g 0
  let h' : ℝ → ℝ := fun s ↦ g' 0 + c * (Real.exp (c * s) - 1) * g 0
  let h'' : ℝ → ℝ := fun s ↦ c ^ 2 * Real.exp (c * s) * g 0
  have hh_deriv : ∀ s, HasDerivAt h (h' s) s := fun s ↦ by
    have hexp : HasDerivAt (fun t ↦ Real.exp (c * t) - 1 - c * t)
        (c * (Real.exp (c * s) - 1)) s :=
      ((((Real.hasDerivAt_exp (c * s)).comp s ((hasDerivAt_id' s).const_mul c)).fun_sub
        (hasDerivAt_const s 1)).fun_sub ((hasDerivAt_id' s).const_mul c)).congr_deriv (by ring)
    have hlin : HasDerivAt (fun t ↦ g 0 + t * g' 0) (g' 0) s :=
      ((hasDerivAt_const s (g 0)).fun_add ((hasDerivAt_id' s).mul_const (g' 0))).congr_deriv
        (by ring)
    exact hlin.fun_add (hexp.mul_const (g 0))
  have hh'_deriv : ∀ s, HasDerivAt h' (h'' s) s := fun s ↦ by
    have hexp : HasDerivAt (fun t ↦ Real.exp (c * t) - 1) (c * Real.exp (c * s)) s :=
      (((Real.hasDerivAt_exp (c * s)).comp s ((hasDerivAt_id' s).const_mul c)).fun_sub
        (hasDerivAt_const s 1)).congr_deriv (by ring)
    exact ((hasDerivAt_const s (g' 0)).fun_add
      ((hexp.const_mul c).mul_const (g 0))).congr_deriv (by dsimp only [h'']; ring)
  have hf'_anti : AntitoneOn (fun s ↦ g' s - h' s) (Set.Ici 0) :=
    antitoneOn_Ici_of_hasDerivAt_nonpos (fun s ↦ (hg'_deriv s).fun_sub (hh'_deriv s)) fun s hs ↦ by
      have hle := hg''_le s hs
      have heq : h'' s = lam ^ 2 * ‖d‖ ^ 2 * Real.exp (lam * s * ‖d‖) * g 0 := by
        dsimp only [h'']
        rw [show c * s = lam * s * ‖d‖ by dsimp only [c]; ring]
        dsimp only [c]; ring
      linarith
  have hf'_nonpos : ∀ s, 0 ≤ s → g' s - h' s ≤ 0 := fun s hs ↦ by
    have h0 := hf'_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hs hs
    have hz : g' 0 - h' 0 = 0 := by dsimp only [h']; simp
    linarith
  have hf_anti : AntitoneOn (fun s ↦ g s - h s) (Set.Ici 0) :=
    antitoneOn_Ici_of_hasDerivAt_nonpos (fun s ↦ (hg_deriv s).fun_sub (hh_deriv s)) hf'_nonpos
  have hf1 : g 1 - h 1 ≤ g 0 - h 0 :=
    hf_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (zero_le_one : (1 : ℝ) ∈ Set.Ici 0) zero_le_one
  have hz0 : g 0 - h 0 = 0 := by dsimp only [h]; simp
  have hg1_le : g 1 ≤ h 1 := by linarith
  have hg0_eq : r 0 = Real.sqrt (‖x‖ ^ 2 + η ^ 2) := by
    dsimp only [r]; rw [hq_eq, zero_smul, add_zero]
  have hg1_eq : r 1 = Real.sqrt (‖x + d‖ ^ 2 + η ^ 2) := by
    dsimp only [r]; rw [hq_eq, one_smul]
  have hg'0_eq : g' 0 =
      lam ^ 2 * Real.sincosh (lam * Real.sqrt (‖x‖ ^ 2 + η ^ 2)) * ⟪x, d⟫_ℝ := by
    dsimp only [g', r', a]
    rw [zero_mul, add_zero, hg0_eq]
    have hsin : lam * Real.sqrt (‖x‖ ^ 2 + η ^ 2) *
        Real.sincosh (lam * Real.sqrt (‖x‖ ^ 2 + η ^ 2)) =
          Real.sinh (lam * Real.sqrt (‖x‖ ^ 2 + η ^ 2)) := Real.mul_sincosh _
    have hr0_ne : Real.sqrt (‖x‖ ^ 2 + η ^ 2) ≠ 0 := by positivity
    calc lam * Real.sinh (lam * Real.sqrt (‖x‖ ^ 2 + η ^ 2)) *
          (⟪x, d⟫_ℝ / Real.sqrt (‖x‖ ^ 2 + η ^ 2))
        = lam * (lam * Real.sqrt (‖x‖ ^ 2 + η ^ 2) *
            Real.sincosh (lam * Real.sqrt (‖x‖ ^ 2 + η ^ 2))) *
            (⟪x, d⟫_ℝ / Real.sqrt (‖x‖ ^ 2 + η ^ 2)) := by rw [hsin]
      _ = lam ^ 2 * Real.sincosh (lam * Real.sqrt (‖x‖ ^ 2 + η ^ 2)) * ⟪x, d⟫_ℝ := by
          field_simp
  dsimp only [g, h, c] at hg1_le
  rw [hg1_eq, hg0_eq, hg'0_eq, one_mul, mul_one] at hg1_le
  exact hg1_le

/-- **Pinelis's deterministic hyperbolic-cosine increment inequality**: in any real inner product
space $H$, for every $\lambda \ge 0$ and every $x, d \in H$,
$$\cosh(\lambda \|x + d\|) \le \cosh(\lambda \|x\|)
  + \lambda^2 \, \mathrm{sincosh}(\lambda \|x\|) \, \langle x, d \rangle_{\mathbb{R}}
  + \bigl(e^{\lambda \|d\|} - 1 - \lambda \|d\|\bigr) \cosh(\lambda \|x\|).$$ -/
theorem cosh_mul_norm_add_le {lam : ℝ} (hlam : 0 ≤ lam) (x d : H) :
    Real.cosh (lam * ‖x + d‖) ≤
      Real.cosh (lam * ‖x‖) +
        lam ^ 2 * Real.sincosh (lam * ‖x‖) * ⟪x, d⟫_ℝ +
        (Real.exp (lam * ‖d‖) - 1 - lam * ‖d‖) * Real.cosh (lam * ‖x‖) := by
  have htend_sqrt : ∀ y : H,
      Tendsto (fun η : ℝ ↦ Real.sqrt (‖y‖ ^ 2 + η ^ 2)) (𝓝[>] 0) (𝓝 ‖y‖) := fun y ↦ by
    have hcont : Continuous (fun η : ℝ ↦ Real.sqrt (‖y‖ ^ 2 + η ^ 2)) := by fun_prop
    have ht0 : Tendsto (fun η : ℝ ↦ Real.sqrt (‖y‖ ^ 2 + η ^ 2)) (𝓝[>] 0)
        (𝓝 (Real.sqrt (‖y‖ ^ 2 + (0 : ℝ) ^ 2))) :=
      (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_sq (norm_nonneg y)] using ht0
  have hlhs : Tendsto (fun η : ℝ ↦ Real.cosh (lam * Real.sqrt (‖x + d‖ ^ 2 + η ^ 2)))
      (𝓝[>] 0) (𝓝 (Real.cosh (lam * ‖x + d‖))) :=
    Real.continuous_cosh.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (htend_sqrt (x + d)))
  have hcosh_x : Tendsto (fun η : ℝ ↦ Real.cosh (lam * Real.sqrt (‖x‖ ^ 2 + η ^ 2)))
      (𝓝[>] 0) (𝓝 (Real.cosh (lam * ‖x‖))) :=
    Real.continuous_cosh.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (htend_sqrt x))
  have hsinc_x : Tendsto (fun η : ℝ ↦ Real.sincosh (lam * Real.sqrt (‖x‖ ^ 2 + η ^ 2)))
      (𝓝[>] 0) (𝓝 (Real.sincosh (lam * ‖x‖))) :=
    Real.continuous_sincosh.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (htend_sqrt x))
  have hrhs : Tendsto (fun η : ℝ ↦
      Real.cosh (lam * Real.sqrt (‖x‖ ^ 2 + η ^ 2)) +
        lam ^ 2 * Real.sincosh (lam * Real.sqrt (‖x‖ ^ 2 + η ^ 2)) * ⟪x, d⟫_ℝ +
        (Real.exp (lam * ‖d‖) - 1 - lam * ‖d‖) *
          Real.cosh (lam * Real.sqrt (‖x‖ ^ 2 + η ^ 2)))
      (𝓝[>] 0)
      (𝓝 (Real.cosh (lam * ‖x‖) +
        lam ^ 2 * Real.sincosh (lam * ‖x‖) * ⟪x, d⟫_ℝ +
        (Real.exp (lam * ‖d‖) - 1 - lam * ‖d‖) * Real.cosh (lam * ‖x‖))) :=
    ((hcosh_x.add ((tendsto_const_nhds.mul hsinc_x).mul tendsto_const_nhds)).add
      (tendsto_const_nhds.mul hcosh_x))
  refine le_of_tendsto_of_tendsto hlhs hrhs ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact cosh_mul_sqrt_norm_add_sq_le hlam hη x d

/-- **Pinelis's one-step hyperbolic-cosine cumulant bound**: in any real inner product space $H$,
if $0 \le R$, $0 \le \lambda$, $\lambda R < 3$, and $\|d\| \le R$, then
$$\cosh(\lambda \|x + d\|) \le \cosh(\lambda \|x\|)
  + \lambda^2 \, \mathrm{sincosh}(\lambda \|x\|) \, \langle x, d \rangle_{\mathbb{R}}
  + \mathrm{freedmanCumulant}(R, \lambda) \, \|d\|^2 \, \cosh(\lambda \|x\|).$$ -/
theorem cosh_mul_norm_add_le_freedmanCumulant {R lam : ℝ} (hR : 0 ≤ R) (hlam : 0 ≤ lam)
    (hlamR : lam * R < 3) (x : H) {d : H} (hd : ‖d‖ ≤ R) :
    Real.cosh (lam * ‖x + d‖) ≤
      Real.cosh (lam * ‖x‖) +
        lam ^ 2 * Real.sincosh (lam * ‖x‖) * ⟪x, d⟫_ℝ +
        freedmanCumulant R lam * ‖d‖ ^ 2 * Real.cosh (lam * ‖x‖) := by
  have h1 := cosh_mul_norm_add_le hlam x d
  have h2 := mul_le_mul_of_nonneg_right
    (exp_mul_norm_sub_one_sub_le_freedmanCumulant hR hlam hlamR hd)
    (Real.cosh_pos (lam * ‖x‖)).le
  linarith

end DeterministicBound

end InnerProductSpace
