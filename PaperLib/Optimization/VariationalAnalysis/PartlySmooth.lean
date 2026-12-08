/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.LimitingSumRule
public import PaperLib.Optimization.VariationalAnalysis.ProxRegularSet
public import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
public import Mathlib.Analysis.Convex.Intrinsic
public import TauCeti.Analysis.Convex.Recession.Basic

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Subderivatives, Subdifferential Regularity, and Partly Smooth Functions

Extended-real subderivatives, finite-dimensional normal-tangent polarity and subdifferential
regularity, and partly smooth functions and sets in real Hilbert spaces, building on
`ProxRegularSet`:

1. **Subderivatives (`subderiv`)**: epigraphical lower directional derivative, local congruence,
   monotonicity, smooth perturbation invariance, directional-limit evaluation for locally
   Lipschitz functions, and the epigraphical contingent tangent upper bound.
2. **Normal-tangent polarity and subdifferential regularity (`IsSubdiffRegularAt`)**:
   finite-dimensional inclusion `(innerLimitingNormalCone C zBar)° ⊆ posTangentConeAt C zBar` on
   closed sets, subdifferential regularity for locally Lipschitz prox-regular functions and closed
   convex indicator functionals, and $C^1$ perturbation rules.
3. **Partly smooth functions and sets (`IsPartlySmoothOfOrderAt`, `IsPartlySmoothAt`,
   `IsPartlySmoothSetAt`)**: order monotonicity, indicator order-$2$ equivalence, $C^k$ smooth
   perturbation invariance, normal-space affine-span identity for `innerLimitingSubdiff`,
   intrinsic-interior normal ball inclusion, and concrete planar witnesses.

## Main declarations

- `subderiv`, `subderiv_congr_nhds`, `subderiv_mono_of_eq`, `subderiv_add_coe_of_hasFDerivAt`,
  `subderiv_add_coe_of_hasStrictFDerivAt`, `subderiv_coe_eq_of_hasFDerivAt`,
  `subderiv_coe_eq_of_isLocallyLipschitzAt`, `subderiv_le_of_mem_posTangentConeAt_epigraph`.
- `polarCone_innerLimitingNormalCone_subset_posTangentConeAt`, `IsSubdiffRegularAt`,
  `IsSubdiffRegularAt.innerLimitingSubdiff_eq`, `IsSubdiffRegularAt.innerHorizonSubdiff_eq`,
  `isSubdiffRegularAt_iff_of_nonempty`, `isSubdiffRegularAt_of_convex_epigraph`,
  `IsProxRegularAt.isSubdiffRegularAt_of_isLocallyLipschitzAt`,
  `isSubdiffRegularAt_charIndicator_of_isClosed_convex`,
  `isSubdiffRegularAt_neg_sqrt_nonneg_zero`, `not_isSubdiffRegularAt_neg_sqrt_abs_zero`,
  `innerFrechetSubdiff_add_coe_of_contDiffOn`, `innerLimitingSubdiff_add_coe_of_contDiffOn`,
  `innerHorizonSubdiff_add_coe_of_contDiffOn`, `IsSubdiffRegularAt.add_coe_of_contDiffOn`.
- `IsPartlySmoothOfOrderAt`, `IsPartlySmoothAt`, `IsPartlySmoothSetAt`,
  `IsPartlySmoothOfOrderAt.mono`, `IsPartlySmoothOfOrderAt.isPartlySmoothAt`,
  `isPartlySmoothSetAt_iff_ofOrder_two`, `IsPartlySmoothOfOrderAt.add_coe_of_contDiffOn`,
  `IsPartlySmoothAt.add_coe_of_contDiffOn`,
  `IsPartlySmoothAt.direction_affineSpan_innerLimitingSubdiff`,
  `IsPartlySmoothAt.exists_ball_normalCone_subset_innerLimitingSubdiff`,
  `isPartlySmoothAt_abs_fst_zero`, `not_isPartlySmoothAt_sq_fst_singleton_zero`.

## Source correspondence

- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998.
- W. L. Hare and A. S. Lewis, *Identifying active constraints via partial smoothness and
  prox-regularity*, J. Convex Anal. 11(2) (2004), 251–266.
- A. S. Lewis, *Active sets, nonsmoothness, and sensitivity*, SIAM J. Optim. 13(3) (2002),
  702–725.
-/

@[expose] public section

open Filter Function Set
open scoped Topology NNReal Pointwise InnerProductSpace ContDiff

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma ereal_liminf_mono {α : Type*} {l : Filter α} {u v : α → EReal} (h : u ≤ᶠ[l] v) :
    Filter.liminf u l ≤ Filter.liminf v l := by
  rw [liminf_eq, liminf_eq]
  exact sSup_le_sSup fun _ ha ↦ (ha.and h).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma liminf_le_liminf_comp_of_tendsto {α β : Type*} {l : Filter α} {l' : Filter β}
    {Φ : α → β} (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.liminf g l' ≤ Filter.liminf (fun x ↦ g (Φ x)) l := by
  rw [liminf_eq, liminf_eq]; exact sSup_le_sSup fun _ ha ↦ hΦ.eventually ha

private lemma ereal_mul_add_coe_split {τ : ℝ} (hτ : 0 < τ) (a : EReal) (b c : ℝ) :
    ((τ⁻¹ : ℝ) : EReal) * (a + ((b + c : ℝ) : EReal)) =
      ((τ⁻¹ : ℝ) : EReal) * (a + (b : EReal)) + ((τ⁻¹ * c : ℝ) : EReal) := by
  have hpos : (0 : EReal) < ((τ⁻¹ : ℝ) : EReal) := EReal.coe_pos.2 (inv_pos.2 hτ)
  cases a with
  | bot => simp [EReal.mul_bot_of_pos hpos]
  | top => rw [EReal.top_add_coe, EReal.top_add_coe, EReal.mul_top_of_pos hpos, EReal.top_add_coe]
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add]
    congr 1; ring

private lemma ereal_neg_add_coe_lt {a b : EReal} (r : ℝ) (h : -a < b) :
    -(a + (r : EReal)) < b + ((-r : ℝ) : EReal) := by
  cases a with
  | bot => simp at h
  | top =>
    rw [EReal.top_add_coe]; change (⊥ : EReal) < b + ((-r : ℝ) : EReal)
    cases b with
    | bot => simp at h
    | top => rw [EReal.top_add_coe]; exact bot_lt_iff_ne_bot.2 top_ne_bot
    | coe s => rw [← EReal.coe_add]; exact EReal.bot_lt_coe _
  | coe s =>
    rw [← EReal.coe_add, ← EReal.coe_neg]
    cases b with
    | bot => rw [← EReal.coe_neg] at h; exact False.elim ((EReal.bot_lt_coe (-s)).not_gt h)
    | top => rw [EReal.top_add_coe]; exact EReal.coe_lt_top _
    | coe t =>
      rw [← EReal.coe_neg, EReal.coe_lt_coe_iff] at h
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith

private lemma toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H) : InnerProductSpace.toDual ℝ H g = innerSL ℝ g := by ext v; rfl

private lemma innerSL_toDual_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ξ : H →L[ℝ] ℝ) :
    innerSL ℝ ((InnerProductSpace.toDual ℝ H).symm ξ) = ξ := by
  rw [← toDual_eq_innerSL, LinearIsometryEquiv.apply_symm_apply]

private lemma innerSL_injective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Function.Injective (innerSL ℝ : H → H →L[ℝ] ℝ) := fun x y hxy ↦ by
  have h1 := DFunLike.congr_fun hxy (x - y); simp only [innerSL_apply_apply] at h1
  exact sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 (by rw [inner_sub_left, h1, sub_self]))

private lemma hasFDerivAt_norm_of_ne_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {y : H} (hy : y ≠ 0) :
    HasFDerivAt (fun w : H ↦ ‖w‖) ((‖y‖)⁻¹ • innerSL ℝ y) y := by
  have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hcomp := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sqrt (pow_pos hpos 2).ne'
  rw [show (fun w : H ↦ √(‖w‖ ^ 2)) = fun w ↦ ‖w‖ from
    funext fun w ↦ Real.sqrt_sq (norm_nonneg w), Real.sqrt_sq hpos.le] at hcomp
  refine hcomp.congr_fderiv ?_; ext v; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  field_simp [hpos.ne']; ring

/-! ### 1. Subderivatives (`subderiv`) -/

section Subderiv

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The extended-real subderivative `df(x)(wBar)` of `f : E → EReal` at `x` in direction `wBar`,
defined as the lower limit of `τ⁻¹ * (f (x + τ • w) - (f x).toReal)` as `(τ, w) → (0⁺, wBar)`. -/
noncomputable def subderiv (f : E → EReal) (x wBar : E) : EReal :=
  Filter.liminf
    (fun p : ℝ × E ↦ ((p.1⁻¹ : ℝ) : EReal) * (f (x + p.1 • p.2) + (-(f x).toReal : ℝ)))
    (𝓝[>] (0 : ℝ) ×ˢ 𝓝 wBar)

/-- Definitional unfolding of `VariationalAnalysis.subderiv`. -/
theorem subderiv_def (f : E → EReal) (x wBar : E) :
    subderiv f x wBar = Filter.liminf
      (fun p : ℝ × E ↦ ((p.1⁻¹ : ℝ) : EReal) * (f (x + p.1 • p.2) + (-(f x).toReal : ℝ)))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 wBar) := rfl

/-- Evaluation formula for `VariationalAnalysis.subderiv`. -/
theorem subderiv_apply (f : E → EReal) (x wBar : E) :
    subderiv f x wBar = Filter.liminf
      (fun p : ℝ × E ↦ ((p.1⁻¹ : ℝ) : EReal) * (f (x + p.1 • p.2) + (-(f x).toReal : ℝ)))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 wBar) := rfl

/-- Local congruence of `subderiv`: if `f₁ =ᶠ[𝓝 x] f₂`, then
`subderiv f₁ x w = subderiv f₂ x w`. -/
theorem subderiv_congr_nhds {f₁ f₂ : E → EReal} {x : E} (h : f₁ =ᶠ[𝓝 x] f₂) (w : E) :
    subderiv f₁ x w = subderiv f₂ x w := by
  have hcont : Continuous (fun p : ℝ × E ↦ x + p.1 • p.2) :=
    continuous_const.add (continuous_fst.smul continuous_snd)
  have htend₀ : Tendsto (fun p : ℝ × E ↦ x + p.1 • p.2) (𝓝 ((0 : ℝ), w)) (𝓝 x) := by
    simpa using hcont.tendsto ((0 : ℝ), w)
  have htend : Tendsto (fun p : ℝ × E ↦ x + p.1 • p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) (𝓝 x) :=
    htend₀.mono_left (by rw [nhds_prod_eq]; exact prod_mono nhdsWithin_le_nhds le_rfl)
  rw [subderiv_def, subderiv_def, h.eq_of_nhds]
  exact Filter.liminf_congr ((htend.eventually h).mono fun p hp ↦ by rw [hp])

/-- Pointwise monotonicity of `subderiv` when `f₁ ≤ f₂` globally and `f₁ x = f₂ x`. -/
theorem subderiv_mono_of_eq {f₁ f₂ : E → EReal} {x : E}
    (hle : ∀ z, f₁ z ≤ f₂ z) (hx : f₁ x = f₂ x) (w : E) :
    subderiv f₁ x w ≤ subderiv f₂ x w := by
  rw [subderiv_def, subderiv_def, hx]
  refine ereal_liminf_mono ?_
  filter_upwards [prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) univ_mem] with p ⟨hp, _⟩
  exact mul_le_mul_of_nonneg_left (add_le_add_left (hle _) _)
    (EReal.coe_nonneg.2 (inv_nonneg.2 (show (0 : ℝ) < p.1 from hp).le))

private lemma tendsto_secant_of_hasFDerivAt {g : E → ℝ} {L : E →L[ℝ] ℝ} {x w : E}
    (hg : HasFDerivAt g L x) :
    Tendsto (fun p : ℝ × E ↦ p.1⁻¹ * (g (x + p.1 • p.2) - g x))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) (𝓝 (L w)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let M : ℝ := ‖w‖ + 1; have hM : 0 < M := by positivity
  have hη : 0 < ε / (2 * M) := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hbd⟩ := Metric.mem_nhds_iff.1 (hg.isLittleO.bound hη)
  let r_u : ℝ := min 1 (ε / (2 * (‖L‖ + 1)))
  have hr_u : 0 < r_u := lt_min zero_lt_one (div_pos hε (by positivity))
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT (div_pos hδ hM)) (Metric.ball_mem_nhds w hr_u)]
    with p ⟨⟨ht0, ht_lt⟩, hu_ball⟩
  have hu_norm : ‖p.2‖ ≤ M := by
    have h1 : ‖p.2 - w‖ < 1 := by
      simpa [dist_eq_norm] using (Metric.mem_ball.1 hu_ball).trans_le (min_le_left _ _)
    linarith [norm_sub_norm_le p.2 w]
  have hx_mem : x + p.1 • p.2 ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
    exact (mul_le_mul_of_nonneg_left hu_norm ht0.le).trans_lt
      ((mul_lt_mul_of_pos_right ht_lt hM).trans_eq (div_mul_cancel₀ δ hM.ne'))
  have herr : ‖g (x + p.1 • p.2) - g x - L (x + p.1 • p.2 - x)‖ ≤
      ε / (2 * M) * ‖x + p.1 • p.2 - x‖ := hbd hx_mem
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le, Real.norm_eq_abs,
    L.map_smul, smul_eq_mul] at herr
  have hL_diff : |L (p.2 - w)| < ε / 2 := by
    have hu2 : ‖p.2 - w‖ < ε / (2 * (‖L‖ + 1)) := by
      simpa [dist_eq_norm] using (Metric.mem_ball.1 hu_ball).trans_le (min_le_right _ _)
    exact ((Real.norm_eq_abs _ ▸ L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (show ‖L‖ ≤ ‖L‖ + 1 by linarith) (norm_nonneg _))).trans_lt <|
        (mul_lt_mul_of_pos_left hu2 (by positivity)).trans_eq
          (by field_simp [show ‖L‖ + 1 ≠ 0 by positivity])
  have hq_err : |p.1⁻¹ * (g (x + p.1 • p.2) - g x - p.1 * L p.2)| ≤ ε / 2 := by
    rw [abs_mul, abs_of_pos (inv_pos.2 ht0), inv_mul_le_iff₀ ht0]
    exact herr.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_norm ht0.le)
      hη.le).trans_eq (by field_simp [hM.ne']))
  rw [Real.dist_eq, show p.1⁻¹ * (g (x + p.1 • p.2) - g x) - L w =
    p.1⁻¹ * (g (x + p.1 • p.2) - g x - p.1 * L p.2) + L (p.2 - w) by
      rw [map_sub]; field_simp [ht0.ne']; ring]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Exact smooth perturbation rule for `subderiv` under Fréchet differentiability. -/
theorem subderiv_add_coe_of_hasFDerivAt {f : E → EReal} {g : E → ℝ} {L : E →L[ℝ] ℝ} {x : E}
    (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) (hg : HasFDerivAt g L x) (w : E) :
    subderiv (fun z ↦ f z + (g z : EReal)) x w = subderiv f x w + (L w : EReal) := by
  let l := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 w
  have hl_ne : l.NeBot := Filter.prod_neBot.2 ⟨inferInstance, inferInstance⟩
  let U : ℝ × E → EReal :=
    fun p ↦ ((p.1⁻¹ : ℝ) : EReal) * (f (x + p.1 • p.2) + (-(f x).toReal : ℝ))
  let Q : ℝ × E → EReal := fun p ↦ ((p.1⁻¹ * (g (x + p.1 • p.2) - g x) : ℝ) : EReal)
  have htr : (f x + (g x : EReal)).toReal = (f x).toReal + g x := by
    conv_lhs => rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.toReal_coe]
  have hev : (fun p : ℝ × E ↦ ((p.1⁻¹ : ℝ) : EReal) *
      ((f (x + p.1 • p.2) + (g (x + p.1 • p.2) : EReal)) +
        (-(f x + (g x : EReal)).toReal : ℝ))) =ᶠ[l] U + Q := by
    filter_upwards [prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) univ_mem]
      with p ⟨hp, _⟩
    dsimp only [Pi.add_apply, U, Q]
    rw [htr, add_assoc (f _), ← EReal.coe_add,
      show g (x + p.1 • p.2) + -((f x).toReal + g x) =
        -(f x).toReal + (g (x + p.1 • p.2) - g x) by ring]
    exact ereal_mul_add_coe_split hp (f (x + p.1 • p.2))
      (-(f x).toReal) (g (x + p.1 • p.2) - g x)
  have hQ_tend : Tendsto Q l (𝓝 (L w : EReal)) :=
    (continuous_coe_real_ereal.tendsto (L w)).comp (tendsto_secant_of_hasFDerivAt hg)
  have hQ_liminf : Filter.liminf Q l = (L w : EReal) := hQ_tend.liminf_eq
  have hQ_limsup : Filter.limsup Q l = (L w : EReal) := hQ_tend.limsup_eq
  rw [subderiv_def, subderiv_def, Filter.liminf_congr hev]
  refine le_antisymm ?_ ?_
  · rw [add_comm U Q]
    have hle := EReal.liminf_add_le (f := l) (u := Q) (v := U)
      (.inl (by rw [hQ_limsup]; exact EReal.coe_ne_bot _))
      (.inl (by rw [hQ_limsup]; exact EReal.coe_ne_top _))
    rwa [hQ_limsup, add_comm (L w : EReal)] at hle
  · have hle := EReal.le_liminf_add (f := l) (u := U) (v := Q); rwa [hQ_liminf] at hle

/-- Smooth perturbation rule for `subderiv` under strict Fréchet differentiability. -/
theorem subderiv_add_coe_of_hasStrictFDerivAt {f : E → EReal} {g : E → ℝ} {L : E →L[ℝ] ℝ} {x : E}
    (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) (hg : HasStrictFDerivAt g L x) (w : E) :
    subderiv (fun z ↦ f z + (g z : EReal)) x w = subderiv f x w + (L w : EReal) :=
  subderiv_add_coe_of_hasFDerivAt hbot htop hg.hasFDerivAt w

/-- For a Fréchet-differentiable real function `g`,
`subderiv (fun z ↦ (g z : EReal)) x w = L w`. -/
theorem subderiv_coe_eq_of_hasFDerivAt {g : E → ℝ} {L : E →L[ℝ] ℝ} {x : E}
    (hg : HasFDerivAt g L x) (w : E) :
    subderiv (fun z ↦ (g z : EReal)) x w = (L w : EReal) := by
  have h := subderiv_add_coe_of_hasFDerivAt (f := fun _ ↦ (0 : EReal))
    EReal.zero_ne_bot EReal.zero_ne_top hg w
  have h0 : subderiv (fun _ : E ↦ (0 : EReal)) x w = 0 := by
    have : (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w).NeBot := Filter.prod_neBot.2 ⟨inferInstance, inferInstance⟩
    rw [subderiv_def]; simp [Filter.liminf_const]
  simpa [h0] using h

/-- For a locally Lipschitz function `g : E → ℝ` at `x` admitting a right-hand directional
derivative `d` in direction `w`, `subderiv (fun z ↦ (g z : EReal)) x w = (d : EReal)`. -/
theorem subderiv_coe_eq_of_isLocallyLipschitzAt {g : E → ℝ} {x w : E} {d : ℝ}
    (hg : IsLocallyLipschitzAt g x)
    (hdir : Tendsto (fun t : ℝ ↦ (g (x + t • w) - g x) / t) (𝓝[>] (0 : ℝ)) (𝓝 d)) :
    subderiv (fun z ↦ (g z : EReal)) x w = (d : EReal) := by
  obtain ⟨K, hK_nn, U, hU, hlip⟩ := hg; obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  let l := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 w
  have hl_ne : l.NeBot := Filter.prod_neBot.2 ⟨inferInstance, inferInstance⟩
  have htend_real : Tendsto (fun p : ℝ × E ↦ p.1⁻¹ * (g (x + p.1 • p.2) - g x)) l (𝓝 d) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let M : ℝ := ‖w‖ + 1; have hM : 0 < M := by positivity
    let r_u : ℝ := min 1 (ε / (2 * (K + 1)))
    have hr_u : 0 < r_u := lt_min zero_lt_one (div_pos hε (by positivity))
    filter_upwards [prod_mem_prod (Filter.inter_mem (Ioo_mem_nhdsGT (div_pos hr hM))
        (hdir.eventually (Metric.ball_mem_nhds d (half_pos hε))))
      (Metric.ball_mem_nhds w hr_u)] with p ⟨⟨⟨ht0, ht_lt⟩, ht_dir⟩, hu_ball⟩
    have hu_norm : ‖p.2‖ ≤ M := by
      have h1 : ‖p.2 - w‖ < 1 := by
        simpa [dist_eq_norm] using (Metric.mem_ball.1 hu_ball).trans_le (min_le_left _ _)
      linarith [norm_sub_norm_le p.2 w]
    have hmemU : ∀ u : E, ‖u‖ ≤ M → x + p.1 • u ∈ U := fun u hu ↦ hball <| Metric.mem_ball.2 <| by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
      exact (mul_le_mul_of_nonneg_left hu ht0.le).trans_lt
        ((mul_lt_mul_of_pos_right ht_lt hM).trans_eq (div_mul_cancel₀ r hM.ne'))
    have hdiff_lip : |p.1⁻¹ * (g (x + p.1 • p.2) - g x) - (g (x + p.1 • w) - g x) / p.1| <
        ε / 2 := by
      have h1 : |g (x + p.1 • p.2) - g (x + p.1 • w)| ≤ K * (p.1 * ‖p.2 - w‖) := by
        have hl := hlip _ (hmemU p.2 hu_norm) _ (hmemU w (by dsimp [M]; linarith))
        rwa [show (x + p.1 • p.2) - (x + p.1 • w) = p.1 • (p.2 - w) by rw [smul_sub]; abel,
          norm_smul, Real.norm_of_nonneg ht0.le] at hl
      have hu2 : ‖p.2 - w‖ < ε / (2 * (K + 1)) := by
        simpa [dist_eq_norm] using (Metric.mem_ball.1 hu_ball).trans_le (min_le_right _ _)
      rw [show p.1⁻¹ * (g (x + p.1 • p.2) - g x) - (g (x + p.1 • w) - g x) / p.1 =
        p.1⁻¹ * (g (x + p.1 • p.2) - g (x + p.1 • w)) by field_simp [ht0.ne']; ring,
        abs_mul, abs_of_pos (inv_pos.2 ht0)]
      exact ((mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 ht0.le)).trans_eq
        (by field_simp [ht0.ne'])).trans_lt <| (mul_le_mul_of_nonneg_right
          (show K ≤ K + 1 by linarith) (norm_nonneg _)).trans_lt <|
            (mul_lt_mul_of_pos_left hu2 (by positivity)).trans_eq
              (by field_simp [show K + 1 ≠ 0 by positivity])
    have hd_dist : |(g (x + p.1 • w) - g x) / p.1 - d| < ε / 2 := by
      simpa [Metric.mem_ball, Real.dist_eq] using ht_dir
    rw [Real.dist_eq, show p.1⁻¹ * (g (x + p.1 • p.2) - g x) - d =
      (p.1⁻¹ * (g (x + p.1 • p.2) - g x) - (g (x + p.1 • w) - g x) / p.1) +
        ((g (x + p.1 • w) - g x) / p.1 - d) by ring]
    exact (abs_add_le _ _).trans_lt (by linarith)
  rw [subderiv_def, Filter.liminf_congr (Filter.Eventually.mono
    (prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) univ_mem) fun p _ ↦ by
      rw [EReal.toReal_coe, ← EReal.coe_add, ← EReal.coe_mul, ← sub_eq_add_neg])]
  exact ((continuous_coe_real_ereal.tendsto d).comp htend_real).liminf_eq

/-- Epigraphical contingent tangent upper bound for `subderiv`: if `(w, α)` belongs to the
positive Bouligand tangent cone to `epigraph f` at `(x, (f x).toReal)`, then
`subderiv f x w ≤ α`. -/
theorem subderiv_le_of_mem_posTangentConeAt_epigraph {f : E → EReal} {x w : E} {α : ℝ}
    (htan : (w, α) ∈ posTangentConeAt (epigraph f) (x, (f x).toReal)) :
    subderiv f x w ≤ (α : EReal) := by
  obtain ⟨h, q, hh_pos, hh0, hq_lim, hmem⟩ := mem_posTangentConeAt_iff_exists_seq_pos.1 htan
  have hΦ : Tendsto (fun n ↦ (h n, (q n).1)) atTop (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) :=
    (tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall hh_pos⟩).prodMk
      ((continuous_fst.tendsto (w, α)).comp hq_lim)
  have hcomp := liminf_le_liminf_comp_of_tendsto hΦ
    (fun p : ℝ × E ↦ ((p.1⁻¹ : ℝ) : EReal) * (f (x + p.1 • p.2) + (-(f x).toReal : ℝ)))
  have hle_seq : (fun n ↦ (((h n)⁻¹ : ℝ) : EReal) *
      (f (x + h n • (q n).1) + (-(f x).toReal : ℝ))) ≤ᶠ[atTop]
      fun n ↦ (((q n).2 : ℝ) : EReal) := Eventually.of_forall fun n ↦ by
    calc (((h n)⁻¹ : ℝ) : EReal) * (f (x + h n • (q n).1) + (-(f x).toReal : ℝ))
        ≤ (((h n)⁻¹ : ℝ) : EReal) *
            ((((f x).toReal + h n * (q n).2 : ℝ) : EReal) + (-(f x).toReal : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add_left (hmem n) _)
            (EReal.coe_nonneg.2 (inv_nonneg.2 (hh_pos n).le))
      _ = (((q n).2 : ℝ) : EReal) := by
          rw [← EReal.coe_add, ← EReal.coe_mul]; congr 1; field_simp [(hh_pos n).ne']; ring
  have hlim_α : Filter.liminf (fun n ↦ (((q n).2 : ℝ) : EReal)) atTop = (α : EReal) :=
    ((continuous_coe_real_ereal.tendsto α).comp
      ((continuous_snd.tendsto (w, α)).comp hq_lim)).liminf_eq
  rw [subderiv_def]; exact hcomp.trans ((ereal_liminf_mono hle_seq).trans_eq hlim_α)

end Subderiv

/-! ### 2. Normal-Tangent Polarity & Subdifferential Regularity (`IsSubdiffRegularAt`) -/

section PolarityAndSubdiffRegularity

/-- **Finite-dimensional normal-tangent polarity inclusion**: for a closed subset `C` of a
finite-dimensional real inner product space `H` and `zBar ∈ C`, the polar cone of
`innerLimitingNormalCone C zBar` is contained in `posTangentConeAt C zBar`. -/
theorem polarCone_innerLimitingNormalCone_subset_posTangentConeAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {C : Set H} (hC : IsClosed C) {zBar : H} (hzBar : zBar ∈ C) :
    Metric.polarCone (innerLimitingNormalCone C zBar) ⊆ posTangentConeAt C zBar := by
  let g : H → ℝ := fun z ↦ Metric.infDist z C
  have hC_ne : C.Nonempty := ⟨zBar, hzBar⟩
  have hg_lip1 : IsLocallyLipschitzWithAt 1 g zBar :=
    ⟨zero_le_one, Set.univ, univ_mem, fun y _ z _ ↦ by
      rw [one_mul, abs_le]
      have h1 := Metric.infDist_le_infDist_add_dist (x := y) (y := z) (s := C)
      have h2 := Metric.infDist_le_infDist_add_dist (x := z) (y := y) (s := C)
      rw [dist_eq_norm] at h1; rw [dist_comm z y, dist_eq_norm] at h2
      dsimp [g]; constructor <;> linarith⟩
  have hg_lip : IsLocallyLipschitzAt g zBar := ⟨1, hg_lip1⟩
  have hgrad_mem : ∀ u : H, DifferentiableAt ℝ g u →
      ∃ p ∈ nearestPts C u, fderiv ℝ g u ∈ frechetNormalCone C p := fun u hdu ↦ by
    by_cases huC : u ∈ C
    · refine ⟨u, self_mem_nearestPts huC, ?_⟩
      rw [IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun z ↦ by
        simp [g, Metric.infDist_zero_of_mem huC, Metric.infDist_nonneg])]
      exact zero_mem_frechetNormalCone_iff.2 huC
    · obtain ⟨p, hp⟩ := nonempty_nearestPts_of_isClosed hC_ne hC u
      have hnorm_fd : HasFDerivAt (fun z : H ↦ ‖z - p‖) ((‖u - p‖)⁻¹ • innerSL ℝ (u - p)) u :=
        (hasFDerivAt_norm_of_ne_zero (show u - p ≠ 0 from sub_ne_zero.2 fun h ↦ huC (h ▸ hp.1))
          ).comp u ((hasFDerivAt_id u).sub_const p) |>.congr_fderiv (by ext w; simp)
      have hzero : fderiv ℝ g u - (‖u - p‖)⁻¹ • innerSL ℝ (u - p) = 0 := by
        rw [← (hdu.hasFDerivAt.sub hnorm_fd).fderiv]
        exact IsLocalMax.fderiv_eq_zero <| Filter.Eventually.of_forall fun z ↦ by
          have h1 : g u = ‖u - p‖ := by
            rw [← dist_eq_norm]; exact (mem_nearestPts_iff_dist_eq_infDist.1 hp).2.symm
          have h2 : g z ≤ ‖z - p‖ := by
            rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hp.1
          change g z - ‖z - p‖ ≤ g u - ‖u - p‖; linarith
      refine ⟨p, hp, ?_⟩
      rw [show fderiv ℝ g u = innerSL ℝ ((‖u - p‖)⁻¹ • (u - p)) by
        rw [sub_eq_zero.1 hzero]; ext w; simp, ← mem_innerFrechetNormalCone_iff]
      exact smul_mem_innerFrechetNormalCone (inv_nonneg.2 (norm_nonneg _))
        (sub_mem_innerFrechetNormalCone_of_mem_nearestPts hp)
  have hB_sub : bouligandJacobian g zBar ⊆ limitingNormalCone C zBar := by
    rintro M ⟨u, hu, hdu, hflim⟩; choose p hp hfn using fun k ↦ hgrad_mem (u k) (hdu k)
    refine ⟨p, fun k ↦ fderiv ℝ g (u k), hfn, tendsto_iff_dist_tendsto_zero.2 <|
      squeeze_zero (g := fun k ↦ 2 * dist (u k) zBar) (fun _ ↦ dist_nonneg) (fun k ↦ by
        have := dist_triangle (p k) (u k) zBar; rw [dist_comm (p k) (u k)] at this
        linarith [(hp k).2 zBar hzBar])
        (by simpa using (tendsto_iff_dist_tendsto_zero.1 hu).const_mul 2), hflim⟩
  intro v hv
  have hclarke_nonpos : ∀ ξ ∈ clarkeSubdiff g zBar, ξ v ≤ 0 := by
    rw [← clarkeJacobian_eq_clarkeSubdiff hg_lip, clarkeJacobian_def]
    refine fun ξ hξ ↦ convexHull_min (t := {ξ : H →L[ℝ] ℝ | ξ v ≤ 0}) (fun ξ hξ ↦ ?_)
      (fun a ha b hb s t hs ht _ ↦ add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs ha)
        (mul_nonpos_of_nonneg_of_nonpos ht hb)) hξ
    change ξ v ≤ 0; rw [← innerSL_toDual_symm ξ]
    change ⟪(InnerProductSpace.toDual ℝ H).symm ξ, v⟫_ℝ ≤ 0; rw [real_inner_comm]
    exact Metric.mem_polarCone_iff.1 hv _ (by
      rw [mem_innerLimitingNormalCone_iff, innerSL_toDual_symm]; exact hB_sub hξ)
  have hudd_nonpos : upperDirDeriv g zBar v ≤ 0 :=
    (upperDirDeriv_le_clarkeDirDeriv g zBar v).trans <| hg_lip1.clarkeDirDeriv_eq_iSup v ▸
      iSup₂_le fun ξ hξ ↦ EReal.coe_nonpos.2 (hclarke_nonpos ξ hξ)
  have hquot_lim : Tendsto (fun t : ℝ ↦ g (zBar + t • v) / t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hlt := hudd_nonpos.trans_lt (EReal.coe_pos.2 hε)
    rw [upperDirDeriv_def, limsup_eq, sInf_lt_iff] at hlt; obtain ⟨a, ha_ev, ha_lt⟩ := hlt
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), ha_ev] with t ht0 ht_le
    have ht_lt : (((g (zBar + t • v) - g zBar) / t : ℝ) : EReal) < (ε : EReal) :=
      ht_le.trans_lt ha_lt
    rw [show g zBar = 0 from Metric.infDist_zero_of_mem hzBar, sub_zero,
      EReal.coe_lt_coe_iff] at ht_lt
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg Metric.infDist_nonneg ht0.le)]
  let t : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by dsimp [t]; positivity
  have ht0 : Tendsto t atTop (𝓝 0) := by
    simpa [t, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  choose p hp using fun k ↦ nonempty_nearestPts_of_isClosed hC_ne hC (zBar + t k • v)
  let w : ℕ → H := fun k ↦ (t k)⁻¹ • (p k - zBar)
  refine mem_posTangentConeAt_iff_exists_seq_pos.2 ⟨t, w, ht_pos, ht0, ?_, fun k ↦ ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine (hquot_lim.comp (tendsto_nhdsWithin_iff.2 ⟨ht0, Eventually.of_forall ht_pos⟩)).congr
      fun k ↦ ?_
    dsimp only [Function.comp_apply, w]
    have hdist : ‖(zBar + t k • v) - p k‖ = g (zBar + t k • v) := by
      rw [← dist_eq_norm]; exact (mem_nearestPts_iff_dist_eq_infDist.1 (hp k)).2
    have hvec : (t k)⁻¹ • (p k - zBar) - v = -((t k)⁻¹ • ((zBar + t k • v) - p k)) := by
      rw [smul_sub, smul_sub, smul_add, inv_smul_smul₀ (ht_pos k).ne']; abel
    rw [hvec, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (ht_pos k).le), hdist,
      div_eq_inv_mul]
  · rw [show zBar + t k • w k = p k by
      dsimp [w]; rw [smul_inv_smul₀ (ht_pos k).ne', add_sub_cancel]]
    exact (hp k).1

private lemma comp_fst_mem_limitingNormalCone_of_mem_horizonSubdiff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {x : E} {ξ : E →L[ℝ] ℝ}
    (hξ : ξ ∈ horizonSubdiff f x) :
    ξ.comp (ContinuousLinearMap.fst ℝ E ℝ) ∈
      limitingNormalCone (epigraph f) (x, (f x).toReal) := by
  rcases hξ with ⟨_, _, u, η, t, ht_pos, ht0, hmem, hu, hval, htη⟩
  refine ⟨fun n ↦ (u n, (f (u n)).toReal), fun n ↦ t n • epigraphLinear (η n), fun n ↦
    smul_mem_frechetNormalCone (ht_pos n).le
      ((mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone
        (EReal.coe_toReal (hmem n).2.1 (hmem n).1).symm).1 (hmem n)),
    hu.prodMk_nhds hval, ?_⟩
  have hlim1 := (((ContinuousLinearMap.compL ℝ (E × ℝ) E ℝ).flip
    (ContinuousLinearMap.fst ℝ E ℝ)).continuous.tendsto ξ).comp htη
  have hlim2 : Tendsto (fun n ↦ t n • ContinuousLinearMap.snd ℝ E ℝ) atTop (𝓝 0) := by
    simpa [zero_smul] using ht0.smul_const (ContinuousLinearMap.snd ℝ E ℝ)
  simpa [sub_zero] using (hlim1.sub hlim2).congr fun n ↦
    ContinuousLinearMap.ext fun ⟨v, s⟩ ↦ by simp [epigraphLinear_apply, mul_sub]

private lemma epigraph_limitingNormal_cases_at {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → EReal} {x : H}
    (hf : IsLocallyLowerSemicontinuousAt f x) {Φ : (H × ℝ) →L[ℝ] ℝ}
    (hΦ : Φ ∈ limitingNormalCone (epigraph f) (x, (f x).toReal)) :
    Φ = (Φ.comp (.inl ℝ H ℝ)).comp (.fst ℝ H ℝ) + Φ (0, 1) • (.snd ℝ H ℝ) ∧
      ((Φ (0, 1) < 0 ∧ (-(Φ (0, 1)))⁻¹ • Φ.comp (.inl ℝ H ℝ) ∈ limitingSubdiff f x) ∨
        (Φ (0, 1) = 0 ∧ Φ.comp (.inl ℝ H ℝ) ∈ horizonSubdiff f x)) := by
  have hfx : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hf.ne_top hf.ne_bot).symm
  have hdecomp : Φ = (Φ.comp (.inl ℝ H ℝ)).comp (.fst ℝ H ℝ) + Φ (0, 1) • (.snd ℝ H ℝ) :=
    ContinuousLinearMap.ext fun ⟨v, t⟩ ↦ by
      have h : (v, t) = (v, 0) + t • ((0 : H), (1 : ℝ)) := by ext <;> simp
      change Φ (v, t) = Φ (v, 0) + Φ (0, 1) * t; conv_lhs => rw [h]
      rw [Φ.map_add, Φ.map_smul, smul_eq_mul]; ring
  have hsnd_np : Φ (0, 1) ≤ 0 := by
    rcases hΦ with ⟨p, Ψ, hmem, _, hΨ⟩
    refine le_of_tendsto'
      (((ContinuousLinearMap.apply ℝ ℝ ((0 : H), (1 : ℝ))).continuous.tendsto Φ).comp hΨ)
      fun n ↦ ?_
    dsimp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
    have hm := mem_frechetNormalCone_iff_exists_pos.1 (hmem n)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := hm.2 ε hε; let t : ℝ := δ / 2; have ht : 0 < t := half_pos hδ
    have hsub : ((p n).1, (p n).2 + t) - p n = t • ((0 : H), (1 : ℝ)) := by ext <;> simp
    have hnorm : ‖((p n).1, (p n).2 + t) - p n‖ = t := by
      rw [hsub, norm_smul, Real.norm_of_nonneg ht.le, Prod.norm_def]; simp
    have hineq := hball ((p n).1, (p n).2 + t)
      (hm.1.trans (EReal.coe_le_coe_iff.2 (by linarith))) (hnorm.symm ▸ half_lt_self hδ)
    rw [hnorm, hsub, (Ψ n).map_smul, smul_eq_mul] at hineq
    linarith [(mul_le_mul_iff_right₀ ht).1 (by linarith : t * Ψ n (0, 1) ≤ t * ε)]
  refine ⟨hdecomp, ?_⟩
  rcases lt_or_eq_of_le hsnd_np with hneg | hzero
  · refine .inl ⟨hneg, (mem_limitingSubdiff_iff_epigraphLinear_mem_limitingNormalCone hfx).2 ?_⟩
    let s : ℝ := -(Φ (0, 1)); have hs : 0 < s := neg_pos.2 hneg
    have heq : epigraphLinear (s⁻¹ • Φ.comp (.inl ℝ H ℝ)) = s⁻¹ • Φ :=
      ContinuousLinearMap.ext fun ⟨v, t⟩ ↦ by
        have hd := congrArg (· (v, t)) hdecomp
        simp only [epigraphLinear_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inl_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul] at hd ⊢
        rw [hd, show Φ (0, 1) = -s by linarith]; field_simp [hs.ne']; ring
    rw [heq]; rcases hΦ with ⟨p, Ψ, hmem, hp, hΨ⟩
    exact ⟨p, fun n ↦ s⁻¹ • Ψ n,
      fun n ↦ smul_mem_frechetNormalCone (inv_nonneg.2 hs.le) (hmem n), hp, hΨ.const_smul s⁻¹⟩
  · refine .inr ⟨hzero, (mem_horizonSubdiff_iff_comp_fst_mem_limitingNormalCone hf).1 ?_⟩
    rw [show (Φ.comp (.inl ℝ H ℝ)).comp (.fst ℝ H ℝ) = Φ by
      conv_rhs => rw [hdecomp, hzero, zero_smul, add_zero]]
    exact hΦ

section IsSubdiffRegularAtAPI
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Subdifferential regularity of an extended-real function `f : H → EReal` at `x : H`
(Rockafellar–Wets Definition 7.25): local lower semicontinuity at `x` together with normal
regularity of `epigraph f` at `(x, (f x).toReal)`. -/
def IsSubdiffRegularAt (f : H → EReal) (x : H) : Prop :=
  IsLocallyLowerSemicontinuousAt f x ∧ IsNormallyRegularAt (epigraph f) (x, (f x).toReal)

/-- Definitional unfolding of `VariationalAnalysis.IsSubdiffRegularAt`. -/
theorem isSubdiffRegularAt_def (f : H → EReal) (x : H) :
    IsSubdiffRegularAt f x = (IsLocallyLowerSemicontinuousAt f x ∧
      IsNormallyRegularAt (epigraph f) (x, (f x).toReal)) := rfl

/-- Logical characterization of `VariationalAnalysis.IsSubdiffRegularAt`. -/
@[simp, grind =]
theorem isSubdiffRegularAt_iff {f : H → EReal} {x : H} :
    IsSubdiffRegularAt f x ↔ IsLocallyLowerSemicontinuousAt f x ∧
      IsNormallyRegularAt (epigraph f) (x, (f x).toReal) := Iff.rfl

/-- Local lower semicontinuity extracted from `IsSubdiffRegularAt`. -/
theorem IsSubdiffRegularAt.isLocallyLowerSemicontinuousAt {f : H → EReal} {x : H}
    (h : IsSubdiffRegularAt f x) : IsLocallyLowerSemicontinuousAt f x := h.1

/-- Epigraphical normal regularity extracted from `IsSubdiffRegularAt`. -/
theorem IsSubdiffRegularAt.isNormallyRegularAt_epigraph {f : H → EReal} {x : H}
    (h : IsSubdiffRegularAt f x) : IsNormallyRegularAt (epigraph f) (x, (f x).toReal) := h.2

/-- Equality `innerLimitingSubdiff f x = innerFrechetSubdiff f x` under `IsSubdiffRegularAt`. -/
theorem IsSubdiffRegularAt.innerLimitingSubdiff_eq {f : H → EReal} {x : H}
    (h : IsSubdiffRegularAt f x) : innerLimitingSubdiff f x = innerFrechetSubdiff f x := by
  have hfx : f x = ((f x).toReal : EReal) := (EReal.coe_toReal h.1.ne_top h.1.ne_bot).symm
  ext v
  rw [mem_innerLimitingSubdiff_iff, mem_innerFrechetSubdiff_iff,
    mem_limitingSubdiff_iff_epigraphLinear_mem_limitingNormalCone hfx, h.2.2]
  exact (mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone hfx).symm

/-- Under `IsSubdiffRegularAt f x`, `innerHorizonSubdiff f x` is contained in the recession cone of
`innerFrechetSubdiff f x`. -/
theorem IsSubdiffRegularAt.innerHorizonSubdiff_subset_recessionCone {f : H → EReal} {x : H}
    (h : IsSubdiffRegularAt f x) :
    innerHorizonSubdiff f x ⊆ (Set.recessionCone ℝ (innerFrechetSubdiff f x) : Set H) := by
  have hfx : f x = ((f x).toReal : EReal) := (EReal.coe_toReal h.1.ne_top h.1.ne_bot).symm
  intro v hv
  have hv_fre : (innerSL ℝ v).comp (ContinuousLinearMap.fst ℝ H ℝ) ∈
      frechetNormalCone (epigraph f) (x, (f x).toReal) :=
    h.2.2 ▸ comp_fst_mem_limitingNormalCone_of_mem_horizonSubdiff hv
  refine Set.mem_recessionCone.2 fun y hy t ht ↦ ?_
  rw [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone hfx]
    at hy ⊢
  have heq : epigraphLinear (innerSL ℝ (y + t • v)) =
      epigraphLinear (innerSL ℝ y) + t • (innerSL ℝ v).comp (ContinuousLinearMap.fst ℝ H ℝ) :=
    ContinuousLinearMap.ext fun ⟨w, s⟩ ↦ by simp [epigraphLinear_apply]; ring
  rw [heq]; exact add_mem_frechetNormalCone hy (smul_mem_frechetNormalCone ht hv_fre)

/-- Horizon-recession identity under `IsSubdiffRegularAt` when `innerFrechetSubdiff f x` is
nonempty (Rockafellar–Wets Corollary 8.11). -/
theorem IsSubdiffRegularAt.innerHorizonSubdiff_eq {f : H → EReal} {x : H}
    (h : IsSubdiffRegularAt f x) (hne : (innerFrechetSubdiff f x).Nonempty) :
    innerHorizonSubdiff f x = (Set.recessionCone ℝ (innerFrechetSubdiff f x) : Set H) := by
  refine Subset.antisymm h.innerHorizonSubdiff_subset_recessionCone fun v hv ↦ ?_
  obtain ⟨y₀, hy₀⟩ := hne
  refine ⟨h.1.ne_bot, h.1.ne_top, fun _ ↦ x, fun n ↦ innerSL ℝ (y₀ + ((n : ℝ) + 1) • v),
    fun n ↦ ((n : ℝ) + 1)⁻¹, fun n ↦ by positivity,
    by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
    fun n ↦ mem_innerFrechetSubdiff_iff.1 (Set.mem_recessionCone.1 hv y₀ hy₀ _ (by positivity)),
    tendsto_const_nhds, tendsto_const_nhds, ?_⟩
  have hzero : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • innerSL ℝ y₀) atTop (𝓝 0) := by
    simpa [zero_smul, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (innerSL ℝ y₀)
  simpa [zero_add] using (hzero.add (tendsto_const_nhds (x := innerSL ℝ v))).congr fun n ↦ by
    ext w; simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]

end IsSubdiffRegularAtAPI

/-- **Rockafellar–Wets Corollary 8.11**: in a finite-dimensional real inner product space, when
`innerFrechetSubdiff f x` is nonempty, `IsSubdiffRegularAt f x` is equivalent to local lower
semicontinuity together with `innerLimitingSubdiff f x = innerFrechetSubdiff f x` and
`innerHorizonSubdiff f x = Set.recessionCone ℝ (innerFrechetSubdiff f x)`. -/
theorem isSubdiffRegularAt_iff_of_nonempty {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → EReal} {x : H}
    (hne : (innerFrechetSubdiff f x).Nonempty) :
    IsSubdiffRegularAt f x ↔
      IsLocallyLowerSemicontinuousAt f x ∧
        innerLimitingSubdiff f x = innerFrechetSubdiff f x ∧
        innerHorizonSubdiff f x = (Set.recessionCone ℝ (innerFrechetSubdiff f x) : Set H) := by
  refine ⟨fun h ↦ ⟨h.1, h.innerLimitingSubdiff_eq, h.innerHorizonSubdiff_eq hne⟩,
    fun ⟨hlsc, hlim_eq, hhor_eq⟩ ↦ ⟨hlsc, ?_⟩⟩
  have hfx : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hlsc.ne_top hlsc.ne_bot).symm
  refine ⟨by change f x ≤ ((f x).toReal : EReal); exact hfx.le,
    Subset.antisymm (fun Φ hΦ ↦ ?_) (frechetNormalCone_subset_limitingNormalCone _ _)⟩
  obtain ⟨hdecomp, hcases⟩ := epigraph_limitingNormal_cases_at hlsc hΦ
  rcases hcases with ⟨hneg, hlim_sub⟩ | ⟨hzero, hhor_sub⟩
  · let s : ℝ := -(Φ (0, 1)); have hs : 0 < s := neg_pos.2 hneg
    have hfre_ep : epigraphLinear (s⁻¹ • Φ.comp (.inl ℝ H ℝ)) ∈
        frechetNormalCone (epigraph f) (x, (f x).toReal) := by
      have hv_fre : (InnerProductSpace.toDual ℝ H).symm (s⁻¹ • Φ.comp (.inl ℝ H ℝ)) ∈
          innerFrechetSubdiff f x := by
        rw [← hlim_eq, mem_innerLimitingSubdiff_iff, innerSL_toDual_symm]; exact hlim_sub
      rw [← innerSL_toDual_symm (s⁻¹ • Φ.comp (.inl ℝ H ℝ))]
      exact (mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone hfx).1
        (mem_innerFrechetSubdiff_iff.1 hv_fre)
    have hΦ_eq : Φ = s • epigraphLinear (s⁻¹ • Φ.comp (.inl ℝ H ℝ)) :=
      ContinuousLinearMap.ext fun ⟨w, t⟩ ↦ by
        have hd := congrArg (· (w, t)) hdecomp
        simp only [epigraphLinear_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inl_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul] at hd ⊢
        rw [hd, show Φ (0, 1) = -s by dsimp [s]; ring]; field_simp [hs.ne']; ring
    rw [hΦ_eq]; exact smul_mem_frechetNormalCone hs.le hfre_ep
  · obtain ⟨y₀, hy₀⟩ := hne
    let u : H := (InnerProductSpace.toDual ℝ H).symm (Φ.comp (.inl ℝ H ℝ))
    have hu_rec : u ∈ Set.recessionCone ℝ (innerFrechetSubdiff f x) := by
      change u ∈ (Set.recessionCone ℝ (innerFrechetSubdiff f x) : Set H)
      rw [← hhor_eq, mem_innerHorizonSubdiff_iff, innerSL_toDual_symm]; exact hhor_sub
    have hmem_n : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ •
        epigraphLinear (innerSL ℝ (y₀ + ((n : ℝ) + 1) • u)) ∈
          frechetNormalCone (epigraph f) (x, (f x).toReal) := fun n ↦
      smul_mem_frechetNormalCone (by positivity)
        ((mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone hfx).1
          (mem_innerFrechetSubdiff_iff.1 (Set.mem_recessionCone.1 hu_rec y₀ hy₀ _ (by positivity))))
    have hzero_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • epigraphLinear (innerSL ℝ y₀)) atTop
        (𝓝 0) := by
      simpa [zero_smul, one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const
          (epigraphLinear (innerSL ℝ y₀))
    have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ •
        epigraphLinear (innerSL ℝ (y₀ + ((n : ℝ) + 1) • u))) atTop (𝓝 Φ) := by
      simpa [zero_add] using (hzero_lim.add (tendsto_const_nhds (x := Φ))).congr fun n ↦
        ContinuousLinearMap.ext fun ⟨w, t⟩ ↦ by
          have hd := congrArg (· (w, t)) hdecomp
          simp only [add_apply, smul_apply, epigraphLinear_apply, innerSL_apply_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
            hzero, zero_mul, add_zero] at hd ⊢
          have huw : ⟪u, w⟫_ℝ = Φ (w, 0) := by
            change innerSL ℝ u w = Φ (w, 0); rw [innerSL_toDual_symm]; rfl
          rw [huw, hd]; field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]; ring
    exact (isClosed_frechetNormalCone _ _).mem_of_tendsto hlim (Eventually.of_forall hmem_n)

/-- Every locally lower semicontinuous function with convex epigraph is subdifferentially regular
at `x`. -/
theorem isSubdiffRegularAt_of_convex_epigraph {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {x : H}
    (hf_lsc : IsLocallyLowerSemicontinuousAt f x) (hf_conv : Convex ℝ (epigraph f)) :
    IsSubdiffRegularAt f x :=
  ⟨hf_lsc, hf_conv.isNormallyRegularAt <| by
    change f x ≤ ((f x).toReal : EReal); exact (EReal.coe_toReal hf_lsc.ne_top hf_lsc.ne_bot).ge⟩

/-- Every locally Lipschitz prox-regular real function on a finite-dimensional real inner product
space is subdifferentially regular with nonempty limiting subdifferential. -/
theorem IsProxRegularAt.isSubdiffRegularAt_of_isLocallyLipschitzAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → ℝ} {x : H} (hf_lip : IsLocallyLipschitzAt f x)
    (hf_prox : IsProxRegularAt (fun z ↦ (f z : EReal)) x) :
    IsSubdiffRegularAt (fun z ↦ (f z : EReal)) x ∧
      (innerLimitingSubdiff (fun z ↦ (f z : EReal)) x).Nonempty := by
  have hne := nonempty_innerLimitingSubdiff_of_isLocallyLipschitzAt hf_lip
  have heq := hf_prox.innerLimitingSubdiff_eq_innerFrechetSubdiff
  have hhor : innerHorizonSubdiff (fun z ↦ (f z : EReal)) x = {0} := by
    ext v
    rw [mem_innerHorizonSubdiff_iff, horizonSubdiff_coe_eq_singleton_zero_of_isLocallyLipschitzAt
      hf_lip, mem_singleton_iff, mem_singleton_iff]
    exact ⟨fun h ↦ innerSL_injective (by simpa using h), fun h ↦ by simp [h]⟩
  obtain ⟨K, hK_nn, U, hU, hlip⟩ := hf_lip
  have hK : IsLocallyLipschitzWithAt K f x := ⟨hK_nn, U, hU, hlip⟩
  have hrec : (Set.recessionCone ℝ (innerFrechetSubdiff (fun z ↦ (f z : EReal)) x) : Set H) =
      {0} := by
    refine Subset.antisymm (fun u hu ↦ ?_)
      (singleton_subset_iff.2 (Set.recessionCone ℝ _).zero_mem)
    rw [mem_singleton_iff]; by_contra hu0
    obtain ⟨v₀, hv₀⟩ := heq ▸ hne; have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu0
    let t : ℝ := (K + ‖v₀‖ + 1) / ‖u‖; have ht_nn : 0 ≤ t := div_nonneg (by positivity) hu_pos.le
    have hcl : innerSL ℝ (v₀ + t • u) ∈ clarkeSubdiff f x :=
      frechetSubdiff_coe_subset_clarkeSubdiff f x (Set.mem_recessionCone.1 hu v₀ hv₀ t ht_nn)
    have hbd : ‖v₀ + t • u‖ ≤ K := by
      have h2 : ‖v₀ + t • u‖ ^ 2 ≤ K * ‖v₀ + t • u‖ := by
        have hop := ((innerSL ℝ (v₀ + t • u)).le_opNorm (v₀ + t • u)).trans
          (mul_le_mul_of_nonneg_right (hK.norm_le_of_mem_clarkeSubdiff hcl) (norm_nonneg _))
        rwa [innerSL_apply_apply, Real.norm_eq_abs, real_inner_self_eq_norm_sq,
          abs_of_nonneg (sq_nonneg _)] at hop
      by_cases h0 : v₀ + t • u = 0
      · simp [h0, hK_nn]
      · rw [sq] at h2; exact le_of_mul_le_mul_right h2 (norm_pos_iff.2 h0)
    have htri : t * ‖u‖ ≤ ‖v₀ + t • u‖ + ‖v₀‖ := by
      simpa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_nn] using
        norm_sub_le (v₀ + t • u) v₀
    linarith [div_mul_cancel₀ (K + ‖v₀‖ + 1) hu_pos.ne']
  exact ⟨(isSubdiffRegularAt_iff_of_nonempty (heq ▸ hne)).2
    ⟨hf_prox.isLocallyLowerSemicontinuousAt, heq, hhor.trans hrec.symm⟩, hne⟩

/-- The characteristic indicator `charIndicator C` of a closed convex subset `C` is
subdifferentially regular with nonempty limiting subdifferential at every `x ∈ C`. -/
theorem isSubdiffRegularAt_charIndicator_of_isClosed_convex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {C : Set H} (hC_cl : IsClosed C) (hC_conv : Convex ℝ C)
    {x : H} (hx : x ∈ C) :
    IsSubdiffRegularAt (charIndicator C) x ∧
      (innerLimitingSubdiff (charIndicator C) x).Nonempty := by
  have hlsc : IsLocallyLowerSemicontinuousAt (charIndicator C) x :=
    isLocallyLowerSemicontinuousAt_charIndicator hx
      ⟨1, zero_lt_one, hC_cl.inter Metric.isClosed_closedBall⟩
  have hepi : epigraph (charIndicator C) = C ×ˢ Set.Ici (0 : ℝ) := by
    ext ⟨z, t⟩; by_cases hz : z ∈ C <;> simp [epigraph, hz]
  refine ⟨isSubdiffRegularAt_of_convex_epigraph hlsc (hepi ▸ hC_conv.prod (convex_Ici 0)), 0, ?_⟩
  rw [mem_innerLimitingSubdiff_iff, mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hx,
    limitingNormalCone_eq_frechetNormalCone_of_convex hC_conv hx]
  simpa using zero_mem_frechetNormalCone_iff.2 hx

/-- Concrete witness of subdifferential regularity with empty subdifferential: the closed convex
function `x ↦ -√x + δ_[0,∞)(x)` is subdifferentially regular at `0`, even though its Fréchet
subdifferential at `0` is empty. -/
theorem isSubdiffRegularAt_neg_sqrt_nonneg_zero :
    let f : ℝ → EReal := fun x ↦ if 0 ≤ x then ((-Real.sqrt x : ℝ) : EReal) else ⊤
    IsSubdiffRegularAt f 0 ∧ innerFrechetSubdiff f 0 = ∅ := by
  intro f
  have hepi : epigraph f = {p : ℝ × ℝ | 0 ≤ p.1 ∧ -Real.sqrt p.1 ≤ p.2} := by
    ext ⟨x, t⟩; by_cases hx : 0 ≤ x <;> simp [epigraph, f, hx, -EReal.coe_neg]
  have hcl : IsClosed (epigraph f) := hepi ▸ (isClosed_le continuous_const continuous_fst).inter
    (isClosed_le (continuous_neg.comp (Real.continuous_sqrt.comp continuous_fst)) continuous_snd)
  have hf0 : f 0 = 0 := by simp [f]
  have hlsc : IsLocallyLowerSemicontinuousAt f 0 :=
    isLocallyLowerSemicontinuousAt_iff_isClosed_epigraph_inter.2 ⟨by simp [hf0], by simp [hf0], 1,
      zero_lt_one, hcl.inter (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall)⟩
  have hconv : Convex ℝ (epigraph f) := by
    rw [hepi]; rintro ⟨x₁, t₁⟩ ⟨hx₁, ht₁⟩ ⟨x₂, t₂⟩ ⟨hx₂, ht₂⟩ a b ha hb hab
    dsimp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hx₁ ht₁ hx₂ ht₂ ⊢
    refine ⟨by nlinarith, ?_⟩
    have hsq : (a * Real.sqrt x₁ + b * Real.sqrt x₂) ^ 2 ≤ a * x₁ + b * x₂ := by
      have h3 : 0 ≤ a * b * (Real.sqrt x₁ - Real.sqrt x₂) ^ 2 := by positivity
      have hid : a * Real.sqrt x₁ ^ 2 + b * Real.sqrt x₂ ^ 2 -
          (a * Real.sqrt x₁ + b * Real.sqrt x₂) ^ 2 =
          a * b * (Real.sqrt x₁ - Real.sqrt x₂) ^ 2 := by rw [show a = 1 - b by linarith]; ring
      rw [Real.sq_sqrt hx₁, Real.sq_sqrt hx₂] at hid; linarith
    nlinarith [Real.le_sqrt_of_sq_le hsq]
  refine ⟨isSubdiffRegularAt_of_convex_epigraph hlsc hconv,
    eq_empty_iff_forall_notMem.2 fun v hv ↦ ?_⟩
  obtain ⟨δ, hδ, hle⟩ := (mem_innerFrechetSubdiff_iff_exists_pos.1 hv).2.2 1 zero_lt_one
  let s : ℝ := min (Real.sqrt (δ / 2)) (1 / (2 * (|v| + 2)))
  have hs_pos : 0 < s := lt_min (Real.sqrt_pos.2 (half_pos hδ)) (by positivity)
  have h_eval := hle (s ^ 2) (by
    rw [sub_zero, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hs_pos)]
    exact (pow_le_pow_left₀ hs_pos.le (min_le_left _ _) 2).trans_lt <| by
      rw [Real.sq_sqrt (half_pos hδ).le]; exact half_lt_self hδ)
  rw [hf0, EReal.toReal_zero, zero_add, sub_zero, Real.norm_eq_abs,
    abs_of_pos (sq_pos_of_pos hs_pos), one_mul,
    show f (s ^ 2) = ((-s : ℝ) : EReal) by simp [f, sq_nonneg s, Real.sqrt_sq hs_pos.le],
    EReal.coe_le_coe_iff] at h_eval
  change s ^ 2 * v - s ^ 2 ≤ -s at h_eval
  have hv_le : (|v| + 2) * s ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
      (by field_simp [show |v| + 2 ≠ 0 by positivity])
  nlinarith [le_abs_self v, neg_le_abs v]

/-- Concrete negative witness: the continuous function `x ↦ -√|x|` on `ℝ` is *not*
subdifferentially regular at `0` (even though its Fréchet and limiting subdifferentials are both
empty and its horizon subdifferential is `ℝ`). -/
theorem not_isSubdiffRegularAt_neg_sqrt_abs_zero :
    ¬ IsSubdiffRegularAt (fun x : ℝ ↦ ((-Real.sqrt |x| : ℝ) : EReal)) 0 := by
  let g : ℝ → ℝ := fun x ↦ -Real.sqrt |x|; let f : ℝ → EReal := fun x ↦ (g x : EReal)
  intro hreg
  have hfst_lim : ContinuousLinearMap.fst ℝ ℝ ℝ ∈ limitingNormalCone (epigraph f) (0, 0) := by
    let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have ht_pos : ∀ n, 0 < t n := fun n ↦ by dsimp [t]; positivity
    have ht0 : Tendsto t atTop (𝓝 0) := by
      simpa [t, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    let x : ℕ → ℝ := fun n ↦ -((t n) ^ 2)
    have hx_neg : ∀ n, x n < 0 := fun n ↦ by dsimp [x]; linarith [sq_pos_of_pos (ht_pos n)]
    have hgx : ∀ n, g (x n) = -t n := fun n ↦ by
      dsimp [g, x]; rw [abs_neg, abs_of_pos (sq_pos_of_pos (ht_pos n)), Real.sqrt_sq (ht_pos n).le]
    have hg_deriv : ∀ n, HasDerivAt g (2 * t n)⁻¹ (x n) := fun n ↦
      (((Real.hasDerivAt_sqrt (show -x n ≠ 0 by linarith [hx_neg n])).comp (x n)
        (hasDerivAt_id (x n)).neg).neg.congr_deriv (by
          rw [show -x n = (t n) ^ 2 by dsimp [x]; ring, Real.sqrt_sq (ht_pos n).le]; ring)
        ).congr_of_eventuallyEq <| Filter.Eventually.mono (Iio_mem_nhds (hx_neg n))
          fun z (hz : z < 0) ↦ by simp [g, abs_of_neg hz]
    let L : ℕ → (ℝ →L[ℝ] ℝ) := fun n ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * t n)⁻¹
    have hL_fre : ∀ n, L n ∈ frechetSubdiff f (x n) := fun n ↦ by
      have h0 : (0 : ℝ →L[ℝ] ℝ) ∈ frechetSubdiff (fun _ : ℝ ↦ (0 : EReal)) (x n) :=
        ⟨EReal.zero_ne_bot, EReal.zero_ne_top, fun ε hε ↦ Eventually.of_forall fun y ↦ by
          simp only [EReal.toReal_zero, zero_add, zero_apply, zero_sub]
          exact EReal.coe_nonpos.2 (neg_nonpos.2 (mul_nonneg hε.le (norm_nonneg _)))⟩
      simpa [f] using (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt (hg_deriv n).hasFDerivAt
        (f := fun _ ↦ (0 : EReal)) (ξ := L n)).2 (by simpa [L] using h0)
    refine ⟨fun n ↦ (x n, -t n), fun n ↦ (2 * t n) • epigraphLinear (L n), fun n ↦
      smul_mem_frechetNormalCone (by positivity)
        ((mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone
          (by simp [f, hgx n])).1 (hL_fre n)),
      (show Tendsto x atTop (𝓝 0) by simpa [x] using (ht0.pow 2).neg).prodMk_nhds
        (by simpa using ht0.neg), ?_⟩
    have hzero : Tendsto (fun n ↦ (2 * t n) • ContinuousLinearMap.snd ℝ ℝ ℝ) atTop (𝓝 0) := by
      simpa [zero_smul] using (ht0.const_mul 2).smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ)
    simpa [sub_zero] using (tendsto_const_nhds (x := ContinuousLinearMap.fst ℝ ℝ ℝ) |>.sub
      hzero).congr fun n ↦ ContinuousLinearMap.ext fun ⟨w, s⟩ ↦ by
        simp [epigraphLinear_apply, L]; field_simp [(ht_pos n).ne']
  have hfst_fre : ContinuousLinearMap.fst ℝ ℝ ℝ ∈ frechetNormalCone (epigraph f) (0, 0) := by
    have h2 := hreg.2.2; rw [show (f 0).toReal = 0 by simp [f, g]] at h2; exact h2 ▸ hfst_lim
  obtain ⟨δ, hδ, hle⟩ := (mem_frechetNormalCone_iff_exists_pos.1 hfst_fre).2 (1 / 2) (by norm_num)
  have hp_sub : (δ / 2, (0 : ℝ)) - (0, 0) = (δ / 2, 0) := by ext <;> simp
  have hp_norm : ‖(δ / 2, (0 : ℝ)) - (0, 0)‖ = δ / 2 := by
    rw [hp_sub, Prod.norm_def, Real.norm_eq_abs, norm_zero, abs_of_pos (half_pos hδ),
      max_eq_left (half_pos hδ).le]
  have h1 := hle (δ / 2, 0) (EReal.coe_le_coe_iff.2 (neg_nonpos.2 (Real.sqrt_nonneg _)))
    (hp_norm.symm ▸ half_lt_self hδ)
  rw [hp_norm, hp_sub, ContinuousLinearMap.coe_fst'] at h1; linarith

private lemma mem_epigraph_add_coe_iff {E : Type*} {f : E → EReal} {g : E → ℝ} {p : E × ℝ} :
    p ∈ epigraph (fun z ↦ f z + (g z : EReal)) ↔ (p.1, p.2 - g p.1) ∈ epigraph f := by
  simp only [mem_epigraph_iff]; cases f p.1 with
  | bot => simp
  | top => exact ⟨fun h ↦ (EReal.coe_ne_top _ (top_le_iff.1 (EReal.top_add_coe _ ▸ h))).elim,
      fun h ↦ (EReal.coe_ne_top _ (top_le_iff.1 h)).elim⟩
  | coe r => rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, le_sub_iff_add_le]

private lemma add_coe_add_neg_coe {E : Type*} (f : E → EReal) (g : E → ℝ) :
    (fun z ↦ (f z + (g z : EReal)) + (((-(g z)) : ℝ) : EReal)) = f := by
  ext z; cases f z with
  | bot => simp | top => simp | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring

private lemma isLocallyLowerSemicontinuousAt_add_coe_of_contDiffOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {g : E → ℝ} {U : Set E} {x : E}
    (hf : IsLocallyLowerSemicontinuousAt f x) (hU : IsOpen U) (hx : x ∈ U)
    (hg : ContDiffOn ℝ 1 g U) :
    IsLocallyLowerSemicontinuousAt (fun z ↦ f z + (g z : EReal)) x := by
  obtain ⟨hbot, htop, ε₁, hε₁, hcl⟩ :=
    isLocallyLowerSemicontinuousAt_iff_isClosed_epigraph_inter.1 hf
  have hlt : (((f x).toReal - ε₁ / 2 : ℝ) : EReal) < f x := by
    conv_rhs => rw [← EReal.coe_toReal htop hbot]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.1 (hf.lowerSemicontinuousAt _ hlt)
  have hg_cont : ContinuousOn g U := hg.continuousOn
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.1 <|
    Filter.inter_mem (hU.mem_nhds hx) ((hg_cont.continuousAt (hU.mem_nhds hx)).tendsto.eventually
      (Metric.ball_mem_nhds (g x) (by positivity : (0 : ℝ) < ε₁ / 4)))
  let ε : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (ε₁ / 4)
  have hε : 0 < ε := lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂)) (by positivity)
  have hsum_eq : f x + (g x : EReal) = (((f x).toReal + g x : ℝ) : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add]
  refine ⟨by dsimp only; rw [hsum_eq]; exact EReal.coe_ne_bot _,
    by dsimp only; rw [hsum_eq]; exact EReal.coe_ne_top _, ε, hε, fun α hα ↦ ?_⟩
  have hα_bd : α ≤ (f x).toReal + g x + ε := by
    dsimp only at hα; rwa [hsum_eq, EReal.toReal_coe] at hα
  have hset_eq : {v : E | ‖v - x‖ ≤ ε ∧ f v + (g v : EReal) ≤ (α : EReal)} =
      Metric.closedBall x ε ∩ (fun v : E ↦ (v, α - g v)) ⁻¹'
        (epigraph f ∩ (Metric.closedBall x ε₁ ×ˢ Metric.closedBall (f x).toReal ε₁)) := by
    ext v; simp only [mem_ofPred_eq, mem_inter_iff, Metric.mem_closedBall, dist_eq_norm,
      mem_preimage, mem_prod, Real.norm_eq_abs, abs_le]
    refine ⟨fun ⟨hv_norm, hv_le⟩ ↦ ?_,
      fun ⟨hv_norm, hv_epi, _⟩ ↦ ⟨hv_norm, (mem_epigraph_add_coe_iff (p := (v, α))).2 hv_epi⟩⟩
    have hv_low := hball₁ <| Metric.mem_ball.2 <| by
      rw [dist_eq_norm]
      exact hv_norm.trans_lt
        (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₁))
    have hg_bd : |g v - g x| < ε₁ / 4 := by
      simpa [Metric.mem_ball, Real.dist_eq] using (hball₂ <| Metric.mem_ball.2 <| by
        rw [dist_eq_norm]
        exact hv_norm.trans_lt
          (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₂))).2
    have hv_epi : (v, α - g v) ∈ epigraph f := (mem_epigraph_add_coe_iff (p := (v, α))).1 hv_le
    have hlt := EReal.coe_lt_coe_iff.1 (hv_low.trans_le hv_epi)
    have hε_le : ε ≤ ε₁ / 4 := min_le_right _ _
    exact ⟨hv_norm, hv_epi, hv_norm.trans (hε_le.trans (by linarith)),
      ⟨by linarith, by linarith [(abs_lt.1 hg_bd).1, hα_bd]⟩⟩
  rw [hset_eq]
  have hsub_U : Metric.closedBall x ε ⊆ U := fun v hv ↦ (hball₂ (Metric.mem_ball.2 <|
    (Metric.mem_closedBall.1 hv).trans_lt (((min_le_left _ _).trans
      (min_le_right _ _)).trans_lt (half_lt_self hδ₂)))).1
  exact (continuousOn_id.prodMk (continuousOn_const.sub (hg_cont.mono hsub_U))
    ).preimage_isClosed_of_isClosed Metric.isClosed_closedBall hcl

section SmoothShift

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Pointwise shift characterization of `innerFrechetSubdiff` under a $C^1$ perturbation. -/
theorem mem_innerFrechetSubdiff_add_coe_iff_of_contDiffOn {f : H → EReal} {g : H → ℝ} {U : Set H}
    {x v : H} (hU : IsOpen U) (hx : x ∈ U) (hg : ContDiffOn ℝ 1 g U) :
    v ∈ innerFrechetSubdiff (fun z ↦ f z + (g z : EReal)) x ↔
      v - gradient g x ∈ innerFrechetSubdiff f x := by
  have hg_fd : HasFDerivAt g (innerSL ℝ (gradient g x)) x := by
    rw [← toDual_eq_innerSL, ← hasGradientAt_iff_hasFDerivAt]
    exact ((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasGradientAt
  rw [mem_innerFrechetSubdiff_iff, mem_innerFrechetSubdiff_iff, map_sub,
    mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hg_fd]

/-- Set shift formula for `innerFrechetSubdiff` under a $C^1$ perturbation `g` on open `U ∋ x`. -/
theorem innerFrechetSubdiff_add_coe_of_contDiffOn {f : H → EReal} {g : H → ℝ} {U : Set H}
    {x : H} (hU : IsOpen U) (hx : x ∈ U) (hg : ContDiffOn ℝ 1 g U) :
    innerFrechetSubdiff (fun z ↦ f z + (g z : EReal)) x =
      innerFrechetSubdiff f x + {gradient g x} := by
  ext v; rw [mem_innerFrechetSubdiff_add_coe_iff_of_contDiffOn hU hx hg, Set.add_singleton,
    mem_image]
  exact ⟨fun h ↦ ⟨v - gradient g x, h, sub_add_cancel _ _⟩, by rintro ⟨w, hw, rfl⟩; simpa using hw⟩

/-- Pointwise shift characterization of `innerLimitingSubdiff` under a $C^1$ perturbation. -/
theorem mem_innerLimitingSubdiff_add_coe_iff_of_contDiffOn {f : H → EReal} {g : H → ℝ} {U : Set H}
    {x v : H} (hU : IsOpen U) (hx : x ∈ U) (hg : ContDiffOn ℝ 1 g U) :
    v ∈ innerLimitingSubdiff (fun z ↦ f z + (g z : EReal)) x ↔
      v - gradient g x ∈ innerLimitingSubdiff f x := by
  have hgrad : innerSL ℝ (gradient g x) = fderiv ℝ g x := by
    rw [← toDual_eq_innerSL]; exact LinearIsometryEquiv.apply_symm_apply _ _
  rw [mem_innerLimitingSubdiff_iff, mem_innerLimitingSubdiff_iff, map_sub, hgrad,
    mem_limitingSubdiff_add_coe_iff_of_contDiffAt (hg.contDiffAt (hU.mem_nhds hx))]

/-- Set shift formula for `innerLimitingSubdiff` under a $C^1$ perturbation `g` on `U ∋ x`. -/
theorem innerLimitingSubdiff_add_coe_of_contDiffOn {f : H → EReal} {g : H → ℝ} {U : Set H}
    {x : H} (hU : IsOpen U) (hx : x ∈ U) (hg : ContDiffOn ℝ 1 g U) :
    innerLimitingSubdiff (fun z ↦ f z + (g z : EReal)) x =
      innerLimitingSubdiff f x + {gradient g x} := by
  ext v; rw [mem_innerLimitingSubdiff_add_coe_iff_of_contDiffOn hU hx hg, Set.add_singleton,
    mem_image]
  exact ⟨fun h ↦ ⟨v - gradient g x, h, sub_add_cancel _ _⟩, by rintro ⟨w, hw, rfl⟩; simpa using hw⟩

private lemma horizonSubdiff_add_coe_subset_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 1 g x) :
    horizonSubdiff (fun z ↦ f z + (g z : EReal)) x ⊆ horizonSubdiff f x := by
  rintro ξ ⟨hbot_sum, htop_sum, u, η, t, ht_pos, ht0, hmem, hu, hval, htη⟩
  have hbot : f x ≠ ⊥ := fun hx ↦ hbot_sum (by simp [hx])
  have htop : f x ≠ ⊤ := fun hx ↦ htop_sum (by simp [hx])
  obtain ⟨N, hN⟩ := eventually_atTop.1 <| hu.eventually <|
    (hg.eventually (by decide)).mono fun _ hy ↦ hy.differentiableAt one_ne_zero
  have hu' : Tendsto (fun n ↦ u (n + N)) atTop (𝓝 x) := hu.comp (tendsto_add_atTop_nat N)
  have ht' : Tendsto (fun n ↦ t (n + N)) atTop (𝓝 0) := ht0.comp (tendsto_add_atTop_nat N)
  have hmem' : ∀ n, η (n + N) - fderiv ℝ g (u (n + N)) ∈ frechetSubdiff f (u (n + N)) := fun n ↦
    (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
      (hN (n + N) (Nat.le_add_left N n)).hasFDerivAt).1 (hmem (n + N))
  have htr_x : (f x + (g x : EReal)).toReal = (f x).toReal + g x := by
    conv_lhs => rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.toReal_coe]
  refine ⟨hbot, htop, fun n ↦ u (n + N), fun n ↦ η (n + N) - fderiv ℝ g (u (n + N)),
    fun n ↦ t (n + N), fun n ↦ ht_pos (n + N), ht', hmem', hu', ?_, ?_⟩
  · have hsub := (hval.comp (tendsto_add_atTop_nat N)).sub
      (((hg.differentiableAt one_ne_zero).continuousAt.tendsto).comp hu')
    rw [htr_x, add_sub_cancel_right] at hsub
    refine hsub.congr fun n ↦ ?_; dsimp only [Function.comp_apply]
    conv_lhs => rw [← EReal.coe_toReal (hmem' n).2.1 (hmem' n).1, ← EReal.coe_add,
      EReal.toReal_coe, add_sub_cancel_right]
  · have hzero : Tendsto (fun n ↦ t (n + N) • fderiv ℝ g (u (n + N))) atTop (𝓝 0) := by
      simpa [zero_smul] using ht'.smul ((hg.continuousAt_fderiv one_ne_zero).tendsto.comp hu')
    have hsub := (htη.comp (tendsto_add_atTop_nat N)).sub hzero; rw [sub_zero] at hsub
    exact hsub.congr fun n ↦ by dsimp only [Function.comp_apply]; rw [smul_sub]

/-- Invariance of `innerHorizonSubdiff` under a $C^1$ perturbation `g` on open `U ∋ x`. -/
theorem innerHorizonSubdiff_add_coe_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → EReal} {g : E → ℝ} {U : Set E}
    {x : E} (hU : IsOpen U) (hx : x ∈ U) (hg : ContDiffOn ℝ 1 g U) :
    innerHorizonSubdiff (fun z ↦ f z + (g z : EReal)) x = innerHorizonSubdiff f x := by
  have hg_at : ContDiffAt ℝ 1 g x := hg.contDiffAt (hU.mem_nhds hx)
  have h_eq : horizonSubdiff (fun z ↦ f z + (g z : EReal)) x = horizonSubdiff f x :=
    Subset.antisymm (horizonSubdiff_add_coe_subset_of_contDiffAt hg_at) (by
      have h := horizonSubdiff_add_coe_subset_of_contDiffAt
        (f := fun z ↦ f z + (g z : EReal)) (g := fun z ↦ -g z) hg_at.neg
      rwa [add_coe_add_neg_coe] at h)
  ext v; simp [mem_innerHorizonSubdiff_iff, h_eq]

end SmoothShift

private def epigraphShearCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) : (E × ℝ) →L[ℝ] (E × ℝ) :=
  ContinuousLinearMap.id ℝ (E × ℝ) +
    (ContinuousLinearMap.inr ℝ E ℝ).comp (L.comp (ContinuousLinearMap.fst ℝ E ℝ))

private lemma epigraphShearCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (p : E × ℝ) : epigraphShearCLM L p = (p.1, p.2 + L p.1) := by
  ext <;> simp [epigraphShearCLM]

private lemma epigraphShearCLM_comp_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) :
    (epigraphShearCLM L).comp (epigraphShearCLM (-L)) = ContinuousLinearMap.id ℝ (E × ℝ) :=
  ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [epigraphShearCLM_apply]

private lemma comp_epigraphShearCLM_mem_frechetNormalCone_of_hasFDerivAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {g : E → ℝ} {L : E →L[ℝ] ℝ}
    {u : E} {β : ℝ} {φ : (E × ℝ) →L[ℝ] ℝ} (hg : HasFDerivAt g L u)
    (hφ : φ ∈ frechetNormalCone (epigraph (fun z ↦ f z + (g z : EReal))) (u, β)) :
    φ.comp (epigraphShearCLM L) ∈ frechetNormalCone (epigraph f) (u, β - g u) := by
  obtain ⟨hmem_u, hball⟩ := mem_frechetNormalCone_iff_exists_pos.1 hφ
  refine mem_frechetNormalCone_iff_exists_pos.2 ⟨mem_epigraph_add_coe_iff.1 hmem_u, fun ε hε ↦ ?_⟩
  let A := epigraphShearCLM L
  let M : ℝ := ‖A‖ + 1; have hM : 0 < M := by positivity
  let C : ℝ := |φ (0, 1)| + 1; have hC : 0 < C := by positivity
  obtain ⟨δ₁, hδ₁, hφ_bd⟩ := hball (ε / (2 * M)) (by positivity)
  let η : ℝ := min 1 (ε / (2 * C)); have hη : 0 < η := lt_min zero_lt_one (by positivity)
  obtain ⟨δ₂, hδ₂, hg_bd⟩ := Metric.mem_nhds_iff.1 (hg.isLittleO.bound hη)
  refine ⟨min (δ₁ / M) δ₂, lt_min (div_pos hδ₁ hM) hδ₂, fun q hq hq_norm ↦ ?_⟩
  let p : E × ℝ := (q.1, q.2 + g q.1)
  have hp_mem : p ∈ epigraph (fun z ↦ f z + (g z : EReal)) := by
    rw [mem_epigraph_add_coe_iff]; simpa [p] using hq
  let Δq : E × ℝ := q - (u, β - g u); let Δp : E × ℝ := p - (u, β)
  let rem : ℝ := g q.1 - g u - L (q.1 - u)
  have hΔp_eq : Δp = A Δq + rem • ((0 : E), (1 : ℝ)) := by
    ext <;> simp [Δp, Δq, p, A, rem, epigraphShearCLM_apply]; ring
  have hrem_le : |rem| ≤ η * ‖Δq‖ := by
    have h1 : ‖rem‖ ≤ η * ‖q.1 - u‖ := hg_bd <| by
      rw [Metric.mem_ball, dist_eq_norm]
      exact (norm_fst_le Δq).trans_lt (hq_norm.trans_le (min_le_right _ _))
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (norm_fst_le Δq) hη.le)
  have hΔp_norm : ‖Δp‖ ≤ M * ‖Δq‖ := by
    have hsn : ‖rem • ((0 : E), (1 : ℝ))‖ = |rem| := by
      rw [norm_smul, Real.norm_eq_abs, Prod.norm_def]; simp
    have h1 : ‖Δp‖ ≤ ‖A Δq‖ + |rem| := by rw [hΔp_eq, ← hsn]; exact norm_add_le _ _
    have h2 : ‖A Δq‖ ≤ ‖A‖ * ‖Δq‖ := A.le_opNorm Δq
    have h3 : η * ‖Δq‖ ≤ 1 * ‖Δq‖ := mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
    dsimp [M]; linarith
  have hφ_p : φ Δp ≤ (ε / 2) * ‖Δq‖ :=
    (hφ_bd p hp_mem <| hΔp_norm.trans_lt <|
      (mul_lt_mul_of_pos_left (hq_norm.trans_le (min_le_left _ _)) hM).trans_eq
        (mul_div_cancel₀ δ₁ hM.ne')).trans <|
      (mul_le_mul_of_nonneg_left hΔp_norm (by positivity)).trans_eq (by field_simp [hM.ne'])
  have hφ_split : φ (A Δq) = φ Δp - rem * φ (0, 1) := by
    have h1 := congrArg φ hΔp_eq; rw [φ.map_add, φ.map_smul, smul_eq_mul] at h1; linarith
  have hrem_err : |rem| * |φ (0, 1)| ≤ (ε / 2) * ‖Δq‖ := by
    have hCη : C * η ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_eq (by field_simp [hC.ne'])
    have h1 := mul_le_mul hrem_le (show |φ (0, 1)| ≤ C by dsimp [C]; linarith) (abs_nonneg _)
      (by positivity)
    nlinarith [norm_nonneg Δq]
  change φ (A Δq) ≤ ε * ‖Δq‖
  have hneg : -(rem * φ (0, 1)) ≤ |rem| * |φ (0, 1)| := by rw [← abs_mul]; exact neg_le_abs _
  linarith

private lemma comp_epigraphShearCLM_mem_limitingNormalCone_of_contDiffOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {g : E → ℝ} {U : Set E}
    {x : E} {β : ℝ} {φ : (E × ℝ) →L[ℝ] ℝ} (hU : IsOpen U) (hx : x ∈ U)
    (hg : ContDiffOn ℝ 1 g U)
    (hφ : φ ∈ limitingNormalCone (epigraph (fun z ↦ f z + (g z : EReal))) (x, β)) :
    φ.comp (epigraphShearCLM (fderiv ℝ g x)) ∈ limitingNormalCone (epigraph f) (x, β - g x) := by
  rcases hφ with ⟨p, Ψ, hmem, hp, hΨ⟩
  have hp1 : Tendsto (fun n ↦ (p n).1) atTop (𝓝 x) := (continuous_fst.tendsto (x, β)).comp hp
  have hp2 : Tendsto (fun n ↦ (p n).2) atTop (𝓝 β) := (continuous_snd.tendsto (x, β)).comp hp
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hp1.eventually (hU.mem_nhds hx))
  have hg_at : ContDiffAt ℝ 1 g x := hg.contDiffAt (hU.mem_nhds hx)
  refine ⟨fun n ↦ ((p (n + N)).1, (p (n + N)).2 - g (p (n + N)).1),
    fun n ↦ (Ψ (n + N)).comp (epigraphShearCLM (fderiv ℝ g (p (n + N)).1)), fun n ↦
      comp_epigraphShearCLM_mem_frechetNormalCone_of_hasFDerivAt
        ((hg.contDiffAt (hU.mem_nhds (hN _ (Nat.le_add_left N n)))).differentiableAt
          one_ne_zero).hasFDerivAt (hmem (n + N)),
    (hp1.comp (tendsto_add_atTop_nat N)).prodMk_nhds ((hp2.comp (tendsto_add_atTop_nat N)).sub
      ((hg_at.continuousAt.tendsto.comp hp1).comp (tendsto_add_atTop_nat N))), ?_⟩
  have hshear_cont : Continuous (fun L : E →L[ℝ] ℝ ↦ epigraphShearCLM L) :=
    continuous_const.add <|
      (((ContinuousLinearMap.compL ℝ (E × ℝ) ℝ (E × ℝ)) (ContinuousLinearMap.inr ℝ E ℝ)).continuous
        ).comp (((ContinuousLinearMap.compL ℝ (E × ℝ) E ℝ).flip
          (ContinuousLinearMap.fst ℝ E ℝ)).continuous)
  exact ((ContinuousLinearMap.compL ℝ (E × ℝ) (E × ℝ) ℝ).isBoundedBilinearMap.continuous.tendsto
    (φ, epigraphShearCLM (fderiv ℝ g x))).comp ((hΨ.comp (tendsto_add_atTop_nat N)).prodMk_nhds <|
      (hshear_cont.tendsto _).comp
        (((hg_at.continuousAt_fderiv one_ne_zero).tendsto.comp hp1).comp (tendsto_add_atTop_nat N)))

/-- Smooth perturbation invariance of `IsSubdiffRegularAt` under a $C^1$ function `g` on `U`. -/
theorem IsSubdiffRegularAt.add_coe_of_contDiffOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {g : H → ℝ} {U : Set H} {x : H}
    (hf : IsSubdiffRegularAt f x) (hU : IsOpen U) (hx : x ∈ U) (hg : ContDiffOn ℝ 1 g U) :
    IsSubdiffRegularAt (fun z ↦ f z + (g z : EReal)) x := by
  have hlsc := isLocallyLowerSemicontinuousAt_add_coe_of_contDiffOn hf.1 hU hx hg
  have htr : (f x + (g x : EReal)).toReal = (f x).toReal + g x := by
    conv_lhs => rw [← EReal.coe_toReal hf.1.ne_top hf.1.ne_bot, ← EReal.coe_add, EReal.toReal_coe]
  refine ⟨hlsc, by
    change f x + (g x : EReal) ≤ ((f x + (g x : EReal)).toReal : EReal)
    exact (EReal.coe_toReal hlsc.ne_top hlsc.ne_bot).ge,
    Subset.antisymm (fun φ hφ ↦ ?_) (frechetNormalCone_subset_limitingNormalCone _ _)⟩
  rw [htr] at hφ ⊢
  have hfre_f : φ.comp (epigraphShearCLM (fderiv ℝ g x)) ∈
      frechetNormalCone (epigraph f) (x, (f x).toReal) :=
    hf.2.2 ▸ (by simpa [add_sub_cancel_right] using
      comp_epigraphShearCLM_mem_limitingNormalCone_of_contDiffOn hU hx hg hφ)
  have hng : HasFDerivAt (fun z ↦ -g z) (-(fderiv ℝ g x)) x :=
    ((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt.neg
  have hback := comp_epigraphShearCLM_mem_frechetNormalCone_of_hasFDerivAt
    (f := fun z ↦ f z + (g z : EReal)) (g := fun z ↦ -g z) (β := (f x).toReal) hng
    (by rw [add_coe_add_neg_coe]; exact hfre_f)
  rwa [ContinuousLinearMap.comp_assoc, epigraphShearCLM_comp_neg, ContinuousLinearMap.comp_id,
    sub_neg_eq_add] at hback
end PolarityAndSubdiffRegularity

/-! ### 3. Partly Smooth Functions and Sets (`IsPartlySmoothAt`) -/

section PartlySmooth

section IsPartlySmoothAPI
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An extended-real function `f : H → EReal` is *partly smooth of order `k` at `x` relative to
`M`* if `M` is an embedded $C^{\max(2, k)}$ submanifold around `x ∈ M`, `f` agrees locally on `M`
with a $C^k$ real function, `f` is subdifferentially regular with nonempty limiting
subdifferential near `x` in `M`, `f` is sharp in nonzero normal directions
(`-subderiv f x w < subderiv f x (-w)`), and `innerLimitingSubdiff f` is inner semicontinuous
along sequences in `M` converging to `x`. -/
def IsPartlySmoothOfOrderAt (k : WithTop ℕ∞) (f : H → EReal) (M : Set H) (x : H) : Prop :=
  x ∈ M ∧ IsSubmanifoldAround (max 2 k) M x ∧
    (∃ U, IsOpen U ∧ x ∈ U ∧ ∃ g : H → ℝ, ContDiffOn ℝ k g U ∧
      ∀ z ∈ M ∩ U, f z = (g z : EReal)) ∧
    (∀ᶠ z in 𝓝[M] x, IsSubdiffRegularAt f z ∧ (innerLimitingSubdiff f z).Nonempty) ∧
    (∀ w ∈ innerLimitingNormalCone M x, w ≠ 0 → -subderiv f x w < subderiv f x (-w)) ∧
    (∀ u : ℕ → H, (∀ n, u n ∈ M) → Tendsto u atTop (𝓝 x) →
      ∀ y ∈ innerLimitingSubdiff f x, ∃ v : ℕ → H,
        (∀ᶠ n in atTop, v n ∈ innerLimitingSubdiff f (u n)) ∧ Tendsto v atTop (𝓝 y))

/-- Definitional unfolding of `VariationalAnalysis.IsPartlySmoothOfOrderAt`. -/
theorem isPartlySmoothOfOrderAt_def (k : WithTop ℕ∞) (f : H → EReal) (M : Set H) (x : H) :
    IsPartlySmoothOfOrderAt k f M x = (x ∈ M ∧ IsSubmanifoldAround (max 2 k) M x ∧
      (∃ U, IsOpen U ∧ x ∈ U ∧ ∃ g : H → ℝ, ContDiffOn ℝ k g U ∧
        ∀ z ∈ M ∩ U, f z = (g z : EReal)) ∧
      (∀ᶠ z in 𝓝[M] x, IsSubdiffRegularAt f z ∧ (innerLimitingSubdiff f z).Nonempty) ∧
      (∀ w ∈ innerLimitingNormalCone M x, w ≠ 0 → -subderiv f x w < subderiv f x (-w)) ∧
      (∀ u : ℕ → H, (∀ n, u n ∈ M) → Tendsto u atTop (𝓝 x) →
        ∀ y ∈ innerLimitingSubdiff f x, ∃ v : ℕ → H,
          (∀ᶠ n in atTop, v n ∈ innerLimitingSubdiff f (u n)) ∧ Tendsto v atTop (𝓝 y))) := rfl

/-- Logical characterization of `VariationalAnalysis.IsPartlySmoothOfOrderAt`. -/
@[simp, grind =]
theorem isPartlySmoothOfOrderAt_iff {k : WithTop ℕ∞} {f : H → EReal} {M : Set H} {x : H} :
    IsPartlySmoothOfOrderAt k f M x ↔ x ∈ M ∧ IsSubmanifoldAround (max 2 k) M x ∧
      (∃ U, IsOpen U ∧ x ∈ U ∧ ∃ g : H → ℝ, ContDiffOn ℝ k g U ∧
        ∀ z ∈ M ∩ U, f z = (g z : EReal)) ∧
      (∀ᶠ z in 𝓝[M] x, IsSubdiffRegularAt f z ∧ (innerLimitingSubdiff f z).Nonempty) ∧
      (∀ w ∈ innerLimitingNormalCone M x, w ≠ 0 → -subderiv f x w < subderiv f x (-w)) ∧
      (∀ u : ℕ → H, (∀ n, u n ∈ M) → Tendsto u atTop (𝓝 x) →
        ∀ y ∈ innerLimitingSubdiff f x, ∃ v : ℕ → H,
          (∀ᶠ n in atTop, v n ∈ innerLimitingSubdiff f (u n)) ∧ Tendsto v atTop (𝓝 y)) := Iff.rfl

/-- Partial smoothness (of order `1`) of `f : H → EReal` at `x` relative to `M`. -/
def IsPartlySmoothAt (f : H → EReal) (M : Set H) (x : H) : Prop := IsPartlySmoothOfOrderAt 1 f M x

/-- Definitional unfolding of `VariationalAnalysis.IsPartlySmoothAt`. -/
theorem isPartlySmoothAt_def (f : H → EReal) (M : Set H) (x : H) :
    IsPartlySmoothAt f M x = IsPartlySmoothOfOrderAt 1 f M x := rfl

/-- Logical characterization of `VariationalAnalysis.IsPartlySmoothAt`. -/
@[simp, grind =]
theorem isPartlySmoothAt_iff {f : H → EReal} {M : Set H} {x : H} :
    IsPartlySmoothAt f M x ↔ IsPartlySmoothOfOrderAt 1 f M x := Iff.rfl

/-- Partial smoothness of a set `S : Set H` at `x` relative to `M`, defined as partial smoothness
of its characteristic indicator `charIndicator S` at `x` relative to `M`. -/
def IsPartlySmoothSetAt (S M : Set H) (x : H) : Prop := IsPartlySmoothAt (charIndicator S) M x

/-- Definitional unfolding of `VariationalAnalysis.IsPartlySmoothSetAt`. -/
theorem isPartlySmoothSetAt_def (S M : Set H) (x : H) :
    IsPartlySmoothSetAt S M x = IsPartlySmoothAt (charIndicator S) M x := rfl

/-- Logical characterization of `VariationalAnalysis.IsPartlySmoothSetAt`. -/
@[simp, grind =]
theorem isPartlySmoothSetAt_iff {S M : Set H} {x : H} :
    IsPartlySmoothSetAt S M x ↔ IsPartlySmoothAt (charIndicator S) M x := Iff.rfl

/-- Order monotonicity of `IsPartlySmoothOfOrderAt` for `k₁ ≤ k₂`. -/
theorem IsPartlySmoothOfOrderAt.mono {k₁ k₂ : WithTop ℕ∞} {f : H → EReal} {M : Set H} {x : H}
    (h : IsPartlySmoothOfOrderAt k₂ f M x) (hk : k₁ ≤ k₂) : IsPartlySmoothOfOrderAt k₁ f M x := by
  rcases h with ⟨hx, hM, ⟨U, hU, hxU, g, hg, hfg⟩, hreg, hsharp, hcont⟩
  exact ⟨hx, hM.mono (max_le_max_left 2 hk), ⟨U, hU, hxU, g, hg.of_le hk, hfg⟩, hreg, hsharp,
    hcont⟩

/-- Every function partly smooth of order `k ≥ 1` at `x` relative to `M` is `IsPartlySmoothAt`. -/
theorem IsPartlySmoothOfOrderAt.isPartlySmoothAt {k : WithTop ℕ∞} {f : H → EReal} {M : Set H}
    {x : H} (h : IsPartlySmoothOfOrderAt k f M x) (hk : 1 ≤ k) : IsPartlySmoothAt f M x :=
  h.mono hk

/-- Equivalence between `IsPartlySmoothSetAt S M x` and order-$2$ partial smoothness of
`charIndicator S`. -/
theorem isPartlySmoothSetAt_iff_ofOrder_two {S M : Set H} {x : H} :
    IsPartlySmoothSetAt S M x ↔ IsPartlySmoothOfOrderAt 2 (charIndicator S) M x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isPartlySmoothAt (by norm_num)⟩
  rcases h with ⟨hx, hM, ⟨U, hU, hxU, _, _, hfg⟩, hreg, hsharp, hcont⟩
  have hmax : max (2 : WithTop ℕ∞) 2 = max 2 1 := by norm_num
  refine ⟨hx, hmax ▸ hM, ⟨U, hU, hxU, fun _ ↦ 0, contDiffOn_const, fun z hz ↦ ?_⟩, hreg, hsharp,
    hcont⟩
  have hzS : z ∈ S := by
    by_contra hnot; exact EReal.coe_ne_top _ (charIndicator_of_notMem hnot ▸ hfg z hz).symm
  simp [charIndicator_of_mem hzS]

end IsPartlySmoothAPI

/-- **Smooth perturbation invariance of `IsPartlySmoothOfOrderAt`**: adding a $C^k$ real function
`g` (`1 ≤ k`) on an open neighborhood `U` of `x` preserves order-`k` partial smoothness at `x`
relative to `M`. -/
theorem IsPartlySmoothOfOrderAt.add_coe_of_contDiffOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {k : WithTop ℕ∞} {f : H → EReal} {g : H → ℝ}
    {M U : Set H} {x : H} (hf : IsPartlySmoothOfOrderAt k f M x) (hk : 1 ≤ k)
    (hU : IsOpen U) (hxU : x ∈ U) (hg : ContDiffOn ℝ k g U) :
    IsPartlySmoothOfOrderAt k (fun z ↦ f z + (g z : EReal)) M x := by
  rcases hf with ⟨hx, hM, ⟨U₀, hU₀, hxU₀, g₀, hg₀, hfg₀⟩, hreg, hsharp, hcont⟩
  have hg1 : ContDiffOn ℝ 1 g U := hg.of_le hk
  have hreg_x : IsSubdiffRegularAt f x := (mem_of_mem_nhdsWithin hx hreg).1
  refine ⟨hx, hM, ⟨U₀ ∩ U, hU₀.inter hU, ⟨hxU₀, hxU⟩, g₀ + g,
      (hg₀.mono inter_subset_left).add (hg.mono inter_subset_right), fun z hz ↦ by
        dsimp only; rw [hfg₀ z ⟨hz.1, hz.2.1⟩, Pi.add_apply, EReal.coe_add]⟩, ?_, ?_, ?_⟩
  · filter_upwards [hreg, nhdsWithin_le_nhds (hU.mem_nhds hxU)] with z ⟨hz_reg, v₀, hv₀⟩ hzU
    exact ⟨hz_reg.add_coe_of_contDiffOn hU hzU hg1, ⟨v₀ + gradient g z, by
      rw [mem_innerLimitingSubdiff_add_coe_iff_of_contDiffOn hU hzU hg1, add_sub_cancel_right]
      exact hv₀⟩⟩
  · intro w hw hw0
    have hg_fd : HasFDerivAt g (fderiv ℝ g x) x :=
      ((hg1.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero).hasFDerivAt
    rw [subderiv_add_coe_of_hasFDerivAt hreg_x.1.ne_bot hreg_x.1.ne_top hg_fd w,
      subderiv_add_coe_of_hasFDerivAt hreg_x.1.ne_bot hreg_x.1.ne_top hg_fd (-w), map_neg]
    exact ereal_neg_add_coe_lt ((fderiv ℝ g x) w) (hsharp w hw hw0)
  · intro u huM hu y' hy'
    obtain ⟨v, hv_ev, hv_lim⟩ := hcont u huM hu _
      ((mem_innerLimitingSubdiff_add_coe_iff_of_contDiffOn hU hxU hg1).1 hy')
    have hgrad_cont : ContinuousAt (gradient g) x :=
      (InnerProductSpace.toDual ℝ H).symm.continuous.continuousAt.comp
        ((hg1.contDiffAt (hU.mem_nhds hxU)).continuousAt_fderiv one_ne_zero)
    refine ⟨fun n ↦ v n + gradient g (u n), ?_,
      by simpa [sub_add_cancel] using hv_lim.add (hgrad_cont.tendsto.comp hu)⟩
    filter_upwards [hv_ev, hu.eventually (hU.mem_nhds hxU)] with n hvn hun
    rwa [mem_innerLimitingSubdiff_add_coe_iff_of_contDiffOn hU hun hg1, add_sub_cancel_right]

/-- Smooth perturbation invariance of `IsPartlySmoothAt` under a $C^1$ function `g` on `U`. -/
theorem IsPartlySmoothAt.add_coe_of_contDiffOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {M U : Set H} {x : H}
    (hf : IsPartlySmoothAt f M x) (hU : IsOpen U) (hxU : x ∈ U) (hg : ContDiffOn ℝ 1 g U) :
    IsPartlySmoothAt (fun z ↦ f z + (g z : EReal)) M x :=
  IsPartlySmoothOfOrderAt.add_coe_of_contDiffOn hf le_rfl hU hxU hg

private lemma frechetNormalCone_congr_isOpen {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S₁ S₂ O : Set E} (hO : IsOpen O) (hinter : S₁ ∩ O = S₂ ∩ O) {y : E}
    (hy : y ∈ O) : frechetNormalCone S₁ y = frechetNormalCone S₂ y := by
  suffices h : ∀ {A B : Set E}, A ∩ O = B ∩ O → frechetNormalCone A y ⊆ frechetNormalCone B y from
    Subset.antisymm (h hinter) (h hinter.symm)
  intro A B hAB ξ ⟨hyA, hξ⟩
  have hmem : ∀ z ∈ O, z ∈ A ↔ z ∈ B := fun z hz ↦ by
    have := Set.ext_iff.1 hAB z; simp only [mem_inter_iff] at this; tauto
  refine ⟨(hmem y hy).1 hyA, fun ε hε ↦ eventually_nhdsWithin_iff.2 ?_⟩
  filter_upwards [eventually_nhdsWithin_iff.1 (hξ ε hε), hO.mem_nhds hy] with z hz hzO hzB
  exact hz ((hmem z hzO).2 hzB)

private lemma limitingNormalCone_congr_isOpen {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S₁ S₂ O : Set E} (hO : IsOpen O) (hinter : S₁ ∩ O = S₂ ∩ O) {z : E}
    (hz : z ∈ O) : limitingNormalCone S₁ z = limitingNormalCone S₂ z := by
  suffices hsub : ∀ {A B : Set E}, A ∩ O = B ∩ O →
      limitingNormalCone A z ⊆ limitingNormalCone B z from
    Subset.antisymm (hsub hinter) (hsub hinter.symm)
  intro A B hAB ξ ⟨p, Ψ, hmem, hp, hΨ⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hp.eventually (hO.mem_nhds hz))
  refine ⟨fun n ↦ p (n + N), fun n ↦ Ψ (n + N), fun n ↦ ?_,
    hp.comp (tendsto_add_atTop_nat N), hΨ.comp (tendsto_add_atTop_nat N)⟩
  rw [← frechetNormalCone_congr_isOpen hO hAB (hN _ (Nat.le_add_left N n))]; exact hmem (n + N)

/-- **Normal-space affine span of the limiting subdifferential**: in a finite-dimensional real
inner product space, if `IsPartlySmoothAt f M x`, then the direction submodule of
`affineSpan ℝ (innerLimitingSubdiff f x)` equals `innerLimitingNormalCone M x`. -/
theorem IsPartlySmoothAt.direction_affineSpan_innerLimitingSubdiff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → EReal} {M : Set H} {x : H} (hf : IsPartlySmoothAt f M x) :
    (((affineSpan ℝ (innerLimitingSubdiff f x)).direction : Submodule ℝ H) : Set H) =
      innerLimitingNormalCone M x := by
  obtain ⟨U, hU, hxU, g, hg, hfg⟩ := hf.2.2.1
  let f₀ : H → EReal := fun z ↦ f z + (((-(g z)) : ℝ) : EReal)
  have hf₀ : IsPartlySmoothAt f₀ M x := hf.add_coe_of_contDiffOn hU hxU hg.neg
  have hshift : innerLimitingSubdiff f₀ x =
      gradient (fun z ↦ -g z) x +ᵥ innerLimitingSubdiff f x := by
    rw [innerLimitingSubdiff_add_coe_of_contDiffOn hU hxU hg.neg]
    ext v; simp only [Set.mem_add, Set.mem_singleton_iff, mem_vadd_set, vadd_eq_add]
    exact ⟨by rintro ⟨w, hw, _, rfl, rfl⟩; exact ⟨w, hw, add_comm _ _⟩,
      by rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, _, rfl, add_comm _ _⟩⟩
  rw [← show (affineSpan ℝ (innerLimitingSubdiff f₀ x)).direction =
      (affineSpan ℝ (innerLimitingSubdiff f x)).direction by
    rw [direction_affineSpan, direction_affineSpan, hshift, vectorSpan_vadd]]
  have hf₀_zero : ∀ z ∈ M ∩ U, f₀ z = 0 := fun z hz ↦ by
    change f z + ((-g z : ℝ) : EReal) = 0
    rw [hfg z hz, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
  have hfx₀ : f₀ x = 0 := hf₀_zero x ⟨hf.1, hxU⟩
  obtain ⟨hreg, v₀, hv₀_lim⟩ := mem_of_mem_nhdsWithin hf₀.1 hf₀.2.2.2.1
  obtain ⟨k, V, Ψ, hV, hxV, _, _, _, hnorm_M⟩ :=
    hf.2.1.innerLimitingNormalCone_eq_range_adjoint (by norm_num)
  let N_sub : Submodule ℝ H := (fderiv ℝ Ψ x).kerᗮ
  have hN_eq : innerLimitingNormalCone M x = (N_sub : Set H) := (hnorm_M x ⟨hf.1, hxV⟩).2
  have hN_fre : innerFrechetNormalCone M x = innerLimitingNormalCone M x :=
    hf.2.1.innerFrechetNormalCone_eq_innerLimitingNormalCone (by norm_num)
  have hsub_N : innerLimitingSubdiff f₀ x ⊆ (N_sub : Set H) := fun v hv ↦ by
    rw [← hN_eq, ← hN_fre, mem_innerFrechetNormalCone_iff]
    refine ⟨hf.1, fun ε hε ↦ ?_⟩
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hxU),
      nhdsWithin_le_nhds ((mem_innerFrechetSubdiff_iff.1 (hreg.innerLimitingSubdiff_eq ▸ hv)).2.2
        ε hε), self_mem_nhdsWithin] with y hyU hy_sub hyM
    rw [hfx₀, hf₀_zero y ⟨hyM, hyU⟩, EReal.toReal_zero, zero_add, ← EReal.coe_zero,
      EReal.coe_le_coe_iff] at hy_sub
    change ⟪v, y - x⟫_ℝ ≤ ε * ‖y - x‖
    linarith [show (innerSL ℝ v) (y - x) = ⟪v, y - x⟫_ℝ from rfl]
  let W : Submodule ℝ H := (affineSpan ℝ (innerLimitingSubdiff f₀ x)).direction
  have hW_eq : W = vectorSpan ℝ (innerLimitingSubdiff f₀ x) := direction_affineSpan _ _
  have hW_le : W ≤ N_sub := by
    rw [hW_eq, vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact N_sub.sub_mem (hsub_N ha) (hsub_N hb)
  rw [hN_eq]; refine Subset.antisymm hW_le fun u₀ hu₀ ↦ ?_
  by_contra hu₀_not
  have : CompleteSpace W := (Submodule.isComplete_of_finiteDimensional W).completeSpace_coe
  let w : H := u₀ - W.starProjection u₀
  have hw_N : w ∈ innerLimitingNormalCone M x := by
    rw [hN_eq]; exact N_sub.sub_mem hu₀ (hW_le (W.starProjection_apply_mem u₀))
  have hw_ne : w ≠ 0 := fun h0 ↦
    hu₀_not (Submodule.starProjection_eq_self_iff.1 (sub_eq_zero.1 h0).symm)
  let c : ℝ := ⟪v₀, w⟫_ℝ
  have hval_lim : ∀ v ∈ innerLimitingSubdiff f₀ x, ⟪v, w⟫_ℝ = c := fun v hv ↦ by
    have h0 : ⟪v - v₀, w⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact Submodule.starProjection_inner_eq_zero u₀ _ (hW_eq ▸ vsub_mem_vectorSpan ℝ hv hv₀_lim)
    rw [inner_sub_left] at h0; dsimp [c]; linarith
  have hval_hor : ∀ u ∈ innerHorizonSubdiff f₀ x, ⟪u, w⟫_ℝ = 0 := fun u hu ↦ by
    have h1 := hval_lim _ (Set.mem_recessionCone.1
      (hreg.innerLimitingSubdiff_eq.symm ▸ hreg.innerHorizonSubdiff_subset_recessionCone hu)
      v₀ hv₀_lim 1 zero_le_one)
    rw [one_smul, inner_add_left] at h1; dsimp [c] at h1; linarith
  obtain ⟨_, _, ε₀, hε₀, hcl_epi⟩ :=
    isLocallyLowerSemicontinuousAt_iff_isClosed_epigraph_inter.1 hreg.1
  have htr₀ : (f₀ x).toReal = 0 := by rw [hfx₀, EReal.toReal_zero]
  rw [htr₀] at hcl_epi
  let C₀ : Set (H × ℝ) := epigraph f₀ ∩ (Metric.closedBall x ε₀ ×ˢ Metric.closedBall 0 ε₀)
  let e : WithLp 2 (H × ℝ) ≃L[ℝ] (H × ℝ) := WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ
  let E_Lp : Set (WithLp 2 (H × ℝ)) := e ⁻¹' C₀
  let zBar : WithLp 2 (H × ℝ) := WithLp.toLp 2 (x, (0 : ℝ))
  have hE_cl : IsClosed E_Lp := hcl_epi.preimage e.continuous
  have hzBar_E : zBar ∈ E_Lp := ⟨by change f₀ x ≤ ((0 : ℝ) : EReal); simp [hfx₀],
    Metric.mem_closedBall_self hε₀.le, Metric.mem_closedBall_self hε₀.le⟩
  have hlim_eq := limitingNormalCone_congr_isOpen (Metric.isOpen_ball.prod Metric.isOpen_ball)
    (show C₀ ∩ (Metric.ball x ε₀ ×ˢ Metric.ball (0 : ℝ) ε₀) =
        epigraph f₀ ∩ (Metric.ball x ε₀ ×ˢ Metric.ball (0 : ℝ) ε₀) by
      ext p; simp only [C₀, mem_inter_iff, mem_prod]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦
        ⟨⟨h1, Metric.ball_subset_closedBall h2.1, Metric.ball_subset_closedBall h2.2⟩, h2⟩⟩)
    (show (x, (0 : ℝ)) ∈ Metric.ball x ε₀ ×ˢ Metric.ball (0 : ℝ) ε₀ from
      ⟨Metric.mem_ball_self hε₀, Metric.mem_ball_self hε₀⟩)
  have horth_polar : ∀ q ∈ innerLimitingNormalCone E_Lp zBar,
      ⟪q, WithLp.toLp 2 (w, c)⟫_ℝ = 0 := fun q hq ↦ by
    let Φ : (H × ℝ) →L[ℝ] ℝ := (innerSL ℝ q).comp (e.symm : (H × ℝ) →L[ℝ] WithLp 2 (H × ℝ))
    have hΦ : Φ ∈ limitingNormalCone (epigraph f₀) (x, (f₀ x).toReal) := by
      rw [htr₀]; exact hlim_eq ▸ (mem_limitingNormalCone_preimage_iff e).1 hq
    change Φ (w, c) = 0
    obtain ⟨hdecomp, hcases⟩ := epigraph_limitingNormal_cases_at hreg.1 hΦ
    have hd_wc := congrArg (· (w, c)) hdecomp
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply, smul_eq_mul] at hd_wc
    rw [hd_wc]
    rcases hcases with ⟨hneg, hlim_sub⟩ | ⟨hzero, hhor_sub⟩
    · let s : ℝ := -(Φ (0, 1)); have hs : 0 < s := neg_pos.2 hneg
      have hvw : (s⁻¹ • Φ.comp (.inl ℝ H ℝ)) w = c :=
        innerSL_toDual_symm (s⁻¹ • Φ.comp (.inl ℝ H ℝ)) ▸ hval_lim _ (by
          rw [mem_innerLimitingSubdiff_iff, innerSL_toDual_symm]; exact hlim_sub)
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        smul_eq_mul] at hvw
      rw [show Φ (w, 0) = s * c by calc
          Φ (w, 0) = s * (s⁻¹ * Φ (w, 0)) := by field_simp [hs.ne']
          _ = s * c := by rw [hvw], show Φ (0, 1) = -s by dsimp [s]; ring]; ring
    · have huw : (Φ.comp (.inl ℝ H ℝ)) w = 0 :=
        innerSL_toDual_symm (Φ.comp (.inl ℝ H ℝ)) ▸ hval_hor _ (by
          rw [mem_innerHorizonSubdiff_iff, innerSL_toDual_symm]; exact hhor_sub)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at huw
      rw [huw, hzero]; ring
  have htan : ∀ σ : ℝ, (σ • w, σ * c) ∈ posTangentConeAt (epigraph f₀) (x, (f₀ x).toReal) := by
    intro σ
    have hpol : σ • WithLp.toLp 2 (w, c) ∈ Metric.polarCone (innerLimitingNormalCone E_Lp zBar) :=
      Metric.mem_polarCone_iff.2 fun q hq ↦ by
        rw [real_inner_smul_left, real_inner_comm, horth_polar q hq, mul_zero]
    have hmem := polarCone_innerLimitingNormalCone_subset_posTangentConeAt hE_cl hzBar_E hpol
    rw [posTangentConeAt_preimage_continuousLinearEquiv e C₀ zBar] at hmem
    rw [htr₀]; exact tangentConeAt_mono inter_subset_left (by simpa [e, zBar] using hmem)
  have hle_pos := subderiv_le_of_mem_posTangentConeAt_epigraph (by simpa using htan 1)
  have hle_neg := subderiv_le_of_mem_posTangentConeAt_epigraph (by simpa using htan (-1))
  exact (hle_neg.trans (EReal.coe_neg c ▸ EReal.neg_le_neg_iff.2 hle_pos)).not_gt
    (hf₀.2.2.2.2.1 w hw_N hw_ne)

/-- If `IsPartlySmoothAt f M x` and `0 ∈ intrinsicInterior ℝ (innerLimitingSubdiff f x)`, then a
closed ball around `0` in `innerLimitingNormalCone M x` lies in `innerLimitingSubdiff f x`. -/
theorem IsPartlySmoothAt.exists_ball_normalCone_subset_innerLimitingSubdiff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → EReal} {M : Set H} {x : H} (hf : IsPartlySmoothAt f M x)
    (h0 : (0 : H) ∈ intrinsicInterior ℝ (innerLimitingSubdiff f x)) :
    ∃ δ > (0 : ℝ), ∀ w ∈ innerLimitingNormalCone M x, ‖w‖ ≤ δ →
      w ∈ innerLimitingSubdiff f x := by
  let S := innerLimitingSubdiff f x
  obtain ⟨y₀, hy₀_int, hy₀_val⟩ := mem_intrinsicInterior.1 h0
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy₀_int)
  have h0_aff : (0 : H) ∈ affineSpan ℝ S := subset_affineSpan ℝ S (intrinsicInterior_subset h0)
  have hdir := hf.direction_affineSpan_innerLimitingSubdiff
  refine ⟨r / 2, half_pos hr, fun w hw hnorm ↦ ?_⟩
  have hw_aff : w ∈ affineSpan ℝ S := by
    simpa using AffineSubspace.vadd_mem_of_mem_direction
      (show w ∈ (affineSpan ℝ S).direction from by
        change w ∈ (((affineSpan ℝ S).direction : Submodule ℝ H) : Set H); rwa [hdir]) h0_aff
  exact hball (a := ⟨w, hw_aff⟩) (Metric.mem_ball.2 <| by
    rw [Subtype.dist_eq, hy₀_val, dist_zero_right]; exact hnorm.trans_lt (half_lt_self hr))

/-- Concrete positive witness: `z ↦ ((|z 0| : ℝ) : EReal)` on `EuclideanSpace ℝ (Fin 2)` is
partly smooth at `0` relative to `{z | z 0 = 0}`. -/
theorem isPartlySmoothAt_abs_fst_zero :
    IsPartlySmoothAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ((|z 0| : ℝ) : EReal))
      {z : EuclideanSpace ℝ (Fin 2) | z 0 = 0} 0 := by
  let E2 := EuclideanSpace ℝ (Fin 2); let E1 := EuclideanSpace ℝ (Fin 1)
  let M : Set E2 := {z | z 0 = 0}; have h0_M : (0 : E2) ∈ M := by change (0 : E2) 0 = 0; simp
  let f₀ : E2 → ℝ := fun z ↦ |z 0|; let f : E2 → EReal := fun z ↦ (f₀ z : EReal)
  let L : E2 →L[ℝ] E1 := ContinuousLinearMap.smulRight
    (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hL_zero : ∀ z : E2, L z = 0 ↔ z 0 = 0 := fun z ↦ by
    rw [show L z = (z 0) • PiLp.single 2 (0 : Fin 1) (1 : ℝ) from rfl, smul_eq_zero,
      PiLp.single_eq_zero_iff]; simp
  have hL_surj : Function.Surjective L := fun y ↦ by
    let x₀ : E2 := EuclideanSpace.single 0 (y 0); refine ⟨x₀, ?_⟩
    rw [show L x₀ = (x₀ 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) from rfl,
      show x₀ 0 = y 0 by simp [x₀]]; ext i; fin_cases i
    rw [Fin.zero_eta, WithLp.ofLp_smul, Pi.smul_apply,
      show EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = PiLp.single 2 0 1 from rfl,
      PiLp.ofLp_single, Pi.single_eq_same, smul_eq_mul, mul_one]
  have hMV : M ∩ Set.univ = {z ∈ Set.univ | L z = 0} := by
    ext z; simp only [M, mem_inter_iff, mem_univ, and_true, true_and, mem_ofPred_eq, hL_zero]
  have hf₀_conv : ConvexOn ℝ Set.univ f₀ := ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    change |a * x 0 + b * y 0| ≤ a * |x 0| + b * |y 0|
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])⟩
  have hf₀_cont : Continuous f₀ :=
    continuous_abs.comp (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).continuous
  have hf_reg : ∀ z : E2, IsSubdiffRegularAt f z ∧ (innerLimitingSubdiff f z).Nonempty :=
    fun z ↦ (isProxRegularAt_of_convexOn_continuousOn hf₀_conv
      hf₀_cont.continuousOn).isSubdiffRegularAt_of_isLocallyLipschitzAt
      (isLocallyLipschitzAt_of_convexOn_of_continuousAt hf₀_conv hf₀_cont.continuousAt)
  refine ⟨h0_M, isSubmanifoldAround_iff.2 ⟨h0_M, 1, Set.univ, L, isOpen_univ, mem_univ 0,
      L.contDiff.contDiffOn, hMV, fun z _ ↦ by rw [L.hasFDerivAt.fderiv]; exact hL_surj⟩,
    ⟨Set.univ, isOpen_univ, mem_univ 0, fun _ ↦ 0, contDiffOn_const,
      fun z hz ↦ by dsimp [f, f₀]; rw [hz.1, abs_zero, EReal.coe_zero]⟩,
    Eventually.of_forall hf_reg, ?_, ?_⟩
  · intro w hw hw0
    obtain ⟨_, hlim_L, hker_L⟩ := innerLimitingNormalCone_eq_range_adjoint_of_isOpen isOpen_univ
      (m := (1 : WithTop ℕ∞)) L.contDiff.contDiffOn le_rfl hMV
      (fun z _ ↦ by rw [L.hasFDerivAt.fderiv]; exact hL_surj) ⟨h0_M, mem_univ 0⟩
    rw [hlim_L, hker_L, L.hasFDerivAt.fderiv] at hw
    have hw1_zero : w 1 = 0 := by
      have h0 := (Submodule.mem_orthogonal L.ker w).1 hw (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        (by rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hL_zero]; simp)
      rw [EuclideanSpace.inner_single_left] at h0; simpa using h0
    have hw0_ne : w 0 ≠ 0 := fun h0 ↦ hw0 (by ext i; fin_cases i <;> [exact h0; exact hw1_zero])
    have hdir : ∀ v : E2, subderiv f 0 v = ((|v 0| : ℝ) : EReal) := fun v ↦ by
      refine subderiv_coe_eq_of_isLocallyLipschitzAt
        (isLocallyLipschitzAt_of_convexOn_of_continuousAt hf₀_conv hf₀_cont.continuousAt) ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds (x := |v 0|)) |>.congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t (ht0 : (0 : ℝ) < t)
      change |v.ofLp 0| = (|(0 : ℝ) + t * v.ofLp 0| - |(0 : ℝ)|) / t
      rw [zero_add, abs_zero, sub_zero, abs_mul, abs_of_pos ht0, mul_div_cancel_left₀ _ ht0.ne']
    rw [hdir w, hdir (-w), PiLp.neg_apply, abs_neg, ← EReal.coe_neg]
    exact EReal.coe_lt_coe_iff.2 (by linarith [abs_pos.2 hw0_ne])
  · intro u huM _ y hy
    refine ⟨fun _ ↦ y, Eventually.of_forall fun n ↦ ?_, tendsto_const_nhds⟩
    rw [(hf_reg (u n)).1.innerLimitingSubdiff_eq]; rw [(hf_reg 0).1.innerLimitingSubdiff_eq] at hy
    have hun0 : (u n).ofLp 0 = 0 := huM n
    have hshift : ∀ z : E2, f (z + u n) = f z := fun z ↦ by
      change ((|z.ofLp 0 + (u n).ofLp 0| : ℝ) : EReal) = ((|z.ofLp 0| : ℝ) : EReal)
      rw [hun0, add_zero]
    rw [mem_innerFrechetSubdiff_iff_exists_pos] at hy ⊢
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := hy.2.2 ε hε; refine ⟨δ, hδ, fun z hz ↦ ?_⟩
    simpa [hshift (z - u n), f, f₀, hun0] using hball (z - u n) (by simpa using hz)

/-- Concrete negative witness: the smooth function `z ↦ (((z 0) ^ 2 : ℝ) : EReal)` on
`EuclideanSpace ℝ (Fin 2)` is *not* partly smooth at `0` relative to `{0}`. -/
theorem not_isPartlySmoothAt_sq_fst_singleton_zero :
    ¬ IsPartlySmoothAt
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ (((z 0) ^ 2 : ℝ) : EReal)) {0} 0 := by
  intro h; let E2 := EuclideanSpace ℝ (Fin 2)
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2); let h₀ : E2 → ℝ := fun z ↦ (z 0) ^ 2
  have hh₀_fd : HasFDerivAt h₀ (0 : E2 →L[ℝ] ℝ) 0 :=
    (p0.hasFDerivAt.pow 2).congr_fderiv (by ext v; simp [p0])
  let e₀ : E2 := EuclideanSpace.single 0 1
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have hnorm : ‖e₀‖ = 1 := by
      rw [show e₀ = PiLp.single 2 (0 : Fin 2) (1 : ℝ) from rfl, PiLp.norm_single, norm_one]
    rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hsharp := h.2.2.2.2.1 e₀ (by simp [innerLimitingNormalCone_singleton_self]) he₀_ne
  change -subderiv (fun z ↦ (h₀ z : EReal)) 0 e₀ <
    subderiv (fun z ↦ (h₀ z : EReal)) 0 (-e₀) at hsharp
  rw [subderiv_coe_eq_of_hasFDerivAt hh₀_fd e₀, subderiv_coe_eq_of_hasFDerivAt hh₀_fd (-e₀)]
    at hsharp
  simp at hsharp

end PartlySmooth
end VariationalAnalysis
