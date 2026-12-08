module

public import PaperLib.Analysis.PDE.ParabolicContinuation.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Paraboloid Witnesses, Linear-in-Time Shift, and Sharpness Counterexamples

Two-dimensional paraboloid positive witnesses, Hessian concavity and convexity separation
witnesses, linear-in-time boundary shift transfer, and two-dimensional hypothesis-sharpness
counterexamples accompanying `ParabolicContinuation`.

## Main declarations

* Paraboloid witnesses: `paraboloidProfile`, `paraboloidProfile_def`, `paraboloidProfile_apply`,
  `abs_exp_neg_sub_le_two_mul_rpow`, `memParabolicHolderC2Beta_paraboloid_global_fin2`,
  `exists_iteratedFDeriv_bound_paraboloid_global_fin2`, `paraboloidProfile_collar_ibvp_fin2`,
  `paraboloidProfile_interior_fin2`, `paraboloidProfile_initial_interior_fin2`,
  `hasMaximalParabolicContinuation_paraboloid_fin2`.
* Hessian concavity/convexity separation witnesses:
  `exists_isHessianConcaveOn_and_not_isHessianConcaveOn`,
  `exists_isHessianConvexOn_and_not_isHessianConvexOn`.
* Boundary shift transfer: `exists_global_smooth_parabolic_ibvp_linear_time_of_shifted`.
* Sharpness counterexamples: `not_quasilinear_collar_conclusion_outside_collar_fin2`,
  `oscillatorySingularWave`, `oscillatorySingularWave_def`, `oscillatorySingularWave_apply`,
  `singularReactionOp`, `singularReactionOp_def`, `singularReactionOp_apply`,
  `oscillatorySingularWave_initial_interior_fin2`,
  `not_interior_holder_bound_singularReactionOp_fin2`,
  `not_hasMaximalParabolicContinuation_pointJump_fin2`.
-/

public section
noncomputable section
namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology PaperLib.Analysis.PDE
open scoped ContDiff

variable {n : ℕ}

/-! ### Paraboloid base-case witnesses on `B(0, 1) ⊂ ℝ²` -/
section ParaboloidWitnesses

/-- Two-dimensional decaying paraboloid profile `u(x, t) = exp (-t) * (1 - ‖x‖²)` solving
`∂_t u = Δ u - 2 ⟪x, ∇ u⟫ + 3 u` on `B(0, 1) × [0, ∞)` with zero Dirichlet boundary data. -/
def paraboloidProfile (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ := Real.exp (-t) * (1 - ‖x‖ ^ 2)

/-- Functional equality unfolding `paraboloidProfile`. -/
theorem paraboloidProfile_def : paraboloidProfile = fun x t ↦ Real.exp (-t) * (1 - ‖x‖ ^ 2) := by
  funext x t; rw [paraboloidProfile]

/-- Pointwise evaluation formula for `paraboloidProfile`. -/
@[simp, grind =] theorem paraboloidProfile_apply (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    paraboloidProfile x t = Real.exp (-t) * (1 - ‖x‖ ^ 2) := by rw [paraboloidProfile]

private lemma contDiff_paraboloidProfile : ContDiff ℝ ∞ (uncurry paraboloidProfile) :=
  (Real.contDiff_exp.comp contDiff_snd.neg).mul (contDiff_const.sub
    ((show (fun w : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ‖w.1‖ ^ 2) = fun w ↦ inner ℝ w.1 w.1 from
      funext fun w ↦ (real_inner_self_eq_norm_sq w.1).symm) ▸ contDiff_fst.inner ℝ contDiff_fst))

private lemma deriv_paraboloidProfile (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    deriv (paraboloidProfile x) t = -Real.exp (-t) * (1 - ‖x‖ ^ 2) := by
  have hd : HasDerivAt (paraboloidProfile x) ((Real.exp (-t) * (-1)) * (1 - ‖x‖ ^ 2)) t :=
    ((hasDerivAt_id t).neg.exp).mul_const (1 - ‖x‖ ^ 2)
  rw [hd.deriv]; ring

private lemma gradient_paraboloidProfile (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    gradient (fun y ↦ paraboloidProfile y t) x = (-2 * Real.exp (-t)) • x := by
  have hsq : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - 0‖ ^ 2) :=
    (show (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - 0‖ ^ 2) = fun y ↦ inner ℝ y y by ext y; simp) ▸
      contDiff_id.inner ℝ contDiff_id
  have hfn : (fun y ↦ paraboloidProfile y t) = Real.exp (-t) •
      ((fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) - fun y ↦ ‖y - 0‖ ^ 2) := by ext y; simp
  rw [hfn, TauCeti.gradient_const_smul,
    TauCeti.gradient_sub (differentiableAt_const 1) (hsq.differentiable (by simp) x),
    gradient_fun_const, TauCeti.gradient_norm_sq_sub]
  simp only [sub_zero, zero_sub, smul_neg, smul_smul, starRingEnd_apply, star_trivial]
  rw [← neg_smul]; congr 1; ring

private lemma hessianMatrix_paraboloidProfile (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (i j : Fin 2) :
    hessianMatrix (fun y ↦ paraboloidProfile y t) x i j =
      if i = j then -2 * Real.exp (-t) else 0 := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    (-2 * Real.exp (-t)) •
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toLinearIsometry.toContinuousLinearMap
  have hlin : fderiv ℝ (fun y ↦ paraboloidProfile y t) = ⇑L := funext fun y ↦ by
    rw [← toDual_gradient, gradient_paraboloidProfile]; ext v; simp [L, smul_apply]; rfl
  have hinner : inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      if i = j then 1 else 0 := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · by_cases hij : i = j <;> simp [hij]
    · intro _ _ hki; simp [hki]
    · simp
  rw [hessianMatrix_apply, hlin, ContinuousLinearMap.fderiv]
  simp only [L, smul_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, InnerProductSpace.toDual_apply_apply,
    smul_eq_mul, hinner]; split_ifs <;> ring

private lemma paraboloidProfile_pde_fin2 (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    deriv (paraboloidProfile x) t =
      (∑ k : Fin 2, hessianMatrix (fun y ↦ paraboloidProfile y t) x k k) +
        (-2 * inner ℝ x (gradient (fun y ↦ paraboloidProfile y t) x) +
          3 * paraboloidProfile x t) := by
  rw [deriv_paraboloidProfile, gradient_paraboloidProfile, Fin.sum_univ_two,
    hessianMatrix_paraboloidProfile, hessianMatrix_paraboloidProfile, paraboloidProfile_apply]
  simp only [↓reduceIte, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring

private lemma paraboloidProfile_pointwise_bounds {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hnx : ‖x‖ ≤ 1) (ht : 0 ≤ t) :
    |paraboloidProfile x t| ≤ 1 ∧ ‖gradient (fun y ↦ paraboloidProfile y t) x‖ ≤ 2 ∧
      |deriv (paraboloidProfile x) t| ≤ 1 ∧
      ∀ i j : Fin 2, |hessianMatrix (fun y ↦ paraboloidProfile y t) x i j| ≤ 2 := by
  have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he : 0 < Real.exp (-t) := Real.exp_pos _
  have h1 : |1 - ‖x‖ ^ 2| ≤ 1 :=
    abs_le.mpr ⟨by nlinarith [norm_nonneg x], by nlinarith [sq_nonneg ‖x‖]⟩
  refine ⟨by rw [paraboloidProfile_apply, abs_mul, abs_of_pos he]
             nlinarith [abs_nonneg (1 - ‖x‖ ^ 2)],
    by rw [gradient_paraboloidProfile, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
         abs_of_pos two_pos, abs_of_pos he]; nlinarith [norm_nonneg x],
    by rw [deriv_paraboloidProfile, neg_mul, abs_neg, abs_mul, abs_of_pos he]
       nlinarith [abs_nonneg (1 - ‖x‖ ^ 2)], fun i j ↦ by
         rw [hessianMatrix_paraboloidProfile]; split_ifs
         · rw [neg_mul, abs_neg, abs_mul, abs_of_pos two_pos, abs_of_pos he]; linarith
         · norm_num⟩

/-- Global Hölder estimate `|exp (-t₁) - exp (-t₂)| ≤ 2 * |t₁ - t₂| ^ γ` on `[0, ∞)` for
`γ ∈ (0, 1]`. -/
theorem abs_exp_neg_sub_le_two_mul_rpow {t₁ t₂ γ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    |Real.exp (-t₁) - Real.exp (-t₂)| ≤ 2 * |t₁ - t₂| ^ γ := by
  by_cases hdt : |t₁ - t₂| ≤ 1
  · have hmv : ‖Real.exp (-t₁) - Real.exp (-t₂)‖ ≤ 1 * ‖t₁ - t₂‖ :=
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun s _ ↦ ((hasDerivAt_id s).neg.exp).differentiableAt) (fun s hs ↦ by
          rw [((hasDerivAt_id s).neg.exp).deriv, Real.norm_eq_abs, mul_neg, mul_one, abs_neg,
            abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr
            (by simp only [Pi.neg_apply, id_eq]; linarith [mem_Ici.mp hs])) ht₂ ht₁
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at hmv
    have hr : |t₁ - t₂| ≤ |t₁ - t₂| ^ γ := by
      rcases eq_or_lt_of_le (abs_nonneg (t₁ - t₂)) with h0 | hpos
      · rw [← h0, Real.zero_rpow hγ0.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge hpos hdt hγ1
    linarith [Real.rpow_nonneg (abs_nonneg (t₁ - t₂)) γ]
  · push Not at hdt
    have hle2 : |Real.exp (-t₁) - Real.exp (-t₂)| ≤ 2 := (abs_sub _ _).trans <| by
      rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      linarith [Real.exp_le_one_iff.mpr (by linarith : -t₁ ≤ 0),
        Real.exp_le_one_iff.mpr (by linarith : -t₂ ≤ 0)]
    linarith [Real.one_le_rpow hdt.le hγ0.le]

/-- Global horizon-independent `C^{2,1/2}` bound (`C₂ = 12`, `β = 1/2`) for `paraboloidProfile` on
`closure (Metric.ball 0 1) × [0, ∞)` in `ℝ²`. -/
theorem memParabolicHolderC2Beta_paraboloid_global_fin2 :
    MemParabolicHolderC2Beta (1 / 2) 12
      (closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ×ˢ Ici 0) paraboloidProfile := by
  have hcl : closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = closedBall 0 1 :=
    closure_ball 0 one_ne_zero
  have hexp_pd : ∀ {x₁ x₂ : EuclideanSpace ℝ (Fin 2)} {t₁ t₂ : ℝ}, 0 ≤ t₁ → 0 ≤ t₂ →
      |Real.exp (-t₁) - Real.exp (-t₂)| ≤ 2 * parabolicDist (x₁, t₁) (x₂, t₂) ^ (1 / 2 : ℝ) :=
    fun {x₁ x₂ t₁ t₂} ht₁ ht₂ ↦
      ((show |t₁ - t₂| ^ (1 / 4 : ℝ) = (Real.sqrt |t₁ - t₂|) ^ (1 / 2 : ℝ) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg _)]; norm_num) ▸
        abs_exp_neg_sub_le_two_mul_rpow ht₁ ht₂ (γ := 1 / 4) (by norm_num) (by norm_num)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.sqrt_nonneg _)
          (by rw [parabolicDist_def]; linarith [norm_nonneg (x₁ - x₂)]) (by positivity))
          (by norm_num))
  refine memParabolicHolderC2Beta_iff.mpr
    ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, t⟩ ⟨hx, ht⟩
    obtain ⟨h1, h2, h3, h4⟩ := paraboloidProfile_pointwise_bounds (by simpa [hcl] using hx) ht
    exact ⟨by linarith, by linarith, by linarith, fun i j ↦ (h4 i j).trans (by norm_num)⟩
  · rintro ⟨x₁, t₁⟩ ⟨hx₁, ht₁⟩ ⟨x₂, t₂⟩ ⟨hx₂, ht₂⟩
    have hnx₁ : ‖x₁‖ ≤ 1 := by simpa [hcl] using hx₁
    have hnx₂ : ‖x₂‖ ≤ 1 := by simpa [hcl] using hx₂
    have hexp_diff := hexp_pd (x₁ := x₁) (x₂ := x₂) (mem_Ici.mp ht₁) (mem_Ici.mp ht₂)
    have hdx_rpow : ‖x₁ - x₂‖ ≤ 2 * parabolicDist (x₁, t₁) (x₂, t₂) ^ (1 / 2 : ℝ) :=
      (show ‖x₁ - x₂‖ ≤ 2 * ‖x₁ - x₂‖ ^ (1 / 2 : ℝ) by
        rw [← Real.sqrt_eq_rpow]
        have hrt : Real.sqrt ‖x₁ - x₂‖ ≤ 2 := by
          rw [Real.sqrt_le_left (by norm_num)]; linarith [norm_sub_le x₁ x₂]
        nlinarith [Real.mul_self_sqrt (norm_nonneg (x₁ - x₂)), Real.sqrt_nonneg ‖x₁ - x₂‖]).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
          (by rw [parabolicDist_def]; linarith [Real.sqrt_nonneg |t₁ - t₂|]) (by positivity))
          (by norm_num))
    have hsq_diff : |‖x₁‖ ^ 2 - ‖x₂‖ ^ 2| ≤ 2 * ‖x₁ - x₂‖ := by
      rw [show ‖x₁‖ ^ 2 - ‖x₂‖ ^ 2 = (‖x₁‖ + ‖x₂‖) * (‖x₁‖ - ‖x₂‖) by ring,
        abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul (by linarith) (abs_norm_sub_norm_le x₁ x₂) (abs_nonneg _) (by norm_num)
    rw [deriv_paraboloidProfile, deriv_paraboloidProfile,
      show (-Real.exp (-t₁) * (1 - ‖x₁‖ ^ 2)) - (-Real.exp (-t₂) * (1 - ‖x₂‖ ^ 2)) =
        -(Real.exp (-t₁) - Real.exp (-t₂)) * (1 - ‖x₁‖ ^ 2) +
          Real.exp (-t₂) * (‖x₁‖ ^ 2 - ‖x₂‖ ^ 2) by ring]
    have htri := abs_add_le (-(Real.exp (-t₁) - Real.exp (-t₂)) * (1 - ‖x₁‖ ^ 2))
      (Real.exp (-t₂) * (‖x₁‖ ^ 2 - ‖x₂‖ ^ 2))
    rw [abs_mul, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)] at htri
    have he₂ : Real.exp (-t₂) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [mem_Ici.mp ht₂])
    linarith [mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by nlinarith [norm_nonneg x₁],
        by nlinarith [sq_nonneg ‖x₁‖]⟩ : |1 - ‖x₁‖ ^ 2| ≤ 1)
        (abs_nonneg (Real.exp (-t₁) - Real.exp (-t₂))),
      mul_le_mul he₂ hsq_diff (abs_nonneg _) zero_le_one,
      Real.rpow_nonneg (parabolicDist_nonneg (x₁, t₁) (x₂, t₂)) (1 / 2 : ℝ)]
  · rintro ⟨x₁, t₁⟩ ⟨_, ht₁⟩ ⟨x₂, t₂⟩ ⟨_, ht₂⟩ i j
    have hexp_diff := hexp_pd (x₁ := x₁) (x₂ := x₂) (mem_Ici.mp ht₁) (mem_Ici.mp ht₂)
    rw [hessianMatrix_paraboloidProfile, hessianMatrix_paraboloidProfile]; split_ifs
    · rw [← mul_sub, abs_mul, abs_neg, abs_of_pos two_pos]
      linarith [Real.rpow_nonneg (parabolicDist_nonneg (x₁, t₁) (x₂, t₂)) (1 / 2 : ℝ)]
    · simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 12)
        (Real.rpow_nonneg (parabolicDist_nonneg (x₁, t₁) (x₂, t₂)) (1 / 2 : ℝ))
  · intro x t₁ t₂ h₁ h₂
    have h34 := abs_exp_neg_sub_le_two_mul_rpow (mem_Ici.mp h₁.2) (mem_Ici.mp h₂.2)
      (γ := (1 + 1 / 2) / 2) (by norm_num) (by norm_num)
    rw [gradient_paraboloidProfile, gradient_paraboloidProfile, ← sub_smul, norm_smul,
      Real.norm_eq_abs, ← mul_sub, abs_mul, abs_neg, abs_of_pos two_pos]
    linarith [mul_le_mul_of_nonneg_left (by simpa [hcl] using h₁.1 : ‖x‖ ≤ 1)
      (mul_nonneg zero_le_two (abs_nonneg (Real.exp (-t₁) - Real.exp (-t₂)))),
      Real.rpow_nonneg (abs_nonneg (t₁ - t₂)) ((1 + 1 / 2 : ℝ) / 2)]
  · intro z _
    have hsm : ContDiffAt ℝ ∞ (uncurry paraboloidProfile) z := contDiff_paraboloidProfile.contDiffAt
    exact ⟨hsm.of_le (by simp),
      (hsm.comp z.1 (contDiffAt_id.prodMk contDiffAt_const)).of_le (by simp)⟩

/-- Horizon-independent all-order `iteratedFDeriv` bounds for `paraboloidProfile` on
`closure (Metric.ball 0 1) × [0, ∞)` in `ℝ²`. -/
theorem exists_iteratedFDeriv_bound_paraboloid_global_fin2 (m : ℕ) :
    ∃ C_m : ℝ, 0 ≤ C_m ∧
      ∀ z ∈ closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ×ˢ Ici 0,
        ‖iteratedFDeriv ℝ m (uncurry paraboloidProfile) z‖ ≤ C_m := by
  let F := uncurry paraboloidProfile
  have hcl : closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = closedBall 0 1 :=
    closure_ball 0 one_ne_zero
  rcases (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).exists_bound_of_continuousOn
      (((contDiff_paraboloidProfile.continuous_iteratedFDeriv (mod_cast le_top)).comp
        (continuous_id.prodMk continuous_const)).norm.continuousOn) with ⟨M, hM⟩
  refine ⟨max M 0, le_max_right M 0, fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ ?_⟩
  have hshift : F = Real.exp (-t) • fun w : EuclideanSpace ℝ (Fin 2) × ℝ ↦ F (w + (0, -t)) := by
    ext ⟨y, s⟩; simp only [Pi.smul_apply, smul_eq_mul, F, uncurry, paraboloidProfile_apply,
      Prod.fst_add, Prod.snd_add, add_zero]; rw [← mul_assoc, ← Real.exp_add]; ring_nf
  have heq : iteratedFDeriv ℝ m F (x, t) = Real.exp (-t) • iteratedFDeriv ℝ m F (x, 0) := by
    have hc : ContDiffAt ℝ m (fun w : EuclideanSpace ℝ (Fin 2) × ℝ ↦ F (w + (0, -t))) (x, t) :=
      (contDiff_paraboloidProfile.comp (contDiff_id.add contDiff_const)).contDiffAt.of_le
        (mod_cast le_top)
    conv_lhs => rw [hshift]
    rw [iteratedFDeriv_const_smul_apply hc, iteratedFDeriv_comp_add_right m (0, -t) (x, t)]; simp
  rw [heq, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (by linarith [mem_Ici.mp ht]))).trans
    ((by simpa using hM x (hcl ▸ hx) : _ ≤ M).trans (le_max_left M 0))

private lemma paraboloidProfile_c21_norm_le {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hnx : ‖x‖ ≤ 1) (ht : 0 ≤ t) :
    |paraboloidProfile x t| + ‖gradient (fun y ↦ paraboloidProfile y t) x‖ +
      |deriv (paraboloidProfile x) t| +
      (∑ i : Fin 2, ∑ j : Fin 2, |hessianMatrix (fun y ↦ paraboloidProfile y t) x i j|) ≤ 8 := by
  obtain ⟨h1, h2, h3, _⟩ := paraboloidProfile_pointwise_bounds hnx ht
  have hhess : (∑ i : Fin 2, ∑ j : Fin 2,
      |hessianMatrix (fun y ↦ paraboloidProfile y t) x i j|) = 4 * Real.exp (-t) := by
    simp only [Fin.sum_univ_two, hessianMatrix_paraboloidProfile, Fin.isValue, one_ne_zero,
      ↓reduceIte, zero_ne_one, abs_zero, add_zero, zero_add]
    rw [neg_mul, abs_neg, abs_mul, abs_of_pos two_pos, abs_of_pos (Real.exp_pos _)]; ring
  linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)]

/-- Positive witness: `paraboloidProfile` satisfies the smooth quasilinear collar IBVP,
uniform parabolicity `(1, 1)`, and `C^{1;1}` bound `M₁ = 6` on `B(0, 1) × [0, 1]`. -/
theorem paraboloidProfile_collar_ibvp_fin2 :
    (∀ z ∈ closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ×ˢ Icc 0 1,
      ContDiffAt ℝ ∞ (uncurry paraboloidProfile) z) ∧
    IsParabolicIBVPSolutionOn (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (quasilinearParabolicOp (fun _ _ _ _ ↦ 1) (fun x _t z p ↦ -2 * inner ℝ x p + 3 * z))
      0 (fun x ↦ 1 - ‖x‖ ^ 2) 1 paraboloidProfile ∧
    IsUniformlyParabolicAlongOn (closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ×ˢ Icc 0 1)
      (quasilinearParabolicOp (fun _ _ _ _ ↦ 1) (fun x _t z p ↦ -2 * inner ℝ x p + 3 * z))
      1 1 paraboloidProfile ∧
    HasParabolicC11BoundOn (closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ×ˢ Icc 0 1)
      6 paraboloidProfile :=
  ⟨fun _ _ ↦ contDiff_paraboloidProfile.contDiffAt,
    ⟨fun ⟨x, t⟩ _ ↦ by
        change deriv (paraboloidProfile x) t =
          (∑ i : Fin 2, ∑ j : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j *
            hessianMatrix (fun y ↦ paraboloidProfile y t) x i j) +
            (-2 * inner ℝ x (gradient (fun y ↦ paraboloidProfile y t) x) +
              3 * paraboloidProfile x t)
        rw [paraboloidProfile_pde_fin2]
        simp [Fin.sum_univ_two, Matrix.one_apply],
      fun _ _ ↦ by simp,
      fun x hx _ _ ↦ by
        rw [frontier_ball 0 one_ne_zero] at hx; simp [show ‖x‖ = 1 by simpa using hx]⟩,
    fun ⟨_, _⟩ _ ↦ by
      rw [matrixPartialDeriv_quasilinearParabolicOp]; exact isUniformlyParabolicMatrix_one,
    fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ by
      obtain ⟨h1, h2, h3, _⟩ := paraboloidProfile_pointwise_bounds
        (by rw [closure_ball 0 one_ne_zero] at hx; simpa using hx) ht.1
      linarith⟩

/-- Positive witness: `paraboloidProfile` is a smooth interior parabolic solution on
`B(0, 1) × (0, 1]` with uniform parabolicity `(1, 1)` and `C^{2;1}` bound `M₂ = 10`. -/
theorem paraboloidProfile_interior_fin2 :
    (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Ioc 0 1,
      ContDiffAt ℝ ∞ (uncurry paraboloidProfile) z) ∧
    HasParabolicJetIn (ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Ioc 0 1) univ paraboloidProfile ∧
    IsParabolicSolutionOn (ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Ioc 0 1)
      (fun x _t z p r ↦ (∑ k : Fin 2, r k k) + (-2 * inner ℝ x p + 3 * z))
      paraboloidProfile ∧
    IsUniformlyParabolicAlongOn (ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Ioc 0 1)
      (fun x _t z p r ↦ (∑ k : Fin 2, r k k) + (-2 * inner ℝ x p + 3 * z))
      1 1 paraboloidProfile ∧
    HasParabolicC21BoundOn (ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Ioc 0 1)
      10 paraboloidProfile :=
  ⟨fun _ _ ↦ contDiff_paraboloidProfile.contDiffAt, fun _ _ ↦ trivial,
    fun ⟨x, t⟩ _ ↦ paraboloidProfile_pde_fin2 x t,
    fun _ _ ↦ by rw [matrixPartialDeriv_trace_add_const]; exact isUniformlyParabolicMatrix_one,
    fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ (paraboloidProfile_c21_norm_le
      (by simpa using (mem_ball.mp hx).le) ht.1.le).trans (by norm_num)⟩

/-- Positive witness: `paraboloidProfile` is a smooth initial-interior parabolic solution on
`B(0, 1) × [0, 1]` with initial datum `1 - ‖x‖²`, uniform parabolicity `(1, 1)`, and `C^{2;1}`
bound `M₂ = 10`. -/
theorem paraboloidProfile_initial_interior_fin2 :
    (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc 0 1,
      ContDiffAt ℝ ∞ (uncurry paraboloidProfile) z) ∧
    (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, paraboloidProfile x 0 = 1 - ‖x‖ ^ 2) ∧
    HasParabolicJetIn (ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc 0 1) univ paraboloidProfile ∧
    IsParabolicSolutionOn (ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Ioc 0 1)
      (fun x _t z p r ↦ (∑ k : Fin 2, r k k) + (-2 * inner ℝ x p + 3 * z))
      paraboloidProfile ∧
    IsUniformlyParabolicAlongOn (ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc 0 1)
      (fun x _t z p r ↦ (∑ k : Fin 2, r k k) + (-2 * inner ℝ x p + 3 * z))
      1 1 paraboloidProfile ∧
    HasParabolicC21BoundOn (ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc 0 1)
      10 paraboloidProfile :=
  ⟨fun _ _ ↦ contDiff_paraboloidProfile.contDiffAt, fun _ _ ↦ by simp, fun _ _ ↦ trivial,
    fun ⟨x, t⟩ _ ↦ paraboloidProfile_pde_fin2 x t,
    fun _ _ ↦ by rw [matrixPartialDeriv_trace_add_const]; exact isUniformlyParabolicMatrix_one,
    fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ (paraboloidProfile_c21_norm_le
      (by simpa using (mem_ball.mp hx).le) ht.1).trans (by norm_num)⟩

/-- Positive witness: `paraboloidProfile` witnesses `HasMaximalParabolicContinuation` on
`B(0, 1) ⊂ ℝ²` with `k = ∞` and `T_max = ⊤`. -/
theorem hasMaximalParabolicContinuation_paraboloid_fin2 :
    HasMaximalParabolicContinuation ∞ (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) univ
      (fun x _t z p r ↦ (∑ k : Fin 2, r k k) + (-2 * inner ℝ x p + 3 * z))
      0 (fun x ↦ 1 - ‖x‖ ^ 2) :=
  ⟨⊤, paraboloidProfile, ENNReal.zero_lt_top,
    fun _ _ _ _ _ ↦ contDiff_paraboloidProfile.contDiffAt, fun _ _ _ _ _ ↦ trivial,
    fun x _ t _ _ ↦ paraboloidProfile_pde_fin2 x t, fun _ _ ↦ by simp,
    fun x hx _ _ _ ↦ by
      rw [frontier_ball 0 one_ne_zero] at hx; simp [show ‖x‖ = 1 by simpa using hx],
    fun _ ↦ rfl⟩

end ParaboloidWitnesses

/-! ### Hessian concavity and convexity separation witnesses -/
section HessianSeparationWitnesses

private lemma isHessianConvexOn_diag_sq (hn : 0 < n) :
    IsHessianConvexOn (univ : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ ×
        EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ))
      (fun _ _ _ _ R ↦ (R ⟨0, hn⟩ ⟨0, hn⟩) ^ 2) :=
  fun _ _ _ _ R₁ R₂ _ _ _ θ hθ ↦ by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hdiff : (1 - θ) * (R₁ ⟨0, hn⟩ ⟨0, hn⟩) ^ 2 + θ * (R₂ ⟨0, hn⟩ ⟨0, hn⟩) ^ 2 -
        ((1 - θ) * R₁ ⟨0, hn⟩ ⟨0, hn⟩ + θ * R₂ ⟨0, hn⟩ ⟨0, hn⟩) ^ 2 =
        θ * (1 - θ) * (R₁ ⟨0, hn⟩ ⟨0, hn⟩ - R₂ ⟨0, hn⟩ ⟨0, hn⟩) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2))
      (sq_nonneg (R₁ ⟨0, hn⟩ ⟨0, hn⟩ - R₂ ⟨0, hn⟩ ⟨0, hn⟩))]

private lemma isHessianConcaveOn_neg_diag_sq (hn : 0 < n) :
    IsHessianConcaveOn (univ : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ ×
        EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ))
      (fun _ _ _ _ R ↦ -(R ⟨0, hn⟩ ⟨0, hn⟩) ^ 2) :=
  fun x t z p R₁ R₂ h1 h2 hseg θ hθ ↦ by
    have h := isHessianConvexOn_diag_sq hn x t z p R₁ R₂ h1 h2 hseg θ hθ
    linarith

private lemma not_isHessianConcaveOn_diag_sq (hn : 0 < n) :
    ¬ IsHessianConcaveOn (univ : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ ×
        EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ))
      (fun _ _ _ _ R ↦ (R ⟨0, hn⟩ ⟨0, hn⟩) ^ 2) := by
  intro h
  have h0 := h 0 0 0 0 0 1 Matrix.isSymm_zero Matrix.isSymm_one
    (fun _ _ ↦ trivial) (1 / 2) (by norm_num)
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, Matrix.one_apply_eq,
    smul_eq_mul] at h0
  norm_num at h0

private lemma not_isHessianConvexOn_neg_diag_sq (hn : 0 < n) :
    ¬ IsHessianConvexOn (univ : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ ×
        EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ))
      (fun _ _ _ _ R ↦ -(R ⟨0, hn⟩ ⟨0, hn⟩) ^ 2) := by
  intro h
  have h0 := h 0 0 0 0 0 1 Matrix.isSymm_zero Matrix.isSymm_one
    (fun _ _ ↦ trivial) (1 / 2) (by norm_num)
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, Matrix.one_apply_eq,
    smul_eq_mul] at h0
  norm_num at h0

/-- Non-vacuity and separation witness for `IsHessianConcaveOn` on `EuclideanSpace ℝ (Fin n)`
for any `0 < n`: `R ↦ -(R ⟨0, hn⟩ ⟨0, hn⟩) ^ 2` is Hessian-concave on `Set.univ`, whereas
`R ↦ (R ⟨0, hn⟩ ⟨0, hn⟩) ^ 2` is not. -/
theorem exists_isHessianConcaveOn_and_not_isHessianConcaveOn (hn : 0 < n) :
    (∃ F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
        Matrix (Fin n) (Fin n) ℝ → ℝ, IsHessianConcaveOn univ F) ∧
    ∃ F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
        Matrix (Fin n) (Fin n) ℝ → ℝ, ¬ IsHessianConcaveOn univ F :=
  ⟨⟨_, isHessianConcaveOn_neg_diag_sq hn⟩, ⟨_, not_isHessianConcaveOn_diag_sq hn⟩⟩

/-- Non-vacuity and separation witness for `IsHessianConvexOn` on `EuclideanSpace ℝ (Fin n)`
for any `0 < n`: `R ↦ (R ⟨0, hn⟩ ⟨0, hn⟩) ^ 2` is Hessian-convex on `Set.univ`, whereas
`R ↦ -(R ⟨0, hn⟩ ⟨0, hn⟩) ^ 2` is not. -/
theorem exists_isHessianConvexOn_and_not_isHessianConvexOn (hn : 0 < n) :
    (∃ F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
        Matrix (Fin n) (Fin n) ℝ → ℝ, IsHessianConvexOn univ F) ∧
    ∃ F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
        Matrix (Fin n) (Fin n) ℝ → ℝ, ¬ IsHessianConvexOn univ F :=
  ⟨⟨_, isHessianConvexOn_diag_sq hn⟩, ⟨_, not_isHessianConvexOn_neg_diag_sq hn⟩⟩

end HessianSeparationWitnesses

/-! ### Linear-in-time boundary shift transfer -/
section LinearTimeShift

/-- Linear-in-time boundary shift transfer: if `F₀(x, p, R)` is independent of `z` and `v` solves
`∂_t v = F₀(x, ∇ v, D² v) - c` smoothly on `closure Q × [0, ∞)` with `v(·, 0) = u₀` and `v = g` on
`frontier Q × [0, ∞)`, then `u(x, t) := v(x, t) + c * t` solves `∂_t u = F₀(x, ∇ u, D² u)` with
`u(x, t) = g x + c * t` on `frontier Q × [0, ∞)`. -/
theorem exists_global_smooth_parabolic_ibvp_linear_time_of_shifted
    {Q : Set (EuclideanSpace ℝ (Fin n))}
    {Ω₀_jet : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {g u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ) {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hv_sm : ∀ x ∈ closure Q, ∀ t, 0 ≤ t → ContDiffAt ℝ ∞ (uncurry v) (x, t))
    (hv_jet : ∀ x ∈ closure Q, ∀ t, 0 ≤ t →
      (x, gradient (fun y ↦ v y t) x, hessianMatrix (fun y ↦ v y t) x) ∈ Ω₀_jet)
    (hv_pde : ∀ x ∈ Q, ∀ t, 0 < t → deriv (v x) t =
      F₀ x (gradient (fun y ↦ v y t) x) (hessianMatrix (fun y ↦ v y t) x) - c)
    (hv_ic : ∀ x ∈ closure Q, v x 0 = u₀ x)
    (hv_bc : ∀ x ∈ frontier Q, ∀ t, 0 ≤ t → v x t = g x) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ x ∈ closure Q, ∀ t, 0 ≤ t → ContDiffAt ℝ ∞ (uncurry u) (x, t)) ∧
      (∀ x ∈ closure Q, ∀ t, 0 ≤ t →
        (x, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ Ω₀_jet) ∧
      (∀ x ∈ Q, ∀ t, 0 < t → deriv (u x) t =
        F₀ x (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) ∧
      (∀ x ∈ closure Q, u x 0 = u₀ x) ∧
      ∀ x ∈ frontier Q, ∀ t, 0 ≤ t → u x t = g x + c * t := by
  let u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦ v x t + c * t
  have hfd : ∀ t, fderiv ℝ (fun y ↦ u y t) = fderiv ℝ (fun y ↦ v y t) :=
    fun t ↦ funext fun _ ↦ fderiv_add_const (c * t)
  have hgr : ∀ x t, gradient (fun y ↦ u y t) x = gradient (fun y ↦ v y t) x :=
    fun _ t ↦ by rw [gradient, gradient, hfd t]
  have hhs : ∀ x t, hessianMatrix (fun y ↦ u y t) x = hessianMatrix (fun y ↦ v y t) x :=
    fun _ t ↦ by ext i j; rw [hessianMatrix_apply, hessianMatrix_apply, hfd t]
  refine ⟨u, fun x hx t ht ↦ (hv_sm x hx t ht).add (contDiffAt_const.mul contDiffAt_snd),
    fun x hx t ht ↦ by rw [hgr, hhs]; exact hv_jet x hx t ht, fun x hx t ht ↦ ?_,
    fun x hx ↦ by simp [u, hv_ic x hx], fun x hx t ht ↦ by simp [u, hv_bc x hx t ht]⟩
  have hd : HasDerivAt (u x) (deriv (v x) t + c * 1) t :=
    (((hv_sm x (subset_closure hx) t ht.le).comp t
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt.add
      ((hasDerivAt_id t).const_mul c)
  rw [hd.deriv, hv_pde x hx t ht, hgr, hhs]; ring

end LinearTimeShift

/-! ### Two-dimensional sharpness counterexamples -/
section SharpnessCounterexamples

/-- Sharpness counterexample 1: collar containment `closure U'_collar ∩ closure Q ⊆ U_collar` is
essential for `lsu_quasilinear_boundary_regularity`. -/
theorem not_quasilinear_collar_conclusion_outside_collar_fin2 :
    ¬ ∃ β C₂ : ℝ, 0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧
      ∀ T > 0, ∀ u,
        (∀ z ∈ ({x | (1 / 2 : ℝ) < ‖x‖} ∩ closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ×ˢ
            Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
        IsParabolicIBVPSolutionOn
          ({x | (1 / 2 : ℝ) < ‖x‖} ∩ ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
          ({x | (1 / 2 : ℝ) < ‖x‖} ∩ closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
          ({x | (1 / 2 : ℝ) < ‖x‖} ∩ frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
          (quasilinearParabolicOp (fun _ _ _ _ ↦ 1) (fun _ _ _ _ ↦ 0)) 0 0 T u →
        (∀ x ∈ {x | (1 / 2 : ℝ) < ‖x‖} ∩ closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
          ∀ t ∈ Icc 0 T, IsUniformlyParabolicMatrix 1 1 (1 : Matrix (Fin 2) (Fin 2) ℝ)) →
        HasParabolicC11BoundOn
          (({x | (1 / 2 : ℝ) < ‖x‖} ∩ closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ×ˢ Icc 0 T)
          0 u →
        MemParabolicHolderC2Beta β C₂
          ((univ ∩ closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ×ˢ Icc 0 T) u := by
  rintro ⟨_, C₂, _, _, hC₂_nn, hC₂⟩
  let bump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1 / 6, 1 / 3, by norm_num, by norm_num⟩
  let u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x _ ↦ (C₂ + 1) * bump x
  have hu_col : ∀ {y : EuclideanSpace ℝ (Fin 2)}, (1 / 2 : ℝ) < ‖y‖ → ∀ t : ℝ,
      (fun z ↦ u z t) =ᶠ[𝓝 y] (fun _ ↦ (0 : ℝ)) := fun {y} hy _ ↦
    Filter.Eventually.mono
      ((isOpen_lt continuous_const continuous_norm).mem_nhds (by linarith : (1 / 3 : ℝ) < ‖y‖))
      fun _ hz ↦ by simp [u, bump.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hz)]
  have hsm : ∀ z ∈ ({x | (1 / 2 : ℝ) < ‖x‖} ∩
      closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ×ˢ Icc 0 1,
      ContDiffAt ℝ ∞ (uncurry u) z :=
    fun _ _ ↦ (contDiff_const.mul (bump.contDiff.comp contDiff_fst)).contDiffAt
  have hibvp : IsParabolicIBVPSolutionOn
      ({x | (1 / 2 : ℝ) < ‖x‖} ∩ ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      ({x | (1 / 2 : ℝ) < ‖x‖} ∩ closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
      ({x | (1 / 2 : ℝ) < ‖x‖} ∩ frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (quasilinearParabolicOp (fun _ _ _ _ ↦ 1) (fun _ _ _ _ ↦ 0)) 0 0 1 u :=
    ⟨fun ⟨x, t⟩ ⟨hx, _⟩ ↦ by
        have hfd : fderiv ℝ (fun y ↦ u y t) =ᶠ[𝓝 x] (fun _ ↦ 0) :=
          (hu_col hx.1 t).eventually_nhds.mono fun y (hy : (fun z ↦ u z t) =ᶠ[𝓝 y] fun _ ↦ 0) ↦ by
            rw [hy.fderiv_eq]; simp
        have hh0 : ∀ i j : Fin 2, hessianMatrix (fun y ↦ u y t) x i j = 0 := fun i j ↦ by
          rw [hessianMatrix_apply, hfd.fderiv_eq]; simp
        change deriv (u x) t =
          (∑ i : Fin 2, ∑ j : Fin 2,
            (1 : Matrix (Fin 2) (Fin 2) ℝ) i j * hessianMatrix (fun y ↦ u y t) x i j) + 0
        simp only [Fin.sum_univ_two, hh0, mul_zero, add_zero]; simp [u],
      fun x hx ↦ (hu_col hx.1 0).self_of_nhds,
      fun x hx t _ ↦ (hu_col hx.1 t).self_of_nhds⟩
  have hpar : ∀ x ∈ {x | (1 / 2 : ℝ) < ‖x‖} ∩ closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
      ∀ t ∈ Icc (0 : ℝ) 1, IsUniformlyParabolicMatrix 1 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    fun _ _ _ _ ↦ isUniformlyParabolicMatrix_one
  have hc11 : HasParabolicC11BoundOn
      (({x | (1 / 2 : ℝ) < ‖x‖} ∩ closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ×ˢ Icc 0 1)
      0 u :=
    fun ⟨x, t⟩ ⟨hx, _⟩ ↦ by
      have hev := hu_col hx.1 t
      have hg0 : gradient (fun y ↦ u y t) x = 0 := by rw [gradient, hev.fderiv_eq]; simp
      simp [hev.self_of_nhds, hg0, u]
  have hval := ((memParabolicHolderC2Beta_iff.mp
    (hC₂ 1 zero_lt_one u hsm hibvp hpar hc11)).2.2.2.1 (0, 0)
    ⟨⟨mem_univ 0, subset_closure (mem_ball_self zero_lt_one)⟩, left_mem_Icc.mpr zero_le_one⟩).1
  have hb0 : bump 0 = 1 := bump.one_of_mem_closedBall (mem_closedBall_self (by norm_num [bump]))
  simp only [u, hb0, mul_one, abs_of_pos (by linarith : 0 < C₂ + 1)] at hval; linarith

/-- Oscillatory exact family `u_m(x, t) = t * (m⁻⁴ cos (m² x₀) + m⁻¹ x₁)` on `ℝ² × ℝ`. -/
def oscillatorySingularWave (m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  t * ((m : ℝ)⁻¹ ^ 4 * Real.cos ((m : ℝ) ^ 2 * x 0) + (m : ℝ)⁻¹ * x 1)

/-- Functional equality unfolding `oscillatorySingularWave`. -/
theorem oscillatorySingularWave_def (m : ℕ) : oscillatorySingularWave m = fun x t ↦
    t * ((m : ℝ)⁻¹ ^ 4 * Real.cos ((m : ℝ) ^ 2 * x 0) + (m : ℝ)⁻¹ * x 1) := by
  funext x t; rw [oscillatorySingularWave]

/-- Pointwise evaluation formula for `oscillatorySingularWave`. -/
@[simp, grind =] theorem oscillatorySingularWave_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) : oscillatorySingularWave m x t =
      t * ((m : ℝ)⁻¹ ^ 4 * Real.cos ((m : ℝ) ^ 2 * x 0) + (m : ℝ)⁻¹ * x 1) := by
  rw [oscillatorySingularWave]

/-- Singular reaction operator on `ℝ² × ℝ` solved by `oscillatorySingularWave m` for `m ≥ 1`. -/
def singularReactionOp (x : EuclideanSpace ℝ (Fin 2)) (t z : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (r : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (∑ k : Fin 2, r k k) +
    ((if p 1 = 0 then 0 else t ^ 4 * (z - p 1 * x 1) / (p 1) ^ 4) + if t = 0 then 0 else z / t)

/-- Functional equality unfolding `singularReactionOp`. -/
theorem singularReactionOp_def : singularReactionOp = fun x t z p r ↦ (∑ k : Fin 2, r k k) +
    ((if p 1 = 0 then 0 else t ^ 4 * (z - p 1 * x 1) / (p 1) ^ 4) +
      if t = 0 then 0 else z / t) := by funext x t z p r; rw [singularReactionOp]

/-- Pointwise evaluation formula for `singularReactionOp`. -/
@[simp, grind =] theorem singularReactionOp_apply (x : EuclideanSpace ℝ (Fin 2)) (t z : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (r : Matrix (Fin 2) (Fin 2) ℝ) :
    singularReactionOp x t z p r = (∑ k : Fin 2, r k k) +
      ((if p 1 = 0 then 0 else t ^ 4 * (z - p 1 * x 1) / (p 1) ^ 4) +
        if t = 0 then 0 else z / t) := by rw [singularReactionOp]

private lemma deriv_oscillatorySingularWave (m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    deriv (oscillatorySingularWave m x) t =
      (m : ℝ)⁻¹ ^ 4 * Real.cos ((m : ℝ) ^ 2 * x 0) + (m : ℝ)⁻¹ * x 1 := by
  have hd : HasDerivAt (oscillatorySingularWave m x)
      (1 * ((m : ℝ)⁻¹ ^ 4 * Real.cos ((m : ℝ) ^ 2 * x 0) + (m : ℝ)⁻¹ * x 1)) t :=
    (hasDerivAt_id t).mul_const _
  rw [hd.deriv, one_mul]

private lemma fderiv_oscillatorySingularWave {m : ℕ} (hm : 1 ≤ m) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ oscillatorySingularWave m y t) x =
      (-t * (m : ℝ)⁻¹ ^ 2 * Real.sin ((m : ℝ) ^ 2 * x 0)) •
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
      (t * (m : ℝ)⁻¹) • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hcos : HasFDerivAt (Real.cos ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ (m : ℝ) ^ 2 * L₀ y) _ x :=
    (Real.hasDerivAt_cos _).comp_hasFDerivAt x (L₀.hasFDerivAt.const_mul ((m : ℝ) ^ 2))
  have hfd : HasFDerivAt (fun y ↦ oscillatorySingularWave m y t) _ x :=
    ((hcos.const_mul ((m : ℝ)⁻¹ ^ 4)).add (L₁.hasFDerivAt.const_mul (m : ℝ)⁻¹)).const_mul t
  rw [hfd.fderiv]; ext v
  simp only [smul_apply, add_apply, smul_eq_mul, L₀, L₁, EuclideanSpace.proj, PiLp.proj_apply]
  field_simp [hm_ne]

private lemma hessianMatrix_oscillatorySingularWave {m : ℕ} (hm : 1 ≤ m)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i j : Fin 2) :
    hessianMatrix (fun y ↦ oscillatorySingularWave m y t) x i j =
      if i = 0 ∧ j = 0 then -t * Real.cos ((m : ℝ) ^ 2 * x 0) else 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hf : fderiv ℝ (fun y ↦ oscillatorySingularWave m y t) =
      (fun y ↦ (-t * (m : ℝ)⁻¹ ^ 2 * (Real.sin ∘ fun y ↦ (m : ℝ) ^ 2 * L₀ y) y) • L₀) +
        fun _ ↦ (t * (m : ℝ)⁻¹) • L₁ := funext fun y ↦ fderiv_oscillatorySingularWave hm t y
  have hsin := ((Real.hasDerivAt_sin _).comp_hasFDerivAt x
    (L₀.hasFDerivAt.const_mul ((m : ℝ) ^ 2))).const_mul (-t * (m : ℝ)⁻¹ ^ 2)
  have hfd2 := (hsin.smul_const L₀).add (hasFDerivAt_const ((t * (m : ℝ)⁻¹) • L₁) x)
  rw [hessianMatrix_apply, hf, hfd2.fderiv]
  simp only [add_zero, ContinuousLinearMap.smulRight_apply, smul_apply, L₀, EuclideanSpace.proj,
    PiLp.proj_apply, PiLp.ofLp_single, smul_eq_mul]
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi hj; simp only [and_self, ↓reduceIte, Pi.single_eq_same]; field_simp [hm_ne]
  · subst hi; simp [hj, Ne.symm hj]
  · subst hj; simp [hi, Ne.symm hi]
  · simp [hi, hj, Ne.symm hi, Ne.symm hj]

/-- For every `m ≥ 1`, `oscillatorySingularWave m` is a smooth initial-interior solution of
`singularReactionOp` on `B(0, 1) × [0, 1] ⊂ ℝ² × ℝ` with `u₀ = 0`, `(λ₀, Λ₀) = (1, 1)`, and
uniform `C^{2;1}` bound `M₂ = 9`. -/
theorem oscillatorySingularWave_initial_interior_fin2 {m : ℕ} (hm : 1 ≤ m) :
    (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc 0 1,
      ContDiffAt ℝ ∞ (uncurry (oscillatorySingularWave m)) z) ∧
    (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, oscillatorySingularWave m x 0 = 0) ∧
    IsParabolicSolutionOn (ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Ioc 0 1)
      singularReactionOp (oscillatorySingularWave m) ∧
    IsUniformlyParabolicAlongOn (ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc 0 1)
      singularReactionOp 1 1 (oscillatorySingularWave m) ∧
    HasParabolicC21BoundOn (ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc 0 1)
      9 (oscillatorySingularWave m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hinv_le1 : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm)
  have hinv_nn : 0 ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr hm_pos.le
  have hsm : ContDiff ℝ ∞ (uncurry (oscillatorySingularWave m)) := contDiff_snd.mul
    ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul
      ((EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).contDiff.comp contDiff_fst)))).add
      (contDiff_const.mul ((EuclideanSpace.proj (1 : Fin 2) : _ →L[ℝ] ℝ).contDiff.comp
        contDiff_fst)))
  have hg1 : ∀ x t, gradient (fun y ↦ oscillatorySingularWave m y t) x 1 = t * (m : ℝ)⁻¹ :=
    fun x t ↦ by
      rw [gradient_apply_eq_fderiv, fderiv_oscillatorySingularWave hm]; simp [EuclideanSpace.proj]
  refine ⟨fun _ _ ↦ hsm.contDiffAt, fun x _ ↦ by simp,
    fun ⟨x, t⟩ ⟨_, ht⟩ ↦ ?_, fun _ _ ↦ ?_, fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ ?_⟩
  · have hp1_ne : gradient (fun y ↦ oscillatorySingularWave m y t) x 1 ≠ 0 := by
      rw [hg1]; exact mul_ne_zero ht.1.ne' (inv_ne_zero hm_pos.ne')
    rw [deriv_oscillatorySingularWave, singularReactionOp_apply, Fin.sum_univ_two,
      hessianMatrix_oscillatorySingularWave hm x t 0 0,
      hessianMatrix_oscillatorySingularWave hm x t 1 1]
    simp only [Fin.isValue, and_self, one_ne_zero, ↓reduceIte, add_zero, hp1_ne, ht.1.ne']
    rw [hg1, oscillatorySingularWave_apply]; field_simp [ht.1.ne', hm_pos.ne']; ring
  · change IsUniformlyParabolicMatrix 1 1
      (matrixPartialDeriv (fun r : Matrix (Fin 2) (Fin 2) ℝ ↦ (∑ k : Fin 2, r k k) + _) _)
    rw [matrixPartialDeriv_trace_add_const]; exact isUniformlyParabolicMatrix_one
  · have hx1 : |x 1| ≤ 1 := (PiLp.norm_apply_le x 1).trans (by simpa using (mem_ball.mp hx).le)
    have hinv2 : (m : ℝ)⁻¹ ^ 2 ≤ 1 := by nlinarith
    have hinv4 : (m : ℝ)⁻¹ ^ 4 ≤ 1 := by nlinarith
    have hterm : |(m : ℝ)⁻¹ ^ 4 * Real.cos ((m : ℝ) ^ 2 * x 0) + (m : ℝ)⁻¹ * x 1| ≤ 2 :=
      (abs_add_le _ _).trans <| by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hinv_nn]
        linarith [mul_le_mul hinv4 (Real.abs_cos_le_one ((m : ℝ) ^ 2 * x 0))
            (abs_nonneg (Real.cos ((m : ℝ) ^ 2 * x 0))) zero_le_one,
          mul_le_mul hinv_le1 hx1 (abs_nonneg (x 1)) zero_le_one]
    have hu_bd : |oscillatorySingularWave m x t| ≤ 2 := by
      rw [oscillatorySingularWave_apply, abs_mul, abs_of_nonneg ht.1]
      nlinarith [ht.2, abs_nonneg ((m : ℝ)⁻¹ ^ 4 * Real.cos ((m : ℝ) ^ 2 * x 0) + (m : ℝ)⁻¹ * x 1)]
    have hdt_bd : |deriv (oscillatorySingularWave m x) t| ≤ 2 :=
      (deriv_oscillatorySingularWave m x t).symm ▸ hterm
    have hgrad_bd : ‖gradient (fun y ↦ oscillatorySingularWave m y t) x‖ ≤ 2 := by
      rw [gradient, LinearIsometryEquiv.norm_map, fderiv_oscillatorySingularWave hm]
      have hproj : ∀ k : Fin 2, ‖(EuclideanSpace.proj k : _ →L[ℝ] ℝ)‖ ≤ 1 := fun k ↦
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
          simpa [EuclideanSpace.proj] using PiLp.norm_apply_le v k
      refine (norm_add_le _ _).trans ?_
      simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg ht.1,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹ ^ 2), abs_of_nonneg hinv_nn]
      have ha : t * (m : ℝ)⁻¹ ^ 2 * |Real.sin ((m : ℝ) ^ 2 * x 0)| ≤ 1 :=
        (mul_le_mul (by nlinarith [ht.1, ht.2, hinv2]) (Real.abs_sin_le_one _)
          (abs_nonneg _) zero_le_one).trans (by norm_num)
      nlinarith [ha, (by nlinarith [ht.1, ht.2, hinv_le1] : t * (m : ℝ)⁻¹ ≤ 1), hproj 0, hproj 1,
        norm_nonneg (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ),
        norm_nonneg (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)]
    have hhess_bd : (∑ i : Fin 2, ∑ j : Fin 2,
        |hessianMatrix (fun y ↦ oscillatorySingularWave m y t) x i j|) ≤ 1 := by
      simp only [Fin.sum_univ_two, hessianMatrix_oscillatorySingularWave hm, Fin.isValue,
        and_self, one_ne_zero, false_and, and_false, ↓reduceIte, abs_zero, add_zero]
      rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_mul ht.2 (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans (by norm_num)
    linarith

/-- Sharpness counterexample 2: smoothness of `F` on `K_jet` is essential for
`evansKrylov_nonlinear_interior_regularity`. -/
theorem not_interior_holder_bound_singularReactionOp_fin2 :
    ¬ ∃ β C₂ : ℝ, 0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧
      ∀ u,
        (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc 0 1,
          ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, u x 0 = 0) →
        HasParabolicJetIn (ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc 0 1) univ u →
        IsParabolicSolutionOn (ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Ioc 0 1)
          singularReactionOp u →
        IsUniformlyParabolicAlongOn (ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc 0 1)
          singularReactionOp 1 1 u →
        HasParabolicC21BoundOn (ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc 0 1) 9 u →
        MemParabolicHolderC2Beta β C₂
          (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ×ˢ Icc (1 / 2) 1) u := by
  rintro ⟨β, C₂, hβ0, _, hC₂_nn, hC₂⟩
  rcases exists_nat_gt ((C₂ + 1) ^ (1 / β)) with ⟨m₀, hm₀⟩
  let m : ℕ := max m₀ 2
  have hm_ge2 : 2 ≤ m := le_max_right m₀ 2; have hm_ge1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm_ge2
  obtain ⟨hsm, hic, hpde, hpar, hc21⟩ := oscillatorySingularWave_initial_interior_fin2 hm_ge1
  have hmem := memParabolicHolderC2Beta_iff.mp
    (hC₂ _ hsm hic (fun _ _ ↦ trivial) hpde hpar hc21)
  let x₂ : EuclideanSpace ℝ (Fin 2) :=
    (Real.pi / (2 * (m : ℝ) ^ 2)) • EuclideanSpace.single (0 : Fin 2) 1
  have hnx₂ : ‖x₂‖ = Real.pi / (2 * (m : ℝ) ^ 2) := by
    rw [norm_smul, show ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 by simp, mul_one,
      Real.norm_of_nonneg (by positivity)]
  have hhold := hmem.2.2.2.2.2.1 (0, 1) ⟨mem_closedBall_self (by positivity), by norm_num⟩
    (x₂, 1) ⟨by rw [mem_closedBall, dist_zero_right, hnx₂, div_le_iff₀ (by positivity)]
                nlinarith [Real.pi_le_four], by norm_num⟩ 0 0
  have hx₂0 : (m : ℝ) ^ 2 * x₂ 0 = Real.pi / 2 := by
    simp only [x₂, PiLp.smul_apply, PiLp.ofLp_single, Pi.single_eq_same, smul_eq_mul, mul_one]
    field_simp [hm_pos.ne']
  rw [hessianMatrix_oscillatorySingularWave hm_ge1 0 1 0 0,
    hessianMatrix_oscillatorySingularWave hm_ge1 x₂ 1 0 0] at hhold
  simp only [and_self, ↓reduceIte, PiLp.zero_apply, mul_zero, Real.cos_zero, mul_one, hx₂0,
    Real.cos_pi_div_two, sub_zero, abs_neg, abs_one] at hhold
  have hdp_le : parabolicDist ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) (x₂, 1) ≤ (m : ℝ)⁻¹ := by
    rw [parabolicDist_def, sub_self, abs_zero, Real.sqrt_zero, add_zero, zero_sub, norm_neg,
      hnx₂, div_le_iff₀ (by positivity)]
    have hmul : (m : ℝ)⁻¹ * (2 * (m : ℝ) ^ 2) = 2 * m := by field_simp [hm_pos.ne']
    linarith [Real.pi_le_four]
  have hm_rpow_gt : C₂ + 1 < (m : ℝ) ^ β := by
    have h1 := Real.rpow_lt_rpow (by positivity)
      (hm₀.trans_le (Nat.cast_le.mpr (le_max_left m₀ 2))) hβ0
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ0.ne', Real.rpow_one] at h1
  have hprod_lt : C₂ * ((m : ℝ)⁻¹) ^ β < 1 := by
    rw [Real.inv_rpow hm_pos.le, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hm_pos β)]
    linarith
  linarith [hhold.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (parabolicDist_nonneg _ _) hdp_le hβ0.le) hC₂_nn)]

/-- Sharpness counterexample 3: smoothness/continuity of `F` is essential for
`gerhardtLunardi_maximal_parabolic_continuation`. -/
theorem not_hasMaximalParabolicContinuation_pointJump_fin2 :
    ¬ HasMaximalParabolicContinuation ∞ (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) univ
      (fun x _t _z _p r ↦ (∑ k : Fin 2, r k k) + if x = 0 then 1 else 0) 0 0 := by
  intro h
  rcases h with ⟨T_max, u, hT_pos, hu_sm, _, hu_pde, _, _, _⟩
  obtain ⟨t₁, ht₁_pos, ht₁_lt⟩ : ∃ t₁ : ℝ, 0 < t₁ ∧ ENNReal.ofReal t₁ < T_max := by
    by_cases htop : T_max = ⊤
    · exact ⟨1, zero_lt_one, htop ▸ ENNReal.ofReal_lt_top⟩
    · lift T_max to NNReal using htop
      have hTp : (0 : ℝ) < (T_max : ℝ) := by exact_mod_cast hT_pos
      refine ⟨(T_max : ℝ) / 2, by linarith, ?_⟩
      rw [← ENNReal.ofReal_coe_nnreal]; exact (ENNReal.ofReal_lt_ofReal_iff hTp).mpr (by linarith)
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i 1
  let R : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ deriv (u y) t₁ -
    (hessianMatrix (fun z ↦ u z t₁) y 0 0 + hessianMatrix (fun z ↦ u z t₁) y 1 1)
  have hc0 : ContDiffAt ℝ ∞ (uncurry u) (0, t₁) :=
    hu_sm 0 (subset_closure (mem_ball_self zero_lt_one)) t₁ ht₁_pos.le ht₁_lt
  have hdt_c : ContinuousAt (fun y ↦ deriv (u y) t₁) 0 :=
    (ContinuousAt.comp_of_eq ((hc0.fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).continuousAt (continuous_id.prodMk continuous_const).continuousAt rfl).congr
      (((continuous_id.prodMk continuous_const).continuousAt.eventually
        ((hc0.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by decide))).mono fun _ hy ↦
        (deriv_time_eq_fderiv_uncurry (hy.differentiableAt one_ne_zero)).symm)
  have hv : ContDiffAt ℝ ∞ (fun z ↦ u z t₁) 0 := hc0.comp 0 (contDiffAt_id.prodMk contDiffAt_const)
  have hh_c : ∀ i : Fin 2, ContinuousAt (fun y ↦ hessianMatrix (fun z ↦ u z t₁) y i i) 0 :=
    fun i ↦ (show (fun y ↦ hessianMatrix (fun z ↦ u z t₁) y i i) =
        fun y ↦ (fderiv ℝ (fderiv ℝ (fun z ↦ u z t₁)) y (e i)) (e i) from
      funext fun y ↦ hessianMatrix_apply _ y i i) ▸
      ((((hv.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiffAt_const).clm_apply contDiffAt_const).continuousAt
  have hRc : ContinuousAt R 0 := hdt_c.sub ((hh_c 0).add (hh_c 1))
  have hray : ContinuousAt (fun s : ℝ ↦ s • e 0) 0 :=
    (continuous_id.smul continuous_const).continuousAt
  have hray_cont : Tendsto (fun s : ℝ ↦ R (s • e 0)) (𝓝[>] 0) (𝓝 (R 0)) :=
    hRc.tendsto.comp (by simpa only [zero_smul] using
      hray.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  have he0 : ‖e 0‖ = 1 := by simp [e]
  have hray_zero : Tendsto (fun s : ℝ ↦ R (s • e 0)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' <| Filter.Eventually.mono
      (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)) fun s hs ↦ by
        have hne : s • e 0 ≠ 0 := smul_ne_zero hs.1.ne' (by intro h0; simp [h0] at he0)
        have hp := hu_pde (s • e 0) (by rw [mem_ball, dist_zero_right, norm_smul, he0, mul_one,
          Real.norm_of_nonneg hs.1.le]; exact hs.2) t₁ ht₁_pos ht₁_lt
        simp only [Fin.sum_univ_two, hne, ↓reduceIte, add_zero] at hp; dsimp only [R]; linarith
  have hR0 := tendsto_nhds_unique hray_cont hray_zero
  have hp0 := hu_pde 0 (mem_ball_self zero_lt_one) t₁ ht₁_pos ht₁_lt
  simp only [Fin.sum_univ_two, ↓reduceIte] at hp0; dsimp only [R] at hR0; linarith

end SharpnessCounterexamples

end TauCeti.PDE
end
