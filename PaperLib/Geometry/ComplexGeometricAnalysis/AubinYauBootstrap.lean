/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.ComplexHessian
import PaperLib.Geometry.ComplexGeometricAnalysis.AubinYauLaplacian
import PaperLib.Geometry.ComplexGeometricAnalysis.HermitianFrame

/-!
# Complex Monge–Ampère Higher-Regularity Bootstrap (`C^{2,α} → C^∞`)

This file applies the difference-quotient and linear elliptic bootstrap from `EllipticBootstrap`
together with the complex-Hessian and `log det` calculus from `ComplexHessian` to upgrade any
`ManifoldC2Holder 𝒜 α` solution of the chart complex Monge–Ampère equation to a globally `C^∞`
Kähler potential solving `Real.log (mongeAmpereRatio hσ hτ x) = φ x + t * f x`.

## Main declarations

- `TauCeti.SmoothTwoForm.IsKahler.mongeAmpere_hasCkHolderOn_three`
- `TauCeti.SmoothTwoForm.IsKahler.mongeAmpere_hasCkHolderOn_all`
- `TauCeti.SmoothTwoForm.IsKahler.contMDiff_infty_of_mongeAmpere_chartC2Holder`
-/

public section
noncomputable section

open ContinuousLinearMap Filter Manifold Metric Module PaperLib.Analysis.PDE Set TauCeti
  TauCeti.PDE Topology
open scoped ComplexOrder ContDiff Matrix NNReal TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm.IsKahler

section MongeAmpereBootstrap

/-- Uniform `C⁰` and `α`-Hölder bounds for difference quotients of a `C^{1,α}` function on a
concentric sub-ball `ball c r₁`. -/
private lemma diffQuot_c0_and_holder_of_hasCkHolderOn_one {n : ℕ}
    {α : ℝ≥0} (hα0 : 0 < α)
    {c : EuclideanSpace ℝ (Fin (n + 1))} {r₁ δ R : ℝ}
    (hr₁ : 0 < r₁) (hδ : 0 < δ) (hr₁δ : r₁ + δ < R)
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg : HasCkHolderOn α c R 1 g) :
    ∃ (M : ℝ) (K : ℝ≥0), 0 ≤ M ∧
      ∀ (p : Fin (n + 1)) (h : ℝ), h ≠ 0 → |h| < δ →
        (∀ ξ ∈ ball c r₁, |diffQuot g p h ξ| ≤ M) ∧
        HolderOnWith K α (diffQuot g p h) (ball c r₁) := by
  let r₂ : ℝ := r₁ + δ
  have hr₂_pos : 0 < r₂ := by linarith
  have hr₂R : r₂ < R := hr₁δ
  obtain ⟨hg_cd1, hg_part⟩ := hasCkHolderOn_succ_iff.1 hg
  have hpart (p : Fin (n + 1)) : ∃ (Mp : ℝ) (Kp : ℝ≥0), 0 ≤ Mp ∧
      (∀ ξ ∈ closedBall c r₂, |coordPartial p g ξ| ≤ Mp) ∧
      HolderOnWith Kp α (coordPartial p g) (closedBall c r₂) := by
    obtain ⟨Kp, hKp⟩ := (hasCkHolderOn_zero_iff.1 (hg_part p)) r₂ hr₂_pos hr₂R
    have hcont : ContinuousOn (coordPartial p g) (closedBall c r₂) := hKp.continuousOn hα0
    obtain ⟨Mp, hMp⟩ := (isCompact_closedBall c r₂).exists_bound_of_continuousOn hcont
    exact ⟨max Mp 0, Kp, le_max_right _ _,
      fun ξ hξ ↦ (show |coordPartial p g ξ| ≤ Mp by
        simpa [Real.norm_eq_abs] using hMp ξ hξ).trans (le_max_left _ _), hKp⟩
  choose Mp Kp hMp0 hMp hKp using hpart
  let M : ℝ := ∑ p, Mp p
  let K : ℝ≥0 := ∑ p, Kp p
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun p _ ↦ hMp0 p
  have hMp_le (p : Fin (n + 1)) : Mp p ≤ M :=
    Finset.single_le_sum (fun q _ ↦ hMp0 q) (Finset.mem_univ p)
  have hKp_le (p : Fin (n + 1)) : Kp p ≤ K :=
    Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ p)
  refine ⟨M, K, hM0, fun p h hh0 hh ↦ ?_⟩
  have hftc (ξ : EuclideanSpace ℝ (Fin (n + 1))) (hξ : ξ ∈ ball c r₁) :
      diffQuot g p h ξ =
        ∫ s in (0 : ℝ)..1,
          coordPartial p g (ξ + (s * h) • EuclideanSpace.single p (1 : ℝ)) := by
    let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun s ↦ ξ + (s * h) • EuclideanSpace.single p (1 : ℝ)
    have hγ_mem (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) : γ s ∈ closedBall c r₂ := by
      rw [uIcc_of_le zero_le_one] at hs
      rw [mem_closedBall]
      have hξ' : dist ξ c < r₁ := mem_ball.1 hξ
      have hnorm : ‖(s * h) • EuclideanSpace.single p (1 : ℝ)‖ ≤ |h| := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1,
          (EuclideanSpace.orthonormal_single (ι := Fin (n + 1)) (𝕜 := ℝ)).1 _, mul_one]
        exact mul_le_of_le_one_left (abs_nonneg h) hs.2
      calc dist (γ s) c ≤ dist (γ s) ξ + dist ξ c := dist_triangle _ _ _
        _ = ‖(s * h) • EuclideanSpace.single p (1 : ℝ)‖ + dist ξ c := by
            simp only [γ]; rw [dist_eq_norm, add_sub_cancel_left]
        _ ≤ r₂ := by linarith
    have hderiv (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun t ↦ g (γ t)) (h * coordPartial p g (γ s)) s := by
      have hγ_d : HasDerivAt γ (h • EuclideanSpace.single p (1 : ℝ)) s := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t * h) h s := by
          simpa using (hasDerivAt_id s).mul_const h
        simpa [γ] using (h1.smul_const (EuclideanSpace.single p (1 : ℝ))).const_add ξ
      have hgd : HasFDerivAt g (fderiv ℝ g (γ s)) (γ s) :=
        ((hg_cd1.differentiableOn one_ne_zero).differentiableAt
          (isOpen_ball.mem_nhds (closedBall_subset_ball hr₂R (hγ_mem s hs)))).hasFDerivAt
      simpa only [Function.comp_def, coordPartial_apply, map_smul, smul_eq_mul] using
        hgd.comp_hasDerivAt s hγ_d
    have hcont : ContinuousOn (fun s ↦ h * coordPartial p g (γ s)) (uIcc (0 : ℝ) 1) := by
      have hγ_cont : Continuous γ :=
        continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
      exact continuousOn_const.mul ((hKp p).continuousOn hα0 |>.comp hγ_cont.continuousOn hγ_mem)
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    rw [intervalIntegral.integral_const_mul] at hI
    have h0 : γ 0 = ξ := by simp [γ]
    have h1 : γ 1 = ξ + h • EuclideanSpace.single p (1 : ℝ) := by simp [γ]
    rw [h0, h1] at hI
    rw [diffQuot_apply, ← hI, inv_mul_cancel_left₀ hh0]
  have hshift_mem (ξ : EuclideanSpace ℝ (Fin (n + 1))) (hξ : ξ ∈ ball c r₁)
      (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
      ξ + (s * h) • EuclideanSpace.single p (1 : ℝ) ∈ closedBall c r₂ := by
    rw [uIcc_of_le zero_le_one] at hs
    rw [mem_closedBall]
    have hξ' : dist ξ c < r₁ := mem_ball.1 hξ
    have hnorm : ‖(s * h) • EuclideanSpace.single p (1 : ℝ)‖ ≤ |h| := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1,
        (EuclideanSpace.orthonormal_single (ι := Fin (n + 1)) (𝕜 := ℝ)).1 _, mul_one]
      exact mul_le_of_le_one_left (abs_nonneg h) hs.2
    calc dist (ξ + (s * h) • EuclideanSpace.single p (1 : ℝ)) c
        ≤ dist (ξ + (s * h) • EuclideanSpace.single p (1 : ℝ)) ξ + dist ξ c :=
          dist_triangle _ _ _
      _ = ‖(s * h) • EuclideanSpace.single p (1 : ℝ)‖ + dist ξ c := by
          rw [dist_eq_norm, add_sub_cancel_left]
      _ ≤ r₂ := by linarith
  have hint (ξ : EuclideanSpace ℝ (Fin (n + 1))) (hξ : ξ ∈ ball c r₁) :
      IntervalIntegrable
        (fun s : ℝ ↦ coordPartial p g (ξ + (s * h) • EuclideanSpace.single p (1 : ℝ)))
        MeasureTheory.volume 0 1 := by
    have hγ : Continuous (fun s : ℝ ↦ ξ + (s * h) • EuclideanSpace.single p (1 : ℝ)) :=
      continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
    exact (((hKp p).continuousOn hα0).comp hγ.continuousOn (hshift_mem ξ hξ)).intervalIntegrable
  refine ⟨fun ξ hξ ↦ ?_, HolderOnWith.of_dist_le fun ξ hξ η hη ↦ ?_⟩
  · rw [hftc ξ hξ]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := M) (a := (0 : ℝ)) (b := 1)
      fun s hs ↦ by
        have hs' : s ∈ uIcc (0 : ℝ) 1 := by
          rw [uIcc_of_le zero_le_one]; rw [Set.uIoc_of_le zero_le_one] at hs
          exact ⟨hs.1.le, hs.2⟩
        rw [Real.norm_eq_abs]
        exact (hMp p _ (hshift_mem ξ hξ s hs')).trans (hMp_le p)
    simpa [Real.norm_eq_abs] using hbd
  · rw [Real.dist_eq, hftc ξ hξ, hftc η hη, ← intervalIntegral.integral_sub (hint ξ hξ) (hint η hη)]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (K : ℝ) * dist ξ η ^ (α : ℝ)) (a := (0 : ℝ)) (b := 1) fun s hs ↦ by
        have hs' : s ∈ uIcc (0 : ℝ) 1 := by
          rw [uIcc_of_le zero_le_one]; rw [Set.uIoc_of_le zero_le_one] at hs
          exact ⟨hs.1.le, hs.2⟩
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        have hd := (hKp p).dist_le (hshift_mem ξ hξ s hs') (hshift_mem η hη s hs')
        have hdeq : dist (ξ + (s * h) • EuclideanSpace.single p (1 : ℝ))
            (η + (s * h) • EuclideanSpace.single p (1 : ℝ)) = dist ξ η := by
          rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub]
        rw [hdeq] at hd
        exact hd.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hKp_le p) (by positivity))
    simpa [Real.norm_eq_abs] using hbd

/-- **Nonlinear `C^{2,α} → C^{3,α}` Monge–Ampère step on a Euclidean ball**: if `u ∈ C^{2,α}(B_R)`
solves `log det(H_σ + i∂∂̄ u) = log det(H_σ) + u + g` with smooth positive definite `H_σ` and
smooth `g`, and `H_u = H_σ + i∂∂̄ u` is positive definite on `B_R`, then `u ∈ C^{3,α}(B_R)`. -/
theorem mongeAmpere_hasCkHolderOn_three {m : ℕ} {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {c : RealModel m} {R : ℝ} (hR : 0 < R)
    {Hσ : RealModel m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    {g u : RealModel m → ℝ}
    (hHσ_cd : ∀ i j, ContDiffOn ℝ ∞ (fun ξ ↦ Hσ ξ i j) (ball c R))
    (hHσ_pos : ∀ ξ ∈ ball c R, (Hσ ξ).PosDef)
    (hg_cd : ContDiffOn ℝ ∞ g (ball c R))
    (hu : HasCkHolderOn α c R 2 u)
    (hHu_pos : ∀ ξ ∈ ball c R,
      (Hσ ξ + complexHessianOfBilin (fderiv ℝ (fderiv ℝ u) ξ)).PosDef)
    (hMA : ∀ ξ ∈ ball c R,
      Real.log (Hσ ξ + complexHessianOfBilin (fderiv ℝ (fderiv ℝ u) ξ)).det.re =
        Real.log (Hσ ξ).det.re + u ξ + g ξ) :
    HasCkHolderOn α c R 3 u := by
  let Hu : RealModel m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    fun ξ ↦ Hσ ξ + complexHessianOfBilin (fderiv ℝ (fderiv ℝ u) ξ)
  have hu2 : ContDiffOn ℝ 2 u (ball c R) := hasCkHolderOn_contDiffOn hα0 hu
  have hu_hol2 := holderOnWith_iteratedFDeriv_two_of_hasCkHolderOn_two hα0 hu
  have hlogHσ_cd : ContDiffOn ℝ ∞ (fun ξ ↦ Real.log (Hσ ξ).det.re) (ball c R) := by
    have hdet_cd : ContDiffOn ℝ ∞ (fun ξ ↦ (Hσ ξ).det) (ball c R) := by
      have hrew : (fun ξ ↦ (Hσ ξ).det) =
          fun ξ ↦ ∑ σ : Equiv.Perm (Fin (m + 1)),
            (Equiv.Perm.sign σ : ℂ) * ∏ i, Hσ ξ (σ i) i := by
        funext ξ; rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
      rw [hrew]
      refine ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul ?_
      have hprod : ∀ (s : Finset (Fin (m + 1))),
          ContDiffOn ℝ ∞ (fun ξ ↦ ∏ i ∈ s, Hσ ξ (σ i) i) (ball c R) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using contDiffOn_const
        | @insert a s ha ih =>
          have hstep : (fun ξ ↦ ∏ i ∈ insert a s, Hσ ξ (σ i) i) =
              fun ξ ↦ Hσ ξ (σ a) a * ∏ i ∈ s, Hσ ξ (σ i) i :=
            funext fun ξ ↦ Finset.prod_insert ha
          rw [hstep]
          exact (hHσ_cd (σ a) a).mul ih
      exact hprod Finset.univ
    have hre_cd : ContDiffOn ℝ ∞ (fun ξ ↦ (Hσ ξ).det.re) (ball c R) :=
      Complex.reCLM.contDiff.comp_contDiffOn hdet_cd
    intro ξ hξ
    exact (Real.contDiffAt_log.mpr
      (posDef_det_re_pos_and_im_zero (hHσ_pos ξ hξ)).1.ne').comp_contDiffWithinAt
      ξ (hre_cd ξ hξ)
  refine hasCkHolderOn_three_of_diffQuot_pde hα0 hα1 hR hu fun r hr hrR ↦ ?_
  let r₁ : ℝ := (2 * r + R) / 3
  let δ : ℝ := (R - r) / 6
  let r₂ : ℝ := r₁ + δ
  have hrr₁ : r < r₁ := by dsimp only [r₁]; linarith
  have hr₁R : r₁ < R := by dsimp only [r₁]; linarith
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hr₁δ : r₁ + δ < R := by dsimp only [r₁, δ]; linarith
  have hr₂_pos : 0 < r₂ := by dsimp only [r₂, r₁, δ]; linarith
  have hr₂R : r₂ < R := hr₁δ
  have hr₁_pos : 0 < r₁ := hr.trans hrr₁
  -- Step 1: Uniform `C^{0,α}` bound for `Hu` on `closedBall c r₂`.
  obtain ⟨Ku2, hKu2⟩ := hu_hol2 r₂ hr₂_pos hr₂R
  have hHσ_hol (i j : Fin (m + 1)) : ∃ K : ℝ≥0,
      HolderOnWith K α (fun ξ ↦ Hσ ξ i j) (closedBall c r₂) := by
    have hre_cd : ContDiffOn ℝ ∞ (fun ξ ↦ (Hσ ξ i j).re) (ball c R) :=
      Complex.reCLM.contDiff.comp_contDiffOn (hHσ_cd i j)
    have him_cd : ContDiffOn ℝ ∞ (fun ξ ↦ (Hσ ξ i j).im) (ball c R) :=
      Complex.imCLM.contDiff.comp_contDiffOn (hHσ_cd i j)
    obtain ⟨Kr, hKr⟩ :=
      (hasCkHolderOn_zero_iff.1 (hasCkHolderOn_of_contDiffOn_infty hα1.le hre_cd 0)) r₂ hr₂_pos hr₂R
    obtain ⟨Ki, hKi⟩ :=
      (hasCkHolderOn_zero_iff.1 (hasCkHolderOn_of_contDiffOn_infty hα1.le him_cd 0)) r₂ hr₂_pos hr₂R
    refine ⟨Kr + Ki, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 := Complex.norm_le_abs_re_add_abs_im (Hσ x i j - Hσ y i j)
    have h2 := hKr.dist_le hx hy
    have h3 := hKi.dist_le hx hy
    rw [Real.dist_eq] at h2 h3
    simp only [Complex.sub_re, Complex.sub_im] at h1
    push_cast
    linarith
  choose KHσ hKHσ using hHσ_hol
  let K_Hu : ℝ≥0 := ∑ i, ∑ j, KHσ i j + 2 * Ku2
  have hHu_hol (i j : Fin (m + 1)) :
      HolderOnWith K_Hu α (fun ξ ↦ Hu ξ i j) (closedBall c r₂) := by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [dist_eq_norm]
    have hsplit : Hu x i j - Hu y i j =
        (Hσ x i j - Hσ y i j) +
          complexHessianOfBilin (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) i j := by
      simp only [Hu, Matrix.add_apply, complexHessianOfBilin_sub, Matrix.sub_apply]; ring
    rw [hsplit]
    have h1 : ‖Hσ x i j - Hσ y i j‖ ≤ (KHσ i j : ℝ) * dist x y ^ (α : ℝ) := by
      simpa [dist_eq_norm] using (hKHσ i j).dist_le hx hy
    have hKHσ_le : (KHσ i j : ℝ) ≤ ∑ a, ∑ b, (KHσ a b : ℝ) :=
      (Finset.single_le_sum (fun _ _ ↦ NNReal.coe_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _)
          (Finset.mem_univ i))
    have h2 : ‖complexHessianOfBilin (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) i j‖ ≤
        2 * (Ku2 : ℝ) * dist x y ^ (α : ℝ) := by
      have hbd := complexHessianOfBilin_entry_norm_le
        (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) i j
      have hdist : ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ =
          dist (iteratedFDeriv ℝ 2 u x) (iteratedFDeriv ℝ 2 u y) := by
        rw [← dist_eq_norm (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ (fderiv ℝ u) y),
          ← continuousMultilinearCurryFin2_iteratedFDeriv_two,
          ← continuousMultilinearCurryFin2_iteratedFDeriv_two]
        exact (continuousMultilinearCurryFin2 ℝ (RealModel m) ℝ).isometry.dist_eq _ _
      rw [hdist] at hbd
      have h3 := hKu2.dist_le hx hy
      linarith
    have htri := norm_add_le (Hσ x i j - Hσ y i j)
      (complexHessianOfBilin (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) i j)
    have hK_eq : (K_Hu : ℝ) = ∑ a, ∑ b, (KHσ a b : ℝ) + 2 * (Ku2 : ℝ) := by
      simp [K_Hu]
    rw [hK_eq]
    have h1' : ‖Hσ x i j - Hσ y i j‖ ≤ (∑ a, ∑ b, (KHσ a b : ℝ)) * dist x y ^ (α : ℝ) :=
      h1.trans (mul_le_mul_of_nonneg_right hKHσ_le (by positivity))
    linarith
  -- Step 2: Uniform positive definiteness bounds `lam₀ I ≤ Hu ξ ≤ Lam₀ I` on `closedBall c r₂`.
  obtain ⟨lam₀, Lam₀, hlam₀, hlamLam, hHu_quad⟩ :=
    exists_uniform_quad_bounds_of_continuousOn_posDef (isCompact_closedBall c r₂)
      ⟨c, mem_closedBall_self hr₂_pos.le⟩
      (fun i j ↦ (hHu_hol i j).continuousOn hα0)
      (fun ξ hξ ↦ hHu_pos ξ (closedBall_subset_ball hr₂R hξ))
  have hLam₀ : 0 < Lam₀ := hlam₀.trans_le hlamLam
  -- Step 3: Uniform difference-quotient bounds for `log det Hσ + u + g` and `Hσ` entries.
  have hrhs_fn_reg : HasCkHolderOn α c R 1 (fun ξ ↦ Real.log (Hσ ξ).det.re + u ξ + g ξ) :=
    hasCkHolderOn_add
      (hasCkHolderOn_add (hasCkHolderOn_of_contDiffOn_infty hα1.le hlogHσ_cd 1)
        (hasCkHolderOn_of_le hα1.le (by omega) hu))
      (hasCkHolderOn_of_contDiffOn_infty hα1.le hg_cd 1)
  obtain ⟨M_rhs, K_rhs, _, h_rhs_dq⟩ :=
    diffQuot_c0_and_holder_of_hasCkHolderOn_one hα0 hr₁_pos hδ_pos hr₁δ hrhs_fn_reg
  have hHσ_dq (i j : Fin (m + 1)) : ∃ (Mij : ℝ) (Kij : ℝ≥0), 0 ≤ Mij ∧
      ∀ (p : Fin (2 * m + 1 + 1)) (h : ℝ), h ≠ 0 → |h| < δ →
        (∀ ξ ∈ ball c r₁,
          ‖(h : ℂ)⁻¹ *
            (Hσ (ξ + h • EuclideanSpace.single p (1 : ℝ)) i j - Hσ ξ i j)‖ ≤ Mij) ∧
        HolderOnWith Kij α
          (fun ξ ↦ (h : ℂ)⁻¹ *
            (Hσ (ξ + h • EuclideanSpace.single p (1 : ℝ)) i j - Hσ ξ i j))
          (ball c r₁) := by
    have hre_cd : ContDiffOn ℝ ∞ (fun η ↦ (Hσ η i j).re) (ball c R) :=
      Complex.reCLM.contDiff.comp_contDiffOn (hHσ_cd i j)
    have him_cd : ContDiffOn ℝ ∞ (fun η ↦ (Hσ η i j).im) (ball c R) :=
      Complex.imCLM.contDiff.comp_contDiffOn (hHσ_cd i j)
    obtain ⟨Mr, Kr, hMr0, hre⟩ :=
      diffQuot_c0_and_holder_of_hasCkHolderOn_one hα0 hr₁_pos hδ_pos hr₁δ
        (hasCkHolderOn_of_contDiffOn_infty hα1.le hre_cd 1)
    obtain ⟨Mi, Ki, hMi0, him⟩ :=
      diffQuot_c0_and_holder_of_hasCkHolderOn_one hα0 hr₁_pos hδ_pos hr₁δ
        (hasCkHolderOn_of_contDiffOn_infty hα1.le him_cd 1)
    refine ⟨Mr + Mi, Kr + Ki, by positivity, fun p h hh0 hh ↦ ?_⟩
    have hre_eq (ξ : RealModel m) :
        ((h : ℂ)⁻¹ * (Hσ (ξ + h • EuclideanSpace.single p (1 : ℝ)) i j - Hσ ξ i j)).re =
          diffQuot (fun η ↦ (Hσ η i j).re) p h ξ := by
      rw [show (h : ℂ)⁻¹ = ((h⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
        Complex.sub_re, diffQuot_apply]
    have him_eq (ξ : RealModel m) :
        ((h : ℂ)⁻¹ * (Hσ (ξ + h • EuclideanSpace.single p (1 : ℝ)) i j - Hσ ξ i j)).im =
          diffQuot (fun η ↦ (Hσ η i j).im) p h ξ := by
      rw [show (h : ℂ)⁻¹ = ((h⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul,
        Complex.sub_im, diffQuot_apply]
    refine ⟨fun ξ hξ ↦ ?_, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
    · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [hre_eq, him_eq]
      exact add_le_add ((hre p h hh0 hh).1 ξ hξ) ((him p h hh0 hh).1 ξ hξ)
    · rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.sub_re, Complex.sub_im, hre_eq, hre_eq, him_eq, him_eq]
      have h1 := (hre p h hh0 hh).2.dist_le hx hy
      have h2 := (him p h hh0 hh).2.dist_le hx hy
      rw [Real.dist_eq] at h1 h2
      push_cast; linarith
  choose MHσ KHσ_dq hMHσ0 hHσ_dq_all using hHσ_dq
  let nC : ℕ := m + 1
  let lam_inv : ℝ≥0 := ⟨lam₀⁻¹, by positivity⟩
  let Ka_mat : ℝ≥0 := ⟨(nC : ℝ) ^ 2 * lam₀⁻¹ ^ 2 * (K_Hu : ℝ), by positivity⟩
  let M_Hσ_sum : ℝ≥0 := ⟨∑ i, ∑ j, MHσ i j,
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hMHσ0 i j⟩
  let K_Hσ_sum : ℝ≥0 := ∑ i, ∑ j, KHσ_dq i j
  let K_tot : ℝ≥0 := 2 * (K_rhs + (lam_inv * K_Hσ_sum + Ka_mat * M_Hσ_sum))
  refine ⟨r₁, hrr₁, hr₁R, δ, hδ_pos, hr₁δ, Lam₀⁻¹, lam₀⁻¹, Ka_mat, K_tot, fun p h hh0 hh ↦ ?_⟩
  have hh_ne : h ≠ 0 := abs_pos.mp hh0
  have hsh_sub (ξ : RealModel m) (hξ : ξ ∈ ball c r₁) :
      ξ + h • EuclideanSpace.single p (1 : ℝ) ∈ closedBall c r₂ := by
    rw [mem_closedBall]
    have h1 := mem_ball.1 hξ
    have h2 : ‖h • EuclideanSpace.single p (1 : ℝ)‖ = |h| := by
      rw [norm_smul, Real.norm_eq_abs,
        (EuclideanSpace.orthonormal_single (ι := Fin (2 * m + 1 + 1)) (𝕜 := ℝ)).1 _, mul_one]
    calc dist (ξ + h • EuclideanSpace.single p (1 : ℝ)) c
        ≤ dist (ξ + h • EuclideanSpace.single p (1 : ℝ)) ξ + dist ξ c := dist_triangle _ _ _
      _ = |h| + dist ξ c := by rw [dist_eq_norm, add_sub_cancel_left, h2]
      _ ≤ r₂ := by linarith
  let Hs : ℝ → RealModel m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    fun s ξ ↦
      ((1 - s : ℝ) : ℂ) • Hu ξ + (s : ℂ) • Hu (ξ + h • EuclideanSpace.single p (1 : ℝ))
  have hHs_herm (s : ℝ) (ξ : RealModel m) (hξ : ξ ∈ ball c r₁) : (Hs s ξ).IsHermitian := by
    have h0 := (hHu_pos ξ (ball_subset_ball hr₁R.le hξ)).1
    have h1 := (hHu_pos _ (closedBall_subset_ball hr₂R (hsh_sub ξ hξ))).1
    ext i j
    simp only [Hs, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.star_def, map_add, map_mul, Complex.conj_ofReal]
    have h0' : starRingEnd ℂ (Hu ξ j i) = Hu ξ i j := congrFun (congrFun h0 i) j
    have h1' : starRingEnd ℂ (Hu (ξ + h • EuclideanSpace.single p (1 : ℝ)) j i) =
        Hu (ξ + h • EuclideanSpace.single p (1 : ℝ)) i j := congrFun (congrFun h1 i) j
    rw [h0', h1']
  have hHs_quad (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ξ : RealModel m) (hξ : ξ ∈ ball c r₁)
      (v : Fin (m + 1) → ℂ) :
      lam₀ * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ Hs s ξ *ᵥ v).re ∧
      (star v ⬝ᵥ Hs s ξ *ᵥ v).re ≤ Lam₀ * ∑ i, ‖v i‖ ^ 2 := by
    have h0 := hHu_quad ξ (ball_subset_closedBall (ball_subset_ball (by linarith) hξ)) v
    have h1 := hHu_quad _ (hsh_sub ξ hξ) v
    have hexp : (star v ⬝ᵥ Hs s ξ *ᵥ v).re =
        (1 - s) * (star v ⬝ᵥ Hu ξ *ᵥ v).re +
          s * (star v ⬝ᵥ Hu (ξ + h • EuclideanSpace.single p (1 : ℝ)) *ᵥ v).re := by
      simp only [Hs, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
    rw [hexp]
    have hs0 : 0 ≤ s := hs.1
    have hs1 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
    constructor <;> nlinarith
  have hHs_inv_quad (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ξ : RealModel m) (hξ : ξ ∈ ball c r₁)
      (w : Fin (m + 1) → ℂ) :
      Lam₀⁻¹ * ∑ i, ‖w i‖ ^ 2 ≤ (star w ⬝ᵥ (Hs s ξ)⁻¹ *ᵥ w).re ∧
      (star w ⬝ᵥ (Hs s ξ)⁻¹ *ᵥ w).re ≤ lam₀⁻¹ * ∑ i, ‖w i‖ ^ 2 :=
    herm_inv_quad_bounds (hHs_herm s ξ hξ) hlam₀ (hHs_quad s hs ξ hξ) w
  have hHs_pos (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ξ : RealModel m) (hξ : ξ ∈ ball c r₁) :
      (Hs s ξ).PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨hHs_herm s ξ hξ, fun v hv ↦ ?_⟩
    have him : (star v ⬝ᵥ Hs s ξ *ᵥ v).im = 0 :=
      isHermitian_quad_im_eq_zero (hHs_herm s ξ hξ) v
    have hsum_pos : 0 < ∑ i : Fin (m + 1), ‖v i‖ ^ 2 := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hv
      have h1 : 0 < ‖v i₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hi₀)
      exact lt_of_lt_of_le h1
        (Finset.single_le_sum (f := fun i ↦ ‖v i‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i₀))
    have hre_pos : 0 < (star v ⬝ᵥ Hs s ξ *ᵥ v).re :=
      (mul_pos hlam₀ hsum_pos).trans_le (hHs_quad s hs ξ hξ v).1
    exact Complex.pos_iff.2 ⟨hre_pos, him.symm⟩
  have hHs_inv_herm (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ξ : RealModel m) (hξ : ξ ∈ ball c r₁) :
      ((Hs s ξ)⁻¹).IsHermitian := (hHs_pos s hs ξ hξ).inv.1
  have hHs_inv_entry_le (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ξ : RealModel m) (hξ : ξ ∈ ball c r₁)
      (i j : Fin (m + 1)) :
      ‖(Hs s ξ)⁻¹ i j‖ ≤ lam₀⁻¹ :=
    norm_entry_le_of_herm_quad_bounds (hHs_inv_herm s hs ξ hξ)
      (fun v ↦ ⟨(mul_nonneg (inv_nonneg.2 hLam₀.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
        (hHs_inv_quad s hs ξ hξ v).1, (hHs_inv_quad s hs ξ hξ v).2⟩) i j
  -- Resolvent identity gives Hölder bound for `(Hs s ξ)⁻¹` entries.
  have hHs_inv_hol (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (i j : Fin (m + 1)) :
      HolderOnWith Ka_mat α (fun ξ ↦ (Hs s ξ)⁻¹ i j) (ball c r₁) := by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [dist_eq_norm]
    have hres : (Hs s x)⁻¹ - (Hs s y)⁻¹ = (Hs s x)⁻¹ * (Hs s y - Hs s x) * (Hs s y)⁻¹ := by
      have hdetx : IsUnit (Hs s x).det := isUnit_iff_ne_zero.2 (hHs_pos s hs x hx).det_pos.ne'
      have hdety : IsUnit (Hs s y).det := isUnit_iff_ne_zero.2 (hHs_pos s hs y hy).det_pos.ne'
      calc (Hs s x)⁻¹ - (Hs s y)⁻¹
          = (Hs s x)⁻¹ * 1 - 1 * (Hs s y)⁻¹ := by rw [Matrix.mul_one, Matrix.one_mul]
        _ = (Hs s x)⁻¹ * (Hs s y * (Hs s y)⁻¹) - ((Hs s x)⁻¹ * Hs s x) * (Hs s y)⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hdety, Matrix.nonsing_inv_mul _ hdetx]
        _ = (Hs s x)⁻¹ * (Hs s y - Hs s x) * (Hs s y)⁻¹ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    have hentry : (Hs s x)⁻¹ i j - (Hs s y)⁻¹ i j =
        ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
          (Hs s x)⁻¹ i a * (Hs s y a b - Hs s x a b) * (Hs s y)⁻¹ b j := by
      have h := congrFun (congrFun hres i) j
      simp only [Matrix.sub_apply, Matrix.mul_apply, Finset.sum_mul] at h
      rw [Finset.sum_comm] at h
      exact h
    have hdiff_Hs (a b : Fin (m + 1)) :
        ‖Hs s y a b - Hs s x a b‖ ≤ (K_Hu : ℝ) * dist x y ^ (α : ℝ) := by
      have hsub : Hs s y a b - Hs s x a b =
          ((1 - s : ℝ) : ℂ) * (Hu y a b - Hu x a b) +
            (s : ℂ) * (Hu (y + h • EuclideanSpace.single p (1 : ℝ)) a b -
              Hu (x + h • EuclideanSpace.single p (1 : ℝ)) a b) := by
        simp only [Hs, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hsub]
      have h1 : ‖Hu y a b - Hu x a b‖ ≤ (K_Hu : ℝ) * dist x y ^ (α : ℝ) := by
        have hd := (hHu_hol a b).dist_le
          (ball_subset_closedBall (ball_subset_ball (by linarith) hy))
          (ball_subset_closedBall (ball_subset_ball (by linarith) hx))
        rwa [dist_eq_norm, dist_comm y x] at hd
      have h2 : ‖Hu (y + h • EuclideanSpace.single p (1 : ℝ)) a b -
            Hu (x + h • EuclideanSpace.single p (1 : ℝ)) a b‖ ≤
          (K_Hu : ℝ) * dist x y ^ (α : ℝ) := by
        have hd := (hHu_hol a b).dist_le (hsh_sub y hy) (hsh_sub x hx)
        have hdeq : dist (y + h • EuclideanSpace.single p (1 : ℝ))
            (x + h • EuclideanSpace.single p (1 : ℝ)) = dist x y := by
          rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, norm_sub_rev]
        rwa [dist_eq_norm, hdeq] at hd
      calc ‖((1 - s : ℝ) : ℂ) * (Hu y a b - Hu x a b) +
              (s : ℂ) * (Hu (y + h • EuclideanSpace.single p (1 : ℝ)) a b -
                Hu (x + h • EuclideanSpace.single p (1 : ℝ)) a b)‖
          ≤ ‖((1 - s : ℝ) : ℂ)‖ * ‖Hu y a b - Hu x a b‖ +
            ‖(s : ℂ)‖ *
              ‖Hu (y + h • EuclideanSpace.single p (1 : ℝ)) a b -
                Hu (x + h • EuclideanSpace.single p (1 : ℝ)) a b‖ := by
            refine (norm_add_le _ _).trans (le_of_eq ?_); rw [norm_mul, norm_mul]
        _ = (1 - s) * ‖Hu y a b - Hu x a b‖ +
            s * ‖Hu (y + h • EuclideanSpace.single p (1 : ℝ)) a b -
              Hu (x + h • EuclideanSpace.single p (1 : ℝ)) a b‖ := by
            rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (sub_nonneg.2 hs.2), abs_of_nonneg hs.1]
        _ ≤ (1 - s) * ((K_Hu : ℝ) * dist x y ^ (α : ℝ)) +
            s * ((K_Hu : ℝ) * dist x y ^ (α : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hs.2))
              (mul_le_mul_of_nonneg_left h2 hs.1)
        _ = (K_Hu : ℝ) * dist x y ^ (α : ℝ) := by ring
    rw [hentry]
    calc ‖∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
            (Hs s x)⁻¹ i a * (Hs s y a b - Hs s x a b) * (Hs s y)⁻¹ b j‖
        ≤ ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
            ‖(Hs s x)⁻¹ i a‖ * ‖Hs s y a b - Hs s x a b‖ * ‖(Hs s y)⁻¹ b j‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_))
          rw [norm_mul, norm_mul]
      _ ≤ ∑ _a : Fin (m + 1), ∑ _b : Fin (m + 1),
            (lam₀⁻¹ * ((K_Hu : ℝ) * dist x y ^ (α : ℝ)) * lam₀⁻¹) := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
          exact mul_le_mul
            (mul_le_mul (hHs_inv_entry_le s hs x hx i a) (hdiff_Hs a b)
              (norm_nonneg _) (by positivity))
            (hHs_inv_entry_le s hs y hy b j) (norm_nonneg _) (by positivity)
      _ = (Ka_mat : ℝ) * dist x y ^ (α : ℝ) := by
          have hKa : (Ka_mat : ℝ) = ((m : ℝ) + 1) ^ 2 * lam₀⁻¹ ^ 2 * (K_Hu : ℝ) := by
            simp only [Ka_mat, nC]; push_cast; rfl
          rw [hKa]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  -- Continuity in `s ∈ Icc 0 1` of `(Hs s ξ)⁻¹` entries.
  have hHs_inv_cont_s (ξ : RealModel m) (hξ : ξ ∈ ball c r₁) (i j : Fin (m + 1)) :
      ContinuousOn (fun s ↦ (Hs s ξ)⁻¹ i j) (Icc (0 : ℝ) 1) := by
    have hHs_c (a b : Fin (m + 1)) : Continuous (fun s : ℝ ↦ Hs s ξ a b) :=
      ((Complex.continuous_ofReal.comp
          (continuous_const.sub continuous_id)).mul continuous_const).add
        ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)
    have hdet_c : Continuous (fun s : ℝ ↦ (Hs s ξ).det) := by
      have hrew : (fun s : ℝ ↦ (Hs s ξ).det) =
          fun s ↦ ∑ σ : Equiv.Perm (Fin (m + 1)),
            (Equiv.Perm.sign σ : ℂ) * ∏ a, Hs s ξ (σ a) a := by
        funext s; rw [Matrix.det_apply]
        exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
      rw [hrew]
      exact continuous_finsetSum _ fun σ _ ↦
        continuous_const.mul (continuous_finsetProd _ fun a _ ↦ hHs_c (σ a) a)
    have hadj_c : Continuous (fun s : ℝ ↦ (Hs s ξ).adjugate i j) := by
      have hrew : (fun s : ℝ ↦ (Hs s ξ).adjugate i j) =
          fun s ↦ ∑ σ : Equiv.Perm (Fin (m + 1)), (Equiv.Perm.sign σ : ℂ) *
            ∏ a, (Hs s ξ).updateRow j (Pi.single i (1 : ℂ)) (σ a) a := by
        funext s; rw [Matrix.adjugate_apply, Matrix.det_apply]
        exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
      rw [hrew]
      refine continuous_finsetSum _ fun σ _ ↦
        continuous_const.mul (continuous_finsetProd _ fun a _ ↦ ?_)
      by_cases haj : σ a = j
      · simpa [haj, Matrix.updateRow_self] using continuous_const
      · simpa [Matrix.updateRow_ne haj] using hHs_c (σ a) a
    refine ((hdet_c.continuousOn.inv₀ fun s hs ↦ (hHs_pos s hs ξ hξ).det_pos.ne').mul
      hadj_c.continuousOn).congr fun s _ ↦ ?_
    simp only [Pi.mul_apply, Pi.inv_apply]
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  have hreal_cont_s (ξ : RealModel m) (hξ : ξ ∈ ball c r₁)
      (i j : Fin (2 * m + 1 + 1)) :
      ContinuousOn (fun s ↦ realifyHerm (Hs s ξ)⁻¹ i j) (Icc (0 : ℝ) 1) := by
    obtain ⟨⟨a, r⟩, rfl⟩ := (pairEquiv m).surjective i
    obtain ⟨⟨b, q⟩, rfl⟩ := (pairEquiv m).surjective j
    simp_rw [realifyHerm_apply_pair]
    fin_cases r <;> fin_cases q
    · exact Complex.continuous_re.comp_continuousOn (hHs_inv_cont_s ξ hξ b a)
    · exact (Complex.continuous_im.comp_continuousOn (hHs_inv_cont_s ξ hξ b a)).neg
    · exact Complex.continuous_im.comp_continuousOn (hHs_inv_cont_s ξ hξ b a)
    · exact Complex.continuous_re.comp_continuousOn (hHs_inv_cont_s ξ hξ b a)
  have hsum_int : ∀ {κ : Type} (s : Finset κ) (f : κ → ℝ → ℝ),
      (∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume 0 1) →
      IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) MeasureTheory.volume 0 1 := fun s f hf ↦ by
    have h := IntervalIntegrable.sum s hf
    rwa [show (∑ i ∈ s, f i) = fun t ↦ ∑ i ∈ s, f i t from
      funext fun t ↦ Finset.sum_apply t s f] at h
  -- Step 4: Define averaged elliptic coefficient matrix `a ξ i j = ∫₀¹ realifyHerm (Hs s ξ)⁻¹ i j`.
  let a : RealModel m → Matrix (Fin (2 * m + 1 + 1)) (Fin (2 * m + 1 + 1)) ℝ :=
    fun ξ i j ↦ ∫ s in (0 : ℝ)..1, realifyHerm (Hs s ξ)⁻¹ i j
  have ha_ell : UniformlyEllipticOn (ball c r₁) a Lam₀⁻¹ lam₀⁻¹ := by
    have hpt (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        UniformlyEllipticOn (ball c r₁) (fun ξ ↦ realifyHerm (Hs s ξ)⁻¹) Lam₀⁻¹ lam₀⁻¹ :=
      uniformlyEllipticOn_realifyHerm (inv_pos.2 hLam₀)
        (inv_anti₀ hlam₀ hlamLam)
        (fun ξ hξ ↦ hHs_inv_herm s hs ξ hξ)
        (fun ξ hξ v ↦ (hHs_inv_quad s hs ξ hξ v).1)
        (fun ξ hξ v ↦ (hHs_inv_quad s hs ξ hξ v).2)
    refine uniformlyEllipticOn_iff.2 ⟨inv_pos.2 hLam₀, inv_anti₀ hlam₀ hlamLam, fun ξ hξ ↦ ?_⟩
    have hint_ij (i j : Fin (2 * m + 1 + 1)) :
        IntervalIntegrable (fun s ↦ realifyHerm (Hs s ξ)⁻¹ i j) MeasureTheory.volume 0 1 := by
      rw [← Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hreal_cont_s
      exact (hreal_cont_s ξ hξ i j).intervalIntegrable
    have hbilin (η ζ : RealModel m) :
        η.ofLp ⬝ᵥ a ξ *ᵥ ζ.ofLp =
          ∫ s in (0 : ℝ)..1, η.ofLp ⬝ᵥ realifyHerm (Hs s ξ)⁻¹ *ᵥ ζ.ofLp := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, a]
      have h1 : ∀ i : Fin (2 * m + 1 + 1),
          ∑ j : Fin (2 * m + 1 + 1),
              η.ofLp i * ((∫ s in (0 : ℝ)..1, realifyHerm (Hs s ξ)⁻¹ i j) * ζ.ofLp j) =
            ∫ s in (0 : ℝ)..1, ∑ j : Fin (2 * m + 1 + 1),
              η.ofLp i * (realifyHerm (Hs s ξ)⁻¹ i j * ζ.ofLp j) := fun i ↦ by
        rw [intervalIntegral.integral_finsetSum fun j _ ↦
          ((hint_ij i j).mul_const (ζ.ofLp j)).const_mul (η.ofLp i)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
      simp_rw [h1]
      rw [← intervalIntegral.integral_finsetSum fun i _ ↦
        hsum_int Finset.univ _ fun j _ ↦ ((hint_ij i j).mul_const (ζ.ofLp j)).const_mul (η.ofLp i)]
    have hint_bilin (η ζ : RealModel m) :
        IntervalIntegrable (fun s ↦ η.ofLp ⬝ᵥ realifyHerm (Hs s ξ)⁻¹ *ᵥ ζ.ofLp)
          MeasureTheory.volume 0 1 := by
      have hrew : (fun s ↦ η.ofLp ⬝ᵥ realifyHerm (Hs s ξ)⁻¹ *ᵥ ζ.ofLp) =
          fun s ↦ ∑ i, ∑ j, η.ofLp i * (realifyHerm (Hs s ξ)⁻¹ i j * ζ.ofLp j) := by
        funext s; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [hrew]
      exact hsum_int Finset.univ _ fun i _ ↦ hsum_int Finset.univ _ fun j _ ↦
        ((hint_ij i j).mul_const (ζ.ofLp j)).const_mul (η.ofLp i)
    refine ⟨fun w ↦ ?_, fun η ζ ↦ ?_⟩
    · rw [Matrix.toQuadraticForm'_apply, hbilin w w]
      have hmono := intervalIntegral.integral_mono_on zero_le_one
        intervalIntegrable_const (hint_bilin w w) fun s hs ↦ by
          simpa only [Matrix.toQuadraticForm'_apply] using
            ((uniformlyEllipticOn_iff.1 (hpt s hs)).2.2 hξ).1 w
      simpa using hmono
    · rw [hbilin η ζ]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := lam₀⁻¹ * ‖η‖ * ‖ζ‖) (a := (0 : ℝ)) (b := 1) fun s hs ↦ by
          rw [Set.uIoc_of_le zero_le_one] at hs
          rw [Real.norm_eq_abs]
          exact ((uniformlyEllipticOn_iff.1 (hpt s ⟨hs.1.le, hs.2⟩)).2.2 hξ).2 η ζ
      simpa [Real.norm_eq_abs] using hbd
  have ha_hol (i j : Fin (2 * m + 1 + 1)) :
      HolderOnWith Ka_mat α (fun ξ ↦ a ξ i j) (ball c r₁) := by
    obtain ⟨⟨α₁, r₀⟩, rfl⟩ := (pairEquiv m).surjective i
    obtain ⟨⟨β₁, q₀⟩, rfl⟩ := (pairEquiv m).surjective j
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    have hint_x : IntervalIntegrable
        (fun s ↦ realifyHerm (Hs s x)⁻¹ (pairEquiv m (α₁, r₀)) (pairEquiv m (β₁, q₀)))
        MeasureTheory.volume 0 1 := by
      rw [← Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hreal_cont_s
      exact (hreal_cont_s x hx _ _).intervalIntegrable
    have hint_y : IntervalIntegrable
        (fun s ↦ realifyHerm (Hs s y)⁻¹ (pairEquiv m (α₁, r₀)) (pairEquiv m (β₁, q₀)))
        MeasureTheory.volume 0 1 := by
      rw [← Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hreal_cont_s
      exact (hreal_cont_s y hy _ _).intervalIntegrable
    rw [Real.dist_eq]
    dsimp only [a]
    rw [← intervalIntegral.integral_sub hint_x hint_y]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s ↦ realifyHerm (Hs s x)⁻¹ (pairEquiv m (α₁, r₀)) (pairEquiv m (β₁, q₀)) -
        realifyHerm (Hs s y)⁻¹ (pairEquiv m (α₁, r₀)) (pairEquiv m (β₁, q₀)))
      (C := (Ka_mat : ℝ) * dist x y ^ (α : ℝ)) (a := (0 : ℝ)) (b := 1) fun s hs ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hs
        have hhd := (hHs_inv_hol s ⟨hs.1.le, hs.2⟩ β₁ α₁).dist_le hx hy
        rw [dist_eq_norm] at hhd
        rw [Real.norm_eq_abs, realifyHerm_apply_pair, realifyHerm_apply_pair]
        fin_cases r₀ <;> fin_cases q₀
        · exact (Complex.abs_re_le_norm ((Hs s x)⁻¹ β₁ α₁ - (Hs s y)⁻¹ β₁ α₁)).trans hhd
        · have : -((Hs s x)⁻¹ β₁ α₁).im - -((Hs s y)⁻¹ β₁ α₁).im =
              -(((Hs s x)⁻¹ β₁ α₁ - (Hs s y)⁻¹ β₁ α₁).im) := by simp; ring
          rw [this, abs_neg]
          exact (Complex.abs_im_le_norm _).trans hhd
        · exact (Complex.abs_im_le_norm ((Hs s x)⁻¹ β₁ α₁ - (Hs s y)⁻¹ β₁ α₁)).trans hhd
        · exact (Complex.abs_re_le_norm ((Hs s x)⁻¹ β₁ α₁ - (Hs s y)⁻¹ β₁ α₁)).trans hhd
    simpa [Real.norm_eq_abs] using hbd
  -- Step 5: PDE identity for `diffQuot u p h` on `ball c r₁` and uniform Hölder bound on RHS.
  let dHσ : RealModel m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    fun ξ a b ↦ (h : ℂ)⁻¹ * (Hσ (ξ + h • EuclideanSpace.single p (1 : ℝ)) a b - Hσ ξ a b)
  let rhs : RealModel m → ℝ := fun ξ ↦
    2 * (diffQuot (fun η ↦ Real.log (Hσ η).det.re + u η + g η) p h ξ -
      ∫ s in (0 : ℝ)..1, (((Hs s ξ)⁻¹ * dHσ ξ).trace).re)
  have hpde (ξ : RealModel m) (hξ : ξ ∈ ball c r₁) :
      ∑ i : Fin (2 * m + 1 + 1), ∑ j : Fin (2 * m + 1 + 1),
        a ξ i j • fderiv ℝ (fderiv ℝ (diffQuot u p h)) ξ
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) = rhs ξ := by
    have h0 := hHu_pos ξ (ball_subset_ball hr₁R.le hξ)
    have h1 := hHu_pos _ (closedBall_subset_ball hr₂R (hsh_sub ξ hξ))
    have hftc := real_log_det_re_sub_eq_integral_trace_inv_mul_sub h0 h1
    have hdiv := congrArg (h⁻¹ * ·) hftc
    have hlhs : h⁻¹ * (Real.log (Hu (ξ + h • EuclideanSpace.single p (1 : ℝ))).det.re -
        Real.log (Hu ξ).det.re) =
        diffQuot (fun η ↦ Real.log (Hσ η).det.re + u η + g η) p h ξ := by
      rw [hMA _ (closedBall_subset_ball hr₂R (hsh_sub ξ hξ)),
        hMA ξ (ball_subset_ball hr₁R.le hξ), diffQuot_apply]
    rw [hlhs, ← intervalIntegral.integral_const_mul] at hdiv
    have hfd_dq : fderiv ℝ (fderiv ℝ (diffQuot u p h)) ξ =
        h⁻¹ • (fderiv ℝ (fderiv ℝ u) (ξ + h • EuclideanSpace.single p (1 : ℝ)) -
          fderiv ℝ (fderiv ℝ u) ξ) := by
      have hev1 : fderiv ℝ (diffQuot u p h) =ᶠ[𝓝 ξ]
          fun η ↦
            h⁻¹ • (fderiv ℝ u (η + h • EuclideanSpace.single p (1 : ℝ)) - fderiv ℝ u η) := by
        filter_upwards [isOpen_ball.mem_nhds hξ] with η hη
        have hd1 : DifferentiableAt ℝ u (η + h • EuclideanSpace.single p (1 : ℝ)) :=
          (hu2.differentiableOn (by norm_num)).differentiableAt
            (isOpen_ball.mem_nhds (closedBall_subset_ball hr₂R (hsh_sub η hη)))
        have hd2 : DifferentiableAt ℝ u η :=
          (hu2.differentiableOn (by norm_num)).differentiableAt
            (isOpen_ball.mem_nhds (ball_subset_ball hr₁R.le hη))
        have hds :
            DifferentiableAt ℝ (fun ζ ↦ u (ζ + h • EuclideanSpace.single p (1 : ℝ))) η :=
          hd1.comp η ((differentiableAt_id).add_const _)
        have hdq_fn : diffQuot u p h =
            h⁻¹ • fun ζ ↦ u (ζ + h • EuclideanSpace.single p (1 : ℝ)) - u ζ := by
          funext ζ; exact diffQuot_apply u p h ζ
        have hsh : fderiv ℝ (fun ζ ↦ u (ζ + h • EuclideanSpace.single p (1 : ℝ))) η =
            fderiv ℝ u (η + h • EuclideanSpace.single p (1 : ℝ)) := by
          simpa only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using
            (hd1.hasFDerivAt.comp η ((hasFDerivAt_id η).add_const _)).fderiv
        rw [hdq_fn, fderiv_const_smul (hds.fun_sub hd2), fderiv_fun_sub hds hd2, hsh]
      rw [hev1.fderiv_eq]
      have hD1 : ContDiffOn ℝ 1 (fderiv ℝ u) (ball c R) :=
        hu2.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)
      have hd1 : DifferentiableAt ℝ (fderiv ℝ u) (ξ + h • EuclideanSpace.single p (1 : ℝ)) :=
        (hD1.differentiableOn one_ne_zero).differentiableAt
          (isOpen_ball.mem_nhds (closedBall_subset_ball hr₂R (hsh_sub ξ hξ)))
      have hd2 : DifferentiableAt ℝ (fderiv ℝ u) ξ :=
        (hD1.differentiableOn one_ne_zero).differentiableAt
          (isOpen_ball.mem_nhds (ball_subset_ball hr₁R.le hξ))
      have hds : DifferentiableAt ℝ
          (fun η ↦ fderiv ℝ u (η + h • EuclideanSpace.single p (1 : ℝ))) ξ :=
        hd1.comp ξ ((differentiableAt_id).add_const _)
      have hsh : fderiv ℝ (fun η ↦ fderiv ℝ u (η + h • EuclideanSpace.single p (1 : ℝ))) ξ =
          fderiv ℝ (fderiv ℝ u) (ξ + h • EuclideanSpace.single p (1 : ℝ)) := by
        simpa only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using
          (hd1.hasFDerivAt.comp ξ ((hasFDerivAt_id ξ).add_const _)).fderiv
      change fderiv ℝ
        (h⁻¹ • fun η ↦ fderiv ℝ u (η + h • EuclideanSpace.single p (1 : ℝ)) - fderiv ℝ u η) ξ = _
      rw [fderiv_const_smul (hds.fun_sub hd2), fderiv_fun_sub hds hd2, hsh]
    have hsplit_mat : ((h⁻¹ : ℝ) : ℂ) • (Hu (ξ + h • EuclideanSpace.single p (1 : ℝ)) - Hu ξ) =
        dHσ ξ + complexHessianOfBilin (fderiv ℝ (fderiv ℝ (diffQuot u p h)) ξ) := by
      rw [hfd_dq, complexHessianOfBilin_smul, complexHessianOfBilin_sub]
      ext a b
      change ((h⁻¹ : ℝ) : ℂ) * (Hu (ξ + h • EuclideanSpace.single p (1 : ℝ)) a b - Hu ξ a b) =
        dHσ ξ a b + ((h⁻¹ : ℝ) : ℂ) *
          (complexHessianOfBilin
              (fderiv ℝ (fderiv ℝ u) (ξ + h • EuclideanSpace.single p (1 : ℝ))) a b -
            complexHessianOfBilin (fderiv ℝ (fderiv ℝ u) ξ) a b)
      simp only [Hu, dHσ, Matrix.add_apply]
      push_cast; ring
    have hint1 : IntervalIntegrable
        (fun s ↦ (((Hs s ξ)⁻¹ * dHσ ξ).trace).re) MeasureTheory.volume 0 1 := by
      have hrew : (fun s ↦ (((Hs s ξ)⁻¹ * dHσ ξ).trace).re) =
          fun s ↦ ∑ a, ∑ b, ((Hs s ξ)⁻¹ a b * dHσ ξ b a).re := by
        funext s; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      rw [hrew]
      refine hsum_int Finset.univ _ fun a _ ↦ hsum_int Finset.univ _ fun b _ ↦ ?_
      have hc : ContinuousOn (fun s ↦ ((Hs s ξ)⁻¹ a b * dHσ ξ b a).re) (uIcc (0 : ℝ) 1) := by
        rw [uIcc_of_le zero_le_one]
        exact Complex.continuous_re.comp_continuousOn
          ((hHs_inv_cont_s ξ hξ a b).mul continuousOn_const)
      exact hc.intervalIntegrable
    have hint_ij (i j : Fin (2 * m + 1 + 1)) :
        IntervalIntegrable (fun s ↦ realifyHerm (Hs s ξ)⁻¹ i j) MeasureTheory.volume 0 1 := by
      rw [← Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hreal_cont_s
      exact (hreal_cont_s ξ hξ i j).intervalIntegrable
    have hint2 : IntervalIntegrable
        (fun s ↦ (((Hs s ξ)⁻¹ *
          complexHessianOfBilin (fderiv ℝ (fderiv ℝ (diffQuot u p h)) ξ)).trace).re)
        MeasureTheory.volume 0 1 := by
      simp_rw [trace_mul_complexHessianOfBilin_re]
      refine IntervalIntegrable.const_mul ?_ _
      exact hsum_int Finset.univ _ fun i _ ↦ hsum_int Finset.univ _ fun j _ ↦
        (hint_ij i j).mul_const _
    have hint_eq : ∀ s : ℝ,
        h⁻¹ * ((((Hs s ξ)⁻¹ * (Hu (ξ + h • EuclideanSpace.single p (1 : ℝ)) - Hu ξ)).trace).re) =
          (((Hs s ξ)⁻¹ * dHσ ξ).trace).re +
            (((Hs s ξ)⁻¹ *
              complexHessianOfBilin (fderiv ℝ (fderiv ℝ (diffQuot u p h)) ξ)).trace).re := by
      intro s
      rw [← Complex.re_ofReal_mul, ← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add,
        ← hsplit_mat, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have hdiv' : diffQuot (fun η ↦ Real.log (Hσ η).det.re + u η + g η) p h ξ =
        ∫ s in (0 : ℝ)..1,
          ((((Hs s ξ)⁻¹ * dHσ ξ).trace).re +
            (((Hs s ξ)⁻¹ *
              complexHessianOfBilin (fderiv ℝ (fderiv ℝ (diffQuot u p h)) ξ)).trace).re) := by
      refine hdiv.trans (intervalIntegral.integral_congr fun s _ ↦ hint_eq s)
    rw [intervalIntegral.integral_add hint1 hint2] at hdiv'
    have hterm2 :
        (∫ s in (0 : ℝ)..1,
          (((Hs s ξ)⁻¹ *
            complexHessianOfBilin (fderiv ℝ (fderiv ℝ (diffQuot u p h)) ξ)).trace).re) =
        2⁻¹ * ∑ i : Fin (2 * m + 1 + 1), ∑ j : Fin (2 * m + 1 + 1),
          a ξ i j • fderiv ℝ (fderiv ℝ (diffQuot u p h)) ξ
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
      simp_rw [trace_mul_complexHessianOfBilin_re]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum fun i _ ↦
          hsum_int Finset.univ _ fun j _ ↦ (hint_ij i j).mul_const _]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hint_ij i j).mul_const _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_mul_const, smul_eq_mul]
    rw [hterm2] at hdiv'
    dsimp only [rhs]
    linarith
  have hrhs_hol : HolderOnWith K_tot α rhs (ball c r₁) := by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    have hint_tr (ξ : RealModel m) (hξ : ξ ∈ ball c r₁) :
        IntervalIntegrable (fun s ↦ (((Hs s ξ)⁻¹ * dHσ ξ).trace).re)
          MeasureTheory.volume 0 1 := by
      have hrew : (fun s ↦ (((Hs s ξ)⁻¹ * dHσ ξ).trace).re) =
          fun s ↦ ∑ i, ∑ j, ((Hs s ξ)⁻¹ i j * dHσ ξ j i).re := by
        funext s; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      rw [hrew]
      refine hsum_int Finset.univ _ fun i _ ↦ hsum_int Finset.univ _ fun j _ ↦ ?_
      have hc : ContinuousOn (fun s ↦ ((Hs s ξ)⁻¹ i j * dHσ ξ j i).re) (uIcc (0 : ℝ) 1) := by
        rw [uIcc_of_le zero_le_one]
        exact Complex.continuous_re.comp_continuousOn
          ((hHs_inv_cont_s ξ hξ i j).mul continuousOn_const)
      exact hc.intervalIntegrable
    have htr_hol :
        |(∫ s in (0 : ℝ)..1, (((Hs s x)⁻¹ * dHσ x).trace).re) -
          (∫ s in (0 : ℝ)..1, (((Hs s y)⁻¹ * dHσ y).trace).re)| ≤
          ((lam_inv * K_Hσ_sum + Ka_mat * M_Hσ_sum : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
      rw [← intervalIntegral.integral_sub (hint_tr x hx) (hint_tr y hy)]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun s ↦ (((Hs s x)⁻¹ * dHσ x).trace).re - (((Hs s y)⁻¹ * dHσ y).trace).re)
        (C := ((lam_inv * K_Hσ_sum + Ka_mat * M_Hσ_sum : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ))
        (a := (0 : ℝ)) (b := 1) fun s hs ↦ by
          rw [Set.uIoc_of_le zero_le_one] at hs
          have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
          rw [Real.norm_eq_abs, ← Complex.sub_re]
          refine (Complex.abs_re_le_norm _).trans ?_
          have hsub : ((Hs s x)⁻¹ * dHσ x).trace - ((Hs s y)⁻¹ * dHσ y).trace =
              ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                ((Hs s x)⁻¹ i j * (dHσ x j i - dHσ y j i) +
                  ((Hs s x)⁻¹ i j - (Hs s y)⁻¹ i j) * dHσ y j i) := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hsub]
          calc ‖∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                  ((Hs s x)⁻¹ i j * (dHσ x j i - dHσ y j i) +
                    ((Hs s x)⁻¹ i j - (Hs s y)⁻¹ i j) * dHσ y j i)‖
              ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                  (‖(Hs s x)⁻¹ i j‖ * ‖dHσ x j i - dHσ y j i‖ +
                    ‖(Hs s x)⁻¹ i j - (Hs s y)⁻¹ i j‖ * ‖dHσ y j i‖) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
                refine (norm_add_le _ _).trans (le_of_eq ?_)
                rw [norm_mul, norm_mul]
            _ ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                  (lam₀⁻¹ * ((KHσ_dq j i : ℝ) * dist x y ^ (α : ℝ)) +
                    ((Ka_mat : ℝ) * dist x y ^ (α : ℝ)) * MHσ j i) := by
                refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ add_le_add ?_ ?_
                · exact mul_le_mul (hHs_inv_entry_le s hs' x hx i j)
                    (by simpa [dist_eq_norm] using (hHσ_dq_all j i p h hh_ne hh).2.dist_le hx hy)
                    (norm_nonneg _) (by positivity)
                · exact mul_le_mul
                    (by simpa [dist_eq_norm] using (hHs_inv_hol s hs' i j).dist_le hx hy)
                    ((hHσ_dq_all j i p h hh_ne hh).1 y hy) (norm_nonneg _) (by positivity)
            _ = ((lam_inv * K_Hσ_sum + Ka_mat * M_Hσ_sum : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
                have hcomm1 : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (KHσ_dq j i : ℝ) =
                    (K_Hσ_sum : ℝ) := by
                  rw [Finset.sum_comm]; simp [K_Hσ_sum]
                have hcomm2 : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), MHσ j i =
                    (M_Hσ_sum : ℝ) := by
                  rw [Finset.sum_comm]; rfl
                simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
                rw [hcomm1, hcomm2]
                have hlam_inv : (lam_inv : ℝ) = lam₀⁻¹ := rfl
                push_cast
                rw [hlam_inv]
                ring
      simpa [Real.norm_eq_abs] using hbd
    have h1 := (h_rhs_dq p h hh_ne hh).2.dist_le hx hy
    rw [Real.dist_eq] at h1 ⊢
    have hsplit : rhs x - rhs y =
        2 * ((diffQuot (fun η ↦ Real.log (Hσ η).det.re + u η + g η) p h x -
              diffQuot (fun η ↦ Real.log (Hσ η).det.re + u η + g η) p h y) -
            ((∫ s in (0 : ℝ)..1, (((Hs s x)⁻¹ * dHσ x).trace).re) -
             (∫ s in (0 : ℝ)..1, (((Hs s y)⁻¹ * dHσ y).trace).re))) := by
      dsimp only [rhs]; ring
    rw [hsplit, abs_mul, abs_of_pos two_pos]
    have htri := abs_sub
      (diffQuot (fun η ↦ Real.log (Hσ η).det.re + u η + g η) p h x -
        diffQuot (fun η ↦ Real.log (Hσ η).det.re + u η + g η) p h y)
      ((∫ s in (0 : ℝ)..1, (((Hs s x)⁻¹ * dHσ x).trace).re) -
        (∫ s in (0 : ℝ)..1, (((Hs s y)⁻¹ * dHσ y).trace).re))
    have hK : (K_tot : ℝ) =
        2 * ((K_rhs : ℝ) + ((lam_inv * K_Hσ_sum + Ka_mat * M_Hσ_sum : ℝ≥0) : ℝ)) := by
      simp [K_tot]
    rw [hK]
    linarith
  exact ⟨a, ha_ell, ha_hol, HolderOnWith.of_dist_le fun x hx y hy ↦ by
    rw [hpde x hx, hpde y hy]; exact hrhs_hol.dist_le hx hy⟩

/-- **All-orders Complex Monge–Ampère bootstrap on a Euclidean ball**: any `C^{2,α}` solution of
`log det(H_σ + i∂∂̄ u) = log det(H_σ) + u + g` with smooth `H_σ > 0` and smooth `g` satisfies
`HasCkHolderOn α c R (k + 3) u` for all `k : ℕ`, hence is `C^∞` on `ball c R`. -/
theorem mongeAmpere_hasCkHolderOn_all {m : ℕ} {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {c : RealModel m} {R : ℝ} (hR : 0 < R)
    {Hσ : RealModel m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    {g u : RealModel m → ℝ}
    (hHσ_cd : ∀ i j, ContDiffOn ℝ ∞ (fun ξ ↦ Hσ ξ i j) (ball c R))
    (hHσ_pos : ∀ ξ ∈ ball c R, (Hσ ξ).PosDef)
    (hg_cd : ContDiffOn ℝ ∞ g (ball c R))
    (hu : HasCkHolderOn α c R 2 u)
    (hHu_pos : ∀ ξ ∈ ball c R,
      (Hσ ξ + complexHessianOfBilin (fderiv ℝ (fderiv ℝ u) ξ)).PosDef)
    (hMA : ∀ ξ ∈ ball c R,
      Real.log (Hσ ξ + complexHessianOfBilin (fderiv ℝ (fderiv ℝ u) ξ)).det.re =
        Real.log (Hσ ξ).det.re + u ξ + g ξ) :
    ∀ k : ℕ, HasCkHolderOn α c R (k + 3) u := by
  let Hu : RealModel m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    fun ξ ↦ Hσ ξ + complexHessianOfBilin (fderiv ℝ (fderiv ℝ u) ξ)
  have hlogHσ_cd : ContDiffOn ℝ ∞ (fun ξ ↦ Real.log (Hσ ξ).det.re) (ball c R) := by
    have hdet_cd : ContDiffOn ℝ ∞ (fun ξ ↦ (Hσ ξ).det) (ball c R) := by
      have hrew : (fun ξ ↦ (Hσ ξ).det) =
          fun ξ ↦ ∑ σ : Equiv.Perm (Fin (m + 1)),
            (Equiv.Perm.sign σ : ℂ) * ∏ i, Hσ ξ (σ i) i := by
        funext ξ; rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
      rw [hrew]
      refine ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul ?_
      have hprod : ∀ (s : Finset (Fin (m + 1))),
          ContDiffOn ℝ ∞ (fun ξ ↦ ∏ i ∈ s, Hσ ξ (σ i) i) (ball c R) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using contDiffOn_const
        | @insert a s ha ih =>
          have hstep : (fun ξ ↦ ∏ i ∈ insert a s, Hσ ξ (σ i) i) =
              fun ξ ↦ Hσ ξ (σ a) a * ∏ i ∈ s, Hσ ξ (σ i) i :=
            funext fun ξ ↦ Finset.prod_insert ha
          rw [hstep]
          exact (hHσ_cd (σ a) a).mul ih
      exact hprod Finset.univ
    have hre_cd : ContDiffOn ℝ ∞ (fun ξ ↦ (Hσ ξ).det.re) (ball c R) :=
      Complex.reCLM.contDiff.comp_contDiffOn hdet_cd
    intro ξ hξ
    exact (Real.contDiffAt_log.mpr
      (posDef_det_re_pos_and_im_zero (hHσ_pos ξ hξ)).1.ne').comp_contDiffWithinAt
      ξ (hre_cd ξ hξ)
  have hu3 : HasCkHolderOn α c R 3 u :=
    mongeAmpere_hasCkHolderOn_three hα0 hα1 hR hHσ_cd hHσ_pos hg_cd hu hHu_pos hMA
  have hu3_cd : ContDiffOn ℝ 3 u (ball c R) := hasCkHolderOn_contDiffOn hα0 hu3
  have ha_ell : ∀ r : ℝ, 0 < r → r < R →
      ∃ lam Lam : ℝ, UniformlyEllipticOn (ball c r) (fun ξ ↦ realifyHerm (Hu ξ)⁻¹) lam Lam := by
    intro r hr hrR
    have hHu_cont (i j : Fin (m + 1)) : ContinuousOn (fun ξ ↦ Hu ξ i j) (closedBall c r) := by
      have h2 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ u)) (ball c R) :=
        (hu3_cd.fderiv_of_isOpen isOpen_ball (m := 2) (by norm_num)).fderiv_of_isOpen
          isOpen_ball (m := 1) (by norm_num)
      have hcomp_c : ContinuousOn (fun ξ ↦ complexHessianOfBilin (fderiv ℝ (fderiv ℝ u) ξ) i j)
          (ball c R) := by
        have hev (p q : Fin (2 * m + 1 + 1)) :
            ContinuousOn
              (fun ξ ↦ fderiv ℝ (fderiv ℝ u) ξ
                (EuclideanSpace.single p (1 : ℝ)) (EuclideanSpace.single q (1 : ℝ)))
              (ball c R) :=
          ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single q (1 : ℝ))).continuous.comp
            (ContinuousLinearMap.apply ℝ _
              (EuclideanSpace.single p (1 : ℝ))).continuous).comp_continuousOn
              h2.continuousOn
        have hre_c : ContinuousOn
            (fun ξ ↦ (complexHessianOfBilin (fderiv ℝ (fderiv ℝ u) ξ) i j).re) (ball c R) := by
          simp_rw [complexHessianOfBilin_re]
          exact continuousOn_const.mul ((hev _ _).add (hev _ _))
        have him_c : ContinuousOn
            (fun ξ ↦ (complexHessianOfBilin (fderiv ℝ (fderiv ℝ u) ξ) i j).im) (ball c R) := by
          simp_rw [complexHessianOfBilin_im]
          exact continuousOn_const.mul ((hev _ _).sub (hev _ _))
        have hrew : (fun ξ ↦ complexHessianOfBilin (fderiv ℝ (fderiv ℝ u) ξ) i j) =
            fun ξ ↦ ((complexHessianOfBilin (fderiv ℝ (fderiv ℝ u) ξ) i j).re : ℂ) +
              ((complexHessianOfBilin (fderiv ℝ (fderiv ℝ u) ξ) i j).im : ℂ) * Complex.I :=
          funext fun ξ ↦ (Complex.re_add_im _).symm
        rw [hrew]
        exact (Complex.continuous_ofReal.comp_continuousOn hre_c).add
          ((Complex.continuous_ofReal.comp_continuousOn him_c).mul continuousOn_const)
      exact ((hHσ_cd i j).continuousOn.add hcomp_c).mono (closedBall_subset_ball hrR)
    obtain ⟨lam₀, Lam₀, hlam₀, hlamLam, hquad⟩ :=
      exists_uniform_quad_bounds_of_continuousOn_posDef (isCompact_closedBall c r)
        ⟨c, mem_closedBall_self hr.le⟩ hHu_cont fun ξ hξ ↦ hHu_pos ξ (closedBall_subset_ball hrR hξ)
    have hLam₀ : 0 < Lam₀ := hlam₀.trans_le hlamLam
    refine ⟨Lam₀⁻¹, lam₀⁻¹, uniformlyEllipticOn_realifyHerm (inv_pos.2 hLam₀)
      (inv_anti₀ hlam₀ hlamLam) (fun ξ hξ ↦ (hHu_pos ξ (ball_subset_ball hrR.le hξ)).inv.1)
      (fun ξ hξ v ↦ (herm_inv_quad_bounds (hHu_pos ξ (ball_subset_ball hrR.le hξ)).1 hlam₀
        (hquad ξ (ball_subset_closedBall hξ)) v).1)
      (fun ξ hξ v ↦ (herm_inv_quad_bounds (hHu_pos ξ (ball_subset_ball hrR.le hξ)).1 hlam₀
        (hquad ξ (ball_subset_closedBall hξ)) v).2)⟩
  -- Differentiate the Monge–Ampère equation in direction `q` once to get the linear elliptic PDE
  -- for `coordPartial q u`.
  have hpde_q (q : Fin (2 * m + 1 + 1)) (ξ : RealModel m) (hξ : ξ ∈ ball c R) :
      ∑ i : Fin (2 * m + 1 + 1), ∑ j : Fin (2 * m + 1 + 1),
        realifyHerm (Hu ξ)⁻¹ i j *
          fderiv ℝ (fderiv ℝ (coordPartial q u)) ξ
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
        2 * (coordPartial q (fun η ↦ Real.log (Hσ η).det.re) ξ + coordPartial q u ξ +
          coordPartial q g ξ -
          (((Hu ξ)⁻¹ * Matrix.of fun a b ↦
            fderiv ℝ (fun η ↦ Hσ η a b) ξ (EuclideanSpace.single q (1 : ℝ))).trace).re) := by
    let dHσ_q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      Matrix.of fun a b ↦ fderiv ℝ (fun η ↦ Hσ η a b) ξ (EuclideanSpace.single q (1 : ℝ))
    let γ : ℝ → RealModel m := fun t ↦ ξ + t • EuclideanSpace.single q (1 : ℝ)
    have hγ_d : HasDerivAt γ (EuclideanSpace.single q (1 : ℝ)) 0 := by
      simpa [γ] using
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single q (1 : ℝ))).const_add ξ
    have hγ0 : γ 0 = ξ := by simp [γ]
    have hγ_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ ball c R := by
      have hcont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
      exact hcont.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact isOpen_ball.mem_nhds hξ)
    have hball_nhds := isOpen_ball.mem_nhds hξ
    have hu2_cd : ContDiffOn ℝ 2 u (ball c R) := hu3_cd.of_le (by norm_num)
    have hu3_part := (hasCkHolderOn_succ_iff.1 hu3).2
    -- Symmetry of third derivatives of `u`: `∂_q (D² u(e_i, e_j)) = D² (∂_q u)(e_i, e_j)`.
    have hD2_deriv (i j : Fin (2 * m + 1 + 1)) :
        HasDerivAt
          (fun t ↦ fderiv ℝ (fderiv ℝ u) (γ t)
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))
          (fderiv ℝ (fderiv ℝ (coordPartial q u)) ξ
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) 0 := by
      have hcd_ij : ContDiffAt ℝ 1 (coordPartial i (coordPartial j u)) ξ :=
        ((hasCkHolderOn_contDiffOn hα0 (hu3_part j)).fderiv_of_isOpen isOpen_ball (m := 1)
          (by norm_num)).contDiffAt hball_nhds |> fun h ↦
            (ContinuousLinearMap.apply ℝ ℝ
              (EuclideanSpace.single i (1 : ℝ))).contDiff.contDiffAt.comp ξ h
      have hev_ij :
          (fun η ↦ fderiv ℝ (fderiv ℝ u) η
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) =ᶠ[𝓝 ξ]
          coordPartial i (coordPartial j u) := by
        filter_upwards [hball_nhds] with η hη
        have h2 := hu2_cd.contDiffAt (isOpen_ball.mem_nhds hη)
        have hfd := (h2.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j (1 : ℝ))).fderiv
        rw [coordPartial_apply,
          show coordPartial j u = fun y ↦ fderiv ℝ u y (EuclideanSpace.single j (1 : ℝ)) from
            funext (coordPartial_apply j u),
          hfd, flip_apply]
      have hfd_ij : HasFDerivAt
          (fun η ↦ fderiv ℝ (fderiv ℝ u) η
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))
          (fderiv ℝ (coordPartial i (coordPartial j u)) ξ) (γ 0) := by
        rw [hγ0]
        exact ((hcd_ij.differentiableAt one_ne_zero).hasFDerivAt).congr_of_eventuallyEq hev_ij
      have hcomp := hfd_ij.comp_hasDerivAt (0 : ℝ) hγ_d
      have hcomm : coordPartial q (coordPartial i (coordPartial j u)) ξ =
          fderiv ℝ (fderiv ℝ (coordPartial q u)) ξ
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
        have hcd_dj : ContDiffAt ℝ 2 (coordPartial j u) ξ :=
          (hasCkHolderOn_contDiffOn hα0 (hu3_part j)).contDiffAt hball_nhds
        have hcd_dq : ContDiffAt ℝ 2 (coordPartial q u) ξ :=
          (hasCkHolderOn_contDiffOn hα0 (hu3_part q)).contDiffAt hball_nhds
        have hjq_eq : coordPartial j (coordPartial q u) =ᶠ[𝓝 ξ]
            coordPartial q (coordPartial j u) := by
          filter_upwards [hball_nhds] with η hη
          have h2 := hu2_cd.contDiffAt (isOpen_ball.mem_nhds hη)
          have h1 := (h2.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single q (1 : ℝ))).fderiv
          have h2' := (h2.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j (1 : ℝ))).fderiv
          rw [coordPartial_apply, coordPartial_apply,
            show coordPartial q u = fun y ↦ fderiv ℝ u y (EuclideanSpace.single q (1 : ℝ)) from
              funext (coordPartial_apply q u),
            show coordPartial j u = fun y ↦ fderiv ℝ u y (EuclideanSpace.single j (1 : ℝ)) from
              funext (coordPartial_apply j u),
            h1, h2', flip_apply, flip_apply]
          exact (h2.isSymmSndFDerivAt (by norm_num)).eq
            (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single q (1 : ℝ))
        have h1 : fderiv ℝ (fderiv ℝ (coordPartial q u)) ξ
              (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
            coordPartial i (coordPartial j (coordPartial q u)) ξ := by
          have hfd :=
            (hcd_dq.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j (1 : ℝ))).fderiv
          rw [coordPartial_apply,
            show coordPartial j (coordPartial q u) =
              fun y ↦ fderiv ℝ (coordPartial q u) y (EuclideanSpace.single j (1 : ℝ)) from
              funext (coordPartial_apply j (coordPartial q u)),
            hfd, flip_apply]
        have h2 : coordPartial i (coordPartial j (coordPartial q u)) ξ =
            coordPartial i (coordPartial q (coordPartial j u)) ξ := by
          simp only [coordPartial_apply, hjq_eq.fderiv_eq]
        have h3 : coordPartial i (coordPartial q (coordPartial j u)) ξ =
            coordPartial q (coordPartial i (coordPartial j u)) ξ := by
          have hfd1 :=
            (hcd_dj.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single q (1 : ℝ))).fderiv
          have hfd2 :=
            (hcd_dj.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single i (1 : ℝ))).fderiv
          rw [coordPartial_apply, coordPartial_apply,
            show coordPartial q (coordPartial j u) =
              fun y ↦ fderiv ℝ (coordPartial j u) y (EuclideanSpace.single q (1 : ℝ)) from
              funext (coordPartial_apply q (coordPartial j u)),
            show coordPartial i (coordPartial j u) =
              fun y ↦ fderiv ℝ (coordPartial j u) y (EuclideanSpace.single i (1 : ℝ)) from
              funext (coordPartial_apply i (coordPartial j u)),
            hfd1, hfd2, flip_apply, flip_apply]
          exact (hcd_dj.isSymmSndFDerivAt (by norm_num)).eq
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single q (1 : ℝ))
        exact (h1.trans (h2.trans h3)).symm
      rw [← hcomm, coordPartial_apply]
      exact hcomp
    have hHu_deriv (a b : Fin (m + 1)) :
        HasDerivAt (fun t ↦ Hu (γ t) a b)
          (dHσ_q a b + complexHessianOfBilin (fderiv ℝ (fderiv ℝ (coordPartial q u)) ξ) a b) 0 := by
      have h1 : HasDerivAt (fun t ↦ Hσ (γ t) a b) (dHσ_q a b) 0 := by
        have hd : HasFDerivAt (fun η ↦ Hσ η a b) (fderiv ℝ (fun η ↦ Hσ η a b) ξ) (γ 0) := by
          rw [hγ0]
          exact (((hHσ_cd a b).differentiableOn (by simp)).differentiableAt hball_nhds).hasFDerivAt
        simpa only [Function.comp_def, dHσ_q, Matrix.of_apply] using hd.comp_hasDerivAt (0 : ℝ) hγ_d
      have h00 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (((hD2_deriv (pairEquiv m (a, 0)) (pairEquiv m (b, 0))).fun_add
          (hD2_deriv (pairEquiv m (a, 1)) (pairEquiv m (b, 1)))).const_mul (2⁻¹ : ℝ))
      have h01 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (((hD2_deriv (pairEquiv m (a, 0)) (pairEquiv m (b, 1))).fun_sub
          (hD2_deriv (pairEquiv m (a, 1)) (pairEquiv m (b, 0)))).const_mul (2⁻¹ : ℝ))).const_mul
          Complex.I
      have h2 := h00.fun_add h01
      have h2' : HasDerivAt (fun t ↦ complexHessianOfBilin (fderiv ℝ (fderiv ℝ u) (γ t)) a b)
          (complexHessianOfBilin (fderiv ℝ (fderiv ℝ (coordPartial q u)) ξ) a b) 0 := by
        have hfn : (fun t ↦ complexHessianOfBilin (fderiv ℝ (fderiv ℝ u) (γ t)) a b) =
            fun t ↦ ((2⁻¹ * (fderiv ℝ (fderiv ℝ u) (γ t)
                (EuclideanSpace.single (pairEquiv m (a, 0)) (1 : ℝ))
                (EuclideanSpace.single (pairEquiv m (b, 0)) (1 : ℝ)) +
              fderiv ℝ (fderiv ℝ u) (γ t)
                (EuclideanSpace.single (pairEquiv m (a, 1)) (1 : ℝ))
                (EuclideanSpace.single (pairEquiv m (b, 1)) (1 : ℝ))) : ℝ) : ℂ) +
              Complex.I * ((2⁻¹ * (fderiv ℝ (fderiv ℝ u) (γ t)
                  (EuclideanSpace.single (pairEquiv m (a, 0)) (1 : ℝ))
                  (EuclideanSpace.single (pairEquiv m (b, 1)) (1 : ℝ)) -
                fderiv ℝ (fderiv ℝ u) (γ t)
                  (EuclideanSpace.single (pairEquiv m (a, 1)) (1 : ℝ))
                  (EuclideanSpace.single (pairEquiv m (b, 0)) (1 : ℝ))) : ℝ) : ℂ) := by
          funext t
          apply Complex.ext <;> simp [complexHessianOfBilin_re, complexHessianOfBilin_im]
        have hval : complexHessianOfBilin (fderiv ℝ (fderiv ℝ (coordPartial q u)) ξ) a b =
            ((2⁻¹ * (fderiv ℝ (fderiv ℝ (coordPartial q u)) ξ
                (EuclideanSpace.single (pairEquiv m (a, 0)) (1 : ℝ))
                (EuclideanSpace.single (pairEquiv m (b, 0)) (1 : ℝ)) +
              fderiv ℝ (fderiv ℝ (coordPartial q u)) ξ
                (EuclideanSpace.single (pairEquiv m (a, 1)) (1 : ℝ))
                (EuclideanSpace.single (pairEquiv m (b, 1)) (1 : ℝ))) : ℝ) : ℂ) +
              Complex.I * ((2⁻¹ * (fderiv ℝ (fderiv ℝ (coordPartial q u)) ξ
                  (EuclideanSpace.single (pairEquiv m (a, 0)) (1 : ℝ))
                  (EuclideanSpace.single (pairEquiv m (b, 1)) (1 : ℝ)) -
                fderiv ℝ (fderiv ℝ (coordPartial q u)) ξ
                  (EuclideanSpace.single (pairEquiv m (a, 1)) (1 : ℝ))
                  (EuclideanSpace.single (pairEquiv m (b, 0)) (1 : ℝ))) : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [complexHessianOfBilin_re, complexHessianOfBilin_im]
        rw [hfn, hval]
        simpa only [Function.comp_def, Complex.ofRealCLM_apply] using h2
      simpa only [Hu, Matrix.add_apply] using h1.fun_add h2'
    have hL := hasDerivAt_real_log_det_re
      (M' := dHσ_q + complexHessianOfBilin (fderiv ℝ (fderiv ℝ (coordPartial q u)) ξ))
      hHu_deriv (by rw [hγ0]; exact (hHu_pos ξ hξ).1)
      (by rw [hγ0]; exact (posDef_det_re_pos_and_im_zero (hHu_pos ξ hξ)).1)
    have hR_d : HasDerivAt (fun t ↦ Real.log (Hσ (γ t)).det.re + u (γ t) + g (γ t))
        (coordPartial q (fun η ↦ Real.log (Hσ η).det.re) ξ + coordPartial q u ξ +
          coordPartial q g ξ) 0 := by
      have hd1 : HasFDerivAt (fun η ↦ Real.log (Hσ η).det.re)
          (fderiv ℝ (fun η ↦ Real.log (Hσ η).det.re) ξ) (γ 0) := by
        rw [hγ0]
        exact ((hlogHσ_cd.differentiableOn (by simp)).differentiableAt hball_nhds).hasFDerivAt
      have hd2 : HasFDerivAt u (fderiv ℝ u ξ) (γ 0) := by
        rw [hγ0]
        exact ((hu2_cd.differentiableOn (by norm_num)).differentiableAt hball_nhds).hasFDerivAt
      have hd3 : HasFDerivAt g (fderiv ℝ g ξ) (γ 0) := by
        rw [hγ0]
        exact ((hg_cd.differentiableOn (by simp)).differentiableAt hball_nhds).hasFDerivAt
      simpa only [Function.comp_def, coordPartial_apply] using
        ((hd1.comp_hasDerivAt (0 : ℝ) hγ_d).fun_add (hd2.comp_hasDerivAt (0 : ℝ) hγ_d)).fun_add
          (hd3.comp_hasDerivAt (0 : ℝ) hγ_d)
    have hev_eq : (fun t ↦ Real.log (Hu (γ t)).det.re) =ᶠ[𝓝 (0 : ℝ)]
        fun t ↦ Real.log (Hσ (γ t)).det.re + u (γ t) + g (γ t) :=
      hγ_nhds.mono fun t ht ↦ hMA (γ t) ht
    have huniq := (hL.congr_of_eventuallyEq hev_eq.symm).unique hR_d
    rw [hγ0, Matrix.mul_add, Matrix.trace_add, Complex.add_re,
      trace_mul_complexHessianOfBilin_re] at huniq
    dsimp only [dHσ_q] at huniq
    linarith
  -- Induction on `k : ℕ`.
  intro k
  induction k with
  | zero => exact hu3
  | succ k ih =>
    obtain ⟨ih_cd1, ih_part⟩ := hasCkHolderOn_succ_iff.1 ih
    refine hasCkHolderOn_succ_iff.2 ⟨ih_cd1, fun q ↦ ?_⟩
    -- Regularity of `Hu` entries at order `k + 1` from `ih : HasCkHolderOn α c R (k + 3) u`.
    have hHu_reg (a b : Fin (m + 1)) :
        HasCkHolderOn α c R (k + 1) (fun ξ ↦ (Hu ξ a b).re) ∧
        HasCkHolderOn α c R (k + 1) (fun ξ ↦ (Hu ξ a b).im) := by
      have hD2_reg (i j : Fin (2 * m + 1 + 1)) :
          HasCkHolderOn α c R (k + 1)
            (fun ξ ↦ fderiv ℝ (fderiv ℝ u) ξ
              (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) := by
        have hij := (hasCkHolderOn_succ_iff.1 (ih_part j)).2 i
        refine hasCkHolderOn_congr (fun ξ hξ ↦ ?_) hij
        have h2 := (hu3_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt
          (isOpen_ball.mem_nhds hξ)
        have hfd := (h2.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j (1 : ℝ))).fderiv
        rw [coordPartial_apply,
          show coordPartial j u = fun y ↦ fderiv ℝ u y (EuclideanSpace.single j (1 : ℝ)) from
            funext (coordPartial_apply j u),
          hfd, flip_apply]
      have hσ_re := hasCkHolderOn_of_contDiffOn_infty hα1.le
        (show ContDiffOn ℝ ∞ (fun ξ ↦ (Hσ ξ a b).re) (ball c R) from
          Complex.reCLM.contDiff.comp_contDiffOn (hHσ_cd a b)) (k + 1)
      have hσ_im := hasCkHolderOn_of_contDiffOn_infty hα1.le
        (show ContDiffOn ℝ ∞ (fun ξ ↦ (Hσ ξ a b).im) (ball c R) from
          Complex.imCLM.contDiff.comp_contDiffOn (hHσ_cd a b)) (k + 1)
      refine ⟨hasCkHolderOn_congr (fun ξ _ ↦ by
            simp only [Hu, Matrix.add_apply, Complex.add_re, complexHessianOfBilin_re])
          (hasCkHolderOn_add hσ_re (hasCkHolderOn_smul (2⁻¹ : ℝ)
            (hasCkHolderOn_add
              (hD2_reg (pairEquiv m (a, 0)) (pairEquiv m (b, 0)))
              (hD2_reg (pairEquiv m (a, 1)) (pairEquiv m (b, 1)))))),
        hasCkHolderOn_congr (fun ξ _ ↦ by
            simp only [Hu, Matrix.add_apply, Complex.add_im, complexHessianOfBilin_im])
          (hasCkHolderOn_add hσ_im (hasCkHolderOn_smul (2⁻¹ : ℝ)
            (hasCkHolderOn_sub
              (hD2_reg (pairEquiv m (a, 0)) (pairEquiv m (b, 1)))
              (hD2_reg (pairEquiv m (a, 1)) (pairEquiv m (b, 0))))))⟩
    have hHu_inv_reg := hasCkHolderOn_matrix_inv_re_im hα0 hα1.le hHu_reg hHu_pos
    have ha_reg (i j : Fin (2 * m + 1 + 1)) :
        HasCkHolderOn α c R (k + 1) (fun ξ ↦ realifyHerm (Hu ξ)⁻¹ i j) := by
      obtain ⟨⟨a, r₀⟩, rfl⟩ := (pairEquiv m).surjective i
      obtain ⟨⟨b, q₀⟩, rfl⟩ := (pairEquiv m).surjective j
      simp_rw [realifyHerm_apply_pair]
      fin_cases r₀ <;> fin_cases q₀
      · exact (hHu_inv_reg b a).1
      · exact hasCkHolderOn_neg (hHu_inv_reg b a).2
      · exact (hHu_inv_reg b a).2
      · exact (hHu_inv_reg b a).1
    have hdHσ_reg (a b : Fin (m + 1)) :
        HasCkHolderOn α c R (k + 1)
          (fun ξ ↦ (fderiv ℝ (fun η ↦ Hσ η a b) ξ (EuclideanSpace.single q (1 : ℝ))).re) ∧
        HasCkHolderOn α c R (k + 1)
          (fun ξ ↦ (fderiv ℝ (fun η ↦ Hσ η a b) ξ (EuclideanSpace.single q (1 : ℝ))).im) := by
      have hcd_q :
          ContDiffOn ℝ ∞ (fun ξ ↦ fderiv ℝ (fun η ↦ Hσ η a b) ξ (EuclideanSpace.single q (1 : ℝ)))
            (ball c R) :=
        (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single q (1 : ℝ))).contDiff.comp_contDiffOn
          ((hHσ_cd a b).fderiv_of_isOpen isOpen_ball (m := ∞) (by simp))
      exact ⟨hasCkHolderOn_of_contDiffOn_infty hα1.le
          (show ContDiffOn ℝ ∞
              (fun ξ ↦ (fderiv ℝ (fun η ↦ Hσ η a b) ξ (EuclideanSpace.single q (1 : ℝ))).re)
              (ball c R) from Complex.reCLM.contDiff.comp_contDiffOn hcd_q) (k + 1),
        hasCkHolderOn_of_contDiffOn_infty hα1.le
          (show ContDiffOn ℝ ∞
              (fun ξ ↦ (fderiv ℝ (fun η ↦ Hσ η a b) ξ (EuclideanSpace.single q (1 : ℝ))).im)
              (ball c R) from Complex.imCLM.contDiff.comp_contDiffOn hcd_q) (k + 1)⟩
    have htr_reg : HasCkHolderOn α c R (k + 1)
        (fun ξ ↦ (((Hu ξ)⁻¹ * Matrix.of fun a b ↦
          fderiv ℝ (fun η ↦ Hσ η a b) ξ (EuclideanSpace.single q (1 : ℝ))).trace).re) := by
      have h1 : HasCkHolderOn α c R (k + 1) (fun ξ ↦
          ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
            (((Hu ξ)⁻¹ a b).re *
                (fderiv ℝ (fun η ↦ Hσ η b a) ξ (EuclideanSpace.single q (1 : ℝ))).re -
              ((Hu ξ)⁻¹ a b).im *
                (fderiv ℝ (fun η ↦ Hσ η b a) ξ (EuclideanSpace.single q (1 : ℝ))).im)) :=
        hasCkHolderOn_sum hα1.le Finset.univ fun a _ ↦
          hasCkHolderOn_sum hα1.le Finset.univ fun b _ ↦
            hasCkHolderOn_sub
              (hasCkHolderOn_mul hα0 hα1.le (hHu_inv_reg a b).1 (hdHσ_reg b a).1)
              (hasCkHolderOn_mul hα0 hα1.le (hHu_inv_reg a b).2 (hdHσ_reg b a).2)
      refine hasCkHolderOn_congr (fun ξ _ ↦ ?_) h1
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
        Complex.re_sum, Complex.mul_re]
    have hlogHσ_q : HasCkHolderOn α c R (k + 1) (coordPartial q (fun η ↦ Real.log (Hσ η).det.re)) :=
      hasCkHolderOn_of_contDiffOn_infty hα1.le
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single q (1 : ℝ))).contDiff.comp_contDiffOn
          (hlogHσ_cd.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp))) (k + 1)
    have hg_q : HasCkHolderOn α c R (k + 1) (coordPartial q g) :=
      hasCkHolderOn_of_contDiffOn_infty hα1.le
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single q (1 : ℝ))).contDiff.comp_contDiffOn
          (hg_cd.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp))) (k + 1)
    have hF_reg : HasCkHolderOn α c R (k + 1) (fun ξ ↦
        2 * (coordPartial q (fun η ↦ Real.log (Hσ η).det.re) ξ + coordPartial q u ξ +
          coordPartial q g ξ -
          (((Hu ξ)⁻¹ * Matrix.of fun a b ↦
            fderiv ℝ (fun η ↦ Hσ η a b) ξ (EuclideanSpace.single q (1 : ℝ))).trace).re)) :=
      hasCkHolderOn_smul 2
        (hasCkHolderOn_sub
          (hasCkHolderOn_add (hasCkHolderOn_add hlogHσ_q (hasCkHolderOn_mono hα1.le (ih_part q)))
            hg_q)
          htr_reg)
    exact linear_elliptic_bootstrap hα0 hα1 hR k ha_ell ha_reg hF_reg (ih_part q) (hpde_q q)

/-- **Global `C^{2,α} → C^∞` bootstrap for complex Monge–Ampère**: if `u : ManifoldC2Holder 𝒜 α`
(`0 < α < 1`) satisfies `perturbedChartHerm 𝒜 σ u k ξ > 0` and the chart Monge–Ampère equation
`log det(H_σ + i∂∂̄ u) - log det(H_σ) = u + t f` on every `3/4`-radius ball, then `u` is globally
`C^∞` on `M`, `τ = σ.perturbedForm φ` is Kähler, and `log(mongeAmpereRatio hσ hτ) = φ + t f`. -/
theorem contMDiff_infty_of_mongeAmpere_chartC2Holder {m : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
    {b : Basis (Fin (m + 1)) ℂ E} (𝒜 : FiniteHolomorphicAtlas b M)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (t : ℝ) (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (u : ManifoldC2Holder 𝒜 α)
    (hpos : ∀ k : Fin 𝒜.N, ∀ ξ ∈ ball (𝒜.center k) (3 * 𝒜.rad k / 4),
      (perturbedChartHerm 𝒜 σ u k ξ).PosDef)
    (hMA : ∀ k : Fin 𝒜.N, ∀ ξ ∈ ball (𝒜.center k) (3 * 𝒜.rad k / 4),
      Real.log (perturbedChartHerm 𝒜 σ u k ξ).det.re -
        Real.log (chartHerm b σ (𝒜.pt k) ((realCoordEquiv b).symm ξ)).det.re =
        u (𝒜.chartInv k ξ) + t * f (𝒜.chartInv k ξ)) :
    ∃ φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ x, φ x = u x) ∧
      ∃ hτ : (σ.perturbedForm φ).IsKahlerForm E,
        ∀ x, Real.log (mongeAmpereRatio hσ hτ x) = φ x + t * f x := by
  let L := realCoordEquiv b
  have hchart_smooth (k : Fin 𝒜.N) :
      ContDiffOn ℝ ∞ (fun ξ ↦ u (𝒜.chartInv k ξ)) (ball (𝒜.center k) (3 * 𝒜.rad k / 4)) := by
    let Rk : ℝ := 3 * 𝒜.rad k / 4
    have hRk_pos : 0 < Rk := by dsimp only [Rk]; linarith [𝒜.rad_pos k]
    obtain ⟨C, hC⟩ := exists_chart_transition_bounds 𝒜 k hα1.le
    obtain ⟨hcd2, -, -, -, -, -, hhol2⟩ := hC u
    have hu_ck2 : HasCkHolderOn α (𝒜.center k) Rk 2 (fun ξ ↦ u (𝒜.chartInv k ξ)) :=
      hasCkHolderOn_two_of_holderOnWith_iteratedFDeriv_two hcd2 fun r _ hrR ↦
        ⟨C * ‖u‖₊, hhol2.mono (closedBall_subset_ball hrR)⟩
    have hHσ_cd (i j : Fin (m + 1)) :
        ContDiffOn ℝ ∞ (fun ξ ↦ chartHerm b σ (𝒜.pt k) (L.symm ξ) i j)
          (ball (𝒜.center k) Rk) :=
      (contDiffOn_chartHerm_entry b σ (𝒜.pt k) i j).comp L.symm.contDiff.contDiffOn
        fun ξ hξ ↦ 𝒜.symm_mem_target k
          (closedBall_subset_closedBall (by dsimp only [Rk]; linarith [𝒜.rad_pos k])
            (ball_subset_closedBall hξ))
    have hHσ_pos (ξ : RealModel m) (hξ : ξ ∈ ball (𝒜.center k) Rk) :
        (chartHerm b σ (𝒜.pt k) (L.symm ξ)).PosDef :=
      chartHerm_posDef b hσ (𝒜.pt k) (𝒜.symm_mem_target k
        (closedBall_subset_closedBall (by dsimp only [Rk]; linarith [𝒜.rad_pos k])
          (ball_subset_closedBall hξ)))
    have htf_cd : ContDiffOn ℝ ∞ (fun ξ ↦ t * f (𝒜.chartInv k ξ)) (ball (𝒜.center k) Rk) :=
      contDiffOn_const.mul (contMDiffOn_iff_contDiffOn.1
        (f.contMDiff.comp_contMDiffOn ((𝒜.contMDiffOn_chartInv k).mono
          (closedBall_subset_closedBall (by dsimp only [Rk]; linarith [𝒜.rad_pos k]) |>.trans'
            ball_subset_closedBall))))
    have hall := mongeAmpere_hasCkHolderOn_all hα0 hα1 hRk_pos hHσ_cd hHσ_pos htf_cd hu_ck2
      (fun ξ hξ ↦ by simpa only [perturbedChartHerm_def] using hpos k ξ hξ)
      fun ξ hξ ↦ by
        have h := hMA k ξ hξ
        rw [perturbedChartHerm_def] at h
        linarith
    rw [contDiffOn_infty]
    intro n
    exact (hasCkHolderOn_contDiffOn hα0 (hall n)).of_le (by exact_mod_cast Nat.le_add_right n 3)
  have hu_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u : M → ℝ) := by
    intro x
    obtain ⟨k, hk⟩ := 𝒜.cover_quarter x
    have hx_src : x ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source :=
      𝒜.mem_source_of_mem_chartPreimage k hk
    have hx_S : 𝒜.chartMap k x ∈ ball (𝒜.center k) (3 * 𝒜.rad k / 4) :=
      ball_subset_ball (by linarith [𝒜.rad_pos k]) (𝒜.chartMap_mem_ball_of_mem_chartPreimage k hk)
    have h1 : ContMDiffAt 𝓘(ℝ, RealModel m) 𝓘(ℝ) ∞ (fun ξ ↦ u (𝒜.chartInv k ξ))
        (𝒜.chartMap k x) :=
      ((hchart_smooth k).contDiffAt (isOpen_ball.mem_nhds hx_S)).contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, RealModel m) ∞ (𝒜.chartMap k) x :=
      (𝒜.contMDiffOn_chartMap k).contMDiffAt
        ((isOpen_extChartAt_source (𝒜.pt k)).mem_nhds hx_src)
    have hev : (u : M → ℝ) =ᶠ[𝓝 x] fun y ↦ u (𝒜.chartInv k (𝒜.chartMap k y)) := by
      filter_upwards [(isOpen_extChartAt_source (𝒜.pt k)).mem_nhds hx_src] with y hy
      rw [𝒜.chartInv_chartMap k hy]
    exact (h1.comp x h2).congr_of_eventuallyEq hev
  let φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨u, hu_smooth⟩
  have hτ : (σ.perturbedForm φ).IsKahlerForm E :=
    isKahler_perturbedForm_of_chartPosDef 𝒜 hσ fun k ξ hξ ↦
      hpos k ξ (ball_subset_ball (by linarith [𝒜.rad_pos k]) hξ)
  refine ⟨φ, fun _ ↦ rfl, hτ, fun x ↦ ?_⟩
  obtain ⟨k, hk⟩ := 𝒜.cover_quarter x
  have hx_src : x ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source :=
    𝒜.mem_source_of_mem_chartPreimage k hk
  let ξ := 𝒜.chartMap k x
  have hξ_q : ξ ∈ ball (𝒜.center k) (𝒜.rad k / 4) :=
    𝒜.chartMap_mem_ball_of_mem_chartPreimage k hk
  have hξ_S : ξ ∈ ball (𝒜.center k) (3 * 𝒜.rad k / 4) :=
    ball_subset_ball (by linarith [𝒜.rad_pos k]) hξ_q
  have hξ_r : ξ ∈ ball (𝒜.center k) (𝒜.rad k) :=
    ball_subset_ball (by linarith [𝒜.rad_pos k]) hξ_q
  have hx_inv : 𝒜.chartInv k ξ = x := 𝒜.chartInv_chartMap k hx_src
  have hz_tgt : L.symm ξ ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).target :=
    𝒜.symm_mem_target k (ball_subset_closedBall hξ_r)
  have hratio : mongeAmpereRatio hσ hτ x =
      (perturbedChartHerm 𝒜 σ u k ξ).det.re /
        (chartHerm b σ (𝒜.pt k) (L.symm ξ)).det.re := by
    have h1 := mongeAmpereRatio_inChart b hσ hτ (𝒜.pt k) hz_tgt
    rw [← 𝒜.chartInv_def k ξ, hx_inv,
      ← perturbedChartHerm_eq_chartHerm_perturbedForm 𝒜 σ φ k hξ_r] at h1
    have hHσ_pos := posDef_det_re_pos_and_im_zero (chartHerm_posDef b hσ (𝒜.pt k) hz_tgt)
    have hHτ_pos := posDef_det_re_pos_and_im_zero (hpos k ξ hξ_S)
    have hσ_eq : (chartHerm b σ (𝒜.pt k) (L.symm ξ)).det =
        ((chartHerm b σ (𝒜.pt k) (L.symm ξ)).det.re : ℂ) :=
      Complex.ext rfl (by simp [hHσ_pos.2])
    have hτ_eq : (perturbedChartHerm 𝒜 σ u k ξ).det =
        ((perturbedChartHerm 𝒜 σ u k ξ).det.re : ℂ) :=
      Complex.ext rfl (by simp [hHτ_pos.2])
    have hφ_eq : perturbedChartHerm 𝒜 σ φ k ξ = perturbedChartHerm 𝒜 σ u k ξ := rfl
    rw [h1, hφ_eq]
    have hdet : ((chartHerm b σ (𝒜.pt k) (L.symm ξ))⁻¹ * perturbedChartHerm 𝒜 σ u k ξ).det =
        (((perturbedChartHerm 𝒜 σ u k ξ).det.re /
          (chartHerm b σ (𝒜.pt k) (L.symm ξ)).det.re : ℝ) : ℂ) := by
      conv_lhs => rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hσ_eq, hτ_eq]
      push_cast; ring
    rw [hdet, Complex.ofReal_re]
  have hHσ_pos := posDef_det_re_pos_and_im_zero (chartHerm_posDef b hσ (𝒜.pt k) hz_tgt)
  have hHτ_pos := posDef_det_re_pos_and_im_zero (hpos k ξ hξ_S)
  rw [hratio, Real.log_div hHτ_pos.1.ne' hHσ_pos.1.ne']
  simpa only [hx_inv, φ, ContMDiffMap.coeFn_mk] using hMA k ξ hξ_S

end MongeAmpereBootstrap

end TauCeti.SmoothTwoForm.IsKahler
