/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.AubinYauHolder
import PaperLib.Geometry.ComplexGeometricAnalysis.AubinYauLaplacian
import PaperLib.Geometry.ComplexGeometricAnalysis.AubinYauOscillation
import PaperLib.Geometry.ComplexGeometricAnalysis.HermitianFrame
import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerSchauder

/-!
# Uniform `C^{2,α}` A Priori Estimate for Complex Monge–Ampère

This file assembles the Aubin–Yau Laplacian estimate (`AubinYauLaplacian`), the Krylov–Safonov
and Evans–Krylov oscillation estimates (`AubinYauOscillation`), the Hermitian rank-one frame
decomposition (`HermitianFrame`), the directional subsolution inequality (`AubinYauHolder`), and
global chart Schauder estimates (`KahlerSchauder`) into the complete uniform `C^{2,α}` a priori
bound for smooth solutions of the continuity-method complex Monge–Ampère equation
`log (mongeAmpereRatio hσ hτ x) = φ x + t * f x` (`t ∈ [0, 1]`, `τ = σ.perturbedForm φ`).

## Main results

- `TauCeti.SmoothTwoForm.IsKahler.exists_uniform_C2Holder_bound_of_mongeAmpere`:
  uniform `ManifoldC2Holder 𝒜 α` bound `‖ManifoldC2Holder.ofSmooth φ‖ ≤ C` for some `α ∈ (0, 1)`
  and `C ≥ 0` independent of `t ∈ [0, 1]` and the smooth solution `φ`.
-/

public section
noncomputable section

open Filter Manifold Metric Module Set TauCeti TauCeti.PDE Topology
open scoped ComplexOrder ContDiff Matrix NNReal TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm.IsKahler

section HolderHelpers

/-- Any `C¹` map on `ball c R` is `α`-Hölder on `closedBall c r` whenever `0 ≤ r < R` and
`α ≤ 1`. -/
private lemma exists_holderOnWith_of_contDiffOn_ball {m : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : RealModel m} {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) {α : ℝ≥0} (hα1 : α ≤ 1)
    {g : RealModel m → F} (hg : ContDiffOn ℝ 1 g (ball c R)) :
    ∃ K : ℝ≥0, HolderOnWith K α g (closedBall c r) := by
  have hsub : closedBall c r ⊆ ball c R := closedBall_subset_ball hrR
  have hcont_fd : ContinuousOn (fun ξ ↦ ‖fderiv ℝ g ξ‖) (closedBall c r) := by
    refine ((hg.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn le_rfl).mono
      hsub).norm.congr fun ξ hξ ↦ ?_
    dsimp only; rw [fderivWithin_of_isOpen isOpen_ball (hsub hξ)]
  obtain ⟨Mfd, hMfd⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn hcont_fd
  let M : ℝ≥0 := max Mfd.toNNReal 1
  let D : ℝ≥0 := ⟨2 * R, by linarith⟩
  refine ⟨M * D ^ (1 - (α : ℝ)), HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  have hlip : dist (g x) (g y) ≤ (M : ℝ) * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    refine (convex_closedBall c r).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (hg.differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds (hsub hz)))
      (fun z hz ↦ ?_) hy hx
    have h1 := hMfd z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans ((Real.le_coe_toNNReal Mfd).trans (by exact_mod_cast le_max_left _ _))
  have hdD : dist x y ≤ D := by
    have d1 : dist x c ≤ r := mem_closedBall.1 hx
    have d2 : dist y c ≤ r := mem_closedBall.1 hy
    have htri := dist_triangle_right x y c
    change dist x y ≤ 2 * R; linarith
  by_cases h0 : dist x y = 0
  · rw [h0] at hlip ⊢; rw [mul_zero] at hlip
    exact hlip.trans (by positivity)
  · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
    have h1a : 0 ≤ 1 - (α : ℝ) := sub_nonneg.2 (by exact_mod_cast hα1)
    calc dist (g x) (g y)
        ≤ (M : ℝ) * (dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) := by
          rwa [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
      _ ≤ (M : ℝ) * ((D : ℝ) ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) := by gcongr
      _ = ((M * D ^ (1 - (α : ℝ)) : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by push_cast; ring

end HolderHelpers

section UniformC2Holder

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {b : Basis (Fin (m + 1)) ℂ E}

/-- **Uniform `C^{2,α}` a priori estimate for complex Monge–Ampère**: on a compact nonempty
complex manifold `M` with Kähler form `σ` and finite holomorphic atlas `𝒜`, there exist
`α ∈ (0, 1)` and `C ≥ 0` independent of `t ∈ [0, 1]` and the smooth solution `φ` of
`log (mongeAmpereRatio hσ hτ x) = φ x + t * f x` (`τ = σ.perturbedForm φ`) such that
`‖ManifoldC2Holder.ofSmooth φ‖ ≤ C`. -/
theorem exists_uniform_C2Holder_bound_of_mongeAmpere
    [T2Space M] [CompactSpace M] [Nonempty M]
    (𝒜 : FiniteHolomorphicAtlas b M)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ∃ (α : ℝ≥0) (_ : 0 < α) (hα1 : α < 1) (C : ℝ), 0 ≤ C ∧
      ∀ (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
        ∀ (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E),
          τ = σ.perturbedForm φ →
          (∀ x : M, Real.log (mongeAmpereRatio hσ hτ x) = φ x + t * f x) →
          ‖ManifoldC2Holder.ofSmooth (𝒜 := 𝒜) (α := α) φ hα1.le‖ ≤ C := by
  let n : ℕ := m + 1
  let L := realCoordEquiv b
  -- Step 1: Aubin–Yau `C⁰`, Laplacian `C²`, metric equivalence, and uniform ellipticity.
  obtain ⟨M₀, C_Δ, lam₀, Lam₀, lam_e, Lam_e, hM₀_nn, hC_Δ_nn, hlam₀_pos, hlam₀_le, hlam_e_pos,
    hlam_e_le, hAU⟩ := exists_uniform_chartHerm_bounds_of_mongeAmpere 𝒜 hσ f
  have hLam₀_pos : 0 < Lam₀ := hlam₀_pos.trans_le hlam₀_le
  -- Uniform ellipticity of `chartInvRealCoeff 𝒜 σ k` on `ball (𝒜.center k) (7 * 𝒜.rad k / 8)`.
  have hσ_ell_78 : ∀ k : Fin 𝒜.N,
      UniformlyEllipticOn (ball (𝒜.center k) (7 * 𝒜.rad k / 8))
        (chartInvRealCoeff 𝒜 σ k) lam_e Lam_e := by
    have h0 := hAU 0 ⟨le_rfl, zero_le_one⟩ (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) hσ
      (SmoothTwoForm.perturbedForm_zero σ).symm fun x ↦ by
        rw [mongeAmpereRatio_self]
        change Real.log 1 = 0 + 0 * f x
        simp
    exact h0.2.2.2
  -- Step 2: Positive uniform gap radius `R_min ≤ 𝒜.rad k / 16`.
  have hN_ne : (Finset.univ : Finset (Fin 𝒜.N)).Nonempty := by
    obtain ⟨x₀_M⟩ := ‹Nonempty M›
    obtain ⟨k₀, -⟩ := 𝒜.cover_quarter x₀_M
    exact ⟨k₀, Finset.mem_univ k₀⟩
  let R_min : ℝ := (Finset.univ.inf' hN_ne fun k ↦ 𝒜.rad k) / 16
  have hR_min_pos : 0 < R_min :=
    div_pos ((Finset.lt_inf'_iff _).2 fun k _ ↦ 𝒜.rad_pos k) (by norm_num)
  have hR_min_le (k : Fin 𝒜.N) : R_min ≤ 𝒜.rad k / 16 :=
    div_le_div_of_nonneg_right (Finset.inf'_le (fun j ↦ 𝒜.rad j) (Finset.mem_univ k)) (by norm_num)
  -- Step 3: Krylov–Safonov interior `C^{0,α₀}` Hölder constants for `φ ∘ 𝒜.chartInv k`.
  obtain ⟨α₀, K₀, hα₀_pos, hα₀_lt1, hKS⟩ :=
    exists_krylovSafonov_holderOnWith (ι := Fin (2 * m + 1 + 1))
      hlam_e_pos hlam_e_le hR_min_pos hM₀_nn hC_Δ_nn
  -- Step 4: Fixed `α₀`-Hölder constants for `log det H_σ` and `f ∘ chartInv` on `13/16` balls.
  have hlogσ_cd (k : Fin 𝒜.N) :
      ContDiffOn ℝ 1 (fun ξ ↦ Real.log (chartHerm b σ (𝒜.pt k) (L.symm ξ)).det.re)
        (ball (𝒜.center k) (𝒜.rad k)) := by
    have hball_tgt : ∀ ξ ∈ ball (𝒜.center k) (𝒜.rad k),
        L.symm ξ ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).target :=
      fun ξ hξ ↦ 𝒜.symm_mem_target k (ball_subset_closedBall hξ)
    have hdet : ContDiffOn ℝ ∞ (fun w ↦ (chartHerm b σ (𝒜.pt k) w).det)
        (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).target := by
      have heq : (fun w ↦ (chartHerm b σ (𝒜.pt k) w).det) =
          fun w ↦ ∑ π : Equiv.Perm (Fin n),
            (Equiv.Perm.sign π : ℂ) * ∏ a : Fin n, chartHerm b σ (𝒜.pt k) w (π a) a := by
        ext w; rw [Matrix.det_apply]
        exact Finset.sum_congr rfl fun π _ ↦ by
          simp only [Units.smul_def, zsmul_eq_mul]; rfl
      rw [heq]
      exact ContDiffOn.sum fun π _ ↦ contDiffOn_const.mul
        (contDiffOn_prod fun a _ ↦ contDiffOn_chartHerm_entry b σ (𝒜.pt k) (π a) a)
    have hre : ContDiffOn ℝ ∞ (fun w ↦ (chartHerm b σ (𝒜.pt k) w).det.re)
        (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).target := Complex.reCLM.contDiff.comp_contDiffOn hdet
    have hpos : ∀ w ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).target,
        (chartHerm b σ (𝒜.pt k) w).det.re ≠ 0 :=
      fun w hw ↦ (Complex.pos_iff.1 (chartHerm_posDef b hσ (𝒜.pt k) hw).det_pos).1.ne'
    exact (((hre.log hpos).comp L.symm.contDiff.contDiffOn hball_tgt)).of_le (by simp)
  have hlogσ_hol_ex (k : Fin 𝒜.N) :
      ∃ K : ℝ≥0, HolderOnWith K α₀
        (fun ξ ↦ Real.log (chartHerm b σ (𝒜.pt k) (L.symm ξ)).det.re)
        (closedBall (𝒜.center k) (13 * 𝒜.rad k / 16)) :=
    exists_holderOnWith_of_contDiffOn_ball (by linarith [𝒜.rad_pos k])
      (by linarith [𝒜.rad_pos k]) hα₀_lt1.le (hlogσ_cd k)
  choose Klog_k hKlog_k using hlogσ_hol_ex
  let K_log : ℝ≥0 := ∑ k : Fin 𝒜.N, Klog_k k
  have hKlog (k : Fin 𝒜.N) :
      HolderOnWith K_log α₀ (fun ξ ↦ Real.log (chartHerm b σ (𝒜.pt k) (L.symm ξ)).det.re)
        (closedBall (𝒜.center k) (13 * 𝒜.rad k / 16)) :=
    (hKlog_k k).mono_const (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ k))
  have hf_hol_ex (k : Fin 𝒜.N) :
      ∃ K : ℝ≥0, HolderOnWith K α₀ (fun ξ ↦ f (𝒜.chartInv k ξ))
        (closedBall (𝒜.center k) (13 * 𝒜.rad k / 16)) := by
    have hf_cd : ContDiffOn ℝ 1 (fun ξ ↦ f (𝒜.chartInv k ξ)) (ball (𝒜.center k) (𝒜.rad k)) :=
      ((contMDiffOn_iff_contDiffOn (n := ∞)).1
        (f.contMDiff.comp_contMDiffOn
          ((𝒜.contMDiffOn_chartInv k).mono ball_subset_closedBall))).of_le (by simp)
    exact exists_holderOnWith_of_contDiffOn_ball (by linarith [𝒜.rad_pos k])
      (by linarith [𝒜.rad_pos k]) hα₀_lt1.le hf_cd
  choose Kf_k hKf_k using hf_hol_ex
  let K_f : ℝ≥0 := ∑ k : Fin 𝒜.N, Kf_k k
  have hKf (k : Fin 𝒜.N) :
      HolderOnWith K_f α₀ (fun ξ ↦ f (𝒜.chartInv k ξ))
        (closedBall (𝒜.center k) (13 * 𝒜.rad k / 16)) :=
    (hKf_k k).mono_const (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ k))
  let C_g : ℝ := (K_log : ℝ) + (K₀ : ℝ) + (K_f : ℝ)
  have hCg_nn : 0 ≤ C_g := by positivity
  -- Step 5: Hermitian frame decomposition of `(H_τ)⁻¹` and directional subsolution constant.
  have hinv_pos : 0 < Lam₀⁻¹ := inv_pos.2 hLam₀_pos
  have hinv_le : Lam₀⁻¹ ≤ lam₀⁻¹ := inv_anti₀ hlam₀_pos hlam₀_le
  obtain ⟨N₀, e, c_star, C_star, hc_pos, hc_le, he_norm, hpol, hdecomp⟩ :=
    exists_finite_pos_herm_decomp (m := m) hinv_pos hinv_le
  have hf_d2_ex (k : Fin 𝒜.N) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ ∈ ball (𝒜.center k) (7 * 𝒜.rad k / 8),
        ‖fderiv ℝ (fderiv ℝ (fun w ↦ f ((extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm w)))
          (L.symm ξ)‖ ≤ M := by
    let x₀ := 𝒜.pt k
    let S := closedBall (𝒜.center k) (7 * 𝒜.rad k / 8)
    have hS_tgt : ∀ ξ ∈ S, L.symm ξ ∈ (extChartAt 𝓘(ℝ, E) x₀).target := fun ξ hξ ↦
      𝒜.symm_mem_target k (closedBall_subset_closedBall (by linarith [𝒜.rad_pos k]) hξ)
    have hf_cd2 : ContDiffOn ℝ 2 (fun w ↦ f ((extChartAt 𝓘(ℝ, E) x₀).symm w))
        (extChartAt 𝓘(ℝ, E) x₀).target :=
      (contMDiffOn_iff_contDiffOn.1
        (f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))).of_le (by simp)
    have hf_fd1 := hf_cd2.fderiv_of_isOpen (isOpen_extChartAt_target x₀) (m := 1) (by norm_num)
    have hcont_fd : ContinuousOn
        (fun w ↦ ‖fderiv ℝ (fderiv ℝ (fun y ↦ f ((extChartAt 𝓘(ℝ, E) x₀).symm y))) w‖)
        (extChartAt 𝓘(ℝ, E) x₀).target :=
      (hf_fd1.continuousOn_fderivWithin (isOpen_extChartAt_target x₀).uniqueDiffOn
        le_rfl).norm.congr fun w hw ↦ by
        dsimp only; rw [fderivWithin_of_isOpen (isOpen_extChartAt_target x₀) hw]
    obtain ⟨C, hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
      (hcont_fd.comp L.symm.continuous.continuousOn hS_tgt)
    refine ⟨max 0 C, le_max_left _ _, fun ξ hξ ↦ ?_⟩
    have h1 := hC ξ (ball_subset_closedBall hξ)
    dsimp only [Function.comp_apply] at h1
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_right _ _)
  choose Mf_sub_k hMf_sub_nn hMf_sub using hf_d2_ex
  let M_f_sub : ℝ := ∑ k : Fin 𝒜.N, Mf_sub_k k
  have hM_f_sub_nn : 0 ≤ M_f_sub := Finset.sum_nonneg fun k _ ↦ hMf_sub_nn k
  obtain ⟨C_sub, hC_sub_nn, hsub_gen⟩ :=
    PaperLib.Geometry.ComplexGeometricAnalysis.exists_uniform_directional_subsolution_bound
      𝒜 hσ (r := fun k ↦ 7 * 𝒜.rad k / 8)
      (fun k ↦ by linarith [𝒜.rad_pos k]) hM_f_sub_nn hlam₀_pos
  -- Step 6: Evans–Krylov oscillation estimate producing `(α₁, K₁)`.
  obtain ⟨α₁, K₁, hα₁_pos, hα₁_lt1, -, hEK⟩ :=
    exists_evansKrylov_holderOnWith (ι := Fin (2 * m + 1 + 1)) (S := Fin (N₀ + 1))
      hlam_e_pos hlam_e_le hc_pos hc_le hC_sub_nn hCg_nn hLam₀_pos.le hR_min_pos
      hα₀_pos hα₀_lt1.le
  -- Step 7: Smooth `C^0` and `α₁`-Hölder bounds for `(chartHerm b σ)⁻¹` entries on `3/4` balls.
  have hHσ_inv_bds (k : Fin 𝒜.N) :
      ∃ (M_inv : ℝ) (L_inv : ℝ≥0), 0 ≤ M_inv ∧
        (∀ i j : Fin n, ∀ ξ ∈ closedBall (𝒜.center k) (3 * 𝒜.rad k / 4),
          ‖(chartHerm b σ (𝒜.pt k) (L.symm ξ))⁻¹ i j‖ ≤ M_inv) ∧
        (∀ i j : Fin n, HolderOnWith L_inv α₁
          (fun ξ ↦ (chartHerm b σ (𝒜.pt k) (L.symm ξ))⁻¹ i j)
          (closedBall (𝒜.center k) (3 * 𝒜.rad k / 4))) := by
    let x₀ := 𝒜.pt k
    have hball_tgt : ∀ ξ ∈ ball (𝒜.center k) (𝒜.rad k),
        L.symm ξ ∈ (extChartAt 𝓘(ℝ, E) x₀).target :=
      fun ξ hξ ↦ 𝒜.symm_mem_target k (ball_subset_closedBall hξ)
    have hinv_cd (i j : Fin n) :
        ContDiffOn ℝ 1 (fun ξ ↦ (chartHerm b σ x₀ (L.symm ξ))⁻¹ i j)
          (ball (𝒜.center k) (𝒜.rad k)) := by
      have hdet_ne : ∀ w ∈ (extChartAt 𝓘(ℝ, E) x₀).target, (chartHerm b σ x₀ w).det ≠ 0 :=
        fun w hw h0 ↦ by
          have hp := (Complex.pos_iff.1 (chartHerm_posDef b hσ x₀ hw).det_pos).1
          rw [h0, Complex.zero_re] at hp; exact lt_irrefl _ hp
      have hadj : ContDiffOn ℝ ∞ (fun w ↦ (chartHerm b σ x₀ w).adjugate i j)
          (extChartAt 𝓘(ℝ, E) x₀).target := by
        have heq : (fun w ↦ (chartHerm b σ x₀ w).adjugate i j) =
            fun w ↦ ((chartHerm b σ x₀ w).updateRow j (Pi.single i (1 : ℂ))).det := by
          ext w; exact Matrix.adjugate_apply _ i j
        rw [heq]
        have hdet_upd : (fun w ↦ ((chartHerm b σ x₀ w).updateRow j (Pi.single i (1 : ℂ))).det) =
            fun w ↦ ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℂ) *
              ∏ a : Fin n, ((chartHerm b σ x₀ w).updateRow j (Pi.single i (1 : ℂ))) (π a) a := by
          ext w; rw [Matrix.det_apply]
          exact Finset.sum_congr rfl fun π _ ↦ by
            simp only [Units.smul_def, zsmul_eq_mul]; rfl
        rw [hdet_upd]
        refine ContDiffOn.sum fun π _ ↦ contDiffOn_const.mul (contDiffOn_prod fun a _ ↦ ?_)
        by_cases hr : π a = j
        · have hrow : (fun w ↦ ((chartHerm b σ x₀ w).updateRow j (Pi.single i (1 : ℂ))) (π a) a) =
              fun _ ↦ (Pi.single i (1 : ℂ) : Fin n → ℂ) a := by
            ext w; rw [hr, Matrix.updateRow_self]
          rw [hrow]; exact contDiffOn_const
        · have hrow : (fun w ↦ ((chartHerm b σ x₀ w).updateRow j (Pi.single i (1 : ℂ))) (π a) a) =
              fun w ↦ chartHerm b σ x₀ w (π a) a := by
            ext w; rw [Matrix.updateRow_ne hr]
          rw [hrow]; exact contDiffOn_chartHerm_entry b σ x₀ (π a) a
      have hdet_cd : ContDiffOn ℝ ∞ (fun w ↦ (chartHerm b σ x₀ w).det)
          (extChartAt 𝓘(ℝ, E) x₀).target := by
        have heq : (fun w ↦ (chartHerm b σ x₀ w).det) =
            fun w ↦ ∑ π : Equiv.Perm (Fin n),
              (Equiv.Perm.sign π : ℂ) * ∏ a : Fin n, chartHerm b σ x₀ w (π a) a := by
          ext w; rw [Matrix.det_apply]
          exact Finset.sum_congr rfl fun π _ ↦ by
            simp only [Units.smul_def, zsmul_eq_mul]; rfl
        rw [heq]
        exact ContDiffOn.sum fun π _ ↦ contDiffOn_const.mul
          (contDiffOn_prod fun a _ ↦ contDiffOn_chartHerm_entry b σ x₀ (π a) a)
      have hcd_w : ContDiffOn ℝ ∞ (fun w ↦ (chartHerm b σ x₀ w)⁻¹ i j)
          (extChartAt 𝓘(ℝ, E) x₀).target := by
        refine ((hdet_cd.inv hdet_ne).mul hadj).congr fun w _ ↦ ?_
        rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
        congr 1; simp [Ring.inverse_eq_inv']
      exact (hcd_w.comp L.symm.contDiff.contDiffOn hball_tgt).of_le (by simp)
    have hbd_ex (i j : Fin n) :
        ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ closedBall (𝒜.center k) (3 * 𝒜.rad k / 4),
          ‖(chartHerm b σ x₀ (L.symm ξ))⁻¹ i j‖ ≤ C := by
      have hsub : closedBall (𝒜.center k) (3 * 𝒜.rad k / 4) ⊆ ball (𝒜.center k) (𝒜.rad k) :=
        closedBall_subset_ball (by linarith [𝒜.rad_pos k])
      obtain ⟨C, hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
        (((hinv_cd i j).continuousOn.mono hsub).norm)
      refine ⟨max 0 C, le_max_left _ _, fun ξ hξ ↦ ?_⟩
      have h1 := hC ξ hξ
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_right _ _)
    have hhol_ex (i j : Fin n) :
        ∃ K : ℝ≥0, HolderOnWith K α₁ (fun ξ ↦ (chartHerm b σ x₀ (L.symm ξ))⁻¹ i j)
          (closedBall (𝒜.center k) (3 * 𝒜.rad k / 4)) :=
      exists_holderOnWith_of_contDiffOn_ball (by linarith [𝒜.rad_pos k])
        (by linarith [𝒜.rad_pos k]) hα₁_lt1.le (hinv_cd i j)
    choose Mij hMij_nn hMij using hbd_ex
    choose Lij hLij using hhol_ex
    let Mtot : ℝ := ∑ i : Fin n, ∑ j : Fin n, Mij i j
    let Ltot : ℝ≥0 := ∑ i : Fin n, ∑ j : Fin n, Lij i j
    refine ⟨Mtot, Ltot, Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hMij_nn i j,
      fun i j ξ hξ ↦ (hMij i j ξ hξ).trans
        ((Finset.single_le_sum (fun b' _ ↦ hMij_nn i b') (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ hMij_nn a' b')
            (Finset.mem_univ i))),
      fun i j ↦ (hLij i j).mono_const
        ((Finset.single_le_sum (f := Lij i) (fun _ _ ↦ zero_le) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun a' ↦ ∑ b', Lij a' b') (fun _ _ ↦ zero_le)
            (Finset.mem_univ i)))⟩
  choose Minv_k Linv_k hMinv_nn hMinv_k hLinv_k using hHσ_inv_bds
  let M_inv : ℝ := ∑ k : Fin 𝒜.N, Minv_k k
  let L_inv : ℝ≥0 := ∑ k : Fin 𝒜.N, Linv_k k
  have hM_inv_nn : 0 ≤ M_inv := Finset.sum_nonneg fun k _ ↦ hMinv_nn k
  -- Step 8: Global Schauder constant for `chartInvRealCoeff 𝒜 σ` at exponent `α₁`.
  obtain ⟨lam_σ, Lam_σ, L_σ, -, -, hσ_ell⟩ := chartInvRealCoeff_smooth_elliptic 𝒜 hσ hα₁_lt1.le
  obtain ⟨C_sch, hsch⟩ := exists_norm_le_of_chart_elliptic 𝒜 hα₁_pos hα₁_lt1 lam_σ Lam_σ L_σ
  let K_Δ : ℝ≥0 := (2 * (n : ℝ) ^ 2 * (2 * M_inv * (K₁ : ℝ) + (L_inv : ℝ) * Lam₀)).toNNReal
  let C_fin : ℝ := (C_sch : ℝ) * ((K_Δ : ℝ) + (M₀.toNNReal : ℝ))
  refine ⟨α₁, hα₁_pos, hα₁_lt1, C_fin, by positivity, fun t ht φ τ hτ hτ_eq hMA ↦ ?_⟩
  obtain ⟨hφ_c0, hφ_lap, hτ_herm, hτ_ell⟩ := hAU t ht φ hτ hτ_eq hMA
  have hsub_t := by
    have htf_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (fun x ↦ t * f x) :=
      (contMDiff_const.mul f.contMDiff).of_le (by simp)
    have htf_bd (k : Fin 𝒜.N) (ξ : RealModel m) (hξ : ξ ∈ ball (𝒜.center k) (7 * 𝒜.rad k / 8)) :
        ‖fderiv ℝ (fderiv ℝ (fun w ↦ t * f ((extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm w)))
          (L.symm ξ)‖ ≤ M_f_sub := by
      let x₀ := 𝒜.pt k
      let z := L.symm ξ
      have hz_tgt : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target :=
        𝒜.symm_mem_target k (ball_subset_closedBall (ball_subset_ball
          (by linarith [𝒜.rad_pos k]) hξ))
      have hz_nhds : (extChartAt 𝓘(ℝ, E) x₀).target ∈ 𝓝 z :=
        (isOpen_extChartAt_target x₀).mem_nhds hz_tgt
      let f_r : E → ℝ := fun w ↦ f ((extChartAt 𝓘(ℝ, E) x₀).symm w)
      have hf_cd2 : ContDiffOn ℝ 2 f_r (extChartAt 𝓘(ℝ, E) x₀).target :=
        (contMDiffOn_iff_contDiffOn.1
          (f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))).of_le (by simp)
      have hfd1 : fderiv ℝ (fun w ↦ t * f_r w) =ᶠ[𝓝 z] fun w ↦ t • fderiv ℝ f_r w := by
        filter_upwards [hz_nhds] with w hw
        have hdiff_w : DifferentiableAt ℝ f_r w :=
          (hf_cd2.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hw)).differentiableAt
            (by norm_num)
        exact (hdiff_w.hasFDerivAt.const_smul t).fderiv
      have hfd2 : fderiv ℝ (fderiv ℝ (fun w ↦ t * f_r w)) z =
          t • fderiv ℝ (fderiv ℝ f_r) z := by
        rw [hfd1.fderiv_eq]
        have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ f_r) z :=
          ((hf_cd2.contDiffAt hz_nhds).fderiv_right (m := 1)
            (by norm_num)).differentiableAt one_ne_zero
        exact (hdiff_fd.hasFDerivAt.const_smul t).fderiv
      change ‖fderiv ℝ (fderiv ℝ (fun w ↦ t * f_r w)) z‖ ≤ M_f_sub
      rw [hfd2, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have hMf_le : Mf_sub_k k ≤ M_f_sub :=
        Finset.single_le_sum (fun j _ ↦ hMf_sub_nn j) (Finset.mem_univ k)
      calc t * ‖fderiv ℝ (fderiv ℝ f_r) z‖
          ≤ 1 * M_f_sub := mul_le_mul ht.2 ((hMf_sub k ξ hξ).trans hMf_le)
              (norm_nonneg _) zero_le_one
        _ = M_f_sub := one_mul _
    exact hsub_gen (fun x ↦ t * f x) htf_cd htf_bd φ hτ hτ_eq hMA
      (fun k ξ hξ v ↦ (hτ_herm k ξ (ball_subset_closedBall hξ) v).1)
  -- Apply Krylov–Safonov + Evans–Krylov + polarization + trace on each chart `k`.
  have hlap_hol (k : Fin 𝒜.N) :
      HolderOnWith K_Δ α₁
        (fun ξ ↦ ∑ p, ∑ q, chartInvRealCoeff 𝒜 σ k ξ p q *
          fderiv ℝ (fderiv ℝ (fun η ↦
            ManifoldC2Holder.ofSmooth (𝒜 := 𝒜) (α := α₁) φ hα₁_lt1.le (𝒜.chartInv k η))) ξ
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1))
        (ball (𝒜.center k) (3 * 𝒜.rad k / 4)) := by
    let x₀ := 𝒜.pt k
    -- (a) Krylov–Safonov on `ball (𝒜.center k) (13 * 𝒜.rad k / 16 + R_min)`.
    have h13_sub : ball (𝒜.center k) (13 * 𝒜.rad k / 16 + R_min) ⊆
        ball (𝒜.center k) (7 * 𝒜.rad k / 8) :=
      ball_subset_ball (by linarith [hR_min_le k, 𝒜.rad_pos k])
    have h78_sub : ball (𝒜.center k) (7 * 𝒜.rad k / 8) ⊆ ball (𝒜.center k) (𝒜.rad k) :=
      ball_subset_ball (by linarith [𝒜.rad_pos k])
    have hφ_cd2 : ContDiffOn ℝ 2 (fun ξ ↦ φ (𝒜.chartInv k ξ))
        (ball (𝒜.center k) (13 * 𝒜.rad k / 16 + R_min)) :=
      ((contMDiffOn_iff_contDiffOn (n := ∞)).1
        (φ.contMDiff.comp_contMDiffOn
          ((𝒜.contMDiffOn_chartInv k).mono
            ((h13_sub.trans h78_sub).trans ball_subset_closedBall)))).of_le (by simp)
    have hφ_ks : HolderOnWith K₀ α₀ (fun ξ ↦ φ (𝒜.chartInv k ξ))
        (closedBall (𝒜.center k) (13 * 𝒜.rad k / 16)) :=
      hKS (by linarith [𝒜.rad_pos k]) ((hσ_ell_78 k).mono_set h13_sub) hφ_cd2
        (fun ξ _ ↦ hφ_c0 (𝒜.chartInv k ξ)) fun ξ hξ ↦ by
          rw [← kahlerLaplacian_chartInv_eq 𝒜 hσ k (φ.contMDiff.of_le (by simp))
            (h78_sub (h13_sub hξ))]
          exact hφ_lap (𝒜.chartInv k ξ)
    -- (b) Evans–Krylov on `ball (𝒜.center k) (3 * 𝒜.rad k / 4 + R_min)`.
    let r' : ℝ := 3 * 𝒜.rad k / 4
    have hr'_def : r' = 3 * 𝒜.rad k / 4 := rfl
    have hr'_13 : ball (𝒜.center k) (r' + R_min) ⊆
        closedBall (𝒜.center k) (13 * 𝒜.rad k / 16) :=
      (ball_subset_ball (by linarith [hR_min_le k, 𝒜.rad_pos k, hr'_def])).trans
        ball_subset_closedBall
    have hr'_78 : ball (𝒜.center k) (r' + R_min) ⊆ ball (𝒜.center k) (7 * 𝒜.rad k / 8) :=
      ball_subset_ball (by linarith [hR_min_le k, 𝒜.rad_pos k, hr'_def])
    let w : Fin (N₀ + 1) → RealModel m → ℝ := fun s ξ ↦
      (star (e s) ⬝ᵥ chartHerm b τ x₀ (L.symm ξ) *ᵥ e s).re
    have hβ_ex (ξ : RealModel m) :
        ∃ βξ : Fin (N₀ + 1) → ℝ,
          ξ ∈ ball (𝒜.center k) (r' + R_min) →
            (∀ s, c_star ≤ βξ s ∧ βξ s ≤ C_star) ∧
            ∀ B : Matrix (Fin n) (Fin n) ℂ,
              (((chartHerm b τ x₀ (L.symm ξ))⁻¹ * B).trace).re =
                ∑ s : Fin (N₀ + 1), βξ s * (star (e s) ⬝ᵥ B *ᵥ e s).re := by
      by_cases hξ : ξ ∈ ball (𝒜.center k) (r' + R_min)
      · have hξ_78 : ξ ∈ closedBall (𝒜.center k) (7 * 𝒜.rad k / 8) :=
          ball_subset_closedBall (hr'_78 hξ)
        have hz_tgt : L.symm ξ ∈ (extChartAt 𝓘(ℝ, E) x₀).target :=
          𝒜.symm_mem_target k (ball_subset_closedBall (h78_sub (hr'_78 hξ)))
        have hH_herm : (chartHerm b τ x₀ (L.symm ξ)).IsHermitian :=
          chartHerm_isHermitian b hτ.invariant x₀ hz_tgt
        have hinv_herm : ((chartHerm b τ x₀ (L.symm ξ))⁻¹).IsHermitian :=
          (chartHerm_posDef b hτ x₀ hz_tgt).inv.isHermitian
        obtain ⟨βξ, hβ1, hβ2⟩ :=
          hdecomp _ hinv_herm (herm_inv_quad_bounds hH_herm hlam₀_pos (hτ_herm k ξ hξ_78))
        exact ⟨βξ, fun _ ↦ ⟨hβ1, hβ2⟩⟩
      · exact ⟨fun _ ↦ c_star, fun h ↦ absurd h hξ⟩
    choose β0 hβ0 using hβ_ex
    let β : Fin (N₀ + 1) → RealModel m → ℝ := fun s ξ ↦ β0 ξ s
    have hlog_eq (ξ : RealModel m) (hξ : ξ ∈ ball (𝒜.center k) (r' + R_min)) :
        Real.log (chartHerm b τ x₀ (L.symm ξ)).det.re =
          Real.log (chartHerm b σ x₀ (L.symm ξ)).det.re +
            φ (𝒜.chartInv k ξ) + t * f (𝒜.chartInv k ξ) := by
      have hz_tgt : L.symm ξ ∈ (extChartAt 𝓘(ℝ, E) x₀).target :=
        𝒜.symm_mem_target k (ball_subset_closedBall (h78_sub (hr'_78 hξ)))
      have hrat := mongeAmpereRatio_inChart b hσ hτ x₀ hz_tgt
      have hG_pos := Complex.pos_iff.1 (chartHerm_posDef b hσ x₀ hz_tgt).det_pos
      have hH_pos := Complex.pos_iff.1 (chartHerm_posDef b hτ x₀ hz_tgt).det_pos
      have hGc : (chartHerm b σ x₀ (L.symm ξ)).det =
          ((chartHerm b σ x₀ (L.symm ξ)).det.re : ℂ) :=
        Complex.ext rfl (by simpa using hG_pos.2.symm)
      have hHc : (chartHerm b τ x₀ (L.symm ξ)).det =
          ((chartHerm b τ x₀ (L.symm ξ)).det.re : ℂ) :=
        Complex.ext rfl (by simpa using hH_pos.2.symm)
      have hratio_eq : mongeAmpereRatio hσ hτ (𝒜.chartInv k ξ) =
          (chartHerm b τ x₀ (L.symm ξ)).det.re / (chartHerm b σ x₀ (L.symm ξ)).det.re := by
        rw [𝒜.chartInv_def]
        change mongeAmpereRatio hσ hτ ((extChartAt 𝓘(ℝ, E) x₀).symm (L.symm ξ)) = _
        rw [hrat]
        conv_lhs =>
          rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hGc, hHc,
            ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
        rw [div_eq_inv_mul]
      have hma := hMA (𝒜.chartInv k ξ)
      rw [hratio_eq, Real.log_div hH_pos.1.ne' hG_pos.1.ne', sub_eq_iff_eq_add] at hma
      linarith
    have hw_hol : ∀ s : Fin (N₀ + 1),
        HolderOnWith K₁ α₁ (w s) (closedBall (𝒜.center k) r') := by
      refine hEK (by linarith [𝒜.rad_pos k, hr'_def]) ((hτ_ell k).mono_set hr'_78)
        (fun s ↦ (hsub_t k (e s) (he_norm s)).1.mono hr'_78)
        (fun s ξ hξ ↦ ?_)
        (fun s ξ hξ ↦ (hsub_t k (e s) (he_norm s)).2 ξ (hr'_78 hξ))
        (fun s ξ hξ ↦ (hβ0 ξ hξ).1 s)
        (fun ξ hξ η hη ↦ ?_)
      · have hbd := hτ_herm k ξ (ball_subset_closedBall (hr'_78 hξ)) (e s)
        rw [he_norm s, mul_one, mul_one] at hbd
        exact abs_le.2 ⟨by linarith, hbd.2⟩
      · have hzξ : L.symm ξ ∈ (extChartAt 𝓘(ℝ, E) x₀).target :=
          𝒜.symm_mem_target k (ball_subset_closedBall (h78_sub (hr'_78 hξ)))
        have hzη : L.symm η ∈ (extChartAt 𝓘(ℝ, E) x₀).target :=
          𝒜.symm_mem_target k (ball_subset_closedBall (h78_sub (hr'_78 hη)))
        have hconc := log_det_sub_log_det_le_trace_inv_mul_sub
          (chartHerm_posDef b hτ x₀ hzξ) (chartHerm_posDef b hτ x₀ hzη)
        have htr := (hβ0 ξ hξ).2
          (chartHerm b τ x₀ (L.symm η) - chartHerm b τ x₀ (L.symm ξ))
        have hsub_w (s : Fin (N₀ + 1)) :
            (star (e s) ⬝ᵥ (chartHerm b τ x₀ (L.symm η) -
              chartHerm b τ x₀ (L.symm ξ)) *ᵥ e s).re = w s η - w s ξ := by
          simp only [w, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
        simp_rw [hsub_w] at htr
        rw [show ∑ s : Fin (N₀ + 1), β s ξ * (w s η - w s ξ) =
            ∑ s : Fin (N₀ + 1), β0 ξ s * (w s η - w s ξ) from rfl, ← htr]
        have h1 := (hKlog k).dist_le (hr'_13 hη) (hr'_13 hξ)
        have h2 := hφ_ks.dist_le (hr'_13 hη) (hr'_13 hξ)
        have h3 := (hKf k).dist_le (hr'_13 hη) (hr'_13 hξ)
        rw [Real.dist_eq, dist_comm η ξ] at h1 h2 h3
        have ht_bd : |t * (f (𝒜.chartInv k η) - f (𝒜.chartInv k ξ))| ≤
            (K_f : ℝ) * dist ξ η ^ (α₀ : ℝ) := by
          rw [abs_mul, abs_of_nonneg ht.1]
          exact (mul_le_mul ht.2 h3 (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
        have hdiff_bd :
            |Real.log (chartHerm b τ x₀ (L.symm η)).det.re -
              Real.log (chartHerm b τ x₀ (L.symm ξ)).det.re| ≤
            C_g * dist ξ η ^ (α₀ : ℝ) := by
          rw [hlog_eq η hη, hlog_eq ξ hξ]
          have hrew : Real.log (chartHerm b σ x₀ (L.symm η)).det.re +
                φ (𝒜.chartInv k η) + t * f (𝒜.chartInv k η) -
              (Real.log (chartHerm b σ x₀ (L.symm ξ)).det.re +
                φ (𝒜.chartInv k ξ) + t * f (𝒜.chartInv k ξ)) =
              (Real.log (chartHerm b σ x₀ (L.symm η)).det.re -
                Real.log (chartHerm b σ x₀ (L.symm ξ)).det.re) +
              (φ (𝒜.chartInv k η) - φ (𝒜.chartInv k ξ)) +
              t * (f (𝒜.chartInv k η) - f (𝒜.chartInv k ξ)) := by ring
          rw [hrew]
          refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
          simp only [C_g]; linarith
        linarith [(abs_le.1 hdiff_bd).1]
    -- (c) Polarization + `kahlerLaplacian_eq_two_mul_trace` gives `K_Δ`-Hölder on `3/4` ball.
    refine HolderOnWith.of_dist_le fun ξ hξ η hη ↦ ?_
    have hξ_cl : ξ ∈ closedBall (𝒜.center k) r' := ball_subset_closedBall hξ
    have hη_cl : η ∈ closedBall (𝒜.center k) r' := ball_subset_closedBall hη
    have hξ_rad : ξ ∈ ball (𝒜.center k) (𝒜.rad k) :=
      ball_subset_ball (by linarith [𝒜.rad_pos k]) hξ
    have hη_rad : η ∈ ball (𝒜.center k) (𝒜.rad k) :=
      ball_subset_ball (by linarith [𝒜.rad_pos k]) hη
    have hfun_eq : (fun ζ ↦ ManifoldC2Holder.ofSmooth (𝒜 := 𝒜) (α := α₁) φ hα₁_lt1.le
        (𝒜.chartInv k ζ)) = fun ζ ↦ φ (𝒜.chartInv k ζ) :=
      funext fun ζ ↦ ManifoldC2Holder.ofSmooth_apply φ hα₁_lt1.le (𝒜.chartInv k ζ)
    simp_rw [hfun_eq]
    rw [← kahlerLaplacian_chartInv_eq 𝒜 hσ k (φ.contMDiff.of_le (by simp)) hξ_rad,
      ← kahlerLaplacian_chartInv_eq 𝒜 hσ k (φ.contMDiff.of_le (by simp)) hη_rad]
    have hlap_tr (ζ : RealModel m) (hζ : ζ ∈ ball (𝒜.center k) (𝒜.rad k)) :
        hσ.kahlerLaplacian φ (𝒜.chartInv k ζ) =
          2 * (∑ i : Fin n, ∑ j : Fin n,
            ((chartHerm b σ x₀ (L.symm ζ))⁻¹ i j * chartHerm b τ x₀ (L.symm ζ) j i).re) -
          2 * (n : ℝ) := by
      have hy : 𝒜.chartInv k ζ ∈ (extChartAt 𝓘(ℝ, E) x₀).source :=
        𝒜.chartInv_mem_source k (ball_subset_closedBall hζ)
      have hz_tgt : L.symm ζ ∈ (extChartAt 𝓘(ℝ, E) x₀).target :=
        𝒜.symm_mem_target k (ball_subset_closedBall hζ)
      have hz_eq : extChartAt 𝓘(ℝ, E) x₀ (𝒜.chartInv k ζ) = L.symm ζ := by
        rw [𝒜.chartInv_def]; exact (extChartAt 𝓘(ℝ, E) x₀).right_inv hz_tgt
      have htr := kahlerLaplacian_eq_two_mul_trace b hσ φ x₀ hy
      dsimp only at htr
      rw [hz_eq] at htr
      have hdiff_H : chartHerm b (realIDelDelBar E φ) x₀ (L.symm ζ) =
          chartHerm b τ x₀ (L.symm ζ) - chartHerm b σ x₀ (L.symm ζ) := by
        have hadd : chartHerm b τ x₀ (L.symm ζ) =
            chartHerm b σ x₀ (L.symm ζ) + chartHerm b (realIDelDelBar E φ) x₀ (L.symm ζ) := by
          rw [hτ_eq, SmoothTwoForm.perturbedForm_def, chartHerm_add]
        exact eq_sub_of_add_eq' hadd.symm
      have hdet_u : IsUnit (chartHerm b σ x₀ (L.symm ζ)).det :=
        isUnit_iff_ne_zero.2 fun h0 ↦ by
          have hp := (Complex.pos_iff.1 (chartHerm_posDef b hσ x₀ hz_tgt).det_pos).1
          rw [h0, Complex.zero_re] at hp; exact lt_irrefl _ hp
      rw [htr, hdiff_H, mul_sub, Matrix.nonsing_inv_mul _ hdet_u, Matrix.trace_sub,
        Matrix.trace_one, Fintype.card_fin, Complex.sub_re, Complex.natCast_re]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      ring
    rw [hlap_tr ξ hξ_rad, hlap_tr η hη_rad, Real.dist_eq]
    have hpol_bd : ∀ j i : Fin n,
        ‖chartHerm b τ x₀ (L.symm ξ) j i - chartHerm b τ x₀ (L.symm η) j i‖ ≤
          2 * ((K₁ : ℝ) * dist ξ η ^ (α₁ : ℝ)) := by
      have hzξ : L.symm ξ ∈ (extChartAt 𝓘(ℝ, E) x₀).target :=
        𝒜.symm_mem_target k (ball_subset_closedBall hξ_rad)
      have hzη : L.symm η ∈ (extChartAt 𝓘(ℝ, E) x₀).target :=
        𝒜.symm_mem_target k (ball_subset_closedBall hη_rad)
      refine hpol _ _ (chartHerm_isHermitian b hτ.invariant x₀ hzξ)
        (chartHerm_isHermitian b hτ.invariant x₀ hzη) ((K₁ : ℝ) * dist ξ η ^ (α₁ : ℝ)) fun s ↦ ?_
      simpa only [w, Real.dist_eq] using (hw_hol s).dist_le hξ_cl hη_cl
    have hHη_bd (j i : Fin n) : ‖chartHerm b τ x₀ (L.symm η) j i‖ ≤ Lam₀ := by
      have hzη : L.symm η ∈ (extChartAt 𝓘(ℝ, E) x₀).target :=
        𝒜.symm_mem_target k (ball_subset_closedBall hη_rad)
      have hη_78 : η ∈ closedBall (𝒜.center k) (7 * 𝒜.rad k / 8) :=
        closedBall_subset_closedBall (by linarith [𝒜.rad_pos k, hr'_def]) hη_cl
      exact norm_entry_le_of_herm_quad_bounds (chartHerm_isHermitian b hτ.invariant x₀ hzη)
        (fun v ↦ ⟨(by positivity : (0 : ℝ) ≤ lam₀ * ∑ r, ‖v r‖ ^ 2).trans
          (hτ_herm k η hη_78 v).1, (hτ_herm k η hη_78 v).2⟩) j i
    have hMinv_k_le : Minv_k k ≤ M_inv :=
      Finset.single_le_sum (fun j _ ↦ hMinv_nn j) (Finset.mem_univ k)
    have hLinv_k_le : (Linv_k k : ℝ) ≤ (L_inv : ℝ) := by
      exact_mod_cast Finset.single_le_sum (f := Linv_k) (fun _ _ ↦ zero_le) (Finset.mem_univ k)
    have hsub_eq : (2 * ∑ i : Fin n, ∑ j : Fin n,
          ((chartHerm b σ x₀ (L.symm ξ))⁻¹ i j * chartHerm b τ x₀ (L.symm ξ) j i).re -
          2 * (n : ℝ)) -
        (2 * ∑ i : Fin n, ∑ j : Fin n,
          ((chartHerm b σ x₀ (L.symm η))⁻¹ i j * chartHerm b τ x₀ (L.symm η) j i).re -
          2 * (n : ℝ)) =
        2 * ∑ i : Fin n, ∑ j : Fin n,
          ((chartHerm b σ x₀ (L.symm ξ))⁻¹ i j * chartHerm b τ x₀ (L.symm ξ) j i -
           (chartHerm b σ x₀ (L.symm η))⁻¹ i j * chartHerm b τ x₀ (L.symm η) j i).re := by
      have hsum : (∑ i : Fin n, ∑ j : Fin n,
            ((chartHerm b σ x₀ (L.symm ξ))⁻¹ i j * chartHerm b τ x₀ (L.symm ξ) j i).re) -
          (∑ i : Fin n, ∑ j : Fin n,
            ((chartHerm b σ x₀ (L.symm η))⁻¹ i j * chartHerm b τ x₀ (L.symm η) j i).re) =
          ∑ i : Fin n, ∑ j : Fin n,
            ((chartHerm b σ x₀ (L.symm ξ))⁻¹ i j * chartHerm b τ x₀ (L.symm ξ) j i -
             (chartHerm b σ x₀ (L.symm η))⁻¹ i j * chartHerm b τ x₀ (L.symm η) j i).re := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ (Complex.sub_re _ _).symm
      linarith
    rw [hsub_eq, abs_mul, abs_of_pos two_pos]
    have hK_Δ_eq : (K_Δ : ℝ) =
        2 * (n : ℝ) ^ 2 * (2 * M_inv * (K₁ : ℝ) + (L_inv : ℝ) * Lam₀) :=
      Real.coe_toNNReal _ (by positivity)
    rw [hK_Δ_eq]
    calc 2 * |∑ i : Fin n, ∑ j : Fin n,
            ((chartHerm b σ x₀ (L.symm ξ))⁻¹ i j * chartHerm b τ x₀ (L.symm ξ) j i -
             (chartHerm b σ x₀ (L.symm η))⁻¹ i j * chartHerm b τ x₀ (L.symm η) j i).re|
        ≤ 2 * ∑ i : Fin n, ∑ j : Fin n,
            |((chartHerm b σ x₀ (L.symm ξ))⁻¹ i j * chartHerm b τ x₀ (L.symm ξ) j i -
              (chartHerm b σ x₀ (L.symm η))⁻¹ i j * chartHerm b τ x₀ (L.symm η) j i).re| := by
          gcongr
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ 2 * ∑ _i : Fin n, ∑ _j : Fin n,
            ((2 * M_inv * (K₁ : ℝ) + (L_inv : ℝ) * Lam₀) * dist ξ η ^ (α₁ : ℝ)) := by
          gcongr with i _ j _
          refine (Complex.abs_re_le_norm _).trans ?_
          have hsplit : (chartHerm b σ x₀ (L.symm ξ))⁻¹ i j * chartHerm b τ x₀ (L.symm ξ) j i -
              (chartHerm b σ x₀ (L.symm η))⁻¹ i j * chartHerm b τ x₀ (L.symm η) j i =
              (chartHerm b σ x₀ (L.symm ξ))⁻¹ i j *
                (chartHerm b τ x₀ (L.symm ξ) j i - chartHerm b τ x₀ (L.symm η) j i) +
              ((chartHerm b σ x₀ (L.symm ξ))⁻¹ i j - (chartHerm b σ x₀ (L.symm η))⁻¹ i j) *
                chartHerm b τ x₀ (L.symm η) j i := by ring
          rw [hsplit]
          have hA : ‖(chartHerm b σ x₀ (L.symm ξ))⁻¹ i j‖ ≤ M_inv :=
            (hMinv_k k i j ξ hξ_cl).trans hMinv_k_le
          have hB : ‖(chartHerm b σ x₀ (L.symm ξ))⁻¹ i j -
              (chartHerm b σ x₀ (L.symm η))⁻¹ i j‖ ≤ (L_inv : ℝ) * dist ξ η ^ (α₁ : ℝ) := by
            have hd := (hLinv_k k i j).dist_le hξ_cl hη_cl
            rw [dist_eq_norm] at hd
            exact hd.trans (mul_le_mul_of_nonneg_right hLinv_k_le (by positivity))
          calc ‖(chartHerm b σ x₀ (L.symm ξ))⁻¹ i j *
                  (chartHerm b τ x₀ (L.symm ξ) j i - chartHerm b τ x₀ (L.symm η) j i) +
                ((chartHerm b σ x₀ (L.symm ξ))⁻¹ i j - (chartHerm b σ x₀ (L.symm η))⁻¹ i j) *
                  chartHerm b τ x₀ (L.symm η) j i‖
              ≤ ‖(chartHerm b σ x₀ (L.symm ξ))⁻¹ i j‖ *
                  ‖chartHerm b τ x₀ (L.symm ξ) j i - chartHerm b τ x₀ (L.symm η) j i‖ +
                ‖(chartHerm b σ x₀ (L.symm ξ))⁻¹ i j - (chartHerm b σ x₀ (L.symm η))⁻¹ i j‖ *
                  ‖chartHerm b τ x₀ (L.symm η) j i‖ := by
                refine (norm_add_le _ _).trans (le_of_eq ?_)
                rw [norm_mul, norm_mul]
            _ ≤ M_inv * (2 * ((K₁ : ℝ) * dist ξ η ^ (α₁ : ℝ))) +
                ((L_inv : ℝ) * dist ξ η ^ (α₁ : ℝ)) * Lam₀ :=
                add_le_add
                  (mul_le_mul hA (hpol_bd j i) (norm_nonneg _) hM_inv_nn)
                  (mul_le_mul hB (hHη_bd j i) (norm_nonneg _) (by positivity))
            _ = (2 * M_inv * (K₁ : ℝ) + (L_inv : ℝ) * Lam₀) * dist ξ η ^ (α₁ : ℝ) := by ring
      _ = 2 * (n : ℝ) ^ 2 * (2 * M_inv * (K₁ : ℝ) + (L_inv : ℝ) * Lam₀) *
            dist ξ η ^ (α₁ : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Step 9: Apply global Schauder estimate `exists_norm_le_of_chart_elliptic`.
  have hnorm_le := hsch (fun k ↦ (hσ_ell k).2.1) (fun k ↦ (hσ_ell k).2.2)
    (ManifoldC2Holder.ofSmooth (𝒜 := 𝒜) (α := α₁) φ hα₁_lt1.le)
    (N := M₀.toNNReal) (K := K_Δ)
    (fun x ↦ by
      rw [ManifoldC2Holder.ofSmooth_apply φ hα₁_lt1.le x]
      exact (hφ_c0 x).trans (Real.le_coe_toNNReal M₀))
    hlap_hol
  simpa only [C_fin, NNReal.coe_mul, NNReal.coe_add] using hnorm_le

end UniformC2Holder

end TauCeti.SmoothTwoForm.IsKahler
