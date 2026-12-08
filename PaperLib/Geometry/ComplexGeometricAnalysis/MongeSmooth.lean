/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeLevi

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.Matrix.HermitianQuadForm
import TauCeti.Analysis.Holder.Integral
import TauCeti.Analysis.Holder.Interpolation

/-!
# Nonlinear Complex Monge–Ampère `C^{2, α} → C^∞` Regularity Bootstrap

This module upgrades `C^{2, α}` solutions of the complex Monge–Ampère equation to `C^∞`:
1. Base nonlinear bootstrap step `C^{2, α} → C^{3, α}` via difference quotients and the integral
   mean-value form of `log det(M(x + h e)) - log det(M(x))` (`isCkHolderOn_three_of_mongeAmpere`).
2. Inductive step `C^{m + 3, α} → C^{m + 4, α}` via linear elliptic Schauder bootstrap for the
   differentiated complex Monge–Ampère equation (`isCkHolderOn_add_four_of_mongeAmpere`).
3. Euclidean nonlinear `C^{2, α} → C^∞` bootstrap (`contDiffOn_infty_of_c2alpha_mongeAmpere`).
4. Global manifold upgrade (`contMDiff_of_c2alpha_mongeAmpere`) turning a chartwise `C^{2, α}`
   solution on a compact Kähler manifold into a smooth Kähler potential solving the wedge-power
   complex Monge–Ampère equation.
-/

public section
noncomputable section

open Complex ContinuousLinearMap Filter Matrix MeasureTheory Metric Set TauCeti TauCeti.PDE
open PaperLib.Matrix (posDef_inv_quadForm_bounds)
open PaperLib.Geometry.ComplexGeometricAnalysis (contDiffOn_comp_chartPoint)
open scoped ComplexConjugate ComplexOrder ContDiff Manifold MatrixOrder NNReal
  RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace TauCeti.MongeAmpere

/-! ### Section 1: Nonlinear Complex Monge–Ampère `C^{2, α} → C^∞` Bootstrap -/

section NonlinearBootstrap

/-- Second Fréchet derivative of a scaled difference quotient `y ↦ h⁻¹ * (u (y + h • e) - u y)`. -/
private theorem fderiv_fderiv_diffQuot_real
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u U)
    {e : E} {h : ℝ} {x : E} (hx : x ∈ U) (hxh : x + h • e ∈ U) :
    fderiv ℝ (fderiv ℝ (fun y ↦ h⁻¹ * (u (y + h • e) - u y))) x =
      h⁻¹ • (fderiv ℝ (fderiv ℝ u) (x + h • e) - fderiv ℝ (fderiv ℝ u) x) := by
  have hshift_cd : ∀ᶠ y in 𝓝 x, y ∈ U ∧ y + h • e ∈ U := by
    have h1 : U ∈ 𝓝 x := hU.mem_nhds hx
    have h2 : (fun y ↦ y + h • e) ⁻¹' U ∈ 𝓝 x :=
      (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds (hU.mem_nhds hxh)
    filter_upwards [h1, h2] with y hy1 hy2 using ⟨hy1, hy2⟩
  have hfd1 : ∀ᶠ y in 𝓝 x,
      fderiv ℝ (fun z ↦ h⁻¹ * (u (z + h • e) - u z)) y =
        h⁻¹ • (fderiv ℝ u (y + h • e) - fderiv ℝ u y) := by
    filter_upwards [hshift_cd] with y ⟨hy1, hy2⟩
    have hd1 : HasFDerivAt (fun z ↦ u (z + h • e)) (fderiv ℝ u (y + h • e)) y := by
      have hdu := ((hu.contDiffAt (hU.mem_nhds hy2)).differentiableAt (by norm_num)).hasFDerivAt
      simpa [Function.comp_def] using hdu.comp y ((hasFDerivAt_id y).add_const (h • e))
    have hd2' : HasFDerivAt u (fderiv ℝ u y) y :=
      ((hu.contDiffAt (hU.mem_nhds hy1)).differentiableAt (by norm_num)).hasFDerivAt
    exact ((hd1.sub hd2').const_mul h⁻¹).fderiv
  rw [Filter.EventuallyEq.fderiv_eq hfd1]
  have hdd1 : HasFDerivAt (fun z ↦ fderiv ℝ u (z + h • e))
      (fderiv ℝ (fderiv ℝ u) (x + h • e)) x := by
    have hdu2 := (hu.contDiffAt (hU.mem_nhds hxh)).hasFDerivAt_fderiv le_rfl
    simpa [Function.comp_def] using hdu2.comp x ((hasFDerivAt_id x).add_const (h • e))
  have hdd2 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
    (hu.contDiffAt (hU.mem_nhds hx)).hasFDerivAt_fderiv le_rfl
  exact ((hdd1.sub hdd2).const_smul h⁻¹).fderiv

/-- Base nonlinear bootstrap step `C^{2, α} → C^{3, α}` via difference quotients and the integral
mean-value form of `log det(M(x + h e)) - log det(M(x))`. -/
private theorem isCkHolderOn_three_of_mongeAmpere
    {n : ℕ} (hn1 : 1 ≤ n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {U : Set (EuclideanSpace ℝ (Fin (2 * n)))} (hU : IsOpen U)
    {G : EuclideanSpace ℝ (Fin (2 * n)) → Matrix (Fin n) (Fin n) ℂ}
    {f_rhs u : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} {lam : ℝ}
    (hG_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U)
    (hG_pos : ∀ x ∈ U, (G x).PosDef)
    (hf_smooth : ContDiffOn ℝ ∞ f_rhs U)
    (hu_reg : IsCkHolderOn α U 2 u)
    (hM_pos : ∀ x ∈ U, (G x + (2 : ℂ) • realifyLeviMatrix u x).PosDef)
    (heq : ∀ x ∈ U, (G x + (2 : ℂ) • realifyLeviMatrix u x).det.re =
      Real.exp (lam * u x + f_rhs x) * (G x).det.re) :
    IsCkHolderOn α U 3 u := by
  have hd : 1 ≤ 2 * n := by omega
  have hα_le1 : α ≤ 1 := hα1.le
  have hu_cd2 : ContDiffOn ℝ 2 u U := hu_reg.contDiffOn hU
  let M : EuclideanSpace ℝ (Fin (2 * n)) → Matrix (Fin n) (Fin n) ℂ :=
    fun x ↦ G x + (2 : ℂ) • realifyLeviMatrix u x
  have hM_reg : ∀ p q, IsCkHolderOn α U 0 (fun x ↦ M x p q) := fun p q ↦
    (isCkHolderOn_of_contDiffOn_infty hU hα hα_le1 (hG_smooth p q) 0).add hU
      ((isCkHolderOn_realifyLeviMatrix hU hα hα_le1 hu_reg p q).clm_comp hU
        (ContinuousLinearMap.mul ℝ ℂ (2 : ℂ)))
  have hlogG_smooth : ContDiffOn ℝ ∞ (fun x ↦ Real.log (G x).det.re) U := by
    have hdet : ContDiffOn ℝ ∞ (fun x ↦ (G x).det) U := by
      have h1 : ContDiffOn ℝ ∞ (fun x i j ↦ G x i j) U :=
        contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ hG_smooth i j
      exact (contDiff_det (n := n)).comp_contDiffOn h1
    have hre : ContDiffOn ℝ ∞ (fun x ↦ (G x).det.re) U :=
      Complex.reCLM.contDiff.comp_contDiffOn hdet
    exact hre.log fun x hx ↦ (det_re_pos_of_posDef (hG_pos x hx)).ne'
  refine isCkHolderOn_succ_of_basis_fderiv hU hα hα_le1 (isCkHolderOn_succ.mp hu_reg).1 fun k ↦ ?_
  refine isCkHolderOn_two_of_locally_c2alpha hU fun x₀ hx₀ ↦ ?_
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  set R : ℝ := r₀ / 3
  have hR : 0 < R := by positivity
  have hcl2R_sub : closedBall x₀ (2 * R) ⊆ U :=
    (closedBall_subset_ball (by dsimp only [R]; linarith)).trans hr₀_sub
  have hball2R_sub : ball x₀ (2 * R) ⊆ U := ball_subset_closedBall.trans hcl2R_sub
  have hcl2R_comp : IsCompact (closedBall x₀ (2 * R)) := isCompact_closedBall _ _
  have hcl32_sub : closedBall x₀ ((3 / 2) * R) ⊆ closedBall x₀ (2 * R) :=
    closedBall_subset_closedBall (by linarith)
  set e : EuclideanSpace ℝ (Fin (2 * n)) := EuclideanSpace.single k (1 : ℝ)
  have he_norm : ‖e‖ ≤ 1 := by simp [e]
  -- Uniform `C¹` bound for `u` on `closedBall x₀ ((3 / 2) * R)`.
  have hgrad_cont : ContinuousOn (fderiv ℝ u) (closedBall x₀ (2 * R)) :=
    (hu_cd2.fderiv_of_isOpen hU (m := 1) (by norm_num)).continuousOn.mono hcl2R_sub
  obtain ⟨M₁_raw, hM₁_raw⟩ := hcl2R_comp.exists_bound_of_continuousOn hgrad_cont
  set M₁ : ℝ := max M₁_raw 0
  have hM₁_nn : 0 ≤ M₁ := le_max_right _ _
  have hgrad_bdd : ∀ x ∈ closedBall x₀ ((3 / 2) * R), ‖fderiv ℝ u x‖ ≤ M₁ := fun x hx ↦
    (hM₁_raw x (hcl32_sub hx)).trans (le_max_left _ _)
  -- Local `α`-Hölder bound on `iteratedFDeriv ℝ 2 u` on `closedBall x₀ ρ` (`ρ < 2 * R`).
  have hhol_u_ball : ∀ ρ < 2 * R, ∃ V : ℝ≥0,
      HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall x₀ ρ) := by
    intro ρ hρ
    have hK_sub : closedBall x₀ ρ ⊆ U :=
      (closedBall_subset_closedBall hρ.le).trans hcl2R_sub
    have hK_comp : IsCompact (closedBall x₀ ρ) := isCompact_closedBall _ _
    have hcomp_hol (a b : Fin (2 * n)) :
        ∃ C : ℝ≥0, HolderOnWith C α
          (fun x ↦ fderiv ℝ (fderiv ℝ u) x
            (EuclideanSpace.single a 1) (EuclideanSpace.single b 1))
          (closedBall x₀ ρ) := by
      have hreg := (isCkHolderOn_succ.mp
        ((isCkHolderOn_succ.mp hu_reg).2 (EuclideanSpace.single b 1))).2 (EuclideanSpace.single a 1)
      obtain ⟨C, hC⟩ := (isCkHolderOn_zero.mp hreg).2 _ hK_sub hK_comp
      have heq_ab : EqOn
          (fun x ↦ fderiv ℝ (fderiv ℝ u) x
            (EuclideanSpace.single a 1) (EuclideanSpace.single b 1))
          (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single b 1)) x
            (EuclideanSpace.single a 1)) (closedBall x₀ ρ) := by
        intro x hx
        have h := ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b 1)).hasFDerivAt.comp x
          ((hu_cd2.contDiffAt (hU.mem_nhds (hK_sub hx))).hasFDerivAt_fderiv le_rfl)).fderiv
        have hval := congrArg (fun L : EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℝ ↦
          L (EuclideanSpace.single a 1)) h
        simpa [Function.comp_def] using hval.symm
      refine ⟨C, holderOnWith_iff_dist_le.mpr fun x hx y hy ↦ ?_⟩
      exact (congrArg₂ dist (heq_ab hx) (heq_ab hy)).trans_le
        ((holderOnWith_iff_dist_le.mp hC) x hx y hy)
    choose Cij hCij using hcomp_hol
    refine ⟨∑ a : Fin (2 * n), ∑ b : Fin (2 * n), Cij a b,
      (TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two u).mp ?_⟩
    rw [holderOnWith_iff_dist_le]
    intro x hx y hy
    rw [dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have hv : v = ∑ a : Fin (2 * n), v a • EuclideanSpace.single a (1 : ℝ) := by
      ext r; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
    have hw : w = ∑ b : Fin (2 * n), w b • EuclideanSpace.single b (1 : ℝ) := by
      ext r; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
    have hexpand : (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) v w =
        ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), v a * w b *
          (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) -
            fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) := by
      conv_lhs => rw [hv, hw]
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        sub_apply, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hexpand]
    calc ‖∑ a : Fin (2 * n), ∑ b : Fin (2 * n), v a * w b *
            (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) -
              fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single a 1) (EuclideanSpace.single b 1))‖
        ≤ ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
            ‖v a * w b *
              (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) -
                fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single a 1)
                  (EuclideanSpace.single b 1))‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _)
      _ ≤ ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
            ‖v‖ * ‖w‖ * ((Cij a b : ℝ) * dist x y ^ (α : ℝ)) := by
            refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
            rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
            have h1 := (holderOnWith_iff_dist_le.mp (hCij a b)) x hx y hy
            rw [Real.dist_eq] at h1
            have hva : |v a| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v a
            have hwb : |w b| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w b
            gcongr
      _ = ((∑ a : Fin (2 * n), ∑ b : Fin (2 * n), Cij a b : ℝ≥0) : ℝ) *
            dist x y ^ (α : ℝ) * ‖v‖ * ‖w‖ := by
            push_cast
            simp only [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  -- Uniform quadratic bounds for `M` on `closedBall x₀ (2 * R)`.
  obtain ⟨lam_M, Lam_M, hlam_M, hlam_le, hM_quad⟩ :=
    exists_posDef_quadForm_bounds_of_continuousOn hcl2R_comp
      (fun i j ↦ (isCkHolderOn_zero.mp (hM_reg i j)).1.mono hcl2R_sub)
      (fun x hx ↦ hM_pos x (hcl2R_sub hx))
  have hLam_M : 0 < Lam_M := lt_of_lt_of_le hlam_M hlam_le
  -- Uniform entrywise Hölder constant `C_M` for `M` on `closedBall x₀ (2 * R)`.
  have hM_hol_each (p q : Fin n) :
      ∃ C : ℝ≥0, HolderOnWith C α (fun x ↦ M x p q) (closedBall x₀ (2 * R)) :=
    (isCkHolderOn_zero.mp (hM_reg p q)).2 _ hcl2R_sub hcl2R_comp
  choose C_Mij hC_Mij using hM_hol_each
  set C_M : ℝ≥0 := ∑ p : Fin n, ∑ q : Fin n, C_Mij p q
  have hM_hol (p q : Fin n) : HolderOnWith C_M α (fun x ↦ M x p q) (closedBall x₀ (2 * R)) :=
    (hC_Mij p q).mono_const <| by
      refine le_trans (Finset.single_le_sum (f := fun q ↦ C_Mij p q)
        (fun _ _ ↦ zero_le) (Finset.mem_univ q)) ?_
      exact Finset.single_le_sum (f := fun p ↦ ∑ q, C_Mij p q)
        (fun _ _ ↦ zero_le) (Finset.mem_univ p)
  set L_inv : ℝ := 2 * lam_M⁻¹
  have hL_inv_nn : 0 ≤ L_inv := by positivity
  set K_A : ℝ≥0 := (n : ℝ≥0) ^ 2 * L_inv.toNNReal ^ 2 * C_M
  -- Uniform difference-quotient Hölder bounds for `u`, `f_rhs`, `log det G`, and `G`.
  obtain ⟨K_u_der, hK_u_der⟩ :=
    (isCkHolderOn_zero.mp (((isCkHolderOn_succ.mp hu_reg).2 e).of_le hU hα hα_le1
      (by omega : 0 ≤ 1))).2 _ hcl2R_sub hcl2R_comp
  have hf_reg1 : IsCkHolderOn α U 1 f_rhs :=
    isCkHolderOn_of_contDiffOn_infty hU hα hα_le1 hf_smooth 1
  obtain ⟨K_f_der, hK_f_der⟩ :=
    (isCkHolderOn_zero.mp ((isCkHolderOn_succ.mp hf_reg1).2 e)).2 _ hcl2R_sub hcl2R_comp
  obtain ⟨M_f_der, hM_f_der⟩ := hcl2R_comp.exists_bound_of_continuousOn
    ((isCkHolderOn_zero.mp ((isCkHolderOn_succ.mp hf_reg1).2 e)).1.mono hcl2R_sub)
  have hlogG_reg1 : IsCkHolderOn α U 1 (fun x ↦ Real.log (G x).det.re) :=
    isCkHolderOn_of_contDiffOn_infty hU hα hα_le1 hlogG_smooth 1
  obtain ⟨K_lG_der, hK_lG_der⟩ :=
    (isCkHolderOn_zero.mp ((isCkHolderOn_succ.mp hlogG_reg1).2 e)).2 _ hcl2R_sub hcl2R_comp
  obtain ⟨M_lG_der, hM_lG_der⟩ := hcl2R_comp.exists_bound_of_continuousOn
    ((isCkHolderOn_zero.mp ((isCkHolderOn_succ.mp hlogG_reg1).2 e)).1.mono hcl2R_sub)
  have hG_reg1 (p q : Fin n) : IsCkHolderOn α U 1 (fun x ↦ G x p q) :=
    isCkHolderOn_of_contDiffOn_infty hU hα hα_le1 (hG_smooth p q) 1
  have hG_der_hol_each (p q : Fin n) :
      ∃ C : ℝ≥0, HolderOnWith C α (fun x ↦ fderiv ℝ (fun y ↦ G y p q) x e)
        (closedBall x₀ (2 * R)) :=
    (isCkHolderOn_zero.mp ((isCkHolderOn_succ.mp (hG_reg1 p q)).2 e)).2 _ hcl2R_sub hcl2R_comp
  choose K_G_der hK_G_der using hG_der_hol_each
  have hG_der_bdd_each (p q : Fin n) :
      ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ x ∈ closedBall x₀ (2 * R),
        ‖fderiv ℝ (fun y ↦ G y p q) x e‖ ≤ M0 := by
    obtain ⟨M0, hM0⟩ := hcl2R_comp.exists_bound_of_continuousOn
      ((isCkHolderOn_zero.mp ((isCkHolderOn_succ.mp (hG_reg1 p q)).2 e)).1.mono hcl2R_sub)
    exact ⟨max M0 0, le_max_right _ _, fun x hx ↦ (hM0 x hx).trans (le_max_left _ _)⟩
  choose M_G_der hM_G_der_nn hM_G_der using hG_der_bdd_each
  set K_AG : ℝ≥0 := ∑ p : Fin n, ∑ q : Fin n,
    (L_inv.toNNReal * K_G_der q p + (M_G_der q p).toNNReal * K_A)
  set Kf_tot : ℝ≥0 :=
    (2 : ℝ≥0) * (|lam|.toNNReal * K_u_der + K_f_der + K_lG_der + K_AG)
  -- Invoke `exists_holderOnWith_iteratedFDeriv_two_of_diffQuot` with `δ = R / 4`.
  have hres := exists_holderOnWith_iteratedFDeriv_two_of_diffQuot hd hα hα1 he_norm hR
    (by positivity : 0 < R / 4) le_rfl hM₁_nn
    (hu_cd2.mono hball2R_sub) hgrad_bdd hhol_u_ball
    (lam := Lam_M⁻¹) (Lam := lam_M⁻¹) (Ka := K_A) (Kf := Kf_tot) fun h hh0 hh_lt ↦ by
      have hh_ne : h ≠ 0 := abs_pos.mp hh0
      have hh_leR : |h| ≤ R := hh_lt.le.trans (by linarith)
      have hx_shift (x : EuclideanSpace ℝ (Fin (2 * n))) (hx : x ∈ ball x₀ R) :
          x + h • e ∈ closedBall x₀ (2 * R) := by
        rw [mem_closedBall]
        calc dist (x + h • e) x₀ ≤ dist (x + h • e) x + dist x x₀ := dist_triangle _ _ _
          _ = |h| * ‖e‖ + dist x x₀ := by
                rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
          _ ≤ (R / 4) * 1 + R := by gcongr; exact (mem_ball.mp hx).le
          _ ≤ 2 * R := by linarith
      let Ms : ℝ → EuclideanSpace ℝ (Fin (2 * n)) → Matrix (Fin n) (Fin n) ℂ :=
        fun s x ↦ ((1 - s : ℝ) : ℂ) • M x + (s : ℂ) • M (x + h • e)
      have hMs_quad (x : EuclideanSpace ℝ (Fin (2 * n))) (hx : x ∈ ball x₀ R)
          (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
          (Ms s x).PosDef ∧
          (∀ v : Fin n → ℂ,
            lam_M * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (Ms s x *ᵥ v)).re ∧
              (star v ⬝ᵥ (Ms s x *ᵥ v)).re ≤ Lam_M * (star v ⬝ᵥ v).re) := by
        have hx1 : x ∈ closedBall x₀ (2 * R) :=
          ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hx
        have hx2 : x + h • e ∈ closedBall x₀ (2 * R) := hx_shift x hx
        have hq1 := hM_quad x hx1
        have hq2 := hM_quad (x + h • e) hx2
        have hHerm_s : (Ms s x).IsHermitian := by
          change (((1 - s : ℝ) : ℂ) • M x + (s : ℂ) • M (x + h • e))ᴴ =
            ((1 - s : ℝ) : ℂ) • M x + (s : ℂ) • M (x + h • e)
          rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
            Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
          have h1 : (M x)ᴴ = M x := (hM_pos x (hcl2R_sub hx1)).isHermitian.eq
          have h2 : (M (x + h • e))ᴴ = M (x + h • e) :=
            (hM_pos (x + h • e) (hcl2R_sub hx2)).isHermitian.eq
          rw [h1, h2]
        have hq_s (v : Fin n → ℂ) :
            lam_M * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (Ms s x *ᵥ v)).re ∧
              (star v ⬝ᵥ (Ms s x *ᵥ v)).re ≤ Lam_M * (star v ⬝ᵥ v).re := by
          have hexp : (star v ⬝ᵥ (Ms s x *ᵥ v)).re =
              (1 - s) * (star v ⬝ᵥ (M x *ᵥ v)).re +
                s * (star v ⬝ᵥ (M (x + h • e) *ᵥ v)).re := by
            simp only [Ms, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
              smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero]
          rw [hexp]
          have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
          have hs0 : 0 ≤ s := hs.1
          constructor <;> nlinarith [(hq1 v).1, (hq1 v).2, (hq2 v).1, (hq2 v).2]
        refine ⟨(Matrix.posDef_iff_dotProduct_mulVec).mpr ⟨hHerm_s, fun v hv ↦ ?_⟩, hq_s⟩
        have hre : 0 < (star v ⬝ᵥ (Ms s x *ᵥ v)).re := by
          have hvn : 0 < (star v ⬝ᵥ v).re := by
            rw [dotProduct_star_self_re_eq_norm_sq]
            have hne : realifyComplex n v ≠ 0 :=
              fun h0 ↦ hv ((realifyComplex n).injective (by simpa using h0))
            exact sq_pos_of_pos (norm_pos_iff.mpr hne)
          nlinarith [(hq_s v).1]
        have him : (star v ⬝ᵥ (Ms s x *ᵥ v)).im = 0 := by
          have hconj : star (star v ⬝ᵥ (Ms s x *ᵥ v)) = star v ⬝ᵥ (Ms s x *ᵥ v) := by
            calc star (star v ⬝ᵥ (Ms s x *ᵥ v))
                = star (Ms s x *ᵥ v) ⬝ᵥ v := by
                    rw [star_dotProduct, dotProduct_comm, star_star]
              _ = (star v ᵥ* (Ms s x)ᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
              _ = star v ⬝ᵥ ((Ms s x)ᴴ *ᵥ v) := (Matrix.dotProduct_mulVec _ _ _).symm
              _ = star v ⬝ᵥ (Ms s x *ᵥ v) := by rw [hHerm_s.eq]
          exact Complex.conj_eq_iff_im.mp hconj
        rw [Complex.pos_iff]
        exact ⟨hre, him.symm⟩
      have hMs_inv_cont (x : EuclideanSpace ℝ (Fin (2 * n))) (hx : x ∈ ball x₀ R) (p q : Fin n) :
          ContinuousOn (fun s : ℝ ↦ (Ms s x)⁻¹ p q) (Set.uIcc (0 : ℝ) 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        have hM_c : Continuous (fun s : ℝ ↦ Ms s x) := by
          refine continuous_matrix fun r c ↦ ?_
          change Continuous
            (fun s : ℝ ↦ ((1 - s : ℝ) : ℂ) * M x r c + (s : ℂ) * M (x + h • e) r c)
          fun_prop
        have hdet_c : Continuous (fun s : ℝ ↦ (Ms s x).det) :=
          (contDiff_det (n := n)).continuous.comp hM_c
        have hadj_c : Continuous (fun s : ℝ ↦ (Ms s x).adjugate p q) := by
          have hfn : (fun s : ℝ ↦ (Ms s x).adjugate p q) =
              fun s ↦ (Matrix.of fun r c ↦
                if r = q then Pi.single (M := fun _ : Fin n ↦ ℂ) p (1 : ℂ) c
                else Ms s x r c).det := by
            funext s; rw [Matrix.adjugate_apply]
            congr 1; ext r c; by_cases hr : r = q
            · subst hr; simp [Matrix.updateRow_self]
            · simp [hr]
          rw [hfn]
          refine (contDiff_det (n := n)).continuous.comp ?_
          refine continuous_matrix fun r c ↦ ?_
          by_cases hr : r = q
          · simp only [hr, ↓reduceIte]; exact continuous_const
          · simp only [hr, ↓reduceIte]
            exact hM_c.matrix_elem r c
        have heq_inv : EqOn (fun s : ℝ ↦ (Ms s x)⁻¹ p q)
            (fun s : ℝ ↦ ((Ms s x).det)⁻¹ * (Ms s x).adjugate p q) (Set.Icc (0 : ℝ) 1) := by
          intro s _
          dsimp only
          rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
        refine ContinuousOn.congr ?_ heq_inv
        refine (hdet_c.continuousOn.inv₀ fun s hs ↦ ?_).mul hadj_c.continuousOn
        exact ((Matrix.isUnit_iff_isUnit_det _).mp (hMs_quad x hx s hs).1.isUnit).ne_zero
      let Ah : EuclideanSpace ℝ (Fin (2 * n)) → Matrix (Fin n) (Fin n) ℂ :=
        fun x ↦ Matrix.of fun p q ↦ ∫ s in (0 : ℝ)..1, (Ms s x)⁻¹ p q
      let ah : EuclideanSpace ℝ (Fin (2 * n)) → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
        fun x ↦ realifyHermitian (Ah x)
      -- 1. Uniform ellipticity of `ah` on `ball x₀ R`.
      have hAh_herm (x : EuclideanSpace ℝ (Fin (2 * n))) (hx : x ∈ ball x₀ R) :
          (Ah x).IsHermitian := by
        ext p q
        rw [Matrix.conjTranspose_apply, RCLike.star_def]
        dsimp only [Ah]
        simp only [Matrix.of_apply]
        have hint_qp := (hMs_inv_cont x hx q p).intervalIntegrable (μ := volume)
        have hint_pq := (hMs_inv_cont x hx p q).intervalIntegrable (μ := volume)
        apply Complex.ext
        · rw [Complex.conj_re]
          have h1 := Complex.reCLM.intervalIntegral_comp_comm hint_qp
          have h2 := Complex.reCLM.intervalIntegral_comp_comm hint_pq
          change Complex.reCLM (∫ s in (0 : ℝ)..1, (Ms s x)⁻¹ q p) =
            Complex.reCLM (∫ s in (0 : ℝ)..1, (Ms s x)⁻¹ p q)
          rw [← h1, ← h2]
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [Set.uIcc_of_le zero_le_one] at hs
          have hinv_h : ((Ms s x)⁻¹).IsHermitian :=
            (posDef_inv_quadForm_bounds hlam_M (hMs_quad x hx s hs).1
              (hMs_quad x hx s hs).2).1.isHermitian
          have he := congrArg Complex.re (congrFun (congrFun hinv_h.eq p) q)
          simpa [Matrix.conjTranspose_apply] using he
        · rw [Complex.conj_im]
          have h1 := Complex.imCLM.intervalIntegral_comp_comm hint_qp
          have h2 := Complex.imCLM.intervalIntegral_comp_comm hint_pq
          change -(Complex.imCLM (∫ s in (0 : ℝ)..1, (Ms s x)⁻¹ q p)) =
            Complex.imCLM (∫ s in (0 : ℝ)..1, (Ms s x)⁻¹ p q)
          rw [← h1, ← h2, ← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [Set.uIcc_of_le zero_le_one] at hs
          have hinv_h : ((Ms s x)⁻¹).IsHermitian :=
            (posDef_inv_quadForm_bounds hlam_M (hMs_quad x hx s hs).1
              (hMs_quad x hx s hs).2).1.isHermitian
          have he := congrArg Complex.im (congrFun (congrFun hinv_h.eq p) q)
          simpa [Matrix.conjTranspose_apply] using he
      have hellip_ah : UniformlyEllipticOn (ball x₀ R) ah Lam_M⁻¹ lam_M⁻¹ := by
        refine uniformlyEllipticOn_realifyHermitian (inv_pos.mpr hLam_M)
          (inv_anti₀ hlam_M hlam_le) hAh_herm fun x hx z ↦ ?_
        have hint_term (p q : Fin n) :
            IntervalIntegrable (fun s : ℝ ↦ (star (z p) * (Ms s x)⁻¹ p q * z q).re)
              volume 0 1 := by
          let L : ℂ →L[ℝ] ℝ := Complex.reCLM.comp
            ((ContinuousLinearMap.mul ℝ ℂ (star (z p))).comp
              ((ContinuousLinearMap.mul ℝ ℂ).flip (z q)))
          have hL_eq : (fun s : ℝ ↦ (star (z p) * (Ms s x)⁻¹ p q * z q).re) =
              L ∘ (fun s : ℝ ↦ (Ms s x)⁻¹ p q) := by
            funext s; simp [L, mul_assoc]; ring
          rw [hL_eq]
          exact (L.continuous.comp_continuousOn (hMs_inv_cont x hx p q)).intervalIntegrable
        have hint_row (p : Fin n) :
            IntervalIntegrable (fun s : ℝ ↦ ∑ q : Fin n, (star (z p) * (Ms s x)⁻¹ p q * z q).re)
              volume 0 1 := by
          have h := IntervalIntegrable.sum Finset.univ fun q _ ↦ hint_term p q
          convert h using 1; ext s; simp [Finset.sum_apply]
        have hq_int : (star z ⬝ᵥ (Ah x *ᵥ z)).re =
            ∫ s in (0 : ℝ)..1, (star z ⬝ᵥ ((Ms s x)⁻¹ *ᵥ z)).re := by
          have hexp (B : Matrix (Fin n) (Fin n) ℂ) :
              (star z ⬝ᵥ (B *ᵥ z)).re =
                ∑ p : Fin n, ∑ q : Fin n, (star (z p) * B p q * z q).re := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
              Complex.re_sum, mul_assoc]
          rw [hexp (Ah x)]
          simp_rw [hexp]
          rw [intervalIntegral.integral_finsetSum fun p _ ↦ hint_row p]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [intervalIntegral.integral_finsetSum fun q _ ↦ hint_term p q]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          let L : ℂ →L[ℝ] ℝ := Complex.reCLM.comp
            (ContinuousLinearMap.mul ℝ ℂ (star (z p) * z q))
          have hL := L.intervalIntegral_comp_comm
            ((hMs_inv_cont x hx p q).intervalIntegrable (μ := volume))
          have hL1 : (star (z p) * Ah x p q * z q).re =
              L (∫ s in (0 : ℝ)..1, (Ms s x)⁻¹ p q) := by
            dsimp only [Ah, L]; simp only [Matrix.of_apply, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.mul_apply', Complex.reCLM_apply]
            congr 1; ring
          have hL2 : (∫ s in (0 : ℝ)..1, L ((Ms s x)⁻¹ p q)) =
              ∫ s in (0 : ℝ)..1, (star (z p) * (Ms s x)⁻¹ p q * z q).re := by
            refine intervalIntegral.integral_congr fun s _ ↦ ?_
            dsimp only [L]; simp only [ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.mul_apply', Complex.reCLM_apply]
            congr 1; ring
          rw [hL1, ← hL, hL2]
        rw [hq_int]
        have hint_q : IntervalIntegrable (fun s : ℝ ↦ (star z ⬝ᵥ ((Ms s x)⁻¹ *ᵥ z)).re)
            volume 0 1 := by
          have hexp : (fun s : ℝ ↦ (star z ⬝ᵥ ((Ms s x)⁻¹ *ᵥ z)).re) =
              fun s ↦ ∑ p : Fin n, ∑ q : Fin n, (star (z p) * (Ms s x)⁻¹ p q * z q).re := by
            funext s
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
              Complex.re_sum, mul_assoc]
          rw [hexp]
          have h := IntervalIntegrable.sum Finset.univ fun p _ ↦ hint_row p
          convert h using 1; ext s; simp [Finset.sum_apply]
        constructor
        · have h1 := intervalIntegral.integral_mono_on zero_le_one
            intervalIntegrable_const hint_q fun s hs ↦
              ((posDef_inv_quadForm_bounds hlam_M (hMs_quad x hx s hs).1
                (hMs_quad x hx s hs).2).2 z).1
          simpa using h1
        · have h1 := intervalIntegral.integral_mono_on zero_le_one
            hint_q intervalIntegrable_const fun s hs ↦
              ((posDef_inv_quadForm_bounds hlam_M (hMs_quad x hx s hs).1
                (hMs_quad x hx s hs).2).2 z).2
          simpa using h1
      -- 2. Uniform entrywise bound and `α`-Hölder bound on `Ah` and `ah` on `ball x₀ R`.
      have hAh_bdd (x : EuclideanSpace ℝ (Fin (2 * n))) (hx : x ∈ ball x₀ R) (p q : Fin n) :
          ‖Ah x p q‖ ≤ L_inv := by
        dsimp only [Ah]
        simp only [Matrix.of_apply]
        have hbd : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖(Ms s x)⁻¹ p q‖ ≤ L_inv := by
          intro s hs
          have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by
            simpa [Set.uIcc_of_le zero_le_one] using Set.uIoc_subset_uIcc hs
          have hinv := posDef_inv_quadForm_bounds hlam_M (hMs_quad x hx s hs').1
            (hMs_quad x hx s hs').2
          refine norm_entry_le_of_posDef_quadForm hinv.1.isHermitian (by positivity)
            (fun v ↦ ?_) p q
          have hv_nn : 0 ≤ (star v ⬝ᵥ v).re := by
            rw [dotProduct_star_self_re_eq_norm_sq]; positivity
          exact ⟨le_trans (mul_nonneg (inv_nonneg.mpr hLam_M.le) hv_nn) (hinv.2 v).1, (hinv.2 v).2⟩
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
        simpa [abs_of_nonneg zero_le_one] using h1
      have hAh_hol (p q : Fin n) : HolderOnWith K_A α (fun x ↦ Ah x p q) (ball x₀ R) := by
        rw [holderOnWith_iff_dist_le]
        intro x hx y hy
        dsimp only [Ah]
        simp only [Matrix.of_apply]
        rw [dist_eq_norm, ← intervalIntegral.integral_sub (hMs_inv_cont x hx p q).intervalIntegrable
          (hMs_inv_cont y hy p q).intervalIntegrable]
        have hbd : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
            ‖(Ms s x)⁻¹ p q - (Ms s y)⁻¹ p q‖ ≤ (K_A : ℝ) * dist x y ^ (α : ℝ) := by
          intro s hs
          have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by
            simpa [Set.uIcc_of_le zero_le_one] using Set.uIoc_subset_uIcc hs
          have hMs_hol (r c : Fin n) : HolderOnWith C_M α (fun z ↦ Ms s z r c) (ball x₀ R) := by
            rw [holderOnWith_iff_dist_le]
            intro z₁ hz₁ z₂ hz₂
            have h1 := (holderOnWith_iff_dist_le.mp (hM_hol r c)) z₁
              (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hz₁) z₂
              (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hz₂)
            have h2 := (holderOnWith_iff_dist_le.mp (hM_hol r c)) (z₁ + h • e) (hx_shift z₁ hz₁)
              (z₂ + h • e) (hx_shift z₂ hz₂)
            rw [dist_eq_norm] at h1 h2 ⊢
            have hds : dist (z₁ + h • e) (z₂ + h • e) = dist z₁ z₂ := by simp [dist_eq_norm]
            rw [hds] at h2
            have heq_sub : Ms s z₁ r c - Ms s z₂ r c =
                ((1 - s : ℝ) : ℂ) * (M z₁ r c - M z₂ r c) +
                  (s : ℂ) * (M (z₁ + h • e) r c - M (z₂ + h • e) r c) := by
              simp only [Ms, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
            rw [heq_sub]
            calc ‖((1 - s : ℝ) : ℂ) * (M z₁ r c - M z₂ r c) +
                    (s : ℂ) * (M (z₁ + h • e) r c - M (z₂ + h • e) r c)‖
                ≤ ‖((1 - s : ℝ) : ℂ) * (M z₁ r c - M z₂ r c)‖ +
                    ‖(s : ℂ) * (M (z₁ + h • e) r c - M (z₂ + h • e) r c)‖ := norm_add_le _ _
              _ = (1 - s) * ‖M z₁ r c - M z₂ r c‖ +
                    s * ‖M (z₁ + h • e) r c - M (z₂ + h • e) r c‖ := by
                    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs'.2),
                      abs_of_nonneg hs'.1]
              _ ≤ (1 - s) * ((C_M : ℝ) * dist z₁ z₂ ^ (α : ℝ)) +
                    s * ((C_M : ℝ) * dist z₁ z₂ ^ (α : ℝ)) := by
                    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs'.2
                    have hs0 : 0 ≤ s := hs'.1
                    gcongr
              _ = (C_M : ℝ) * dist z₁ z₂ ^ (α : ℝ) := by ring
          have hinv_s := holderOnWith_matrix_inv_complex hL_inv_nn
            (fun z hz ↦ (hMs_quad z hz s hs').1.isUnit)
            (fun z hz r c ↦ by
              have hinv := posDef_inv_quadForm_bounds hlam_M (hMs_quad z hz s hs').1
                (hMs_quad z hz s hs').2
              refine norm_entry_le_of_posDef_quadForm hinv.1.isHermitian (by positivity)
                (fun v ↦ ?_) r c
              have hv_nn : 0 ≤ (star v ⬝ᵥ v).re := by
                rw [dotProduct_star_self_re_eq_norm_sq]; positivity
              exact ⟨le_trans (mul_nonneg (inv_nonneg.mpr hLam_M.le) hv_nn) (hinv.2 v).1,
                (hinv.2 v).2⟩)
            hMs_hol p q
          have hinv_le := (holderOnWith_iff_dist_le.mp hinv_s) x hx y hy
          rw [dist_eq_norm] at hinv_le
          exact hinv_le
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
        simpa [abs_of_nonneg zero_le_one] using h1
      have hah_hol (a b : Fin (2 * n)) : HolderOnWith K_A α (fun x ↦ ah x a b) (ball x₀ R) := by
        rw [holderOnWith_iff_dist_le]
        intro x hx y hy
        dsimp only [ah]
        rw [realifyHermitian_apply, realifyHermitian_apply]
        by_cases ha : a.1 < n <;> by_cases hb : b.1 < n <;> simp only [ha, hb, ↓reduceDIte]
        · have h1 := (holderOnWith_iff_dist_le.mp (hAh_hol ⟨a.1, ha⟩ ⟨b.1, hb⟩)) x hx y hy
          rw [dist_eq_norm] at h1
          rw [Real.dist_eq]
          exact (Complex.abs_re_le_norm (Ah x ⟨a.1, ha⟩ ⟨b.1, hb⟩ - Ah y ⟨a.1, ha⟩ ⟨b.1, hb⟩)).trans
            (by simpa using h1)
        · have h1 := (holderOnWith_iff_dist_le.mp
            (hAh_hol ⟨a.1, ha⟩ ⟨b.1 - n, by omega⟩)) x hx y hy
          rw [dist_eq_norm] at h1
          rw [Real.dist_eq]
          have hneg : |-(Ah x ⟨a.1, ha⟩ ⟨b.1 - n, by omega⟩).im -
              -(Ah y ⟨a.1, ha⟩ ⟨b.1 - n, by omega⟩).im| =
              |(Ah x ⟨a.1, ha⟩ ⟨b.1 - n, by omega⟩ - Ah y ⟨a.1, ha⟩ ⟨b.1 - n, by omega⟩).im| := by
            rw [Complex.sub_im, neg_sub_neg, abs_sub_comm]
          rw [hneg]
          exact (Complex.abs_im_le_norm _).trans h1
        · have h1 := (holderOnWith_iff_dist_le.mp
            (hAh_hol ⟨a.1 - n, by omega⟩ ⟨b.1, hb⟩)) x hx y hy
          rw [dist_eq_norm] at h1
          rw [Real.dist_eq]
          exact (Complex.abs_im_le_norm (Ah x ⟨a.1 - n, by omega⟩ ⟨b.1, hb⟩ -
            Ah y ⟨a.1 - n, by omega⟩ ⟨b.1, hb⟩)).trans (by simpa using h1)
        · have h1 := (holderOnWith_iff_dist_le.mp
            (hAh_hol ⟨a.1 - n, by omega⟩ ⟨b.1 - n, by omega⟩)) x hx y hy
          rw [dist_eq_norm] at h1
          rw [Real.dist_eq]
          exact (Complex.abs_re_le_norm (Ah x ⟨a.1 - n, by omega⟩ ⟨b.1 - n, by omega⟩ -
            Ah y ⟨a.1 - n, by omega⟩ ⟨b.1 - n, by omega⟩)).trans (by simpa using h1)
      -- 3. Difference-quotient PDE identity and uniform `α`-Hölder bound on its RHS.
      refine ⟨ah, hellip_ah, hah_hol, ?_⟩
      have hΔu := holderOnWith_diffQuot_of_holderOnWith_fderiv hU hR hcl2R_sub he_norm
        ((isCkHolderOn_succ.mp hu_reg).1.of_le (by norm_num))
        (fun x hx ↦ (ContinuousLinearMap.le_opNorm (fderiv ℝ u x) e).trans
          ((mul_le_of_le_one_right (norm_nonneg _) he_norm).trans
            ((hM₁_raw x hx).trans (le_max_left M₁_raw 0))))
        hK_u_der hh_ne hh_leR
      have hΔf := holderOnWith_diffQuot_of_holderOnWith_fderiv hU hR hcl2R_sub he_norm
        (isCkHolderOn_succ.mp hf_reg1).1 hM_f_der hK_f_der hh_ne hh_leR
      have hΔlG := holderOnWith_diffQuot_of_holderOnWith_fderiv hU hR hcl2R_sub he_norm
        (isCkHolderOn_succ.mp hlogG_reg1).1 hM_lG_der hK_lG_der hh_ne hh_leR
      have hΔG (p q : Fin n) := holderOnWith_diffQuot_of_holderOnWith_fderiv hU hR hcl2R_sub he_norm
        (isCkHolderOn_succ.mp (hG_reg1 p q)).1 (hM_G_der p q) (hK_G_der p q) hh_ne hh_leR
      have hrhs_eq : EqOn
          (fun x ↦ ∑ i, ∑ j, ah x i j •
            fderiv ℝ (fderiv ℝ (fun y ↦ h⁻¹ * (u (y + h • e) - u y))) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
          (fun x ↦ 2 * (lam * (h⁻¹ * (u (x + h • e) - u x)) +
              h⁻¹ * (f_rhs (x + h • e) - f_rhs x) +
              h⁻¹ * (Real.log (G (x + h • e)).det.re - Real.log (G x).det.re) -
              ∑ p : Fin n, ∑ q : Fin n,
                (Ah x p q * (h⁻¹ • (G (x + h • e) q p - G x q p))).re))
          (ball x₀ R) := by
        intro x hx
        have hx_U : x ∈ U := hball2R_sub (ball_subset_ball (by linarith) hx)
        have hxh_U : x + h • e ∈ U := hcl2R_sub (hx_shift x hx)
        -- FTC for `s ↦ Real.log (Ms s x).det.re` on `[0, 1]`.
        have hftc_log :
            Real.log (M (x + h • e)).det.re - Real.log (M x).det.re =
              ((Ah x * (M (x + h • e) - M x)).trace).re := by
          have hder : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
              HasDerivAt (fun t : ℝ ↦ Real.log (Ms t x).det.re)
                ((((Ms s x)⁻¹ * (M (x + h • e) - M x)).trace).re) s := by
            intro s hs
            rw [Set.uIcc_of_le zero_le_one] at hs
            refine hasDerivAt_log_det_re (hMs_quad x hx s hs).1 fun p q ↦ ?_
            have h1 : HasDerivAt (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ)) ((-1 : ℝ) : ℂ) s := by
              have h1' : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1 : ℝ) s := by
                simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
              exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1'
            have h2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) ((1 : ℝ) : ℂ) s :=
              Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)
            have h3 := (h1.mul_const (M x p q)).add (h2.mul_const (M (x + h • e) p q))
            convert h3 using 1
            · funext t; simp [Ms]
            · simp [Matrix.sub_apply]; ring
          have hint_t (p q : Fin n) : IntervalIntegrable
              (fun s : ℝ ↦ ((Ms s x)⁻¹ p q * (M (x + h • e) q p - M x q p)).re) volume 0 1 := by
            let L : ℂ →L[ℝ] ℝ := Complex.reCLM.comp
              (ContinuousLinearMap.mul ℝ ℂ (M (x + h • e) q p - M x q p))
            have hL_eq : (fun s : ℝ ↦ ((Ms s x)⁻¹ p q * (M (x + h • e) q p - M x q p)).re) =
                L ∘ (fun s : ℝ ↦ (Ms s x)⁻¹ p q) := by
              funext s
              dsimp only [L, Function.comp_def]
              simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
                ContinuousLinearMap.mul_apply']
              congr 1; exact mul_comm _ _
            rw [hL_eq]
            exact (L.continuous.comp_continuousOn (hMs_inv_cont x hx p q)).intervalIntegrable
          have hint_t_row (p : Fin n) : IntervalIntegrable
              (fun s : ℝ ↦ ∑ q : Fin n, ((Ms s x)⁻¹ p q * (M (x + h • e) q p - M x q p)).re)
              volume 0 1 := by
            have h := IntervalIntegrable.sum Finset.univ fun q _ ↦ hint_t p q
            convert h using 1; ext s; simp [Finset.sum_apply]
          have hint : IntervalIntegrable
              (fun s : ℝ ↦ (((Ms s x)⁻¹ * (M (x + h • e) - M x)).trace).re) volume 0 1 := by
            have hexp : (fun s : ℝ ↦ (((Ms s x)⁻¹ * (M (x + h • e) - M x)).trace).re) =
                fun s ↦ ∑ p : Fin n, ∑ q : Fin n,
                  ((Ms s x)⁻¹ p q * (M (x + h • e) q p - M x q p)).re := by
              funext s
              simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply,
                Complex.re_sum]
            rw [hexp]
            have h := IntervalIntegrable.sum Finset.univ fun p _ ↦ hint_t_row p
            convert h using 1; ext s; simp [Finset.sum_apply]
          have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
          have hMs1 : Ms 1 x = M (x + h • e) := by simp [Ms]
          have hMs0 : Ms 0 x = M x := by simp [Ms]
          rw [hMs1, hMs0] at hres
          rw [← hres]
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply,
            Complex.re_sum]
          rw [intervalIntegral.integral_finsetSum fun p _ ↦ hint_t_row p]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [intervalIntegral.integral_finsetSum fun q _ ↦ hint_t p q]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          let L : ℂ →L[ℝ] ℝ := Complex.reCLM.comp
            (ContinuousLinearMap.mul ℝ ℂ (M (x + h • e) q p - M x q p))
          have hL := L.intervalIntegral_comp_comm
            ((hMs_inv_cont x hx p q).intervalIntegrable (μ := volume))
          have hL1 : (fun s : ℝ ↦ ((Ms s x)⁻¹ p q * (M (x + h • e) q p - M x q p)).re) =
              fun s ↦ L ((Ms s x)⁻¹ p q) := by
            funext s
            dsimp only [L]
            simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
              ContinuousLinearMap.mul_apply']
            congr 1; exact mul_comm _ _
          have hL2 : ((∫ s in (0 : ℝ)..1, (Ms s x)⁻¹ p q) *
              (M (x + h • e) q p - M x q p)).re =
              L (∫ s in (0 : ℝ)..1, (Ms s x)⁻¹ p q) := by
            dsimp only [L]
            simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
              ContinuousLinearMap.mul_apply']
            congr 1; exact mul_comm _ _
          dsimp only [Ah, Matrix.of_apply]
          rw [hL1, hL2]
          exact hL
        -- Relate `realifyLeviMatrix w_h x` to `h⁻¹ • (M (x + h • e) - M x) - Δ_h G x`.
        have hw_cd2_at : ContDiffAt ℝ 2 (fun y ↦ h⁻¹ * (u (y + h • e) - u y)) x := by
          have h1 : ContDiffAt ℝ 2 (fun y ↦ u (y + h • e)) x :=
            (hu_cd2.contDiffAt (hU.mem_nhds hxh_U)).comp x
              (contDiffAt_id.add contDiffAt_const)
          exact contDiffAt_const.mul (h1.sub (hu_cd2.contDiffAt (hU.mem_nhds hx_U)))
        have htrace_w := sum_realifyHermitian_fderiv_fderiv_eq_four_trace_realifyLeviMatrix
          (Ah x) hw_cd2_at
        have hlevi_w : realifyLeviMatrix (fun y ↦ h⁻¹ * (u (y + h • e) - u y)) x =
            (h⁻¹ : ℝ) • (realifyLeviMatrix u (x + h • e) - realifyLeviMatrix u x) := by
          ext p q
          rw [realifyLeviMatrix_apply hw_cd2_at, Matrix.smul_apply, Matrix.sub_apply,
            realifyLeviMatrix_apply (hu_cd2.contDiffAt (hU.mem_nhds hxh_U)),
            realifyLeviMatrix_apply (hu_cd2.contDiffAt (hU.mem_nhds hx_U))]
          have hd2 := fderiv_fderiv_diffQuot_real hU hu_cd2 hx_U hxh_U (e := e) (h := h)
          simp only [hd2, smul_apply, sub_apply, smul_eq_mul, Complex.real_smul]
          apply Complex.ext <;> simp <;> ring
        have hlog_eq (y : EuclideanSpace ℝ (Fin (2 * n))) (hy : y ∈ U) :
            Real.log (M y).det.re = lam * u y + f_rhs y + Real.log (G y).det.re := by
          change Real.log (G y + (2 : ℂ) • realifyLeviMatrix u y).det.re = _
          rw [heq y hy, Real.log_mul (Real.exp_pos _).ne'
            (det_re_pos_of_posDef (hG_pos y hy)).ne', Real.log_exp]
        have hdiff_M : (h⁻¹ : ℝ) • (M (x + h • e) - M x) =
            (h⁻¹ : ℝ) • (G (x + h • e) - G x) +
              (2 : ℂ) • realifyLeviMatrix (fun y ↦ h⁻¹ * (u (y + h • e) - u y)) x := by
          rw [hlevi_w]
          ext p q
          simp only [M, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
            Complex.real_smul, smul_eq_mul]
          ring
        have htr_split : ((Ah x * ((h⁻¹ : ℝ) • (M (x + h • e) - M x))).trace).re =
            (∑ p : Fin n, ∑ q : Fin n,
              (Ah x p q * (h⁻¹ • (G (x + h • e) q p - G x q p))).re) +
            2 * ((Ah x * realifyLeviMatrix (fun y ↦ h⁻¹ * (u (y + h • e) - u y)) x).trace).re := by
          rw [hdiff_M, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
          congr 1
          · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.smul_apply,
              Matrix.sub_apply, Complex.re_sum]
          · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
            simp [Complex.mul_re]
        have htr_lhs : ((Ah x * ((h⁻¹ : ℝ) • (M (x + h • e) - M x))).trace).re =
            h⁻¹ * (Real.log (M (x + h • e)).det.re - Real.log (M x).det.re) := by
          rw [hftc_log]
          have hsm : Ah x * ((h⁻¹ : ℝ) • (M (x + h • e) - M x)) =
              ((h⁻¹ : ℝ) : ℂ) • (Ah x * (M (x + h • e) - M x)) := by
            ext p q
            simp only [Matrix.mul_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
          rw [hsm, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
        have hlog_diff : h⁻¹ * (Real.log (M (x + h • e)).det.re - Real.log (M x).det.re) =
            lam * (h⁻¹ * (u (x + h • e) - u x)) + h⁻¹ * (f_rhs (x + h • e) - f_rhs x) +
              h⁻¹ * (Real.log (G (x + h • e)).det.re - Real.log (G x).det.re) := by
          rw [hlog_eq (x + h • e) hxh_U, hlog_eq x hx_U]
          ring
        change ∑ i, ∑ j, ah x i j *
          fderiv ℝ (fderiv ℝ (fun y ↦ h⁻¹ * (u (y + h • e) - u y))) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = _
        dsimp only [ah]
        rw [htrace_w]
        linarith
      -- Show the RHS has `HolderOnWith Kf_tot α` on `ball x₀ R`.
      have hAG_term_hol (p q : Fin n) :
          HolderOnWith (L_inv.toNNReal * K_G_der q p + (M_G_der q p).toNNReal * K_A) α
            (fun x ↦ (Ah x p q * (h⁻¹ • (G (x + h • e) q p - G x q p))).re) (ball x₀ R) := by
        rw [holderOnWith_iff_dist_le]
        intro x hx y hy
        rw [Real.dist_eq, ← Complex.sub_re]
        have h1 := (holderOnWith_iff_dist_le.mp (hAh_hol p q)) x hx y hy
        have h2 := (holderOnWith_iff_dist_le.mp ((hΔG q p).2.2.mono ball_subset_closedBall))
          x hx y hy
        rw [dist_eq_norm] at h1 h2
        have hA_b := hAh_bdd x hx p q
        have hG_b := (hΔG q p).2.1 y (ball_subset_closedBall hy)
        refine (Complex.abs_re_le_norm _).trans ?_
        have hsplit : Ah x p q * (h⁻¹ • (G (x + h • e) q p - G x q p)) -
            Ah y p q * (h⁻¹ • (G (y + h • e) q p - G y q p)) =
            Ah x p q * ((h⁻¹ • (G (x + h • e) q p - G x q p)) -
              (h⁻¹ • (G (y + h • e) q p - G y q p))) +
            (Ah x p q - Ah y p q) * (h⁻¹ • (G (y + h • e) q p - G y q p)) := by ring
        rw [hsplit]
        calc ‖Ah x p q * ((h⁻¹ • (G (x + h • e) q p - G x q p)) -
                (h⁻¹ • (G (y + h • e) q p - G y q p))) +
              (Ah x p q - Ah y p q) * (h⁻¹ • (G (y + h • e) q p - G y q p))‖
            ≤ ‖Ah x p q‖ * ‖(h⁻¹ • (G (x + h • e) q p - G x q p)) -
                (h⁻¹ • (G (y + h • e) q p - G y q p))‖ +
              ‖Ah x p q - Ah y p q‖ * ‖h⁻¹ • (G (y + h • e) q p - G y q p)‖ :=
                (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
          _ ≤ L_inv * ((K_G_der q p : ℝ) * dist x y ^ (α : ℝ)) +
              ((K_A : ℝ) * dist x y ^ (α : ℝ)) * (M_G_der q p) := by gcongr
          _ = ((L_inv.toNNReal * K_G_der q p + (M_G_der q p).toNNReal * K_A : ℝ≥0) : ℝ) *
                dist x y ^ (α : ℝ) := by
                push_cast
                rw [Real.coe_toNNReal L_inv hL_inv_nn,
                  Real.coe_toNNReal (M_G_der q p) (hM_G_der_nn q p)]
                ring
      have hAG_hol : HolderOnWith K_AG α
          (fun x ↦ ∑ p : Fin n, ∑ q : Fin n,
            (Ah x p q * (h⁻¹ • (G (x + h • e) q p - G x q p))).re) (ball x₀ R) :=
        holderOnWith_finset_sum_real Finset.univ _ _ fun p _ ↦
          holderOnWith_finset_sum_real Finset.univ _ _ fun q _ ↦ hAG_term_hol p q
      have hlam_u_hol : HolderOnWith (|lam|.toNNReal * K_u_der) α
          (fun x ↦ lam * (h⁻¹ * (u (x + h • e) - u x))) (ball x₀ R) := by
        rw [holderOnWith_iff_dist_le]
        intro x hx y hy
        have h1 := (holderOnWith_iff_dist_le.mp (hΔu.2.2.mono ball_subset_closedBall)) x hx y hy
        rw [Real.dist_eq] at h1 ⊢
        rw [← mul_sub, abs_mul, NNReal.coe_mul, Real.coe_toNNReal _ (abs_nonneg lam), mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 (abs_nonneg lam)
      have hinner_hol : HolderOnWith (|lam|.toNNReal * K_u_der + K_f_der + K_lG_der + K_AG) α
          (fun x ↦ lam * (h⁻¹ * (u (x + h • e) - u x)) +
              h⁻¹ * (f_rhs (x + h • e) - f_rhs x) +
              h⁻¹ * (Real.log (G (x + h • e)).det.re - Real.log (G x).det.re) -
              ∑ p : Fin n, ∑ q : Fin n,
                (Ah x p q * (h⁻¹ • (G (x + h • e) q p - G x q p))).re) (ball x₀ R) :=
        holderOnWith_sub_real
          (holderOnWith_add_real
            (holderOnWith_add_real hlam_u_hol (hΔf.2.2.mono ball_subset_closedBall))
            (hΔlG.2.2.mono ball_subset_closedBall))
          hAG_hol
      have hfull_hol : HolderOnWith Kf_tot α
          (fun x ↦ 2 * (lam * (h⁻¹ * (u (x + h • e) - u x)) +
              h⁻¹ * (f_rhs (x + h • e) - f_rhs x) +
              h⁻¹ * (Real.log (G (x + h • e)).det.re - Real.log (G x).det.re) -
              ∑ p : Fin n, ∑ q : Fin n,
                (Ah x p q * (h⁻¹ • (G (x + h • e) q p - G x q p))).re)) (ball x₀ R) := by
        rw [holderOnWith_iff_dist_le]
        intro x hx y hy
        have h1 := (holderOnWith_iff_dist_le.mp hinner_hol) x hx y hy
        rw [Real.dist_eq] at h1 ⊢
        rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        dsimp only [Kf_tot]
        push_cast
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      exact holderOnWith_iff_dist_le.mpr fun x hx y hy ↦
        (congrArg₂ dist (hrhs_eq hx) (hrhs_eq hy)).trans_le
          ((holderOnWith_iff_dist_le.mp hfull_hol) x hx y hy)
  refine ⟨R / 4, by positivity, (ball_subset_ball (by linarith)).trans hball2R_sub, hres.1, ?_⟩
  exact hres.2

/-- Inductive nonlinear bootstrap step `C^{m + 3, α} → C^{m + 4, α}` by differentiating the complex
Monge–Ampère equation and applying linear elliptic Schauder regularity. -/
private theorem isCkHolderOn_add_four_of_mongeAmpere
    {n m : ℕ} (hn1 : 1 ≤ n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {U : Set (EuclideanSpace ℝ (Fin (2 * n)))} (hU : IsOpen U)
    {G : EuclideanSpace ℝ (Fin (2 * n)) → Matrix (Fin n) (Fin n) ℂ}
    {f_rhs u : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} {lam : ℝ}
    (hG_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U)
    (hG_pos : ∀ x ∈ U, (G x).PosDef)
    (hf_smooth : ContDiffOn ℝ ∞ f_rhs U)
    (hlogG_smooth : ContDiffOn ℝ ∞ (fun x ↦ Real.log (G x).det.re) U)
    (hM_pos : ∀ x ∈ U, (G x + (2 : ℂ) • realifyLeviMatrix u x).PosDef)
    (hellip : ∀ x₀ ∈ U, ∃ r > 0, ∃ lam₀ Lam₀ : ℝ, ball x₀ r ⊆ U ∧
      UniformlyEllipticOn (ball x₀ r)
        (fun x ↦ realifyHermitian (G x + (2 : ℂ) • realifyLeviMatrix u x)⁻¹) lam₀ Lam₀)
    (heq : ∀ x ∈ U, (G x + (2 : ℂ) • realifyLeviMatrix u x).det.re =
      Real.exp (lam * u x + f_rhs x) * (G x).det.re)
    (hu_m3 : IsCkHolderOn α U (m + 3) u) :
    IsCkHolderOn α U (m + 4) u := by
  have hd : 1 ≤ 2 * n := by omega
  have hα_le1 : α ≤ 1 := hα1.le
  let M : EuclideanSpace ℝ (Fin (2 * n)) → Matrix (Fin n) (Fin n) ℂ :=
    fun x ↦ G x + (2 : ℂ) • realifyLeviMatrix u x
  have hu_cd3 : ContDiffOn ℝ 3 u U :=
    (hu_m3.of_le hU hα hα_le1 (by omega : 3 ≤ m + 3)).contDiffOn hU
  refine isCkHolderOn_succ_of_basis_fderiv hU hα hα_le1
    (isCkHolderOn_succ.mp hu_m3).1 fun k ↦ ?_
  set e : EuclideanSpace ℝ (Fin (2 * n)) := EuclideanSpace.single k (1 : ℝ)
  -- Regularity of `M` and `M⁻¹` at order `m + 1`.
  have hM_m1 (p q : Fin n) : IsCkHolderOn α U (m + 1) (fun x ↦ M x p q) :=
    (isCkHolderOn_of_contDiffOn_infty hU hα hα_le1 (hG_smooth p q) (m + 1)).add hU
      ((isCkHolderOn_realifyLeviMatrix hU hα hα_le1 hu_m3 p q).clm_comp hU
        (ContinuousLinearMap.mul ℝ ℂ (2 : ℂ)))
  have hMinv_m1 (p q : Fin n) : IsCkHolderOn α U (m + 1) (fun x ↦ (M x)⁻¹ p q) :=
    IsCkHolderOn.matrix_inv hU hα hα_le1 hM_m1
      (fun x hx ↦ ((Matrix.isUnit_iff_isUnit_det _).mp (hM_pos x hx).isUnit).ne_zero) p q
  have ha_m1 (i j : Fin (2 * n)) :
      IsCkHolderOn α U (m + 1) (fun x ↦ realifyHermitian (M x)⁻¹ i j) := by
    have hfn : (fun x ↦ realifyHermitian (M x)⁻¹ i j) =
        if hi : i.1 < n then
          if hj : j.1 < n then fun x ↦ ((M x)⁻¹ ⟨i.1, hi⟩ ⟨j.1, hj⟩).re
          else fun x ↦ -((M x)⁻¹ ⟨i.1, hi⟩ ⟨j.1 - n, by omega⟩).im
        else
          if hj : j.1 < n then fun x ↦ ((M x)⁻¹ ⟨i.1 - n, by omega⟩ ⟨j.1, hj⟩).im
          else fun x ↦ ((M x)⁻¹ ⟨i.1 - n, by omega⟩ ⟨j.1 - n, by omega⟩).re := by
      funext x; rw [realifyHermitian_apply]; split_ifs <;> rfl
    rw [hfn]
    split_ifs
    · exact (hMinv_m1 _ _).clm_comp hU Complex.reCLM
    · exact ((hMinv_m1 _ _).clm_comp hU Complex.imCLM).neg hU
    · exact (hMinv_m1 _ _).clm_comp hU Complex.imCLM
    · exact (hMinv_m1 _ _).clm_comp hU Complex.reCLM
  -- Differentiated linear elliptic PDE for `∂_k u` on `U`.
  let rhs : EuclideanSpace ℝ (Fin (2 * n)) → ℝ := fun x ↦
    2 * (lam * fderiv ℝ u x e + fderiv ℝ f_rhs x e +
      fderiv ℝ (fun y ↦ Real.log (G y).det.re) x e -
      ∑ p : Fin n, ∑ q : Fin n,
        ((M x)⁻¹ p q * fderiv ℝ (fun y ↦ G y q p) x e).re)
  have hpde_dir : ∀ x ∈ U,
      ∑ i, ∑ j, realifyHermitian (M x)⁻¹ i j *
        fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y e)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = rhs x := by
    intro x hx
    have hG_der (p q : Fin n) :
        HasDerivAt (fun t : ℝ ↦ G (x + t • e) p q)
          (fderiv ℝ (fun y ↦ G y p q) x e) 0 :=
      hasDerivAt_comp_add_smul
        (((hG_smooth p q).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hM_der0 : HasDerivAt (fun t : ℝ ↦ Real.log (M (x + t • e)).det.re)
        (((M (x + (0 : ℝ) • e))⁻¹ * (Matrix.of (fun p q ↦ fderiv ℝ (fun y ↦ G y p q) x e) +
          (2 : ℂ) • realifyLeviMatrix (fun y ↦ fderiv ℝ u y e) x)).trace).re 0 :=
      hasDerivAt_log_det_re (by simpa only [zero_smul, add_zero] using hM_pos x hx) fun p q ↦ by
        have h1 := hG_der p q
        have h2 := (hasDerivAt_realifyLeviMatrix (e := e)
          (hu_cd3.contDiffAt (hU.mem_nhds hx)) p q).const_mul (2 : ℂ)
        change HasDerivAt
          (fun t : ℝ ↦ G (x + t • e) p q + (2 : ℂ) * realifyLeviMatrix u (x + t • e) p q)
          (fderiv ℝ (fun y ↦ G y p q) x e +
            (2 : ℂ) * realifyLeviMatrix (fun y ↦ fderiv ℝ u y e) x p q) 0
        exact h1.fun_add h2
    have hM_der : HasDerivAt (fun t : ℝ ↦ Real.log (M (x + t • e)).det.re)
        (((M x)⁻¹ * (Matrix.of (fun p q ↦ fderiv ℝ (fun y ↦ G y p q) x e) +
          (2 : ℂ) • realifyLeviMatrix (fun y ↦ fderiv ℝ u y e) x)).trace).re 0 := by
      simpa only [zero_smul, add_zero] using hM_der0
    have hRHS_der : HasDerivAt
        (fun t : ℝ ↦ lam * u (x + t • e) + f_rhs (x + t • e) +
          Real.log (G (x + t • e)).det.re)
        (lam * fderiv ℝ u x e + fderiv ℝ f_rhs x e +
          fderiv ℝ (fun y ↦ Real.log (G y).det.re) x e) 0 := by
      have hdu := (hasDerivAt_comp_add_smul (e := e)
        (((hu_cd3.contDiffAt (hU.mem_nhds hx)).differentiableAt
          (by norm_num)).hasFDerivAt)).const_mul lam
      have hdf := hasDerivAt_comp_add_smul (e := e)
        ((hf_smooth.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
      have hdlG := hasDerivAt_comp_add_smul (e := e)
        ((hlogG_smooth.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
      exact (hdu.add hdf).add hdlG
    have hev_log : (fun t : ℝ ↦ Real.log (M (x + t • e)).det.re) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ lam * u (x + t • e) + f_rhs (x + t • e) +
          Real.log (G (x + t • e)).det.re := by
      have hcont : ContinuousAt (fun t : ℝ ↦ x + t • e) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have hU_ev : U ∈ 𝓝 (x + (0 : ℝ) • e) := by
        simpa only [zero_smul, add_zero] using hU.mem_nhds hx
      filter_upwards [hcont.tendsto hU_ev] with t ht
      change Real.log (G (x + t • e) + (2 : ℂ) • realifyLeviMatrix u (x + t • e)).det.re = _
      rw [heq (x + t • e) ht, Real.log_mul (Real.exp_pos _).ne'
        (det_re_pos_of_posDef (hG_pos (x + t • e) ht)).ne', Real.log_exp]
    have hder_eq := (hM_der.congr_of_eventuallyEq hev_log.symm).unique hRHS_der
    have htr_dir := sum_realifyHermitian_fderiv_fderiv_eq_four_trace_realifyLeviMatrix
      (M x)⁻¹ (((hu_cd3.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 2)
        (by norm_num)).clm_apply (contDiffAt_const (c := e)))
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul] at hder_eq
    have htr_G : (((M x)⁻¹ * Matrix.of fun p q ↦ fderiv ℝ (fun y ↦ G y p q) x e).trace).re =
        ∑ p : Fin n, ∑ q : Fin n,
          ((M x)⁻¹ p q * fderiv ℝ (fun y ↦ G y q p) x e).re := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Complex.re_sum]
    have htr_2 : (((2 : ℂ) * ((M x)⁻¹ *
        realifyLeviMatrix (fun y ↦ fderiv ℝ u y e) x).trace)).re =
        2 * (((M x)⁻¹ * realifyLeviMatrix (fun y ↦ fderiv ℝ u y e) x).trace).re := by
      simp [Complex.mul_re]
    rw [htr_G, htr_2] at hder_eq
    dsimp only [rhs]
    rw [htr_dir]
    linarith
  -- Regularity of `rhs` at order `m + 1`.
  have hrhs_m1 : IsCkHolderOn α U (m + 1) rhs := by
    have h1 : IsCkHolderOn α U (m + 1) (fun x ↦ lam * fderiv ℝ u x e) :=
      (((isCkHolderOn_succ.mp hu_m3).2 e).of_le hU hα hα_le1 (by omega)).smul_const hU lam
    have h2 : IsCkHolderOn α U (m + 1) (fun x ↦ fderiv ℝ f_rhs x e) :=
      (isCkHolderOn_succ.mp
        (isCkHolderOn_of_contDiffOn_infty hU hα hα_le1 hf_smooth (m + 2))).2 e
    have h3 : IsCkHolderOn α U (m + 1) (fun x ↦ fderiv ℝ (fun y ↦ Real.log (G y).det.re) x e) :=
      (isCkHolderOn_succ.mp
        (isCkHolderOn_of_contDiffOn_infty hU hα hα_le1 hlogG_smooth (m + 2))).2 e
    have h4 : IsCkHolderOn α U (m + 1)
        (fun x ↦ ∑ p : Fin n, ∑ q : Fin n,
          ((M x)⁻¹ p q * fderiv ℝ (fun y ↦ G y q p) x e).re) :=
      IsCkHolderOn.finset_sum hU hα hα_le1 Finset.univ fun p _ ↦
        IsCkHolderOn.finset_sum hU hα hα_le1 Finset.univ fun q _ ↦
          ((hMinv_m1 p q).mul hU hα hα_le1
            ((isCkHolderOn_succ.mp
              (isCkHolderOn_of_contDiffOn_infty hU hα hα_le1 (hG_smooth q p) (m + 2))).2 e)
            ).clm_comp hU Complex.reCLM
    exact (((h1.add hU h2).add hU h3).sub hU h4).smul_const hU 2
  exact isCkHolderOn_add_two_of_linear_elliptic hd hα hα1 hU hellip ha_m1 hrhs_m1
    (((isCkHolderOn_succ.mp hu_m3).2 e).of_le hU hα hα_le1 (by omega)) hpde_dir

/-- **Euclidean nonlinear complex Monge–Ampère `C^{2, α} → C^∞` bootstrap**:
any `IsCkHolderOn α U 2` solution of `det(G + 2 L_u) = exp(lam * u + f_rhs) * det(G)` with
smooth `G` (`PosDef`), smooth `f_rhs`, and `PosDef` `G + 2 L_u` on an open set `U` is `C^∞` on `U`.
-/
theorem contDiffOn_infty_of_c2alpha_mongeAmpere
    {n : ℕ} (hn1 : 1 ≤ n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {U : Set (EuclideanSpace ℝ (Fin (2 * n)))} (hU : IsOpen U)
    {G : EuclideanSpace ℝ (Fin (2 * n)) → Matrix (Fin n) (Fin n) ℂ}
    {f_rhs u : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} {lam : ℝ}
    (hG_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U)
    (hG_pos : ∀ x ∈ U, (G x).PosDef)
    (hf_smooth : ContDiffOn ℝ ∞ f_rhs U)
    (hu_reg : IsCkHolderOn α U 2 u)
    (hM_pos : ∀ x ∈ U, (G x + (2 : ℂ) • realifyLeviMatrix u x).PosDef)
    (heq : ∀ x ∈ U, (G x + (2 : ℂ) • realifyLeviMatrix u x).det.re =
      Real.exp (lam * u x + f_rhs x) * (G x).det.re) :
    ContDiffOn ℝ ∞ u U := by
  have hα_le1 : α ≤ 1 := hα1.le
  let M : EuclideanSpace ℝ (Fin (2 * n)) → Matrix (Fin n) (Fin n) ℂ :=
    fun x ↦ G x + (2 : ℂ) • realifyLeviMatrix u x
  have hlogG_smooth : ContDiffOn ℝ ∞ (fun x ↦ Real.log (G x).det.re) U := by
    have hdet : ContDiffOn ℝ ∞ (fun x ↦ (G x).det) U := by
      have h1 : ContDiffOn ℝ ∞ (fun x i j ↦ G x i j) U :=
        contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ hG_smooth i j
      exact (contDiff_det (n := n)).comp_contDiffOn h1
    exact (Complex.reCLM.contDiff.comp_contDiffOn hdet).log fun x hx ↦
      (det_re_pos_of_posDef (hG_pos x hx)).ne'
  have hM_cont : ∀ p q, ContinuousOn (fun x ↦ M x p q) U := fun p q ↦
    ((isCkHolderOn_of_contDiffOn_infty hU hα hα_le1 (hG_smooth p q) 0).add hU
      ((isCkHolderOn_realifyLeviMatrix hU hα hα_le1 hu_reg p q).clm_comp hU
        (ContinuousLinearMap.mul ℝ ℂ (2 : ℂ))) |> isCkHolderOn_zero.mp).1
  have hellip : ∀ x₀ ∈ U, ∃ r > 0, ∃ lam₀ Lam₀ : ℝ, ball x₀ r ⊆ U ∧
      UniformlyEllipticOn (ball x₀ r) (fun x ↦ realifyHermitian (M x)⁻¹) lam₀ Lam₀ := by
    intro x₀ hx₀
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
    have hcl_sub : closedBall x₀ (r₀ / 2) ⊆ U :=
      (closedBall_subset_ball (by linarith)).trans hr₀_sub
    obtain ⟨lam_M, Lam_M, hlam_M, hlam_le, hM_quad⟩ :=
      exists_posDef_quadForm_bounds_of_continuousOn (isCompact_closedBall x₀ (r₀ / 2))
        (fun i j ↦ (hM_cont i j).mono hcl_sub) (fun x hx ↦ hM_pos x (hcl_sub hx))
    have hLam_M : 0 < Lam_M := lt_of_lt_of_le hlam_M hlam_le
    refine ⟨r₀ / 2, half_pos hr₀, Lam_M⁻¹, lam_M⁻¹, ball_subset_closedBall.trans hcl_sub, ?_⟩
    refine uniformlyEllipticOn_realifyHermitian (inv_pos.mpr hLam_M)
      (inv_anti₀ hlam_M hlam_le)
      (fun x hx ↦ (posDef_inv_quadForm_bounds hlam_M
        (hM_pos x (hcl_sub (ball_subset_closedBall hx)))
        (hM_quad x (ball_subset_closedBall hx))).1.isHermitian)
      (fun x hx ↦ (posDef_inv_quadForm_bounds hlam_M
        (hM_pos x (hcl_sub (ball_subset_closedBall hx)))
        (hM_quad x (ball_subset_closedBall hx))).2)
  have h_all : ∀ m : ℕ, IsCkHolderOn α U (m + 3) u := by
    intro m
    induction m with
    | zero =>
      exact isCkHolderOn_three_of_mongeAmpere hn1 hα hα1 hU hG_smooth hG_pos hf_smooth hu_reg
        hM_pos heq
    | succ m ih =>
      exact isCkHolderOn_add_four_of_mongeAmpere hn1 hα hα1 hU hG_smooth hG_pos hf_smooth
        hlogG_smooth hM_pos hellip heq ih
  exact contDiffOn_infty.mpr fun m ↦ ((h_all m).of_le hU hα hα_le1 (by omega)).contDiffOn hU

end NonlinearBootstrap

/-! ### Section 2: Global Manifold `C^{2, α} → C^∞` Upgrade -/

section ManifoldUpgrade

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- **Global manifold `C^{2, α} → C^∞` upgrade**: given a function `u : M → ℝ` whose centered
holomorphic chart pullbacks on a covering atlas are `C^{2, α}` solutions of the complex
Monge–Ampère equation with positive definite perturbed Hermitian matrix, `u` is smooth (`C^∞`),
belongs to `σ.kahlerPotentials`, and solves the global wedge-power complex Monge–Ampère equation. -/
theorem contMDiff_of_c2alpha_mongeAmpere [FiniteDimensional ℂ E]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n N : ℕ} (hn1 : 1 ≤ n) (b : Module.Basis (Fin n) ℂ E)
    (p : Fin N → M) (r : Fin N → ℝ)
    (hr : ∀ a, 0 < r a)
    (hmem : ∀ a, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r a),
      chartCenter b (p a) ((realifyComplex n).symm x) ∈ (chartAt E (p a)).target)
    (hcov : ∀ x : M, ∃ a : Fin N, ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (r a),
      chartPoint b (p a) ((realifyComplex n).symm y) = x)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam : ℝ} (F_rhs : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    {u : M → ℝ}
    (hu_cd2 : ∀ a : Fin N,
      ContDiffOn ℝ 2 (fun x ↦ u (chartPoint b (p a) ((realifyComplex n).symm x)))
        (ball (0 : EuclideanSpace ℝ (Fin (2 * n))) ((9 / 8) * r a)))
    (hu_hol : ∀ a : Fin N, ∃ C : ℝ≥0,
      HolderOnWith C α
        (iteratedFDeriv ℝ 2 (fun x ↦ u (chartPoint b (p a) ((realifyComplex n).symm x))))
        (ball (0 : EuclideanSpace ℝ (Fin (2 * n))) ((9 / 8) * r a)))
    (hu_pos : ∀ a : Fin N, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (2 * n))) ((9 / 8) * r a),
      (chartHermitian b σ (p a) ((realifyComplex n).symm x) +
        (2 : ℂ) • realifyLeviMatrix
          (fun y ↦ u (chartPoint b (p a) ((realifyComplex n).symm y))) x).PosDef)
    (hu_eq : ∀ a : Fin N, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (2 * n))) ((9 / 8) * r a),
      (chartHermitian b σ (p a) ((realifyComplex n).symm x) +
        (2 : ℂ) • realifyLeviMatrix
          (fun y ↦ u (chartPoint b (p a) ((realifyComplex n).symm y))) x).det.re =
        Real.exp (lam * u (chartPoint b (p a) ((realifyComplex n).symm x)) +
            F_rhs (chartPoint b (p a) ((realifyComplex n).symm x))) *
          (chartHermitian b σ (p a) ((realifyComplex n).symm x)).det.re) :
    ∃ φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ x : M, φ x = u x) ∧
      φ ∈ σ.kahlerPotentials ∧
      (σ.perturbedForm φ).wedgePow n =
        SmoothForm.funSMulₗ
          ⟨fun x ↦ Real.exp (lam * φ x + F_rhs x),
            Real.contDiff_exp.contMDiff.comp
              ((contMDiff_const.mul φ.contMDiff).add F_rhs.contMDiff)⟩
          (σ.wedgePow n) := by
  have hv_smooth (a : Fin N) :
      ContDiffOn ℝ ∞ (fun x ↦ u (chartPoint b (p a) ((realifyComplex n).symm x)))
        (ball (0 : EuclideanSpace ℝ (Fin (2 * n))) ((9 / 8) * r a)) := by
    let Ua := ball (0 : EuclideanSpace ℝ (Fin (2 * n))) ((9 / 8) * r a)
    have hUa_sub : ∀ x ∈ Ua,
        chartCenter b (p a) ((realifyComplex n).symm x) ∈ (chartAt E (p a)).target := fun x hx ↦
      hmem a x (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith [hr a])) hx)
    have hGa_smooth (i j : Fin n) :
        ContDiffOn ℝ ∞ (fun x ↦ chartHermitian b σ (p a) ((realifyComplex n).symm x) i j) Ua :=
      (contDiffOn_chartHermitian b σ (p a) i j).comp (realifyComplex n).symm.contDiff.contDiffOn
        fun x hx ↦ hUa_sub x hx
    have hGa_pos : ∀ x ∈ Ua, (chartHermitian b σ (p a) ((realifyComplex n).symm x)).PosDef :=
      fun x hx ↦ posDef_chartHermitian b hσ (p a) (hUa_sub x hx)
    have hFa_smooth : ContDiffOn ℝ ∞
        (fun x ↦ F_rhs (chartPoint b (p a) ((realifyComplex n).symm x))) Ua :=
      (contDiffOn_comp_chartPoint b F_rhs (p a)).comp (realifyComplex n).symm.contDiff.contDiffOn
        fun x hx ↦ hUa_sub x hx
    obtain ⟨Ca, hCa⟩ := hu_hol a
    have hva_reg : IsCkHolderOn α Ua 2
        (fun x ↦ u (chartPoint b (p a) ((realifyComplex n).symm x))) :=
      isCkHolderOn_two_of_contDiffOn_two_holder isOpen_ball (hu_cd2 a)
        fun K hK _ ↦ ⟨Ca, hCa.mono hK⟩
    exact contDiffOn_infty_of_c2alpha_mongeAmpere hn1 hα hα1 isOpen_ball
      hGa_smooth hGa_pos hFa_smooth hva_reg (hu_pos a) (hu_eq a)
  -- Upgrade `u` to a global `C^∞` map `φ : C^∞(M, ℝ)`.
  have hu_mdiff : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ u := by
    intro q
    obtain ⟨a, y, hy_ball, hy_eq⟩ := hcov q
    have hy_Ua : y ∈ ball (0 : EuclideanSpace ℝ (Fin (2 * n))) ((9 / 8) * r a) :=
      ball_subset_ball (by linarith [hr a]) hy_ball
    have hy_tgt : chartCenter b (p a) ((realifyComplex n).symm y) ∈ (chartAt E (p a)).target :=
      hmem a y (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith [hr a])) hy_Ua)
    have hq_src : q ∈ (chartAt E (p a)).source := by
      rw [← hy_eq, chartPoint_def]
      exact (chartAt E (p a)).map_target hy_tgt
    have hmem_atlas : chartAt E (p a) ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M :=
      IsManifold.maximalAtlas_subset_restrictScalars ℝ
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (p a))
    rw [contMDiffAt_iff_contDiffAt_comp_extend_symm hmem_atlas hq_src]
    let _ : FiniteDimensional ℂ E := Module.Finite.of_basis b
    let ψ : E → EuclideanSpace ℝ (Fin (2 * n)) :=
      fun z ↦ realifyComplex n (b.equivFun (z - chartAt E (p a) (p a)))
    have hψ_smooth : ContDiff ℝ ∞ ψ :=
      (realifyComplex n).contDiff.comp
        ((b.equivFun.toContinuousLinearEquiv.contDiff.restrict_scalars ℝ).comp
          (contDiff_id.sub contDiff_const))
    have hψ_at : ψ (((chartAt E (p a)).extend 𝓘(ℝ, E)) q) = y := by
      have h1 : ((chartAt E (p a)).extend 𝓘(ℝ, E)) q =
          chartCenter b (p a) ((realifyComplex n).symm y) := by
        change chartAt E (p a) q = _
        rw [← hy_eq, chartPoint_def, (chartAt E (p a)).right_inv hy_tgt]
      rw [h1]
      dsimp only [ψ]
      rw [chartCenter_def, add_sub_cancel_left, b.equivFun.apply_symm_apply,
        (realifyComplex n).apply_symm_apply]
    have hcomp_eq : u ∘ ((chartAt E (p a)).extend 𝓘(ℝ, E)).symm =
        (fun x ↦ u (chartPoint b (p a) ((realifyComplex n).symm x))) ∘ ψ := by
      funext z
      change u ((chartAt E (p a)).symm z) =
        u (chartPoint b (p a) ((realifyComplex n).symm (ψ z)))
      dsimp only [ψ]
      rw [chartPoint_def, chartCenter_def, (realifyComplex n).symm_apply_apply,
        b.equivFun.symm_apply_apply, add_sub_cancel]
    rw [hcomp_eq]
    have hv_at : ContDiffAt ℝ ∞ (fun x ↦ u (chartPoint b (p a) ((realifyComplex n).symm x)))
        (ψ (((chartAt E (p a)).extend 𝓘(ℝ, E)) q)) := by
      rw [hψ_at]
      exact (hv_smooth a).contDiffAt (isOpen_ball.mem_nhds hy_Ua)
    exact hv_at.comp _ hψ_smooth.contDiffAt
  let φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨u, hu_mdiff⟩
  -- Helper: relate `chartHermitian b (σ.perturbedForm φ)` to `G + 2 • realifyLeviMatrix`.
  have hpert_eq (a : Fin N) (y : EuclideanSpace ℝ (Fin (2 * n)))
      (hy : chartCenter b (p a) ((realifyComplex n).symm y) ∈ (chartAt E (p a)).target) :
      chartHermitian b (σ.perturbedForm φ) (p a) ((realifyComplex n).symm y) =
        chartHermitian b σ (p a) ((realifyComplex n).symm y) +
          (2 : ℂ) • realifyLeviMatrix
            (fun x ↦ u (chartPoint b (p a) ((realifyComplex n).symm x))) y := by
    rw [chartHermitian_perturbedForm b σ φ (p a) hy]
    congr 2
    rw [realifyLeviMatrix_def]
    have hfn : (fun x ↦ u (chartPoint b (p a) ((realifyComplex n).symm x))) ∘ realifyComplex n =
        φ ∘ chartPoint b (p a) := by
      funext w; simp [φ]
    rw [hfn]
  -- Verify `φ ∈ σ.kahlerPotentials`.
  have hφ_pot : φ ∈ σ.kahlerPotentials := by
    rw [SmoothTwoForm.mem_kahlerPotentials_iff, SmoothTwoForm.tames_iff]
    intro q v hv
    obtain ⟨a, y, hy_ball, hy_eq⟩ := hcov q
    have hy_Ua : y ∈ ball (0 : EuclideanSpace ℝ (Fin (2 * n))) ((9 / 8) * r a) :=
      ball_subset_ball (by linarith [hr a]) hy_ball
    have hy_tgt : chartCenter b (p a) ((realifyComplex n).symm y) ∈ (chartAt E (p a)).target :=
      hmem a y (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith [hr a])) hy_Ua)
    have hch_pos :
        (chartHermitian b (σ.perturbedForm φ) (p a) ((realifyComplex n).symm y)).PosDef := by
      rw [hpert_eq a y hy_tgt]
      exact hu_pos a y hy_Ua
    obtain ⟨P, hP, hPEq⟩ := chartHermitian_eq_conjTranspose_mul b (p a) hy_tgt
    have hM_eq := hPEq (σ.perturbedForm φ) (hσ.invariant.perturbedForm φ)
    rw [hM_eq, hy_eq] at hch_pos
    have htwo_pos : (twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ) q)).PosDef := by
      let Q : Matrix (Fin n) (Fin n) ℂ := P⁻¹
      have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
      have hPQ : P * Q = 1 := Matrix.mul_nonsing_inv P hPdet
      have hQP : Q * P = 1 := Matrix.nonsing_inv_mul P hPdet
      have hQ_inj : Function.Injective (Matrix.mulVec Q) :=
        Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_iff_exists_inv.mpr ⟨P, hQP⟩)
      have hconj : Qᴴ * (Pᴴ * twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ) q) * P) * Q =
          twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ) q) := by
        calc Qᴴ * (Pᴴ * twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ) q) * P) * Q
            = (P * Q)ᴴ * twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ) q) * (P * Q) := by
                rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
          _ = twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ) q) := by
                rw [hPQ, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      rw [← hconj]
      exact hch_pos.conjTranspose_mul_mul_same hQ_inj
    let vE : E := v
    let iv : TangentSpace 𝓘(ℝ, E) q := Complex.I • vE
    have htame := (posDef_twoFormMatrix_iff b
      (invariant_coe_apply (hσ.invariant.perturbedForm φ) q)).mp htwo_pos vE hv
    rw [smoothTwoFormAt_apply] at htame
    have hJ : (SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism q v = iv :=
      SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) q vE
    rw [SmoothBundleForm.eval₂_apply]
    dsimp only
    rw [hJ]
    exact htame
  -- Verify the global wedge-power complex Monge–Ampère equation.
  let G_exp : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun x ↦ Real.exp (lam * φ x + F_rhs x),
      Real.contDiff_exp.contMDiff.comp
        ((contMDiff_const.mul φ.contMDiff).add F_rhs.contMDiff)⟩
  have hφ_ma : (σ.perturbedForm φ).wedgePow n = SmoothForm.funSMulₗ G_exp (σ.wedgePow n) := by
    rw [mongeAmpere_eq_iff_det b hσ φ G_exp]
    intro q
    obtain ⟨a, y, hy_ball, hy_eq⟩ := hcov q
    have hy_Ua : y ∈ ball (0 : EuclideanSpace ℝ (Fin (2 * n))) ((9 / 8) * r a) :=
      ball_subset_ball (by linarith [hr a]) hy_ball
    have hy_tgt : chartCenter b (p a) ((realifyComplex n).symm y) ∈ (chartAt E (p a)).target :=
      hmem a y (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith [hr a])) hy_Ua)
    have hratio := chartHermitian_det_ratio_eq b hσ (hσ.invariant.perturbedForm φ) (p a) hy_tgt
    rw [hy_eq, hpert_eq a y hy_tgt, hu_eq a y hy_Ua, hy_eq] at hratio
    have hG_det_pos : 0 < (chartHermitian b σ (p a) ((realifyComplex n).symm y)).det.re :=
      det_re_pos_of_posDef (posDef_chartHermitian b hσ (p a) hy_tgt)
    rw [mul_div_cancel_right₀ _ hG_det_pos.ne'] at hratio
    have hsig_pos : 0 < (twoFormMatrix b (smoothTwoFormAt σ q)).det.re :=
      det_re_pos_of_posDef (posDef_twoFormMatrix_of_isKahler b hσ q)
    exact (div_eq_iff hsig_pos.ne').mp hratio.symm
  exact ⟨φ, fun _ ↦ rfl, hφ_pot, hφ_ma⟩

end ManifoldUpgrade

end TauCeti.MongeAmpere

end
