/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerSchauder
public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerEllipticPde
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.Calculus.BumpFunction.HolderApproximation
import TauCeti.Analysis.Calculus.ContDiff.HessianLimit
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Linearized Monge–Ampère Operator Invertibility on Compact Kähler Manifolds

This file proves that for every Kähler metric `τ` on a compact connected Kähler manifold, the
linearized Monge–Ampère operator
`L_τ u = (1/2) Δ_{g_τ} u - u`
is a continuous linear equivalence `ManifoldC2Holder 𝒜 α ≃L[ℝ] ManifoldHolder 𝒜 α` for
`0 < α < 1`.

## Main results

* `TauCeti.SmoothTwoForm.IsKahler.chartInvRealCoeff_smooth_elliptic`: smooth uniform ellipticity
  and `α`-Hölder bounds for the realified inverse Hermitian metric `realifyHerm (chartHerm b τ)⁻¹`.
* `TauCeti.SmoothTwoForm.IsKahler.halfLaplacianSubCLM`: the bounded linear operator
  `u ↦ (1/2) Δ_{g_τ} u - u` from `ManifoldC2Holder 𝒜 α` to `ManifoldHolder 𝒜 α`.
* `TauCeti.SmoothTwoForm.IsKahler.exists_norm_le_halfLaplacianSub`: global coercivity
  `‖u‖ ≤ C * ‖halfLaplacianSubCLM 𝒜 hτ hα0 hα1.le u‖`.
* `TauCeti.SmoothTwoForm.IsKahler.halfLaplacianSubEquiv`: the continuous linear equivalence
  `ManifoldC2Holder 𝒜 α ≃L[ℝ] ManifoldHolder 𝒜 α` via chart mollification, smooth PDE
  solvability, interpolation, and `C²` Hölder limit passage.
-/

public section

noncomputable section

open Set Filter Topology Metric MeasureTheory Manifold ContinuousLinearMap Module
open TauCeti TauCeti.PDE
open scoped ContDiff NNReal Convolution Pointwise BoundedContinuousFunction
  TauCeti.ComplexManifold ComplexOrder Matrix

namespace TauCeti.SmoothTwoForm.IsKahler

/-! ### Part 3: Smooth Kähler coefficients and the bounded linear operator `(1/2) Δ_τ - I` -/

section LinearOperator

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {b : Basis (Fin (m + 1)) ℂ E}

/-- Realified inverse Hermitian metric matrix in the `k`-th chart of `𝒜`. -/
def chartInvRealCoeff (𝒜 : FiniteHolomorphicAtlas b M) (τ : SmoothTwoForm 𝓘(ℝ, E) M)
    (k : Fin 𝒜.N) (ξ : RealModel m) :
    Matrix (Fin (2 * m + 1 + 1)) (Fin (2 * m + 1 + 1)) ℝ :=
  realifyHerm (chartHerm b τ (𝒜.pt k) ((realCoordEquiv b).symm ξ))⁻¹

omit [FiniteDimensional ℂ E] [T2Space M] in
theorem chartInvRealCoeff_eq (𝒜 : FiniteHolomorphicAtlas b M) (τ : SmoothTwoForm 𝓘(ℝ, E) M)
    (k : Fin 𝒜.N) (ξ : RealModel m) :
    chartInvRealCoeff 𝒜 τ k ξ =
      realifyHerm (chartHerm b τ (𝒜.pt k) ((realCoordEquiv b).symm ξ))⁻¹ := by rfl

private lemma contDiffOn_matrix_det {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {s : Set X} {A : X → Matrix ι ι ℂ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) s) :
    ContDiffOn ℝ ∞ (fun x ↦ (A x).det) s := by
  have heq : (fun x ↦ (A x).det) =
      fun x ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) * ∏ i : ι, A x (σ i) i := by
    ext x; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul (contDiffOn_prod fun i _ ↦ hA (σ i) i)

private lemma contDiffOn_matrix_inv_entry {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {s : Set X} {A : X → Matrix ι ι ℂ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) s)
    (hdet : ∀ x ∈ s, (A x).det ≠ 0) (i j : ι) :
    ContDiffOn ℝ ∞ (fun x ↦ (A x)⁻¹ i j) s := by
  have hadj : ContDiffOn ℝ ∞ (fun x ↦ (A x).adjugate i j) s := by
    have heq : (fun x ↦ (A x).adjugate i j) =
        fun x ↦ ((A x).updateRow j (Pi.single i (1 : ℂ))).det := by
      ext x; exact Matrix.adjugate_apply (A x) i j
    rw [heq]
    refine contDiffOn_matrix_det fun r c ↦ ?_
    by_cases hr : r = j
    · subst hr
      have hrow : (fun x ↦ (A x).updateRow r (Pi.single i (1 : ℂ)) r c) =
          fun _ : X ↦ (Pi.single i (1 : ℂ) : ι → ℂ) c :=
        funext fun x ↦ by simp [Matrix.updateRow_self]
      rw [hrow]; exact contDiffOn_const
    · have hrow : (fun x ↦ (A x).updateRow j (Pi.single i (1 : ℂ)) r c) = fun x ↦ A x r c :=
        funext fun x ↦ by simp [Matrix.updateRow_ne hr]
      rw [hrow]; exact hA r c
  have hinv_det : ContDiffOn ℝ ∞ (fun x ↦ ((A x).det)⁻¹) s :=
    (contDiffOn_matrix_det hA).inv hdet
  refine (hinv_det.mul hadj).congr fun x hx ↦ ?_
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
  congr 1
  simp [Ring.inverse_eq_inv']

omit [T2Space M] in
/-- Smoothness, uniform ellipticity, and `α`-Hölder bounds for `chartInvRealCoeff 𝒜 τ k` across
all charts of `𝒜`. -/
theorem chartInvRealCoeff_smooth_elliptic (𝒜 : FiniteHolomorphicAtlas b M)
    {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E) {α : ℝ≥0} (hα1 : α ≤ 1) :
    ∃ lam Lam : ℝ, ∃ L : ℝ≥0,
      0 < lam ∧ lam ≤ Lam ∧
      ∀ k : Fin 𝒜.N,
        (∀ p q, ContDiffOn ℝ ∞ (fun ξ ↦ chartInvRealCoeff 𝒜 τ k ξ p q)
          (ball (𝒜.center k) (𝒜.rad k))) ∧
        UniformlyEllipticOn (ball (𝒜.center k) (3 * 𝒜.rad k / 4))
          (chartInvRealCoeff 𝒜 τ k) lam Lam ∧
        (∀ p q, HolderOnWith L α (fun ξ ↦ chartInvRealCoeff 𝒜 τ k ξ p q)
          (ball (𝒜.center k) (3 * 𝒜.rad k / 4))) := by
  have hchart (k : Fin 𝒜.N) :
      ∃ lam Lam : ℝ, ∃ L : ℝ≥0, 0 < lam ∧ lam ≤ Lam ∧
        (∀ p q, ContDiffOn ℝ ∞ (fun ξ ↦ chartInvRealCoeff 𝒜 τ k ξ p q)
          (ball (𝒜.center k) (𝒜.rad k))) ∧
        UniformlyEllipticOn (ball (𝒜.center k) (3 * 𝒜.rad k / 4))
          (chartInvRealCoeff 𝒜 τ k) lam Lam ∧
        (∀ p q, HolderOnWith L α (fun ξ ↦ chartInvRealCoeff 𝒜 τ k ξ p q)
          (ball (𝒜.center k) (3 * 𝒜.rad k / 4))) := by
    let B := ball (𝒜.center k) (𝒜.rad k)
    let S := ball (𝒜.center k) (3 * 𝒜.rad k / 4)
    let Scl := closedBall (𝒜.center k) (3 * 𝒜.rad k / 4)
    have hScl_sub : Scl ⊆ B := closedBall_subset_ball (by linarith [𝒜.rad_pos k])
    have hB_tgt : ∀ ξ ∈ B, (realCoordEquiv b).symm ξ ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).target :=
      fun ξ hξ ↦ 𝒜.symm_mem_target k (ball_subset_closedBall hξ)
    let H : RealModel m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      fun ξ ↦ chartHerm b τ (𝒜.pt k) ((realCoordEquiv b).symm ξ)
    have hH_cd (i j : Fin (m + 1)) : ContDiffOn ℝ ∞ (fun ξ ↦ H ξ i j) B :=
      (contDiffOn_chartHerm_entry b τ (𝒜.pt k) i j).comp (realCoordEquiv b).symm.contDiff.contDiffOn
        hB_tgt
    have hH_pd (ξ : RealModel m) (hξ : ξ ∈ B) : (H ξ).PosDef :=
      chartHerm_posDef b hτ (𝒜.pt k) (hB_tgt ξ hξ)
    have hH_inv_cd (i j : Fin (m + 1)) : ContDiffOn ℝ ∞ (fun ξ ↦ (H ξ)⁻¹ i j) B :=
      contDiffOn_matrix_inv_entry hH_cd (fun ξ hξ ↦ (hH_pd ξ hξ).det_pos.ne') i j
    have ha_cd (p q : Fin (2 * m + 1 + 1)) :
        ContDiffOn ℝ ∞ (fun ξ ↦ chartInvRealCoeff 𝒜 τ k ξ p q) B := by
      obtain ⟨⟨α₁, i₁⟩, rfl⟩ := (pairEquiv m).surjective p
      obtain ⟨⟨β₁, j₁⟩, rfl⟩ := (pairEquiv m).surjective q
      have heq : (fun ξ ↦ chartInvRealCoeff 𝒜 τ k ξ (pairEquiv m (α₁, i₁))
          (pairEquiv m (β₁, j₁))) = fun ξ ↦ match i₁, j₁ with
            | 0, 0 => ((H ξ)⁻¹ β₁ α₁).re
            | 1, 1 => ((H ξ)⁻¹ β₁ α₁).re
            | 0, 1 => -((H ξ)⁻¹ β₁ α₁).im
            | 1, 0 => ((H ξ)⁻¹ β₁ α₁).im := by
        ext ξ; exact realifyHerm_apply_pair (H ξ)⁻¹ α₁ β₁ i₁ j₁
      rw [heq]
      fin_cases i₁ <;> fin_cases j₁
      · exact Complex.reCLM.contDiff.comp_contDiffOn (hH_inv_cd β₁ α₁)
      · exact (Complex.imCLM.contDiff.comp_contDiffOn (hH_inv_cd β₁ α₁)).neg
      · exact Complex.imCLM.contDiff.comp_contDiffOn (hH_inv_cd β₁ α₁)
      · exact Complex.reCLM.contDiff.comp_contDiffOn (hH_inv_cd β₁ α₁)
    -- Compactness on `Scl × unit sphere` gives `0 < lam ≤ Lam` for `H⁻¹`.
    let Sph : Set (EuclideanSpace ℂ (Fin (m + 1))) := sphere 0 1
    have hSph_cpt : IsCompact Sph := isCompact_sphere 0 1
    have hSph_ne : Sph.Nonempty := by
      refine ⟨EuclideanSpace.single 0 (1 : ℂ), ?_⟩
      simp [Sph]
    let Q : RealModel m × EuclideanSpace ℂ (Fin (m + 1)) → ℝ :=
      fun p ↦ (star p.2.ofLp ⬝ᵥ (H p.1)⁻¹ *ᵥ p.2.ofLp).re
    have hQ_cont : ContinuousOn Q (Scl ×ˢ Sph) := by
      have hsum : Q = fun p ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (star (p.2.ofLp i) * ((H p.1)⁻¹ i j * p.2.ofLp j)).re := by
        ext p
        simp only [Q, dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum, Pi.star_apply]
      have hsum_cont {κ : Type} (s : Finset κ) (f : κ → _ → ℝ)
          (hf : ∀ a ∈ s, ContinuousOn (f a) (Scl ×ˢ Sph)) :
          ContinuousOn (fun p ↦ ∑ a ∈ s, f a p) (Scl ×ˢ Sph) := by
        induction s using Finset.cons_induction with
        | empty => simpa using continuousOn_const
        | cons a t ha ih =>
          have hstep : (fun p ↦ ∑ x ∈ Finset.cons a t ha, f x p) =
              fun p ↦ f a p + ∑ x ∈ t, f x p := funext fun p ↦ Finset.sum_cons ha
          rw [hstep]
          exact (hf a (Finset.mem_cons_self a t)).add
            (ih fun x hx ↦ hf x (Finset.mem_cons_of_mem hx))
      rw [hsum]
      refine hsum_cont Finset.univ _ fun i _ ↦ hsum_cont Finset.univ _ fun j _ ↦ ?_
      have hc1 : ContinuousOn (fun p : RealModel m × EuclideanSpace ℂ (Fin (m + 1)) ↦
          star (p.2.ofLp i)) (Scl ×ˢ Sph) :=
        ((EuclideanSpace.proj i).continuous.comp continuous_snd).star.continuousOn
      have hc2 : ContinuousOn (fun p : RealModel m × EuclideanSpace ℂ (Fin (m + 1)) ↦
          (H p.1)⁻¹ i j) (Scl ×ˢ Sph) :=
        ((hH_inv_cd i j).continuousOn.mono hScl_sub).comp continuous_fst.continuousOn
          fun p hp ↦ hp.1
      have hc3 : ContinuousOn (fun p : RealModel m × EuclideanSpace ℂ (Fin (m + 1)) ↦
          p.2.ofLp j) (Scl ×ˢ Sph) :=
        ((EuclideanSpace.proj j).continuous.comp continuous_snd).continuousOn
      exact Complex.continuous_re.comp_continuousOn (hc1.mul (hc2.mul hc3))
    have hprod_ne : (Scl ×ˢ Sph).Nonempty :=
      ⟨(𝒜.center k, hSph_ne.some), mem_closedBall_self (by linarith [𝒜.rad_pos k]),
        hSph_ne.some_mem⟩
    have hprod_cpt : IsCompact (Scl ×ˢ Sph) := (isCompact_closedBall _ _).prod hSph_cpt
    obtain ⟨pmin, hpmin, hmin⟩ := hprod_cpt.exists_isMinOn hprod_ne hQ_cont
    obtain ⟨pmax, hpmax, hmax⟩ := hprod_cpt.exists_isMaxOn hprod_ne hQ_cont
    have hpmin_ne : pmin.2.ofLp ≠ 0 := by
      intro h0
      have hnorm : ‖pmin.2‖ = 1 := by simpa [Sph, mem_sphere_zero_iff_norm] using hpmin.2
      have : pmin.2 = 0 := WithLp.ofLp_injective 2 h0
      rw [this, norm_zero] at hnorm; norm_num at hnorm
    have hlam_pos : 0 < Q pmin := by
      have hpd_inv : ((H pmin.1)⁻¹).PosDef := (hH_pd pmin.1 (hScl_sub hpmin.1)).inv
      exact hpd_inv.re_dotProduct_pos hpmin_ne
    have hlam_le : Q pmin ≤ Q pmax := hmin hpmax
    have hQ_bounds (ξ : RealModel m) (hξ : ξ ∈ S) (v : Fin (m + 1) → ℂ) :
        Q pmin * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ (H ξ)⁻¹ *ᵥ v).re ∧
        (star v ⬝ᵥ (H ξ)⁻¹ *ᵥ v).re ≤ Q pmax * ∑ i, ‖v i‖ ^ 2 := by
      let w : EuclideanSpace ℂ (Fin (m + 1)) := WithLp.toLp 2 v
      have hw_sq : ‖w‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := EuclideanSpace.norm_sq_eq w
      by_cases hw0 : w = 0
      · have hv0 : v = 0 := by ext i; exact congrArg (fun x : EuclideanSpace ℂ _ ↦ x.ofLp i) hw0
        simp [hv0]
      · have hn_pos : 0 < ‖w‖ := norm_pos_iff.2 hw0
        let u : EuclideanSpace ℂ (Fin (m + 1)) := (‖w‖⁻¹ : ℝ) • w
        have hu_mem : u ∈ Sph := by
          simp [Sph, u, norm_smul, hn_pos.ne']
        have hscale : (star v ⬝ᵥ (H ξ)⁻¹ *ᵥ v).re = ‖w‖ ^ 2 * Q (ξ, u) := by
          have hv_eq : v = ((‖w‖ : ℂ)) • u.ofLp := by
            ext i; simp only [u, w, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_smul,
              Complex.real_smul]
            rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hn_pos.ne', Complex.ofReal_one,
              one_mul]
          have hstar_v : star (((‖w‖ : ℂ)) • u.ofLp) = ((‖w‖ : ℂ)) • star u.ofLp := by
            ext i; simp [Complex.conj_ofReal]
          rw [hv_eq, Matrix.mulVec_smul, dotProduct_smul, hstar_v, smul_dotProduct]
          simp only [smul_eq_mul]
          have : (‖w‖ : ℂ) * ((‖w‖ : ℂ) * (star u.ofLp ⬝ᵥ (H ξ)⁻¹ *ᵥ u.ofLp)) =
              ((‖w‖ ^ 2 : ℝ) : ℂ) * (star u.ofLp ⬝ᵥ (H ξ)⁻¹ *ᵥ u.ofLp) := by
            push_cast; ring
          rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [hscale, ← hw_sq]
        have hmem : (ξ, u) ∈ Scl ×ˢ Sph := ⟨ball_subset_closedBall hξ, hu_mem⟩
        exact ⟨by rw [mul_comm (Q pmin)]; exact mul_le_mul_of_nonneg_left (hmin hmem) (sq_nonneg _),
          by rw [mul_comm (Q pmax)]; exact mul_le_mul_of_nonneg_left (hmax hmem) (sq_nonneg _)⟩
    have hell : UniformlyEllipticOn S (chartInvRealCoeff 𝒜 τ k) (Q pmin) (Q pmax) :=
      uniformlyEllipticOn_realifyHerm hlam_pos hlam_le
        (fun ξ hξ ↦ (hH_pd ξ (hScl_sub (ball_subset_closedBall hξ))).inv.isHermitian)
        (fun ξ hξ v ↦ (hQ_bounds ξ hξ v).1)
        (fun ξ hξ v ↦ (hQ_bounds ξ hξ v).2)
    -- Hölder bound for entries of `chartInvRealCoeff 𝒜 τ k` on `S` via Lipschitz bound on `Scl`.
    have hL_entry (p q : Fin (2 * m + 1 + 1)) :
        ∃ Lpq : ℝ≥0, HolderOnWith Lpq α (fun ξ ↦ chartInvRealCoeff 𝒜 τ k ξ p q) S := by
      have hcd1 : ContDiffOn ℝ 1 (fun ξ ↦ chartInvRealCoeff 𝒜 τ k ξ p q) B :=
        (ha_cd p q).of_le (by simp)
      have hcont_fd : ContinuousOn
          (fun ξ ↦ ‖fderiv ℝ (fun η ↦ chartInvRealCoeff 𝒜 τ k η p q) ξ‖) Scl := by
        refine ((hcd1.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn le_rfl).mono
          hScl_sub).norm.congr fun ξ hξ ↦ ?_
        dsimp only; rw [fderivWithin_of_isOpen isOpen_ball (hScl_sub hξ)]
      obtain ⟨Mfd, hMfd⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hcont_fd
      let M : ℝ≥0 := max Mfd.toNNReal 1
      let R : ℝ≥0 := ⟨2 * 𝒜.rad k, by linarith [𝒜.rad_pos k]⟩
      refine ⟨M * R ^ (1 - (α : ℝ)), HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
      have hlip : dist (chartInvRealCoeff 𝒜 τ k x p q) (chartInvRealCoeff 𝒜 τ k y p q) ≤
          (M : ℝ) * dist x y := by
        rw [dist_eq_norm, dist_eq_norm]
        refine (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le
          (fun z hz ↦ (hcd1.differentiableOn (by norm_num)).differentiableAt
            (isOpen_ball.mem_nhds (hScl_sub (ball_subset_closedBall hz))))
          (fun z hz ↦ ?_) hy hx
        have := hMfd z (ball_subset_closedBall hz)
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
        exact this.trans ((Real.le_coe_toNNReal Mfd).trans (by exact_mod_cast le_max_left _ _))
      have hdR : dist x y ≤ R := by
        have d1 : dist x (𝒜.center k) < 3 * 𝒜.rad k / 4 := mem_ball.1 hx
        have d2 : dist y (𝒜.center k) < 3 * 𝒜.rad k / 4 := mem_ball.1 hy
        have := dist_triangle_right x y (𝒜.center k)
        change dist x y ≤ 2 * 𝒜.rad k; linarith [𝒜.rad_pos k]
      by_cases h0 : dist x y = 0
      · rw [h0] at hlip ⊢; rw [mul_zero] at hlip
        exact hlip.trans (by positivity)
      · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
        have h1a : 0 ≤ 1 - (α : ℝ) := sub_nonneg.2 (by exact_mod_cast hα1)
        calc dist (chartInvRealCoeff 𝒜 τ k x p q) (chartInvRealCoeff 𝒜 τ k y p q)
            ≤ (M : ℝ) * (dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) := by
              rwa [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
          _ ≤ (M : ℝ) * ((R : ℝ) ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) := by
              gcongr
          _ = ((M * R ^ (1 - (α : ℝ)) : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by push_cast; ring
    choose Lpq hLpq using hL_entry
    let Ltot : ℝ≥0 := ∑ p, ∑ q, Lpq p q
    refine ⟨Q pmin, Q pmax, Ltot, hlam_pos, hlam_le, ha_cd, hell, fun p q ↦
      (hLpq p q).mono_const ((Finset.single_le_sum (f := Lpq p) (fun _ _ ↦ zero_le)
        (Finset.mem_univ q)).trans
        (Finset.single_le_sum (f := fun i ↦ ∑ r, Lpq i r) (fun _ _ ↦ zero_le)
          (Finset.mem_univ p)))⟩
  choose lam_k Lam_k L_k hlam_k hle_k hcd_k hell_k hhol_k using hchart
  by_cases hN : 𝒜.N = 0
  · refine ⟨1, 1, 0, one_pos, le_rfl,
      fun k ↦ False.elim (Nat.not_lt_zero k.1 (by simpa [hN] using k.2))⟩
  · have hne : (Finset.univ : Finset (Fin 𝒜.N)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hN⟩, Finset.mem_univ _⟩
    let lam : ℝ := Finset.univ.inf' hne lam_k
    let Lam : ℝ := Finset.univ.sup' hne Lam_k
    let L : ℝ≥0 := ∑ k : Fin 𝒜.N, L_k k
    have hlam_pos : 0 < lam := (Finset.lt_inf'_iff _).2 fun k _ ↦ hlam_k k
    have hlam_le (k : Fin 𝒜.N) : lam ≤ lam_k k := Finset.inf'_le _ (Finset.mem_univ k)
    have hLam_ge (k : Fin 𝒜.N) : Lam_k k ≤ Lam := Finset.le_sup' _ (Finset.mem_univ k)
    have h0 : Fin 𝒜.N := ⟨0, Nat.pos_of_ne_zero hN⟩
    have hlam_le_Lam : lam ≤ Lam := (hlam_le h0).trans ((hle_k h0).trans (hLam_ge h0))
    refine ⟨lam, Lam, L, hlam_pos, hlam_le_Lam, fun k ↦
      ⟨hcd_k k, (hell_k k).mono_constants hlam_pos (hlam_le k) (hLam_ge k),
        fun p q ↦ (hhol_k k p q).mono_const
          (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ k))⟩⟩

omit [T2Space M] in
/-- Chart-coordinate formula for `hτ.kahlerLaplacian u (𝒜.chartInv k ξ)` for any `C²` function. -/
theorem kahlerLaplacian_chartInv_eq (𝒜 : FiniteHolomorphicAtlas b M)
    {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E) (k : Fin 𝒜.N)
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) {ξ : RealModel m}
    (hξ : ξ ∈ ball (𝒜.center k) (𝒜.rad k)) :
    hτ.kahlerLaplacian u (𝒜.chartInv k ξ) =
      ∑ p, ∑ q, chartInvRealCoeff 𝒜 τ k ξ p q *
        fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) ξ
          (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
  have hy : 𝒜.chartInv k ξ ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source :=
    𝒜.chartInv_mem_source k (ball_subset_closedBall hξ)
  have h1 := kahlerLaplacian_eq_realifyHerm_sum b hτ (𝒜.pt k) hy hu.contMDiffAt
  have hz : extChartAt 𝓘(ℝ, E) (𝒜.pt k) (𝒜.chartInv k ξ) = (realCoordEquiv b).symm ξ := by
    have h1' := 𝒜.chartMap_chartInv k (ball_subset_closedBall hξ)
    rw [𝒜.chartMap_def] at h1'
    have h2 := congrArg (realCoordEquiv b).symm h1'
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h2
  have hfun : (fun η ↦ u ((extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm ((realCoordEquiv b).symm η))) =
      fun η ↦ u (𝒜.chartInv k η) := funext fun η ↦ by rw [𝒜.chartInv_def]
  dsimp only at h1
  rw [hz, ContinuousLinearEquiv.apply_symm_apply, hfun] at h1
  simpa only [smul_eq_mul, chartInvRealCoeff] using h1

private lemma halfLaplacianSub_chart_bounds (𝒜 : FiniteHolomorphicAtlas b M)
    {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    {α : ℝ≥0} (hα1 : α ≤ 1) :
    ∃ B0 B1 : ℝ≥0, ∀ (u : ManifoldC2Holder 𝒜 α) (k : Fin 𝒜.N),
      let S := ball (𝒜.center k) (3 * 𝒜.rad k / 4)
      let g : RealModel m → ℝ := fun ξ ↦
        (2⁻¹ : ℝ) * hτ.kahlerLaplacian u (𝒜.chartInv k ξ) - u (𝒜.chartInv k ξ)
      (∀ ξ ∈ S, |g ξ| ≤ (B0 * ‖u‖₊ : ℝ≥0)) ∧
      HolderOnWith (B1 * ‖u‖₊) α g S := by
  obtain ⟨lam, Lam, L, hlam, hle, hcoeff⟩ := chartInvRealCoeff_smooth_elliptic 𝒜 hτ hα1
  have htr (k : Fin 𝒜.N) := exists_chart_transition_bounds 𝒜 k hα1
  choose Ctr hCtr using htr
  let D : ℝ≥0 := (2 * m + 1 + 1 : ℕ)
  let LamNN : ℝ≥0 := Lam.toNNReal
  let Cmax : ℝ≥0 := ∑ k : Fin 𝒜.N, Ctr k
  let B0 : ℝ≥0 := D ^ 2 * LamNN * Cmax + 1
  let B1 : ℝ≥0 := D ^ 2 * (LamNN * Cmax + Cmax * L) + Cmax
  refine ⟨B0, B1, fun u k ↦ by
    intro S g
    obtain ⟨huk_cd, -, -, huk_C2, huk_H0, -, huk_H2⟩ := hCtr k u
    have hCtr_le : Ctr k ≤ Cmax := Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ k)
    have hS12_le : ∑ j : Fin 𝒜.N, (‖(u.comp j).iteratedFDeriv 1‖ + ‖(u.comp j).iteratedFDeriv 2‖) ≤
        ‖u‖ := by
      rw [u.norm_eq]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [CkHolderSpace.norm_eq, Fin.sum_univ_three]
      linarith [norm_nonneg ((u.comp j).iteratedFDeriv 0),
        NNReal.coe_nonneg (nnHolderNorm α (iteratedFDeriv ℝ 2 (u.comp j : RealModel m → ℝ)))]
    have hS1_le : ∑ j : Fin 𝒜.N, ‖(u.comp j).iteratedFDeriv 1‖₊ ≤ ‖u‖₊ := by
      rw [← NNReal.coe_le_coe]; push_cast
      refine (Finset.sum_le_sum fun j _ ↦ (le_add_of_nonneg_right (norm_nonneg _) :
        ‖(u.comp j).iteratedFDeriv 1‖ ≤ _)).trans hS12_le
    have hS_sub : S ⊆ ball (𝒜.center k) (𝒜.rad k) := ball_subset_ball (by linarith [𝒜.rad_pos k])
    have hg_eq (ξ : RealModel m) (hξ : ξ ∈ S) :
        g ξ = (2⁻¹ : ℝ) * (∑ p, ∑ q, chartInvRealCoeff 𝒜 τ k ξ p q *
          fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) ξ
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) - u (𝒜.chartInv k ξ) := by
      dsimp only [g]
      rw [kahlerLaplacian_chartInv_eq 𝒜 hτ k u.contMDiff (hS_sub hξ)]
    have hD2_bdd (p q : Fin (2 * m + 1 + 1)) (ξ : RealModel m) (hξ : ξ ∈ S) :
        |fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) ξ
          (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| ≤ (Cmax * ‖u‖₊ : ℝ≥0) := by
      have h2 := huk_C2 ξ hξ
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h2
      have hep : ‖EuclideanSpace.single p (1 : ℝ)‖ = 1 := by simp
      have heq : ‖EuclideanSpace.single q (1 : ℝ)‖ = 1 := by simp
      calc |fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) ξ
              (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)|
          ≤ ‖fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) ξ‖ *
              ‖EuclideanSpace.single p (1 : ℝ)‖ * ‖EuclideanSpace.single q (1 : ℝ)‖ := by
            simpa only [Real.norm_eq_abs] using
              le_opNorm₂ (fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) ξ)
                (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)
        _ = ‖fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) ξ‖ := by
            rw [hep, heq, mul_one, mul_one]
        _ ≤ (Ctr k : ℝ) * ∑ j, (‖(u.comp j).iteratedFDeriv 1‖ + ‖(u.comp j).iteratedFDeriv 2‖) := h2
        _ ≤ (Cmax : ℝ) * ‖u‖ := mul_le_mul (by exact_mod_cast hCtr_le) hS12_le (by positivity)
            Cmax.coe_nonneg
        _ = ((Cmax * ‖u‖₊ : ℝ≥0) : ℝ) := by push_cast; rfl
    have hD2_hol (p q : Fin (2 * m + 1 + 1)) :
        HolderOnWith (Cmax * ‖u‖₊) α
          (fun ξ ↦ fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) ξ
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) S := by
      refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
      have h := huk_H2.dist_le hx hy
      have hd : dist (fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) x)
          (fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) y) =
          dist (iteratedFDeriv ℝ 2 (fun η ↦ u (𝒜.chartInv k η)) x)
            (iteratedFDeriv ℝ 2 (fun η ↦ u (𝒜.chartInv k η)) y) := by
        rw [← continuousMultilinearCurryFin2_iteratedFDeriv_two,
          ← continuousMultilinearCurryFin2_iteratedFDeriv_two]
        exact (continuousMultilinearCurryFin2 ℝ (RealModel m) ℝ).isometry.dist_eq _ _
      have hep : ‖EuclideanSpace.single p (1 : ℝ)‖ = 1 := by simp
      have heq : ‖EuclideanSpace.single q (1 : ℝ)‖ = 1 := by simp
      rw [Real.dist_eq, ← sub_apply, ← sub_apply]
      calc |((fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) x -
              fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) y)
              (EuclideanSpace.single p 1)) (EuclideanSpace.single q 1)|
          ≤ ‖fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) x -
              fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) y‖ *
              ‖EuclideanSpace.single p (1 : ℝ)‖ * ‖EuclideanSpace.single q (1 : ℝ)‖ := by
            simpa only [Real.norm_eq_abs] using
              le_opNorm₂ (fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) x -
                fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) y)
                (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)
        _ = dist (iteratedFDeriv ℝ 2 (fun η ↦ u (𝒜.chartInv k η)) x)
              (iteratedFDeriv ℝ 2 (fun η ↦ u (𝒜.chartInv k η)) y) := by
            rw [hep, heq, mul_one, mul_one, ← dist_eq_norm, hd]
        _ ≤ ((Ctr k * ‖u‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := h
        _ ≤ ((Cmax * ‖u‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by gcongr
    constructor
    · intro ξ hξ
      rw [hg_eq ξ hξ]
      have hsum_bdd : |∑ p, ∑ q, chartInvRealCoeff 𝒜 τ k ξ p q *
          fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) ξ
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| ≤
          ((D ^ 2 * LamNN * Cmax * ‖u‖₊ : ℝ≥0) : ℝ) := by
        calc |∑ p, ∑ q, chartInvRealCoeff 𝒜 τ k ξ p q *
                fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) ξ
                  (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)|
            ≤ ∑ p, ∑ q, |chartInvRealCoeff 𝒜 τ k ξ p q *
                fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) ξ
                  (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun p _ ↦ Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ p : Fin (2 * m + 1 + 1), ∑ q : Fin (2 * m + 1 + 1),
                (LamNN : ℝ) * ((Cmax * ‖u‖₊ : ℝ≥0) : ℝ) := by
              refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul
                (((hcoeff k).2.1.abs_apply_le hξ p q).trans (Real.le_coe_toNNReal Lam))
                (hD2_bdd p q ξ hξ) (abs_nonneg _) LamNN.coe_nonneg
          _ = ((D ^ 2 * LamNN * Cmax * ‖u‖₊ : ℝ≥0) : ℝ) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, D]
              push_cast; ring
      calc |(2⁻¹ : ℝ) * (∑ p, ∑ q, chartInvRealCoeff 𝒜 τ k ξ p q *
              fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) ξ
                (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) - u (𝒜.chartInv k ξ)|
          ≤ |(2⁻¹ : ℝ) * (∑ p, ∑ q, chartInvRealCoeff 𝒜 τ k ξ p q *
              fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) ξ
                (EuclideanSpace.single p 1) (EuclideanSpace.single q 1))| +
              |u (𝒜.chartInv k ξ)| := abs_sub _ _
        _ ≤ ((D ^ 2 * LamNN * Cmax * ‖u‖₊ : ℝ≥0) : ℝ) + ‖u‖ := by
            refine add_le_add ?_ (u.abs_apply_le _)
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
            linarith [NNReal.coe_nonneg (D ^ 2 * LamNN * Cmax * ‖u‖₊)]
        _ = ((B0 * ‖u‖₊ : ℝ≥0) : ℝ) := by simp only [B0]; push_cast; ring
    · have hsum_hol := holderOnWith_finset_sum (t := Finset.univ) (s := S) fun p _ ↦
        holderOnWith_finset_sum (t := Finset.univ) (s := S) fun q _ ↦
          holderOnWith_mul_of_bdd
            (fun ξ hξ ↦ ((hcoeff k).2.1.abs_apply_le hξ p q).trans (Real.le_coe_toNNReal Lam))
            ((hcoeff k).2.2 p q) (hD2_bdd p q) (hD2_hol p q)
      refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
      rw [hg_eq x hx, hg_eq y hy, Real.dist_eq]
      have h1 := hsum_hol.dist_le hx hy
      have h2 := huk_H0.dist_le hx hy
      rw [Real.dist_eq] at h1 h2
      have hsum_c : (∑ _p : Fin (2 * m + 1 + 1), ∑ _q : Fin (2 * m + 1 + 1),
          (LamNN * (Cmax * ‖u‖₊) + Cmax * ‖u‖₊ * L)) =
          D ^ 2 * (LamNN * Cmax + Cmax * L) * ‖u‖₊ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, D]; ring
      rw [hsum_c] at h1
      have h2' : |u (𝒜.chartInv k x) - u (𝒜.chartInv k y)| ≤
          ((Cmax * ‖u‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
        refine h2.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
        exact_mod_cast mul_le_mul hCtr_le hS1_le zero_le zero_le
      have hsub_eq :
          ((2⁻¹ : ℝ) * (∑ p, ∑ q, chartInvRealCoeff 𝒜 τ k x p q *
            fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) x
              (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) - u (𝒜.chartInv k x)) -
          ((2⁻¹ : ℝ) * (∑ p, ∑ q, chartInvRealCoeff 𝒜 τ k y p q *
            fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) y
              (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) - u (𝒜.chartInv k y)) =
          (2⁻¹ : ℝ) * ((∑ p, ∑ q, chartInvRealCoeff 𝒜 τ k x p q *
            fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) x
              (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) -
            (∑ p, ∑ q, chartInvRealCoeff 𝒜 τ k y p q *
            fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) y
              (EuclideanSpace.single p 1) (EuclideanSpace.single q 1))) -
          (u (𝒜.chartInv k x) - u (𝒜.chartInv k y)) := by ring
      rw [hsub_eq]
      calc |(2⁻¹ : ℝ) * _ - (u (𝒜.chartInv k x) - u (𝒜.chartInv k y))|
          ≤ |(2⁻¹ : ℝ) * _| + |u (𝒜.chartInv k x) - u (𝒜.chartInv k y)| := abs_sub _ _
        _ ≤ ((D ^ 2 * (LamNN * Cmax + Cmax * L) * ‖u‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) +
              ((Cmax * ‖u‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
            refine add_le_add ?_ h2'
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
            have hnn : 0 ≤ ((D ^ 2 * (LamNN * Cmax + Cmax * L) * ‖u‖₊ : ℝ≥0) : ℝ) *
                dist x y ^ (α : ℝ) := by positivity
            linarith
        _ = ((B1 * ‖u‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by simp only [B1]; push_cast; ring⟩

/-- The bounded linear operator `L_τ u = (1/2) Δ_{g_τ} u - u` from `ManifoldC2Holder 𝒜 α` to
`ManifoldHolder 𝒜 α`. -/
def halfLaplacianSubCLM (𝒜 : FiniteHolomorphicAtlas b M)
    {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ManifoldC2Holder 𝒜 α →L[ℝ] ManifoldHolder 𝒜 α :=
  have hB := halfLaplacianSub_chart_bounds 𝒜 hτ hα1
  let toFun : ManifoldC2Holder 𝒜 α → ManifoldHolder 𝒜 α := fun u ↦
    ManifoldHolder.ofChartHolder
      (fun x ↦ (2⁻¹ : ℝ) * hτ.kahlerLaplacian u x - u x) hα0 hα1
      (fun k ↦ by obtain ⟨B0, _, h⟩ := hB; exact ⟨B0 * ‖u‖₊, (h u k).1⟩)
      (fun k ↦ by obtain ⟨_, B1, h⟩ := hB; exact ⟨B1 * ‖u‖₊, (h u k).2⟩)
  have htoFun_apply (u : ManifoldC2Holder 𝒜 α) (x : M) :
      toFun u x = (2⁻¹ : ℝ) * hτ.kahlerLaplacian u x - u x :=
    ManifoldHolder.ofChartHolder_apply _ hα0 hα1 _ _ x
  have hchart_at (x : M) : ∃ k : Fin 𝒜.N,
      𝒜.chartMap k x ∈ ball (𝒜.center k) (𝒜.rad k) ∧
      (∀ w : ManifoldC2Holder 𝒜 α,
        ContDiffAt ℝ 2 (fun η ↦ w (𝒜.chartInv k η)) (𝒜.chartMap k x)) ∧
      ∀ w : ManifoldC2Holder 𝒜 α, hτ.kahlerLaplacian w x =
        ∑ p, ∑ q, chartInvRealCoeff 𝒜 τ k (𝒜.chartMap k x) p q *
          fderiv ℝ (fderiv ℝ (fun η ↦ w (𝒜.chartInv k η))) (𝒜.chartMap k x)
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
    obtain ⟨k, hk⟩ := 𝒜.cover_quarter x
    have hx_ball : 𝒜.chartMap k x ∈ ball (𝒜.center k) (𝒜.rad k) :=
      ball_subset_ball (by linarith [𝒜.rad_pos k])
        (𝒜.chartMap_mem_ball_of_mem_chartPreimage k hk)
    have hx_eq : 𝒜.chartInv k (𝒜.chartMap k x) = x :=
      𝒜.chartInv_chartMap k (𝒜.mem_source_of_mem_chartPreimage k hk)
    refine ⟨k, hx_ball, fun w ↦ contMDiffAt_iff_contDiffAt.1
      (w.contMDiff.contMDiffAt.comp _
        (((𝒜.contMDiffOn_chartInv k).contMDiffAt
          (Filter.mem_of_superset (isOpen_ball.mem_nhds hx_ball) ball_subset_closedBall)).of_le
          (by simp))),
      fun w ↦ ?_⟩
    simpa only [hx_eq] using kahlerLaplacian_chartInv_eq 𝒜 hτ k w.contMDiff hx_ball
  have hlin_add (u v : ManifoldC2Holder 𝒜 α) : toFun (u + v) = toFun u + toFun v := by
    refine ManifoldHolder.ext fun x ↦ ?_
    rw [ManifoldHolder.add_apply, htoFun_apply, htoFun_apply, htoFun_apply]
    obtain ⟨k, -, hcd, hΔ⟩ := hchart_at x
    have hD2_add :
        fderiv ℝ (fderiv ℝ (fun η ↦ (u + v) (𝒜.chartInv k η))) (𝒜.chartMap k x) =
        fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) (𝒜.chartMap k x) +
          fderiv ℝ (fderiv ℝ (fun η ↦ v (𝒜.chartInv k η))) (𝒜.chartMap k x) := by
      have hfu := hcd u
      have hfv := hcd v
      have hsum_fn : (fun η ↦ (u + v) (𝒜.chartInv k η)) =
          (fun η ↦ u (𝒜.chartInv k η)) + (fun η ↦ v (𝒜.chartInv k η)) :=
        funext fun η ↦ ManifoldC2Holder.add_apply u v _
      have hev1 : fderiv ℝ (fun η ↦ (u + v) (𝒜.chartInv k η)) =ᶠ[𝓝 (𝒜.chartMap k x)]
          fderiv ℝ (fun η ↦ u (𝒜.chartInv k η)) + fderiv ℝ (fun η ↦ v (𝒜.chartInv k η)) := by
        rw [hsum_fn]
        filter_upwards [(hfu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp),
          (hfv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)] with η hηu hηv
        exact fderiv_add (hηu.differentiableAt one_ne_zero) (hηv.differentiableAt one_ne_zero)
      rw [hev1.fderiv_eq]
      exact fderiv_add
        ((hfu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
        ((hfv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    rw [hΔ (u + v), hΔ u, hΔ v, hD2_add, ManifoldC2Holder.add_apply]
    simp only [add_apply, mul_add, Finset.sum_add_distrib]
    ring
  have hlin_smul (c : ℝ) (u : ManifoldC2Holder 𝒜 α) : toFun (c • u) = c • toFun u := by
    refine ManifoldHolder.ext fun x ↦ ?_
    rw [ManifoldHolder.smul_apply, htoFun_apply, htoFun_apply]
    obtain ⟨k, -, hcd, hΔ⟩ := hchart_at x
    have hD2_smul :
        fderiv ℝ (fderiv ℝ (fun η ↦ (c • u) (𝒜.chartInv k η))) (𝒜.chartMap k x) =
        c • fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) (𝒜.chartMap k x) := by
      have hfu := hcd u
      have hsmul_fn : (fun η ↦ (c • u) (𝒜.chartInv k η)) =
          fun η ↦ c • u (𝒜.chartInv k η) :=
        funext fun η ↦ ManifoldC2Holder.smul_apply c u _
      have hev1 : fderiv ℝ (fun η ↦ (c • u) (𝒜.chartInv k η)) =ᶠ[𝓝 (𝒜.chartMap k x)]
          fun η ↦ c • fderiv ℝ (fun η' ↦ u (𝒜.chartInv k η')) η := by
        rw [hsmul_fn]
        filter_upwards [(hfu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)]
          with η hηu
        exact fderiv_const_smul (hηu.differentiableAt one_ne_zero) c
      rw [hev1.fderiv_eq]
      exact fderiv_const_smul
        ((hfu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero) c
    rw [hΔ (c • u), hΔ u, hD2_smul, ManifoldC2Holder.smul_apply]
    simp only [smul_apply, smul_eq_mul]
    simp_rw [← mul_assoc, mul_comm _ c, mul_assoc, ← Finset.mul_sum]
    ring
  LinearMap.mkContinuousOfExistsBound
    { toFun := toFun, map_add' := hlin_add, map_smul' := hlin_smul } <| by
    obtain ⟨B0, B1, hdata⟩ := hB
    obtain ⟨Cchart, hCchart⟩ := ManifoldHolder.exists_norm_ofChartHolder_le 𝒜 hα1
    refine ⟨(Cchart : ℝ) * 𝒜.N * ((B0 : ℝ) + B1), fun u ↦ ?_⟩
    have hnorm := hCchart (fun x ↦ (2⁻¹ : ℝ) * hτ.kahlerLaplacian u x - u x) hα0
      (fun _ ↦ B0 * ‖u‖₊) (fun _ ↦ B1 * ‖u‖₊)
      (fun k ↦ (hdata u k).1) (fun k ↦ (hdata u k).2)
    have hto_eq : ({ toFun := toFun, map_add' := hlin_add, map_smul' := hlin_smul } :
        ManifoldC2Holder 𝒜 α →ₗ[ℝ] ManifoldHolder 𝒜 α) u =
        ManifoldHolder.ofChartHolder
          (fun x ↦ (2⁻¹ : ℝ) * hτ.kahlerLaplacian u x - u x) hα0 hα1
          (fun k ↦ ⟨B0 * ‖u‖₊, (hdata u k).1⟩) (fun k ↦ ⟨B1 * ‖u‖₊, (hdata u k).2⟩) := rfl
    rw [hto_eq]
    refine hnorm.trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring

@[simp]
theorem halfLaplacianSubCLM_apply (𝒜 : FiniteHolomorphicAtlas b M)
    {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) (u : ManifoldC2Holder 𝒜 α) (x : M) :
    halfLaplacianSubCLM 𝒜 hτ hα0 hα1 u x = (2⁻¹ : ℝ) * hτ.kahlerLaplacian u x - u x :=
  ManifoldHolder.ofChartHolder_apply _ hα0 hα1 _ _ x

/-- **Global `C^{2,α}` coercivity** of `L_τ u = (1/2) Δ_{g_τ} u - u` on a compact Kähler
manifold (`0 < α < 1`). -/
theorem exists_norm_le_halfLaplacianSub [CompactSpace M] (𝒜 : FiniteHolomorphicAtlas b M)
    {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ≥0, ∀ u : ManifoldC2Holder 𝒜 α,
      ‖u‖ ≤ C * ‖halfLaplacianSubCLM 𝒜 hτ hα0 hα1.le u‖ := by
  obtain ⟨lam, Lam, L, -, -, hcoeff⟩ := chartInvRealCoeff_smooth_elliptic 𝒜 hτ hα1.le
  obtain ⟨Csch, hCsch⟩ := exists_norm_le_of_chart_elliptic 𝒜 hα0 hα1 lam Lam L
  have hf_ch (k : Fin 𝒜.N) := exists_manifoldHolder_chart_bounds 𝒜 k α
  choose Cf hCf using hf_ch
  have htr (k : Fin 𝒜.N) := exists_chart_transition_bounds 𝒜 k hα1.le
  choose Ctr hCtr using htr
  have hρ_bdd (k : Fin 𝒜.N) : ∃ M : ℝ≥0, ∀ ξ, |𝒜.partWeight k ξ| ≤ M := by
    have hcpt : HasCompactSupport (𝒜.partWeight k) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
        ((subset_tsupport _).trans (𝒜.tsupport_partWeight_subset k))
    obtain ⟨M, hM, -⟩ :=
      exists_holderWith_and_abs_le_of_compact_smooth hα1.le (𝒜.contDiff_partWeight k) hcpt
    exact ⟨M, hM⟩
  choose Mρ hMρ using hρ_bdd
  let Cfmax : ℝ≥0 := ∑ k : Fin 𝒜.N, Cf k
  let Ctrmax : ℝ≥0 := ∑ k : Fin 𝒜.N, Ctr k
  let Mρtot : ℝ≥0 := ∑ k : Fin 𝒜.N, Mρ k
  obtain ⟨ε, hε, hε1, hεC⟩ :=
    Real.exists_pos_le_one_mul_rpow_le (4 * (Csch : ℝ) * Ctrmax) (NNReal.coe_pos.2 hα0)
      (by norm_num : (0 : ℝ) < 1 / 2)
  let cε : ℝ := 34 / ε + 32 / ε ^ 2
  have hcε : 0 ≤ cε := by positivity
  let Ctot : ℝ≥0 := (2 * (Csch : ℝ) * (2 * Cfmax + 1 + 2 * Ctrmax * cε * Mρtot)).toNNReal
  refine ⟨Ctot, fun u ↦ ?_⟩
  let f := halfLaplacianSubCLM 𝒜 hτ hα0 hα1.le u
  have hf_bdd (x : M) : |(2⁻¹ : ℝ) * hτ.kahlerLaplacian u x - u x| ≤ ‖f‖ := by
    rw [← halfLaplacianSubCLM_apply 𝒜 hτ hα0 hα1.le u x]
    exact f.abs_apply_le x
  have hu_C0 (x : M) : |u x| ≤ ‖f‖₊ :=
    (PaperLib.Geometry.Kahler.abs_le_of_kahlerLaplacian_sub hτ (c := (2⁻¹ : ℝ))
      (by positivity) one_pos (fun _ ↦ le_rfl) u.contMDiff (K := (‖f‖₊ : ℝ))
      (fun y ↦ by simpa only [one_mul, coe_nnNorm] using hf_bdd y) x).trans_eq (div_one _)
  let S1_nn : ℝ≥0 := ∑ j : Fin 𝒜.N, ‖(u.comp j).iteratedFDeriv 1‖₊
  have hK (k : Fin 𝒜.N) :
      HolderOnWith (2 * Cfmax * ‖f‖₊ + 2 * Ctrmax * S1_nn) α
        (fun ξ ↦ ∑ p, ∑ q, chartInvRealCoeff 𝒜 τ k ξ p q *
          fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) ξ
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1))
        (ball (𝒜.center k) (3 * 𝒜.rad k / 4)) := by
    let S := ball (𝒜.center k) (3 * 𝒜.rad k / 4)
    have hS_sub : S ⊆ ball (𝒜.center k) (𝒜.rad k) := ball_subset_ball (by linarith [𝒜.rad_pos k])
    have heq (ξ : RealModel m) (hξ : ξ ∈ S) :
        ∑ p, ∑ q, chartInvRealCoeff 𝒜 τ k ξ p q *
          fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) ξ
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
        2 * (f (𝒜.chartInv k ξ) + u (𝒜.chartInv k ξ)) := by
      rw [← kahlerLaplacian_chartInv_eq 𝒜 hτ k u.contMDiff (hS_sub hξ),
        halfLaplacianSubCLM_apply]
      ring
    have hf_hol := (hCf k f).mono_const (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ k)) zero_le)
    have hu_hol := (hCtr k u).2.2.2.2.1.mono_const (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ k)) zero_le)
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [heq x hx, heq y hy, Real.dist_eq]
    have h1 := hf_hol.dist_le hx hy
    have h2 := hu_hol.dist_le hx hy
    rw [Real.dist_eq] at h1 h2
    have hdiff : 2 * (f (𝒜.chartInv k x) + u (𝒜.chartInv k x)) -
        2 * (f (𝒜.chartInv k y) + u (𝒜.chartInv k y)) =
        2 * (f (𝒜.chartInv k x) - f (𝒜.chartInv k y)) +
          2 * (u (𝒜.chartInv k x) - u (𝒜.chartInv k y)) := by ring
    rw [hdiff]
    calc |2 * (f (𝒜.chartInv k x) - f (𝒜.chartInv k y)) +
            2 * (u (𝒜.chartInv k x) - u (𝒜.chartInv k y))|
        ≤ 2 * |f (𝒜.chartInv k x) - f (𝒜.chartInv k y)| +
            2 * |u (𝒜.chartInv k x) - u (𝒜.chartInv k y)| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos two_pos]
      _ ≤ 2 * (((Cfmax * ‖f‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ)) +
            2 * (((Ctrmax * S1_nn : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ)) := by
          gcongr
      _ = ((2 * Cfmax * ‖f‖₊ + 2 * Ctrmax * S1_nn : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
          push_cast; ring
  have hsch := hCsch (fun k ↦ (hcoeff k).2.1) (fun k ↦ (hcoeff k).2.2) u hu_C0 hK
  have hS1_bound : (S1_nn : ℝ) ≤ cε * (Mρtot : ℝ) * ‖f‖ + 2 * ‖u‖ * ε ^ (α : ℝ) := by
    have hterm (j : Fin 𝒜.N) :
        ‖(u.comp j).iteratedFDeriv 1‖ ≤ cε * ((Mρ j : ℝ) * ‖f‖) + 2 * ‖u.comp j‖ * ε ^ (α : ℝ) := by
      let g := u.comp j
      have hg_bdd (ξ : RealModel m) : ‖(g : RealModel m → ℝ) ξ‖ ≤ (Mρ j : ℝ) * ‖f‖ := by
        dsimp only [g]
        rw [Real.norm_eq_abs, u.comp_apply j ξ, 𝒜.loc_eq_partWeight_mul, abs_mul]
        exact mul_le_mul (hMρ j ξ) (hu_C0 _) (abs_nonneg _) (Mρ j).coe_nonneg
      have h1 :=
        (g.memHolder_iteratedFDeriv.holderWith.norm_fderiv_le_and_norm_iteratedFDeriv_two_le
          g.contDiff hg_bdd hε hε1).1
      have hH_le : (nnHolderNorm α (iteratedFDeriv ℝ 2 (g : RealModel m → ℝ)) : ℝ) ≤ ‖g‖ :=
        g.nnHolderNorm_iteratedFDeriv_le
      exact (BoundedContinuousFunction.norm_le (by positivity)).2 fun ξ ↦ by
        rw [← CkHolderSpace.iteratedFDeriv_eq, Fin.val_one, norm_iteratedFDeriv_one]
        exact (h1 ξ).trans (by gcongr)
    calc (S1_nn : ℝ) = ∑ j : Fin 𝒜.N, ‖(u.comp j).iteratedFDeriv 1‖ := by
          simp only [S1_nn, NNReal.coe_sum, coe_nnNorm]
      _ ≤ ∑ j : Fin 𝒜.N, (cε * ((Mρ j : ℝ) * ‖f‖) + 2 * ‖u.comp j‖ * ε ^ (α : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = cε * (Mρtot : ℝ) * ‖f‖ + 2 * ‖u‖ * ε ^ (α : ℝ) := by
          rw [Finset.sum_add_distrib, u.norm_eq]
          have h1 : ∑ j : Fin 𝒜.N, cε * ((Mρ j : ℝ) * ‖f‖) = cε * (Mρtot : ℝ) * ‖f‖ := by
            simp only [Mρtot, NNReal.coe_sum, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          have h2 : ∑ j : Fin 𝒜.N, 2 * ‖u.comp j‖ * ε ^ (α : ℝ) =
              2 * (∑ j : Fin 𝒜.N, ‖u.comp j‖) * ε ^ (α : ℝ) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
          rw [h1, h2]
  have habs : 2 * (Csch : ℝ) * Ctrmax * (2 * ‖u‖ * ε ^ (α : ℝ)) ≤ (1 / 2 : ℝ) * ‖u‖ := by
    have h1 := mul_le_mul_of_nonneg_right hεC (norm_nonneg u)
    linarith
  have hraw : ‖u‖ ≤ (Csch : ℝ) * (2 * Cfmax * ‖f‖ + 2 * Ctrmax * (S1_nn : ℝ) + ‖f‖) := by
    simpa only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_ofNat, coe_nnNorm] using hsch
  have hstep : ‖u‖ ≤ (Csch : ℝ) * (2 * Cfmax + 1 + 2 * Ctrmax * cε * Mρtot) * ‖f‖ +
      (1 / 2 : ℝ) * ‖u‖ := by
    have hmul := mul_le_mul_of_nonneg_left hS1_bound
      (show 0 ≤ 2 * (Csch : ℝ) * Ctrmax by positivity)
    linarith
  have hfinal : ‖u‖ ≤ (2 * (Csch : ℝ) * (2 * Cfmax + 1 + 2 * Ctrmax * cε * Mρtot)) * ‖f‖ := by
    linarith
  exact hfinal.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg f))

end LinearOperator

/-! ### Part 4: Mollification, surjectivity, and continuous linear equivalence -/

section Surjectivity

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {b : Basis (Fin (m + 1)) ℂ E}

omit [FiniteDimensional ℂ E] in
/-- Lifting a smooth function on `RealModel m` supported in `closedBall (𝒜.center k) (5r/8)` to a
global smooth function on `M` via the `k`-th chart. -/
private lemma contMDiff_chartLift (𝒜 : FiniteHolomorphicAtlas b M) (k : Fin 𝒜.N)
    {g : RealModel m → ℝ} (hg : ContDiff ℝ ∞ g)
    (hts : tsupport g ⊆ closedBall (𝒜.center k) (5 * 𝒜.rad k / 8)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞
      ((extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source.indicator fun y ↦ g (𝒜.chartMap k y)) := by
  let F : M → ℝ := (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source.indicator fun y ↦ g (𝒜.chartMap k y)
  intro x
  by_cases hx : x ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source
  · have hopen := isOpen_extChartAt_source (I := 𝓘(ℝ, E)) (𝒜.pt k)
    have hev : F =ᶠ[𝓝 x] fun y ↦ g (𝒜.chartMap k y) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact indicator_of_mem hy _
    have hcomp : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y ↦ g (𝒜.chartMap k y))
        (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source :=
      hg.contMDiff.comp_contMDiffOn (𝒜.contMDiffOn_chartMap k)
    exact (hcomp.contMDiffAt (hopen.mem_nhds hx)).congr_of_eventuallyEq hev
  · let K : Set M := 𝒜.chartInv k '' closedBall (𝒜.center k) (5 * 𝒜.rad k / 8)
    have hK_cpt : IsCompact K :=
      (isCompact_closedBall _ _).image_of_continuousOn
        ((𝒜.contMDiffOn_chartInv k).continuousOn.mono
          (closedBall_subset_closedBall (by linarith [𝒜.rad_pos k])))
    have hK_sub : K ⊆ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source := by
      rintro _ ⟨η, hη, rfl⟩
      exact 𝒜.chartInv_mem_source k (closedBall_subset_closedBall (by linarith [𝒜.rad_pos k]) hη)
    have hxK : x ∉ K := fun h ↦ hx (hK_sub h)
    have hev : F =ᶠ[𝓝 x] 0 := by
      filter_upwards [hK_cpt.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      by_cases hyS : y ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source
      · rw [show F y = g (𝒜.chartMap k y) from indicator_of_mem hyS _]
        refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hy ?_
        exact ⟨𝒜.chartMap k y, hts hmem, 𝒜.chartInv_chartMap k hyS⟩
      · exact indicator_of_notMem hyS _
    exact contMDiffAt_const.congr_of_eventuallyEq hev

omit [FiniteDimensional ℂ E] in
/-- Smooth approximation of `f : ManifoldHolder 𝒜 α` by global smooth functions `fseq n` with
uniformly bounded `ManifoldHolder` norms and uniform convergence on `M`. -/
private lemma exists_smooth_mollify_seq (𝒜 : FiniteHolomorphicAtlas b M)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) (f : ManifoldHolder 𝒜 α) :
    ∃ (fseq : ℕ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (B : ℝ),
      0 ≤ B ∧ (∀ n, ‖ManifoldHolder.ofSmooth (𝒜 := 𝒜) (fseq n) hα1‖ ≤ B) ∧
      ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x : M, |fseq n x - f x| ≤ ε := by
  by_cases hN : 𝒜.N = 0
  · refine ⟨fun _ ↦ ⟨fun _ ↦ 0, contMDiff_const⟩, 0, le_rfl, fun _ ↦ ?_,
      fun ε hε ↦ ⟨0, fun _ _ x ↦ ?_⟩⟩
    · rw [ManifoldHolder.norm_eq]
      exact le_of_eq (Finset.sum_eq_zero fun k _ ↦
        False.elim (Nat.not_lt_zero k.1 (by simpa [hN] using k.2)))
    · have hfx : f x = 0 := by
        change 𝒜.reconstruct (fun k ↦ f.comp k) x = 0
        rw [𝒜.reconstruct_apply]
        exact Finset.sum_eq_zero fun k _ ↦
          False.elim (Nat.not_lt_zero k.1 (by simpa [hN] using k.2))
      simp [hfx, hε.le]
  · have hne : (Finset.univ : Finset (Fin 𝒜.N)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hN⟩, Finset.mem_univ _⟩
    let rmin : ℝ := Finset.univ.inf' hne (fun k : Fin 𝒜.N ↦ 𝒜.rad k / 8)
    have hrmin : 0 < rmin := (Finset.lt_inf'_iff _).2 fun k _ ↦ by linarith [𝒜.rad_pos k]
    have hrmin_le (k : Fin 𝒜.N) : rmin ≤ 𝒜.rad k / 8 := Finset.inf'_le _ (Finset.mem_univ k)
    let μ : Measure (RealModel m) := volume
    let ρ (n : ℕ) : ContDiffBump (0 : RealModel m) := ContDiffBump.shrinking hrmin n
    let g (k : Fin 𝒜.N) (n : ℕ) : RealModel m → ℝ :=
      (ρ n).normed μ ⋆[lsmul ℝ ℝ, μ] (f.comp k : RealModel m → ℝ)
    have hg_cd (k : Fin 𝒜.N) (n : ℕ) : ContDiff ℝ ∞ (g k n) :=
      (ρ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
        (ρ n).contDiff_normed (f.comp k).continuous.locallyIntegrable
    have hg_ts (k : Fin 𝒜.N) (n : ℕ) :
        tsupport (g k n) ⊆ closedBall (𝒜.center k) (5 * 𝒜.rad k / 8) := by
      intro ξ hξ
      rcases (ρ n).tsupport_normed_convolution_subset (μ := μ) hξ with ⟨a, ha, c, hc, rfl⟩
      have ha' : dist a 0 ≤ rmin := by
        have h1 : dist a 0 ≤ (ρ n).rOut := mem_closedBall.1 ha
        have h2 : (ρ n).rOut ≤ rmin := by
          rw [ContDiffBump.rOut_shrinking]
          exact div_le_self hrmin.le (le_add_of_nonneg_left (Nat.cast_nonneg n))
        exact h1.trans h2
      have hc' : dist c (𝒜.center k) ≤ 𝒜.rad k / 2 :=
        mem_closedBall.1 (f.tsupport_comp_subset k hc)
      rw [mem_closedBall]
      calc dist (a + c) (𝒜.center k)
          = dist (a + c) (0 + 𝒜.center k) := by rw [zero_add]
        _ ≤ dist a 0 + dist c (𝒜.center k) := dist_add_add_le _ _ _ _
        _ ≤ rmin + 𝒜.rad k / 2 := add_le_add ha' hc'
        _ ≤ 5 * 𝒜.rad k / 8 := by linarith [hrmin_le k]
    have hg_bdd (k : Fin 𝒜.N) (n : ℕ) (ξ : RealModel m) : |g k n ξ| ≤ ‖f.comp k‖₊ := by
      simpa [Real.norm_eq_abs] using
        (ρ n).norm_normed_convolution_le (μ := μ)
          (fun η ↦ (f.comp k).norm_apply_le η) ξ
    have hg_hol (k : Fin 𝒜.N) (n : ℕ) : HolderWith ‖f.comp k‖₊ α (g k n) := by
      refine holderOnWith_univ.1 (HolderOnWith.of_dist_le fun x _ y _ ↦
        (ρ n).dist_normed_convolution_le_of_dist_sub_le (f.comp k).continuous fun t ↦ ?_)
      simpa only [dist_sub_right] using (f.comp k).holderWith_nnnorm.dist_le (x - t) (y - t)
    have hg_approx (k : Fin 𝒜.N) (n : ℕ) (ξ : RealModel m) :
        |g k n ξ - (f.comp k) ξ| ≤ ‖f.comp k‖ * (ρ n).rOut ^ (α : ℝ) := by
      rw [← Real.dist_eq]
      exact (ρ n).dist_normed_convolution_le_mul_rpow (f.comp k).continuous
        (fun x y _ ↦ (f.comp k).holderWith_nnnorm.dist_le x y) (norm_nonneg _) ξ
    let fseq (n : ℕ) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
      ⟨fun x ↦ 𝒜.reconstruct (fun k ↦ g k n) x, by
        have hfn : (fun x ↦ 𝒜.reconstruct (fun k ↦ g k n) x) =
            fun x ↦ ∑ k : Fin 𝒜.N,
              (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source.indicator
                (fun y ↦ g k n (𝒜.chartMap k y)) x :=
          funext fun x ↦ 𝒜.reconstruct_apply (fun k ↦ g k n) x
        rw [hfn]
        exact ContMDiff.sum fun k _ ↦ contMDiff_chartLift 𝒜 k (hg_cd k n) (hg_ts k n)⟩
    have hpull (j k : Fin 𝒜.N) := exists_pullLoc_holder_bounds 𝒜 j k (α := α)
    choose Cjk hCjk using hpull
    obtain ⟨Cchart, hCchart⟩ := ManifoldHolder.exists_norm_ofChartHolder_le 𝒜 hα1
    let Cmax : ℝ≥0 := ∑ j : Fin 𝒜.N, ∑ k : Fin 𝒜.N, Cjk j k
    have hCjk_le (j k : Fin 𝒜.N) : Cjk j k ≤ Cmax :=
      (Finset.single_le_sum (f := Cjk j) (fun _ _ ↦ zero_le) (Finset.mem_univ k)).trans
        (Finset.single_le_sum (f := fun i ↦ ∑ r, Cjk i r) (fun _ _ ↦ zero_le) (Finset.mem_univ j))
    refine ⟨fseq, Cchart * 𝒜.N * (1 + 2 * Cmax) * ‖f‖, by positivity, fun n ↦ ?_, fun ε hε ↦ ?_⟩
    · have hfn_bdd (k : Fin 𝒜.N) (ξ : RealModel m)
          (hξ : ξ ∈ ball (𝒜.center k) (3 * 𝒜.rad k / 4)) :
          |fseq n (𝒜.chartInv k ξ)| ≤ ‖f‖₊ := by
        have hS_sub : ball (𝒜.center k) (3 * 𝒜.rad k / 4) ⊆ ball (𝒜.center k) (𝒜.rad k) :=
          ball_subset_ball (by linarith [𝒜.rad_pos k])
        have heq : fseq n (𝒜.chartInv k ξ) = ∑ j : Fin 𝒜.N, 𝒜.pullLoc j k (g j n) ξ :=
          𝒜.reconstruct_chartInv_eq_sum_pullLoc (fun j ↦ g j n) k (hS_sub hξ)
        rw [heq]
        calc |∑ j : Fin 𝒜.N, 𝒜.pullLoc j k (g j n) ξ|
            ≤ ∑ j : Fin 𝒜.N, |𝒜.pullLoc j k (g j n) ξ| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin 𝒜.N, ‖f.comp j‖ :=
              Finset.sum_le_sum fun j _ ↦
                (hCjk j k (g j n) ‖f.comp j‖₊ ‖f.comp j‖₊ (hg_ts j n) (hg_bdd j n)
                  (hg_hol j n)).1 ξ hξ
          _ = ‖f‖ := f.norm_eq.symm
      have hfn_hol (k : Fin 𝒜.N) :
          HolderOnWith (2 * Cmax * ‖f‖₊) α (fun ξ ↦ fseq n (𝒜.chartInv k ξ))
            (ball (𝒜.center k) (3 * 𝒜.rad k / 4)) := by
        let S := ball (𝒜.center k) (3 * 𝒜.rad k / 4)
        have hS_sub : S ⊆ ball (𝒜.center k) (𝒜.rad k) :=
          ball_subset_ball (by linarith [𝒜.rad_pos k])
        have heq (ξ : RealModel m) (hξ : ξ ∈ S) :
            fseq n (𝒜.chartInv k ξ) = ∑ j : Fin 𝒜.N, 𝒜.pullLoc j k (g j n) ξ :=
          𝒜.reconstruct_chartInv_eq_sum_pullLoc (fun j ↦ g j n) k (hS_sub hξ)
        have hsum := holderOnWith_finset_sum (t := Finset.univ) (s := S) fun j _ ↦
          (hCjk j k (g j n) ‖f.comp j‖₊ ‖f.comp j‖₊ (hg_ts j n) (hg_bdd j n) (hg_hol j n)).2
        refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
        rw [heq x hx, heq y hy]
        refine (hsum.dist_le hx hy).trans
          (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
        have hle : ∑ j : Fin 𝒜.N, Cjk j k * (‖f.comp j‖₊ + ‖f.comp j‖₊) ≤
            2 * Cmax * ‖f‖₊ := by
          have hf_eq : ‖f‖₊ = ∑ j : Fin 𝒜.N, ‖f.comp j‖₊ := by
            rw [← NNReal.coe_inj]; push_cast; exact f.norm_eq
          rw [hf_eq, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have := hCjk_le j k
          calc Cjk j k * (‖f.comp j‖₊ + ‖f.comp j‖₊) = 2 * Cjk j k * ‖f.comp j‖₊ := by ring
            _ ≤ 2 * Cmax * ‖f.comp j‖₊ := by gcongr
        exact_mod_cast hle
      have hfn_eq : ManifoldHolder.ofSmooth (𝒜 := 𝒜) (fseq n) hα1 =
          ManifoldHolder.ofChartHolder (𝒜 := 𝒜) (fseq n) hα0 hα1
            (fun k ↦ ⟨‖f‖₊, hfn_bdd k⟩) (fun k ↦ ⟨2 * Cmax * ‖f‖₊, hfn_hol k⟩) :=
        ManifoldHolder.ext fun x ↦ by
          rw [ManifoldHolder.ofSmooth_apply, ManifoldHolder.ofChartHolder_apply]
      rw [hfn_eq]
      have hnb := hCchart (fseq n) hα0 (fun _ ↦ ‖f‖₊) (fun _ ↦ 2 * Cmax * ‖f‖₊) hfn_bdd hfn_hol
      refine hnb.trans (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    · have htend : Tendsto (fun n ↦ ‖f‖ * (ρ n).rOut ^ (α : ℝ)) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          ((ContDiffBump.tendsto_rOut_shrinking hrmin).rpow_const_nhds_zero
            (NNReal.coe_pos.2 hα0)).const_mul ‖f‖
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 htend) ε hε
      refine ⟨N₀, fun n hn x ↦ ?_⟩
      have hdiff : fseq n x - f x = ∑ k : Fin 𝒜.N,
          (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source.indicator
            (fun y ↦ g k n (𝒜.chartMap k y) - (f.comp k) (𝒜.chartMap k y)) x := by
        change 𝒜.reconstruct (fun k ↦ g k n) x - 𝒜.reconstruct (fun k ↦ f.comp k) x = _
        rw [𝒜.reconstruct_apply, 𝒜.reconstruct_apply, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hx : x ∈ (chartAt E (𝒜.pt k)).source
        · rw [extChartAt_source, indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx]
        · rw [extChartAt_source, indicator_of_notMem hx, indicator_of_notMem hx,
            indicator_of_notMem hx, sub_zero]
      rw [hdiff]
      calc |∑ k : Fin 𝒜.N, (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source.indicator
              (fun y ↦ g k n (𝒜.chartMap k y) - (f.comp k) (𝒜.chartMap k y)) x|
          ≤ ∑ k : Fin 𝒜.N, |(extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source.indicator
              (fun y ↦ g k n (𝒜.chartMap k y) - (f.comp k) (𝒜.chartMap k y)) x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin 𝒜.N, ‖f.comp k‖ * (ρ n).rOut ^ (α : ℝ) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            by_cases hx : x ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source
            · rw [indicator_of_mem hx]; exact hg_approx k n _
            · rw [indicator_of_notMem hx, abs_zero]
              exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (ρ n).rOut_pos.le _)
        _ = ‖f‖ * (ρ n).rOut ^ (α : ℝ) := by rw [← Finset.sum_mul, f.norm_eq]
        _ ≤ ε := by
            have := hN₀ n hn
            have hnn : 0 ≤ ‖f‖ * (ρ n).rOut ^ (α : ℝ) :=
              mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (ρ n).rOut_pos.le _)
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at this
            exact this.le

/-- **Surjectivity of `(1/2) Δ_{g_τ} - I`** on `C^{2,α}(M)` for `0 < α < 1`: mollify `f` to smooth
`f_n`, solve `(1/2) Δ_{g_τ} u_n - u_n = f_n` smoothly, control `‖u_n‖_{C^{2,α}}` uniformly by
coercivity, and pass to the `C^{2,α}` limit using interpolation and `HessianLimit`. -/
theorem halfLaplacianSubCLM_surjective [CompactSpace M] [ConnectedSpace M]
    (𝒜 : FiniteHolomorphicAtlas b M) {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) :
    Function.Surjective (halfLaplacianSubCLM 𝒜 hτ hα0 hα1.le) := by
  obtain ⟨Ccoer, hCcoer⟩ := exists_norm_le_halfLaplacianSub 𝒜 hτ hα0 hα1
  intro f
  obtain ⟨fseq, Bf, hBf0, hf_bdd, hf_unif⟩ := exists_smooth_mollify_seq 𝒜 hα0 hα1.le f
  have hsol (n : ℕ) :=
    PaperLib.Geometry.Kahler.existsUnique_smooth_kahlerLaplacian_sub_eq hτ
      (by positivity : (0 : ℝ) < 2⁻¹) ⟨fun _ ↦ 1, contMDiff_const⟩ (fun _ ↦ one_pos) (fseq n)
  choose useq huseq_eq _ using hsol
  let U (n : ℕ) : ManifoldC2Holder 𝒜 α := ManifoldC2Holder.ofSmooth (𝒜 := 𝒜) (useq n) hα1.le
  have hLU (n : ℕ) : halfLaplacianSubCLM 𝒜 hτ hα0 hα1.le (U n) =
      ManifoldHolder.ofSmooth (𝒜 := 𝒜) (fseq n) hα1.le := by
    refine ManifoldHolder.ext fun x ↦ ?_
    rw [halfLaplacianSubCLM_apply, ManifoldHolder.ofSmooth_apply]
    have hcoe : (U n : M → ℝ) = (useq n : M → ℝ) :=
      funext fun y ↦ ManifoldC2Holder.ofSmooth_apply _ _ y
    rw [hcoe]
    simpa only [ContMDiffMap.coeFn_mk, one_mul] using huseq_eq n x
  let B : ℝ≥0 := Ccoer * Bf.toNNReal
  have hU_bdd (n : ℕ) : ‖U n‖ ≤ B := by
    calc ‖U n‖ ≤ Ccoer * ‖halfLaplacianSubCLM 𝒜 hτ hα0 hα1.le (U n)‖ := hCcoer (U n)
      _ = Ccoer * ‖ManifoldHolder.ofSmooth (𝒜 := 𝒜) (fseq n) hα1.le‖ := by rw [hLU n]
      _ ≤ Ccoer * Bf := mul_le_mul_of_nonneg_left (hf_bdd n) Ccoer.coe_nonneg
      _ = (B : ℝ) := by simp only [B]; push_cast; rw [Real.coe_toNNReal Bf hBf0]
  -- `useq n` is uniformly Cauchy on `M` by the maximum principle.
  have hu_cauchy : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ j ≥ N₀, ∀ x : M, |useq n x - useq j x| ≤ ε := by
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hf_unif (ε / 2) (half_pos hε)
    refine ⟨N₀, fun n hn j hj x ↦ ?_⟩
    have hdiff_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (fun y ↦ useq n y - useq j y) :=
      ((useq n).contMDiff.sub (useq j).contMDiff).of_le (by simp)
    have hdiff_eq (y : M) :
        (2⁻¹ : ℝ) * hτ.kahlerLaplacian (fun z ↦ useq n z - useq j z) y - (useq n y - useq j y) =
        fseq n y - fseq j y := by
      have hsub_u : ((U n - U j : ManifoldC2Holder 𝒜 α) : M → ℝ) = fun z ↦ useq n z - useq j z := by
        ext z; simp [U, ManifoldC2Holder.sub_apply]
      have h1 := halfLaplacianSubCLM_apply 𝒜 hτ hα0 hα1.le (U n - U j) y
      rw [map_sub, ManifoldHolder.sub_apply, hLU n, hLU j, ManifoldHolder.ofSmooth_apply,
        ManifoldHolder.ofSmooth_apply, hsub_u] at h1
      exact h1.symm
    refine (PaperLib.Geometry.Kahler.abs_le_of_kahlerLaplacian_sub hτ (c := (2⁻¹ : ℝ))
      (by positivity) one_pos (fun _ ↦ le_rfl) hdiff_cd (fun y ↦ ?_) x).trans_eq (div_one _)
    rw [one_mul, hdiff_eq y]
    calc |fseq n y - fseq j y|
        = |(fseq n y - f y) - (fseq j y - f y)| := by ring_nf
      _ ≤ |fseq n y - f y| + |fseq j y - f y| := abs_sub _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (hN₀ n hn y) (hN₀ j hj y)
      _ = ε := add_halves ε
  have hpoint_cauchy (x : M) : CauchySeq (fun n ↦ useq n x) :=
    Metric.cauchySeq_iff.2 fun ε hε ↦ by
      obtain ⟨N₀, hN₀⟩ := hu_cauchy (ε / 2) (half_pos hε)
      exact ⟨N₀, fun n hn j hj ↦ by
        rw [Real.dist_eq]; exact (hN₀ n hn j hj x).trans_lt (half_lt_self hε)⟩
  choose u hu_lim using fun x ↦ cauchySeq_tendsto_of_complete (hpoint_cauchy x)
  have hu_unif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x : M, |useq n x - u x| ≤ ε := by
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hu_cauchy ε hε
    refine ⟨N₀, fun n hn x ↦ ?_⟩
    exact le_of_tendsto (tendsto_const_nhds.sub (hu_lim x)).abs
      (Filter.eventually_atTop.2 ⟨N₀, fun j hj ↦ hN₀ n hn j hj x⟩)
  -- For each chart `k`, pass `(U n).comp k → 𝒜.loc k u` in `C^{2,α}(RealModel m)`.
  have hρ_bdd (k : Fin 𝒜.N) : ∃ M : ℝ≥0, ∀ ξ, |𝒜.partWeight k ξ| ≤ M := by
    have hcpt : HasCompactSupport (𝒜.partWeight k) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
        ((subset_tsupport _).trans (𝒜.tsupport_partWeight_subset k))
    obtain ⟨M, hM, -⟩ :=
      exists_holderWith_and_abs_le_of_compact_smooth hα1.le (𝒜.contDiff_partWeight k) hcpt
    exact ⟨M, hM⟩
  choose Mρ hMρ using hρ_bdd
  have hloc_reg (k : Fin 𝒜.N) :
      ContDiff ℝ 2 (𝒜.loc k u) ∧
      (∀ i ≤ 2, ∃ C : ℝ, ∀ ξ, ‖iteratedFDeriv ℝ i (𝒜.loc k u) ξ‖ ≤ C) ∧
      MemHolder α (iteratedFDeriv ℝ 2 (𝒜.loc k u)) := by
    let vn (n : ℕ) : RealModel m → ℝ := ((U n).comp k : RealModel m → ℝ)
    have hvn_norm (n : ℕ) : ‖(U n).comp k‖ ≤ B := by
      have h1 : ‖(U n).comp k‖ ≤ ∑ j : Fin 𝒜.N, ‖(U n).comp j‖ :=
        Finset.single_le_sum (fun j _ ↦ norm_nonneg _) (Finset.mem_univ k)
      rw [← (U n).norm_eq] at h1
      exact h1.trans (hU_bdd n)
    have hvn_unif : TendstoUniformly vn (𝒜.loc k u) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      let δ := ε / (2 * ((Mρ k : ℝ) + 1))
      have hδ : 0 < δ := by positivity
      obtain ⟨N₀, hN₀⟩ := hu_unif δ hδ
      filter_upwards [Filter.eventually_ge_atTop N₀] with n hn ξ
      rw [Real.dist_eq, show vn n ξ = 𝒜.loc k (useq n) ξ by
        dsimp only [vn]; rw [(U n).comp_apply k ξ]; simp [U, 𝒜.loc_eq_partWeight_mul]]
      rw [𝒜.loc_eq_partWeight_mul, 𝒜.loc_eq_partWeight_mul, ← mul_sub, abs_mul, abs_sub_comm]
      calc |𝒜.partWeight k ξ| * |useq n (𝒜.chartInv k ξ) - u (𝒜.chartInv k ξ)|
          ≤ (Mρ k : ℝ) * δ := mul_le_mul (hMρ k ξ) (hN₀ n hn _) (abs_nonneg _) (Mρ k).coe_nonneg
        _ < ((Mρ k : ℝ) + 1) * δ := by nlinarith
        _ = ε / 2 := by dsimp only [δ]; field_simp
        _ < ε := half_lt_self hε
    have hvn_diff (n : ℕ) : DifferentiableOn ℝ (vn n) univ :=
      ((U n).comp k).contDiff.differentiable (by norm_num) |>.differentiableOn
    have hvn_D1_hol (n : ℕ) : HolderOnWith (3 * B) α (fderiv ℝ (vn n)) univ := by
      have h := ((U n).comp k).holderWith_iteratedFDeriv_of_le hα1.le (by decide : 1 ≤ 2)
      refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
      have heq : ‖fderiv ℝ (vn n) x - fderiv ℝ (vn n) y‖ =
          ‖iteratedFDeriv ℝ 1 (vn n) x - iteratedFDeriv ℝ 1 (vn n) y‖ := by
        rw [← (continuousMultilinearCurryFin1 ℝ (RealModel m) ℝ).norm_map, map_sub]
        congr 1; ext v; simp
      rw [dist_eq_norm, heq, ← dist_eq_norm]
      refine (h.dist_le x y).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
      have hle : 3 * ‖(U n).comp k‖₊ ≤ 3 * B := by
        rw [← NNReal.coe_le_coe]; push_cast; linarith [hvn_norm n]
      exact_mod_cast hle
    have hvn_D2_hol (n : ℕ) : HolderOnWith B α (fderiv ℝ (fderiv ℝ (vn n))) univ := by
      have h := ((U n).comp k).holderWith_fderiv_fderiv
      refine (h.holderOnWith univ).mono_const ?_
      rw [← NNReal.coe_le_coe]
      exact ((U n).comp k).nnHolderNorm_iteratedFDeriv_le.trans (hvn_norm n)
    -- Step 1: `C¹` limit on `univ`.
    have hvn_loc : TendstoLocallyUniformlyOn vn (𝒜.loc k u) atTop univ :=
      tendstoLocallyUniformlyOn_univ.2 hvn_unif.tendstoLocallyUniformly
    obtain ⟨hcd1, -⟩ := contDiffOn_one_and_holderOnWith_fderiv_of_tendstoLocallyUniformlyOn
      hα0 isOpen_univ (Filter.Eventually.of_forall hvn_diff) hvn_loc
      (Filter.Eventually.of_forall hvn_D1_hol)
    -- Upgrade pointwise convergence of `fderiv ℝ (vn n)` to uniform convergence via interpolation!
    have hD1_unif : TendstoUniformly (fun n ↦ fderiv ℝ (vn n)) (fderiv ℝ (𝒜.loc k u)) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      obtain ⟨δ, hδ, hδ1, hδB⟩ :=
        Real.exists_pos_le_one_mul_rpow_le (4 * (B : ℝ)) (NNReal.coe_pos.2 hα0)
          (by positivity : 0 < ε / 4)
      let cδ : ℝ := 34 / δ + 32 / δ ^ 2
      have hcδ : 0 < cδ := by positivity
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
        ((Metric.tendstoUniformly_iff.1 hvn_unif) (ε / (8 * cδ)) (by positivity))
      have hD1_pt (ξ : RealModel m) :
          Tendsto (fun n ↦ fderiv ℝ (vn n) ξ) atTop (𝓝 (fderiv ℝ (𝒜.loc k u) ξ)) :=
        tendsto_fderiv_of_tendstoLocallyUniformlyOn_of_holderOnWith hα0 isOpen_univ
          (Filter.Eventually.of_forall hvn_diff) hvn_loc
          (Filter.Eventually.of_forall hvn_D1_hol) (mem_univ ξ)
      filter_upwards [Filter.eventually_ge_atTop N₀] with n hn ξ
      have hpair (j : ℕ) (hj : N₀ ≤ j) :
          ‖fderiv ℝ (vn j) ξ - fderiv ℝ (vn n) ξ‖ ≤ ε / 4 + 4 * (B : ℝ) * δ ^ (α : ℝ) := by
        let w : RealModel m → ℝ := fun η ↦ vn j η - vn n η
        have hw_cd : ContDiff ℝ 2 w := ((U j).comp k).contDiff.sub ((U n).comp k).contDiff
        have hw_M (η : RealModel m) : ‖w η‖ ≤ ε / (4 * cδ) := by
          rw [Real.norm_eq_abs, ← Real.dist_eq]
          calc dist (vn j η) (vn n η) ≤ dist (vn j η) (𝒜.loc k u η) + dist (𝒜.loc k u η) (vn n η) :=
                dist_triangle _ _ _
            _ ≤ ε / (8 * cδ) + ε / (8 * cδ) := by
                have h1 := hN₀ j hj η; rw [dist_comm] at h1
                exact add_le_add h1.le (hN₀ n hn η).le
            _ = ε / (4 * cδ) := by field_simp; ring
        have hsub_D2 (η : RealModel m) : iteratedFDeriv ℝ 2 w η =
            iteratedFDeriv ℝ 2 (vn j) η - iteratedFDeriv ℝ 2 (vn n) η :=
          congrFun (iteratedFDeriv_sub ((U j).comp k).contDiff ((U n).comp k).contDiff) η
        have hw_hol : HolderWith (2 * B) α (iteratedFDeriv ℝ 2 w) := by
          refine holderOnWith_univ.1 (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
          rw [hsub_D2 x, hsub_D2 y]
          have hj_h : dist (iteratedFDeriv ℝ 2 (vn j) x) (iteratedFDeriv ℝ 2 (vn j) y) ≤
              (B : ℝ) * dist x y ^ (α : ℝ) :=
            (((U j).comp k).memHolder_iteratedFDeriv.holderWith.dist_le x y).trans
              (mul_le_mul_of_nonneg_right
                (((U j).comp k).nnHolderNorm_iteratedFDeriv_le.trans (hvn_norm j))
                (Real.rpow_nonneg dist_nonneg _))
          have hn_h : dist (iteratedFDeriv ℝ 2 (vn n) x) (iteratedFDeriv ℝ 2 (vn n) y) ≤
              (B : ℝ) * dist x y ^ (α : ℝ) :=
            (((U n).comp k).memHolder_iteratedFDeriv.holderWith.dist_le x y).trans
              (mul_le_mul_of_nonneg_right
                (((U n).comp k).nnHolderNorm_iteratedFDeriv_le.trans (hvn_norm n))
                (Real.rpow_nonneg dist_nonneg _))
          calc dist (iteratedFDeriv ℝ 2 (vn j) x - iteratedFDeriv ℝ 2 (vn n) x)
                (iteratedFDeriv ℝ 2 (vn j) y - iteratedFDeriv ℝ 2 (vn n) y)
              ≤ dist (iteratedFDeriv ℝ 2 (vn j) x) (iteratedFDeriv ℝ 2 (vn j) y) +
                  dist (iteratedFDeriv ℝ 2 (vn n) x) (iteratedFDeriv ℝ 2 (vn n) y) :=
                dist_sub_sub_le _ _ _ _
            _ ≤ (B : ℝ) * dist x y ^ (α : ℝ) + (B : ℝ) * dist x y ^ (α : ℝ) := add_le_add hj_h hn_h
            _ = ((2 * B : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by push_cast; ring
        have h1 := (hw_hol.norm_fderiv_le_and_norm_iteratedFDeriv_two_le hw_cd hw_M hδ hδ1).1 ξ
        have hfd_w : fderiv ℝ w ξ = fderiv ℝ (vn j) ξ - fderiv ℝ (vn n) ξ :=
          fderiv_sub (((U j).comp k).contDiff.differentiable (by norm_num) ξ)
            (((U n).comp k).contDiff.differentiable (by norm_num) ξ)
        rw [hfd_w] at h1
        refine h1.trans (le_of_eq ?_)
        have hc : cδ * (ε / (4 * cδ)) = ε / 4 := by field_simp
        push_cast; linarith
      have hlim_le : ‖fderiv ℝ (𝒜.loc k u) ξ - fderiv ℝ (vn n) ξ‖ ≤
          ε / 4 + 4 * (B : ℝ) * δ ^ (α : ℝ) :=
        le_of_tendsto ((hD1_pt ξ).sub tendsto_const_nhds).norm
          (Filter.eventually_atTop.2 ⟨N₀, hpair⟩)
      rw [dist_eq_norm]
      linarith [hlim_le, hδB]
    have hD1_diff (n : ℕ) : DifferentiableOn ℝ (fderiv ℝ (vn n)) univ :=
      ((((U n).comp k).contDiff.fderiv_right (m := 1) (by norm_num)).differentiable
        one_ne_zero).differentiableOn
    have hD1_loc : TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (vn n))
        (fderiv ℝ (𝒜.loc k u)) atTop univ :=
      tendstoLocallyUniformlyOn_univ.2 hD1_unif.tendstoLocallyUniformly
    obtain ⟨hcd2, hhol2⟩ :=
      contDiffOn_two_and_holderOnWith_fderiv_fderiv_of_tendstoLocallyUniformlyOn
        hα0 isOpen_univ (Filter.Eventually.of_forall hD1_diff)
        (hcd1.differentiableOn one_ne_zero) hD1_loc
        (Filter.Eventually.of_forall hvn_D2_hol)
    refine ⟨contDiffOn_univ.1 hcd2, fun i hi ↦ ⟨B, fun ξ ↦ ?_⟩, ?_⟩
    · interval_cases i
      · rw [norm_iteratedFDeriv_zero]
        exact le_of_tendsto (hvn_unif.tendsto_at ξ).norm
          (Filter.Eventually.of_forall fun n ↦
            (((U n).comp k).norm_apply_le ξ).trans (hvn_norm n))
      · rw [norm_iteratedFDeriv_one]
        exact le_of_tendsto (hD1_unif.tendsto_at ξ).norm
          (Filter.Eventually.of_forall fun n ↦ by
            have := ((U n).comp k).norm_iteratedFDeriv_apply_le (by decide : 1 ≤ 2) ξ
            rw [norm_iteratedFDeriv_one] at this
            exact this.trans (hvn_norm n))
      · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
        exact norm_fderiv_le_of_tendstoLocallyUniformlyOn_of_holderOnWith hα0 isOpen_univ
          (Filter.Eventually.of_forall hD1_diff) hD1_loc
          (Filter.Eventually.of_forall hvn_D2_hol)
          (Filter.Eventually.of_forall fun n ↦ by
            have := ((U n).comp k).norm_iteratedFDeriv_apply_le le_rfl ξ
            rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this
            exact this.trans (hvn_norm n))
          (mem_univ ξ)
    · refine ⟨B, holderOnWith_univ.1 (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)⟩
      have hd : dist (iteratedFDeriv ℝ 2 (𝒜.loc k u) x) (iteratedFDeriv ℝ 2 (𝒜.loc k u) y) =
          dist (fderiv ℝ (fderiv ℝ (𝒜.loc k u)) x) (fderiv ℝ (fderiv ℝ (𝒜.loc k u)) y) := by
        rw [← continuousMultilinearCurryFin2_iteratedFDeriv_two,
          ← continuousMultilinearCurryFin2_iteratedFDeriv_two]
        exact ((continuousMultilinearCurryFin2 ℝ (RealModel m) ℝ).isometry.dist_eq _ _).symm
      rw [hd]
      exact hhol2.dist_le (mem_univ x) (mem_univ y)
  let Ulim : ManifoldC2Holder 𝒜 α := ManifoldC2Holder.ofLoc u hloc_reg
  refine ⟨Ulim, ManifoldHolder.ext fun x ↦ ?_⟩
  rw [halfLaplacianSubCLM_apply]
  have hUlim_eq : (Ulim : M → ℝ) = u := funext fun y ↦ ManifoldC2Holder.ofLoc_apply u hloc_reg y
  rw [hUlim_eq]
  -- Pass the PDE `(1/2) Δ_τ (useq n) x - useq n x = fseq n x` to the limit at `x` in a chart.
  obtain ⟨k, hk⟩ := 𝒜.cover_quarter x
  let S := ball (𝒜.center k) (3 * 𝒜.rad k / 4)
  have hx_S : 𝒜.chartMap k x ∈ S := by
    have hb := 𝒜.chartMap_mem_ball_of_mem_chartPreimage k hk
    exact ball_subset_ball (by linarith [𝒜.rad_pos k]) hb
  have hx_eq : 𝒜.chartInv k (𝒜.chartMap k x) = x :=
    𝒜.chartInv_chartMap k (𝒜.mem_source_of_mem_chartPreimage k hk)
  obtain ⟨Ctr, hCtr⟩ := exists_chart_transition_bounds 𝒜 k hα1.le
  let wn (n : ℕ) : RealModel m → ℝ := fun η ↦ useq n (𝒜.chartInv k η)
  let w : RealModel m → ℝ := fun η ↦ u (𝒜.chartInv k η)
  have hwn_unif : TendstoUniformlyOn wn w atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hu_unif (ε / 2) (half_pos hε)
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn η _
    rw [Real.dist_eq, abs_sub_comm]
    exact (hN₀ n hn _).trans_lt (half_lt_self hε)
  have hwn_D1_hol (n : ℕ) : HolderOnWith (Ctr * B) α (fderiv ℝ (wn n)) S := by
    have h := (hCtr (U n)).2.2.2.2.2.1
    have hcoe : (fun η ↦ (U n) (𝒜.chartInv k η)) = wn n :=
      funext fun η ↦ ManifoldC2Holder.ofSmooth_apply _ _ _
    rw [hcoe] at h
    refine h.mono_const (mul_le_mul_of_nonneg_left ?_ zero_le)
    rw [← NNReal.coe_le_coe]; push_cast
    calc ∑ j : Fin 𝒜.N, (‖((U n).comp j).iteratedFDeriv 1‖ + ‖((U n).comp j).iteratedFDeriv 2‖)
        ≤ ∑ j : Fin 𝒜.N, ‖(U n).comp j‖ := Finset.sum_le_sum fun j _ ↦ by
            rw [CkHolderSpace.norm_eq, Fin.sum_univ_three]
            linarith [norm_nonneg (((U n).comp j).iteratedFDeriv 0),
              NNReal.coe_nonneg
                (nnHolderNorm α (iteratedFDeriv ℝ 2 ((U n).comp j : RealModel m → ℝ)))]
      _ = ‖U n‖ := (U n).norm_eq.symm
      _ ≤ B := hU_bdd n
  have hwn_D2_hol (n : ℕ) : HolderOnWith (Ctr * B) α (fderiv ℝ (fderiv ℝ (wn n))) S := by
    have h := (hCtr (U n)).2.2.2.2.2.2
    have hcoe : (fun η ↦ (U n) (𝒜.chartInv k η)) = wn n :=
      funext fun η ↦ ManifoldC2Holder.ofSmooth_apply _ _ _
    rw [hcoe] at h
    refine HolderOnWith.of_dist_le fun a ha b hb ↦ ?_
    have hd : dist (fderiv ℝ (fderiv ℝ (wn n)) a) (fderiv ℝ (fderiv ℝ (wn n)) b) =
        dist (iteratedFDeriv ℝ 2 (wn n) a) (iteratedFDeriv ℝ 2 (wn n) b) := by
      rw [← continuousMultilinearCurryFin2_iteratedFDeriv_two,
        ← continuousMultilinearCurryFin2_iteratedFDeriv_two]
      exact (continuousMultilinearCurryFin2 ℝ (RealModel m) ℝ).isometry.dist_eq _ _
    rw [hd]
    exact (h.dist_le ha hb).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hU_bdd n) Ctr.coe_nonneg)
        (Real.rpow_nonneg dist_nonneg _))
  have hwn_diff (n : ℕ) : DifferentiableOn ℝ (wn n) S := by
    have h := (hCtr (U n)).1
    have hcoe : (fun η ↦ (U n) (𝒜.chartInv k η)) = wn n :=
      funext fun η ↦ ManifoldC2Holder.ofSmooth_apply _ _ _
    rw [hcoe] at h
    exact h.differentiableOn (by norm_num)
  have hwn_D1_diff (n : ℕ) : DifferentiableOn ℝ (fderiv ℝ (wn n)) S := by
    have h := (hCtr (U n)).1
    have hcoe : (fun η ↦ (U n) (𝒜.chartInv k η)) = wn n :=
      funext fun η ↦ ManifoldC2Holder.ofSmooth_apply _ _ _
    rw [hcoe] at h
    exact (h.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).differentiableOn (by norm_num)
  -- Show `fderiv ℝ (wn n)` converges locally uniformly on `S` to `fderiv ℝ w`.
  have hD1_loc : TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (wn n)) (fderiv ℝ w) atTop S := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hKS hKcpt
    obtain ⟨δ0, hδ0, hthick0⟩ := hKcpt.exists_thickening_subset_open isOpen_ball hKS
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ1, hδ1, hδ1_le, hδ1B⟩ :=
      Real.exists_pos_le_one_mul_rpow_le (2 * (Ctr * B : ℝ≥0)) (NNReal.coe_pos.2 hα0)
        (by positivity : 0 < ε / 4)
    let r0 : ℝ := min (δ0 / 2) δ1
    have hr0_pos : 0 < r0 := lt_min (half_pos hδ0) hδ1
    have hr0_le1 : r0 ≤ δ1 := min_le_right _ _
    have hr0_S (z : RealModel m) (hz : z ∈ K) : ball z r0 ⊆ S :=
      (ball_subset_thickening hz r0).trans
        ((thickening_mono (by linarith [min_le_left (δ0 / 2) δ1]) K).trans hthick0)
    have hη_pos : 0 < ε * r0 / 32 := by positivity
    obtain ⟨N₀, hN₀⟩ := hu_unif (ε * r0 / 32) hη_pos
    have hD1_pt (z : RealModel m) (hz : z ∈ S) :
        Tendsto (fun n ↦ fderiv ℝ (wn n) z) atTop (𝓝 (fderiv ℝ w z)) :=
      tendsto_fderiv_of_tendstoLocallyUniformlyOn_of_holderOnWith hα0 isOpen_ball
        (Filter.Eventually.of_forall hwn_diff) hwn_unif.tendstoLocallyUniformlyOn
        (Filter.Eventually.of_forall hwn_D1_hol) hz
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn z hzK
    have hpair (j : ℕ) (hj : N₀ ≤ j) :
        ‖fderiv ℝ (wn j) z - fderiv ℝ (wn n) z‖ ≤ ε / 2 := by
      have hball : ball z r0 ⊆ S := hr0_S z hzK
      have herr (y : RealModel m) (hy : y ∈ ball z r0) : ‖wn j y - wn n y‖ ≤ ε * r0 / 16 := by
        rw [Real.norm_eq_abs]
        calc |useq j (𝒜.chartInv k y) - useq n (𝒜.chartInv k y)|
            = |(useq j (𝒜.chartInv k y) - u (𝒜.chartInv k y)) -
                (useq n (𝒜.chartInv k y) - u (𝒜.chartInv k y))| := by ring_nf
          _ ≤ |useq j (𝒜.chartInv k y) - u (𝒜.chartInv k y)| +
                |useq n (𝒜.chartInv k y) - u (𝒜.chartInv k y)| := abs_sub _ _
          _ ≤ ε * r0 / 32 + ε * r0 / 32 := add_le_add (hN₀ j hj _) (hN₀ n hn _)
          _ = ε * r0 / 16 := by ring
      have hop := ((hwn_D1_hol j).mono hball).norm_fderiv_sub_fderiv_le_of_norm_sub_le_ball
        ((hwn_D1_hol n).mono hball) ((hwn_diff j).mono hball) ((hwn_diff n).mono hball) herr hr0_pos
      have hr0_pow : 2 * ((Ctr * B : ℝ≥0) : ℝ) * r0 ^ (α : ℝ) ≤ ε / 4 := by
        calc 2 * ((Ctr * B : ℝ≥0) : ℝ) * r0 ^ (α : ℝ)
            ≤ 2 * ((Ctr * B : ℝ≥0) : ℝ) * δ1 ^ (α : ℝ) := by
              gcongr
          _ ≤ ε / 4 := hδ1B
      have h4 : 4 * (ε * r0 / 16) / r0 = ε / 4 := by field_simp; ring
      linarith
    have hlim_le : ‖fderiv ℝ w z - fderiv ℝ (wn n) z‖ ≤ ε / 2 :=
      le_of_tendsto ((hD1_pt z (hKS hzK)).sub tendsto_const_nhds).norm
        (Filter.eventually_atTop.2 ⟨N₀, hpair⟩)
    rw [dist_eq_norm]
    linarith
  have hD2_pt : Tendsto (fun n ↦ fderiv ℝ (fderiv ℝ (wn n)) (𝒜.chartMap k x)) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ w) (𝒜.chartMap k x))) :=
    tendsto_fderiv_of_tendstoLocallyUniformlyOn_of_holderOnWith hα0 isOpen_ball
      (Filter.Eventually.of_forall hwn_D1_diff) hD1_loc
      (Filter.Eventually.of_forall hwn_D2_hol) hx_S
  have hΔ_lim : Tendsto (fun n ↦ hτ.kahlerLaplacian (useq n) x) atTop
      (𝓝 (hτ.kahlerLaplacian u x)) := by
    have hΔn (n : ℕ) : hτ.kahlerLaplacian (useq n) x =
        ∑ p, ∑ q, chartInvRealCoeff 𝒜 τ k (𝒜.chartMap k x) p q *
          fderiv ℝ (fderiv ℝ (wn n)) (𝒜.chartMap k x)
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
      simpa only [hx_eq] using
        kahlerLaplacian_chartInv_eq 𝒜 hτ k ((useq n).contMDiff.of_le (by simp))
          (ball_subset_ball (by linarith [𝒜.rad_pos k]) hx_S)
    have hΔu : hτ.kahlerLaplacian u x =
        ∑ p, ∑ q, chartInvRealCoeff 𝒜 τ k (𝒜.chartMap k x) p q *
          fderiv ℝ (fderiv ℝ w) (𝒜.chartMap k x)
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
      have hu_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u := hUlim_eq ▸ Ulim.contMDiff
      simpa only [hx_eq] using
        kahlerLaplacian_chartInv_eq 𝒜 hτ k hu_cd
          (ball_subset_ball (by linarith [𝒜.rad_pos k]) hx_S)
    simp_rw [hΔn, hΔu]
    let evalSum : (RealModel m →L[ℝ] RealModel m →L[ℝ] ℝ) → ℝ := fun L ↦
      ∑ p, ∑ q, chartInvRealCoeff 𝒜 τ k (𝒜.chartMap k x) p q *
        L (EuclideanSpace.single p (1 : ℝ)) (EuclideanSpace.single q (1 : ℝ))
    have hcont_sum {κ : Type} (s : Finset κ) (g : κ → (RealModel m →L[ℝ] RealModel m →L[ℝ] ℝ) → ℝ)
        (hg : ∀ a ∈ s, Continuous (g a)) :
        Continuous (fun L ↦ ∑ a ∈ s, g a L) := by
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a t ha ih =>
        have hstep : (fun L ↦ ∑ y ∈ Finset.cons a t ha, g y L) =
            fun L ↦ g a L + ∑ y ∈ t, g y L := funext fun L ↦ Finset.sum_cons ha
        rw [hstep]
        exact (hg a (Finset.mem_cons_self a t)).add
          (ih fun y hy ↦ hg y (Finset.mem_cons_of_mem hy))
    have heval : Continuous evalSum :=
      hcont_sum Finset.univ _ fun p _ ↦ hcont_sum Finset.univ _ fun q _ ↦
        continuous_const.mul
          ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single q (1 : ℝ))).continuous.comp
            (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single p (1 : ℝ))).continuous)
    exact (heval.tendsto _).comp hD2_pt
  have hf_lim : Tendsto (fun n ↦ fseq n x) atTop (𝓝 (f x)) :=
    Metric.tendsto_atTop.2 fun ε hε ↦ by
      obtain ⟨N₀, hN₀⟩ := hf_unif (ε / 2) (half_pos hε)
      exact ⟨N₀, fun n hn ↦ by rw [Real.dist_eq]; exact (hN₀ n hn x).trans_lt (half_lt_self hε)⟩
  have hlhs_lim : Tendsto (fun n ↦ (2⁻¹ : ℝ) * hτ.kahlerLaplacian (useq n) x - useq n x) atTop
      (𝓝 ((2⁻¹ : ℝ) * hτ.kahlerLaplacian u x - u x)) :=
    (tendsto_const_nhds.mul hΔ_lim).sub (hu_lim x)
  have hlhs_eq : (fun n ↦ (2⁻¹ : ℝ) * hτ.kahlerLaplacian (useq n) x - useq n x) =
      fun n ↦ fseq n x :=
    funext fun n ↦ by simpa only [ContMDiffMap.coeFn_mk, one_mul] using huseq_eq n x
  rw [hlhs_eq] at hlhs_lim
  exact tendsto_nhds_unique hlhs_lim hf_lim

/-- **Invertibility of the linearized Monge–Ampère operator**: on a compact connected Kähler
manifold, for any Kähler metric `τ` and `0 < α < 1`, the operator `u ↦ (1/2) Δ_{g_τ} u - u` is a
continuous linear equivalence `ManifoldC2Holder 𝒜 α ≃L[ℝ] ManifoldHolder 𝒜 α`. -/
def halfLaplacianSubEquiv [CompactSpace M] [ConnectedSpace M]
    (𝒜 : FiniteHolomorphicAtlas b M) {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) :
    ManifoldC2Holder 𝒜 α ≃L[ℝ] ManifoldHolder 𝒜 α :=
  let L := halfLaplacianSubCLM 𝒜 hτ hα0 hα1.le
  have hcoer := exists_norm_le_halfLaplacianSub 𝒜 hτ hα0 hα1
  have hinj : Function.Injective L := by
    obtain ⟨Ccoer, hCcoer⟩ := hcoer
    intro u v huv
    have hzero : ‖u - v‖ ≤ 0 := by
      have h1 := hCcoer (u - v)
      rw [map_sub, huv, sub_self, norm_zero, mul_zero] at h1
      exact h1
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hzero (norm_nonneg _)))
  have hsurj : Function.Surjective L := halfLaplacianSubCLM_surjective 𝒜 hτ hα0 hα1
  let e : ManifoldC2Holder 𝒜 α ≃ₗ[ℝ] ManifoldHolder 𝒜 α :=
    LinearEquiv.ofBijective L.toLinearMap ⟨hinj, hsurj⟩
  have hinv_cont : Continuous e.symm := by
    obtain ⟨Ccoer, hCcoer⟩ := hcoer
    refine (LinearMap.mkContinuous e.symm.toLinearMap Ccoer fun f ↦ ?_).continuous
    have h := hCcoer (e.symm f)
    have heq : L (e.symm f) = f := e.apply_symm_apply f
    rwa [heq] at h
  { e with
    continuous_toFun := L.continuous
    continuous_invFun := hinv_cont }

@[simp]
theorem halfLaplacianSubEquiv_apply [CompactSpace M] [ConnectedSpace M]
    (𝒜 : FiniteHolomorphicAtlas b M) {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) (u : ManifoldC2Holder 𝒜 α) (x : M) :
    halfLaplacianSubEquiv 𝒜 hτ hα0 hα1 u x = (2⁻¹ : ℝ) * hτ.kahlerLaplacian u x - u x :=
  halfLaplacianSubCLM_apply 𝒜 hτ hα0 hα1.le u x

end Surjectivity

end TauCeti.SmoothTwoForm.IsKahler
