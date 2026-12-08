module

public import PaperLib.Geometry.CurvatureFlow.LagrangianQuadraticPotential

import PaperLib.Geometry.CurvatureFlow.LagrangianOscillation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Nguyen–Yuan Ancient Liouville Rigidity for Bounded Convex Potential Lagrangian Flow

This module establishes the **Nguyen–Yuan ancient Liouville rigidity theorem** under standard Lean
axioms for smooth ancient solutions of the potential Lagrangian mean curvature flow
$\partial_t u(t, x) = \Theta(D^2_x u(t, x)) - \Theta_0$ on $(-\infty, T_0] \times \mathbb{R}^n$:

1. **Ancient Liouville rigidity across all dimensions $n \ge 0$**: every smooth ancient solution
   `CurvatureFlow.IsAncientLagrangianPotentialFlow Θ₀ T₀ u` whose spatial Hessians are everywhere
   positive semidefinite and entrywise bounded by $\Lambda \ge 0$ has constant spatial Hessian $A$
   across $(-\infty, T_0] \times \mathbb{R}^n$ and equals `lagrangianQuadraticPotential A b c Θ₀`.
   For $n \ge 1$, iterating the scale-invariant Evans–Krylov oscillation contraction at radii
   $(2 / \theta_s)^m \rho \to \infty$ forces $D^2_x u \equiv A$, and radial Taylor integration
   recovers $u = P_{A, b, c, \Theta_0}$; for $n = 0$, the spatial domain and Hessian matrix space
   are trivial and time integration recovers the affine drift.
2. **Unique parameter identification**: uniqueness of symmetric quadratic parameters $(A, b, c)$ on
   $(-\infty, T_0] \times \mathbb{R}^n$, yielding a unique symmetric positive-semidefinite triple
   $(A, b, c)$ representing any bounded convex ancient solution.
3. **Planar non-vacuity and PDE-necessity sharpness on `Fin 2`**: unique parameter recovery on an
   anisotropic strictly convex translating potential, and an explicit globally smooth convex
   non-quadratic function with bounded spatial Hessian $\mathrm{diag}((1 + x_0^2)^{-1}, 0)$ showing
   that the evolution equation cannot be omitted.

## Main declarations

- `CurvatureFlow.nguyen_yuan_ancient_lagrangian_liouville`,
  `CurvatureFlow.eq_of_lagrangianQuadraticPotential_eq_on_Iic`,
  `CurvatureFlow.nguyen_yuan_ancient_lagrangian_liouville_unique`.
- `CurvatureFlow.nguyen_yuan_ancient_lagrangian_liouville_fin2_witness`,
  `CurvatureFlow.exists_convex_bounded_hessian_not_quadratic_fin2`.
-/

public section

noncomputable section

namespace CurvatureFlow

open Filter Function Matrix MeasureTheory Metric Set Topology TauCeti
open PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov
open scoped ContDiff Matrix.Norms.Elementwise RealInnerProductSpace

/-! ### Radial Taylor integration and Nguyen–Yuan ancient Liouville rigidity -/

section NguyenYuanRigidity

variable {n : ℕ}

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private lemma natCast_le_infty_rig (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ := by simp

private lemma eq_of_hasDerivAt_zero_unit {g : ℝ → ℝ} (hg : ∀ s : ℝ, HasDerivAt g 0 s) :
    g 1 = g 0 := by
  obtain ⟨_, _, hsl⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) zero_lt_one
    (fun s _ ↦ (hg s).continuousAt.continuousWithinAt) (fun s _ ↦ hg s)
  have h0 : g 1 - g 0 = 0 := by simpa using hsl.symm
  linarith

private lemma eq_zero_of_hessianMatrix_eq_zero {ψ : Euc n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (h0 : ψ 0 = 0) (hg0 : gradient ψ 0 = 0)
    (hH : ∀ y : Euc n, TauCeti.PDE.hessianMatrix ψ y = 0) (x : Euc n) :
    ψ x = 0 := by
  have hfderiv0 : fderiv ℝ ψ 0 = 0 := by
    ext v
    have h1 : fderiv ℝ ψ 0 v = ⟪gradient ψ 0, v⟫ := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    rw [h1, hg0, inner_zero_left, zero_apply]
  have hfderiv_const : ∀ y : Euc n, fderiv ℝ ψ y = 0 := by
    intro y
    ext v
    have hv_decomp : v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv_decomp, map_sum, zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_eq_zero]
    right
    let e_j : Euc n := EuclideanSpace.single j 1
    let g_j : ℝ → ℝ := fun s ↦ fderiv ℝ ψ (s • y) e_j
    have hg_deriv : ∀ s : ℝ, HasDerivAt g_j 0 s := by
      intro s
      have hfd_cd : ContDiff ℝ ∞ (fderiv ℝ ψ) := hψ.fderiv_right (m := ∞) (by simp)
      let eval_j : (Euc n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e_j
      have happ : HasFDerivAt (fun w : Euc n ↦ fderiv ℝ ψ w e_j)
          (eval_j.comp (fderiv ℝ (fderiv ℝ ψ) (s • y))) (s • y) :=
        eval_j.hasFDerivAt.comp (s • y) (hfd_cd.differentiable (by simp) (s • y)).hasFDerivAt
      have hline : HasDerivAt (fun τ : ℝ ↦ τ • y) y s := by
        simpa only [one_smul] using (hasDerivAt_id' s).smul_const y
      refine (happ.comp_hasDerivAt s hline).congr_deriv ?_
      change fderiv ℝ (fderiv ℝ ψ) (s • y) y e_j = 0
      have hy_decomp : y = ∑ i : Fin n, y i • EuclideanSpace.single i (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [congrArg (fun u ↦ fderiv ℝ (fderiv ℝ ψ) (s • y) u e_j) hy_decomp, map_sum, sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul, smul_apply, smul_eq_mul,
        ← TauCeti.PDE.hessianMatrix_apply ψ (s • y) i j, hH (s • y), Matrix.zero_apply, mul_zero]
    simpa only [g_j, one_smul, zero_smul, hfderiv0, zero_apply] using
      eq_of_hasDerivAt_zero_unit hg_deriv
  let φ : ℝ → ℝ := fun s ↦ ψ (s • x)
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ 0 s := by
    intro s
    have hline : HasDerivAt (fun τ : ℝ ↦ τ • x) x s := by
      simpa only [one_smul] using (hasDerivAt_id' s).smul_const x
    have hcomp := (hψ.differentiable (by simp) (s • x)).hasFDerivAt.comp_hasDerivAt s hline
    exact hcomp.congr_deriv (by rw [hfderiv_const (s • x), zero_apply])
  simpa only [φ, one_smul, zero_smul, h0] using eq_of_hasDerivAt_zero_unit hφ_deriv

/-- **Nguyen–Yuan ancient Liouville rigidity for bounded convex potentials**: let
$n \in \mathbb{N}$, $\Theta_0, T_0 \in \mathbb{R}$, and $\Lambda \ge 0$. Every smooth ancient
solution `IsAncientLagrangianPotentialFlow Θ₀ T₀ u` on $(-\infty, T_0] \times \mathbb{R}^n$ whose
spatial Hessians are everywhere positive semidefinite and entrywise bounded by $\Lambda$ has
constant spatial Hessian on $(-\infty, T_0] \times \mathbb{R}^n$ and coincides with a quadratic
translating potential `lagrangianQuadraticPotential A b c Θ₀` for a positive-semidefinite matrix
$A$. -/
theorem nguyen_yuan_ancient_lagrangian_liouville {Θ₀ T₀ Λ : ℝ} (hΛ : 0 ≤ Λ)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsAncientLagrangianPotentialFlow Θ₀ T₀ u)
    (hu_psd : ∀ t ≤ T₀, ∀ x : EuclideanSpace ℝ (Fin n),
      (TauCeti.PDE.spatialHessianMatrix u t x).PosSemidef)
    (hu_bd : ∀ t ≤ T₀, ∀ x : EuclideanSpace ℝ (Fin n), ∀ i j : Fin n,
      |TauCeti.PDE.spatialHessianMatrix u t x i j| ≤ Λ) :
    (∀ t₁ ≤ T₀, ∀ t₂ ≤ T₀, ∀ x₁ x₂ : EuclideanSpace ℝ (Fin n),
      TauCeti.PDE.spatialHessianMatrix u t₁ x₁ = TauCeti.PDE.spatialHessianMatrix u t₂ x₂) ∧
    ∃ (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ),
      A.PosSemidef ∧
      (∀ t ≤ T₀, ∀ x : EuclideanSpace ℝ (Fin n),
        TauCeti.PDE.spatialHessianMatrix u t x = A) ∧
      ∀ t ≤ T₀, ∀ x : EuclideanSpace ℝ (Fin n),
        u t x = lagrangianQuadraticPotential A b c Θ₀ t x := by
  obtain ⟨hu_sm, hu_pde⟩ := isAncientLagrangianPotentialFlow_iff.mp hu
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hmat_zero : ∀ M : Matrix (Fin 0) (Fin 0) ℝ, M = 0 := fun M ↦ Subsingleton.elim M 0
    have hvec_zero : ∀ x : EuclideanSpace ℝ (Fin 0), x = 0 := fun x ↦ Subsingleton.elim x 0
    refine ⟨fun t₁ _ t₂ _ x₁ x₂ ↦ Subsingleton.elim _ _, ?_⟩
    let c : ℝ := u T₀ 0 + Θ₀ * T₀
    let P := lagrangianQuadraticPotential (0 : Matrix (Fin 0) (Fin 0) ℝ) 0 c Θ₀
    have h0_psd : (0 : Matrix (Fin 0) (Fin 0) ℝ).PosSemidef :=
      hmat_zero (TauCeti.PDE.spatialHessianMatrix u T₀ 0) ▸ hu_psd T₀ le_rfl 0
    refine ⟨0, 0, c, h0_psd, fun t _ x ↦ hmat_zero _, fun t ht x ↦ ?_⟩
    rw [hvec_zero x]
    have hPT0 : u T₀ 0 = P T₀ 0 := by
      simp [P, c, lagrangianQuadraticPotential_apply, lagrangianHessianAngle_zero]
    rcases ht.eq_or_lt with rfl | hlt
    · exact hPT0
    · let d : ℝ → ℝ := fun s ↦ u s 0 - P s 0
      have hd_deriv : ∀ s ∈ Icc t T₀, HasDerivAt d 0 s := fun s hs ↦ by
        have hu_diff : DifferentiableAt ℝ (fun τ ↦ u τ 0) s :=
          ((hu_sm s hs.2 0).comp s (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
            (by simp)
        have hP_diff : DifferentiableAt ℝ (fun τ ↦ P τ 0) s :=
          (((contDiff_lagrangianQuadraticPotential (0 : Matrix (Fin 0) (Fin 0) ℝ) 0 c
            Θ₀).contDiffAt (x := (s, 0))).comp s
              (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
        have hd1 := hu_diff.hasDerivAt
        rw [hu_pde s hs.2 0, hmat_zero (TauCeti.PDE.spatialHessianMatrix u s 0)] at hd1
        have hd2 := hP_diff.hasDerivAt
        rw [deriv_time_lagrangianQuadraticPotential] at hd2
        have hsub := hd1.sub hd2; rw [sub_self] at hsub
        exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope d (fun _ ↦ 0) hlt
        (fun s hs ↦ (hd_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ hd_deriv s ⟨hs.1.le, hs.2.le⟩)
      have hdiff0 := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
      exact sub_eq_zero.mp (by linarith [sub_eq_zero.mpr hPT0])
  · let w : Euc n → ℝ → ℝ := fun x t ↦ u t x
    have hw_hess_eq : ∀ x t, TauCeti.PDE.hessianMatrix (fun y ↦ w y t) x =
        TauCeti.PDE.spatialHessianMatrix u t x := by
      intro x t; ext i j
      simp [w, TauCeti.PDE.hessianMatrix_apply, TauCeti.PDE.spatialHessianMatrix_apply]
    have hw_sm : ∀ z : Euc n × ℝ, z.2 ≤ T₀ → ContDiffAt ℝ ∞ (uncurry w) z := by
      rintro ⟨x, t⟩ ht
      exact (hu_sm t ht x).comp (x, t) (contDiffAt_snd.prodMk contDiffAt_fst)
    have hw_psd : ∀ z : Euc n × ℝ, z.2 ≤ T₀ →
        (TauCeti.PDE.hessianMatrix (fun y ↦ w y z.2) z.1).PosSemidef := fun z ht ↦ by
      rw [hw_hess_eq]; exact hu_psd z.2 ht z.1
    have hw_bd : ∀ z : Euc n × ℝ, z.2 ≤ T₀ → ∀ i j : Fin n,
        |TauCeti.PDE.hessianMatrix (fun y ↦ w y z.2) z.1 i j| ≤ Λ := fun z ht i j ↦ by
      rw [hw_hess_eq]; exact hu_bd z.2 ht z.1 i j
    have hw_pde : ∀ z : Euc n × ℝ, z.2 ≤ T₀ →
        deriv (w z.1) z.2 =
          lagrangianHessianAngle (TauCeti.PDE.hessianMatrix (fun y ↦ w y z.2) z.1) - Θ₀ :=
      fun z ht ↦ by rw [hw_hess_eq]; exact hu_pde z.2 ht z.1
    let lam₀ : ℝ := (1 + (n : ℝ) ^ 2 * Λ ^ 2)⁻¹
    let Lam₁ : ℝ := 1 + lam₀ / 2
    have hlam₀_pos : 0 < lam₀ := inv_pos.mpr (by positivity)
    have hLam₁_pos : 0 < Lam₁ := by dsimp only [Lam₁]; positivity
    have hh₀_pos : 0 < TauCeti.PDE.parabolicTimeScale n Lam₁ :=
      TauCeti.PDE.parabolicTimeScale_pos hn hLam₁_pos
    obtain ⟨N, γ, α, η, _, hγ_norm, hα, hη_pos, hη_lt1, hcontr⟩ :=
      exists_homogeneous_lagrangian_osc_contraction (n := n) hn hΛ Θ₀
    let W := TauCeti.PDE.evansKrylovFuncs γ w
    let B₀ : ℝ := max ((n : ℝ) * (Real.pi / 2) + |Θ₀|) ((n : ℝ) ^ 2 * Λ)
    have hB₀_nn : 0 ≤ B₀ := le_trans (by positivity) (le_max_right _ _)
    have hW_abs_le : ∀ (j : Fin (N + 1)) (z : Euc n × ℝ), z.2 ≤ T₀ → |W j z| ≤ B₀ := by
      intro j z ht; refine Fin.cases ?_ (fun k ↦ ?_) j
      · simp only [W, TauCeti.PDE.evansKrylovFuncs_zero, abs_neg, hw_pde z ht]
        have h1 :=
          abs_sub (lagrangianHessianAngle (TauCeti.PDE.hessianMatrix (fun y ↦ w y z.2) z.1)) Θ₀
        have h2 := abs_lagrangianHessianAngle_le (TauCeti.PDE.hessianMatrix (fun y ↦ w y z.2) z.1)
        rw [Fintype.card_fin] at h2
        exact (h1.trans (by linarith)).trans (le_max_left _ _)
      · simp only [W, TauCeti.PDE.evansKrylovFuncs_succ, TauCeti.PDE.quadForm_eq]
        have hcoord : ∀ a : Fin n, |γ k a| ≤ 1 := fun a ↦ by
          have h := PiLp.norm_apply_le (γ k) a
          rwa [Real.norm_eq_abs, hγ_norm k] at h
        have hsum : |∑ a : Fin n, ∑ b : Fin n,
              TauCeti.PDE.hessianMatrix (fun y ↦ w y z.2) z.1 a b * γ k a * γ k b| ≤
            (n : ℝ) ^ 2 * Λ := by
          calc |∑ a : Fin n, ∑ b : Fin n,
                TauCeti.PDE.hessianMatrix (fun y ↦ w y z.2) z.1 a b * γ k a * γ k b|
              ≤ ∑ a : Fin n, ∑ b : Fin n,
                  |TauCeti.PDE.hessianMatrix (fun y ↦ w y z.2) z.1 a b * γ k a * γ k b| :=
                (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _)
            _ ≤ ∑ _a : Fin n, ∑ _b : Fin n, Λ :=
                Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
                  rw [abs_mul, abs_mul]
                  have h1 := mul_le_mul (hw_bd z ht a b) (hcoord a) (abs_nonneg _) hΛ
                  have h2 := mul_le_mul h1 (hcoord b) (abs_nonneg _) (by positivity)
                  linarith
            _ = (n : ℝ) ^ 2 * Λ := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
        exact hsum.trans (le_max_right _ _)
    let Q_at : ℝ → Set (Euc n × ℝ) := fun ρ ↦ parabolicCylinder n Lam₁ 0 T₀ ρ
    have hQ_le_T0 : ∀ ρ > 0, ∀ z ∈ Q_at ρ, z.2 ≤ T₀ := fun ρ _ z hz ↦
      ((TauCeti.PDE.mem_parabolicCylinder).mp hz).2.2
    have hQ_ne : ∀ ρ > 0, (Q_at ρ).Nonempty := fun ρ hρ ↦
      ⟨(0, T₀), TauCeti.PDE.mem_parabolicCylinder.mpr
        ⟨mem_closedBall_self (by positivity),
          by linarith [show 0 ≤ 8 * TauCeti.PDE.parabolicTimeScale n Lam₁ * ρ ^ 2 by positivity],
          le_rfl⟩⟩
    have hQ_bdd : ∀ (j : Fin (N + 1)) {ρ : ℝ}, 0 < ρ →
        BddAbove (W j '' Q_at ρ) ∧ BddBelow (W j '' Q_at ρ) := fun j {ρ} hρ ↦
      ⟨⟨B₀, by rintro _ ⟨z, hz, rfl⟩; exact (abs_le.mp (hW_abs_le j z (hQ_le_T0 ρ hρ z hz))).2⟩,
        ⟨-B₀, by rintro _ ⟨z, hz, rfl⟩; exact (abs_le.mp (hW_abs_le j z (hQ_le_T0 ρ hρ z hz))).1⟩⟩
    let Ω : ℝ → ℝ := fun ρ ↦ ∑ j : Fin (N + 1), TauCeti.PDE.parabolicOscillation (W j) (Q_at ρ)
    have hΩ_ub : ∀ {ρ : ℝ}, 0 < ρ → Ω ρ ≤ ((N + 1 : ℕ) : ℝ) * (2 * B₀) := by
      intro ρ hρ
      calc Ω ρ ≤ ∑ _j : Fin (N + 1), (2 * B₀) := Finset.sum_le_sum fun j _ ↦ by
              rw [TauCeti.PDE.parabolicOscillation_def]
              have hhi : sSup (W j '' Q_at ρ) ≤ B₀ := csSup_le ((hQ_ne ρ hρ).image _)
                fun _ ⟨z, hz, hzeq⟩ ↦ hzeq ▸ (abs_le.mp (hW_abs_le j z (hQ_le_T0 ρ hρ z hz))).2
              have hlo : -B₀ ≤ sInf (W j '' Q_at ρ) := le_csInf ((hQ_ne ρ hρ).image _)
                fun _ ⟨z, hz, hzeq⟩ ↦ hzeq ▸ (abs_le.mp (hW_abs_le j z (hQ_le_T0 ρ hρ z hz))).1
              linarith
        _ = ((N + 1 : ℕ) : ℝ) * (2 * B₀) := by simp [Finset.sum_const, nsmul_eq_mul]
    let θ_s := TauCeti.PDE.parabolicShrinkFactor n
    have hθ_pos : 0 < θ_s := TauCeti.PDE.parabolicShrinkFactor_pos hn
    have hstep_Ω : ∀ {ρ : ℝ}, 0 < ρ → Ω ρ ≤ η * Ω ((2 / θ_s) * ρ) := fun {ρ} hρ ↦ by
      have hr_pos : 0 < ρ / θ_s := div_pos hρ hθ_pos
      have hc := hcontr (w := w) (x_c := 0) (t_c := T₀) hr_pos
        (fun z hz ↦ hw_sm z (hQ_le_T0 (2 * (ρ / θ_s)) (by positivity) z hz))
        (fun z hz ↦ hw_psd z (hQ_le_T0 (2 * (ρ / θ_s)) (by positivity) z hz))
        (fun z hz ↦ hw_bd z (hQ_le_T0 (2 * (ρ / θ_s)) (by positivity) z hz))
        (fun z hz ↦ hw_pde z (hQ_le_T0 (2 * (ρ / θ_s)) (by positivity) z hz))
      simpa only [Ω, Q_at, θ_s, mul_div_cancel₀ ρ hθ_pos.ne',
        show 2 * (ρ / θ_s) = (2 / θ_s) * ρ by ring] using hc
    have hiter_Ω : ∀ (m : ℕ) {ρ : ℝ}, 0 < ρ → Ω ρ ≤ η ^ m * Ω ((2 / θ_s) ^ m * ρ) := by
      intro m; induction m with
      | zero => intro ρ _; simp
      | succ m ih =>
        intro ρ hρ
        have h2 := hstep_Ω (mul_pos (pow_pos (div_pos zero_lt_two hθ_pos) m) hρ)
        exact (ih hρ).trans ((mul_le_mul_of_nonneg_left h2 (pow_nonneg hη_pos.le m)).trans_eq
          (by rw [pow_succ' η m, pow_succ' (2 / θ_s) m, mul_assoc (2 / θ_s)]; ring))
    have hΩ_zero : ∀ {ρ : ℝ}, 0 < ρ → ∀ j : Fin (N + 1),
        TauCeti.PDE.parabolicOscillation (W j) (Q_at ρ) = 0 := fun {ρ} hρ j ↦ by
      have hnn_j : ∀ i : Fin (N + 1), 0 ≤ TauCeti.PDE.parabolicOscillation (W i) (Q_at ρ) :=
        fun i ↦ TauCeti.PDE.parabolicOscillation_nonneg (hQ_ne ρ hρ)
          (hQ_bdd i hρ).1 (hQ_bdd i hρ).2
      have hbd_m : ∀ m : ℕ, Ω ρ ≤ η ^ m * (((N + 1 : ℕ) : ℝ) * (2 * B₀)) := fun m ↦
        (hiter_Ω m hρ).trans (mul_le_mul_of_nonneg_left
          (hΩ_ub (mul_pos (pow_pos (div_pos zero_lt_two hθ_pos) m) hρ)) (pow_nonneg hη_pos.le m))
      have htend : Tendsto (fun m : ℕ ↦ η ^ m * (((N + 1 : ℕ) : ℝ) * (2 * B₀))) atTop (𝓝 0) := by
        simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hη_pos.le
          hη_lt1).mul_const (((N + 1 : ℕ) : ℝ) * (2 * B₀))
      exact le_antisymm ((Finset.single_le_sum (fun i _ ↦ hnn_j i) (Finset.mem_univ j)).trans
        (ge_of_tendsto htend (Filter.Eventually.of_forall hbd_m))) (hnn_j j)
    let A : Mat n := TauCeti.PDE.spatialHessianMatrix u T₀ 0
    have hA_psd : A.PosSemidef := hu_psd T₀ le_rfl 0
    have hA_symm : A.IsSymm := isHermitian_iff_isSymm.mp hA_psd.isHermitian
    have hhess_const : ∀ t ≤ T₀, ∀ x : Euc n, TauCeti.PDE.spatialHessianMatrix u t x = A := by
      intro t ht x
      let ρ : ℝ := max (‖x‖ + 1) (√((T₀ - t) / (8 * TauCeti.PDE.parabolicTimeScale n Lam₁)) + 1)
      have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity : (0 : ℝ) < ‖x‖ + 1) (le_max_left _ _)
      have h0_mem : ((0 : Euc n), T₀) ∈ Q_at ρ := TauCeti.PDE.mem_parabolicCylinder.mpr
        ⟨mem_closedBall_self (by positivity),
          by linarith [show 0 ≤ 8 * TauCeti.PDE.parabolicTimeScale n Lam₁ * ρ ^ 2 by positivity],
          le_rfl⟩
      have hx_mem : (x, t) ∈ Q_at ρ := by
        rw [TauCeti.PDE.mem_parabolicCylinder]; refine ⟨?_, ?_, ht⟩
        · rw [mem_closedBall, dist_zero_right]
          have hsqn_ge1 : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn)
          exact ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)).trans
            (le_mul_of_one_le_left hρ_pos.le (by linarith))
        · have h2 := (le_add_of_nonneg_right zero_le_one).trans
            (le_max_right (‖x‖ + 1)
              (√((T₀ - t) / (8 * TauCeti.PDE.parabolicTimeScale n Lam₁)) + 1))
          have hdiv_nn : 0 ≤ (T₀ - t) / (8 * TauCeti.PDE.parabolicTimeScale n Lam₁) :=
            div_nonneg (sub_nonneg.mpr ht) (by positivity)
          have hsq : (T₀ - t) / (8 * TauCeti.PDE.parabolicTimeScale n Lam₁) ≤ ρ ^ 2 := by
            rw [← Real.sq_sqrt hdiv_nn]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
          linarith [(div_le_iff₀ (by positivity :
            0 < 8 * TauCeti.PDE.parabolicTimeScale n Lam₁)).mp hsq]
      have hH_symm : (TauCeti.PDE.spatialHessianMatrix u t x - A).IsSymm :=
        (isHermitian_iff_isSymm.mp (hu_psd t ht x).isHermitian).sub hA_symm
      ext i j
      have hrec := hα i j (TauCeti.PDE.spatialHessianMatrix u t x - A) hH_symm
      have hqk : ∀ k : Fin N,
          TauCeti.PDE.quadForm (TauCeti.PDE.spatialHessianMatrix u t x - A) (γ k) = 0 := by
        intro k
        have hdiff_le := TauCeti.PDE.abs_sub_le_parabolicOscillation (hQ_bdd k.succ hρ_pos).1
          (hQ_bdd k.succ hρ_pos).2 hx_mem h0_mem
        rw [hΩ_zero hρ_pos k.succ, abs_nonpos_iff, sub_eq_zero] at hdiff_le
        simp only [W, TauCeti.PDE.evansKrylovFuncs_succ, hw_hess_eq] at hdiff_le
        change TauCeti.PDE.quadForm (TauCeti.PDE.spatialHessianMatrix u t x - A) (γ k) = 0
        rw [TauCeti.PDE.quadForm_eq, ← sub_eq_zero.mpr hdiff_le, TauCeti.PDE.quadForm_eq,
          TauCeti.PDE.quadForm_eq, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun b _ ↦ by rw [Matrix.sub_apply]; ring
      rw [← sub_eq_zero, ← Matrix.sub_apply, hrec]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [hqk k, mul_zero]
    refine ⟨fun t₁ ht₁ t₂ ht₂ x₁ x₂ ↦
      (hhess_const t₁ ht₁ x₁).trans (hhess_const t₂ ht₂ x₂).symm, ?_⟩
    let b : Euc n := gradient (u T₀) 0
    let c : ℝ := u T₀ 0 - (lagrangianHessianAngle A - Θ₀) * T₀
    let P := lagrangianQuadraticPotential A b c Θ₀
    refine ⟨A, b, c, hA_psd, hhess_const, fun t ht x ↦ ?_⟩
    have hT0_eq : ∀ y : Euc n, u T₀ y = P T₀ y := fun y ↦ by
      let ψ : Euc n → ℝ := fun z ↦ u T₀ z - P T₀ z
      have hψ_cd : ContDiff ℝ ∞ ψ := contDiff_iff_contDiffAt.mpr fun z ↦
        ((hu_sm T₀ le_rfl z).comp z (contDiffAt_const.prodMk contDiffAt_id)).sub
          (((contDiff_lagrangianQuadraticPotential A b c Θ₀).contDiffAt (x := (T₀, z))).comp z
            (contDiffAt_const.prodMk contDiffAt_id))
      have hψ0 : ψ 0 = 0 := by simp [ψ, P, c, lagrangianQuadraticPotential_apply]
      have hg0 : gradient ψ 0 = 0 := by
        have hu_d : DifferentiableAt ℝ (u T₀) 0 := ((hu_sm T₀ le_rfl 0).comp (0 : Euc n)
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
        have hP_d : DifferentiableAt ℝ (P T₀) 0 :=
          (((contDiff_lagrangianQuadraticPotential A b c Θ₀).contDiffAt
            (x := (T₀, (0 : Euc n)))).comp (0 : Euc n)
            (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
        rw [show ψ = u T₀ + (-P T₀) from funext fun _ ↦ sub_eq_add_neg _ _,
          TauCeti.gradient_add hu_d hP_d.neg, TauCeti.gradient_neg,
          gradient_lagrangianQuadraticPotential_zero hA_symm]
        exact add_neg_cancel b
      have hH0 : ∀ z : Euc n, TauCeti.PDE.hessianMatrix ψ z = 0 := fun z ↦ by
        have hu_c2 : ContDiffAt ℝ 2 (u T₀) z :=
          ((hu_sm T₀ le_rfl z).comp z (contDiffAt_const.prodMk contDiffAt_id)).of_le
            (natCast_le_infty_rig 2)
        have hP_neg : ContDiffAt ℝ 2 ((-1 : ℝ) • P T₀) z :=
          ((((contDiff_lagrangianQuadraticPotential A b c Θ₀).contDiffAt (x := (T₀, z))).comp z
            (contDiffAt_const.prodMk contDiffAt_id)).of_le (natCast_le_infty_rig 2)).const_smul
            (-1 : ℝ)
        rw [show ψ = u T₀ + ((-1 : ℝ) • P T₀) by funext q; simp [ψ, sub_eq_add_neg],
          TauCeti.PDE.hessianMatrix_add hu_c2 hP_neg, TauCeti.PDE.hessianMatrix_smul,
          hessianMatrix_lagrangianQuadraticPotential hA_symm]
        have hu_eq : TauCeti.PDE.hessianMatrix (u T₀) z = A := by
          rw [← hhess_const T₀ le_rfl z]; ext i j
          simp [TauCeti.PDE.hessianMatrix_apply, TauCeti.PDE.spatialHessianMatrix_apply]
        rw [hu_eq, neg_one_smul, add_neg_cancel]
      exact sub_eq_zero.mp (eq_zero_of_hessianMatrix_eq_zero hψ_cd hψ0 hg0 hH0 y)
    rcases ht.eq_or_lt with rfl | hlt
    · exact hT0_eq x
    · let d : ℝ → ℝ := fun s ↦ u s x - P s x
      have hd_deriv : ∀ s ∈ Icc t T₀, HasDerivAt d 0 s := fun s hs ↦ by
        have hu_diff : DifferentiableAt ℝ (fun τ ↦ u τ x) s :=
          ((hu_sm s hs.2 x).comp s (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
            (by simp)
        have hP_diff : DifferentiableAt ℝ (fun τ ↦ P τ x) s :=
          (((contDiff_lagrangianQuadraticPotential A b c Θ₀).contDiffAt (x := (s, x))).comp s
            (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
        have hd1 := hu_diff.hasDerivAt
        rw [hu_pde s hs.2 x, hhess_const s hs.2 x] at hd1
        have hd2 := hP_diff.hasDerivAt
        rw [deriv_time_lagrangianQuadraticPotential] at hd2
        have hsub := hd1.sub hd2; rw [sub_self] at hsub
        exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope d (fun _ ↦ 0) hlt
        (fun s hs ↦ (hd_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ hd_deriv s ⟨hs.1.le, hs.2.le⟩)
      have hdiff0 := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
      exact sub_eq_zero.mp (by linarith [sub_eq_zero.mpr (hT0_eq x)])

/-- Uniqueness of the symmetric quadratic parameters `(A, b, c)`: if two symmetric quadratic
translating potentials agree on $(-\infty, T_0] \times \mathbb{R}^n$, their matrices, linear
gradients, and constant terms coincide. -/
theorem eq_of_lagrangianQuadraticPotential_eq_on_Iic
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ} (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    {b₁ b₂ : EuclideanSpace ℝ (Fin n)} {c₁ c₂ Θ₀ T₀ : ℝ}
    (heq : ∀ t ≤ T₀, ∀ x : EuclideanSpace ℝ (Fin n),
      lagrangianQuadraticPotential A₁ b₁ c₁ Θ₀ t x =
        lagrangianQuadraticPotential A₂ b₂ c₂ Θ₀ t x) :
    A₁ = A₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have hfun_T0 := funext (heq T₀ le_rfl)
  have hA : A₁ = A₂ := by
    rw [← hessianMatrix_lagrangianQuadraticPotential hA₁ b₁ c₁ Θ₀ T₀ 0, hfun_T0,
      hessianMatrix_lagrangianQuadraticPotential hA₂ b₂ c₂ Θ₀ T₀ 0]
  have hb : b₁ = b₂ := by
    rw [← gradient_lagrangianQuadraticPotential_zero hA₁ b₁ c₁ Θ₀ T₀, hfun_T0,
      gradient_lagrangianQuadraticPotential_zero hA₂ b₂ c₂ Θ₀ T₀]
  refine ⟨hA, hb, ?_⟩
  have h0 := heq T₀ le_rfl 0; subst hA; subst hb
  simp only [lagrangianQuadraticPotential_apply, inner_zero_right, PiLp.zero_apply, mul_zero,
    Finset.sum_const_zero] at h0; linarith

/-- **Unique quadratic representation** in the Nguyen–Yuan ancient Liouville rigidity theorem for
all $n \in \mathbb{N}$. -/
theorem nguyen_yuan_ancient_lagrangian_liouville_unique {Θ₀ T₀ Λ : ℝ} (hΛ : 0 ≤ Λ)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsAncientLagrangianPotentialFlow Θ₀ T₀ u)
    (hu_psd : ∀ t ≤ T₀, ∀ x : EuclideanSpace ℝ (Fin n),
      (TauCeti.PDE.spatialHessianMatrix u t x).PosSemidef)
    (hu_bd : ∀ t ≤ T₀, ∀ x : EuclideanSpace ℝ (Fin n), ∀ i j : Fin n,
      |TauCeti.PDE.spatialHessianMatrix u t x i j| ≤ Λ) :
    ∃! p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) × ℝ,
      p.1.IsSymm ∧ p.1.PosSemidef ∧
      ∀ t ≤ T₀, ∀ x : EuclideanSpace ℝ (Fin n),
        u t x = lagrangianQuadraticPotential p.1 p.2.1 p.2.2 Θ₀ t x := by
  obtain ⟨_, A, b, c, hA_psd, _, hu_eq⟩ :=
    nguyen_yuan_ancient_lagrangian_liouville hΛ hu hu_psd hu_bd
  refine ⟨(A, b, c), ⟨isHermitian_iff_isSymm.mp hA_psd.isHermitian, hA_psd, hu_eq⟩, ?_⟩
  rintro ⟨A', b', c'⟩ ⟨hA'_symm, _, hu_eq'⟩
  obtain ⟨rfl, rfl, rfl⟩ := eq_of_lagrangianQuadraticPotential_eq_on_Iic hA'_symm
    (isHermitian_iff_isSymm.mp hA_psd.isHermitian)
    fun t ht x ↦ (hu_eq' t ht x).symm.trans (hu_eq t ht x)
  rfl

end NguyenYuanRigidity

/-! ### Planar non-vacuity and PDE-necessity sharpness witnesses on `Fin 2` -/

section Fin2Witnesses

/-- **Positive witness on `Fin 2`** for `nguyen_yuan_ancient_lagrangian_liouville_unique`: the
anisotropic translating potential with $A = \mathrm{diag}(1, 2)$, $b = e_0$, $c = 3$, and
$\Theta_0 = 0$ satisfies all hypotheses of the Nguyen–Yuan theorem on $(-\infty, 0] \times
\mathbb{R}^2$ with $\Lambda = 2$, and uniquely determines $(A, b, c)$. -/
theorem nguyen_yuan_ancient_lagrangian_liouville_fin2_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let u := lagrangianQuadraticPotential A b 3 0
    A.PosDef ∧
    IsAncientLagrangianPotentialFlow 0 0 u ∧
    (∀ t ≤ (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin 2),
      (TauCeti.PDE.spatialHessianMatrix u t x).PosSemidef) ∧
    (∀ t ≤ (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin 2), ∀ i j : Fin 2,
      |TauCeti.PDE.spatialHessianMatrix u t x i j| ≤ 2) ∧
    ∀ (A' : Matrix (Fin 2) (Fin 2) ℝ) (b' : EuclideanSpace ℝ (Fin 2)) (c' : ℝ),
      A'.IsSymm →
      (∀ t ≤ (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin 2),
        u t x = lagrangianQuadraticPotential A' b' c' 0 t x) →
      A' = A ∧ b' = b ∧ c' = 3 := by
  intro A b u
  have hA_symm : A.IsSymm := Matrix.isSymm_diagonal _
  have hA_pd : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hu_flow : IsAncientLagrangianPotentialFlow 0 0 u :=
    isAncientLagrangianPotentialFlow_lagrangianQuadraticPotential hA_symm b 3 0 0
  have hu_psd : ∀ t ≤ (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin 2),
      (TauCeti.PDE.spatialHessianMatrix u t x).PosSemidef := fun t _ x ↦ by
    rw [spatialHessianMatrix_lagrangianQuadraticPotential hA_symm]
    exact hA_pd.posSemidef
  have hu_bd : ∀ t ≤ (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin 2), ∀ i j : Fin 2,
      |TauCeti.PDE.spatialHessianMatrix u t x i j| ≤ 2 := fun t _ x i j ↦ by
    rw [spatialHessianMatrix_lagrangianQuadraticPotential hA_symm]
    fin_cases i <;> fin_cases j <;> simp [A]
  refine ⟨hA_pd, hu_flow, hu_psd, hu_bd, fun A' b' c' hA'_symm heq ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ :=
    eq_of_lagrangianQuadraticPotential_eq_on_Iic hA_symm hA'_symm heq
  exact ⟨h1.symm, h2.symm, h3.symm⟩

/-- **Sharpness witness on `Fin 2`**: the flow PDE `IsAncientLagrangianPotentialFlow` cannot be
dropped from `nguyen_yuan_ancient_lagrangian_liouville` — there exists a globally $C^\infty$
function $u$ on $\mathbb{R} \times \mathbb{R}^2$ whose spatial Hessian is everywhere positive
semidefinite and entrywise bounded by $1$, yet whose spatial Hessian varies from $x = 0$ to
$x = e_0$, so $u$ never coincides with any symmetric quadratic translating potential on
$(-\infty, 0] \times \mathbb{R}^2$. -/
theorem exists_convex_bounded_hessian_not_quadratic_fin2 :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ t ≤ (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin 2),
        (TauCeti.PDE.spatialHessianMatrix u t x).PosSemidef) ∧
      (∀ t ≤ (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin 2), ∀ i j : Fin 2,
        |TauCeti.PDE.spatialHessianMatrix u t x i j| ≤ 1) ∧
      TauCeti.PDE.spatialHessianMatrix u 0 0 ≠
        TauCeti.PDE.spatialHessianMatrix u 0 (EuclideanSpace.single 0 1) ∧
      ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)) (c Θ₀ : ℝ),
        A.IsSymm →
        ¬ ∀ t ≤ (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin 2),
          u t x = lagrangianQuadraticPotential A b c Θ₀ t x := by
  let φ : ℝ → ℝ := fun s ↦ s * Real.arctan s - (2⁻¹ : ℝ) * Real.log (1 + s ^ 2)
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ φ (π₀ x)
  have hφ_cd : ContDiff ℝ ∞ φ :=
    (contDiff_id.mul Real.contDiff_arctan).sub
      (contDiff_const.mul ((contDiff_const.add (contDiff_id.pow 2)).log fun s ↦ by positivity))
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (Real.arctan s) s := fun s ↦ by
    have h1 := (hasDerivAt_id s).mul (Real.hasDerivAt_arctan' s)
    have h2 := (((hasDerivAt_pow 2 s).const_add 1).log (by positivity)).const_mul (2⁻¹ : ℝ)
    refine (h1.sub h2).congr_deriv ?_
    dsimp only [id]; field_simp; ring
  have hfderiv_u : ∀ (t : ℝ), fderiv ℝ (u t) = fun y ↦ Real.arctan (π₀ y) • π₀ := fun t ↦ by
    ext y v
    have hd : HasFDerivAt (u t) (Real.arctan (π₀ y) • π₀) y :=
      ((hφ_deriv (π₀ y)).hasFDerivAt.comp y π₀.hasFDerivAt).congr_fderiv
        (by ext w; simp [mul_comm])
    rw [hd.fderiv]
  have hu_hess : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      TauCeti.PDE.spatialHessianMatrix u t x =
        Matrix.diagonal ![(1 + (x 0) ^ 2)⁻¹, 0] := fun t x ↦ by
    have ha : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.arctan (π₀ y))
        ((1 + (x 0) ^ 2)⁻¹ • π₀) x :=
      ((Real.hasDerivAt_arctan' (π₀ x)).hasFDerivAt.comp x π₀.hasFDerivAt).congr_fderiv
        (by ext w; simp [π₀, EuclideanSpace.proj, mul_comm])
    ext i j
    rw [TauCeti.PDE.spatialHessianMatrix_apply, hfderiv_u t, (ha.smul_const π₀).fderiv]
    fin_cases i <;> fin_cases j <;> simp [π₀, EuclideanSpace.proj, EuclideanSpace.single]
  have hne_hess : TauCeti.PDE.spatialHessianMatrix u 0 0 ≠
      TauCeti.PDE.spatialHessianMatrix u 0 (EuclideanSpace.single 0 1) := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    rw [hu_hess, hu_hess] at h00
    simp [EuclideanSpace.single] at h00
  refine ⟨u, hφ_cd.comp (π₀.contDiff.comp contDiff_snd), ?_, ?_, hne_hess, ?_⟩
  · intro t _ x
    rw [hu_hess]
    refine Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_
    fin_cases i
    · exact inv_nonneg.mpr (by positivity)
    · exact le_rfl
  · intro t _ x i j
    rw [hu_hess]
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
      rw [abs_of_nonneg (inv_nonneg.mpr (by positivity))]
      exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg (x 0)])
    · simp
    · simp
    · simp
  · intro A b c Θ₀ hA heq
    have hfun : u 0 = lagrangianQuadraticPotential A b c Θ₀ 0 := funext (heq 0 le_rfl)
    have hH : ∀ x : EuclideanSpace ℝ (Fin 2),
        TauCeti.PDE.spatialHessianMatrix u 0 x = A := fun x ↦ by
      ext i j
      rw [TauCeti.PDE.spatialHessianMatrix_apply, hfun,
        ← TauCeti.PDE.spatialHessianMatrix_apply,
        spatialHessianMatrix_lagrangianQuadraticPotential hA]
    exact hne_hess ((hH 0).trans (hH (EuclideanSpace.single 0 1)).symm)

end Fin2Witnesses

end CurvatureFlow
end
