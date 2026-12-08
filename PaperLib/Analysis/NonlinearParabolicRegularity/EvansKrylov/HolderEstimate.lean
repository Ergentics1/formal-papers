module

public import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.HolderOscillation

import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.InitialGluing

/-!
# Evans–Krylov Interior Parabolic `C^{2,β}` Estimate

This module derives the uniform positive-time interior parabolic `C^{2,β}` estimate
(`TauCeti.PDE.evansKrylov_positiveTime_holder`) from the local oscillation contraction
(`TauCeti.PDE.exists_evansKrylov_oscillation_contraction`) via a one-step weighted `sSup`
absorption argument on nested space-time subdomains, together with directional Hessian
reconstruction and two-step mean-value gradient time-interpolation.

## Main declarations

* `TauCeti.PDE.evansKrylov_positiveTime_holder`: uniform positive-time interior parabolic
  `C^{2,β}` estimate (`MemParabolicHolderC2Beta β C₂ (K ×ˢ Icc (t₀ + ε) T) u`) for smooth
  solutions of concave uniformly parabolic fully nonlinear equations `∂_t u = F(x, t, u, ∇ u, D² u)`
  on `U × (t₀, T]` with `t₀ + ε ≤ T`, with `β ∈ (0, 1)` and `C₂ ≥ 0` independent of `t₀`, `T`,
  and `u`.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology
open PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov
open scoped ContDiff Matrix.Norms.Elementwise

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ}

private lemma natCast_le_infty_he (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ := by simp

private lemma exists_spatial_margin {U K : Set (Euc n)} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hKne : K.Nonempty) :
    ∃ d_x : ℝ, 0 < d_x ∧ ∀ x ∈ K, closedBall x (2 * d_x) ⊆ U := by
  have hrad : ∀ y : K, ∃ r : ℝ, 0 < r ∧ closedBall y.1 (3 * r) ⊆ U := fun y ↦ by
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hU y.1 (hKU y.2)
    refine ⟨R / 4, by linarith, fun w hw ↦ hR_sub ?_⟩
    rw [mem_ball]
    exact lt_of_le_of_lt (mem_closedBall.mp hw) (by linarith)
  choose ρ hρ_pos hρ_sub using hrad
  have hcov : K ⊆ ⋃ y : K, ball y.1 (ρ y) := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hρ_pos ⟨x, hx⟩)⟩
  obtain ⟨S, hS_cov⟩ := hK.elim_finite_subcover (fun y : K ↦ ball y.1 (ρ y))
    (fun y ↦ isOpen_ball) hcov
  have hS_ne : S.Nonempty := by
    rcases hKne with ⟨x₀, hx₀⟩
    obtain ⟨y, hyS, _⟩ := mem_iUnion₂.mp (hS_cov hx₀)
    exact ⟨y, hyS⟩
  refine ⟨S.inf' hS_ne ρ, (Finset.lt_inf'_iff hS_ne).mpr fun y _ ↦ hρ_pos y, fun x hx w hw ↦ ?_⟩
  obtain ⟨y, hyS, hxy⟩ := mem_iUnion₂.mp (hS_cov hx)
  have hdx_le : S.inf' hS_ne ρ ≤ ρ y := Finset.inf'_le ρ hyS
  refine hρ_sub y ?_
  rw [mem_closedBall]
  have h1 : dist w x ≤ 2 * S.inf' hS_ne ρ := mem_closedBall.mp hw
  have h2 : dist x y < ρ y := mem_ball.mp hxy
  linarith [dist_triangle w x y]

private lemma isCompact_thickening {K : Set (Euc n)} (hK : IsCompact K) {d : ℝ} :
    IsCompact {x : Euc n | ∃ y ∈ K, dist x y ≤ d} := by
  have heq : {x : Euc n | ∃ y ∈ K, dist x y ≤ d} =
      (fun p : Euc n × Euc n ↦ p.1 + p.2) '' (K ×ˢ closedBall (0 : Euc n) d) := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      refine ⟨(y, x - y), ⟨hy, ?_⟩, add_sub_cancel y x⟩
      rwa [mem_closedBall, dist_zero_right, ← dist_eq_norm]
    · rintro ⟨⟨y, v⟩, ⟨hy, hv⟩, rfl⟩
      refine ⟨y, hy, ?_⟩
      simpa [mem_closedBall, dist_eq_norm] using hv
  rw [heq]
  exact (hK.prod (isCompact_closedBall (0 : Euc n) d)).image (continuous_fst.add continuous_snd)

private lemma contDiffAt_evansKrylovFuncs {N : ℕ} {γ : Fin N → Euc n} {u : Euc n → ℝ → ℝ}
    {z : Euc n × ℝ} (hu : ContDiffAt ℝ ∞ (uncurry u) z) (j : Fin (N + 1)) :
    ContDiffAt ℝ (1 : ℕ) (evansKrylovFuncs γ u j) z := by
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · have hfn : evansKrylovFuncs γ u 0 = fun w ↦ -deriv (u w.1) w.2 :=
      funext fun w ↦ evansKrylovFuncs_zero γ u w
    rw [hfn]
    exact (contDiffAt_deriv_slice hu).neg.of_le (natCast_le_infty_he 1)
  · have hH : ContDiffAt ℝ ∞ (fun w : Euc n × ℝ ↦ hessianMatrix (fun y ↦ u y w.2) w.1) z :=
      (contDiffAt_jetTuple hu).snd.snd.snd.snd
    have hfn : evansKrylovFuncs γ u k.succ =
        fun w ↦ ∑ a : Fin n, ∑ b : Fin n,
          hessianMatrix (fun y ↦ u y w.2) w.1 a b * γ k a * γ k b :=
      funext fun w ↦ by rw [evansKrylovFuncs_succ, quadForm_eq]
    rw [hfn]
    refine (ContDiffAt.sum fun a _ ↦ ContDiffAt.sum fun b _ ↦ ?_).of_le (natCast_le_infty_he 1)
    have hab : ContDiffAt ℝ ∞
        (fun w : Euc n × ℝ ↦ hessianMatrix (fun y ↦ u y w.2) w.1 a b) z :=
      (contDiffAt_pi.mp ((contDiffAt_pi.mp hH) a)) b
    exact (hab.mul contDiffAt_const).mul contDiffAt_const

private lemma abs_evansKrylovFuncs_le {N : ℕ} {γ : Fin N → Euc n} {u : Euc n → ℝ → ℝ}
    {M₂ : ℝ} {z : Euc n × ℝ} (hγ : ∀ k, ‖γ k‖ = 1)
    (hbd : |u z.1 z.2| + ‖gradient (fun y ↦ u y z.2) z.1‖ + |deriv (u z.1) z.2| +
      (∑ i : Fin n, ∑ j : Fin n, |hessianMatrix (fun y ↦ u y z.2) z.1 i j|) ≤ M₂)
    (j : Fin (N + 1)) :
    |evansKrylovFuncs γ u j z| ≤ M₂ := by
  have h1 : 0 ≤ |u z.1 z.2| := abs_nonneg _
  have h2 : 0 ≤ ‖gradient (fun y ↦ u y z.2) z.1‖ := norm_nonneg _
  have h3 : 0 ≤ |deriv (u z.1) z.2| := abs_nonneg _
  have h4 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |hessianMatrix (fun y ↦ u y z.2) z.1 i j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · rw [evansKrylovFuncs_zero, abs_neg]; linarith
  · rw [evansKrylovFuncs_succ, quadForm_eq]
    have hcoord : ∀ a : Fin n, |γ k a| ≤ 1 := fun a ↦ by
      have h := PiLp.norm_apply_le (γ k) a
      rwa [Real.norm_eq_abs, hγ k] at h
    calc |∑ a : Fin n, ∑ b : Fin n, hessianMatrix (fun y ↦ u y z.2) z.1 a b * γ k a * γ k b|
        ≤ ∑ a : Fin n, ∑ b : Fin n,
            |hessianMatrix (fun y ↦ u y z.2) z.1 a b * γ k a * γ k b| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ a : Fin n, ∑ b : Fin n, |hessianMatrix (fun y ↦ u y z.2) z.1 a b| :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
            rw [abs_mul, abs_mul]
            exact (mul_le_mul (mul_le_mul_of_nonneg_left (hcoord a) (abs_nonneg _))
              (hcoord b) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      _ ≤ M₂ := by linarith

private lemma exists_holder_exp_and_step {θ_s η C_E : ℝ}
    (hθ_pos : 0 < θ_s) (hθ_lt1 : θ_s < 1) (hη_pos : 0 < η) (hη_lt1 : η < 1) (hCE : 0 ≤ C_E) :
    ∃ β δ : ℝ, 0 < β ∧ β < 1 ∧ 0 < δ ∧ δ ≤ 1 / 4 ∧
      η * (2 / θ_s) ^ β ≤ (1 + η) / 2 ∧
      C_E * (2 * δ / θ_s) ^ β ≤ (1 - η) / 4 := by
  have h2θ_gt1 : 1 < 2 / θ_s := (one_lt_div hθ_pos).mpr (by linarith)
  have hlog_den : 0 < Real.log (2 / θ_s) := Real.log_pos h2θ_gt1
  have hrat_gt1 : 1 < (1 + η) / (2 * η) := (one_lt_div (by linarith)).mpr (by linarith)
  have hlog_num : 0 < Real.log ((1 + η) / (2 * η)) := Real.log_pos hrat_gt1
  let β : ℝ := min (1 / 2) (Real.log ((1 + η) / (2 * η)) / Real.log (2 / θ_s))
  have hβ_pos : 0 < β := lt_min (by norm_num) (div_pos hlog_num hlog_den)
  have hβ_lt1 : β < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hβ_η : η * (2 / θ_s) ^ β ≤ (1 + η) / 2 := by
    have hle_div : β ≤ Real.log ((1 + η) / (2 * η)) / Real.log (2 / θ_s) := min_le_right _ _
    have hmul : Real.log (2 / θ_s) * β ≤ Real.log ((1 + η) / (2 * η)) := by
      have h := (le_div_iff₀ hlog_den).mp hle_div
      linarith
    have hrpow : (2 / θ_s) ^ β ≤ (1 + η) / (2 * η) := by
      rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < 2 / θ_s)]
      calc Real.exp (Real.log (2 / θ_s) * β)
          ≤ Real.exp (Real.log ((1 + η) / (2 * η))) := Real.exp_le_exp.mpr hmul
        _ = (1 + η) / (2 * η) := Real.exp_log (by positivity)
    calc η * (2 / θ_s) ^ β ≤ η * ((1 + η) / (2 * η)) := mul_le_mul_of_nonneg_left hrpow hη_pos.le
      _ = (1 + η) / 2 := by field_simp [hη_pos.ne']
  have hCE1_pos : 0 < C_E + 1 := by linarith
  have hbase_pos : 0 < (1 - η) / (4 * (C_E + 1)) := div_pos (by linarith) (by positivity)
  let δ : ℝ := min (1 / 4) ((θ_s / 2) * ((1 - η) / (4 * (C_E + 1))) ^ β⁻¹)
  have hδ_pos : 0 < δ :=
    lt_min (by norm_num) (mul_pos (half_pos hθ_pos) (Real.rpow_pos_of_pos hbase_pos _))
  have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_CE : C_E * (2 * δ / θ_s) ^ β ≤ (1 - η) / 4 := by
    have hδ_bound : 2 * δ / θ_s ≤ ((1 - η) / (4 * (C_E + 1))) ^ β⁻¹ := by
      have h1 : δ ≤ (θ_s / 2) * ((1 - η) / (4 * (C_E + 1))) ^ β⁻¹ := min_le_right _ _
      rw [div_le_iff₀ hθ_pos]
      linarith
    have hrpow : (2 * δ / θ_s) ^ β ≤ (1 - η) / (4 * (C_E + 1)) := by
      calc (2 * δ / θ_s) ^ β
          ≤ (((1 - η) / (4 * (C_E + 1))) ^ β⁻¹) ^ β :=
            Real.rpow_le_rpow (by positivity) hδ_bound hβ_pos.le
        _ = ((1 - η) / (4 * (C_E + 1))) ^ (β⁻¹ * β) := (Real.rpow_mul hbase_pos.le _ _).symm
        _ = (1 - η) / (4 * (C_E + 1)) := by rw [inv_mul_cancel₀ hβ_pos.ne', Real.rpow_one]
    calc C_E * (2 * δ / θ_s) ^ β
        ≤ C_E * ((1 - η) / (4 * (C_E + 1))) := mul_le_mul_of_nonneg_left hrpow hCE
      _ ≤ (C_E + 1) * ((1 - η) / (4 * (C_E + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) hbase_pos.le
      _ = (1 - η) / 4 := by field_simp [hCE1_pos.ne']
  exact ⟨β, δ, hβ_pos, hβ_lt1, hδ_pos, hδ_le, hβ_η, hδ_CE⟩

private lemma parabolicCylinder_subset_nested {K : Set (Euc n)}
    {Lam₁ d_x ε c_rad t₀ T σ ρ : ℝ} {z : Euc n × ℝ}
    (hn : 0 < n) (hLam₁ : 0 < Lam₁) (hdx_pos : 0 < d_x) (hε : 0 < ε)
    (hc_pos : 0 < c_rad) (hc_dx : c_rad ≤ d_x / (40 * √(n : ℝ)))
    (hc_t : c_rad ≤ √(ε / (128 * parabolicTimeScale n Lam₁)))
    (hσ : σ ∈ Ioc (0 : ℝ) 1) (hρ : ρ ∈ Ioc (0 : ℝ) (c_rad * σ))
    (hz : z ∈ {x : Euc n | ∃ y ∈ K, dist x y ≤ (1 - σ) * d_x} ×ˢ
      Icc (t₀ + (1 + σ) * (ε / 2)) T) :
    parabolicCylinder n Lam₁ z.1 z.2 ρ ⊆
      {x : Euc n | ∃ y ∈ K, dist x y ≤ (1 - σ / 2) * d_x} ×ˢ
        Icc (t₀ + (1 + σ / 2) * (ε / 2)) T := by
  have hh₀_pos : 0 < parabolicTimeScale n Lam₁ := parabolicTimeScale_pos hn hLam₁
  have hsqn_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hsp : 10 * √(n : ℝ) * ρ ≤ (σ / 2) * d_x := by
    have h1 : 40 * √(n : ℝ) * c_rad ≤ d_x := by
      have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 40 * √(n : ℝ))).mp hc_dx
      linarith
    have h2 : 40 * √(n : ℝ) * ρ ≤ 40 * √(n : ℝ) * (c_rad * σ) :=
      mul_le_mul_of_nonneg_left hρ.2 (by positivity)
    have h3 : 40 * √(n : ℝ) * (c_rad * σ) = (40 * √(n : ℝ) * c_rad) * σ := by ring
    have h4 : (40 * √(n : ℝ) * c_rad) * σ ≤ d_x * σ :=
      mul_le_mul_of_nonneg_right h1 hσ.1.le
    have h5 : 0 ≤ σ * d_x := mul_nonneg hσ.1.le hdx_pos.le
    linarith [mul_comm d_x σ]
  have htm : 8 * parabolicTimeScale n Lam₁ * ρ ^ 2 ≤ (σ / 2) * (ε / 2) := by
    have hcr2 : c_rad ^ 2 ≤ ε / (128 * parabolicTimeScale n Lam₁) := by
      have hsq_nn : 0 ≤ √(ε / (128 * parabolicTimeScale n Lam₁)) := Real.sqrt_nonneg _
      calc c_rad ^ 2 ≤ (√(ε / (128 * parabolicTimeScale n Lam₁))) ^ 2 :=
            sq_le_sq' (by linarith [hc_pos]) hc_t
        _ = ε / (128 * parabolicTimeScale n Lam₁) := Real.sq_sqrt (by positivity)
    have hρ2 : ρ ^ 2 ≤ c_rad ^ 2 * σ := by
      calc ρ ^ 2 ≤ (c_rad * σ) ^ 2 := sq_le_sq' (by linarith [hρ.1, hρ.2]) hρ.2
        _ = c_rad ^ 2 * (σ * σ) := by ring
        _ ≤ c_rad ^ 2 * σ :=
            mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hσ.1.le hσ.2) (sq_nonneg c_rad)
    have h8 : 8 * parabolicTimeScale n Lam₁ * c_rad ^ 2 ≤ ε / 16 := by
      have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 128 * parabolicTimeScale n Lam₁)).mp hcr2
      linarith
    have h9 : 8 * parabolicTimeScale n Lam₁ * ρ ^ 2 ≤
        (8 * parabolicTimeScale n Lam₁ * c_rad ^ 2) * σ := by
      have hmul := mul_le_mul_of_nonneg_left hρ2
        (by positivity : (0 : ℝ) ≤ 8 * parabolicTimeScale n Lam₁)
      linarith
    have h10 : (8 * parabolicTimeScale n Lam₁ * c_rad ^ 2) * σ ≤ (ε / 16) * σ :=
      mul_le_mul_of_nonneg_right h8 hσ.1.le
    have h11 : 0 ≤ σ * ε := mul_nonneg hσ.1.le hε.le
    linarith [mul_comm ε σ]
  rintro w hw
  rw [parabolicCylinder_eq] at hw
  rcases hz with ⟨⟨y, hyK, hzy⟩, hzt1, hzt2⟩
  refine ⟨⟨y, hyK, ?_⟩, ?_, hw.2.2.trans hzt2⟩
  · have hw1 : dist w.1 z.1 ≤ 10 * √(n : ℝ) * ρ := mem_closedBall.mp hw.1
    linarith [dist_triangle w.1 z.1 y]
  · linarith [hw.2.1]

private lemma sSup_oscillation_bound {N : ℕ} {γ : Fin N → Euc n} {u : Euc n → ℝ → ℝ}
    {U K : Set (Euc n)} {Lam₁ d_x ε c_rad r₀ η C_E β δ M₂ t₀ T : ℝ}
    (hn : 0 < n) (hK : IsCompact K) (hKne : K.Nonempty)
    (hLam₁ : 0 < Lam₁) (hdx_pos : 0 < d_x) (hdx_sub : ∀ x ∈ K, closedBall x (2 * d_x) ⊆ U)
    (hε : 0 < ε) (hT : t₀ + ε ≤ T)
    (hr₀_le1 : r₀ ≤ 1) (hc_pos : 0 < c_rad) (hc_r0 : c_rad ≤ r₀)
    (hc_dx : c_rad ≤ d_x / (40 * √(n : ℝ)))
    (hc_t : c_rad ≤ √(ε / (128 * parabolicTimeScale n Lam₁)))
    (hη_pos : 0 < η) (hη_lt1 : η < 1) (hCE_nn : 0 ≤ C_E)
    (hβ_pos : 0 < β) (hβ_lt1 : β < 1) (hδ_pos : 0 < δ) (hδ_le4 : δ ≤ 1 / 4)
    (hβ_η : η * (2 / parabolicShrinkFactor n) ^ β ≤ (1 + η) / 2)
    (hδ_CE : C_E * (2 * δ / parabolicShrinkFactor n) ^ β ≤ (1 - η) / 4)
    (hγ_norm : ∀ k, ‖γ k‖ = 1)
    (hu_sm : ∀ z ∈ U ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z)
    (hu_bd : ∀ x ∈ U, ∀ t ∈ Ioc t₀ T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ +
      |deriv (u x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂)
    (hosc_u : ∀ {x_c : Euc n} {t_c r h E : ℝ},
      0 < r → r ≤ r₀ → 0 < h → h ≤ r → 0 ≤ E →
      parabolicCylinder n Lam₁ x_c t_c (2 * r) ⊆ U ×ˢ Ioc t₀ T →
      (∀ (k : Fin N) (z : Euc n × ℝ) (s : ℝ),
        z ∈ parabolicCylinder n Lam₁ x_c t_c r → |s| ≤ h →
        |evansKrylovFuncs γ u k.succ (z.1 + s • γ k, z.2) -
          evansKrylovFuncs γ u k.succ z| ≤ E) →
      (∑ j : Fin (N + 1),
        parabolicOscillation (evansKrylovFuncs γ u j)
          (parabolicCylinder n Lam₁ x_c t_c (parabolicShrinkFactor n * r))) ≤
        η * (∑ j : Fin (N + 1),
          parabolicOscillation (evansKrylovFuncs γ u j)
            (parabolicCylinder n Lam₁ x_c t_c (2 * r))) +
        C_E * (E + r ^ 3 / h ^ 2)) :
    let θ_s := parabolicShrinkFactor n
    let C_abs := max ((4 / (θ_s * c_rad)) ^ β * (2 * ((N + 1 : ℕ) : ℝ) * M₂))
      (C_E / (θ_s ^ β * δ ^ 2))
    ∀ {σ : ℝ} {z : Euc n × ℝ} {ρ : ℝ},
      σ ∈ Ioc (0 : ℝ) 1 →
      z ∈ {x : Euc n | ∃ y ∈ K, dist x y ≤ (1 - σ) * d_x} ×ˢ
        Icc (t₀ + (1 + σ) * (ε / 2)) T →
      ρ ∈ Ioc (0 : ℝ) (c_rad * σ) →
      (∑ j : Fin (N + 1),
        parabolicOscillation (evansKrylovFuncs γ u j)
          (parabolicCylinder n Lam₁ z.1 z.2 ρ)) ≤
        ((4 / (1 - η)) * C_abs) * (ρ / σ) ^ β := by
  intro θ_s C_abs
  have hh₀_pos : 0 < parabolicTimeScale n Lam₁ := parabolicTimeScale_pos hn hLam₁
  have hθs_pos : 0 < θ_s := parabolicShrinkFactor_pos hn
  have hsqn_ge1 : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn)
  let h₀ : ℝ := parabolicTimeScale n Lam₁
  let S : ℝ → Set (Euc n × ℝ) := fun σ ↦
    {x : Euc n | ∃ y ∈ K, dist x y ≤ (1 - σ) * d_x} ×ˢ Icc (t₀ + (1 + σ) * (ε / 2)) T
  have hS0_cpt : IsCompact (S 0) := by
    have hK0 : IsCompact {x : Euc n | ∃ y ∈ K, dist x y ≤ (1 - (0 : ℝ)) * d_x} := by
      simpa only [sub_zero, one_mul] using isCompact_thickening hK (d := d_x)
    exact hK0.prod isCompact_Icc
  have hS0_sub : S 0 ⊆ U ×ˢ Ioc t₀ T := by
    rintro ⟨x, t⟩ ⟨⟨y, hyK, hxy⟩, ht1, ht2⟩
    refine ⟨hdx_sub y hyK ?_, ?_, ht2⟩
    · rw [mem_closedBall]; linarith
    · linarith
  have hS_anti : ∀ {σ₁ σ₂ : ℝ}, σ₁ ≤ σ₂ → S σ₂ ⊆ S σ₁ := by
    rintro σ₁ σ₂ hle ⟨x, t⟩ ⟨⟨y, hyK, hxy⟩, ht1, ht2⟩
    have h1 : (1 - σ₂) * d_x ≤ (1 - σ₁) * d_x := mul_le_mul_of_nonneg_right (by linarith) hdx_pos.le
    have h2 : (1 + σ₁) * (ε / 2) ≤ (1 + σ₂) * (ε / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (half_pos hε).le
    exact ⟨⟨y, hyK, hxy.trans h1⟩, by linarith, ht2⟩
  let W := evansKrylovFuncs γ u
  have hW_cd1 : ∀ j : Fin (N + 1), ∀ z ∈ S 0, ContDiffAt ℝ (1 : ℕ) (W j) z := fun j z hz ↦
    contDiffAt_evansKrylovFuncs (hu_sm z (hS0_sub hz)) j
  have hW_abs : ∀ j : Fin (N + 1), ∀ z ∈ S 0, |W j z| ≤ M₂ := fun j z hz ↦
    abs_evansKrylovFuncs_le hγ_norm (hu_bd z.1 (hS0_sub hz).1 z.2 (hS0_sub hz).2) j
  have hW_lip : ∀ j : Fin (N + 1), ∃ L : ℝ, 0 ≤ L ∧
      ∀ z₁ ∈ S 0, ∀ z₂ ∈ S 0, |W j z₁ - W j z₂| ≤ L * ‖z₁ - z₂‖ := fun j ↦ by
    obtain ⟨_, L, _, hL_nn, _, hL⟩ := exists_bound_and_lipschitz_on_compact hS0_cpt (hW_cd1 j)
    exact ⟨L, hL_nn, hL⟩
  choose L_W hLW_nn hLW_lip using hW_lip
  let Ω : Euc n × ℝ → ℝ → ℝ := fun z ρ ↦
    ∑ j : Fin (N + 1), parabolicOscillation (W j) (parabolicCylinder n Lam₁ z.1 z.2 ρ)
  have hQ_ne : ∀ z : Euc n × ℝ, ∀ {ρ : ℝ}, 0 < ρ →
      (parabolicCylinder n Lam₁ z.1 z.2 ρ).Nonempty := fun z {ρ} hρ ↦ by
    refine ⟨z, ?_⟩
    rw [parabolicCylinder_eq]
    exact ⟨mem_closedBall_self (by positivity), by
      have : 0 ≤ 8 * h₀ * ρ ^ 2 := by positivity
      linarith, le_rfl⟩
  have hQ_bdd : ∀ {z : Euc n × ℝ} {ρ : ℝ},
      parabolicCylinder n Lam₁ z.1 z.2 ρ ⊆ S 0 → ∀ j : Fin (N + 1),
        BddAbove (W j '' parabolicCylinder n Lam₁ z.1 z.2 ρ) ∧
        BddBelow (W j '' parabolicCylinder n Lam₁ z.1 z.2 ρ) := by
    intro z ρ hsub j
    have hQ_cpt : IsCompact (parabolicCylinder n Lam₁ z.1 z.2 ρ) := by
      rw [parabolicCylinder_eq]; exact (isCompact_closedBall _ _).prod isCompact_Icc
    have hcont : ContinuousOn (W j) (parabolicCylinder n Lam₁ z.1 z.2 ρ) := fun w hw ↦
      (hW_cd1 j w (hsub hw)).continuousAt.continuousWithinAt
    exact ⟨(hQ_cpt.image_of_continuousOn hcont).bddAbove,
      (hQ_cpt.image_of_continuousOn hcont).bddBelow⟩
  have hΩ_nn : ∀ {z : Euc n × ℝ} {ρ : ℝ}, 0 < ρ →
      parabolicCylinder n Lam₁ z.1 z.2 ρ ⊆ S 0 → 0 ≤ Ω z ρ := fun {z ρ} hρ hsub ↦
    Finset.sum_nonneg fun j _ ↦
      parabolicOscillation_nonneg (hQ_ne z hρ) (hQ_bdd hsub j).1 (hQ_bdd hsub j).2
  let 𝒜 : Set ℝ := {v | ∃ (σ : ℝ) (z : Euc n × ℝ) (ρ : ℝ),
    σ ∈ Ioc (0 : ℝ) 1 ∧ z ∈ S σ ∧ ρ ∈ Ioc (0 : ℝ) (c_rad * σ) ∧
      v = σ ^ β * Ω z ρ / ρ ^ β}
  have h𝒜_ne : 𝒜.Nonempty := by
    rcases hKne with ⟨x₀, hx₀⟩
    refine ⟨1 ^ β * Ω (x₀, T) c_rad / c_rad ^ β, 1, (x₀, T), c_rad,
      ⟨zero_lt_one, le_rfl⟩, ⟨⟨x₀, hx₀, by simp⟩, by linarith, le_rfl⟩,
      ⟨hc_pos, by linarith⟩, rfl⟩
  have h𝒜_bdd : BddAbove 𝒜 := by
    let C_lip : ℝ := (∑ j : Fin (N + 1), L_W j) * max (20 * √(n : ℝ)) (8 * h₀)
    refine ⟨C_lip, ?_⟩
    rintro v ⟨σ, z, ρ, hσ, hz, hρ, rfl⟩
    have hsub0 : parabolicCylinder n Lam₁ z.1 z.2 ρ ⊆ S 0 :=
      (parabolicCylinder_subset_nested hn hLam₁ hdx_pos hε hc_pos hc_dx hc_t hσ hρ hz).trans
        (hS_anti (by linarith [hσ.1]))
    have hρ_le1 : ρ ≤ 1 :=
      hρ.2.trans ((mul_le_of_le_one_right hc_pos.le hσ.2).trans (hc_r0.trans hr₀_le1))
    have hΩ_lip : Ω z ρ ≤ C_lip * ρ := by
      calc Ω z ρ
          ≤ ∑ j : Fin (N + 1), (L_W j * (max (20 * √(n : ℝ)) (8 * h₀) * ρ)) :=
            Finset.sum_le_sum fun j _ ↦
              parabolicOscillation_le_of_forall_abs_sub_le (hQ_ne z hρ.1) fun w₁ hw₁ w₂ hw₂ ↦ by
                have hdiff := hLW_lip j w₁ (hsub0 hw₁) w₂ (hsub0 hw₂)
                rw [parabolicCylinder_eq] at hw₁ hw₂
                have hnorm : ‖w₁ - w₂‖ ≤ max (20 * √(n : ℝ)) (8 * h₀) * ρ := by
                  rw [Prod.norm_def]
                  refine max_le ?_ ?_
                  · have h1 : dist w₁.1 z.1 ≤ 10 * √(n : ℝ) * ρ := mem_closedBall.mp hw₁.1
                    have h2 : dist w₂.1 z.1 ≤ 10 * √(n : ℝ) * ρ := mem_closedBall.mp hw₂.1
                    have h3 : ‖w₁.1 - w₂.1‖ ≤ 20 * √(n : ℝ) * ρ := by
                      rw [← dist_eq_norm]; linarith [dist_triangle_right w₁.1 w₂.1 z.1]
                    exact h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hρ.1.le)
                  · rw [Real.norm_eq_abs]
                    have h3 : |w₁.2 - w₂.2| ≤ 8 * h₀ * ρ ^ 2 :=
                      abs_le.mpr ⟨by linarith [hw₁.2.1, hw₂.2.2], by linarith [hw₁.2.2, hw₂.2.1]⟩
                    have hρ2_le : ρ ^ 2 ≤ ρ := by
                      rw [sq]; exact mul_le_of_le_one_right hρ.1.le hρ_le1
                    have h4 : |w₁.2 - w₂.2| ≤ 8 * h₀ * ρ :=
                      h3.trans (mul_le_mul_of_nonneg_left hρ2_le (by positivity))
                    exact h4.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hρ.1.le)
                exact hdiff.trans (mul_le_mul_of_nonneg_left hnorm (hLW_nn j))
        _ = C_lip * ρ := by
            dsimp only [C_lip]
            rw [Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hσβ_le1 : σ ^ β ≤ 1 := Real.rpow_le_one hσ.1.le hσ.2 hβ_pos.le
    have hρ1β_le1 : ρ ^ (1 - β) ≤ 1 := Real.rpow_le_one hρ.1.le hρ_le1 (by linarith)
    have hClip_nn : 0 ≤ C_lip :=
      mul_nonneg (Finset.sum_nonneg fun j _ ↦ hLW_nn j)
        (le_trans (by positivity) (le_max_left _ _))
    have hρβ_pos : 0 < ρ ^ β := Real.rpow_pos_of_pos hρ.1 β
    have hdiv_rpow : ρ / ρ ^ β = ρ ^ (1 - β) := by rw [Real.rpow_sub hρ.1, Real.rpow_one]
    calc σ ^ β * Ω z ρ / ρ ^ β
        ≤ 1 * (C_lip * ρ) / ρ ^ β :=
          div_le_div_of_nonneg_right
            (mul_le_mul hσβ_le1 hΩ_lip (hΩ_nn hρ.1 hsub0) zero_le_one) hρβ_pos.le
      _ = C_lip * (ρ / ρ ^ β) := by ring
      _ = C_lip * ρ ^ (1 - β) := by rw [hdiv_rpow]
      _ ≤ C_lip * 1 := mul_le_mul_of_nonneg_left hρ1β_le1 hClip_nn
      _ = C_lip := mul_one C_lip
  let A_β : ℝ := sSup 𝒜
  have hA_nn : 0 ≤ A_β := by
    rcases h𝒜_ne with ⟨_, σ, z, ρ, hσ, hz, hρ, rfl⟩
    have hsub0 : parabolicCylinder n Lam₁ z.1 z.2 ρ ⊆ S 0 :=
      (parabolicCylinder_subset_nested hn hLam₁ hdx_pos hε hc_pos hc_dx hc_t hσ hρ hz).trans
        (hS_anti (by linarith [hσ.1]))
    exact (div_nonneg (mul_nonneg (Real.rpow_nonneg hσ.1.le β) (hΩ_nn hρ.1 hsub0))
      (Real.rpow_nonneg hρ.1.le β)).trans (le_csSup h𝒜_bdd ⟨σ, z, ρ, hσ, hz, hρ, rfl⟩)
  have hA_mem_le : ∀ {σ : ℝ} {z : Euc n × ℝ} {ρ : ℝ},
      σ ∈ Ioc (0 : ℝ) 1 → z ∈ S σ → ρ ∈ Ioc (0 : ℝ) (c_rad * σ) →
        Ω z ρ ≤ A_β * (ρ / σ) ^ β := by
    intro σ z ρ hσ hz hρ
    have hle : σ ^ β * Ω z ρ / ρ ^ β ≤ A_β :=
      le_csSup h𝒜_bdd ⟨σ, z, ρ, hσ, hz, hρ, rfl⟩
    have hσβ_pos : 0 < σ ^ β := Real.rpow_pos_of_pos hσ.1 β
    have hρβ_pos : 0 < ρ ^ β := Real.rpow_pos_of_pos hρ.1 β
    have h1 : σ ^ β * Ω z ρ ≤ A_β * ρ ^ β := (div_le_iff₀ hρβ_pos).mp hle
    have h2 : Ω z ρ ≤ A_β * (ρ ^ β / σ ^ β) := by
      rw [show A_β * (ρ ^ β / σ ^ β) = (A_β * ρ ^ β) / σ ^ β by ring]
      exact (le_div_iff₀ hσβ_pos).mpr (by linarith)
    rwa [← Real.div_rpow hρ.1.le hσ.1.le β] at h2
  have hA_absorb : A_β ≤ ((3 + η) / 4) * A_β + C_abs := by
    refine csSup_le h𝒜_ne ?_
    rintro v ⟨σ, z, ρ, hσ, hz, hρ, rfl⟩
    have hσ_pos : 0 < σ := hσ.1
    have hρ_pos : 0 < ρ := hρ.1
    have hsub0 : parabolicCylinder n Lam₁ z.1 z.2 ρ ⊆ S 0 :=
      (parabolicCylinder_subset_nested hn hLam₁ hdx_pos hε hc_pos hc_dx hc_t hσ hρ hz).trans
        (hS_anti (by linarith [hσ.1]))
    by_cases hcase : ρ ≤ (θ_s / 4) * c_rad * σ
    · let r : ℝ := ρ / θ_s
      let h : ℝ := δ * r
      let E : ℝ := A_β * (2 * δ * r / σ) ^ β
      have hr_pos : 0 < r := div_pos hρ.1 hθs_pos
      have hr_quarter : r ≤ (1 / 4) * c_rad * σ :=
        (div_le_iff₀ hθs_pos).mpr (by linarith)
      have hr_le_r0 : r ≤ r₀ := by
        have h1 : (1 / 4) * c_rad * σ ≤ c_rad * σ := by
          have : 0 ≤ c_rad * σ := mul_nonneg hc_pos.le hσ.1.le
          linarith
        exact hr_quarter.trans (h1.trans ((mul_le_of_le_one_right hc_pos.le hσ.2).trans hc_r0))
      have h2r_mem : 2 * r ∈ Ioc (0 : ℝ) (c_rad * σ) := by
        refine ⟨by linarith, ?_⟩
        have : 0 ≤ c_rad * σ := mul_nonneg hc_pos.le hσ.1.le
        linarith
      have hQ2_sub_half : parabolicCylinder n Lam₁ z.1 z.2 (2 * r) ⊆ S (σ / 2) :=
        parabolicCylinder_subset_nested hn hLam₁ hdx_pos hε hc_pos hc_dx hc_t hσ h2r_mem hz
      have hQ2_sub_U : parabolicCylinder n Lam₁ z.1 z.2 (2 * r) ⊆ U ×ˢ Ioc t₀ T :=
        hQ2_sub_half.trans ((hS_anti (by linarith [hσ.1])).trans hS0_sub)
      have hh_pos : 0 < h := mul_pos hδ_pos hr_pos
      have hh_le_r : h ≤ r := mul_le_of_le_one_left hr_pos.le (hδ_le4.trans (by norm_num))
      have hE_nn : 0 ≤ E := mul_nonneg hA_nn (Real.rpow_nonneg (by positivity) β)
      have hE_mod : ∀ (k : Fin N) (w : Euc n × ℝ) (s : ℝ),
          w ∈ parabolicCylinder n Lam₁ z.1 z.2 r → |s| ≤ h →
            |W k.succ (w.1 + s • γ k, w.2) - W k.succ w| ≤ E := by
        intro k w s hw hs
        have hw_Q2 : w ∈ parabolicCylinder n Lam₁ z.1 z.2 (2 * r) := by
          rw [parabolicCylinder_eq] at hw ⊢
          refine ⟨?_, ?_, hw.2.2⟩
          · rw [mem_closedBall]
            have hw1 : dist w.1 z.1 ≤ 10 * √(n : ℝ) * r := mem_closedBall.mp hw.1
            have h1 : 0 ≤ 10 * √(n : ℝ) * r := by positivity
            linarith
          · have h1 : 0 ≤ 8 * h₀ * r ^ 2 := by positivity
            have h2 : 8 * h₀ * (2 * r) ^ 2 = 4 * (8 * h₀ * r ^ 2) := by ring
            linarith [hw.2.1]
        have hw_Shalf : w ∈ S (σ / 2) := hQ2_sub_half hw_Q2
        have hσ2_mem : σ / 2 ∈ Ioc (0 : ℝ) 1 := ⟨half_pos hσ.1, by linarith [hσ.2]⟩
        have hh_mem : h ∈ Ioc (0 : ℝ) (c_rad * (σ / 2)) := by
          refine ⟨hh_pos, ?_⟩
          have h1 : h ≤ (1 / 4) * r := mul_le_mul_of_nonneg_right hδ_le4 hr_pos.le
          have h2 : 0 ≤ c_rad * σ := mul_nonneg hc_pos.le hσ.1.le
          linarith
        have hQw_sub0 : parabolicCylinder n Lam₁ w.1 w.2 h ⊆ S 0 :=
          (parabolicCylinder_subset_nested hn hLam₁ hdx_pos hε hc_pos hc_dx hc_t hσ2_mem hh_mem
            hw_Shalf).trans (hS_anti (by linarith [hσ.1]))
        have hw_mem : w ∈ parabolicCylinder n Lam₁ w.1 w.2 h := by
          rw [parabolicCylinder_eq]
          have : 0 ≤ 8 * h₀ * h ^ 2 := by positivity
          exact ⟨mem_closedBall_self (by positivity), by linarith, le_rfl⟩
        have hws_mem : (w.1 + s • γ k, w.2) ∈ parabolicCylinder n Lam₁ w.1 w.2 h := by
          rw [parabolicCylinder_eq]
          have h0 : 0 ≤ 8 * h₀ * h ^ 2 := by positivity
          refine ⟨?_, by linarith, le_rfl⟩
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            hγ_norm, mul_one]
          have h10 : h ≤ 10 * √(n : ℝ) * h :=
            le_mul_of_one_le_left hh_pos.le (by linarith [hsqn_ge1])
          exact hs.trans h10
        have h1 : |W k.succ (w.1 + s • γ k, w.2) - W k.succ w| ≤
            parabolicOscillation (W k.succ) (parabolicCylinder n Lam₁ w.1 w.2 h) :=
          abs_sub_le_parabolicOscillation (hQ_bdd hQw_sub0 k.succ).1 (hQ_bdd hQw_sub0 k.succ).2
            hws_mem hw_mem
        have h2 : parabolicOscillation (W k.succ) (parabolicCylinder n Lam₁ w.1 w.2 h) ≤ Ω w h :=
          Finset.single_le_sum (fun j _ ↦
            parabolicOscillation_nonneg (hQ_ne w hh_pos) (hQ_bdd hQw_sub0 j).1
              (hQ_bdd hQw_sub0 j).2) (Finset.mem_univ k.succ)
        have h3 : Ω w h ≤ E := by
          have hle := hA_mem_le hσ2_mem hw_Shalf hh_mem
          have heq : h / (σ / 2) = 2 * δ * r / σ := by dsimp only [h]; ring
          rwa [heq] at hle
        exact h1.trans (h2.trans h3)
      have hcon := hosc_u hr_pos hr_le_r0 hh_pos hh_le_r hE_nn hQ2_sub_U hE_mod
      have hθr_eq : θ_s * r = ρ := mul_div_cancel₀ ρ hθs_pos.ne'
      have hcon' : Ω z ρ ≤ η * Ω z (2 * r) + C_E * (E + r ^ 3 / h ^ 2) := by
        simpa only [Ω, W, θ_s, hθr_eq] using hcon
      have hfac_eq : σ ^ β * Ω z ρ / ρ ^ β = (σ / (θ_s * r)) ^ β * Ω z ρ := by
        rw [hθr_eq, Real.div_rpow hσ.1.le hρ.1.le β]; ring
      rw [hfac_eq]
      have hfac_pos : 0 < (σ / (θ_s * r)) ^ β := Real.rpow_pos_of_pos (by positivity) β
      have hΩ2_le : Ω z (2 * r) ≤ A_β * (2 * r / σ) ^ β := hA_mem_le hσ hz h2r_mem
      have ht1 : (σ / (θ_s * r)) ^ β * (η * Ω z (2 * r)) ≤ ((1 + η) / 2) * A_β := by
        have hmul_rpow : (σ / (θ_s * r)) ^ β * (2 * r / σ) ^ β = (2 / θ_s) ^ β := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          congr 1; field_simp [hσ.1.ne', hr_pos.ne', hθs_pos.ne']
        calc (σ / (θ_s * r)) ^ β * (η * Ω z (2 * r))
            ≤ (σ / (θ_s * r)) ^ β * (η * (A_β * (2 * r / σ) ^ β)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΩ2_le hη_pos.le) hfac_pos.le
          _ = η * ((σ / (θ_s * r)) ^ β * (2 * r / σ) ^ β) * A_β := by ring
          _ = η * (2 / θ_s) ^ β * A_β := by rw [hmul_rpow]
          _ ≤ ((1 + η) / 2) * A_β := mul_le_mul_of_nonneg_right hβ_η hA_nn
      have ht2 : (σ / (θ_s * r)) ^ β * (C_E * E) ≤ ((1 - η) / 4) * A_β := by
        have hmul_rpow : (σ / (θ_s * r)) ^ β * (2 * δ * r / σ) ^ β = (2 * δ / θ_s) ^ β := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          congr 1; field_simp [hσ.1.ne', hr_pos.ne', hθs_pos.ne']
        calc (σ / (θ_s * r)) ^ β * (C_E * E)
            = C_E * ((σ / (θ_s * r)) ^ β * (2 * δ * r / σ) ^ β) * A_β := by
              dsimp only [E]; ring
          _ = C_E * (2 * δ / θ_s) ^ β * A_β := by rw [hmul_rpow]
          _ ≤ ((1 - η) / 4) * A_β := mul_le_mul_of_nonneg_right hδ_CE hA_nn
      have ht3 : (σ / (θ_s * r)) ^ β * (C_E * (r ^ 3 / h ^ 2)) ≤ C_abs := by
        have hrh : r ^ 3 / h ^ 2 = r / δ ^ 2 := by
          dsimp only [h]; field_simp [hr_pos.ne', hδ_pos.ne']
        have hr_le1 : r ≤ 1 := hr_le_r0.trans hr₀_le1
        have hσβ_le1 : σ ^ β ≤ 1 := Real.rpow_le_one hσ.1.le hσ.2 hβ_pos.le
        have hr1β_le1 : r ^ (1 - β) ≤ 1 := Real.rpow_le_one hr_pos.le hr_le1 (by linarith)
        have hprod_le : (σ / (θ_s * r)) ^ β * r ≤ 1 / θ_s ^ β := by
          rw [Real.div_rpow hσ.1.le (by positivity) β,
            Real.mul_rpow hθs_pos.le hr_pos.le]
          have hrr : r / r ^ β = r ^ (1 - β) := by rw [Real.rpow_sub hr_pos, Real.rpow_one]
          have hrew : σ ^ β / (θ_s ^ β * r ^ β) * r = (σ ^ β * (r / r ^ β)) / θ_s ^ β := by ring
          rw [hrew, hrr]
          have hnum : σ ^ β * r ^ (1 - β) ≤ 1 :=
            (mul_le_mul hσβ_le1 hr1β_le1 (Real.rpow_nonneg hr_pos.le _) zero_le_one).trans_eq
              (mul_one 1)
          exact div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hθs_pos.le β)
        calc (σ / (θ_s * r)) ^ β * (C_E * (r ^ 3 / h ^ 2))
            = (C_E / δ ^ 2) * ((σ / (θ_s * r)) ^ β * r) := by rw [hrh]; ring
          _ ≤ (C_E / δ ^ 2) * (1 / θ_s ^ β) :=
              mul_le_mul_of_nonneg_left hprod_le (div_nonneg hCE_nn (sq_nonneg δ))
          _ = C_E / (θ_s ^ β * δ ^ 2) := by ring
          _ ≤ C_abs := le_max_right _ _
      have hmul_con := mul_le_mul_of_nonneg_left hcon' hfac_pos.le
      linarith
    · push Not at hcase
      have hratio : σ / ρ ≤ 4 / (θ_s * c_rad) := by
        rw [div_le_div_iff₀ hρ.1 (by positivity)]
        linarith
      have hΩ_bd : Ω z ρ ≤ 2 * ((N + 1 : ℕ) : ℝ) * M₂ := by
        calc Ω z ρ
            ≤ ∑ _j : Fin (N + 1), (2 * M₂) := Finset.sum_le_sum fun j _ ↦
              parabolicOscillation_le_of_forall_abs_sub_le (hQ_ne z hρ.1) fun w₁ hw₁ w₂ hw₂ ↦ by
                have h1 := hW_abs j w₁ (hsub0 hw₁)
                have h2 := hW_abs j w₂ (hsub0 hw₂)
                exact (abs_sub _ _).trans (by linarith)
          _ = 2 * ((N + 1 : ℕ) : ℝ) * M₂ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have h1 : σ ^ β * Ω z ρ / ρ ^ β ≤ C_abs := by
        rw [show σ ^ β * Ω z ρ / ρ ^ β = (σ / ρ) ^ β * Ω z ρ by
          rw [Real.div_rpow hσ.1.le hρ.1.le β]; ring]
        calc (σ / ρ) ^ β * Ω z ρ
            ≤ (4 / (θ_s * c_rad)) ^ β * (2 * ((N + 1 : ℕ) : ℝ) * M₂) :=
              mul_le_mul (Real.rpow_le_rpow (by positivity) hratio hβ_pos.le) hΩ_bd
                (hΩ_nn hρ.1 hsub0) (Real.rpow_nonneg (by positivity) β)
          _ ≤ C_abs := le_max_left _ _
      have hA_term : 0 ≤ ((3 + η) / 4) * A_β := mul_nonneg (by linarith) hA_nn
      linarith
  have hA_le : A_β ≤ (4 / (1 - η)) * C_abs := by
    have h1m : 0 < 1 - η := by linarith
    have h2 : A_β * (1 - η) ≤ 4 * C_abs := by linarith
    have h3 : A_β ≤ (4 * C_abs) / (1 - η) := (le_div_iff₀ h1m).mpr h2
    linarith [show (4 / (1 - η)) * C_abs = (4 * C_abs) / (1 - η) by ring]
  intro σ z ρ hσ hz hρ
  exact (hA_mem_le hσ hz hρ).trans
    (mul_le_mul_of_nonneg_right hA_le (Real.rpow_nonneg (div_nonneg hρ.1.le hσ.1.le) β))

private lemma memParabolicHolderC2Beta_of_osc_bound {N : ℕ} {γ : Fin N → Euc n}
    {α : Fin n → Fin n → Fin N → ℝ} {u : Euc n → ℝ → ℝ}
    {U K : Set (Euc n)} {Lam₁ d_x ε c_rad β C_A M₂ t₀ T : ℝ}
    (hn : 0 < n) (hLam₁ : 0 < Lam₁) (hdx_pos : 0 < d_x)
    (hdx_sub : ∀ x ∈ K, closedBall x (2 * d_x) ⊆ U)
    (hε : 0 < ε) (hc_pos : 0 < c_rad) (hc_dx : c_rad ≤ d_x / (40 * √(n : ℝ)))
    (hc_t : c_rad ≤ √(ε / (128 * parabolicTimeScale n Lam₁)))
    (hβ_pos : 0 < β) (hβ_lt1 : β < 1) (hCA_nn : 0 ≤ C_A) (hM₂ : 0 ≤ M₂)
    (hγ_norm : ∀ k, ‖γ k‖ = 1)
    (hα : ∀ i j (H : Mat n), H.IsSymm → H i j = ∑ k, α i j k * quadForm H (γ k))
    (hu_sm : ∀ z ∈ U ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z)
    (hu_bd : ∀ x ∈ U, ∀ t ∈ Ioc t₀ T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ +
      |deriv (u x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂)
    (hosc_bd : ∀ {σ : ℝ} {z : Euc n × ℝ} {ρ : ℝ},
      σ ∈ Ioc (0 : ℝ) 1 →
      z ∈ {x : Euc n | ∃ y ∈ K, dist x y ≤ (1 - σ) * d_x} ×ˢ
        Icc (t₀ + (1 + σ) * (ε / 2)) T →
      ρ ∈ Ioc (0 : ℝ) (c_rad * σ) →
      (∑ j : Fin (N + 1),
        parabolicOscillation (evansKrylovFuncs γ u j)
          (parabolicCylinder n Lam₁ z.1 z.2 ρ)) ≤ C_A * (ρ / σ) ^ β) :
    let h₀ := parabolicTimeScale n Lam₁
    let c_cyl := max 1 (1 / √(8 * h₀))
    let H_W := max (C_A * (2 * c_cyl) ^ β) (2 * M₂ / (c_rad / (2 * c_cyl)) ^ β)
    let C_α := (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin N, |α i j k|) + 1
    let H₂ := C_α * H_W
    let C₂ := max M₂ (max H₂ (max ((1 + (n : ℝ) ^ 2) * H₂)
      (2 * M₂ / ((d_x / 2) ^ 2) ^ ((1 + β) / 2))))
    MemParabolicHolderC2Beta β C₂ (K ×ˢ Icc (t₀ + ε) T) u := by
  intro h₀ c_cyl H_W C_α H₂ C₂
  have hh₀_pos : 0 < h₀ := parabolicTimeScale_pos hn hLam₁
  have hsqn_ge1 : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn)
  have hc_cyl_ge1 : 1 ≤ c_cyl := le_max_left _ _
  have hc_cyl_pos : 0 < c_cyl := by linarith
  have hH_W_nn : 0 ≤ H_W := le_trans (by positivity) (le_max_left _ _)
  have hC_α_ge1 : 1 ≤ C_α := by
    have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin N, |α i j k| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [C_α]; linarith
  have hH₂_nn : 0 ≤ H₂ := mul_nonneg (by linarith) hH_W_nn
  have hHW_le_H2 : H_W ≤ H₂ := le_mul_of_one_le_left hH_W_nn hC_α_ge1
  have hC₂_nn : 0 ≤ C₂ := hM₂.trans (le_max_left _ _)
  let S : ℝ → Set (Euc n × ℝ) := fun σ ↦
    {x : Euc n | ∃ y ∈ K, dist x y ≤ (1 - σ) * d_x} ×ˢ Icc (t₀ + (1 + σ) * (ε / 2)) T
  have hS0_sub : S 0 ⊆ U ×ˢ Ioc t₀ T := by
    rintro ⟨x, t⟩ ⟨⟨y, hyK, hxy⟩, ht1, ht2⟩
    refine ⟨hdx_sub y hyK ?_, ?_, ht2⟩
    · rw [mem_closedBall]; linarith
    · linarith
  have hS_anti : ∀ {σ₁ σ₂ : ℝ}, σ₁ ≤ σ₂ → S σ₂ ⊆ S σ₁ := by
    rintro σ₁ σ₂ hle ⟨x, t⟩ ⟨⟨y, hyK, hxy⟩, ht1, ht2⟩
    have h1 : (1 - σ₂) * d_x ≤ (1 - σ₁) * d_x := mul_le_mul_of_nonneg_right (by linarith) hdx_pos.le
    have h2 : (1 + σ₁) * (ε / 2) ≤ (1 + σ₂) * (ε / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (half_pos hε).le
    exact ⟨⟨y, hyK, hxy.trans h1⟩, by linarith, ht2⟩
  let W := evansKrylovFuncs γ u
  have hW_abs : ∀ j : Fin (N + 1), ∀ z ∈ S 0, |W j z| ≤ M₂ := fun j z hz ↦
    abs_evansKrylovFuncs_le hγ_norm (hu_bd z.1 (hS0_sub hz).1 z.2 (hS0_sub hz).2) j
  have hQ_bdd : ∀ {z : Euc n × ℝ} {ρ : ℝ},
      parabolicCylinder n Lam₁ z.1 z.2 ρ ⊆ S 0 → ∀ j : Fin (N + 1),
        BddAbove (W j '' parabolicCylinder n Lam₁ z.1 z.2 ρ) ∧
        BddBelow (W j '' parabolicCylinder n Lam₁ z.1 z.2 ρ) := by
    intro z ρ hsub j
    have hQ_cpt : IsCompact (parabolicCylinder n Lam₁ z.1 z.2 ρ) := by
      rw [parabolicCylinder_eq]; exact (isCompact_closedBall _ _).prod isCompact_Icc
    have hcont : ContinuousOn (W j) (parabolicCylinder n Lam₁ z.1 z.2 ρ) := fun w hw ↦
      (contDiffAt_evansKrylovFuncs (hu_sm w (hS0_sub (hsub hw))) j).continuousAt.continuousWithinAt
    exact ⟨(hQ_cpt.image_of_continuousOn hcont).bddAbove,
      (hQ_cpt.image_of_continuousOn hcont).bddBelow⟩
  have hW_holder_ord : ∀ (z₁ z₂ : Euc n × ℝ), z₁ ∈ S (1 / 2) → z₂ ∈ S (1 / 2) → z₁.2 ≤ z₂.2 →
      ∀ j : Fin (N + 1), |W j z₁ - W j z₂| ≤ H_W * parabolicDist z₁ z₂ ^ β := by
    intro z₁ z₂ hz₁ hz₂ ht12 j
    by_cases heq : z₁ = z₂
    · subst heq
      simp only [sub_self, abs_zero, parabolicDist_self]
      exact mul_nonneg hH_W_nn (Real.rpow_nonneg le_rfl β)
    · let d : ℝ := parabolicDist z₁ z₂
      have hd_pos : 0 < d := by
        dsimp only [d]; rw [parabolicDist_def]
        by_contra hle
        push Not at hle
        have h1 : ‖z₁.1 - z₂.1‖ = 0 := by
          linarith [norm_nonneg (z₁.1 - z₂.1), Real.sqrt_nonneg |z₁.2 - z₂.2|]
        have h2 : √|z₁.2 - z₂.2| = 0 := by
          linarith [norm_nonneg (z₁.1 - z₂.1), Real.sqrt_nonneg |z₁.2 - z₂.2|]
        have hx : z₁.1 = z₂.1 := sub_eq_zero.mp (norm_eq_zero.mp h1)
        have ht : z₁.2 = z₂.2 :=
          sub_eq_zero.mp (abs_eq_zero.mp ((Real.sqrt_eq_zero (abs_nonneg _)).mp h2))
        exact heq (Prod.ext hx ht)
      let ρ : ℝ := c_cyl * d
      have hρ_pos : 0 < ρ := mul_pos hc_cyl_pos hd_pos
      by_cases hρ_sm : ρ ≤ c_rad * (1 / 2)
      · have hhalf_mem : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
        have hρ_mem : ρ ∈ Ioc (0 : ℝ) (c_rad * (1 / 2)) := ⟨hρ_pos, hρ_sm⟩
        have hQ_sub0 : parabolicCylinder n Lam₁ z₂.1 z₂.2 ρ ⊆ S 0 :=
          (parabolicCylinder_subset_nested hn hLam₁ hdx_pos hε hc_pos hc_dx hc_t hhalf_mem hρ_mem
            hz₂).trans (hS_anti (by norm_num))
        have hz₂_in : z₂ ∈ parabolicCylinder n Lam₁ z₂.1 z₂.2 ρ := by
          rw [parabolicCylinder_eq]
          have : 0 ≤ 8 * h₀ * ρ ^ 2 := by positivity
          exact ⟨mem_closedBall_self (by positivity), by linarith, le_rfl⟩
        have hz₁_in : z₁ ∈ parabolicCylinder n Lam₁ z₂.1 z₂.2 ρ := by
          rw [parabolicCylinder_eq]
          refine ⟨?_, ?_, ht12⟩
          · rw [mem_closedBall, dist_eq_norm]
            have h1 : ‖z₁.1 - z₂.1‖ ≤ d := by
              dsimp only [d]; rw [parabolicDist_def]
              linarith [Real.sqrt_nonneg |z₁.2 - z₂.2|]
            have h2 : d ≤ ρ := le_mul_of_one_le_left hd_pos.le hc_cyl_ge1
            have h3 : ρ ≤ 10 * √(n : ℝ) * ρ :=
              le_mul_of_one_le_left hρ_pos.le (by linarith [hsqn_ge1])
            exact h1.trans (h2.trans h3)
          · have h1 : √|z₁.2 - z₂.2| ≤ d := by
              dsimp only [d]; rw [parabolicDist_def]
              linarith [norm_nonneg (z₁.1 - z₂.1)]
            have h2 : |z₁.2 - z₂.2| ≤ d ^ 2 := by
              calc |z₁.2 - z₂.2| = (√|z₁.2 - z₂.2|) ^ 2 := (Real.sq_sqrt (abs_nonneg _)).symm
                _ ≤ d ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg |z₁.2 - z₂.2|]) h1
            have h3 : 1 ≤ 8 * h₀ * c_cyl ^ 2 := by
              have hc : 1 / √(8 * h₀) ≤ c_cyl := le_max_right _ _
              have hc0 : 0 ≤ 1 / √(8 * h₀) := by positivity
              have hsq : (1 / √(8 * h₀)) ^ 2 ≤ c_cyl ^ 2 :=
                sq_le_sq' (by linarith [hc_cyl_pos]) hc
              have hval : (1 / √(8 * h₀)) ^ 2 = 1 / (8 * h₀) := by
                rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
              rw [hval, div_le_iff₀ (by positivity)] at hsq
              linarith [mul_comm (c_cyl ^ 2) (8 * h₀)]
            have h4 : z₂.2 - z₁.2 = |z₁.2 - z₂.2| := by
              rw [abs_of_nonpos (sub_nonpos.mpr ht12)]; ring
            have h5 : d ^ 2 ≤ 8 * h₀ * ρ ^ 2 := by
              have hrew : 8 * h₀ * ρ ^ 2 = (8 * h₀ * c_cyl ^ 2) * d ^ 2 := by
                dsimp only [ρ]; ring
              rw [hrew]; exact le_mul_of_one_le_left (sq_nonneg d) h3
            linarith
        have h1 : |W j z₁ - W j z₂| ≤
            parabolicOscillation (W j) (parabolicCylinder n Lam₁ z₂.1 z₂.2 ρ) :=
          abs_sub_le_parabolicOscillation (hQ_bdd hQ_sub0 j).1 (hQ_bdd hQ_sub0 j).2 hz₁_in hz₂_in
        have h2 : parabolicOscillation (W j) (parabolicCylinder n Lam₁ z₂.1 z₂.2 ρ) ≤
            ∑ i : Fin (N + 1),
              parabolicOscillation (W i) (parabolicCylinder n Lam₁ z₂.1 z₂.2 ρ) :=
          Finset.single_le_sum (fun i _ ↦
            parabolicOscillation_nonneg ⟨z₂, hz₂_in⟩ (hQ_bdd hQ_sub0 i).1 (hQ_bdd hQ_sub0 i).2)
            (Finset.mem_univ j)
        have h3 : (∑ i : Fin (N + 1),
            parabolicOscillation (W i) (parabolicCylinder n Lam₁ z₂.1 z₂.2 ρ)) ≤
              C_A * (2 * c_cyl) ^ β * d ^ β := by
          have hle := hosc_bd hhalf_mem hz₂ hρ_mem
          have hrew : ρ / (1 / 2 : ℝ) = (2 * c_cyl) * d := by dsimp only [ρ]; ring
          rw [hrew, Real.mul_rpow (by positivity) hd_pos.le, ← mul_assoc] at hle
          exact hle
        exact (h1.trans (h2.trans h3)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd_pos.le β))
      · push Not at hρ_sm
        have hd_gt : c_rad / (2 * c_cyl) ≤ d := by
          rw [div_le_iff₀ (by positivity)]
          dsimp only [ρ] at hρ_sm
          linarith
        have h1 := hW_abs j z₁ (hS_anti (by norm_num) hz₁)
        have h2 := hW_abs j z₂ (hS_anti (by norm_num) hz₂)
        have hpos_den : 0 < (c_rad / (2 * c_cyl)) ^ β := Real.rpow_pos_of_pos (by positivity) β
        calc |W j z₁ - W j z₂|
            ≤ 2 * M₂ := (abs_sub _ _).trans (by linarith)
          _ = (2 * M₂ / (c_rad / (2 * c_cyl)) ^ β) * (c_rad / (2 * c_cyl)) ^ β := by
              rw [div_mul_cancel₀ _ hpos_den.ne']
          _ ≤ H_W * d ^ β :=
              mul_le_mul (le_max_right _ _)
                (Real.rpow_le_rpow (by positivity) hd_gt hβ_pos.le) hpos_den.le hH_W_nn
  have hW_holder : ∀ z₁ ∈ S (1 / 2), ∀ z₂ ∈ S (1 / 2), ∀ j : Fin (N + 1),
      |W j z₁ - W j z₂| ≤ H_W * parabolicDist z₁ z₂ ^ β := fun z₁ hz₁ z₂ hz₂ j ↦ by
    rcases le_total z₁.2 z₂.2 with hle | hle
    · exact hW_holder_ord z₁ z₂ hz₁ hz₂ hle j
    · rw [abs_sub_comm, parabolicDist_comm]
      exact hW_holder_ord z₂ z₁ hz₂ hz₁ hle j
  have hdt_holder : ∀ z₁ ∈ S (1 / 2), ∀ z₂ ∈ S (1 / 2),
      |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤ H₂ * parabolicDist z₁ z₂ ^ β :=
    fun z₁ hz₁ z₂ hz₂ ↦ by
      have h0 := hW_holder z₁ hz₁ z₂ hz₂ 0
      simp only [W, evansKrylovFuncs_zero] at h0
      rw [show deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2 =
        -(-deriv (u z₁.1) z₁.2 - -deriv (u z₂.1) z₂.2) by ring, abs_neg]
      exact h0.trans (mul_le_mul_of_nonneg_right hHW_le_H2
        (Real.rpow_nonneg (parabolicDist_nonneg _ _) β))
  have hhess_holder : ∀ z₁ ∈ S (1 / 2), ∀ z₂ ∈ S (1 / 2), ∀ i j : Fin n,
      |hessianMatrix (fun y ↦ u y z₁.2) z₁.1 i j -
        hessianMatrix (fun y ↦ u y z₂.2) z₂.1 i j| ≤ H₂ * parabolicDist z₁ z₂ ^ β := by
    intro z₁ hz₁ z₂ hz₂ i j
    have hsym1 : (hessianMatrix (fun y ↦ u y z₁.2) z₁.1).IsSymm :=
      hessianMatrix_isSymm (((hu_sm z₁ (hS0_sub (hS_anti (by norm_num) hz₁))).comp z₁.1
        (contDiffAt_id.prodMk contDiffAt_const)).of_le (natCast_le_infty_he 2))
    have hsym2 : (hessianMatrix (fun y ↦ u y z₂.2) z₂.1).IsSymm :=
      hessianMatrix_isSymm (((hu_sm z₂ (hS0_sub (hS_anti (by norm_num) hz₂))).comp z₂.1
        (contDiffAt_id.prodMk contDiffAt_const)).of_le (natCast_le_infty_he 2))
    rw [hα i j _ hsym1, hα i j _ hsym2, ← Finset.sum_sub_distrib]
    have hsum_α : ∑ k : Fin N, |α i j k| ≤ C_α := by
      have h1 : ∑ k : Fin N, |α i j k| ≤ ∑ j' : Fin n, ∑ k : Fin N, |α i j' k| :=
        Finset.single_le_sum (f := fun j' : Fin n ↦ ∑ k : Fin N, |α i j' k|)
          (fun j' _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg _) (Finset.mem_univ j)
      have h2 : ∑ j' : Fin n, ∑ k : Fin N, |α i j' k| ≤
          ∑ i' : Fin n, ∑ j' : Fin n, ∑ k : Fin N, |α i' j' k| :=
        Finset.single_le_sum (f := fun i' : Fin n ↦ ∑ j' : Fin n, ∑ k : Fin N, |α i' j' k|)
          (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦
            Finset.sum_nonneg fun k _ ↦ abs_nonneg _) (Finset.mem_univ i)
      dsimp only [C_α]; linarith
    calc |∑ k : Fin N, (α i j k * quadForm (hessianMatrix (fun y ↦ u y z₁.2) z₁.1) (γ k) -
            α i j k * quadForm (hessianMatrix (fun y ↦ u y z₂.2) z₂.1) (γ k))|
        ≤ ∑ k : Fin N, |α i j k * (W k.succ z₁ - W k.succ z₂)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          simp only [W, evansKrylovFuncs_succ, mul_sub]; exact le_rfl
      _ ≤ ∑ k : Fin N, |α i j k| * (H_W * parabolicDist z₁ z₂ ^ β) :=
          Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hW_holder z₁ hz₁ z₂ hz₂ k.succ) (abs_nonneg _)
      _ = (∑ k : Fin N, |α i j k|) * (H_W * parabolicDist z₁ z₂ ^ β) := (Finset.sum_mul _ _ _).symm
      _ ≤ C_α * (H_W * parabolicDist z₁ z₂ ^ β) :=
          mul_le_mul_of_nonneg_right hsum_α
            (mul_nonneg hH_W_nn (Real.rpow_nonneg (parabolicDist_nonneg _ _) β))
      _ = H₂ * parabolicDist z₁ z₂ ^ β := by dsimp only [H₂]; ring
  have hS1_sub_half : K ×ˢ Icc (t₀ + ε) T ⊆ S (1 / 2) := by
    rintro ⟨x, t⟩ ⟨hxK, ht1, ht2⟩
    exact ⟨⟨x, hxK, by rw [dist_self]; positivity⟩, by linarith, ht2⟩
  have hS1_sub_U : K ×ˢ Icc (t₀ + ε) T ⊆ U ×ˢ Ioc t₀ T :=
    hS1_sub_half.trans ((hS_anti (by norm_num)).trans hS0_sub)
  refine memParabolicHolderC2Beta_iff.mpr ⟨hβ_pos, hβ_lt1, hC₂_nn, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hb := hu_bd z.1 (hS1_sub_U hz).1 z.2 (hS1_sub_U hz).2
    have h1 : 0 ≤ |u z.1 z.2| := abs_nonneg _
    have h2 : 0 ≤ ‖gradient (fun y ↦ u y z.2) z.1‖ := norm_nonneg _
    have h3 : 0 ≤ |deriv (u z.1) z.2| := abs_nonneg _
    have h4 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |hessianMatrix (fun y ↦ u y z.2) z.1 i j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hM2_le : M₂ ≤ C₂ := le_max_left _ _
    refine ⟨by linarith, by linarith, by linarith, fun i j ↦ ?_⟩
    have hij : |hessianMatrix (fun y ↦ u y z.2) z.1 i j| ≤
        ∑ a : Fin n, ∑ b : Fin n, |hessianMatrix (fun y ↦ u y z.2) z.1 a b| := by
      have ha : |hessianMatrix (fun y ↦ u y z.2) z.1 i j| ≤
          ∑ b : Fin n, |hessianMatrix (fun y ↦ u y z.2) z.1 i b| :=
        Finset.single_le_sum (f := fun b : Fin n ↦ |hessianMatrix (fun y ↦ u y z.2) z.1 i b|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
      have hb' : ∑ b : Fin n, |hessianMatrix (fun y ↦ u y z.2) z.1 i b| ≤
          ∑ a : Fin n, ∑ b : Fin n, |hessianMatrix (fun y ↦ u y z.2) z.1 a b| :=
        Finset.single_le_sum
          (f := fun a : Fin n ↦ ∑ b : Fin n, |hessianMatrix (fun y ↦ u y z.2) z.1 a b|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      exact ha.trans hb'
    linarith
  · intro z₁ hz₁ z₂ hz₂
    exact (hdt_holder z₁ (hS1_sub_half hz₁) z₂ (hS1_sub_half hz₂)).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (Real.rpow_nonneg (parabolicDist_nonneg _ _) β))
  · intro z₁ hz₁ z₂ hz₂ i j
    exact (hhess_holder z₁ (hS1_sub_half hz₁) z₂ (hS1_sub_half hz₂) i j).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (Real.rpow_nonneg (parabolicDist_nonneg _ _) β))
  · intro x t₁ t₂ h₁ h₂
    by_cases hsm : √|t₁ - t₂| ≤ d_x / 2
    · have hbox : closedBall x (√|t₁ - t₂|) ×ˢ uIcc t₁ t₂ ⊆ S (1 / 2) := by
        rintro ⟨y, t⟩ ⟨hy, ht⟩
        refine ⟨⟨x, h₁.1, ?_⟩, ?_, ?_⟩
        · have hyd : dist y x ≤ √|t₁ - t₂| := mem_closedBall.mp hy
          linarith
        · have ht_lo : min t₁ t₂ ≤ t := ht.1
          have hmin_ge : t₀ + ε ≤ min t₁ t₂ := le_min h₁.2.1 h₂.2.1
          linarith
        · exact ht.2.trans (max_le h₁.2.2 h₂.2.2)
      have hgr := norm_gradient_sub_le_rpow_time hH₂_nn hβ_pos
        (fun w hw ↦ (hu_sm w (hS0_sub (hS_anti (by norm_num) (hbox hw)))).of_le
          (natCast_le_infty_he 2))
        (fun z₁ hz₁ z₂ hz₂ ↦ hdt_holder z₁ (hbox hz₁) z₂ (hbox hz₂))
        (fun z₁ hz₁ z₂ hz₂ i j ↦ hhess_holder z₁ (hbox hz₁) z₂ (hbox hz₂) i j)
      exact hgr.trans (mul_le_mul_of_nonneg_right
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
        (Real.rpow_nonneg (abs_nonneg _) _))
    · push Not at hsm
      have hdt_ge : (d_x / 2) ^ 2 ≤ |t₁ - t₂| := by
        calc (d_x / 2) ^ 2 ≤ (√|t₁ - t₂|) ^ 2 := sq_le_sq' (by linarith) hsm.le
          _ = |t₁ - t₂| := Real.sq_sqrt (abs_nonneg _)
      have h1 : ‖gradient (fun y ↦ u y t₁) x‖ ≤ M₂ := by
        have hb := hu_bd x (hS1_sub_U h₁).1 t₁ (hS1_sub_U h₁).2
        have h4 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |hessianMatrix (fun y ↦ u y t₁) x i j| :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith [abs_nonneg (u x t₁), abs_nonneg (deriv (u x) t₁)]
      have h2 : ‖gradient (fun y ↦ u y t₂) x‖ ≤ M₂ := by
        have hb := hu_bd x (hS1_sub_U h₂).1 t₂ (hS1_sub_U h₂).2
        have h4 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |hessianMatrix (fun y ↦ u y t₂) x i j| :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith [abs_nonneg (u x t₂), abs_nonneg (deriv (u x) t₂)]
      have hden_pos : 0 < ((d_x / 2) ^ 2) ^ ((1 + β) / 2) :=
        Real.rpow_pos_of_pos (by positivity) _
      calc ‖gradient (fun y ↦ u y t₁) x - gradient (fun y ↦ u y t₂) x‖
          ≤ ‖gradient (fun y ↦ u y t₁) x‖ + ‖gradient (fun y ↦ u y t₂) x‖ := norm_sub_le _ _
        _ ≤ 2 * M₂ := by linarith
        _ = (2 * M₂ / ((d_x / 2) ^ 2) ^ ((1 + β) / 2)) * ((d_x / 2) ^ 2) ^ ((1 + β) / 2) := by
            rw [div_mul_cancel₀ _ hden_pos.ne']
        _ ≤ C₂ * |t₁ - t₂| ^ ((1 + β) / 2) :=
            mul_le_mul (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
              (Real.rpow_le_rpow (by positivity) hdt_ge (by linarith)) hden_pos.le hC₂_nn
  · intro z hz
    have hsm := hu_sm z (hS1_sub_U hz)
    exact ⟨hsm.of_le (natCast_le_infty_he 1),
      (hsm.comp z.1 (contDiffAt_id.prodMk contDiffAt_const)).of_le (natCast_le_infty_he 2)⟩

/-- **Evans–Krylov positive-time interior parabolic `C^{2,β}` estimate.** Given `n > 0`, an open
set `U` with compact subset `K ⊆ U`, an open 2-jet domain `Ω_jet` with convex symmetric-matrix
fibers, a compact subset `K_jet ⊆ Ω_jet`, a smooth operator `F` on `Ω_jet` that is concave along
symmetric-matrix segments in `Ω_jet`, parabolicity constants `0 < lam₀ ≤ Lam₀`, a bound `M₂ ≥ 0`,
and a time margin `ε > 0`, there exist `β ∈ (0, 1)` and `C₂ ≥ 0` (independent of `t₀`, `T`, and
`u`) such that for all `t₀, T` with `t₀ + ε ≤ T` and every `u` that is `C^∞` on `U × (t₀, T]`, has
2-jets in `K_jet`, solves `∂_t u = F(x, t, u, ∇ u, D² u)`, has `(lam₀, Lam₀)`-uniformly parabolic
`matrixPartialDeriv` along its 2-jet, and satisfies
`|u| + ‖∇ u‖ + |∂_t u| + ∑_{i, j} |D²_{i, j} u| ≤ M₂` on `U × (t₀, T]`, one has
`MemParabolicHolderC2Beta β C₂ (K ×ˢ Icc (t₀ + ε) T) u`. -/
theorem evansKrylov_positiveTime_holder
    {U K : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet K_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {lam₀ Lam₀ M₂ ε : ℝ}
    (hn : 0 < n) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hΩ : IsOpen Ω_jet)
    (hΩ_conv : ∀ x t z p (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
      (x, t, z, p, R₁) ∈ Ω_jet → (x, t, z, p, R₂) ∈ Ω_jet →
      ∀ θ ∈ Icc (0 : ℝ) 1, (x, t, z, p, (1 - θ) • R₁ + θ • R₂) ∈ Ω_jet)
    (hK_jet : IsCompact K_jet) (hK_sub : K_jet ⊆ Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞
      (fun q : _ × _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) Ω_jet)
    (hF_conc : ∀ x t z p (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
      (∀ θ ∈ Icc (0 : ℝ) 1, (x, t, z, p, (1 - θ) • R₁ + θ • R₂) ∈ Ω_jet) →
      ∀ θ ∈ Icc (0 : ℝ) 1,
        (1 - θ) * F x t z p R₁ + θ * F x t z p R₂ ≤ F x t z p ((1 - θ) • R₁ + θ • R₂))
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) (hM₂ : 0 ≤ M₂) (hε : 0 < ε) :
    ∃ β C₂ : ℝ, 0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧ ∀ t₀ T u, t₀ + ε ≤ T →
      (∀ z ∈ U ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z) →
      (∀ x ∈ U, ∀ t ∈ Ioc t₀ T,
        (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) →
      (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, deriv (u x) t =
        F x t (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) →
      (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, IsUniformlyParabolicMatrix lam₀ Lam₀
        (matrixPartialDeriv (F x t (u x t) (gradient (fun y ↦ u y t) x))
          (hessianMatrix (fun y ↦ u y t) x))) →
      (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ +
        |deriv (u x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂) →
      MemParabolicHolderC2Beta β C₂ (K ×ˢ Icc (t₀ + ε) T) u := by
  by_cases hKne : K.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hKne]
    refine ⟨1 / 2, 0, by norm_num, by norm_num, le_rfl, fun t₀ T u _ _ _ _ _ _ ↦ ?_⟩
    rw [Set.empty_prod]
    exact memParabolicHolderC2Beta_empty (by norm_num) (by norm_num) le_rfl u
  obtain ⟨d_x, hdx_pos, hdx_sub⟩ := exists_spatial_margin hU hK hKU hKne
  obtain ⟨N, γ, α, r₀, η, C_E, _, hγ_norm, hα, hr₀_pos, hr₀_le1, hη_pos, hη_lt1, hCE_nn, hosc⟩ :=
    exists_evansKrylov_oscillation_contraction hn hΩ hΩ_conv hK_jet hK_sub hF_sm hF_conc
      hlam hLam hM₂
  let Lam₁ : ℝ := Lam₀ + lam₀ / 2
  have hLam₁_pos : 0 < Lam₁ := by dsimp only [Lam₁]; linarith
  let h₀ : ℝ := parabolicTimeScale n Lam₁
  have hh₀_pos : 0 < h₀ := parabolicTimeScale_pos hn hLam₁_pos
  let θ_s : ℝ := parabolicShrinkFactor n
  have hθs_pos : 0 < θ_s := parabolicShrinkFactor_pos hn
  have hθs_lt1 : θ_s < 1 := parabolicShrinkFactor_lt_one hn
  have hsqn_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  let c_rad : ℝ := min r₀ (min (d_x / (40 * √(n : ℝ))) (√(ε / (128 * h₀))))
  have hc_pos : 0 < c_rad :=
    lt_min hr₀_pos (lt_min (div_pos hdx_pos (by positivity))
      (Real.sqrt_pos.mpr (div_pos hε (by positivity))))
  have hc_r0 : c_rad ≤ r₀ := min_le_left _ _
  have hc_dx : c_rad ≤ d_x / (40 * √(n : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
  have hc_t : c_rad ≤ √(ε / (128 * h₀)) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨β, δ, hβ_pos, hβ_lt1, hδ_pos, hδ_le4, hβ_η, hδ_CE⟩ :=
    exists_holder_exp_and_step hθs_pos hθs_lt1 hη_pos hη_lt1 hCE_nn
  let C_abs : ℝ := max ((4 / (θ_s * c_rad)) ^ β * (2 * ((N + 1 : ℕ) : ℝ) * M₂))
    (C_E / (θ_s ^ β * δ ^ 2))
  have hC_abs_nn : 0 ≤ C_abs := le_trans (by positivity) (le_max_right _ _)
  let C_A : ℝ := (4 / (1 - η)) * C_abs
  have hC_A_nn : 0 ≤ C_A := mul_nonneg (div_nonneg (by norm_num) (by linarith)) hC_abs_nn
  let c_cyl : ℝ := max 1 (1 / √(8 * h₀))
  let H_W : ℝ := max (C_A * (2 * c_cyl) ^ β) (2 * M₂ / (c_rad / (2 * c_cyl)) ^ β)
  let C_α : ℝ := (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin N, |α i j k|) + 1
  let H₂ : ℝ := C_α * H_W
  let C₂ : ℝ := max M₂ (max H₂ (max ((1 + (n : ℝ) ^ 2) * H₂)
    (2 * M₂ / ((d_x / 2) ^ 2) ^ ((1 + β) / 2))))
  refine ⟨β, C₂, hβ_pos, hβ_lt1, hM₂.trans (le_max_left _ _),
    fun t₀ T u hT hu_sm hu_jet hu_pde hu_par hu_bd ↦ ?_⟩
  refine memParabolicHolderC2Beta_of_osc_bound hn hLam₁_pos hdx_pos hdx_sub hε hc_pos hc_dx hc_t
    hβ_pos hβ_lt1 hC_A_nn hM₂ hγ_norm hα hu_sm hu_bd fun hσ hz hρ ↦ ?_
  exact sSup_oscillation_bound hn hK hKne hLam₁_pos hdx_pos hdx_sub hε hT hr₀_le1 hc_pos
    hc_r0 hc_dx hc_t hη_pos hη_lt1 hCE_nn hβ_pos hβ_lt1 hδ_pos hδ_le4 hβ_η hδ_CE hγ_norm
    hu_sm hu_bd (fun hr hr_le hh hh_le hE hQ2 hE_mod ↦
      hosc hr hr_le hh hh_le hE
        (fun w hw ↦ hu_sm w (hQ2 hw))
        (fun w hw ↦ hu_jet w.1 (hQ2 hw).1 w.2 (hQ2 hw).2)
        (fun w hw ↦ hu_pde w.1 (hQ2 hw).1 w.2 (hQ2 hw).2)
        (fun w hw ↦ hu_par w.1 (hQ2 hw).1 w.2 (hQ2 hw).2)
        (fun w hw ↦ hu_bd w.1 (hQ2 hw).1 w.2 (hQ2 hw).2)
        hE_mod)
    hσ hz hρ

end TauCeti.PDE
end
