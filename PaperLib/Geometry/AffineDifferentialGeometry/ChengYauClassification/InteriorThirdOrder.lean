module

public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.CalabiIdentity
public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.PogorelovEstimates

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Interior Calabi `C³` A Priori Estimates for Monge–Ampère and Cheng–Yau Equations

This file proves the interior Calabi third-order a priori estimate for smooth strictly convex
solutions of the Monge–Ampère equation `log det (D² u) = f` and specializes it to:
1. Euclidean balls `ball x₀ R` for general `log det (D² u) = f`
   (`calabi_ball_bound_of_mongeAmpere`),
2. sublevel sets `{x ∈ Ω | u x < -c₀}` of classical Cheng–Yau potentials (`IsChengYauPotential`)
   given two-sided Hessian bounds (`calabi_sublevel_bound_of_isChengYauPotential`), and
3. a self-contained interior `C¹ → C³` bound on sublevel sets `{x ∈ Ω | u x < -2 * c₀}` of
   `IsChengYauPotential` combining Pogorelov's `C²` estimate, determinant eigenvalue control, and
   Calabi's `C³` estimate (`chengYau_interior_C3_of_C1_bounds`).

## Main declarations

- `TauCeti.calabiConst`: explicit Calabi `C³` constant for general cutoffs and PDE bounds.
- `TauCeti.chengYauCalabiConst`: explicit Calabi `C³` constant on Cheng–Yau sublevel sets.
- `TauCeti.calabi_third_order_cutoff_bound`: general interior cutoff maximum-principle bound on
  `φ(x)^2 * calabiS u x`.
- `TauCeti.calabi_ball_bound_of_mongeAmpere`: interior ball `C³` bound on `ball x₀ (R / 2)` for
  `log det (D² u) = f`.
- `TauCeti.calabi_sublevel_bound_of_isChengYauPotential`: interior `C³` bound on sublevel sets
  `{x ∈ Ω | u x < -c₀}` of `IsChengYauPotential Ω u`.
- `TauCeti.chengYau_interior_C3_of_C1_bounds`: end-to-end `C¹ → C³` interior estimate on sublevel
  sets `{x ∈ Ω | u x < -2 * c₀}` of `IsChengYauPotential Ω u`.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Matrix NNReal Real

namespace TauCeti

open PaperLib.ChengYauClassification

section InteriorThirdOrder

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Explicit constant in the interior Calabi `C³` cutoff estimate
`(φ x) ^ 2 * calabiS u x ≤ calabiConst n lam Φ₀ Φ₁ Φ₂ K₀ F₂ F₃`. -/
def calabiConst (n : ℕ) (lam Φ₀ Φ₁ Φ₂ K₀ F₂ F₃ : ℝ) : ℝ :=
  let B := (2 * K₀ + 1) * Φ₀ ^ 2 + (n : ℝ) * lam⁻¹ * (6 * Φ₁ ^ 2 + 2 * Φ₀ * Φ₂)
  let C := Φ₀ ^ 4 * (9 * (n : ℝ) ^ 2 * F₂ ^ 2 + (n : ℝ) ^ 3 * F₃ ^ 2)
  4 * (n : ℝ) * B + Real.sqrt (8 * (n : ℝ) * C)

@[simp]
lemma calabiConst_def (n : ℕ) (lam Φ₀ Φ₁ Φ₂ K₀ F₂ F₃ : ℝ) :
    calabiConst n lam Φ₀ Φ₁ Φ₂ K₀ F₂ F₃ =
      4 * (n : ℝ) *
          ((2 * K₀ + 1) * Φ₀ ^ 2 + (n : ℝ) * lam⁻¹ * (6 * Φ₁ ^ 2 + 2 * Φ₀ * Φ₂)) +
        Real.sqrt (8 * (n : ℝ) *
          (Φ₀ ^ 4 * (9 * (n : ℝ) ^ 2 * F₂ ^ 2 + (n : ℝ) ^ 3 * F₃ ^ 2))) :=
  rfl

lemma calabiConst_nonneg (n : ℕ) {lam Φ₀ Φ₁ Φ₂ K₀ F₂ F₃ : ℝ}
    (hlam : 0 ≤ lam) (hΦ₀ : 0 ≤ Φ₀) (hΦ₂ : 0 ≤ Φ₂) (hK₀ : 0 ≤ K₀) :
    0 ≤ calabiConst n lam Φ₀ Φ₁ Φ₂ K₀ F₂ F₃ := by
  rw [calabiConst_def]
  positivity

/-- Explicit Calabi `C³` constant on sublevel sets `{u < -c₀}` of `IsChengYauPotential Ω u`. -/
def chengYauCalabiConst (n : ℕ) (c₀ lam Lam M₀ M₁ : ℝ) : ℝ :=
  let K₀ := ((n : ℝ) + 2) / c₀
  let F₂ := ((n : ℝ) + 2) * (c₀⁻¹ + M₁ ^ 2 / (lam * c₀ ^ 2))
  let F₃ := ((n : ℝ) + 2) * (3 * M₁ / (Real.sqrt lam * c₀ ^ 2) +
    2 * M₁ ^ 3 / (lam * Real.sqrt lam * c₀ ^ 3))
  calabiConst n lam M₀ M₁ Lam K₀ F₂ F₃

@[simp]
lemma chengYauCalabiConst_def (n : ℕ) (c₀ lam Lam M₀ M₁ : ℝ) :
    chengYauCalabiConst n c₀ lam Lam M₀ M₁ =
      calabiConst n lam M₀ M₁ Lam (((n : ℝ) + 2) / c₀)
        (((n : ℝ) + 2) * (c₀⁻¹ + M₁ ^ 2 / (lam * c₀ ^ 2)))
        (((n : ℝ) + 2) * (3 * M₁ / (Real.sqrt lam * c₀ ^ 2) +
          2 * M₁ ^ 3 / (lam * Real.sqrt lam * c₀ ^ 3))) := rfl

lemma chengYauCalabiConst_nonneg (n : ℕ) {c₀ lam Lam M₀ M₁ : ℝ}
    (hc₀ : 0 ≤ c₀) (hlam : 0 ≤ lam) (hLam : 0 ≤ Lam) (hM₀ : 0 ≤ M₀) :
    0 ≤ chengYauCalabiConst n c₀ lam Lam M₀ M₁ :=
  calabiConst_nonneg n hlam hM₀ hLam (by positivity)

private lemma isSymmetric_hessian {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    (fderiv ℝ (∇ u) x).toLinearMap.IsSymmetric := by
  have hgrad : ContDiffAt ℝ 1 (∇ u) x :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp x
      (hu.fderiv_right (m := 1) (by norm_num))
  exact isSymmetric_of_hasFDerivAt_gradient
    ((hu.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num))
    (hgrad.differentiableAt one_ne_zero).hasFDerivAt

private lemma norm_sq_posDefInvSqrt_le {H : E →L[ℝ] E} {lam : ℝ}
    (hSym : H.toLinearMap.IsSymmetric)
    (hPos : ∀ v : E, v ≠ 0 → 0 < ⟪H v, v⟫_ℝ)
    (hlam : 0 < lam) (hLow : ∀ v : E, lam * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ) (v : E) :
    ‖posDefInvSqrt H v‖ ^ 2 ≤ lam⁻¹ * ‖v‖ ^ 2 := by
  let A := posDefInvSqrt H
  have hA_sym := isSymmetric_posDefInvSqrt hSym hPos
  have hcomp := posDefInvSqrt_comp_self_comp_posDefInvSqrt hSym hPos
  have hinner : ⟪H (A v), A v⟫_ℝ = ‖v‖ ^ 2 := by
    have hs := hA_sym (H (A v)) v
    change ⟪A (H (A v)), v⟫_ℝ = ⟪H (A v), A v⟫_ℝ at hs
    have hv : A (H (A v)) = v := congrArg (fun L : E →L[ℝ] E ↦ L v) hcomp
    rw [← hs, hv, real_inner_self_eq_norm_sq]
  have hle : lam * ‖A v‖ ^ 2 ≤ ‖v‖ ^ 2 := hinner ▸ hLow (A v)
  have hmul := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hlam).le
  rwa [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul] at hmul

private lemma norm_posDefInvSqrt_le {H : E →L[ℝ] E} {lam : ℝ}
    (hSym : H.toLinearMap.IsSymmetric)
    (hPos : ∀ v : E, v ≠ 0 → 0 < ⟪H v, v⟫_ℝ)
    (hlam : 0 < lam) (hLow : ∀ v : E, lam * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ) (v : E) :
    ‖posDefInvSqrt H v‖ ≤ Real.sqrt lam⁻¹ * ‖v‖ := by
  have hsq := norm_sq_posDefInvSqrt_le hSym hPos hlam hLow v
  have hrhs : (Real.sqrt lam⁻¹ * ‖v‖) ^ 2 = lam⁻¹ * ‖v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (inv_pos.mpr hlam).le]
  have hle : ‖posDefInvSqrt H v‖ ^ 2 ≤ (Real.sqrt lam⁻¹ * ‖v‖) ^ 2 := hrhs.symm ▸ hsq
  have habs := sq_le_sq.mp hle
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at habs

private lemma quadratic_bound_of_calabi {n : ℕ} (hn : 1 ≤ n) {X B C : ℝ}
    (hX : 0 ≤ X) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hineq : (1 / (4 * (n : ℝ))) * X ^ 2 ≤ B * X + C) :
    X ≤ 4 * (n : ℝ) * B + Real.sqrt (8 * (n : ℝ) * C) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h8n : 0 < 8 * (n : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hineq h8n.le
  have hlhs : 8 * (n : ℝ) * ((1 / (4 * (n : ℝ))) * X ^ 2) = 2 * X ^ 2 := by
    field_simp [hn_pos.ne']; ring
  rw [hlhs] at hmul
  have hsq_nonneg : 0 ≤ (X - 4 * (n : ℝ) * B) ^ 2 := sq_nonneg _
  have hX2 : X ^ 2 ≤ 16 * (n : ℝ) ^ 2 * B ^ 2 + 8 * (n : ℝ) * C := by nlinarith
  have hrhs_nn : 0 ≤ 4 * (n : ℝ) * B + Real.sqrt (8 * (n : ℝ) * C) := by positivity
  have hrhs_sq : (4 * (n : ℝ) * B + Real.sqrt (8 * (n : ℝ) * C)) ^ 2 =
      16 * (n : ℝ) ^ 2 * B ^ 2 + 8 * (n : ℝ) * B * Real.sqrt (8 * (n : ℝ) * C) +
        8 * (n : ℝ) * C := by
    calc (4 * (n : ℝ) * B + Real.sqrt (8 * (n : ℝ) * C)) ^ 2
        = 16 * (n : ℝ) ^ 2 * B ^ 2 + 8 * (n : ℝ) * B * Real.sqrt (8 * (n : ℝ) * C) +
            (Real.sqrt (8 * (n : ℝ) * C)) ^ 2 := by ring
      _ = 16 * (n : ℝ) ^ 2 * B ^ 2 + 8 * (n : ℝ) * B * Real.sqrt (8 * (n : ℝ) * C) +
            8 * (n : ℝ) * C := by rw [Real.sq_sqrt (by positivity)]
  have hle_sq : X ^ 2 ≤ (4 * (n : ℝ) * B + Real.sqrt (8 * (n : ℝ) * C)) ^ 2 := by
    have hmid : 0 ≤ 8 * (n : ℝ) * B * Real.sqrt (8 * (n : ℝ) * C) := by positivity
    linarith
  have habs := sq_le_sq.mp hle_sq
  rwa [abs_of_nonneg hX, abs_of_nonneg hrhs_nn] at habs

private lemma calabi_combine_quadratic {n : ℕ} (hn : 1 ≤ n)
    {lam Φ₀ Φ₁ Φ₂ K₀ F₂ F₃ φ₀ S₀ L : ℝ}
    (hlam : 0 < lam) (hΦ₂ : 0 ≤ Φ₂) (hK₀ : 0 ≤ K₀)
    (hφ₀_nn : 0 ≤ φ₀) (hφ₀_le : φ₀ ≤ Φ₀) (hS₀_nn : 0 ≤ S₀)
    (hlow : (1 / (4 * (n : ℝ))) * S₀ ^ 2 - (2 * K₀ + 1) * S₀ -
      9 * (n : ℝ) ^ 2 * F₂ ^ 2 - (n : ℝ) ^ 3 * F₃ ^ 2 ≤ L)
    (hup : φ₀ ^ 2 * L ≤ (n : ℝ) * lam⁻¹ * (6 * Φ₁ ^ 2 + 2 * Φ₀ * Φ₂) * S₀) :
    φ₀ ^ 2 * S₀ ≤ calabiConst n lam Φ₀ Φ₁ Φ₂ K₀ F₂ F₃ := by
  set a := (1 : ℝ) / (4 * (n : ℝ))
  set d := (n : ℝ) * lam⁻¹ * (6 * Φ₁ ^ 2 + 2 * Φ₀ * Φ₂)
  set c₀ := 9 * (n : ℝ) ^ 2 * F₂ ^ 2 + (n : ℝ) ^ 3 * F₃ ^ 2
  set B := (2 * K₀ + 1) * Φ₀ ^ 2 + d
  set C := Φ₀ ^ 4 * c₀
  set X := φ₀ ^ 2 * S₀
  have h1 : φ₀ ^ 2 * (a * S₀ ^ 2 - (2 * K₀ + 1) * S₀ - c₀) ≤ φ₀ ^ 2 * L :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg φ₀)
  have h2 : a * φ₀ ^ 2 * S₀ ^ 2 ≤ ((2 * K₀ + 1) * φ₀ ^ 2 + d) * S₀ + φ₀ ^ 2 * c₀ := by
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg φ₀)
  have hφ2 : φ₀ ^ 2 ≤ Φ₀ ^ 2 := by nlinarith
  have hφ4 : φ₀ ^ 4 ≤ Φ₀ ^ 4 := by
    have := mul_le_mul hφ2 hφ2 (sq_nonneg _) (sq_nonneg _)
    linarith [show φ₀ ^ 4 = φ₀ ^ 2 * φ₀ ^ 2 by ring, show Φ₀ ^ 4 = Φ₀ ^ 2 * Φ₀ ^ 2 by ring]
  have hX_nn : 0 ≤ X := mul_nonneg (sq_nonneg _) hS₀_nn
  have hB_le : ((2 * K₀ + 1) * φ₀ ^ 2 + d) * X ≤ B * X := by
    refine mul_le_mul_of_nonneg_right ?_ hX_nn
    have : 0 ≤ 2 * K₀ + 1 := by linarith
    nlinarith
  have hC_le : φ₀ ^ 4 * c₀ ≤ C := mul_le_mul_of_nonneg_right hφ4 (by positivity)
  have hX_ineq : (1 / (4 * (n : ℝ))) * X ^ 2 ≤ B * X + C := by
    have hL : φ₀ ^ 2 * (a * φ₀ ^ 2 * S₀ ^ 2) = (1 / (4 * (n : ℝ))) * X ^ 2 := by
      simp only [a, X]; ring
    have hR : φ₀ ^ 2 * (((2 * K₀ + 1) * φ₀ ^ 2 + d) * S₀ + φ₀ ^ 2 * c₀) =
        ((2 * K₀ + 1) * φ₀ ^ 2 + d) * X + φ₀ ^ 4 * c₀ := by
      simp only [X]; ring
    linarith
  have hΦ₀ : 0 ≤ Φ₀ := hφ₀_nn.trans hφ₀_le
  have hB_nn : 0 ≤ B := by dsimp only [B, d]; positivity
  have hC_nn : 0 ≤ C := by dsimp only [C, c₀]; positivity
  exact quadratic_bound_of_calabi hn hX_nn hB_nn hC_nn hX_ineq

/-- Local-maximum upper bound on `φ(0)² ∑_a ∂_a² S(0)` for `Ψ = φ² S` maximized at `0`. -/
private lemma calabi_max_point_laplacian_upper
    {φ S : E → ℝ} {lam Φ₀ Φ₁ Φ₂ : ℝ}
    (hlam : 0 < lam) (hΦ₂ : 0 ≤ Φ₂)
    (hφ_cd : ContDiffAt ℝ 2 φ 0) (hS_cd : ContDiffAt ℝ 2 S 0)
    (hφ0_pos : 0 < φ 0) (hφ0_le : φ 0 ≤ Φ₀) (hS0_nn : 0 ≤ S 0)
    (hmax : IsLocalMax (fun z ↦ (φ z) ^ 2 * S z) 0)
    (hφ1 : ∀ a : Fin n, (dirDeriv (stdBasis n a) φ 0) ^ 2 ≤ lam⁻¹ * Φ₁ ^ 2)
    (hφ2 : ∀ a : Fin n, -dirDeriv (stdBasis n a) (dirDeriv (stdBasis n a) φ) 0 ≤ lam⁻¹ * Φ₂) :
    (φ 0) ^ 2 * ∑ a : Fin n, dirDeriv (stdBasis n a) (dirDeriv (stdBasis n a) S) 0 ≤
      (n : ℝ) * lam⁻¹ * (6 * Φ₁ ^ 2 + 2 * Φ₀ * Φ₂) * S 0 := by
  let Ψ : E → ℝ := fun z ↦ (φ z) ^ 2 * S z
  have hΨ_cd : ContDiffAt ℝ 2 Ψ 0 := (hφ_cd.pow 2).mul hS_cd
  have hpt : ∀ a : Fin n,
      (φ 0) ^ 2 * dirDeriv (stdBasis n a) (dirDeriv (stdBasis n a) S) 0 ≤
        lam⁻¹ * (6 * Φ₁ ^ 2 + 2 * Φ₀ * Φ₂) * S 0 := by
    intro a
    set e := stdBasis n a
    have h1 : dirDeriv e Ψ 0 = 0 :=
      dirDeriv_eq_zero_of_isLocalMax hmax (hΨ_cd.differentiableAt (by norm_num)) e
    have h2 : dirDeriv e (dirDeriv e Ψ) 0 ≤ 0 :=
      dirDeriv_dirDeriv_nonpos_of_isLocalMax hmax hΨ_cd e
    have hd_φsq : dirDeriv e (fun z ↦ (φ z) ^ 2) 0 = 2 * φ 0 * dirDeriv e φ 0 :=
      dirDeriv_sq (hφ_cd.differentiableAt (by norm_num))
    have hd2_φsq : dirDeriv e (dirDeriv e (fun z ↦ (φ z) ^ 2)) 0 =
        2 * (dirDeriv e φ 0) ^ 2 + 2 * φ 0 * dirDeriv e (dirDeriv e φ) 0 := by
      have hsq : (fun z ↦ (φ z) ^ 2) = fun z ↦ φ z * φ z := funext fun _ ↦ sq _
      rw [hsq, dirDeriv_dirDeriv_mul hφ_cd hφ_cd]; ring
    have h1_exp : 2 * φ 0 * dirDeriv e φ 0 * S 0 + (φ 0) ^ 2 * dirDeriv e S 0 = 0 := by
      have h := dirDeriv_mul ((hφ_cd.pow 2).differentiableAt (by norm_num))
        (hS_cd.differentiableAt (by norm_num)) (v := e)
      change dirDeriv e Ψ 0 = _ at h
      rw [h1, hd_φsq] at h
      exact h.symm
    have h2_exp :
        (2 * (dirDeriv e φ 0) ^ 2 + 2 * φ 0 * dirDeriv e (dirDeriv e φ) 0) * S 0 +
        2 * (2 * φ 0 * dirDeriv e φ 0) * dirDeriv e S 0 +
        (φ 0) ^ 2 * dirDeriv e (dirDeriv e S) 0 ≤ 0 := by
      have h := dirDeriv_dirDeriv_mul (hφ_cd.pow 2) hS_cd (v := e)
      change dirDeriv e (dirDeriv e Ψ) 0 = _ at h
      rw [hd2_φsq, hd_φsq] at h
      linarith
    have hSa : φ 0 * dirDeriv e S 0 = -2 * dirDeriv e φ 0 * S 0 := by
      have hmul : φ 0 * (φ 0 * dirDeriv e S 0 + 2 * dirDeriv e φ 0 * S 0) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h0' | h0'
      · linarith
      · linarith
    have hS2_le : (φ 0) ^ 2 * dirDeriv e (dirDeriv e S) 0 ≤
        (6 * (dirDeriv e φ 0) ^ 2 - 2 * φ 0 * dirDeriv e (dirDeriv e φ) 0) * S 0 := by
      have hmid : 2 * (2 * φ 0 * dirDeriv e φ 0) * dirDeriv e S 0 =
          4 * dirDeriv e φ 0 * (φ 0 * dirDeriv e S 0) := by ring
      rw [hmid, hSa] at h2_exp
      linarith
    have hcoef_le :
        6 * (dirDeriv e φ 0) ^ 2 - 2 * φ 0 * dirDeriv e (dirDeriv e φ) 0 ≤
          lam⁻¹ * (6 * Φ₁ ^ 2 + 2 * Φ₀ * Φ₂) := by
      have h1' : 6 * (dirDeriv e φ 0) ^ 2 ≤ 6 * (lam⁻¹ * Φ₁ ^ 2) := by linarith [hφ1 a]
      have h2' : -2 * φ 0 * dirDeriv e (dirDeriv e φ) 0 ≤ 2 * Φ₀ * (lam⁻¹ * Φ₂) := by
        have hstep1 : 2 * φ 0 * (-dirDeriv e (dirDeriv e φ) 0) ≤ 2 * φ 0 * (lam⁻¹ * Φ₂) := by
          nlinarith [hφ2 a]
        have hstep2 : 2 * φ 0 * (lam⁻¹ * Φ₂) ≤ 2 * Φ₀ * (lam⁻¹ * Φ₂) := by
          have hnn : 0 ≤ lam⁻¹ * Φ₂ := by positivity
          nlinarith
        linarith
      linarith
    exact hS2_le.trans (mul_le_mul_of_nonneg_right hcoef_le hS0_nn)
  calc (φ 0) ^ 2 * ∑ a : Fin n, dirDeriv (stdBasis n a) (dirDeriv (stdBasis n a) S) 0
      = ∑ a : Fin n, (φ 0) ^ 2 * dirDeriv (stdBasis n a) (dirDeriv (stdBasis n a) S) 0 :=
        Finset.mul_sum ..
    _ ≤ ∑ _a : Fin n, lam⁻¹ * (6 * Φ₁ ^ 2 + 2 * Φ₀ * Φ₂) * S 0 :=
        Finset.sum_le_sum fun a _ ↦ hpt a
    _ = (n : ℝ) * lam⁻¹ * (6 * Φ₁ ^ 2 + 2 * Φ₀ * Φ₂) * S 0 := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- **General interior Calabi `C³` cutoff estimate.**
Let `u ∈ C^5(W)` be strictly convex on a bounded open set `U` with `closure U ⊆ W`, satisfying
`log det (D² u) = f` on `U`, a uniform lower Hessian bound `lam * ‖v‖² ≤ ⟪D² u(x) v, v⟫`, a `C²`
cutoff `φ` positive on `U` and vanishing on `frontier U` with `0 ≤ φ ≤ Φ₀`, `|∂_v φ| ≤ Φ₁ ‖v‖`,
`|∂_v² φ| ≤ Φ₂ ‖v‖²`, and affine-normalized derivative bounds `(K₀, F₂, F₃)` on `f` at each
point of `U`. Then `(φ x)² * calabiS u x ≤ calabiConst n lam Φ₀ Φ₁ Φ₂ K₀ F₂ F₃` on `U`. -/
theorem calabi_third_order_cutoff_bound (hn : 1 ≤ n)
    {W U : Set E} (hW : IsOpen W) (hU : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hU_cl : closure U ⊆ W)
    {u f φ : E → ℝ} (hu : ContDiffOn ℝ 5 u W) (hφ : ContDiffOn ℝ 2 φ W)
    (hpd : ∀ x ∈ W, ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ)
    (hpde : ∀ x ∈ U, Real.log (fderiv ℝ (∇ u) x).det = f x)
    {lam Φ₀ Φ₁ Φ₂ K₀ F₂ F₃ : ℝ}
    (hlam : 0 < lam) (hΦ₀ : 0 ≤ Φ₀) (_hΦ₁ : 0 ≤ Φ₁) (hΦ₂ : 0 ≤ Φ₂)
    (hK₀ : 0 ≤ K₀) (hF₂ : 0 ≤ F₂) (hF₃ : 0 ≤ F₃)
    (hLow : ∀ x ∈ U, ∀ v : E, lam * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ)
    (hφ_pos : ∀ x ∈ U, 0 < φ x)
    (hφ_fr : ∀ x ∈ frontier U, φ x = 0)
    (hφ_le : ∀ x ∈ U, φ x ≤ Φ₀)
    (hφ1 : ∀ x ∈ U, ∀ v : E, |dirDeriv v φ x| ≤ Φ₁ * ‖v‖)
    (hφ2 : ∀ x ∈ U, ∀ v : E, |dirDeriv v (dirDeriv v φ) x| ≤ Φ₂ * ‖v‖ ^ 2)
    (hf2_norm : ∀ x ∈ U, ∀ i p : Fin n,
      |dirDeriv (stdBasis n i) (dirDeriv (stdBasis n p)
        (fun z ↦ f (x + posDefInvSqrt (fderiv ℝ (∇ u) x) z))) 0| ≤ F₂)
    (hf3_norm : ∀ x ∈ U, ∀ i j k : Fin n,
      |dirDeriv (stdBasis n i) (dirDeriv (stdBasis n j) (dirDeriv (stdBasis n k)
        (fun z ↦ f (x + posDefInvSqrt (fderiv ℝ (∇ u) x) z)))) 0| ≤
        K₀ * |dirDeriv (stdBasis n i) (dirDeriv (stdBasis n j) (dirDeriv (stdBasis n k)
          (fun z ↦ u (x + posDefInvSqrt (fderiv ℝ (∇ u) x) z)))) 0| + F₃) :
    ∀ x ∈ U, (φ x) ^ 2 * calabiS u x ≤ calabiConst n lam Φ₀ Φ₁ Φ₂ K₀ F₂ F₃ := by
  intro x hxU
  have hSym : ∀ y ∈ W, (fderiv ℝ (∇ u) y).toLinearMap.IsSymmetric := fun y hy ↦
    isSymmetric_hessian ((hu.contDiffAt (hW.mem_nhds hy)).of_le (by norm_num))
  have hdet_ne : ∀ y ∈ W, (fderiv ℝ (∇ u) y).det ≠ 0 := fun y hy ↦ by
    rw [det_toLinearMap_eq_coordMatrix_det]
    exact ((coordMatrix_posDef_iff _).mpr ⟨hSym y hy, hpd y hy⟩).det_pos.ne'
  let Ψ : E → ℝ := fun y ↦ (φ y) ^ 2 * calabiS u y
  have hΨ_cont : ContinuousOn Ψ (closure U) := by
    intro y hy
    have hyW : y ∈ W := hU_cl hy
    have hcd_u : ContDiffAt ℝ 5 u y := hu.contDiffAt (hW.mem_nhds hyW)
    have hcd_S : ContDiffAt ℝ 2 (calabiS u) y :=
      contDiffAt_calabiS (hcd_u.of_le (by norm_num)) (hdet_ne y hyW)
    have hcd_φ : ContDiffAt ℝ 2 φ y := hφ.contDiffAt (hW.mem_nhds hyW)
    exact ((hcd_φ.continuousAt.pow 2).mul hcd_S.continuousAt).continuousWithinAt
  have hK_comp : IsCompact (closure U) := hU_bdd.isCompact_closure
  obtain ⟨x₀, hx₀_cl, hx₀_max⟩ := hK_comp.exists_isMaxOn ⟨x, subset_closure hxU⟩ hΨ_cont
  by_cases hΨ₀ : Ψ x₀ ≤ 0
  · exact (hx₀_max (subset_closure hxU)).trans
      (hΨ₀.trans (calabiConst_nonneg n hlam.le hΦ₀ hΦ₂ hK₀))
  push Not at hΨ₀
  have hx₀U : x₀ ∈ U := by
    by_contra hx₀_notU
    have hx₀_fr : x₀ ∈ frontier U := ⟨hx₀_cl, by rwa [hU.interior_eq]⟩
    have h0 : Ψ x₀ = 0 := by simp [Ψ, hφ_fr x₀ hx₀_fr]
    linarith
  have hφ₀_pos : 0 < φ x₀ := hφ_pos x₀ hx₀U
  have hφ₀_le : φ x₀ ≤ Φ₀ := hφ_le x₀ hx₀U
  have hx₀W : x₀ ∈ W := hU_cl hx₀_cl
  have hu5 : ContDiffAt ℝ 5 u x₀ := hu.contDiffAt (hW.mem_nhds hx₀W)
  have hφ2_cd : ContDiffAt ℝ 2 φ x₀ := hφ.contDiffAt (hW.mem_nhds hx₀W)
  have hS₀_nn : 0 ≤ calabiS u x₀ :=
    calabiS_nonneg (hu5.of_le (by norm_num)) (hSym x₀ hx₀W) (hpd x₀ hx₀W)
  let H := fderiv ℝ (∇ u) x₀
  let A := posDefInvSqrt H
  let utilde : E → ℝ := fun z ↦ u (x₀ + A z)
  let ftilde : E → ℝ := fun z ↦ f (x₀ + A z)
  let φtilde : E → ℝ := fun z ↦ φ (x₀ + A z)
  have hA_sym := isSymmetric_posDefInvSqrt (hSym x₀ hx₀W) (hpd x₀ hx₀W)
  have hA_pos := posDef_posDefInvSqrt (hSym x₀ hx₀W) (hpd x₀ hx₀W)
  have hA_det : (coordMatrix A).det ≠ 0 :=
    ((coordMatrix_posDef_iff A).mpr ⟨hA_sym, hA_pos⟩).det_pos.ne'
  have h0 : x₀ + A 0 = x₀ := by simp
  have haff_cd : ContDiffAt ℝ 5 (fun z : E ↦ x₀ + A z) 0 :=
    contDiffAt_const.add A.contDiff.contDiffAt
  have hutilde_5 : ContDiffAt ℝ 5 utilde 0 :=
    (by rw [h0]; exact hu5 : ContDiffAt ℝ 5 u (x₀ + A 0)).comp 0 haff_cd
  have hφtilde_2 : ContDiffAt ℝ 2 φtilde 0 :=
    (by rw [h0]; exact hφ2_cd : ContDiffAt ℝ 2 φ (x₀ + A 0)).comp 0 (haff_cd.of_le (by norm_num))
  have hid : hessMat (stdBasis n) utilde 0 = 1 :=
    hessMat_comp_posDefInvSqrt (hu5.of_le (by norm_num)) (hSym x₀ hx₀W) (hpd x₀ hx₀W)
  have hdet_tilde0 : (fderiv ℝ (∇ utilde) 0).det ≠ 0 := by
    rw [← hessMat_det_eq (stdBasis n) (hutilde_5.of_le (by norm_num)), hid, Matrix.det_one]
    exact one_ne_zero
  have hStilde_2 : ContDiffAt ℝ 2 (calabiS utilde) 0 :=
    contDiffAt_calabiS (hutilde_5.of_le (by norm_num)) hdet_tilde0
  have hcont_aff : ContinuousAt (fun z : E ↦ x₀ + A z) 0 :=
    continuousAt_const.add A.continuous.continuousAt
  have hmemU : ∀ᶠ z in 𝓝 (0 : E), x₀ + A z ∈ U :=
    hcont_aff.eventually
      (show U ∈ 𝓝 ((fun z : E ↦ x₀ + A z) 0) by simpa [h0] using hU.mem_nhds hx₀U)
  have hS_ev : calabiS utilde =ᶠ[𝓝 (0 : E)] fun z ↦ calabiS u (x₀ + A z) := by
    filter_upwards [hmemU] with z hzU
    have hzW : x₀ + A z ∈ W := hU_cl (subset_closure hzU)
    exact calabiS_comp_affine x₀ A hA_det
      ((hu.contDiffAt (hW.mem_nhds hzW)).of_le (by norm_num)) (hdet_ne _ hzW)
  have hS0 : calabiS utilde 0 = calabiS u x₀ := by simpa [h0] using hS_ev.self_of_nhds
  have hΨtilde_max : IsLocalMax (fun z ↦ (φtilde z) ^ 2 * calabiS utilde z) 0 := by
    filter_upwards [hmemU, hS_ev] with z hzU hSz
    change (φ (x₀ + A z)) ^ 2 * calabiS utilde z ≤ (φ (x₀ + A 0)) ^ 2 * calabiS utilde 0
    rw [hSz, h0, hS0]
    exact hx₀_max (subset_closure hzU)
  have hpde_tilde : (fun z ↦ Real.log (fderiv ℝ (∇ utilde) z).det) =ᶠ[𝓝 (0 : E)]
      fun z ↦ ftilde z + Real.log ((coordMatrix A).det ^ 2) := by
    filter_upwards [hmemU] with z hzU
    have hzW : x₀ + A z ∈ W := hU_cl (subset_closure hzU)
    have huz : ContDiffAt ℝ 2 u (x₀ + A z) :=
      (hu.contDiffAt (hW.mem_nhds hzW)).of_le (by norm_num)
    have hutildez : ContDiffAt ℝ 2 utilde z :=
      huz.comp z (contDiffAt_const.add A.contDiff.contDiffAt)
    have hdet_u_pos : 0 < (fderiv ℝ (∇ u) (x₀ + A z)).det := by
      rw [det_toLinearMap_eq_coordMatrix_det]
      exact ((coordMatrix_posDef_iff _).mpr ⟨hSym _ hzW, hpd _ hzW⟩).det_pos
    have hdet_A2_pos : 0 < (coordMatrix A).det ^ 2 := sq_pos_of_ne_zero hA_det
    have hdet_eq : (fderiv ℝ (∇ utilde) z).det =
        (fderiv ℝ (∇ u) (x₀ + A z)).det * (coordMatrix A).det ^ 2 := by
      rw [← hessMat_det_eq (stdBasis n) hutildez,
        hessMat_comp_affine x₀ A huz,
        Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        hessMat_det_eq (stdBasis n) huz]
      ring
    rw [hdet_eq, Real.log_mul hdet_u_pos.ne' hdet_A2_pos.ne', hpde _ hzU]
  have hAe_sq : ∀ a : Fin n, ‖A (stdBasis n a)‖ ^ 2 ≤ lam⁻¹ := fun a ↦ by
    have h := norm_sq_posDefInvSqrt_le (hSym x₀ hx₀W) (hpd x₀ hx₀W) hlam (hLow x₀ hx₀U)
      (stdBasis n a)
    simpa [A, (stdBasis n).orthonormal.1 a] using h
  have hS_lap_upper :
      (φ x₀) ^ 2 *
        ∑ a : Fin n, dirDeriv (stdBasis n a) (dirDeriv (stdBasis n a) (calabiS utilde)) 0 ≤
      (n : ℝ) * lam⁻¹ * (6 * Φ₁ ^ 2 + 2 * Φ₀ * Φ₂) * calabiS u x₀ := by
    have h := calabi_max_point_laplacian_upper (lam := lam) (Φ₀ := Φ₀) (Φ₁ := Φ₁) (Φ₂ := Φ₂)
      hlam hΦ₂ hφtilde_2 hStilde_2
      (by simpa [φtilde, h0] using hφ₀_pos) (by simpa [φtilde, h0] using hφ₀_le)
      (hS0.symm ▸ hS₀_nn) hΨtilde_max
      (fun a ↦ by
        have hda : dirDeriv (stdBasis n a) φtilde 0 = dirDeriv (A (stdBasis n a)) φ x₀ := by
          have hd := dirDeriv_comp_affine x₀ A (y := 0)
            (by rw [h0]; exact hφ2_cd.differentiableAt (by norm_num)) (stdBasis n a)
          simpa [φtilde, h0] using hd
        rw [hda]
        have habs := hφ1 x₀ hx₀U (A (stdBasis n a))
        have hsq : (dirDeriv (A (stdBasis n a)) φ x₀) ^ 2 ≤ (Φ₁ * ‖A (stdBasis n a)‖) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        have hmul := mul_le_mul_of_nonneg_left (hAe_sq a) (sq_nonneg Φ₁)
        nlinarith)
      (fun a ↦ by
        have hdaa : dirDeriv (stdBasis n a) (dirDeriv (stdBasis n a) φtilde) 0 =
            dirDeriv (A (stdBasis n a)) (dirDeriv (A (stdBasis n a)) φ) x₀ := by
          have hd := dirDeriv_dirDeriv_comp_affine x₀ A (y := 0)
            (by rw [h0]; exact hφ2_cd) (stdBasis n a) (stdBasis n a)
          simpa [φtilde, h0] using hd
        rw [hdaa]
        have hlow := (abs_le.mp (hφ2 x₀ hx₀U (A (stdBasis n a)))).1
        have hmul := mul_le_mul_of_nonneg_left (hAe_sq a) hΦ₂
        linarith)
    simpa only [φtilde, h0, hS0] using h
  have hftilde_cd : ContDiffAt ℝ 3 ftilde 0 := by
    have hdet_eq : (fun z ↦ (fderiv ℝ (∇ utilde) z).det) =ᶠ[𝓝 (0 : E)]
        fun z ↦ (hessMat (stdBasis n) utilde z).det :=
      (hutilde_5.eventually (by simp)).mono fun z hz ↦
        (hessMat_det_eq (stdBasis n) (hz.of_le (by norm_num))).symm
    have hdet_cd : ContDiffAt ℝ 3 (fun z ↦ (fderiv ℝ (∇ utilde) z).det) 0 :=
      (contDiffAt_hessMat_det (stdBasis n) (hutilde_5.of_le (by norm_num))).congr_of_eventuallyEq
        hdet_eq
    have hlog_cd : ContDiffAt ℝ 3 (fun z ↦ Real.log (fderiv ℝ (∇ utilde) z).det) 0 :=
      hdet_cd.log hdet_tilde0
    have heq : ftilde =ᶠ[𝓝 (0 : E)]
        fun z ↦ Real.log (fderiv ℝ (∇ utilde) z).det - Real.log ((coordMatrix A).det ^ 2) :=
      hpde_tilde.mono fun z hz ↦ by dsimp only; linarith
    exact (hlog_cd.sub contDiffAt_const).congr_of_eventuallyEq heq
  have hd_shift_ev : ∀ v : E,
      dirDeriv v (fun z ↦ ftilde z + Real.log ((coordMatrix A).det ^ 2)) =ᶠ[𝓝 (0 : E)]
        dirDeriv v ftilde := fun v ↦
    (hftilde_cd.eventually (by simp)).mono fun z hz ↦ by
      rw [dirDeriv_add (hz.differentiableAt (by norm_num)) (differentiableAt_const _),
        dirDeriv_const, add_zero]
  have hf2_shift : ∀ i p : Fin n,
      |dirDeriv (stdBasis n i) (dirDeriv (stdBasis n p)
        (fun z ↦ ftilde z + Real.log ((coordMatrix A).det ^ 2))) 0| ≤ F₂ := fun i p ↦ by
    rw [dirDeriv_congr_of_eventuallyEq (hd_shift_ev (stdBasis n p))]
    exact hf2_norm x₀ hx₀U i p
  have hf3_shift : ∀ i j k : Fin n,
      |dirDeriv (stdBasis n i) (dirDeriv (stdBasis n j) (dirDeriv (stdBasis n k)
        (fun z ↦ ftilde z + Real.log ((coordMatrix A).det ^ 2)))) 0| ≤
        K₀ * |dirDeriv (stdBasis n i) (dirDeriv (stdBasis n j) (dirDeriv (stdBasis n k)
          utilde)) 0| + F₃ := fun i j k ↦ by
    have hev2 :
        dirDeriv (stdBasis n j) (dirDeriv (stdBasis n k)
          (fun z ↦ ftilde z + Real.log ((coordMatrix A).det ^ 2))) =ᶠ[𝓝 (0 : E)]
          dirDeriv (stdBasis n j) (dirDeriv (stdBasis n k) ftilde) :=
      (hd_shift_ev (stdBasis n k)).eventually_nhds.mono fun z hz ↦
        dirDeriv_congr_of_eventuallyEq hz
    rw [dirDeriv_congr_of_eventuallyEq hev2]
    exact hf3_norm x₀ hx₀U i j k
  have hS_lap_lower := calabi_laplacian_lower_bound_at_id hn hutilde_5 hid hpde_tilde
    hK₀ hF₂ hF₃ hf2_shift hf3_shift
  rw [hS0] at hS_lap_lower
  have hΨ₀_le : Ψ x₀ ≤ calabiConst n lam Φ₀ Φ₁ Φ₂ K₀ F₂ F₃ :=
    calabi_combine_quadratic hn hlam hΦ₂ hK₀ hφ₀_pos.le hφ₀_le hS₀_nn hS_lap_lower hS_lap_upper
  exact (hx₀_max (subset_closure hxU)).trans hΨ₀_le

/-! ### Specialization 1: Interior Calabi `C³` Estimate on Euclidean Balls -/

private lemma dirDeriv_eq_deriv_line {v : E} {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) :
    dirDeriv v f x = deriv (fun t : ℝ ↦ f (x + t • v)) 0 := by
  have hγ : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hfd : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    simpa using hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (fderiv ℝ f x v) 0 :=
    hfd.comp_hasDerivAt 0 hγ
  rw [dirDeriv_apply, hcomp.deriv]

private lemma dirDeriv_ball_cutoff (x₀ : E) (R : ℝ) (x v : E) :
    dirDeriv v (fun y : E ↦ R ^ 2 - ‖y - x₀‖ ^ 2) x = -2 * ⟪x - x₀, v⟫_ℝ := by
  have hdiff : DifferentiableAt ℝ (fun y : E ↦ R ^ 2 - ‖y - x₀‖ ^ 2) x := by
    have hsub : DifferentiableAt ℝ (fun y : E ↦ y - x₀) x :=
      differentiableAt_id.sub (differentiableAt_const x₀)
    have hsq : DifferentiableAt ℝ (fun y : E ↦ ‖y - x₀‖ ^ 2) x := by
      simpa only [real_inner_self_eq_norm_sq] using hsub.inner ℝ hsub
    exact (differentiableAt_const (R ^ 2)).sub hsq
  rw [dirDeriv_eq_deriv_line hdiff]
  have hline : (fun t : ℝ ↦ R ^ 2 - ‖x + t • v - x₀‖ ^ 2) =
      fun t : ℝ ↦ (R ^ 2 - ‖x - x₀‖ ^ 2) - 2 * ⟪x - x₀, v⟫_ℝ * t - ‖v‖ ^ 2 * t ^ 2 := by
    funext t
    have h1 : x + t • v - x₀ = (x - x₀) + t • v := by abel
    rw [h1, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right]
    ring
  rw [hline]
  have hd : HasDerivAt
      (fun t : ℝ ↦ (R ^ 2 - ‖x - x₀‖ ^ 2) - 2 * ⟪x - x₀, v⟫_ℝ * t - ‖v‖ ^ 2 * t ^ 2)
      (-2 * ⟪x - x₀, v⟫_ℝ) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * ⟪x - x₀, v⟫_ℝ * t) (2 * ⟪x - x₀, v⟫_ℝ * 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_mul _
    have h2 : HasDerivAt (fun t : ℝ ↦ ‖v‖ ^ 2 * t ^ 2) (‖v‖ ^ 2 * (2 * 0 ^ (2 - 1))) 0 :=
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul _)
    have h3 := ((hasDerivAt_const (0 : ℝ) (R ^ 2 - ‖x - x₀‖ ^ 2)).sub h1).sub h2
    convert h3 using 1
    ring
  exact hd.deriv

private lemma dirDeriv_dirDeriv_ball_cutoff (x₀ : E) (R : ℝ) (x v : E) :
    dirDeriv v (dirDeriv v (fun y : E ↦ R ^ 2 - ‖y - x₀‖ ^ 2)) x = -2 * ‖v‖ ^ 2 := by
  have heq : dirDeriv v (fun y : E ↦ R ^ 2 - ‖y - x₀‖ ^ 2) = fun y ↦ -2 * ⟪y - x₀, v⟫_ℝ :=
    funext fun y ↦ dirDeriv_ball_cutoff x₀ R y v
  rw [heq]
  have hdiff : DifferentiableAt ℝ (fun y : E ↦ -2 * ⟪y - x₀, v⟫_ℝ) x :=
    ((differentiableAt_id.sub (differentiableAt_const x₀)).inner ℝ
      (differentiableAt_const v)).const_mul (-2)
  rw [dirDeriv_eq_deriv_line hdiff]
  have hline : (fun t : ℝ ↦ -2 * ⟪x + t • v - x₀, v⟫_ℝ) =
      fun t : ℝ ↦ -2 * ⟪x - x₀, v⟫_ℝ + (-2 * ‖v‖ ^ 2) * t := by
    funext t
    have h1 : x + t • v - x₀ = (x - x₀) + t • v := by abel
    rw [h1, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  rw [hline]
  have hd : HasDerivAt (fun t : ℝ ↦ -2 * ⟪x - x₀, v⟫_ℝ + (-2 * ‖v‖ ^ 2) * t)
      (-2 * ‖v‖ ^ 2) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (-2 * ‖v‖ ^ 2)).const_add (-2 * ⟪x - x₀, v⟫_ℝ)
    simpa only [id_eq, mul_one] using h1
  exact hd.deriv

/-- **Interior Calabi `C³` estimate on Euclidean balls for `log det (D² u) = f`.**
On `ball x₀ (R / 2)`, both `calabiS u x` and `‖iteratedFDeriv ℝ 3 u x‖` are bounded explicitly
in terms of `(n, R, lam, Lam, M_f2, M_f3)`. -/
theorem calabi_ball_bound_of_mongeAmpere (hn : 1 ≤ n)
    {W : Set E} (hW : IsOpen W) {x₀ : E} {R : ℝ} (hR : 0 < R)
    (hball_sub : closedBall x₀ R ⊆ W)
    {u f : E → ℝ} (hu : ContDiffOn ℝ 5 u W) (hf : ContDiffOn ℝ 3 f W)
    (hpd : ∀ x ∈ W, ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ)
    (hpde : ∀ x ∈ ball x₀ R, Real.log (fderiv ℝ (∇ u) x).det = f x)
    {lam Lam M_f2 M_f3 : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hMf2 : 0 ≤ M_f2) (hMf3 : 0 ≤ M_f3)
    (hHess : ∀ x ∈ ball x₀ R, ∀ v : E,
      lam * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ ∧ ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ ≤ Lam * ‖v‖ ^ 2)
    (hbd_f2 : ∀ x ∈ ball x₀ R, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M_f2)
    (hbd_f3 : ∀ x ∈ ball x₀ R, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M_f3) :
    let C_cal := calabiConst n lam (R ^ 2) (2 * R) 2 0
      (lam⁻¹ * M_f2) (lam⁻¹ * Real.sqrt lam⁻¹ * M_f3)
    ∀ x ∈ ball x₀ (R / 2),
      calabiS u x ≤ (16 / (9 * R ^ 4)) * C_cal ∧
      ‖iteratedFDeriv ℝ 3 u x‖ ≤
        Lam * Real.sqrt Lam * Real.sqrt ((16 / (9 * R ^ 4)) * C_cal) := by
  intro C_cal x hx_half
  have hcl_eq : closure (ball x₀ R) = closedBall x₀ R := closure_ball x₀ hR.ne'
  have hU_cl : closure (ball x₀ R) ⊆ W := hcl_eq ▸ hball_sub
  let φ : E → ℝ := fun y ↦ R ^ 2 - ‖y - x₀‖ ^ 2
  have hφ_cd : ContDiffOn ℝ 2 φ W := by
    have hsub : ContDiff ℝ 2 (fun y : E ↦ y - x₀) := contDiff_id.sub contDiff_const
    have hnorm : ContDiff ℝ 2 (fun y : E ↦ ‖y - x₀‖ ^ 2) := by
      simpa only [real_inner_self_eq_norm_sq] using hsub.inner ℝ hsub
    exact (contDiff_const.sub hnorm).contDiffOn
  have hSym : ∀ y ∈ W, (fderiv ℝ (∇ u) y).toLinearMap.IsSymmetric := fun y hy ↦
    isSymmetric_hessian ((hu.contDiffAt (hW.mem_nhds hy)).of_le (by norm_num))
  have hcut := calabi_third_order_cutoff_bound hn hW isOpen_ball isBounded_ball hU_cl hu hφ_cd hpd
    hpde (Φ₀ := R ^ 2) (Φ₁ := 2 * R) (Φ₂ := 2) (K₀ := 0)
    (F₂ := lam⁻¹ * M_f2) (F₃ := lam⁻¹ * Real.sqrt lam⁻¹ * M_f3)
    hlam (sq_nonneg R) (by positivity) (by norm_num) le_rfl (by positivity) (by positivity)
    (fun y hy v ↦ (hHess y hy v).1)
    (fun y hy ↦ by
      have hlt : ‖y - x₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hsq : ‖y - x₀‖ ^ 2 < R ^ 2 := by nlinarith [norm_nonneg (y - x₀)]
      dsimp only [φ]; linarith)
    (fun y hy ↦ by
      have hfr : frontier (ball x₀ R) ⊆ sphere x₀ R := frontier_ball_subset_sphere
      have hEq : ‖y - x₀‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hfr hy
      simp [φ, hEq])
    (fun y _ ↦ by dsimp only [φ]; nlinarith [sq_nonneg ‖y - x₀‖])
    (fun y hy v ↦ by
      rw [dirDeriv_ball_cutoff, abs_mul, abs_neg, abs_of_nonneg zero_le_two]
      have hlt : ‖y - x₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hcs : |⟪y - x₀, v⟫_ℝ| ≤ ‖y - x₀‖ * ‖v‖ := abs_real_inner_le_norm _ _
      nlinarith [norm_nonneg v])
    (fun y _ v ↦ by
      rw [dirDeriv_dirDeriv_ball_cutoff, abs_mul, abs_neg, abs_of_nonneg zero_le_two,
        abs_of_nonneg (sq_nonneg ‖v‖)])
    (fun y hy i p ↦ by
      let A := posDefInvSqrt (fderiv ℝ (∇ u) y)
      have hyW : y ∈ W := hU_cl (subset_closure hy)
      have h0 : y + A 0 = y := by simp
      have hf2_y : ContDiffAt ℝ 2 f (y + A 0) := by
        rw [h0]; exact (hf.contDiffAt (hW.mem_nhds hyW)).of_le (by norm_num)
      rw [dirDeriv_dirDeriv_comp_affine y A hf2_y, h0]
      have hle := abs_dirDeriv_dirDeriv_le (by rwa [h0] at hf2_y)
        (v := A (stdBasis n i)) (w := A (stdBasis n p))
      have hAi : ‖A (stdBasis n i)‖ ≤ Real.sqrt lam⁻¹ := by
        have h := norm_posDefInvSqrt_le (hSym y hyW) (hpd y hyW) hlam (fun v ↦ (hHess y hy v).1)
          (stdBasis n i)
        simpa [A, (stdBasis n).orthonormal.1 i] using h
      have hAp : ‖A (stdBasis n p)‖ ≤ Real.sqrt lam⁻¹ := by
        have h := norm_posDefInvSqrt_le (hSym y hyW) (hpd y hyW) hlam (fun v ↦ (hHess y hy v).1)
          (stdBasis n p)
        simpa [A, (stdBasis n).orthonormal.1 p] using h
      have hprod : ‖A (stdBasis n i)‖ * ‖A (stdBasis n p)‖ ≤ lam⁻¹ := by
        calc ‖A (stdBasis n i)‖ * ‖A (stdBasis n p)‖
            ≤ Real.sqrt lam⁻¹ * Real.sqrt lam⁻¹ :=
              mul_le_mul hAi hAp (norm_nonneg _) (Real.sqrt_nonneg _)
          _ = lam⁻¹ := Real.mul_self_sqrt (inv_pos.mpr hlam).le
      calc |dirDeriv (A (stdBasis n i)) (dirDeriv (A (stdBasis n p)) f) y|
          ≤ ‖iteratedFDeriv ℝ 2 f y‖ * (‖A (stdBasis n i)‖ * ‖A (stdBasis n p)‖) := by linarith
        _ ≤ M_f2 * lam⁻¹ := mul_le_mul (hbd_f2 y hy) hprod (by positivity) hMf2
        _ = lam⁻¹ * M_f2 := mul_comm _ _)
    (fun y hy i j k ↦ by
      let A := posDefInvSqrt (fderiv ℝ (∇ u) y)
      have hyW : y ∈ W := hU_cl (subset_closure hy)
      have h0 : y + A 0 = y := by simp
      have hf3_y : ContDiffAt ℝ 3 f (y + A 0) := by
        rw [h0]; exact hf.contDiffAt (hW.mem_nhds hyW)
      rw [dirDeriv_three_comp_affine y A hf3_y, h0, zero_mul, zero_add]
      have hle := abs_dirDeriv_three_le (by rwa [h0] at hf3_y)
        (v₁ := A (stdBasis n i)) (v₂ := A (stdBasis n j)) (v₃ := A (stdBasis n k))
      have hAn : ∀ s : Fin n, ‖A (stdBasis n s)‖ ≤ Real.sqrt lam⁻¹ := fun s ↦ by
        have h := norm_posDefInvSqrt_le (hSym y hyW) (hpd y hyW) hlam (fun v ↦ (hHess y hy v).1)
          (stdBasis n s)
        simpa [A, (stdBasis n).orthonormal.1 s] using h
      have hprod : ‖A (stdBasis n i)‖ * ‖A (stdBasis n j)‖ * ‖A (stdBasis n k)‖ ≤
          lam⁻¹ * Real.sqrt lam⁻¹ := by
        have h12 : ‖A (stdBasis n i)‖ * ‖A (stdBasis n j)‖ ≤ lam⁻¹ := by
          calc ‖A (stdBasis n i)‖ * ‖A (stdBasis n j)‖
              ≤ Real.sqrt lam⁻¹ * Real.sqrt lam⁻¹ :=
                mul_le_mul (hAn i) (hAn j) (norm_nonneg _) (Real.sqrt_nonneg _)
            _ = lam⁻¹ := Real.mul_self_sqrt (inv_pos.mpr hlam).le
        exact mul_le_mul h12 (hAn k) (norm_nonneg _) (inv_pos.mpr hlam).le
      calc |dirDeriv (A (stdBasis n i)) (dirDeriv (A (stdBasis n j))
              (dirDeriv (A (stdBasis n k)) f)) y|
          ≤ ‖iteratedFDeriv ℝ 3 f y‖ *
              (‖A (stdBasis n i)‖ * ‖A (stdBasis n j)‖ * ‖A (stdBasis n k)‖) := by linarith
        _ ≤ M_f3 * (lam⁻¹ * Real.sqrt lam⁻¹) :=
            mul_le_mul (hbd_f3 y hy) hprod (by positivity) hMf3
        _ = lam⁻¹ * Real.sqrt lam⁻¹ * M_f3 := mul_comm _ _)
  have hx_ball : x ∈ ball x₀ R := by
    have hlt : ‖x - x₀‖ < R / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx_half
    have : ‖x - x₀‖ < R := by linarith
    simpa [Metric.mem_ball, dist_eq_norm] using this
  have hφ_ge : (3 / 4) * R ^ 2 ≤ φ x := by
    have hlt : ‖x - x₀‖ < R / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx_half
    have hsq : ‖x - x₀‖ ^ 2 ≤ (R / 2) ^ 2 := by nlinarith [norm_nonneg (x - x₀)]
    dsimp only [φ]; linarith [show (R / 2) ^ 2 = (1 / 4) * R ^ 2 by ring]
  have hφ_sq_ge : (9 / 16) * R ^ 4 ≤ (φ x) ^ 2 := by
    have h := mul_le_mul hφ_ge hφ_ge (by positivity) (by linarith [sq_nonneg R])
    linarith [show ((3 / 4) * R ^ 2) * ((3 / 4) * R ^ 2) = (9 / 16) * R ^ 4 by ring,
      show φ x * φ x = (φ x) ^ 2 by ring]
  have hxW : x ∈ W := hU_cl (subset_closure hx_ball)
  have hS_nn : 0 ≤ calabiS u x :=
    calabiS_nonneg ((hu.contDiffAt (hW.mem_nhds hxW)).of_le (by norm_num))
      (hSym x hxW) (hpd x hxW)
  have hS_le : calabiS u x ≤ (16 / (9 * R ^ 4)) * C_cal := by
    have h1 := hcut x hx_ball
    have h2 : (9 / 16) * R ^ 4 * calabiS u x ≤ C_cal :=
      (mul_le_mul_of_nonneg_right hφ_sq_ge hS_nn).trans h1
    have hpos : 0 < (9 / 16) * R ^ 4 := by positivity
    have hmul := mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hpos).le
    rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hmul
    have hrhs : ((9 / 16) * R ^ 4)⁻¹ * C_cal = (16 / (9 * R ^ 4)) * C_cal := by
      field_simp [hR.ne']
    linarith
  refine ⟨hS_le, ?_⟩
  have hLam_nn : 0 ≤ Lam := hlam.le.trans hLam
  have h3 := norm_iteratedFDeriv_three_le_of_calabiS
    ((hu.contDiffAt (hW.mem_nhds hxW)).of_le (by norm_num)) (hSym x hxW) (hpd x hxW)
    hLam_nn (fun v ↦ (hHess x hx_ball v).2)
  exact h3.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hS_le)
    (mul_nonneg hLam_nn (Real.sqrt_nonneg _)))

/-! ### Specialization 2: Sublevel Sets of Cheng–Yau Potentials -/

private lemma dirDeriv_div {v : E} {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hne : g x ≠ 0) :
    dirDeriv v (fun y ↦ f y / g y) x =
      (dirDeriv v f x * g x - f x * dirDeriv v g x) / (g x) ^ 2 := by
  have heq : (fun y ↦ f y / g y) = fun y ↦ f y * (g y)⁻¹ := funext fun _ ↦ div_eq_mul_inv _ _
  rw [heq, dirDeriv_mul hf (hg.fun_inv hne), dirDeriv_inv hg hne]
  field_simp [hne]
  ring

private lemma dirDeriv_log_neg {v : E → ℝ} {x : E} (hv : DifferentiableAt ℝ v x)
    (hneg : v x < 0) (w : E) :
    dirDeriv w (fun y ↦ Real.log (-v y)) x = dirDeriv w v x / v x := by
  have hpos : -v x ≠ 0 := by linarith
  rw [dirDeriv_log hv.fun_neg hpos, dirDeriv_neg]
  field_simp [hneg.ne]

private lemma dirDeriv_dirDeriv_log_neg {v : E → ℝ} {x : E} (hv : ContDiffAt ℝ 2 v x)
    (hneg : v x < 0) (w₁ w₂ : E) :
    dirDeriv w₁ (dirDeriv w₂ (fun y ↦ Real.log (-v y))) x =
      dirDeriv w₁ (dirDeriv w₂ v) x / v x -
        dirDeriv w₁ v x * dirDeriv w₂ v x / (v x) ^ 2 := by
  have hev : dirDeriv w₂ (fun y ↦ Real.log (-v y)) =ᶠ[𝓝 x] fun y ↦ dirDeriv w₂ v y / v y := by
    have hlt : ∀ᶠ y in 𝓝 x, v y < 0 := hv.continuousAt.eventually (Iio_mem_nhds hneg)
    filter_upwards [hv.eventually (by simp), hlt] with y hvy hny
    exact dirDeriv_log_neg (hvy.differentiableAt (by norm_num)) hny w₂
  rw [dirDeriv_congr_of_eventuallyEq hev]
  have hd_v : DifferentiableAt ℝ v x := hv.differentiableAt (by norm_num)
  have hd_dv : DifferentiableAt ℝ (dirDeriv w₂ v) x :=
    (contDiffAt_dirDeriv (r := 1) (hv.of_le (by norm_num))).differentiableAt one_ne_zero
  rw [dirDeriv_div hd_dv hd_v hneg.ne]
  field_simp [hneg.ne]

private lemma dirDeriv_three_log_neg {v : E → ℝ} {x : E} (hv : ContDiffAt ℝ 3 v x)
    (hneg : v x < 0) (w₁ w₂ w₃ : E) :
    dirDeriv w₁ (dirDeriv w₂ (dirDeriv w₃ (fun y ↦ Real.log (-v y)))) x =
      dirDeriv w₁ (dirDeriv w₂ (dirDeriv w₃ v)) x / v x -
        (dirDeriv w₁ (dirDeriv w₂ v) x * dirDeriv w₃ v x +
         dirDeriv w₁ (dirDeriv w₃ v) x * dirDeriv w₂ v x +
         dirDeriv w₂ (dirDeriv w₃ v) x * dirDeriv w₁ v x) / (v x) ^ 2 +
        2 * dirDeriv w₁ v x * dirDeriv w₂ v x * dirDeriv w₃ v x / (v x) ^ 3 := by
  have hev : dirDeriv w₂ (dirDeriv w₃ (fun y ↦ Real.log (-v y))) =ᶠ[𝓝 x]
      fun y ↦ dirDeriv w₂ (dirDeriv w₃ v) y / v y -
        dirDeriv w₂ v y * dirDeriv w₃ v y / (v y) ^ 2 := by
    have hlt : ∀ᶠ y in 𝓝 x, v y < 0 := hv.continuousAt.eventually (Iio_mem_nhds hneg)
    filter_upwards [hv.eventually (by simp), hlt] with y hvy hny
    exact dirDeriv_dirDeriv_log_neg (hvy.of_le (by norm_num)) hny w₂ w₃
  rw [dirDeriv_congr_of_eventuallyEq hev]
  have hd_v : DifferentiableAt ℝ v x := hv.differentiableAt (by norm_num)
  have hd_v2 : DifferentiableAt ℝ (dirDeriv w₂ v) x :=
    (contDiffAt_dirDeriv (r := 1) (hv.of_le (by norm_num))).differentiableAt one_ne_zero
  have hd_v3 : DifferentiableAt ℝ (dirDeriv w₃ v) x :=
    (contDiffAt_dirDeriv (r := 1) (hv.of_le (by norm_num))).differentiableAt one_ne_zero
  have hd_v23 : DifferentiableAt ℝ (dirDeriv w₂ (dirDeriv w₃ v)) x :=
    (contDiffAt_dirDeriv (r := 1) (contDiffAt_dirDeriv (r := 2)
      (hv.of_le (by norm_num)))).differentiableAt one_ne_zero
  have hv2_ne : (v x) ^ 2 ≠ 0 := pow_ne_zero 2 hneg.ne
  have hd_vsq : DifferentiableAt ℝ (fun y ↦ (v y) ^ 2) x := hd_v.pow 2
  have hd_t1 : DifferentiableAt ℝ (fun y ↦ dirDeriv w₂ (dirDeriv w₃ v) y / v y) x := by
    simpa only [div_eq_mul_inv] using hd_v23.fun_mul (hd_v.fun_inv hneg.ne)
  have hd_t2 : DifferentiableAt ℝ (fun y ↦ dirDeriv w₂ v y * dirDeriv w₃ v y / (v y) ^ 2) x := by
    simpa only [div_eq_mul_inv] using (hd_v2.fun_mul hd_v3).fun_mul (hd_vsq.fun_inv hv2_ne)
  rw [dirDeriv_sub hd_t1 hd_t2,
    dirDeriv_div hd_v23 hd_v hneg.ne,
    dirDeriv_div (hd_v2.fun_mul hd_v3) hd_vsq hv2_ne,
    dirDeriv_mul hd_v2 hd_v3, dirDeriv_sq hd_v]
  field_simp [hneg.ne]
  ring

/-- **Interior Calabi `C³` estimate on sublevel sets of a Cheng–Yau potential.**
For `IsChengYauPotential Ω u` on a bounded open set `Ω` (`1 ≤ n`) with `C⁰`, `C¹`, and two-sided
`C²` bounds on `U = {x ∈ Ω | u x < -c₀}` (`c₀ > 0`), we obtain explicit bounds on both
`(-u x - c₀)² * calabiS u x` and `(-u x - c₀) * ‖iteratedFDeriv ℝ 3 u x‖`. -/
theorem calabi_sublevel_bound_of_isChengYauPotential (hn : 1 ≤ n)
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {u : E → ℝ} (hu : IsChengYauPotential Ω u)
    {c₀ lam Lam M₀ M₁ : ℝ}
    (hc₀ : 0 < c₀) (hlam : 0 < lam) (hLam : lam ≤ Lam) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hbd₀ : ∀ x ∈ Ω, u x < -c₀ → -u x - c₀ ≤ M₀)
    (hbd₁ : ∀ x ∈ Ω, u x < -c₀ → ‖∇ u x‖ ≤ M₁)
    (hHess : ∀ x ∈ Ω, u x < -c₀ → ∀ v : E,
      lam * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ ∧ ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ ≤ Lam * ‖v‖ ^ 2) :
    ∀ x ∈ Ω, u x < -c₀ →
      (-u x - c₀) ^ 2 * calabiS u x ≤ chengYauCalabiConst n c₀ lam Lam M₀ M₁ ∧
      (-u x - c₀) * ‖iteratedFDeriv ℝ 3 u x‖ ≤
        Lam * Real.sqrt Lam * Real.sqrt (chengYauCalabiConst n c₀ lam Lam M₀ M₁) := by
  let U : Set E := {x ∈ Ω | u x < -c₀}
  have hU : IsOpen U := hu.contDiffOn.continuousOn.isOpen_inter_preimage hΩ isOpen_Iio
  have hU_bdd : Bornology.IsBounded U := hΩ_bdd.subset fun _ hx ↦ hx.1
  have hcl_le : ∀ x ∈ closure U, u x ≤ -c₀ := fun x hx ↦ by
    have hsub : U ⊆ closure Ω ∩ u ⁻¹' Iic (-c₀) := fun y hy ↦ ⟨subset_closure hy.1, hy.2.le⟩
    have hmem : x ∈ closure (closure Ω ∩ u ⁻¹' Iic (-c₀)) := closure_mono hsub hx
    have hclosed : IsClosed (closure Ω ∩ u ⁻¹' Iic (-c₀)) := by
      have h1 := hu.continuousOn.preimage_isClosed_of_isClosed isClosed_closure
        (isClosed_Iic (a := -c₀))
      simpa [Set.inter_comm] using h1
    exact (hclosed.closure_eq ▸ hmem).2
  have hU_cl : closure U ⊆ Ω := fun x hx ↦ by
    by_contra hxΩ
    have hsub : U ⊆ Ω := fun _ hy ↦ hy.1
    have hfr : x ∈ frontier Ω := ⟨closure_mono hsub hx, by rwa [hΩ.interior_eq]⟩
    linarith [hu.zero_on_frontier x hfr, hcl_le x hx]
  have hu_fr : ∀ x ∈ frontier U, u x = -c₀ := fun x hx ↦ by
    have hle := hcl_le x hx.1
    have hxΩ : x ∈ Ω := hU_cl hx.1
    have hnot : x ∉ U := by simpa [hU.interior_eq] using hx.2
    have hge : -c₀ ≤ u x := by
      by_contra hlt; push Not at hlt; exact hnot ⟨hxΩ, hlt⟩
    linarith
  have hu5 : ContDiffOn ℝ 5 u Ω := hu.contDiffOn.of_le (by simp)
  have hSym : ∀ x ∈ Ω, (fderiv ℝ (∇ u) x).toLinearMap.IsSymmetric := fun x hx ↦
    isSymmetric_hessian ((hu5.contDiffAt (hΩ.mem_nhds hx)).of_le (by norm_num))
  let φ : E → ℝ := fun x ↦ -u x - c₀
  let f : E → ℝ := fun x ↦ -((n : ℝ) + 2) * Real.log (-u x)
  have hφ_cd : ContDiffOn ℝ 2 φ Ω := ((hu5.of_le (by norm_num)).neg).sub contDiffOn_const
  have hpde : ∀ x ∈ U, Real.log (fderiv ℝ (∇ u) x).det = f x := fun x hx ↦ by
    have hneg : 0 < -u x := by linarith [hu.neg_on x hx.1]
    have hdet_pos : 0 < (fderiv ℝ (∇ u) x).det := by
      rw [det_toLinearMap_eq_coordMatrix_det]
      exact ((coordMatrix_posDef_iff _).mpr ⟨hSym x hx.1, hu.posDef_hessian x hx.1⟩).det_pos
    have hlog := congrArg Real.log (hu.pde x hx.1)
    rw [Real.log_mul (pow_pos hneg (n + 2)).ne' hdet_pos.ne', Real.log_pow, Real.log_one] at hlog
    dsimp only [f]
    push_cast at hlog
    linarith
  set K₀ := ((n : ℝ) + 2) / c₀
  set F₂ := ((n : ℝ) + 2) * (c₀⁻¹ + M₁ ^ 2 / (lam * c₀ ^ 2))
  set F₃ := ((n : ℝ) + 2) * (3 * M₁ / (Real.sqrt lam * c₀ ^ 2) +
    2 * M₁ ^ 3 / (lam * Real.sqrt lam * c₀ ^ 3))
  have hLam_nn : 0 ≤ Lam := hlam.le.trans hLam
  have hcut := calabi_third_order_cutoff_bound hn hΩ hU hU_bdd hU_cl hu5 hφ_cd hu.posDef_hessian
    hpde (Φ₀ := M₀) (Φ₁ := M₁) (Φ₂ := Lam) (K₀ := K₀) (F₂ := F₂) (F₃ := F₃)
    hlam hM₀ hM₁ hLam_nn (by positivity) (by positivity) (by positivity)
    (fun y hy v ↦ (hHess y hy.1 hy.2 v).1)
    (fun y hy ↦ by dsimp only [φ]; linarith [hy.2])
    (fun y hy ↦ by dsimp only [φ]; linarith [hu_fr y hy])
    (fun y hy ↦ hbd₀ y hy.1 hy.2)
    (fun y hy v ↦ by
      have hy2 : ContDiffAt ℝ 2 u y := (hu5.contDiffAt (hΩ.mem_nhds hy.1)).of_le (by norm_num)
      have hd : dirDeriv v φ y = -dirDeriv v u y := by
        dsimp only [φ]
        rw [dirDeriv_sub (hy2.differentiableAt (by norm_num)).fun_neg (differentiableAt_const _),
          dirDeriv_neg, dirDeriv_const, sub_zero]
      rw [hd, abs_neg, dirDeriv_eq_inner_gradient]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hbd₁ y hy.1 hy.2) (norm_nonneg v)))
    (fun y hy v ↦ by
      have hy2 : ContDiffAt ℝ 2 u y := (hu5.contDiffAt (hΩ.mem_nhds hy.1)).of_le (by norm_num)
      have hev : dirDeriv v φ =ᶠ[𝓝 y] fun z ↦ -dirDeriv v u z := by
        filter_upwards [hy2.eventually (by simp)] with z hz
        dsimp only [φ]
        rw [dirDeriv_sub (hz.differentiableAt (by norm_num)).fun_neg (differentiableAt_const _),
          dirDeriv_neg, dirDeriv_const, sub_zero]
      rw [dirDeriv_congr_of_eventuallyEq hev, dirDeriv_neg, abs_neg,
        dirDeriv_dirDeriv_eq_inner_hessian hy2]
      have hnn : 0 ≤ ⟪fderiv ℝ (∇ u) y v, v⟫_ℝ :=
        (mul_nonneg hlam.le (sq_nonneg ‖v‖)).trans (hHess y hy.1 hy.2 v).1
      rw [abs_of_nonneg hnn]
      exact (hHess y hy.1 hy.2 v).2)
    (fun y hy i p ↦ by
      let A := posDefInvSqrt (fderiv ℝ (∇ u) y)
      let v : E → ℝ := fun z ↦ u (y + A z)
      have h0 : y + A 0 = y := by simp
      have huy3 : ContDiffAt ℝ 3 u y := (hu5.contDiffAt (hΩ.mem_nhds hy.1)).of_le (by norm_num)
      have hv3 : ContDiffAt ℝ 3 v 0 :=
        (by rw [h0]; exact huy3 : ContDiffAt ℝ 3 u (y + A 0)).comp 0
          (contDiffAt_const.add A.contDiff.contDiffAt)
      have hv_lt : v 0 < -c₀ := by simpa [v, h0] using hy.2
      have hv_neg : v 0 < 0 := by linarith
      have hv_abs_ge : c₀ ≤ |v 0| := by rw [abs_of_neg hv_neg]; linarith
      have hid : hessMat (stdBasis n) v 0 = 1 :=
        hessMat_comp_posDefInvSqrt (huy3.of_le (by norm_num)) (hSym y hy.1)
          (hu.posDef_hessian y hy.1)
      have hv1_le : ∀ s : Fin n, |dirDeriv (stdBasis n s) v 0| ≤ M₁ * Real.sqrt lam⁻¹ :=
        fun s ↦ by
          have hcomp := dirDeriv_comp_affine y A (y := 0)
            (by rw [h0]; exact huy3.differentiableAt (by norm_num)) (stdBasis n s)
          have hd : dirDeriv (stdBasis n s) v 0 = dirDeriv (A (stdBasis n s)) u y := by
            simpa [v, h0] using hcomp
          rw [hd, dirDeriv_eq_inner_gradient]
          have hAs : ‖A (stdBasis n s)‖ ≤ Real.sqrt lam⁻¹ := by
            have h := norm_posDefInvSqrt_le (hSym y hy.1) (hu.posDef_hessian y hy.1) hlam
              (fun w ↦ (hHess y hy.1 hy.2 w).1) (stdBasis n s)
            simpa [A, (stdBasis n).orthonormal.1 s] using h
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hbd₁ y hy.1 hy.2) hAs (norm_nonneg _) hM₁)
      have hv2_le : |dirDeriv (stdBasis n i) (dirDeriv (stdBasis n p) v) 0| ≤ 1 := by
        have h := congrFun (congrFun hid i) p
        rw [hessMat_apply, Matrix.one_apply] at h
        rw [h]; split_ifs <;> norm_num
      have hft_eq : (fun z ↦ f (y + A z)) = fun z ↦ -((n : ℝ) + 2) * Real.log (-v z) := rfl
      rw [hft_eq]
      have hcd_log : ContDiffAt ℝ 2 (fun z ↦ Real.log (-v z)) 0 :=
        (hv3.of_le (by norm_num)).neg.log (by linarith)
      have hev1 : dirDeriv (stdBasis n p) (fun z ↦ -((n : ℝ) + 2) * Real.log (-v z)) =ᶠ[𝓝 0]
          fun z ↦ -((n : ℝ) + 2) * dirDeriv (stdBasis n p) (fun w ↦ Real.log (-v w)) z :=
        (hcd_log.eventually (by simp)).mono fun z hz ↦
          dirDeriv_const_mul _ (hz.differentiableAt (by norm_num))
      have hd_log1 : DifferentiableAt ℝ (dirDeriv (stdBasis n p) (fun w ↦ Real.log (-v w))) 0 :=
        (contDiffAt_dirDeriv (r := 1) (hcd_log.of_le (by norm_num))).differentiableAt one_ne_zero
      rw [dirDeriv_congr_of_eventuallyEq hev1, dirDeriv_const_mul _ hd_log1,
        dirDeriv_dirDeriv_log_neg (hv3.of_le (by norm_num)) hv_neg, abs_mul, abs_neg,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have ht1 : |dirDeriv (stdBasis n i) (dirDeriv (stdBasis n p) v) 0 / v 0| ≤ c₀⁻¹ := by
        rw [abs_div]
        calc |dirDeriv (stdBasis n i) (dirDeriv (stdBasis n p) v) 0| / |v 0|
            ≤ 1 / c₀ := div_le_div₀ zero_le_one hv2_le hc₀ hv_abs_ge
          _ = c₀⁻¹ := one_div c₀
      have ht2 : |dirDeriv (stdBasis n i) v 0 * dirDeriv (stdBasis n p) v 0 / (v 0) ^ 2| ≤
          M₁ ^ 2 / (lam * c₀ ^ 2) := by
        rw [abs_div, abs_mul, abs_pow]
        have hnum : |dirDeriv (stdBasis n i) v 0| * |dirDeriv (stdBasis n p) v 0| ≤
            M₁ ^ 2 * lam⁻¹ := by
          calc |dirDeriv (stdBasis n i) v 0| * |dirDeriv (stdBasis n p) v 0|
              ≤ (M₁ * Real.sqrt lam⁻¹) * (M₁ * Real.sqrt lam⁻¹) :=
                mul_le_mul (hv1_le i) (hv1_le p) (abs_nonneg _) (by positivity)
            _ = M₁ ^ 2 * (Real.sqrt lam⁻¹ * Real.sqrt lam⁻¹) := by ring
            _ = M₁ ^ 2 * lam⁻¹ := by rw [Real.mul_self_sqrt (inv_pos.mpr hlam).le]
        have hden : c₀ ^ 2 ≤ |v 0| ^ 2 := by nlinarith
        calc |dirDeriv (stdBasis n i) v 0| * |dirDeriv (stdBasis n p) v 0| / |v 0| ^ 2
            ≤ (M₁ ^ 2 * lam⁻¹) / c₀ ^ 2 := div_le_div₀ (by positivity) hnum (sq_pos_of_pos hc₀) hden
          _ = M₁ ^ 2 / (lam * c₀ ^ 2) := by field_simp [hlam.ne', hc₀.ne']
      exact (abs_sub _ _).trans (add_le_add ht1 ht2))
    (fun y hy i j k ↦ by
      let A := posDefInvSqrt (fderiv ℝ (∇ u) y)
      let v : E → ℝ := fun z ↦ u (y + A z)
      have h0 : y + A 0 = y := by simp
      have huy3 : ContDiffAt ℝ 3 u y := (hu5.contDiffAt (hΩ.mem_nhds hy.1)).of_le (by norm_num)
      have hv3 : ContDiffAt ℝ 3 v 0 :=
        (by rw [h0]; exact huy3 : ContDiffAt ℝ 3 u (y + A 0)).comp 0
          (contDiffAt_const.add A.contDiff.contDiffAt)
      have hv_lt : v 0 < -c₀ := by simpa [v, h0] using hy.2
      have hv_neg : v 0 < 0 := by linarith
      have hv_abs_ge : c₀ ≤ |v 0| := by rw [abs_of_neg hv_neg]; linarith
      have hid : hessMat (stdBasis n) v 0 = 1 :=
        hessMat_comp_posDefInvSqrt (huy3.of_le (by norm_num)) (hSym y hy.1)
          (hu.posDef_hessian y hy.1)
      have hv1_le : ∀ s : Fin n, |dirDeriv (stdBasis n s) v 0| ≤ M₁ * Real.sqrt lam⁻¹ :=
        fun s ↦ by
          have hcomp := dirDeriv_comp_affine y A (y := 0)
            (by rw [h0]; exact huy3.differentiableAt (by norm_num)) (stdBasis n s)
          have hd : dirDeriv (stdBasis n s) v 0 = dirDeriv (A (stdBasis n s)) u y := by
            simpa [v, h0] using hcomp
          rw [hd, dirDeriv_eq_inner_gradient]
          have hAs : ‖A (stdBasis n s)‖ ≤ Real.sqrt lam⁻¹ := by
            have h := norm_posDefInvSqrt_le (hSym y hy.1) (hu.posDef_hessian y hy.1) hlam
              (fun w ↦ (hHess y hy.1 hy.2 w).1) (stdBasis n s)
            simpa [A, (stdBasis n).orthonormal.1 s] using h
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hbd₁ y hy.1 hy.2) hAs (norm_nonneg _) hM₁)
      have hv2_le : ∀ s t : Fin n, |dirDeriv (stdBasis n s) (dirDeriv (stdBasis n t) v) 0| ≤ 1 :=
        fun s t ↦ by
          have h := congrFun (congrFun hid s) t
          rw [hessMat_apply, Matrix.one_apply] at h
          rw [h]; split_ifs <;> norm_num
      have hcd_log : ContDiffAt ℝ 3 (fun z ↦ Real.log (-v z)) 0 := hv3.neg.log (by linarith)
      have hev1 : dirDeriv (stdBasis n k) (fun z ↦ -((n : ℝ) + 2) * Real.log (-v z)) =ᶠ[𝓝 0]
          fun z ↦ -((n : ℝ) + 2) * dirDeriv (stdBasis n k) (fun w ↦ Real.log (-v w)) z :=
        (hcd_log.eventually (by simp)).mono fun z hz ↦
          dirDeriv_const_mul _ (hz.differentiableAt (by norm_num))
      have hev2 : dirDeriv (stdBasis n j)
            (dirDeriv (stdBasis n k) (fun z ↦ -((n : ℝ) + 2) * Real.log (-v z))) =ᶠ[𝓝 0]
          fun z ↦ -((n : ℝ) + 2) *
            dirDeriv (stdBasis n j) (dirDeriv (stdBasis n k) (fun w ↦ Real.log (-v w))) z := by
        filter_upwards [hev1.eventually_nhds,
          (contDiffAt_dirDeriv (r := 2) (hcd_log.of_le (by norm_num))).eventually (by simp)]
          with z hze hdz
        rw [dirDeriv_congr_of_eventuallyEq hze]
        exact dirDeriv_const_mul _ (hdz.differentiableAt (by norm_num))
      have hft_eq : (fun z ↦ f (y + A z)) = fun z ↦ -((n : ℝ) + 2) * Real.log (-v z) := rfl
      have hd_log2 : DifferentiableAt ℝ
          (dirDeriv (stdBasis n j) (dirDeriv (stdBasis n k) (fun w ↦ Real.log (-v w)))) 0 :=
        (contDiffAt_dirDeriv (r := 1) (contDiffAt_dirDeriv (r := 2)
          (hcd_log.of_le (by norm_num)))).differentiableAt one_ne_zero
      rw [hft_eq, dirDeriv_congr_of_eventuallyEq hev2, dirDeriv_const_mul _ hd_log2,
        dirDeriv_three_log_neg hv3 hv_neg, abs_mul, abs_neg,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)]
      set v3 := dirDeriv (stdBasis n i) (dirDeriv (stdBasis n j) (dirDeriv (stdBasis n k) v)) 0
      have ht1 : |v3 / v 0| ≤ |v3| / c₀ := by
        rw [abs_div]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hc₀ hv_abs_ge
      have hprod2 : ∀ s t r : Fin n,
          |dirDeriv (stdBasis n s) (dirDeriv (stdBasis n t) v) 0 * dirDeriv (stdBasis n r) v 0| ≤
            M₁ * Real.sqrt lam⁻¹ := fun s t r ↦ by
        rw [abs_mul]
        calc |dirDeriv (stdBasis n s) (dirDeriv (stdBasis n t) v) 0| *
              |dirDeriv (stdBasis n r) v 0|
            ≤ 1 * (M₁ * Real.sqrt lam⁻¹) :=
              mul_le_mul (hv2_le s t) (hv1_le r) (abs_nonneg _) zero_le_one
          _ = M₁ * Real.sqrt lam⁻¹ := one_mul _
      have ht2 :
          |(dirDeriv (stdBasis n i) (dirDeriv (stdBasis n j) v) 0 * dirDeriv (stdBasis n k) v 0 +
            dirDeriv (stdBasis n i) (dirDeriv (stdBasis n k) v) 0 * dirDeriv (stdBasis n j) v 0 +
            dirDeriv (stdBasis n j) (dirDeriv (stdBasis n k) v) 0 * dirDeriv (stdBasis n i) v 0) /
            (v 0) ^ 2| ≤ 3 * M₁ / (Real.sqrt lam * c₀ ^ 2) := by
        rw [abs_div, abs_pow]
        have hnum :
            |dirDeriv (stdBasis n i) (dirDeriv (stdBasis n j) v) 0 * dirDeriv (stdBasis n k) v 0 +
             dirDeriv (stdBasis n i) (dirDeriv (stdBasis n k) v) 0 * dirDeriv (stdBasis n j) v 0 +
             dirDeriv (stdBasis n j) (dirDeriv (stdBasis n k) v) 0 * dirDeriv (stdBasis n i) v 0| ≤
            3 * (M₁ * Real.sqrt lam⁻¹) := by
          have h12 := (abs_add_le _ _).trans (add_le_add (hprod2 i j k) (hprod2 i k j))
          have h123 := (abs_add_le _ _).trans (add_le_add h12 (hprod2 j k i))
          linarith
        have hden : c₀ ^ 2 ≤ |v 0| ^ 2 := by nlinarith
        calc _ ≤ 3 * (M₁ * Real.sqrt lam⁻¹) / c₀ ^ 2 :=
              div_le_div₀ (by positivity) hnum (sq_pos_of_pos hc₀) hden
          _ = 3 * M₁ / (Real.sqrt lam * c₀ ^ 2) := by
              rw [Real.sqrt_inv]; field_simp [(Real.sqrt_pos.mpr hlam).ne', hc₀.ne']
      have ht3 : |2 * dirDeriv (stdBasis n i) v 0 * dirDeriv (stdBasis n j) v 0 *
            dirDeriv (stdBasis n k) v 0 / (v 0) ^ 3| ≤
          2 * M₁ ^ 3 / (lam * Real.sqrt lam * c₀ ^ 3) := by
        rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_pow]
        have hnum : 2 * |dirDeriv (stdBasis n i) v 0| * |dirDeriv (stdBasis n j) v 0| *
            |dirDeriv (stdBasis n k) v 0| ≤ 2 * (M₁ ^ 3 * (lam⁻¹ * Real.sqrt lam⁻¹)) := by
          have h12 : |dirDeriv (stdBasis n i) v 0| * |dirDeriv (stdBasis n j) v 0| ≤
              M₁ ^ 2 * lam⁻¹ := by
            calc _ ≤ (M₁ * Real.sqrt lam⁻¹) * (M₁ * Real.sqrt lam⁻¹) :=
                  mul_le_mul (hv1_le i) (hv1_le j) (abs_nonneg _) (by positivity)
              _ = M₁ ^ 2 * (Real.sqrt lam⁻¹ * Real.sqrt lam⁻¹) := by ring
              _ = M₁ ^ 2 * lam⁻¹ := by rw [Real.mul_self_sqrt (inv_pos.mpr hlam).le]
          have h123 : |dirDeriv (stdBasis n i) v 0| * |dirDeriv (stdBasis n j) v 0| *
              |dirDeriv (stdBasis n k) v 0| ≤ M₁ ^ 3 * (lam⁻¹ * Real.sqrt lam⁻¹) := by
            calc _ ≤ (M₁ ^ 2 * lam⁻¹) * (M₁ * Real.sqrt lam⁻¹) :=
                  mul_le_mul h12 (hv1_le k) (abs_nonneg _) (by positivity)
              _ = M₁ ^ 3 * (lam⁻¹ * Real.sqrt lam⁻¹) := by ring
          linarith
        have hden : c₀ ^ 3 ≤ |v 0| ^ 3 := pow_le_pow_left₀ hc₀.le hv_abs_ge 3
        calc _ ≤ 2 * (M₁ ^ 3 * (lam⁻¹ * Real.sqrt lam⁻¹)) / c₀ ^ 3 :=
              div_le_div₀ (by positivity) hnum (pow_pos hc₀ 3) hden
          _ = 2 * M₁ ^ 3 / (lam * Real.sqrt lam * c₀ ^ 3) := by
              rw [Real.sqrt_inv]; field_simp [hlam.ne', (Real.sqrt_pos.mpr hlam).ne', hc₀.ne']
      have htri : |v3 / v 0 -
          (dirDeriv (stdBasis n i) (dirDeriv (stdBasis n j) v) 0 * dirDeriv (stdBasis n k) v 0 +
           dirDeriv (stdBasis n i) (dirDeriv (stdBasis n k) v) 0 * dirDeriv (stdBasis n j) v 0 +
           dirDeriv (stdBasis n j) (dirDeriv (stdBasis n k) v) 0 * dirDeriv (stdBasis n i) v 0) /
            (v 0) ^ 2 +
          2 * dirDeriv (stdBasis n i) v 0 * dirDeriv (stdBasis n j) v 0 *
            dirDeriv (stdBasis n k) v 0 / (v 0) ^ 3| ≤
          |v3| / c₀ + (3 * M₁ / (Real.sqrt lam * c₀ ^ 2) +
            2 * M₁ ^ 3 / (lam * Real.sqrt lam * c₀ ^ 3)) := by
        have h12 := (abs_sub _ _).trans (add_le_add ht1 ht2)
        have h123 := (abs_add_le _ _).trans (add_le_add h12 ht3)
        linarith
      have hmul := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)
      have hrhs : ((n : ℝ) + 2) * (|v3| / c₀ + (3 * M₁ / (Real.sqrt lam * c₀ ^ 2) +
            2 * M₁ ^ 3 / (lam * Real.sqrt lam * c₀ ^ 3))) = K₀ * |v3| + F₃ := by
        dsimp only [K₀, F₃]; ring
      linarith)
  intro x hxΩ hlt
  have hS_bound : (-u x - c₀) ^ 2 * calabiS u x ≤ chengYauCalabiConst n c₀ lam Lam M₀ M₁ :=
    hcut x ⟨hxΩ, hlt⟩
  refine ⟨hS_bound, ?_⟩
  have h3 := norm_iteratedFDeriv_three_le_of_calabiS
    ((hu5.contDiffAt (hΩ.mem_nhds hxΩ)).of_le (by norm_num)) (hSym x hxΩ) (hu.posDef_hessian x hxΩ)
    hLam_nn (fun v ↦ (hHess x hxΩ hlt v).2)
  have hφ_pos : 0 < -u x - c₀ := by linarith
  have hsqrt_le : (-u x - c₀) * Real.sqrt (calabiS u x) ≤
      Real.sqrt (chengYauCalabiConst n c₀ lam Lam M₀ M₁) := by
    rw [← Real.sqrt_sq hφ_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt hS_bound
  calc (-u x - c₀) * ‖iteratedFDeriv ℝ 3 u x‖
      ≤ (-u x - c₀) * (Lam * Real.sqrt Lam * Real.sqrt (calabiS u x)) :=
        mul_le_mul_of_nonneg_left h3 hφ_pos.le
    _ = Lam * Real.sqrt Lam * ((-u x - c₀) * Real.sqrt (calabiS u x)) := by ring
    _ ≤ Lam * Real.sqrt Lam * Real.sqrt (chengYauCalabiConst n c₀ lam Lam M₀ M₁) :=
        mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg hLam_nn (Real.sqrt_nonneg _))

private lemma lower_eigenvalue_of_det_and_upper (_hn : 1 ≤ n) {H : E →L[ℝ] E}
    (hSym : H.toLinearMap.IsSymmetric)
    (hPos : ∀ v : E, v ≠ 0 → 0 < ⟪H v, v⟫_ℝ)
    {δ Lam : ℝ} (_hδ : 0 < δ) (hLam : 0 < Lam)
    (hdet : δ ≤ H.det)
    (hUp : ∀ v : E, ⟪H v, v⟫_ℝ ≤ Lam * ‖v‖ ^ 2) :
    ∀ v : E, (δ / Lam ^ (n - 1)) * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ := by
  have hHerm : (coordMatrix H).IsHermitian := (coordMatrix_isHermitian_iff H).mpr hSym
  let b := hHerm.eigenvectorBasis
  let ev := hHerm.eigenvalues
  have hHb : ∀ i : Fin n, H (b i) = ev i • b i := fun i ↦ by
    apply WithLp.ofLp_injective 2
    ext j
    have h1 := congrFun (hHerm.mulVec_eigenvectorBasis i) j
    have h2 := coordMatrix_mulVec H (b i) j
    simpa [b, ev] using h2.symm.trans h1
  have hev_pos : ∀ i : Fin n, 0 < ev i := fun i ↦ by
    have h1 : ⟪H (b i), b i⟫_ℝ = ev i := by
      rw [hHb i, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
    rw [← h1]
    exact hPos (b i) (fun h0 ↦ by have := b.orthonormal.1 i; simp [h0] at this)
  have hev_le : ∀ i : Fin n, ev i ≤ Lam := fun i ↦ by
    have h1 : ⟪H (b i), b i⟫_ℝ = ev i := by
      rw [hHb i, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
    simpa [h1, b.orthonormal.1 i] using hUp (b i)
  have hprod : ∏ i : Fin n, ev i = H.det := by
    rw [det_toLinearMap_eq_coordMatrix_det]
    simpa [ev] using hHerm.det_eq_prod_eigenvalues.symm
  have hev_ge : ∀ j : Fin n, δ / Lam ^ (n - 1) ≤ ev j := fun j ↦ by
    have hsplit : ∏ i : Fin n, ev i = ev j * ∏ i ∈ Finset.univ.erase j, ev i :=
      (Finset.mul_prod_erase Finset.univ ev (Finset.mem_univ j)).symm
    have hrest_le : ∏ i ∈ Finset.univ.erase j, ev i ≤ Lam ^ (n - 1) := by
      have h1 : ∏ i ∈ Finset.univ.erase j, ev i ≤ ∏ _i ∈ Finset.univ.erase j, Lam :=
        Finset.prod_le_prod₀ (fun i _ ↦ (hev_pos i).le) (fun i _ ↦ hev_le i)
      simpa [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j)] using h1
    have hmul : δ ≤ ev j * Lam ^ (n - 1) := by
      calc δ ≤ H.det := hdet
        _ = ev j * ∏ i ∈ Finset.univ.erase j, ev i := by rw [← hprod, hsplit]
        _ ≤ ev j * Lam ^ (n - 1) := mul_le_mul_of_nonneg_left hrest_le (hev_pos j).le
    exact (div_le_iff₀ (pow_pos hLam (n - 1))).mpr hmul
  intro v
  have hq : ⟪H v, v⟫_ℝ = ∑ i : Fin n, ev i * ⟪b i, v⟫_ℝ ^ 2 := by
    calc ⟪H v, v⟫_ℝ
        = ⟪H (∑ i : Fin n, ⟪b i, v⟫_ℝ • b i), v⟫_ℝ := by rw [b.sum_repr']
      _ = ∑ i : Fin n, ev i * ⟪b i, v⟫_ℝ ^ 2 := by
          rw [map_sum, sum_inner]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, real_inner_smul_left, hHb i, real_inner_smul_left]; ring
  have hnorm : ∑ i : Fin n, ⟪b i, v⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right v
  rw [hq]
  calc (δ / Lam ^ (n - 1)) * ‖v‖ ^ 2
      = ∑ i : Fin n, (δ / Lam ^ (n - 1)) * ⟪b i, v⟫_ℝ ^ 2 := by rw [← hnorm, Finset.mul_sum]
    _ ≤ ∑ i : Fin n, ev i * ⟪b i, v⟫_ℝ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hev_ge i) (sq_nonneg _)

/-- **End-to-end interior `C¹ → C³` a priori estimate for Cheng–Yau potentials.**
Given only `C⁰` and `C¹` bounds on `{x ∈ Ω | u x < -c₀}` for `IsChengYauPotential Ω u` (`1 ≤ n`,
`c₀ > 0`), Pogorelov's `C²` estimate, the determinant eigenvalue bound, and Calabi's `C³` estimate
yield uniform `C²` and `C³` bounds on every deeper sublevel set `{x ∈ Ω | u x < -2 * c₀}`. -/
theorem chengYau_interior_C3_of_C1_bounds (hn : 1 ≤ n)
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {u : E → ℝ} (hu : IsChengYauPotential Ω u)
    {c₀ M₀ M₁ : ℝ} (hc₀ : 0 < c₀) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hbd₀ : ∀ x ∈ Ω, u x < -c₀ → -u x - c₀ ≤ M₀)
    (hbd₁ : ∀ x ∈ Ω, u x < -c₀ → ‖∇ u x‖ ≤ M₁) :
    let Lam := (pogorelovConst n M₀ M₁ 0 0 + 1) / c₀ ^ 2
    let lam := (1 / (M₀ + c₀) ^ (n + 2)) / Lam ^ (n - 1)
    let C3 := chengYauCalabiConst n (2 * c₀) lam Lam M₀ M₁
    ∀ x ∈ Ω, u x < -2 * c₀ →
      (-u x - 2 * c₀) ^ 2 * calabiS u x ≤ C3 ∧
      (-u x - 2 * c₀) * ‖iteratedFDeriv ℝ 3 u x‖ ≤ Lam * Real.sqrt Lam * Real.sqrt C3 := by
  intro Lam lam C3
  have hPog := pogorelov_hessian_bound_of_isChengYauPotential hn hΩ hΩ_bdd hu hc₀ hM₀ hM₁ hbd₀ hbd₁
  have hPog_nn : 0 ≤ pogorelovConst n M₀ M₁ 0 0 :=
    pogorelovConst_nonneg n hM₀ hM₁ le_rfl le_rfl
  have hLam_pos : 0 < Lam := by dsimp only [Lam]; positivity
  have hδ_pos : 0 < 1 / (M₀ + c₀) ^ (n + 2) := by positivity
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  have hSym : ∀ x ∈ Ω, (fderiv ℝ (∇ u) x).toLinearMap.IsSymmetric := fun x hx ↦
    isSymmetric_hessian ((hu.contDiffOn.contDiffAt (hΩ.mem_nhds hx)).of_le (by simp))
  have hHess2 : ∀ x ∈ Ω, u x < -2 * c₀ → ∀ v : E,
      lam * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ ∧ ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ ≤ Lam * ‖v‖ ^ 2 := by
    intro x hxΩ hlt2
    have hlt1 : u x < -c₀ := by linarith
    have hUp : ∀ v : E, ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ ≤ Lam * ‖v‖ ^ 2 := fun v ↦ by
      have h1 := hPog x hxΩ hlt1 v
      have hc0_le : c₀ ≤ -u x - c₀ := by linarith
      have hc0_sq : c₀ ^ 2 ≤ (-u x - c₀) ^ 2 := by nlinarith
      have hpd_nn : 0 ≤ ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ := by
        rcases eq_or_ne v 0 with rfl | hv
        · simp
        · exact (hu.posDef_hessian x hxΩ v hv).le
      have h2 : c₀ ^ 2 * ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ ≤ pogorelovConst n M₀ M₁ 0 0 * ‖v‖ ^ 2 :=
        (mul_le_mul_of_nonneg_right hc0_sq hpd_nn).trans h1
      have h3 : c₀ ^ 2 * ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ ≤
          (pogorelovConst n M₀ M₁ 0 0 + 1) * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
      have hdiv := (le_div_iff₀' (sq_pos_of_pos hc₀)).mpr h3
      simpa only [Lam, mul_div_right_comm] using hdiv
    have hdet_ge : 1 / (M₀ + c₀) ^ (n + 2) ≤ (fderiv ℝ (∇ u) x).det := by
      have hneg_pos : 0 < -u x := by linarith
      have hneg_le : -u x ≤ M₀ + c₀ := by linarith [hbd₀ x hxΩ hlt1]
      have hpow_le : (-u x) ^ (n + 2) ≤ (M₀ + c₀) ^ (n + 2) :=
        pow_le_pow_left₀ hneg_pos.le hneg_le (n + 2)
      have hpde := hu.pde x hxΩ
      have hdet_eq : (fderiv ℝ (∇ u) x).det = 1 / (-u x) ^ (n + 2) := by
        have hne : (-u x) ^ (n + 2) ≠ 0 := (pow_pos hneg_pos (n + 2)).ne'
        field_simp [hne]; linarith
      rw [hdet_eq]
      exact one_div_le_one_div_of_le (pow_pos hneg_pos (n + 2)) hpow_le
    have hLow := lower_eigenvalue_of_det_and_upper hn (hSym x hxΩ) (hu.posDef_hessian x hxΩ)
      hδ_pos hLam_pos hdet_ge hUp
    exact fun v ↦ ⟨hLow v, hUp v⟩
  intro x hxΩ hlt2
  have hlam_le_Lam : lam ≤ Lam := by
    have h := hHess2 x hxΩ hlt2 (stdBasis n ⟨0, hn⟩)
    simpa [(stdBasis n).orthonormal.1 ⟨0, hn⟩] using h.1.trans h.2
  have hmain := calabi_sublevel_bound_of_isChengYauPotential hn hΩ hΩ_bdd hu (c₀ := 2 * c₀)
    (by positivity) hlam_pos hlam_le_Lam hM₀ hM₁
    (fun y hyΩ hlt ↦ by linarith [hbd₀ y hyΩ (by linarith)])
    (fun y hyΩ hlt ↦ hbd₁ y hyΩ (by linarith))
    (fun y hyΩ hlt v ↦ hHess2 y hyΩ (by linarith) v)
  have h := hmain x hxΩ (by linarith)
  simpa [C3] using h

end InteriorThirdOrder

end TauCeti
