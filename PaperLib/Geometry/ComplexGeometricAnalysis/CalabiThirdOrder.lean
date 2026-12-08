/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.CalabiBochner

/-!
# Calabi–Yau Third-Order Differential Inequality in Normal Coordinates

This module contracts the Kähler 2nd Bianchi identity and curvature trace in simultaneous Kähler
normal coordinates for a solution of the complex Monge–Ampère equation
`det H̃ = exp(F) · det H`, evaluates the background Christoffel derivatives at the origin, and
establishes Yau's third-order differential inequality `-(C₁ * S(0) + C₂) ≤ Δ_{τ₂} S(0)`.

## Main declarations

* `TauCeti.sum_inv_covDel_wirtDelBar_chrExt_at_normal`: contracted 2nd Bianchi identity at
  simultaneous Kähler normal coordinates.
* `TauCeti.sum_inv_wirtDelBar_chrExt_at_normal`: contracted Ricci identity at normal coordinates.
* `TauCeti.wirtDelBar_chrExt_at_normal`, `TauCeti.wirtDel_wirtDelBar_chrExt_at_normal`: exact
  2nd and 3rd background Christoffel derivatives at normal coordinates.
* `TauCeti.calabiLaplaceC1`, `TauCeti.calabiLaplaceC2`: explicit nonnegative constants.
* `TauCeti.laplaceBeltrami_calabiS_ge_at_normal`: Yau's third-order differential inequality
  `-(C₁ * S(0) + C₂) ≤ Δ_{τ₂} S(0)`.
-/

public section

noncomputable section

open scoped Manifold ContDiff Matrix Topology ComplexConjugate ComplexOrder
open scoped TauCeti.ComplexManifold
open Set Filter TopologicalSpace Matrix

namespace TauCeti

section NormalCoordContractedBianchi

variable {n : ℕ}


/-- Contracted 2nd Bianchi identity for a Monge–Ampère solution at simultaneous normal coordinates:
`∑ p, (lam p)⁻¹ (∇_p ∂̄_p Γ̃)^k_{c b}(0) =`
`(lam k)⁻¹ (∂_c rTarget_{k b}(0) - ∑ m, D^m_{c b}(0) rTarget_{k m}(0))`. -/
theorem sum_inv_covDel_wirtDelBar_chrExt_at_normal {W : Opens (Fin n → ℂ)} {w₀ : W}
    (hw₀ : w₀.1 = 0)
    {σ₂ τ₂ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) W}
    (hσ₂ : σ₂.IsKahlerForm (Fin n → ℂ)) (hτ₂ : τ₂.IsKahlerForm (Fin n → ℂ))
    {lam : Fin n → ℝ} (hlam_pos : ∀ j, 0 < lam j)
    (hHt0 : hermMat τ₂ w₀ = Matrix.diagonal (fun j ↦ (lam j : ℂ)))
    (hdelH : ∀ a b c, wirtDel (fun w ↦ extZero (hermMat σ₂) w a b) 0 c = 0)
    {F₂ : (Fin n → ℂ) → ℝ}
    (hMA : ∀ w : W, (hermMat τ₂ w).det.re = Real.exp (F₂ w.1) * (hermMat σ₂ w).det.re)
    (l c b : Fin n) :
    ∑ p : Fin n, ((lam p : ℂ)⁻¹) * covDel τ₂ (covDelBar (chrExt τ₂) p) p 0 l c b =
      ((lam l : ℂ)⁻¹) * (wirtDel (fun u ↦ rTarget σ₂ F₂ u l b) 0 c -
        ∑ m : Fin n, calabiTensorD hσ₂ hτ₂ w₀ m c b * rTarget σ₂ F₂ 0 l m) := by
  have hHt_at : extZero (hermMat τ₂) 0 = Matrix.diagonal (fun j ↦ (lam j : ℂ)) := by
    rw [← hw₀, extZero_of_mem _ w₀.2, hHt0]
  have hHt_inv : (extZero (hermMat τ₂) 0)⁻¹ = Matrix.diagonal (fun j ↦ (lam j : ℂ)⁻¹) := by
    rw [← hw₀, extZero_of_mem _ w₀.2]
    exact inv_hermMat_eq_diagonal_of_eq_diagonal hlam_pos hHt0
  have hchrσ0 (a d e : Fin n) : chrExt σ₂ 0 a d e = 0 := by
    simp [chrExt_def, hdelH]
  have hD0 (m : Fin n) : calabiTensorD hσ₂ hτ₂ w₀ m c b = chrExt τ₂ 0 m c b := by
    rw [calabiTensorD_eq_chrExt_sub hσ₂ hτ₂ w₀ m c b, hw₀, hchrσ0, sub_zero]
  have hcontract :
      ∑ p : Fin n, ∑ q : Fin n, (extZero (hermMat τ₂) w₀.1)⁻¹ p q *
          (∑ k : Fin n, extZero (hermMat τ₂) w₀.1 l k *
            covDel τ₂ (covDelBar (chrExt τ₂) q) p w₀.1 k c b) =
        wirtDel (fun u ↦ rTarget σ₂ F₂ u l b) w₀.1 c -
          ∑ m : Fin n, chrExt τ₂ w₀.1 m c b * rTarget σ₂ F₂ w₀.1 l m := by
    have hstep1 :
        (∑ p : Fin n, ∑ q : Fin n, (extZero (hermMat τ₂) w₀.1)⁻¹ p q *
          (∑ k : Fin n, extZero (hermMat τ₂) w₀.1 l k *
            covDel τ₂ (covDelBar (chrExt τ₂) q) p w₀.1 k c b)) =
        ∑ p : Fin n, ∑ q : Fin n, (extZero (hermMat τ₂) w₀.1)⁻¹ p q *
          (wirtDel (fun u ↦ curvT τ₂ u l b p q) w₀.1 c -
            (∑ m : Fin n, chrExt τ₂ w₀.1 m c p * curvT τ₂ w₀.1 l b m q) -
            ∑ m : Fin n, chrExt τ₂ w₀.1 m c b * curvT τ₂ w₀.1 l m p q) := by
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [bianchi_symm hτ₂ w₀ p q l c b, sum_hermMat_covDel_wirtDelBar_chrExt hτ₂ w₀ c q l p b]
    rw [hstep1]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hdet_ne : (extZero (hermMat τ₂) w₀.1).det ≠ 0 := by
      rw [extZero_of_mem _ w₀.2]; exact (hermMat_posDef hτ₂ w₀).det_pos.ne'
    have hHi_d (p q : Fin n) :
        DifferentiableAt ℝ (fun u ↦ (extZero (hermMat τ₂) u)⁻¹ p q) w₀.1 :=
      (contDiffAt_matrix_inv_entry (N := 1)
        (fun i j ↦ (contDiffAt_extZero_hermMat_entry τ₂ w₀ i j).of_le (by simp))
        hdet_ne p q).differentiableAt one_ne_zero
    have hcurv_d (p q : Fin n) : DifferentiableAt ℝ (fun u ↦ curvT τ₂ u l b p q) w₀.1 :=
      (contDiffAt_curvT hτ₂ w₀ l b p q).differentiableAt (by simp)
    have hdel_rT :
        wirtDel (fun u ↦ rTarget σ₂ F₂ u l b) w₀.1 c =
          (∑ p : Fin n, ∑ q : Fin n,
            wirtDel (fun u ↦ (extZero (hermMat τ₂) u)⁻¹ p q) w₀.1 c * curvT τ₂ w₀.1 l b p q) +
          ∑ p : Fin n, ∑ q : Fin n,
            (extZero (hermMat τ₂) w₀.1)⁻¹ p q * wirtDel (fun u ↦ curvT τ₂ u l b p q) w₀.1 c := by
      have hev : (fun u ↦ rTarget σ₂ F₂ u l b) =ᶠ[nhds w₀.1]
          fun u ↦ ∑ p : Fin n, ∑ q : Fin n,
            (extZero (hermMat τ₂) u)⁻¹ p q * curvT τ₂ u l b p q := by
        filter_upwards [W.isOpen.mem_nhds w₀.2] with u hu
        exact (sum_inv_curvT_eq_rTarget hσ₂ hτ₂ hMA ⟨u, hu⟩ l b).symm
      rw [wirtDel_congr_of_eventuallyEq hev c,
        wirtDel_sum Finset.univ (fun p _ ↦
          DifferentiableAt.fun_sum fun q _ ↦ (hHi_d p q).fun_mul (hcurv_d p q)),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [wirtDel_sum Finset.univ (fun q _ ↦ (hHi_d p q).fun_mul (hcurv_d p q)),
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ wirtDel_mul (hHi_d p q) (hcurv_d p q) c
    have hmid :
        (∑ p : Fin n, ∑ q : Fin n,
          wirtDel (fun u ↦ (extZero (hermMat τ₂) u)⁻¹ p q) w₀.1 c * curvT τ₂ w₀.1 l b p q) =
        -∑ p : Fin n, ∑ q : Fin n, (extZero (hermMat τ₂) w₀.1)⁻¹ p q *
          ∑ m : Fin n, chrExt τ₂ w₀.1 m c p * curvT τ₂ w₀.1 l b m q := by
      simp_rw [wirtDel_inv_extZero_hermMat_eq_neg_sum_chrExt hτ₂ w₀, neg_mul,
        Finset.sum_neg_distrib]
      congr 1
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      calc (∑ p : Fin n, ∑ q : Fin n, ∑ m : Fin n,
              chrExt τ₂ w₀.1 p c m * (extZero (hermMat τ₂) w₀.1)⁻¹ m q * curvT τ₂ w₀.1 l b p q)
          = ∑ p : Fin n, ∑ m : Fin n, ∑ q : Fin n,
              chrExt τ₂ w₀.1 p c m * (extZero (hermMat τ₂) w₀.1)⁻¹ m q * curvT τ₂ w₀.1 l b p q :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ m : Fin n, ∑ p : Fin n, ∑ q : Fin n,
              chrExt τ₂ w₀.1 p c m * (extZero (hermMat τ₂) w₀.1)⁻¹ m q * curvT τ₂ w₀.1 l b p q :=
            Finset.sum_comm
        _ = ∑ m : Fin n, ∑ q : Fin n, ∑ p : Fin n,
              (extZero (hermMat τ₂) w₀.1)⁻¹ m q * (chrExt τ₂ w₀.1 p c m * curvT τ₂ w₀.1 l b p q) :=
            Finset.sum_congr rfl fun _ _ ↦ by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hlast :
        (∑ p : Fin n, ∑ q : Fin n, (extZero (hermMat τ₂) w₀.1)⁻¹ p q *
          ∑ m : Fin n, chrExt τ₂ w₀.1 m c b * curvT τ₂ w₀.1 l m p q) =
        ∑ m : Fin n, chrExt τ₂ w₀.1 m c b * rTarget σ₂ F₂ w₀.1 l m := by
      simp_rw [← sum_inv_curvT_eq_rTarget hσ₂ hτ₂ hMA w₀ l, Finset.mul_sum]
      calc _ = ∑ p : Fin n, ∑ m : Fin n, ∑ q : Fin n,
              (extZero (hermMat τ₂) w₀.1)⁻¹ p q *
                (chrExt τ₂ w₀.1 m c b * curvT τ₂ w₀.1 l m p q) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ m : Fin n, ∑ p : Fin n, ∑ q : Fin n,
              chrExt τ₂ w₀.1 m c b *
                ((extZero (hermMat τ₂) w₀.1)⁻¹ p q * curvT τ₂ w₀.1 l m p q) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdel_rT, hmid, hlast]
    ring
  rw [hw₀, hHt_inv, hHt_at] at hcontract
  have hlhs :
      (∑ p : Fin n, ∑ q : Fin n, Matrix.diagonal (fun j ↦ (lam j : ℂ)⁻¹) p q *
        ∑ k : Fin n, Matrix.diagonal (fun j ↦ (lam j : ℂ)) l k *
          covDel τ₂ (covDelBar (chrExt τ₂) q) p 0 k c b) =
      (lam l : ℂ) * ∑ p : Fin n, ((lam p : ℂ)⁻¹) *
        covDel τ₂ (covDelBar (chrExt τ₂) p) p 0 l c b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    ring
  rw [hlhs] at hcontract
  have hne : (lam l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hlam_pos l).ne'
  simp_rw [hD0]
  calc ∑ p : Fin n, (lam p : ℂ)⁻¹ * covDel τ₂ (covDelBar (chrExt τ₂) p) p 0 l c b
      = (lam l : ℂ)⁻¹ * ((lam l : ℂ) *
          ∑ p : Fin n, (lam p : ℂ)⁻¹ * covDel τ₂ (covDelBar (chrExt τ₂) p) p 0 l c b) := by
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = _ := by rw [hcontract]

/-- Contracted Ricci identity at simultaneous normal coordinates:
`∑ p, (lam p)⁻¹ ∂̄_p Γ̃^k_{p m}(0) = (lam k)⁻¹ rTarget σ₂ F₂ 0 k m`. -/
theorem sum_inv_wirtDelBar_chrExt_at_normal {W : Opens (Fin n → ℂ)} {w₀ : W} (hw₀ : w₀.1 = 0)
    {σ₂ τ₂ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) W}
    (hσ₂ : σ₂.IsKahlerForm (Fin n → ℂ)) (hτ₂ : τ₂.IsKahlerForm (Fin n → ℂ))
    {lam : Fin n → ℝ} (hlam_pos : ∀ j, 0 < lam j)
    (hHt0 : hermMat τ₂ w₀ = Matrix.diagonal (fun j ↦ (lam j : ℂ)))
    {F₂ : (Fin n → ℂ) → ℝ}
    (hMA : ∀ w : W, (hermMat τ₂ w).det.re = Real.exp (F₂ w.1) * (hermMat σ₂ w).det.re)
    (k m : Fin n) :
    ∑ p : Fin n, ((lam p : ℂ)⁻¹) * wirtDelBar (fun u ↦ chrExt τ₂ u k p m) 0 p =
      ((lam k : ℂ)⁻¹) * rTarget σ₂ F₂ 0 k m := by
  have htr := sum_inv_curvT_eq_rTarget hσ₂ hτ₂ hMA w₀ k m
  have hHt_at : extZero (hermMat τ₂) 0 = Matrix.diagonal (fun j ↦ (lam j : ℂ)) := by
    rw [← hw₀, extZero_of_mem _ w₀.2, hHt0]
  have hHt_inv : (extZero (hermMat τ₂) 0)⁻¹ = Matrix.diagonal (fun j ↦ (lam j : ℂ)⁻¹) := by
    rw [← hw₀, extZero_of_mem _ w₀.2]
    exact inv_hermMat_eq_diagonal_of_eq_diagonal hlam_pos hHt0
  rw [hw₀, hHt_inv] at htr
  simp only [curvT_apply, hHt_at, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte] at htr
  have htr' : (lam k : ℂ) * ∑ p : Fin n, (lam p : ℂ)⁻¹ *
      wirtDelBar (fun u ↦ chrExt τ₂ u k p m) 0 p = rTarget σ₂ F₂ 0 k m := by
    rw [Finset.mul_sum, ← htr]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  have hne : (lam k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hlam_pos k).ne'
  calc ∑ p : Fin n, (lam p : ℂ)⁻¹ * wirtDelBar (fun u ↦ chrExt τ₂ u k p m) 0 p
      = (lam k : ℂ)⁻¹ * ((lam k : ℂ) *
          ∑ p : Fin n, (lam p : ℂ)⁻¹ * wirtDelBar (fun u ↦ chrExt τ₂ u k p m) 0 p) := by
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = _ := by rw [htr']

end NormalCoordContractedBianchi

/-! ### Part 3: Background normal-coordinate derivatives and Yau's third-order inequality -/

section NormalCoordThirdOrder

variable {n : ℕ}

/-- At normal coordinates for `σ₂` (`H(0) = 1`, `∂H(0) = 0`, `∂̄H(0) = 0`),
`∂̄_q Γ^k_{c b}(0) = ∂̄_q ∂_c H_{k b}(0)`. -/
theorem wirtDelBar_chrExt_at_normal {W : Opens (Fin n → ℂ)} {w₀ : W} (hw₀ : w₀.1 = 0)
    {σ₂ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) W}
    (hH0 : hermMat σ₂ w₀ = 1)
    (hdelH : ∀ a b c, wirtDel (fun w ↦ extZero (hermMat σ₂) w a b) 0 c = 0)
    (k c b q : Fin n) :
    wirtDelBar (fun u ↦ chrExt σ₂ u k c b) 0 q =
      wirtDelBar (fun u ↦ wirtDel (fun v ↦ extZero (hermMat σ₂) v k b) u c) 0 q := by
  have hH_at : extZero (hermMat σ₂) 0 = 1 := by rw [← hw₀, extZero_of_mem _ w₀.2, hH0]
  have hHi_at : (extZero (hermMat σ₂) 0)⁻¹ = 1 := by
    rw [hH_at]; exact Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  have hdet_ne : (extZero (hermMat σ₂) 0).det ≠ 0 := by
    rw [hH_at, Matrix.det_one]; exact one_ne_zero
  have hHi_d (a : Fin n) : DifferentiableAt ℝ (fun u ↦ (extZero (hermMat σ₂) u)⁻¹ k a) 0 := by
    rw [← hw₀]
    exact (contDiffAt_matrix_inv_entry (N := 1)
      (fun i j ↦ (contDiffAt_extZero_hermMat_entry σ₂ w₀ i j).of_le (by simp))
      (by rw [hw₀]; exact hdet_ne) k a).differentiableAt one_ne_zero
  have hdel_d (a : Fin n) :
      DifferentiableAt ℝ (fun u ↦ wirtDel (fun v ↦ extZero (hermMat σ₂) v a b) u c) 0 := by
    rw [← hw₀]
    exact (contDiffAt_wirtDel (k := ∞)
      (contDiffAt_extZero_hermMat_entry σ₂ w₀ a b) c).differentiableAt (by simp)
  have hchr_fun : (fun u ↦ chrExt σ₂ u k c b) = fun u ↦ ∑ a : Fin n,
      (extZero (hermMat σ₂) u)⁻¹ k a * wirtDel (fun v ↦ extZero (hermMat σ₂) v a b) u c := by
    funext u; exact chrExt_def _ _ _ _ _
  rw [hchr_fun]
  rw [wirtDelBar_sum Finset.univ (fun a _ ↦ (hHi_d a).fun_mul (hdel_d a))]
  have hterm (a : Fin n) :
      wirtDelBar (fun u ↦ (extZero (hermMat σ₂) u)⁻¹ k a *
          wirtDel (fun v ↦ extZero (hermMat σ₂) v a b) u c) 0 q =
        if k = a then
          wirtDelBar (fun u ↦ wirtDel (fun v ↦ extZero (hermMat σ₂) v a b) u c) 0 q
        else 0 := by
    rw [wirtDelBar_mul (hHi_d a) (hdel_d a) q, hdelH a b c, mul_zero, zero_add, hHi_at,
      Matrix.one_apply]
    by_cases hka : k = a <;> simp [hka]
  simp_rw [hterm]
  simp

/-- At normal coordinates for `σ₂` (`H(0) = 1`, `∂H(0) = 0`, `∂̄H(0) = 0`),
`∂_p ∂̄_q Γ^k_{c b}(0) = ∂_p ∂̄_q ∂_c H_{k b}(0)` with zero lower-order terms. -/
theorem wirtDel_wirtDelBar_chrExt_at_normal {W : Opens (Fin n → ℂ)} {w₀ : W} (hw₀ : w₀.1 = 0)
    {σ₂ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) W} (hσ₂ : σ₂.IsKahlerForm (Fin n → ℂ))
    (hH0 : hermMat σ₂ w₀ = 1)
    (hdelH : ∀ a b c, wirtDel (fun w ↦ extZero (hermMat σ₂) w a b) 0 c = 0)
    (hdelBarH : ∀ a b c, wirtDelBar (fun w ↦ extZero (hermMat σ₂) w a b) 0 c = 0)
    (k c b q p : Fin n) :
    wirtDel (fun w ↦ wirtDelBar (fun u ↦ chrExt σ₂ u k c b) w q) 0 p =
      wirtDel (fun w ↦ wirtDelBar (fun u ↦ wirtDel
        (fun v ↦ extZero (hermMat σ₂) v k b) u c) w q) 0 p := by
  have hH_at : extZero (hermMat σ₂) 0 = 1 := by rw [← hw₀, extZero_of_mem _ w₀.2, hH0]
  have hHi_at : (extZero (hermMat σ₂) 0)⁻¹ = 1 := by
    rw [hH_at]; exact Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  have hunit : IsUnit (extZero (hermMat σ₂) 0).det := by
    rw [hH_at, Matrix.det_one]; exact isUnit_one
  have hdel_Hi0 (a : Fin n) : wirtDel (fun u ↦ (extZero (hermMat σ₂) u)⁻¹ k a) 0 p = 0 := by
    rw [wirtDel_matrix_inv_entry
      (fun i j ↦ by
        rw [← hw₀]; exact (contDiffAt_extZero_hermMat_entry σ₂ w₀ i j).differentiableAt (by simp))
      hunit k a p]
    simp [hdelH]
  have hbar_Hi0 (a : Fin n) : wirtDelBar (fun u ↦ (extZero (hermMat σ₂) u)⁻¹ k a) 0 q = 0 := by
    rw [wirtDelBar_matrix_inv_entry
      (fun i j ↦ by
        rw [← hw₀]; exact (contDiffAt_extZero_hermMat_entry σ₂ w₀ i j).differentiableAt (by simp))
      hunit k a q]
    simp [hdelBarH]
  have hev : (fun w ↦ wirtDelBar (fun u ↦ chrExt σ₂ u k c b) w q) =ᶠ[nhds 0]
      fun w ↦ ∑ a : Fin n,
        (wirtDelBar (fun u ↦ (extZero (hermMat σ₂) u)⁻¹ k a) w q *
          wirtDel (fun v ↦ extZero (hermMat σ₂) v a b) w c +
        (extZero (hermMat σ₂) w)⁻¹ k a *
          wirtDelBar (fun u ↦ wirtDel (fun v ↦ extZero (hermMat σ₂) v a b) u c) w q) := by
    filter_upwards [W.isOpen.mem_nhds (hw₀ ▸ w₀.2)] with w hw
    have hdet_w : (extZero (hermMat σ₂) w).det ≠ 0 := by
      rw [extZero_of_mem _ hw]; exact (hermMat_posDef hσ₂ ⟨w, hw⟩).det_pos.ne'
    have hHi_w (a : Fin n) : DifferentiableAt ℝ (fun u ↦ (extZero (hermMat σ₂) u)⁻¹ k a) w :=
      (contDiffAt_matrix_inv_entry (N := 1)
        (fun i j ↦ (contDiffAt_extZero_hermMat_entry σ₂ ⟨w, hw⟩ i j).of_le (by simp))
        hdet_w k a).differentiableAt one_ne_zero
    have hdel_w (a : Fin n) :
        DifferentiableAt ℝ (fun u ↦ wirtDel (fun v ↦ extZero (hermMat σ₂) v a b) u c) w :=
      (contDiffAt_wirtDel (k := ∞)
        (contDiffAt_extZero_hermMat_entry σ₂ ⟨w, hw⟩ a b) c).differentiableAt (by simp)
    have hchr_fun : (fun u ↦ chrExt σ₂ u k c b) = fun u ↦ ∑ a : Fin n,
        (extZero (hermMat σ₂) u)⁻¹ k a * wirtDel (fun v ↦ extZero (hermMat σ₂) v a b) u c := by
      funext u; exact chrExt_def _ _ _ _ _
    rw [hchr_fun]
    rw [wirtDelBar_sum Finset.univ (fun a _ ↦ (hHi_w a).fun_mul (hdel_w a))]
    exact Finset.sum_congr rfl fun a _ ↦ wirtDelBar_mul (hHi_w a) (hdel_w a) q
  have hHi_cd (a : Fin n) : ContDiffAt ℝ (2 : ℕ∞) (fun u ↦ (extZero (hermMat σ₂) u)⁻¹ k a) 0 := by
    rw [← hw₀]
    exact contDiffAt_matrix_inv_entry (N := 2)
      (fun i j ↦ (contDiffAt_extZero_hermMat_entry σ₂ w₀ i j).of_le (by simp))
      (by rw [hw₀]; exact hunit.ne_zero) k a
  have hdel_cd (a : Fin n) :
      ContDiffAt ℝ ∞ (fun u ↦ wirtDel (fun v ↦ extZero (hermMat σ₂) v a b) u c) 0 := by
    rw [← hw₀]
    exact contDiffAt_wirtDel (k := ∞) (contDiffAt_extZero_hermMat_entry σ₂ w₀ a b) c
  have hbarHi_d (a : Fin n) :
      DifferentiableAt ℝ (fun w ↦ wirtDelBar (fun u ↦ (extZero (hermMat σ₂) u)⁻¹ k a) w q) 0 :=
    (contDiffAt_wirtDelBar (k := 1) (hHi_cd a) q).differentiableAt one_ne_zero
  have hHi_d (a : Fin n) : DifferentiableAt ℝ (fun u ↦ (extZero (hermMat σ₂) u)⁻¹ k a) 0 :=
    (hHi_cd a).differentiableAt (by simp)
  have hdel_d (a : Fin n) :
      DifferentiableAt ℝ (fun w ↦ wirtDel (fun v ↦ extZero (hermMat σ₂) v a b) w c) 0 :=
    (hdel_cd a).differentiableAt (by simp)
  have hbardel_d (a : Fin n) :
      DifferentiableAt ℝ
        (fun w ↦ wirtDelBar (fun u ↦ wirtDel (fun v ↦ extZero (hermMat σ₂) v a b) u c) w q) 0 :=
    (contDiffAt_wirtDelBar (k := ∞) (hdel_cd a) q).differentiableAt (by simp)
  rw [wirtDel_congr_of_eventuallyEq hev p,
    wirtDel_sum Finset.univ (fun a _ ↦ ((hbarHi_d a).fun_mul (hdel_d a)).fun_add
      ((hHi_d a).fun_mul (hbardel_d a)))]
  have hterm (a : Fin n) :
      wirtDel (fun w ↦ wirtDelBar (fun u ↦ (extZero (hermMat σ₂) u)⁻¹ k a) w q *
            wirtDel (fun v ↦ extZero (hermMat σ₂) v a b) w c +
          (extZero (hermMat σ₂) w)⁻¹ k a *
            wirtDelBar (fun u ↦ wirtDel (fun v ↦ extZero (hermMat σ₂) v a b) u c) w q) 0 p =
        if k = a then
          wirtDel (fun w ↦ wirtDelBar (fun u ↦ wirtDel
            (fun v ↦ extZero (hermMat σ₂) v a b) u c) w q) 0 p
        else 0 := by
    rw [wirtDel_add ((hbarHi_d a).fun_mul (hdel_d a)) ((hHi_d a).fun_mul (hbardel_d a)) p,
      wirtDel_mul (hbarHi_d a) (hdel_d a) p, wirtDel_mul (hHi_d a) (hbardel_d a) p,
      hdelH a b c, hbar_Hi0 a, hdel_Hi0 a, hHi_at, Matrix.one_apply]
    by_cases hka : k = a <;> simp [hka]
  simp_rw [hterm]
  simp

private lemma norm_wirtDelBar_wirtDel_le {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f z) (b l : Fin n) :
    ‖wirtDelBar (fun u ↦ wirtDel f u b) z l‖ ≤ ‖iteratedFDeriv ℝ 2 f z‖ :=
  (norm_wirtDelBar_le (contDiffAt_wirtDel (k := 1) hf b) l).trans
    (norm_iteratedFDeriv_wirtDel_le (k := 1) hf b)

private lemma norm_wirtDel_wirtDelBar_wirtDel_le {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 3 f z) (b l c : Fin n) :
    ‖wirtDel (fun w ↦ wirtDelBar (fun u ↦ wirtDel f u b) w l) z c‖ ≤
      ‖iteratedFDeriv ℝ 3 f z‖ :=
  (norm_wirtDel_le (contDiffAt_wirtDelBar (k := 1) (contDiffAt_wirtDel (k := 2) hf b) l) c).trans
    ((norm_iteratedFDeriv_wirtDelBar_le (k := 1) (contDiffAt_wirtDel (k := 2) hf b) l).trans
      (norm_iteratedFDeriv_wirtDel_le (k := 2) hf b))

private lemma norm_iteratedFDeriv_ofReal_le {f : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ} {k : ℕ}
    (hf : ContDiffAt ℝ k f z) :
    ‖iteratedFDeriv ℝ k (fun u ↦ (f u : ℂ)) z‖ ≤ ‖iteratedFDeriv ℝ k f z‖ := by
  have h1 := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left hf le_rfl
  have hop : ‖Complex.ofRealCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  calc ‖iteratedFDeriv ℝ k (fun u ↦ (f u : ℂ)) z‖
      ≤ ‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ k f z‖ := h1
    _ ≤ 1 * ‖iteratedFDeriv ℝ k f z‖ :=
        mul_le_mul_of_nonneg_right hop (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ k f z‖ := one_mul _

/-- Explicit linear coefficient `C₁(n, C_ell, C_geom, B_F)` in Yau's third-order differential
inequality `-(C₁ * S(0) + C₂) ≤ Δ_{τ₂} S(0)`. -/
def calabiLaplaceC1 (n : ℕ) (C_ell C_geom B_F : ℝ) : ℝ :=
  let R₀ := B_F + (n : ℝ) * C_geom
  let A₀ := 2 * C_ell * R₀ + 2 * (n : ℝ) * C_ell * C_geom
  let A₁ := (5 * (n : ℝ) * C_ell * R₀ + 6 * (n : ℝ) ^ 2 * C_ell * C_geom) * C_ell ^ 2
  4 * (n : ℝ) ^ 3 * C_ell ^ 5 * (A₁ + A₀)

/-- Explicit additive constant `C₂(n, C_ell, C_geom, B_F)` in Yau's third-order differential
inequality `-(C₁ * S(0) + C₂) ≤ Δ_{τ₂} S(0)`. -/
def calabiLaplaceC2 (n : ℕ) (C_ell C_geom B_F : ℝ) : ℝ :=
  let R₀ := B_F + (n : ℝ) * C_geom
  let A₀ := 2 * C_ell * R₀ + 2 * (n : ℝ) * C_ell * C_geom
  4 * (n : ℝ) ^ 3 * C_ell ^ 5 * A₀

@[simp]
theorem calabiLaplaceC1_zero_dim (C_ell C_geom B_F : ℝ) :
    calabiLaplaceC1 0 C_ell C_geom B_F = 0 := by
  rw [calabiLaplaceC1]; simp

@[simp]
theorem calabiLaplaceC2_zero_dim (C_ell C_geom B_F : ℝ) :
    calabiLaplaceC2 0 C_ell C_geom B_F = 0 := by
  rw [calabiLaplaceC2]; simp

theorem calabiLaplaceC1_nonneg {n : ℕ} {C_ell C_geom B_F : ℝ}
    (hCell : 0 ≤ C_ell) (hCgeom : 0 ≤ C_geom) (hBF : 0 ≤ B_F) :
    0 ≤ calabiLaplaceC1 n C_ell C_geom B_F := by
  unfold calabiLaplaceC1
  dsimp only
  positivity

theorem calabiLaplaceC2_nonneg {n : ℕ} {C_ell C_geom B_F : ℝ}
    (hCell : 0 ≤ C_ell) (hCgeom : 0 ≤ C_geom) (hBF : 0 ≤ B_F) :
    0 ≤ calabiLaplaceC2 n C_ell C_geom B_F := by
  unfold calabiLaplaceC2
  dsimp only
  positivity

/-- **Yau's third-order differential inequality** at simultaneous Kähler normal coordinates:
if `H(0) = 1`, `∂H(0) = ∂̄H(0) = 0`, `H̃(0) = diag(lam)` with `C_ell⁻¹ ≤ lam j ≤ C_ell`,
`det H̃ = exp(F₂) · det H`, and the 2nd/3rd derivatives of `H` and `F₂` at `0` are bounded by
`C_geom` and `B_F`, then
`-(calabiLaplaceC1 n C_ell C_geom B_F * S(0) +`
`calabiLaplaceC2 n C_ell C_geom B_F) ≤ Δ_{τ₂} S(0)`. -/
theorem laplaceBeltrami_calabiS_ge_at_normal {W : Opens (Fin n → ℂ)} {w₀ : W} (hw₀ : w₀.1 = 0)
    {σ₂ τ₂ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) W}
    (hσ₂ : σ₂.IsKahlerForm (Fin n → ℂ)) (hτ₂ : τ₂.IsKahlerForm (Fin n → ℂ))
    {lam : Fin n → ℝ} (hlam_pos : ∀ j, 0 < lam j)
    {C_ell C_geom B_F : ℝ} (hCell_ge1 : 1 ≤ C_ell)
    (hlam_bd : ∀ j, C_ell⁻¹ ≤ lam j ∧ lam j ≤ C_ell)
    (hH0 : hermMat σ₂ w₀ = 1)
    (hHt0 : hermMat τ₂ w₀ = Matrix.diagonal (fun j ↦ (lam j : ℂ)))
    (hdelH : ∀ a b c, wirtDel (fun w ↦ extZero (hermMat σ₂) w a b) 0 c = 0)
    (hdelBarH : ∀ a b c, wirtDelBar (fun w ↦ extZero (hermMat σ₂) w a b) 0 c = 0)
    {F₂ : (Fin n → ℂ) → ℝ} (hF₂_cd : ContDiffAt ℝ 3 F₂ 0)
    (hMA : ∀ w : W, (hermMat τ₂ w).det.re = Real.exp (F₂ w.1) * (hermMat σ₂ w).det.re)
    (hCgeom_nn : 0 ≤ C_geom) (hBF_nn : 0 ≤ B_F)
    (hH_d2 : ∀ a b, ‖iteratedFDeriv ℝ 2 (fun w ↦ extZero (hermMat σ₂) w a b) 0‖ ≤ C_geom)
    (hH_d3 : ∀ a b, ‖iteratedFDeriv ℝ 3 (fun w ↦ extZero (hermMat σ₂) w a b) 0‖ ≤ C_geom)
    (hF_d2 : ‖iteratedFDeriv ℝ 2 F₂ 0‖ ≤ B_F)
    (hF_d3 : ‖iteratedFDeriv ℝ 3 F₂ 0‖ ≤ B_F) :
    let _ := kahlerRiemannianBundle hτ₂
    let _ := kahlerSmoothRiemannianBundle hτ₂
    let _ : IsManifold 𝓘(ℝ, Fin n → ℂ) 2 W := IsManifold.of_le (m := 2) (n := ∞) (by simp)
    let S₂ : C^∞⟮𝓘(ℝ, Fin n → ℂ), W; 𝓘(ℝ, ℝ), ℝ⟯ :=
      ⟨calabiSChart hσ₂ hτ₂, contMDiff_calabiSChart hσ₂ hτ₂⟩;
    -(calabiLaplaceC1 n C_ell C_geom B_F * calabiSChart hσ₂ hτ₂ w₀ +
        calabiLaplaceC2 n C_ell C_geom B_F) ≤
      TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Fin n → ℂ) S₂ w₀ := by
  let _ := kahlerRiemannianBundle hτ₂
  let _ := kahlerSmoothRiemannianBundle hτ₂
  let _ : IsManifold 𝓘(ℝ, Fin n → ℂ) 2 W := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let S₂ : C^∞⟮𝓘(ℝ, Fin n → ℂ), W; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨calabiSChart hσ₂ hτ₂, contMDiff_calabiSChart hσ₂ hτ₂⟩
  dsimp only
  have hCell_pos : 0 < C_ell := lt_of_lt_of_le zero_lt_one hCell_ge1
  have hinv_lam_le (j : Fin n) : (lam j)⁻¹ ≤ C_ell := by
    rw [inv_le_comm₀ (hlam_pos j) hCell_pos]; exact (hlam_bd j).1
  have hnorm_inv_lam (j : Fin n) : ‖((lam j : ℂ)⁻¹)‖ ≤ C_ell := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (hlam_pos j).le]
    exact hinv_lam_le j
  let D : (Fin n → ℂ) → Fin n → Fin n → Fin n → ℂ := fun u k c b ↦
    chrExt τ₂ u k c b - chrExt σ₂ u k c b
  let S₀ : ℝ := calabiSChart hσ₂ hτ₂ w₀
  have hS₀_nn : 0 ≤ S₀ := calabiSChart_nonneg hσ₂ hτ₂ w₀
  have hD_eq (k c b : Fin n) : D 0 k c b = calabiTensorD hσ₂ hτ₂ w₀ k c b := by
    rw [calabiTensorD_eq_chrExt_sub hσ₂ hτ₂ w₀ k c b, hw₀]
  have hchrσ0 (a d e : Fin n) : chrExt σ₂ 0 a d e = 0 := by simp [chrExt_def, hdelH]
  have hchrτ0 (a d e : Fin n) : chrExt τ₂ 0 a d e = D 0 a d e := by
    simp [D, hchrσ0]
  have hD_norm_le (k c b : Fin n) : ‖D 0 k c b‖ ≤ C_ell ^ 2 * Real.sqrt S₀ := by
    have hS0_diag : S₀ = ∑ k' : Fin n, ∑ c' : Fin n, ∑ b' : Fin n,
        lam k' * (lam c')⁻¹ * (lam b')⁻¹ * ‖D 0 k' c' b'‖ ^ 2 := by
      simp only [S₀, calabiSChart_def, hHt0, calabiInner_self_re_diagonal hlam_pos, hD_eq]
    have hterm_le : lam k * (lam c)⁻¹ * (lam b)⁻¹ * ‖D 0 k c b‖ ^ 2 ≤ S₀ := by
      rw [hS0_diag]
      refine (Finset.single_le_sum (f := fun b' ↦
          lam k * (lam c)⁻¹ * (lam b')⁻¹ * ‖D 0 k c b'‖ ^ 2)
        (fun b' _ ↦ by have := hlam_pos k; have := hlam_pos c; have := hlam_pos b'; positivity)
        (Finset.mem_univ b)).trans ?_
      refine (Finset.single_le_sum (f := fun c' ↦ ∑ b' : Fin n,
          lam k * (lam c')⁻¹ * (lam b')⁻¹ * ‖D 0 k c' b'‖ ^ 2)
        (fun c' _ ↦ Finset.sum_nonneg fun b' _ ↦ by
          have := hlam_pos k; have := hlam_pos c'; have := hlam_pos b'; positivity)
        (Finset.mem_univ c)).trans ?_
      exact Finset.single_le_sum (f := fun k' ↦ ∑ c' : Fin n, ∑ b' : Fin n,
          lam k' * (lam c')⁻¹ * (lam b')⁻¹ * ‖D 0 k' c' b'‖ ^ 2)
        (fun k' _ ↦ Finset.sum_nonneg fun c' _ ↦ Finset.sum_nonneg fun b' _ ↦ by
          have := hlam_pos k'; have := hlam_pos c'; have := hlam_pos b'; positivity)
        (Finset.mem_univ k)
    have hw_inv : (lam k)⁻¹ * lam c * lam b ≤ C_ell ^ 4 := by
      have h3 : (lam k)⁻¹ * lam c * lam b ≤ C_ell * C_ell * C_ell :=
        mul_le_mul (mul_le_mul (hinv_lam_le k) (hlam_bd c).2 (hlam_pos c).le hCell_pos.le)
          (hlam_bd b).2 (hlam_pos b).le (by positivity)
      have h4 : C_ell * C_ell * C_ell ≤ C_ell ^ 4 := by
        calc C_ell * C_ell * C_ell = C_ell ^ 3 * 1 := by ring
          _ ≤ C_ell ^ 3 * C_ell := mul_le_mul_of_nonneg_left hCell_ge1 (by positivity)
          _ = C_ell ^ 4 := by ring
      linarith
    have hsq : ‖D 0 k c b‖ ^ 2 ≤ (C_ell ^ 2 * Real.sqrt S₀) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hS₀_nn]
      have hid : ‖D 0 k c b‖ ^ 2 =
          ((lam k)⁻¹ * lam c * lam b) * (lam k * (lam c)⁻¹ * (lam b)⁻¹ * ‖D 0 k c b‖ ^ 2) := by
        have hk := (hlam_pos k).ne'; have hc := (hlam_pos c).ne'; have hb := (hlam_pos b).ne'
        field_simp [hk, hc, hb]
      rw [hid]
      have h1 : ((lam k)⁻¹ * lam c * lam b) *
          (lam k * (lam c)⁻¹ * (lam b)⁻¹ * ‖D 0 k c b‖ ^ 2) ≤ C_ell ^ 4 * S₀ :=
        mul_le_mul hw_inv hterm_le (by
          have := hlam_pos k; have := hlam_pos c; have := hlam_pos b; positivity) (by positivity)
      linarith
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt
  let R₀ : ℝ := B_F + (n : ℝ) * C_geom
  have hR₀_nn : 0 ≤ R₀ := by positivity
  have hF₂_c3 : ContDiffAt ℝ 3 (fun u ↦ (F₂ u : ℂ)) 0 :=
    (Complex.ofRealCLM.contDiff (n := (3 : ℕ∞ω))).contDiffAt.comp 0 hF₂_cd
  have hF₂_c2 : ContDiffAt ℝ 2 (fun u ↦ (F₂ u : ℂ)) 0 := hF₂_c3.of_le (by norm_num)
  have hbarGσ_bd (k c b q : Fin n) :
      ‖wirtDelBar (fun u ↦ chrExt σ₂ u k c b) 0 q‖ ≤ C_geom := by
    rw [wirtDelBar_chrExt_at_normal hw₀ hH0 hdelH k c b q]
    have hcd : ContDiffAt ℝ 2 (fun v ↦ extZero (hermMat σ₂) v k b) 0 := by
      rw [← hw₀]; exact (contDiffAt_extZero_hermMat_entry σ₂ w₀ k b).of_le (by simp)
    exact (norm_wirtDelBar_wirtDel_le hcd c q).trans (hH_d2 k b)
  have hdelbarGσ_bd (k c b q p : Fin n) :
      ‖wirtDel (fun w ↦ wirtDelBar (fun u ↦ chrExt σ₂ u k c b) w q) 0 p‖ ≤ C_geom := by
    rw [wirtDel_wirtDelBar_chrExt_at_normal hw₀ hσ₂ hH0 hdelH hdelBarH k c b q p]
    have hcd : ContDiffAt ℝ 3 (fun v ↦ extZero (hermMat σ₂) v k b) 0 := by
      rw [← hw₀]; exact (contDiffAt_extZero_hermMat_entry σ₂ w₀ k b).of_le (by simp)
    exact (norm_wirtDel_wirtDelBar_wirtDel_le hcd c q p).trans (hH_d3 k b)
  have hrTarget_bd (l b : Fin n) : ‖rTarget σ₂ F₂ 0 l b‖ ≤ R₀ := by
    rw [rTarget_apply]
    have h1 : ‖wirtDelBar (fun u ↦ wirtDel (fun v ↦ (F₂ v : ℂ)) u b) 0 l‖ ≤ B_F :=
      (norm_wirtDelBar_wirtDel_le hF₂_c2 b l).trans
        ((norm_iteratedFDeriv_ofReal_le (hF₂_cd.of_le (by norm_num))).trans hF_d2)
    have h2 : ‖∑ p : Fin n, wirtDelBar (fun u ↦ chrExt σ₂ u p b p) 0 l‖ ≤ (n : ℝ) * C_geom :=
      (norm_sum_le _ _).trans (by
        calc ∑ p : Fin n, ‖wirtDelBar (fun u ↦ chrExt σ₂ u p b p) 0 l‖
            ≤ ∑ _p : Fin n, C_geom := Finset.sum_le_sum fun p _ ↦ hbarGσ_bd p b p l
          _ = (n : ℝ) * C_geom := by simp)
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hdel_rTarget_bd (l b c : Fin n) : ‖wirtDel (fun u ↦ rTarget σ₂ F₂ u l b) 0 c‖ ≤ R₀ := by
    have hd1 : DifferentiableAt ℝ
        (fun u ↦ wirtDelBar (fun v ↦ wirtDel (fun x ↦ (F₂ x : ℂ)) v b) u l) 0 :=
      (contDiffAt_wirtDelBar (k := 1) (contDiffAt_wirtDel (k := 2) hF₂_c3 b) l).differentiableAt
        (by simp)
    have hd2 (p : Fin n) : DifferentiableAt ℝ
        (fun u ↦ wirtDelBar (fun v ↦ chrExt σ₂ v p b p) u l) 0 := by
      rw [← hw₀]
      exact (contDiffAt_wirtDelBar (k := ∞) (contDiffAt_chrExt hσ₂ w₀ p b p) l).differentiableAt
        (by simp)
    have hrT_fun : (fun u ↦ rTarget σ₂ F₂ u l b) =
        fun u ↦ wirtDelBar (fun v ↦ wirtDel (fun x ↦ (F₂ x : ℂ)) v b) u l +
          ∑ p : Fin n, wirtDelBar (fun v ↦ chrExt σ₂ v p b p) u l := by
      funext u; exact rTarget_apply _ _ _ _ _
    rw [hrT_fun]
    rw [wirtDel_add hd1 (DifferentiableAt.fun_sum fun p _ ↦ hd2 p) c,
      wirtDel_sum Finset.univ (fun p _ ↦ hd2 p)]
    have h1 : ‖wirtDel (fun u ↦ wirtDelBar (fun v ↦ wirtDel (fun x ↦ (F₂ x : ℂ)) v b) u l) 0 c‖ ≤
        B_F :=
      (norm_wirtDel_wirtDelBar_wirtDel_le hF₂_c3 b l c).trans
        ((norm_iteratedFDeriv_ofReal_le hF₂_cd).trans hF_d3)
    have h2 : ‖∑ p : Fin n, wirtDel (fun u ↦ wirtDelBar (fun v ↦ chrExt σ₂ v p b p) u l) 0 c‖ ≤
        (n : ℝ) * C_geom :=
      (norm_sum_le _ _).trans (by
        calc ∑ p : Fin n, ‖wirtDel (fun u ↦ wirtDelBar (fun v ↦ chrExt σ₂ v p b p) u l) 0 c‖
            ≤ ∑ _p : Fin n, C_geom := Finset.sum_le_sum fun p _ ↦ hdelbarGσ_bd p b p l c
          _ = (n : ℝ) * C_geom := by simp)
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  let Z : Fin n → Fin n → Fin n → ℂ := fun k c b ↦
    ∑ p : Fin n, ((lam p : ℂ)⁻¹) *
      (covDel τ₂ (covDelBar D p) p 0 k c b + covDelBar (covDel τ₂ D p) p 0 k c b)
  let D_bd : ℝ := C_ell ^ 2 * Real.sqrt S₀
  have hD_bd_nn : 0 ≤ D_bd := by positivity
  let A₀ : ℝ := 2 * C_ell * R₀ + 2 * (n : ℝ) * C_ell * C_geom
  let A₁ : ℝ := (5 * (n : ℝ) * C_ell * R₀ + 6 * (n : ℝ) ^ 2 * C_ell * C_geom) * C_ell ^ 2
  have hZ_bd (k c b : Fin n) : ‖Z k c b‖ ≤ A₀ + A₁ * Real.sqrt S₀ := by
    have hD_c2 (a d e : Fin n) : ContDiffAt ℝ 2 (fun u ↦ D u a d e) 0 := by
      rw [← hw₀]
      exact ((contDiffAt_chrExt hτ₂ w₀ a d e).sub (contDiffAt_chrExt hσ₂ w₀ a d e)).of_le (by simp)
    have hZ_split : Z k c b =
        2 * (∑ p : Fin n, ((lam p : ℂ)⁻¹) * covDel τ₂ (covDelBar (chrExt τ₂) p) p 0 k c b) -
        2 * (∑ p : Fin n, ((lam p : ℂ)⁻¹) * covDel τ₂ (covDelBar (chrExt σ₂) p) p 0 k c b) +
        (∑ m : Fin n, (∑ p : Fin n, ((lam p : ℂ)⁻¹) *
            wirtDelBar (fun u ↦ chrExt τ₂ u k p m) 0 p) * D 0 m c b) -
        (∑ m : Fin n, (∑ p : Fin n, ((lam p : ℂ)⁻¹) *
            wirtDelBar (fun u ↦ chrExt τ₂ u m p c) 0 p) * D 0 k m b) -
        (∑ m : Fin n, (∑ p : Fin n, ((lam p : ℂ)⁻¹) *
            wirtDelBar (fun u ↦ chrExt τ₂ u m p b) 0 p) * D 0 k c m) := by
      have hterm (p : Fin n) :
          covDel τ₂ (covDelBar D p) p 0 k c b + covDelBar (covDel τ₂ D p) p 0 k c b =
            2 * covDel τ₂ (covDelBar (chrExt τ₂) p) p 0 k c b -
            2 * covDel τ₂ (covDelBar (chrExt σ₂) p) p 0 k c b +
            (∑ m : Fin n, wirtDelBar (fun u ↦ chrExt τ₂ u k p m) 0 p * D 0 m c b) -
            (∑ m : Fin n, wirtDelBar (fun u ↦ chrExt τ₂ u m p c) 0 p * D 0 k m b) -
            ∑ m : Fin n, wirtDelBar (fun u ↦ chrExt τ₂ u m p b) 0 p * D 0 k c m := by
        have hcomm := covDelBar_covDel_sub hτ₂ (z := w₀)
          (fun a d e ↦ by rw [hw₀]; exact hD_c2 a d e)
          p k c b
        rw [hw₀] at hcomm
        have hcd_eq : covDel τ₂ (covDelBar D p) p 0 k c b =
            covDel τ₂ (covDelBar (chrExt τ₂) p) p 0 k c b -
              covDel τ₂ (covDelBar (chrExt σ₂) p) p 0 k c b := by
          have hbar_ev (a d e : Fin n) : (fun u ↦ covDelBar D p u a d e) =ᶠ[nhds 0]
              fun u ↦ covDelBar (chrExt τ₂) p u a d e - covDelBar (chrExt σ₂) p u a d e := by
            filter_upwards [W.isOpen.mem_nhds (hw₀ ▸ w₀.2)] with u hu
            exact covDelBar_sub
              (fun r s t ↦ (contDiffAt_chrExt hτ₂ ⟨u, hu⟩ r s t).differentiableAt (by simp))
              (fun r s t ↦ (contDiffAt_chrExt hσ₂ ⟨u, hu⟩ r s t).differentiableAt (by simp))
              p a d e
          have hbar_at (a d e : Fin n) :
              covDelBar D p 0 a d e =
                covDelBar (chrExt τ₂) p 0 a d e - covDelBar (chrExt σ₂) p 0 a d e :=
            (hbar_ev a d e).self_of_nhds
          have hdel_eq : wirtDel (fun u ↦ covDelBar D p u k c b) 0 p =
              wirtDel (fun u ↦ covDelBar (chrExt τ₂) p u k c b -
                covDelBar (chrExt σ₂) p u k c b) 0 p :=
            wirtDel_congr_of_eventuallyEq (hbar_ev k c b) p
          have hdτ (a d e : Fin n) :
              DifferentiableAt ℝ (fun u ↦ covDelBar (chrExt τ₂) p u a d e) 0 := by
            rw [← hw₀]
            exact (contDiffAt_covDelBar (contDiffAt_chrExt hτ₂ w₀) p a d e).differentiableAt
              (by simp)
          have hdσ (a d e : Fin n) :
              DifferentiableAt ℝ (fun u ↦ covDelBar (chrExt σ₂) p u a d e) 0 := by
            rw [← hw₀]
            exact (contDiffAt_covDelBar (contDiffAt_chrExt hσ₂ w₀) p a d e).differentiableAt
              (by simp)
          simp only [covDel_def]
          rw [hdel_eq, wirtDel_sub (hdτ k c b) (hdσ k c b) p]
          simp_rw [hbar_at, mul_sub, Finset.sum_sub_distrib]
          ring
        linear_combination hcomm + 2 * hcd_eq
      dsimp only [Z]
      simp_rw [hterm, mul_sub, mul_add, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
      have hsw (f : Fin n → Fin n → ℂ) (g : Fin n → ℂ) :
          (∑ p : Fin n, (lam p : ℂ)⁻¹ * ∑ m : Fin n, f p m * g m) =
          ∑ m : Fin n, (∑ p : Fin n, (lam p : ℂ)⁻¹ * f p m) * g m := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
      rw [hsw, hsw, hsw]
      have h2f (f : Fin n → ℂ) : (∑ p : Fin n, (lam p : ℂ)⁻¹ * (2 * f p)) =
          2 * ∑ p : Fin n, (lam p : ℂ)⁻¹ * f p := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by ring
      rw [h2f, h2f]
    have hP1 : ‖∑ p : Fin n, ((lam p : ℂ)⁻¹) * covDel τ₂ (covDelBar (chrExt τ₂) p) p 0 k c b‖ ≤
        C_ell * (R₀ + (n : ℝ) * D_bd * R₀) := by
      rw [sum_inv_covDel_wirtDelBar_chrExt_at_normal hw₀ hσ₂ hτ₂ hlam_pos hHt0 hdelH hMA k c b,
        norm_mul]
      have hsub : ‖wirtDel (fun u ↦ rTarget σ₂ F₂ u k b) 0 c -
          ∑ m : Fin n, calabiTensorD hσ₂ hτ₂ w₀ m c b * rTarget σ₂ F₂ 0 k m‖ ≤
          R₀ + (n : ℝ) * D_bd * R₀ := by
        refine (norm_sub_le _ _).trans (add_le_add (hdel_rTarget_bd k b c) ?_)
        refine (norm_sum_le _ _).trans ?_
        calc ∑ m : Fin n, ‖calabiTensorD hσ₂ hτ₂ w₀ m c b * rTarget σ₂ F₂ 0 k m‖
            ≤ ∑ _m : Fin n, (D_bd * R₀) := Finset.sum_le_sum fun m _ ↦ by
              rw [norm_mul, ← hD_eq]
              exact mul_le_mul (hD_norm_le m c b) (hrTarget_bd k m) (norm_nonneg _) hD_bd_nn
          _ = (n : ℝ) * D_bd * R₀ := by simp; ring
      exact mul_le_mul (hnorm_inv_lam k) hsub (norm_nonneg _) hCell_pos.le
    have hP2 : ‖∑ p : Fin n, ((lam p : ℂ)⁻¹) * covDel τ₂ (covDelBar (chrExt σ₂) p) p 0 k c b‖ ≤
        (n : ℝ) * C_ell * (C_geom + 3 * (n : ℝ) * D_bd * C_geom) := by
      refine (norm_sum_le _ _).trans ?_
      have hp (p : Fin n) :
          ‖((lam p : ℂ)⁻¹) * covDel τ₂ (covDelBar (chrExt σ₂) p) p 0 k c b‖ ≤
            C_ell * (C_geom + 3 * (n : ℝ) * D_bd * C_geom) := by
        rw [norm_mul]
        have hcov : ‖covDel τ₂ (covDelBar (chrExt σ₂) p) p 0 k c b‖ ≤
            C_geom + 3 * (n : ℝ) * D_bd * C_geom := by
          simp only [covDel_def, covDelBar_def]
          have hsum_bd (f1 f2 : Fin n → ℂ) (hf1 : ∀ m, ‖f1 m‖ ≤ D_bd)
              (hf2 : ∀ m, ‖f2 m‖ ≤ C_geom) :
              ‖∑ m : Fin n, f1 m * f2 m‖ ≤ (n : ℝ) * D_bd * C_geom :=
            (norm_sum_le _ _).trans (by
              calc ∑ m : Fin n, ‖f1 m * f2 m‖
                  ≤ ∑ _m : Fin n, (D_bd * C_geom) := Finset.sum_le_sum fun m _ ↦ by
                    rw [norm_mul]; exact mul_le_mul (hf1 m) (hf2 m) (norm_nonneg _) hD_bd_nn
                _ = (n : ℝ) * D_bd * C_geom := by simp; ring)
          have h1 := hdelbarGσ_bd k c b p p
          have h2 := hsum_bd (fun m ↦ chrExt τ₂ 0 k p m)
            (fun m ↦ wirtDelBar (fun u ↦ chrExt σ₂ u m c b) 0 p)
            (fun m ↦ by rw [hchrτ0]; exact hD_norm_le k p m) (fun m ↦ hbarGσ_bd m c b p)
          have h3 := hsum_bd (fun m ↦ chrExt τ₂ 0 m p c)
            (fun m ↦ wirtDelBar (fun u ↦ chrExt σ₂ u k m b) 0 p)
            (fun m ↦ by rw [hchrτ0]; exact hD_norm_le m p c) (fun m ↦ hbarGσ_bd k m b p)
          have h4 := hsum_bd (fun m ↦ chrExt τ₂ 0 m p b)
            (fun m ↦ wirtDelBar (fun u ↦ chrExt σ₂ u k c m) 0 p)
            (fun m ↦ by rw [hchrτ0]; exact hD_norm_le m p b) (fun m ↦ hbarGσ_bd k c m p)
          have ht1 := norm_sub_le
            (wirtDel (fun u ↦ wirtDelBar (fun v ↦ chrExt σ₂ v k c b) u p) 0 p +
              (∑ m, chrExt τ₂ 0 k p m * wirtDelBar (fun u ↦ chrExt σ₂ u m c b) 0 p) -
              ∑ m, chrExt τ₂ 0 m p c * wirtDelBar (fun u ↦ chrExt σ₂ u k m b) 0 p)
            (∑ m, chrExt τ₂ 0 m p b * wirtDelBar (fun u ↦ chrExt σ₂ u k c m) 0 p)
          have ht2 := norm_sub_le
            (wirtDel (fun u ↦ wirtDelBar (fun v ↦ chrExt σ₂ v k c b) u p) 0 p +
              ∑ m, chrExt τ₂ 0 k p m * wirtDelBar (fun u ↦ chrExt σ₂ u m c b) 0 p)
            (∑ m, chrExt τ₂ 0 m p c * wirtDelBar (fun u ↦ chrExt σ₂ u k m b) 0 p)
          have ht3 := norm_add_le
            (wirtDel (fun u ↦ wirtDelBar (fun v ↦ chrExt σ₂ v k c b) u p) 0 p)
            (∑ m, chrExt τ₂ 0 k p m * wirtDelBar (fun u ↦ chrExt σ₂ u m c b) 0 p)
          linarith
        exact mul_le_mul (hnorm_inv_lam p) hcov (norm_nonneg _) hCell_pos.le
      calc ∑ p : Fin n, ‖((lam p : ℂ)⁻¹) * covDel τ₂ (covDelBar (chrExt σ₂) p) p 0 k c b‖
          ≤ ∑ _p : Fin n, (C_ell * (C_geom + 3 * (n : ℝ) * D_bd * C_geom)) :=
            Finset.sum_le_sum fun p _ ↦ hp p
        _ = (n : ℝ) * C_ell * (C_geom + 3 * (n : ℝ) * D_bd * C_geom) := by simp; ring
    have hP3 (idx1 idx2 : Fin n → Fin n) (Darg : Fin n → ℂ)
        (hDarg : ∀ m, ‖Darg m‖ ≤ D_bd) :
        ‖∑ m : Fin n, (∑ p : Fin n, ((lam p : ℂ)⁻¹) *
            wirtDelBar (fun u ↦ chrExt τ₂ u (idx1 m) p (idx2 m)) 0 p) * Darg m‖ ≤
          (n : ℝ) * C_ell * R₀ * D_bd := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ m : Fin n, ‖(∑ p : Fin n, ((lam p : ℂ)⁻¹) *
              wirtDelBar (fun u ↦ chrExt τ₂ u (idx1 m) p (idx2 m)) 0 p) * Darg m‖
          ≤ ∑ _m : Fin n, (C_ell * R₀ * D_bd) := Finset.sum_le_sum fun m _ ↦ by
            rw [sum_inv_wirtDelBar_chrExt_at_normal hw₀ hσ₂ hτ₂ hlam_pos hHt0 hMA
              (idx1 m) (idx2 m), norm_mul, norm_mul]
            exact mul_le_mul
              (mul_le_mul (hnorm_inv_lam (idx1 m)) (hrTarget_bd (idx1 m) (idx2 m))
                (norm_nonneg _) hCell_pos.le)
              (hDarg m) (norm_nonneg _) (by positivity)
        _ = (n : ℝ) * C_ell * R₀ * D_bd := by simp; ring
    have hP3a := hP3 (fun _ ↦ k) (fun m ↦ m) (fun m ↦ D 0 m c b) (fun m ↦ hD_norm_le m c b)
    have hP3b := hP3 (fun m ↦ m) (fun _ ↦ c) (fun m ↦ D 0 k m b) (fun m ↦ hD_norm_le k m b)
    have hP3c := hP3 (fun m ↦ m) (fun _ ↦ b) (fun m ↦ D 0 k c m) (fun m ↦ hD_norm_le k c m)
    rw [hZ_split]
    have hsub_add (a b c d e : ℂ) : ‖a - b + c - d - e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
      have h1 := norm_sub_le (a - b + c - d) e
      have h2 := norm_sub_le (a - b + c) d
      have h3 := norm_add_le (a - b) c
      have h4 := norm_sub_le a b
      linarith
    have htr := hsub_add
      (2 * (∑ p : Fin n, ((lam p : ℂ)⁻¹) * covDel τ₂ (covDelBar (chrExt τ₂) p) p 0 k c b))
      (2 * (∑ p : Fin n, ((lam p : ℂ)⁻¹) * covDel τ₂ (covDelBar (chrExt σ₂) p) p 0 k c b))
      (∑ m : Fin n, (∑ p : Fin n, ((lam p : ℂ)⁻¹) *
        wirtDelBar (fun u ↦ chrExt τ₂ u k p m) 0 p) * D 0 m c b)
      (∑ m : Fin n, (∑ p : Fin n, ((lam p : ℂ)⁻¹) *
        wirtDelBar (fun u ↦ chrExt τ₂ u m p c) 0 p) * D 0 k m b)
      (∑ m : Fin n, (∑ p : Fin n, ((lam p : ℂ)⁻¹) *
        wirtDelBar (fun u ↦ chrExt τ₂ u m p b) 0 p) * D 0 k c m)
    have hn2 (x : ℂ) : ‖(2 : ℂ) * x‖ = 2 * ‖x‖ := by simp
    rw [hn2, hn2] at htr
    dsimp only [A₀, A₁, D_bd] at hP1 hP2 hP3a hP3b hP3c ⊢
    linarith
  -- Assemble the Laplacian lower bound from the pointwise Bochner inequality
  rw [laplaceBeltrami_eq_four_mul_sum_inv_hermMat hτ₂ S₂ w₀,
    inv_hermMat_eq_diagonal_of_eq_diagonal hlam_pos hHt0, hw₀]
  have hdiag_sum :
      (∑ a : Fin n, ∑ b : Fin n, Matrix.diagonal (fun j ↦ (lam j : ℂ)⁻¹) b a *
          wirtDelBar (fun w ↦ wirtDel (fun u ↦ (extZero (F := ℝ) (S₂ : W → ℝ) u : ℂ)) w b) 0 a).re =
        ∑ p : Fin n, (lam p)⁻¹ *
          (wirtDelBar (fun w ↦ wirtDel (fun u ↦ (extZero (F := ℝ) (S₂ : W → ℝ) u : ℂ)) w p)
            0 p).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  rw [hdiag_sum]
  have hboch : (calabiInner (hermMat τ₂ w₀) (D 0) Z).re ≤
      ∑ p : Fin n, (lam p)⁻¹ *
        (wirtDelBar (fun w ↦ wirtDel (fun u ↦ (extZero (F := ℝ) (S₂ : W → ℝ) u : ℂ)) w p)
          0 p).re := by
    have hlin : (calabiInner (hermMat τ₂ w₀) (D 0) Z).re =
        ∑ p : Fin n, (lam p)⁻¹ *
          (calabiInner (hermMat τ₂ w₀) (D 0)
            (fun k c b ↦ covDel τ₂ (covDelBar D p) p 0 k c b +
              covDelBar (covDel τ₂ D p) p 0 k c b)).re := by
      rw [hHt0, calabiInner_diagonal hlam_pos]
      have hpull :
          (∑ k : Fin n, ∑ c : Fin n, ∑ b : Fin n,
            (lam k : ℂ) * (lam c : ℂ)⁻¹ * (lam b : ℂ)⁻¹ * star (D 0 k c b) * Z k c b) =
          ∑ p : Fin n, ((lam p : ℂ)⁻¹) *
            calabiInner (Matrix.diagonal fun j ↦ (lam j : ℂ)) (D 0)
              (fun k c b ↦ covDel τ₂ (covDelBar D p) p 0 k c b +
                covDelBar (covDel τ₂ D p) p 0 k c b) := by
        simp_rw [calabiInner_diagonal hlam_pos, Z, Finset.mul_sum]
        calc (∑ k, ∑ c, ∑ b, ∑ p, (lam k : ℂ) * (lam c : ℂ)⁻¹ * (lam b : ℂ)⁻¹ * star (D 0 k c b) *
                ((lam p : ℂ)⁻¹ * (covDel τ₂ (covDelBar D p) p 0 k c b +
                  covDelBar (covDel τ₂ D p) p 0 k c b)))
            = ∑ k, ∑ c, ∑ p, ∑ b, (lam k : ℂ) * (lam c : ℂ)⁻¹ * (lam b : ℂ)⁻¹ * star (D 0 k c b) *
                ((lam p : ℂ)⁻¹ * (covDel τ₂ (covDelBar D p) p 0 k c b +
                  covDelBar (covDel τ₂ D p) p 0 k c b)) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ k, ∑ p, ∑ c, ∑ b, (lam k : ℂ) * (lam c : ℂ)⁻¹ * (lam b : ℂ)⁻¹ * star (D 0 k c b) *
                ((lam p : ℂ)⁻¹ * (covDel τ₂ (covDelBar D p) p 0 k c b +
                  covDelBar (covDel τ₂ D p) p 0 k c b)) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ p, ∑ k, ∑ c, ∑ b, (lam p : ℂ)⁻¹ * ((lam k : ℂ) * (lam c : ℂ)⁻¹ * (lam b : ℂ)⁻¹ *
                star (D 0 k c b) * (covDel τ₂ (covDelBar D p) p 0 k c b +
                  covDelBar (covDel τ₂ D p) p 0 k c b)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpull, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
    rw [hlin]
    refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (hlam_pos p).le)
    have hpt := wirtDelBar_wirtDel_calabiS_ge hσ₂ hτ₂ w₀ p
    dsimp only at hpt
    rw [hw₀] at hpt
    exact hpt
  have hinner_ge :
      -((n : ℝ) ^ 3 * C_ell ^ 5 * (A₁ + A₀) * S₀ + (n : ℝ) ^ 3 * C_ell ^ 5 * A₀) ≤
        (calabiInner (hermMat τ₂ w₀) (D 0) Z).re := by
    rw [hHt0, calabiInner_diagonal hlam_pos, Complex.re_sum]
    have hA₀_nn : 0 ≤ A₀ := by positivity
    have hA₁_nn : 0 ≤ A₁ := by positivity
    have hsqrt_le : Real.sqrt S₀ ≤ S₀ + 1 := by
      nlinarith [sq_nonneg (Real.sqrt S₀ - 1), Real.sq_sqrt hS₀_nn, Real.sqrt_nonneg S₀]
    have hterm_ge (k c b : Fin n) :
        -(C_ell ^ 5 * (A₁ + A₀) * S₀ + C_ell ^ 5 * A₀) ≤
          ((lam k : ℂ) * (lam c : ℂ)⁻¹ * (lam b : ℂ)⁻¹ * star (D 0 k c b) * Z k c b).re := by
      have hw_le : lam k * (lam c)⁻¹ * (lam b)⁻¹ ≤ C_ell ^ 3 := by
        have h := mul_le_mul (mul_le_mul (hlam_bd k).2 (hinv_lam_le c)
          (inv_nonneg.mpr (hlam_pos c).le) hCell_pos.le)
          (hinv_lam_le b) (inv_nonneg.mpr (hlam_pos b).le) (by positivity)
        linarith
      have hw_nn : 0 ≤ lam k * (lam c)⁻¹ * (lam b)⁻¹ := by
        have := hlam_pos k; have := hlam_pos c; have := hlam_pos b; positivity
      have hre_eq : ((lam k : ℂ) * (lam c : ℂ)⁻¹ * (lam b : ℂ)⁻¹ * star (D 0 k c b) * Z k c b).re =
          (lam k * (lam c)⁻¹ * (lam b)⁻¹) * (star (D 0 k c b) * Z k c b).re := by
        rw [mul_assoc ((lam k : ℂ) * (lam c : ℂ)⁻¹ * (lam b : ℂ)⁻¹),
          ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
          ← Complex.ofReal_mul, Complex.re_ofReal_mul]
      rw [hre_eq]
      have habs : |(star (D 0 k c b) * Z k c b).re| ≤
          (C_ell ^ 2 * Real.sqrt S₀) * (A₀ + A₁ * Real.sqrt S₀) :=
        (Complex.abs_re_le_norm _).trans (by
          rw [norm_mul, norm_star]
          exact mul_le_mul (hD_norm_le k c b) (hZ_bd k c b) (norm_nonneg _) (by positivity))
      have hneg : -((C_ell ^ 2 * Real.sqrt S₀) * (A₀ + A₁ * Real.sqrt S₀)) ≤
          (star (D 0 k c b) * Z k c b).re :=
        (neg_le_neg habs).trans (neg_abs_le _)
      have hprod : -(C_ell ^ 3 * ((C_ell ^ 2 * Real.sqrt S₀) * (A₀ + A₁ * Real.sqrt S₀))) ≤
          (lam k * (lam c)⁻¹ * (lam b)⁻¹) * (star (D 0 k c b) * Z k c b).re := by
        have h1 : (lam k * (lam c)⁻¹ * (lam b)⁻¹) *
            (-((C_ell ^ 2 * Real.sqrt S₀) * (A₀ + A₁ * Real.sqrt S₀))) ≤
            (lam k * (lam c)⁻¹ * (lam b)⁻¹) * (star (D 0 k c b) * Z k c b).re :=
          mul_le_mul_of_nonneg_left hneg hw_nn
        have h2 : (lam k * (lam c)⁻¹ * (lam b)⁻¹) *
            ((C_ell ^ 2 * Real.sqrt S₀) * (A₀ + A₁ * Real.sqrt S₀)) ≤
            C_ell ^ 3 * ((C_ell ^ 2 * Real.sqrt S₀) * (A₀ + A₁ * Real.sqrt S₀)) :=
          mul_le_mul_of_nonneg_right hw_le (by positivity)
        linarith
      have hsq : Real.sqrt S₀ * Real.sqrt S₀ = S₀ := Real.mul_self_sqrt hS₀_nn
      have h5 : C_ell ^ 3 * ((C_ell ^ 2 * Real.sqrt S₀) * (A₀ + A₁ * Real.sqrt S₀)) =
          C_ell ^ 5 * A₀ * Real.sqrt S₀ + C_ell ^ 5 * A₁ * S₀ := by
        calc C_ell ^ 3 * ((C_ell ^ 2 * Real.sqrt S₀) * (A₀ + A₁ * Real.sqrt S₀))
            = C_ell ^ 5 * A₀ * Real.sqrt S₀ + C_ell ^ 5 * A₁ * (Real.sqrt S₀ * Real.sqrt S₀) := by
              ring
          _ = _ := by rw [hsq]
      nlinarith [mul_le_mul_of_nonneg_left hsqrt_le (show 0 ≤ C_ell ^ 5 * A₀ by positivity)]
    calc -((n : ℝ) ^ 3 * C_ell ^ 5 * (A₁ + A₀) * S₀ + (n : ℝ) ^ 3 * C_ell ^ 5 * A₀)
        = ∑ _k : Fin n, ∑ _c : Fin n, ∑ _b : Fin n,
            -(C_ell ^ 5 * (A₁ + A₀) * S₀ + C_ell ^ 5 * A₀) := by simp; ring
      _ ≤ ∑ k : Fin n, (∑ c : Fin n, ∑ b : Fin n,
            (lam k : ℂ) * (lam c : ℂ)⁻¹ * (lam b : ℂ)⁻¹ * star (D 0 k c b) * Z k c b).re := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [Complex.re_sum]
          refine Finset.sum_le_sum fun c _ ↦ ?_
          rw [Complex.re_sum]
          exact Finset.sum_le_sum fun b _ ↦ hterm_ge k c b
  have hC1_eq : calabiLaplaceC1 n C_ell C_geom B_F =
      4 * (n : ℝ) ^ 3 * C_ell ^ 5 * (A₁ + A₀) := rfl
  have hC2_eq : calabiLaplaceC2 n C_ell C_geom B_F =
      4 * (n : ℝ) ^ 3 * C_ell ^ 5 * A₀ := rfl
  rw [hC1_eq, hC2_eq]
  linarith

end NormalCoordThirdOrder

end TauCeti

end
