/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.YauSecondOrder

/-!
# Calabi Third-Order Tensor and Biholomorphic Invariant

This module defines the Christoffel difference tensor `D = Γ̃ - Γ` and the Calabi third-order
scalar invariant `S = ‖Γ̃ - Γ‖²_{g̃}` for a pair of Kähler forms `(σ, τ)` on a complex manifold `M`,
proves its biholomorphic invariance and smoothness, and computes `S` at simultaneous Kähler normal
coordinates.

## Main declarations

* `TauCeti.calabiInner`: pointwise Hermitian inner product `⟨X, Y⟩_H` on `(1, 2)`-tensors.
* `TauCeti.chrExt`: zero-extended Kähler Christoffel tensor on `Fin n → ℂ`.
* `TauCeti.calabiTensorD`, `TauCeti.calabiSChart`: chart-level Calabi tensor `D` and scalar `S`.
* `TauCeti.calabiSChart_mpullback_holo`: biholomorphic invariance of `calabiSChart`.
* `TauCeti.calabiS`, `TauCeti.calabiS_comp_holo`, `TauCeti.contMDiff_calabiS`: global smooth
  Calabi invariant `S : M → ℝ`.
* `TauCeti.calabiSChart_at_normal`: evaluation of `calabiSChart` at simultaneous normal
  coordinates, matching the coercive term in `laplaceBeltrami_kahlerTrace_ge_coercive`.
-/

public section

noncomputable section

open scoped Manifold ContDiff Matrix Topology ComplexConjugate ComplexOrder
open scoped TauCeti.ComplexManifold
open Set Filter TopologicalSpace Matrix

namespace TauCeti

/-! ### Part 1: Hermitian inner product on `(1, 2)`-tensors -/

section CalabiInnerProduct

variable {n : ℕ}

/-- Pointwise Hermitian inner product `⟨X, Y⟩_H` on complex `(1, 2)`-tensors `X^k_{c b}` induced
by an invertible Hermitian matrix `H`:
`⟨X, Y⟩_H = ∑ k l c c' b b', H_{l k} (H⁻¹)_{c c'} (H⁻¹)_{b b'} star(X^l_{c' b'}) Y^k_{c b}`. -/
def calabiInner (H : Matrix (Fin n) (Fin n) ℂ)
    (X Y : Fin n → Fin n → Fin n → ℂ) : ℂ :=
  ∑ k : Fin n, ∑ l : Fin n, ∑ c : Fin n, ∑ c' : Fin n, ∑ b : Fin n, ∑ b' : Fin n,
    H l k * H⁻¹ c c' * H⁻¹ b b' * star (X l c' b') * Y k c b

theorem calabiInner_def (H : Matrix (Fin n) (Fin n) ℂ)
    (X Y : Fin n → Fin n → Fin n → ℂ) :
    calabiInner H X Y =
      ∑ k : Fin n, ∑ l : Fin n, ∑ c : Fin n, ∑ c' : Fin n, ∑ b : Fin n, ∑ b' : Fin n,
        H l k * H⁻¹ c c' * H⁻¹ b b' * star (X l c' b') * Y k c b := by
  rw [calabiInner]

@[simp]
theorem calabiInner_zero_left (H : Matrix (Fin n) (Fin n) ℂ)
    (Y : Fin n → Fin n → Fin n → ℂ) :
    calabiInner H 0 Y = 0 := by
  simp [calabiInner]

@[simp]
theorem calabiInner_zero_right (H : Matrix (Fin n) (Fin n) ℂ)
    (X : Fin n → Fin n → Fin n → ℂ) :
    calabiInner H X 0 = 0 := by
  simp [calabiInner]

theorem calabiInner_add_left (H : Matrix (Fin n) (Fin n) ℂ)
    (X₁ X₂ Y : Fin n → Fin n → Fin n → ℂ) :
    calabiInner H (X₁ + X₂) Y = calabiInner H X₁ Y + calabiInner H X₂ Y := by
  simp only [calabiInner, Pi.add_apply, star_add, mul_add, add_mul, Finset.sum_add_distrib]

theorem calabiInner_add_right (H : Matrix (Fin n) (Fin n) ℂ)
    (X Y₁ Y₂ : Fin n → Fin n → Fin n → ℂ) :
    calabiInner H X (Y₁ + Y₂) = calabiInner H X Y₁ + calabiInner H X Y₂ := by
  simp only [calabiInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem calabiInner_sub_right (H : Matrix (Fin n) (Fin n) ℂ)
    (X Y₁ Y₂ : Fin n → Fin n → Fin n → ℂ) :
    calabiInner H X (Y₁ - Y₂) = calabiInner H X Y₁ - calabiInner H X Y₂ := by
  simp only [calabiInner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem calabiInner_smul_right (H : Matrix (Fin n) (Fin n) ℂ) (a : ℂ)
    (X Y : Fin n → Fin n → Fin n → ℂ) :
    calabiInner H X (fun k c b ↦ a * Y k c b) = a * calabiInner H X Y := by
  simp only [calabiInner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun c' _ ↦
    Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun b' _ ↦ by ring

/-- Conjugate symmetry of `calabiInner` for Hermitian `H`. -/
theorem star_calabiInner {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (X Y : Fin n → Fin n → Fin n → ℂ) :
    star (calabiInner H X Y) = calabiInner H Y X := by
  have hH_inv : H⁻¹.IsHermitian := by
    by_cases hdet : IsUnit H.det
    · have h1 : (H⁻¹)ᴴ * H = 1 := by
        calc (H⁻¹)ᴴ * H = (H⁻¹)ᴴ * Hᴴ := by rw [hH.eq]
          _ = (H * H⁻¹)ᴴ := (Matrix.conjTranspose_mul H H⁻¹).symm
          _ = 1 := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.conjTranspose_one]
      have h2 : H⁻¹ = (H⁻¹)ᴴ := by
        calc H⁻¹ = 1 * H⁻¹ := (Matrix.one_mul _).symm
          _ = ((H⁻¹)ᴴ * H) * H⁻¹ := by rw [h1]
          _ = (H⁻¹)ᴴ * (H * H⁻¹) := Matrix.mul_assoc _ _ _
          _ = (H⁻¹)ᴴ := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
      exact h2.symm
    · rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet]; exact Matrix.isHermitian_zero
  have hH_ent (a b : Fin n) : star (H a b) = H b a := by
    have := congrFun (congrFun hH.eq b) a; simpa [Matrix.conjTranspose_apply] using this
  have hHinv_ent (a b : Fin n) : star (H⁻¹ a b) = H⁻¹ b a := by
    have := congrFun (congrFun hH_inv.eq b) a; simpa [Matrix.conjTranspose_apply] using this
  simp only [calabiInner, star_sum, star_mul, star_star, hH_ent, hHinv_ent]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun b' _ ↦ by ring

/-- Explicit diagonal formula for `calabiInner`. -/
theorem calabiInner_diagonal {lam : Fin n → ℝ} (hlam : ∀ j, 0 < lam j)
    (X Y : Fin n → Fin n → Fin n → ℂ) :
    calabiInner (Matrix.diagonal fun j ↦ (lam j : ℂ)) X Y =
      ∑ k : Fin n, ∑ c : Fin n, ∑ b : Fin n,
        (lam k : ℂ) * (lam c : ℂ)⁻¹ * (lam b : ℂ)⁻¹ * star (X k c b) * Y k c b := by
  have hinv : (Matrix.diagonal fun j : Fin n ↦ (lam j : ℂ))⁻¹ =
      Matrix.diagonal fun j : Fin n ↦ (lam j : ℂ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hlam i).ne')]
    · simp [hij]
  rw [calabiInner, hinv]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : ∀ l : Fin n,
      (∑ c : Fin n, ∑ c' : Fin n, ∑ b : Fin n, ∑ b' : Fin n,
        Matrix.diagonal (fun j ↦ (lam j : ℂ)) l k *
          Matrix.diagonal (fun j ↦ (lam j : ℂ)⁻¹) c c' *
          Matrix.diagonal (fun j ↦ (lam j : ℂ)⁻¹) b b' *
          star (X l c' b') * Y k c b) =
      if l = k then ∑ c : Fin n, ∑ b : Fin n,
        (lam k : ℂ) * (lam c : ℂ)⁻¹ * (lam b : ℂ)⁻¹ * star (X k c b) * Y k c b else 0 := by
    intro l
    by_cases hlk : l = k
    · subst hlk
      simp only [↓reduceIte, Matrix.diagonal_apply_eq]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have h2 : ∀ c' : Fin n,
          (∑ b : Fin n, ∑ b' : Fin n,
            (lam l : ℂ) * Matrix.diagonal (fun j ↦ (lam j : ℂ)⁻¹) c c' *
              Matrix.diagonal (fun j ↦ (lam j : ℂ)⁻¹) b b' *
              star (X l c' b') * Y l c b) =
          if c' = c then ∑ b : Fin n,
            (lam l : ℂ) * (lam c : ℂ)⁻¹ * (lam b : ℂ)⁻¹ * star (X l c b) * Y l c b else 0 := by
        intro c'
        by_cases hcc : c' = c
        · subst hcc
          simp only [↓reduceIte, Matrix.diagonal_apply_eq]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have h3 : ∀ b' : Fin n,
              (lam l : ℂ) * (lam c' : ℂ)⁻¹ *
                Matrix.diagonal (fun j ↦ (lam j : ℂ)⁻¹) b b' *
                star (X l c' b') * Y l c' b =
              if b' = b then
                (lam l : ℂ) * (lam c' : ℂ)⁻¹ * (lam b : ℂ)⁻¹ * star (X l c' b) * Y l c' b
              else 0 := by
            intro b'
            by_cases hbb : b' = b
            · subst hbb; simp
            · simp [Matrix.diagonal_apply_ne _ (Ne.symm hbb), hbb]
          simp_rw [h3]; simp
        · simp only [hcc, ↓reduceIte, Matrix.diagonal_apply_ne _ (Ne.symm hcc), mul_zero, zero_mul,
            Finset.sum_const_zero]
      simp_rw [h2]; simp
    · simp only [hlk, ↓reduceIte, Matrix.diagonal_apply_ne _ hlk, zero_mul, Finset.sum_const_zero]
  simp_rw [h1]; simp

theorem calabiInner_self_re_diagonal {lam : Fin n → ℝ} (hlam : ∀ j, 0 < lam j)
    (X : Fin n → Fin n → Fin n → ℂ) :
    (calabiInner (Matrix.diagonal fun j ↦ (lam j : ℂ)) X X).re =
      ∑ k : Fin n, ∑ c : Fin n, ∑ b : Fin n,
        lam k * (lam c)⁻¹ * (lam b)⁻¹ * ‖X k c b‖ ^ 2 := by
  rw [calabiInner_diagonal hlam, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_assoc, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_inv, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-- Congruence / basis-change invariance of `calabiInner` under an invertible matrix `J`:
if `H_V = Jᴴ * H * J` and `X_V, Y_V` transform as `(1, 2)`-tensors by `J⁻¹ · (·) · J · J`, then
`calabiInner H_V X_V Y_V = calabiInner H X_U Y_U`. -/
theorem calabiInner_conj_transform {H J : Matrix (Fin n) (Fin n) ℂ}
    (hH : IsUnit H.det) (hJ : IsUnit J.det)
    (X_U Y_U : Fin n → Fin n → Fin n → ℂ) :
    let X_V : Fin n → Fin n → Fin n → ℂ := fun k c b ↦
      ∑ γ : Fin n, ∑ δ : Fin n, ∑ β : Fin n, J⁻¹ k γ * X_U γ δ β * J δ c * J β b
    let Y_V : Fin n → Fin n → Fin n → ℂ := fun k c b ↦
      ∑ γ : Fin n, ∑ δ : Fin n, ∑ β : Fin n, J⁻¹ k γ * Y_U γ δ β * J δ c * J β b
    calabiInner (Jᴴ * H * J) X_V Y_V = calabiInner H X_U Y_U := by
  intro X_V Y_V
  have hJH : IsUnit Jᴴ.det := by
    rw [Matrix.det_conjTranspose, isUnit_iff_ne_zero]
    exact star_ne_zero.mpr (isUnit_iff_ne_zero.mp hJ)
  have hHV_inv : (Jᴴ * H * J)⁻¹ = J⁻¹ * H⁻¹ * Jᴴ⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc (Jᴴ * H * J) * (J⁻¹ * H⁻¹ * Jᴴ⁻¹)
        = Jᴴ * H * (J * J⁻¹) * H⁻¹ * Jᴴ⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Jᴴ * (H * H⁻¹) * Jᴴ⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hJ, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = Jᴴ * Jᴴ⁻¹ := by rw [Matrix.mul_nonsing_inv _ hH, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv _ hJH
  let G : Matrix (Fin n) (Fin n) ℂ := Jᴴ * H * J
  have hK (γ μ : Fin n) :
      ∑ k : Fin n, ∑ l : Fin n, G l k * star (J⁻¹ l μ) * J⁻¹ k γ = H μ γ := by
    have hmat : (J⁻¹)ᴴ * G * J⁻¹ = H := by
      have hL : (J⁻¹)ᴴ * Jᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv _ hJ, Matrix.conjTranspose_one]
      calc (J⁻¹)ᴴ * (Jᴴ * H * J) * J⁻¹
          = ((J⁻¹)ᴴ * Jᴴ) * H * (J * J⁻¹) := by simp only [Matrix.mul_assoc]
        _ = H := by rw [hL, Matrix.one_mul, Matrix.mul_nonsing_inv _ hJ, Matrix.mul_one]
    have hent := congrFun (congrFun hmat μ) γ
    rw [← hent]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hC (δ δ' : Fin n) :
      ∑ c : Fin n, ∑ c' : Fin n, G⁻¹ c c' * star (J δ' c') * J δ c = H⁻¹ δ δ' := by
    have hmat : J * G⁻¹ * Jᴴ = H⁻¹ := by
      change J * (Jᴴ * H * J)⁻¹ * Jᴴ = H⁻¹
      rw [hHV_inv]
      calc J * (J⁻¹ * H⁻¹ * Jᴴ⁻¹) * Jᴴ
          = (J * J⁻¹) * H⁻¹ * (Jᴴ⁻¹ * Jᴴ) := by simp only [Matrix.mul_assoc]
        _ = H⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hJ, Matrix.one_mul,
              Matrix.nonsing_inv_mul _ hJH, Matrix.mul_one]
    have hent := congrFun (congrFun hmat δ) δ'
    rw [← hent]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun c' _ ↦ by ring
  have hstep1 (k l c c' b b' : Fin n) :
      G l k * G⁻¹ c c' * G⁻¹ b b' * star (X_V l c' b') * Y_V k c b =
      ∑ γ : Fin n, ∑ μ : Fin n, ∑ δ : Fin n, ∑ δ' : Fin n, ∑ β : Fin n, ∑ β' : Fin n,
        (G l k * star (J⁻¹ l μ) * J⁻¹ k γ) *
        (G⁻¹ c c' * star (J δ' c') * J δ c) *
        (G⁻¹ b b' * star (J β' b') * J β b) *
        star (X_U μ δ' β') * Y_U γ δ β := by
    dsimp only [X_V, Y_V]
    simp only [star_sum, star_mul']
    have hX : G l k * G⁻¹ c c' * G⁻¹ b b' *
        (∑ μ, ∑ δ', ∑ β',
          star (J⁻¹ l μ) * star (X_U μ δ' β') * star (J δ' c') * star (J β' b')) =
        ∑ μ, ∑ δ', ∑ β', G l k * G⁻¹ c c' * G⁻¹ b b' *
          (star (J⁻¹ l μ) * star (X_U μ δ' β') * star (J δ' c') * star (J β' b')) := by
      simp only [Finset.mul_sum]
    rw [hX]
    calc (∑ μ, ∑ δ', ∑ β', G l k * G⁻¹ c c' * G⁻¹ b b' *
            (star (J⁻¹ l μ) * star (X_U μ δ' β') * star (J δ' c') * star (J β' b'))) *
          (∑ γ, ∑ δ, ∑ β, J⁻¹ k γ * Y_U γ δ β * J δ c * J β b)
        = ∑ γ, ∑ μ, ∑ δ', ∑ β', ∑ δ, ∑ β,
            G l k * G⁻¹ c c' * G⁻¹ b b' *
              (star (J⁻¹ l μ) * star (X_U μ δ' β') * star (J δ' c') * star (J β' b')) *
              (J⁻¹ k γ * Y_U γ δ β * J δ c * J β b) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          simp only [Finset.sum_mul]
          simp only [Finset.mul_sum]
      _ = _ := by
          refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
          calc _ = ∑ δ', ∑ δ, ∑ β', ∑ β, _ :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ δ, ∑ δ', ∑ β', ∑ β, _ := Finset.sum_comm
            _ = ∑ δ, ∑ δ', ∑ β, ∑ β', _ :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hswap1 (g : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℂ) :
      (∑ a, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, g a b1 b2 b3 b4 b5 b6) =
      ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ a, g a b1 b2 b3 b4 b5 b6 := by
    calc _ = ∑ b1, ∑ a, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, g a b1 b2 b3 b4 b5 b6 := Finset.sum_comm
      _ = ∑ b1, ∑ b2, ∑ a, ∑ b3, ∑ b4, ∑ b5, ∑ b6, g a b1 b2 b3 b4 b5 b6 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ b1, ∑ b2, ∑ b3, ∑ a, ∑ b4, ∑ b5, ∑ b6, g a b1 b2 b3 b4 b5 b6 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ a, ∑ b5, ∑ b6, g a b1 b2 b3 b4 b5 b6 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ a, ∑ b6, g a b1 b2 b3 b4 b5 b6 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ a, g a b1 b2 b3 b4 b5 b6 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hswap6
      (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n →
        Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℂ) :
      (∑ a1, ∑ a2, ∑ a3, ∑ a4, ∑ a5, ∑ a6, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6,
        f a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6) =
      ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ a1, ∑ a2, ∑ a3, ∑ a4, ∑ a5, ∑ a6,
        f a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 := by
    calc _ = ∑ a1, ∑ a2, ∑ a3, ∑ a4, ∑ a5, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ a6,
          f a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ hswap1 _
      _ = ∑ a1, ∑ a2, ∑ a3, ∑ a4, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ a5, ∑ a6,
          f a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ hswap1 _
      _ = ∑ a1, ∑ a2, ∑ a3, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ a4, ∑ a5, ∑ a6,
          f a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ hswap1 _
      _ = ∑ a1, ∑ a2, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ a3, ∑ a4, ∑ a5, ∑ a6,
          f a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ hswap1 _
      _ = ∑ a1, ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ a2, ∑ a3, ∑ a4, ∑ a5, ∑ a6,
          f a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 :=
          Finset.sum_congr rfl fun _ _ ↦ hswap1 _
      _ = _ := hswap1 _
  change (∑ k : Fin n, ∑ l : Fin n, ∑ c : Fin n, ∑ c' : Fin n, ∑ b : Fin n, ∑ b' : Fin n,
      G l k * G⁻¹ c c' * G⁻¹ b b' * star (X_V l c' b') * Y_V k c b) = _
  have hrew :
      (∑ k : Fin n, ∑ l : Fin n, ∑ c : Fin n, ∑ c' : Fin n, ∑ b : Fin n, ∑ b' : Fin n,
        G l k * G⁻¹ c c' * G⁻¹ b b' * star (X_V l c' b') * Y_V k c b) =
      ∑ k : Fin n, ∑ l : Fin n, ∑ c : Fin n, ∑ c' : Fin n, ∑ b : Fin n, ∑ b' : Fin n,
        ∑ γ : Fin n, ∑ μ : Fin n, ∑ δ : Fin n, ∑ δ' : Fin n, ∑ β : Fin n, ∑ β' : Fin n,
          (G l k * star (J⁻¹ l μ) * J⁻¹ k γ) *
          (G⁻¹ c c' * star (J δ' c') * J δ c) *
          (G⁻¹ b b' * star (J β' b') * J β b) *
          star (X_U μ δ' β') * Y_U γ δ β :=
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun c' _ ↦
      Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun b' _ ↦ hstep1 k l c c' b b'
  rw [hrew, hswap6]
  dsimp only [calabiInner]
  refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun μ _ ↦
    Finset.sum_congr rfl fun δ _ ↦ Finset.sum_congr rfl fun δ' _ ↦
    Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun β' _ ↦ ?_
  have hfac :
      (∑ k : Fin n, ∑ l : Fin n, ∑ c : Fin n, ∑ c' : Fin n, ∑ b : Fin n, ∑ b' : Fin n,
        (G l k * star (J⁻¹ l μ) * J⁻¹ k γ) *
        (G⁻¹ c c' * star (J δ' c') * J δ c) *
        (G⁻¹ b b' * star (J β' b') * J β b) *
        star (X_U μ δ' β') * Y_U γ δ β) =
      (∑ k : Fin n, ∑ l : Fin n, G l k * star (J⁻¹ l μ) * J⁻¹ k γ) *
      (∑ c : Fin n, ∑ c' : Fin n, G⁻¹ c c' * star (J δ' c') * J δ c) *
      (∑ b : Fin n, ∑ b' : Fin n, G⁻¹ b b' * star (J β' b') * J β b) *
      star (X_U μ δ' β') * Y_U γ δ β := by
    calc _ = ∑ k : Fin n, ∑ l : Fin n, (G l k * star (J⁻¹ l μ) * J⁻¹ k γ) *
            (∑ c : Fin n, ∑ c' : Fin n, (G⁻¹ c c' * star (J δ' c') * J δ c) *
              (∑ b : Fin n, ∑ b' : Fin n, (G⁻¹ b b' * star (J β' b') * J β b) *
                (star (X_U μ δ' β') * Y_U γ δ β))) := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c' _ ↦ ?_
          conv_rhs => rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b' _ ↦ by ring
      _ = _ := by
          simp_rw [← Finset.sum_mul]
          ring
  rw [hfac, hK γ μ, hC δ δ', hC β β']

/-- Nonnegativity of `(calabiInner H X X).re` for positive definite `H`. -/
theorem calabiInner_self_re_nonneg {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.PosDef)
    (X : Fin n → Fin n → Fin n → ℂ) :
    0 ≤ (calabiInner H X X).re := by
  let U : Matrix (Fin n) (Fin n) ℂ := hH.isHermitian.eigenvectorUnitary
  let μ : Fin n → ℝ := hH.isHermitian.eigenvalues
  have hμ : ∀ j, 0 < μ j := hH.eigenvalues_pos
  have hU_star : star U * U = 1 :=
    Unitary.star_mul_self_of_mem hH.isHermitian.eigenvectorUnitary.2
  let J : Matrix (Fin n) (Fin n) ℂ := star U
  have hJ_unit : IsUnit J.det := by
    have h1 : J.det * U.det = 1 := by rw [← Matrix.det_mul, hU_star, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h1)
  let Dmat : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun j ↦ (μ j : ℂ)
  have hD_unit : IsUnit Dmat.det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ Complex.ofReal_ne_zero.mpr (hμ j).ne'
  have hH_eq : Jᴴ * Dmat * J = H := by
    have hspec := hH.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hJH : Jᴴ = U := by
      dsimp only [J]; rw [← Matrix.star_eq_conjTranspose, star_star]
    rw [hJH]
    simpa [Dmat, U, μ, J, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hspec.symm
  let Y : Fin n → Fin n → Fin n → ℂ := fun γ δ β ↦
    ∑ k : Fin n, ∑ c : Fin n, ∑ b : Fin n, J γ k * X k c b * J⁻¹ c δ * J⁻¹ b β
  have hX_eq : (fun k c b ↦
      ∑ γ : Fin n, ∑ δ : Fin n, ∑ β : Fin n, J⁻¹ k γ * Y γ δ β * J δ c * J β b) = X := by
    funext k c b
    have h1 (a₁ a₂ : Fin n) : ∑ γ : Fin n, J⁻¹ a₁ γ * J γ a₂ = if a₁ = a₂ then 1 else 0 := by
      have h := congrFun (congrFun (Matrix.nonsing_inv_mul J hJ_unit) a₁) a₂
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    simp only [Y, Finset.mul_sum, Finset.sum_mul]
    have hswap1 (g : Fin n → Fin n → Fin n → Fin n → ℂ) :
        (∑ a, ∑ k', ∑ c', ∑ b', g a k' c' b') = ∑ k', ∑ c', ∑ b', ∑ a, g a k' c' b' := by
      calc _ = ∑ k', ∑ a, ∑ c', ∑ b', g a k' c' b' := Finset.sum_comm
        _ = ∑ k', ∑ c', ∑ a, ∑ b', g a k' c' b' := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ k', ∑ c', ∑ b', ∑ a, g a k' c' b' :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have hswap (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℂ) :
        (∑ γ, ∑ δ, ∑ β, ∑ k', ∑ c', ∑ b', f γ δ β k' c' b') =
        ∑ k', ∑ c', ∑ b', ∑ γ, ∑ δ, ∑ β, f γ δ β k' c' b' := by
      calc _ = ∑ γ, ∑ δ, ∑ k', ∑ c', ∑ b', ∑ β, f γ δ β k' c' b' :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ hswap1 _
        _ = ∑ γ, ∑ k', ∑ c', ∑ b', ∑ δ, ∑ β, f γ δ β k' c' b' :=
            Finset.sum_congr rfl fun _ _ ↦ hswap1 _
        _ = _ := hswap1 _
    rw [hswap]
    have hfac (k' c' b' : Fin n) :
        (∑ γ : Fin n, ∑ δ : Fin n, ∑ β : Fin n,
          J⁻¹ k γ * (J γ k' * X k' c' b' * J⁻¹ c' δ * J⁻¹ b' β) * J δ c * J β b) =
        (∑ γ : Fin n, J⁻¹ k γ * J γ k') *
        (∑ δ : Fin n, J⁻¹ c' δ * J δ c) *
        (∑ β : Fin n, J⁻¹ b' β * J β b) * X k' c' b' := by
      calc _ = ∑ γ : Fin n, (J⁻¹ k γ * J γ k') *
              (∑ δ : Fin n, (J⁻¹ c' δ * J δ c) *
                (∑ β : Fin n, (J⁻¹ b' β * J β b) * X k' c' b')) := by
            refine Finset.sum_congr rfl fun γ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun δ _ ↦ ?_
            rw [← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ ↦ by ring
        _ = _ := by
            simp_rw [← Finset.sum_mul]
            ring
    simp_rw [hfac, h1]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have htr := calabiInner_conj_transform hD_unit hJ_unit Y Y
  dsimp only at htr
  rw [hH_eq, hX_eq] at htr
  rw [htr, calabiInner_self_re_diagonal hμ]
  refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun b _ ↦ ?_
  have := hμ k; have := hμ c; have := hμ b
  positivity

end CalabiInnerProduct

/-! ### Part 2: Chart-level Christoffel difference `D` and Calabi scalar `S` -/

section ChartCalabiScalar

variable {n : ℕ} {U : Opens (Fin n → ℂ)}

/-- Zero-extended coordinate Kähler Christoffel symbols on `Fin n → ℂ`:
`chrExt η w k c b = ∑ a, (extZero (hermMat η) w)⁻¹ k a * ∂_c (extZero (hermMat η) · a b) w`. -/
def chrExt (η : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U) (w : Fin n → ℂ) (k c b : Fin n) : ℂ :=
  ∑ a : Fin n, (extZero (hermMat η) w)⁻¹ k a *
    wirtDel (fun u ↦ extZero (hermMat η) u a b) w c

theorem chrExt_def (η : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U) (w : Fin n → ℂ) (k c b : Fin n) :
    chrExt η w k c b =
      ∑ a : Fin n, (extZero (hermMat η) w)⁻¹ k a *
        wirtDel (fun u ↦ extZero (hermMat η) u a b) w c := by
  rw [chrExt]

theorem chrExt_eq_kahlerChristoffel {η : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hη : η.IsKahlerForm (Fin n → ℂ)) (z : U) (k c b : Fin n) :
    chrExt η z.1 k c b = kahlerChristoffel hη c b z k := by
  rw [kahlerChristoffel_eq_inv_hermMat_mul_wirtDel hη c b z]
  simp only [chrExt, Matrix.mulVec, dotProduct, extZero_of_mem _ z.2]

theorem chrExt_comm {η : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hη : η.IsKahlerForm (Fin n → ℂ)) (z : U) (k c b : Fin n) :
    chrExt η z.1 k c b = chrExt η z.1 k b c := by
  rw [chrExt_eq_kahlerChristoffel hη, chrExt_eq_kahlerChristoffel hη, kahlerChristoffel_comm]

theorem contDiffAt_chrExt {η : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hη : η.IsKahlerForm (Fin n → ℂ)) (z : U) (k c b : Fin n) :
    ContDiffAt ℝ ∞ (fun w ↦ chrExt η w k c b) z.1 := by
  refine ContDiffAt.sum fun a _ ↦ ?_
  have hdet_ne : (extZero (hermMat η) z.1).det ≠ 0 := by
    rw [extZero_of_mem _ z.2]
    exact (hermMat_posDef hη z).det_pos.ne'
  have hinv := contDiffAt_matrix_inv_entry
    (fun i j ↦ contDiffAt_extZero_hermMat_entry η z i j) hdet_ne k a
  have hdel := contDiffAt_wirtDel (k := ∞) (contDiffAt_extZero_hermMat_entry η z a b) c
  exact hinv.mul hdel

/-- Christoffel difference tensor `D^k_{c b} = Γ̃^k_{c b} - Γ^k_{c b}` on a coordinate open `U`. -/
def calabiTensorD {σ τ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hσ : σ.IsKahlerForm (Fin n → ℂ)) (hτ : τ.IsKahlerForm (Fin n → ℂ))
    (z : U) (k c b : Fin n) : ℂ :=
  kahlerChristoffel hτ c b z k - kahlerChristoffel hσ c b z k

@[simp]
theorem calabiTensorD_apply {σ τ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hσ : σ.IsKahlerForm (Fin n → ℂ)) (hτ : τ.IsKahlerForm (Fin n → ℂ))
    (z : U) (k c b : Fin n) :
    calabiTensorD hσ hτ z k c b = kahlerChristoffel hτ c b z k - kahlerChristoffel hσ c b z k := by
  rw [calabiTensorD]

theorem calabiTensorD_eq_chrExt_sub {σ τ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hσ : σ.IsKahlerForm (Fin n → ℂ)) (hτ : τ.IsKahlerForm (Fin n → ℂ))
    (z : U) (k c b : Fin n) :
    calabiTensorD hσ hτ z k c b = chrExt τ z.1 k c b - chrExt σ z.1 k c b := by
  rw [calabiTensorD, chrExt_eq_kahlerChristoffel hτ, chrExt_eq_kahlerChristoffel hσ]

/-- Chart-level Calabi third-order scalar `S(z) = ⟨D(z), D(z)⟩_{H̃(z)}.re`. -/
def calabiSChart {σ τ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hσ : σ.IsKahlerForm (Fin n → ℂ)) (hτ : τ.IsKahlerForm (Fin n → ℂ)) (z : U) : ℝ :=
  (calabiInner (hermMat τ z) (calabiTensorD hσ hτ z) (calabiTensorD hσ hτ z)).re

@[simp]
theorem calabiSChart_def {σ τ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hσ : σ.IsKahlerForm (Fin n → ℂ)) (hτ : τ.IsKahlerForm (Fin n → ℂ)) (z : U) :
    calabiSChart hσ hτ z =
      (calabiInner (hermMat τ z) (calabiTensorD hσ hτ z) (calabiTensorD hσ hτ z)).re := by
  rw [calabiSChart]

theorem calabiSChart_nonneg {σ τ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hσ : σ.IsKahlerForm (Fin n → ℂ)) (hτ : τ.IsKahlerForm (Fin n → ℂ)) (z : U) :
    0 ≤ calabiSChart hσ hτ z :=
  calabiInner_self_re_nonneg (hermMat_posDef hτ z) (calabiTensorD hσ hτ z)

theorem contDiffAt_extZero_calabiSChart {σ τ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hσ : σ.IsKahlerForm (Fin n → ℂ)) (hτ : τ.IsKahlerForm (Fin n → ℂ)) (z : U) :
    ContDiffAt ℝ ∞ (extZero (F := ℝ) (calabiSChart hσ hτ)) z.1 := by
  let f : (Fin n → ℂ) → ℝ := fun w ↦
    (calabiInner (extZero (hermMat τ) w)
      (fun k c b ↦ chrExt τ w k c b - chrExt σ w k c b)
      (fun k c b ↦ chrExt τ w k c b - chrExt σ w k c b)).re
  have hf_eq : extZero (F := ℝ) (calabiSChart hσ hτ) =ᶠ[𝓝 z.1] f := by
    filter_upwards [U.isOpen.mem_nhds z.2] with w hw
    simp only [f, extZero_of_mem _ hw, calabiSChart]
    congr 2 <;> funext k c b <;> exact calabiTensorD_eq_chrExt_sub hσ hτ ⟨w, hw⟩ k c b
  refine ContDiffAt.congr_of_eventuallyEq ?_ hf_eq
  have hdet_ne : (extZero (hermMat τ) z.1).det ≠ 0 := by
    rw [extZero_of_mem _ z.2]
    exact (hermMat_posDef hτ z).det_pos.ne'
  have hD_cd (k c b : Fin n) : ContDiffAt ℝ ∞ (fun w ↦ chrExt τ w k c b - chrExt σ w k c b) z.1 :=
    (contDiffAt_chrExt hτ z k c b).sub (contDiffAt_chrExt hσ z k c b)
  refine Complex.reCLM.contDiff.contDiffAt.comp z.1 ?_
  refine ContDiffAt.sum fun k _ ↦ ContDiffAt.sum fun l _ ↦ ContDiffAt.sum fun c _ ↦
    ContDiffAt.sum fun c' _ ↦ ContDiffAt.sum fun b _ ↦ ContDiffAt.sum fun b' _ ↦ ?_
  have h1 := contDiffAt_extZero_hermMat_entry τ z l k
  have h2 := contDiffAt_matrix_inv_entry
    (fun i j ↦ contDiffAt_extZero_hermMat_entry τ z i j) hdet_ne c c'
  have h3 := contDiffAt_matrix_inv_entry
    (fun i j ↦ contDiffAt_extZero_hermMat_entry τ z i j) hdet_ne b b'
  have h4 := Complex.conjCLE.contDiff.contDiffAt.comp z.1 (hD_cd l c' b')
  have h5 := hD_cd k c b
  exact (((h1.mul h2).mul h3).mul h4).mul h5

theorem contMDiff_calabiSChart {σ τ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hσ : σ.IsKahlerForm (Fin n → ℂ)) (hτ : τ.IsKahlerForm (Fin n → ℂ)) :
    ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ (calabiSChart hσ hτ) := by
  intro z
  have hcd := contDiffAt_extZero_calabiSChart hσ hτ z
  have hcomp : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞
      (fun w : U ↦ extZero (F := ℝ) (calabiSChart hσ hτ) w.1) z :=
    hcd.contMDiffAt.comp z (contMDiff_subtype_val (U := U) z)
  exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by simp)

/-- At simultaneous Kähler normal coordinates (`H(0) = 1`, `∂H(0) = 0`, `H̃(0) = diag(lam)`),
`calabiSChart hσ₂ hτ₂ w₀` equals `∑ p r s, (lam p)⁻¹ (lam r)⁻¹ (lam s)⁻¹ ‖∂_p H̃_{r s}(0)‖²`,
matching the coercive third-order term in `laplaceBeltrami_kahlerTrace_ge_coercive`. -/
theorem calabiSChart_at_normal {W : Opens (Fin n → ℂ)} {w₀ : W} (hw₀ : w₀.1 = 0)
    {σ₂ τ₂ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) W}
    (hσ₂ : σ₂.IsKahlerForm (Fin n → ℂ)) (hτ₂ : τ₂.IsKahlerForm (Fin n → ℂ))
    {lam : Fin n → ℝ} (hlam_pos : ∀ j, 0 < lam j)
    (hHt0 : hermMat τ₂ w₀ = Matrix.diagonal (fun j ↦ (lam j : ℂ)))
    (hdelH : ∀ a b c, wirtDel (fun w ↦ extZero (hermMat σ₂) w a b) 0 c = 0) :
    calabiSChart hσ₂ hτ₂ w₀ =
      ∑ p : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        (lam p)⁻¹ * (lam r)⁻¹ * (lam s)⁻¹ *
          ‖wirtDel (fun u ↦ extZero (hermMat τ₂) u r s) 0 p‖ ^ 2 := by
  have hD0 (k c b : Fin n) :
      calabiTensorD hσ₂ hτ₂ w₀ k c b =
        (lam k : ℂ)⁻¹ * wirtDel (fun u ↦ extZero (hermMat τ₂) u k b) 0 c := by
    rw [calabiTensorD, kahlerChristoffel_eq_inv_hermMat_mul_wirtDel hτ₂,
      kahlerChristoffel_eq_inv_hermMat_mul_wirtDel hσ₂, hw₀,
      inv_hermMat_eq_diagonal_of_eq_diagonal hlam_pos hHt0]
    have hσ0 : ((hermMat σ₂ w₀)⁻¹ *ᵥ
        (fun a ↦ wirtDel (fun w ↦ extZero (hermMat σ₂) w a b) 0 c)) k = 0 := by
      simp [Matrix.mulVec, dotProduct, hdelH]
    rw [hσ0, sub_zero, Matrix.mulVec_diagonal]
  rw [calabiSChart, hHt0, calabiInner_self_re_diagonal hlam_pos]
  have hrw :
      (∑ k : Fin n, ∑ c : Fin n, ∑ b : Fin n,
        lam k * (lam c)⁻¹ * (lam b)⁻¹ * ‖calabiTensorD hσ₂ hτ₂ w₀ k c b‖ ^ 2) =
      ∑ k : Fin n, ∑ c : Fin n, ∑ b : Fin n,
        (lam c)⁻¹ * (lam k)⁻¹ * (lam b)⁻¹ *
          ‖wirtDel (fun u ↦ extZero (hermMat τ₂) u k b) 0 c‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦
      Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hD0 k c b, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hlam_pos k).le,
      mul_pow, inv_pow]
    have hlk : lam k ≠ 0 := (hlam_pos k).ne'
    field_simp [hlk]
  rw [hrw, Finset.sum_comm]

end ChartCalabiScalar

/-! ### Part 3: Biholomorphic invariance of `calabiSChart` -/

section BiholomorphicInvariance

variable {n : ℕ}

/-- Real Fréchet derivative of a holomorphic map `Φ : V → U` commutes with `I • ·` and acts via
`holoJac Φ`. -/
private lemma holo_fderiv_comm_I {V U : Opens (Fin n → ℂ)} {Φ : V → U}
    (hΦ : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ Φ) (w : V) :
    let φ : (Fin n → ℂ) → (Fin n → ℂ) := extZero (F := Fin n → ℂ) (fun y : V ↦ (Φ y : Fin n → ℂ))
    (∀ u : Fin n → ℂ, fderiv ℝ φ w.1 (Complex.I • u) = Complex.I • fderiv ℝ φ w.1 u) ∧
    (∀ u : Fin n → ℂ, fderiv ℝ φ w.1 u = holoJac Φ w *ᵥ u) := by
  intro φ
  have hΦR : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ Φ := by
    simpa using hΦ.restrictScalars ℝ
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr (hΦ.mdifferentiable (by simp))
  have hΦ_val : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ (fun y : V ↦ (Φ y : Fin n → ℂ)) :=
    (contMDiff_subtype_val (U := U)).comp hΦR
  let DΦ : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) Φ w
  have hmf_eq (v : Fin n → ℂ) : DΦ v = fderiv ℝ φ w.1 v := by
    have h1 := mvfderiv_eq_fderiv_extZero (f := fun y : V ↦ (Φ y : Fin n → ℂ))
      ((hΦ_val w).mdifferentiableAt (by simp)) v
    have hcomp := mfderiv_comp w
      ((contMDiff_subtype_val (U := U) (n := ∞) (Φ w)).mdifferentiableAt (by simp))
      ((hΦR w).mdifferentiableAt (by simp))
    rw [TauCeti.Manifold.mfderiv_subtype_val] at hcomp
    have hcomp_v := congrArg (fun L ↦ L v) hcomp
    have hts := TauCeti.Manifold.tangentSpaceOpenEquiv_apply
      (E := Fin n → ℂ) (I := 𝓘(ℝ, Fin n → ℂ)) (Φ w) (DΦ v)
    change (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (fun y : V ↦ (Φ y : Fin n → ℂ)) w) v =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (E := Fin n → ℂ) (I := 𝓘(ℝ, Fin n → ℂ))
        (Φ w)) (DΦ v) at hcomp_v
    rw [hts] at hcomp_v
    rw [← h1]
    exact hcomp_v.symm
  have hI_comm (u : Fin n → ℂ) : fderiv ℝ φ w.1 (Complex.I • u) = Complex.I • fderiv ℝ φ w.1 u := by
    rw [← hmf_eq, ← hmf_eq]
    have hc := (isPseudoholomorphic_iff.mp hJ w).mfderiv_apply_commute u
    have hV := SmoothAlmostComplexStructure.ofComplexManifold_apply (E := Fin n → ℂ) (M := V) w u
    have hU := SmoothAlmostComplexStructure.ofComplexManifold_apply
      (E := Fin n → ℂ) (M := U) (Φ w) (DΦ u)
    dsimp only at hV hU
    change DΦ (((SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) V).toEndomorphism w)
        u) =
      ((SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U).toEndomorphism (Φ w))
        (DΦ u) at hc
    rw [hV, hU] at hc
    exact hc
  refine ⟨hI_comm, fun u ↦ ?_⟩
  have hC (c : ℂ) (v : Fin n → ℂ) : fderiv ℝ φ w.1 (c • v) = c • fderiv ℝ φ w.1 v := by
    have hsplit : c • v = c.re • v + c.im • (Complex.I • v) := by
      ext k; simp only [Pi.smul_apply, Pi.add_apply, Complex.real_smul, smul_eq_mul]
      linear_combination v k * (Complex.re_add_im c).symm
    rw [hsplit, map_add, map_smul, map_smul, hI_comm v]
    ext k; simp only [Pi.smul_apply, Pi.add_apply, Complex.real_smul, smul_eq_mul]
    linear_combination (fderiv ℝ φ w.1 v k) * Complex.re_add_im c
  have hu_sum : u = ∑ j : Fin n, u j • stdReVec j := by
    ext k; simp [Finset.sum_apply, stdReVec_apply]
  conv_lhs => rw [hu_sum]
  rw [map_sum]
  ext i
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, holoJac_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hC (u j) (stdReVec j), Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Smoothness and Cauchy–Riemann equation `∂̄_c (holoJac Φ)_{i j} = 0` for holomorphic `Φ`. -/
private lemma contDiffAt_and_wirtDelBar_holoJac {V U : Opens (Fin n → ℂ)} {Φ : V → U}
    (hΦ : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ Φ) (w : V) (i j c : Fin n) :
    ContDiffAt ℝ ∞ (fun u ↦ extZero (holoJac Φ) u i j) w.1 ∧
      wirtDelBar (fun u ↦ extZero (holoJac Φ) u i j) w.1 c = 0 := by
  let φ : (Fin n → ℂ) → (Fin n → ℂ) := extZero (F := Fin n → ℂ) (fun y : V ↦ (Φ y : Fin n → ℂ))
  have hΦR : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ Φ := by
    simpa using hΦ.restrictScalars ℝ
  have hφ_cd : ContDiffAt ℝ ∞ φ w.1 :=
    contDiffAt_extZero_of_contMDiffAt (k := ∞) ((contMDiff_subtype_val (U := U)).comp hΦR w)
  have hJ_ev : (fun u ↦ extZero (holoJac Φ) u i j) =ᶠ[𝓝 w.1]
      fun u ↦ fderiv ℝ φ u (stdReVec j) i := by
    filter_upwards [V.isOpen.mem_nhds w.2] with u hu
    simp only [extZero_of_mem _ hu, holoJac_apply, φ]
  have hJ_cd : ContDiffAt ℝ ∞ (fun u ↦ extZero (holoJac Φ) u i j) w.1 := by
    refine ContDiffAt.congr_of_eventuallyEq ?_ hJ_ev
    have hfd_cd : ContDiffAt ℝ ∞ (fderiv ℝ φ) w.1 := hφ_cd.fderiv_right (by simp)
    have hev1 : ContDiffAt ℝ ∞ (fun u ↦ fderiv ℝ φ u (stdReVec j)) w.1 :=
      (ContinuousLinearMap.apply ℝ (Fin n → ℂ) (stdReVec j)).contDiff.contDiffAt.comp w.1 hfd_cd
    exact (ContinuousLinearMap.proj (R := ℝ) i).contDiff.contDiffAt.comp w.1 hev1
  refine ⟨hJ_cd, ?_⟩
  rw [wirtDelBar_congr_of_eventuallyEq hJ_ev c, wirtDelBar_def]
  have hfd_cd : ContDiffAt ℝ 1 (fderiv ℝ φ) w.1 := hφ_cd.fderiv_right (m := 1) (by simp)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ φ) w.1 := hfd_cd.differentiableAt one_ne_zero
  have hderiv_eval (v : Fin n → ℂ) (dir : Fin n → ℂ) :
      fderiv ℝ (fun u ↦ fderiv ℝ φ u v i) w.1 dir = fderiv ℝ (fderiv ℝ φ) w.1 dir v i := by
    let L : ((Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) →L[ℝ] ℂ :=
      (ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.apply ℝ (Fin n → ℂ) v)
    have h1 := L.hasFDerivAt.comp w.1 hfd_diff.hasFDerivAt
    exact congrArg (fun M ↦ M dir) h1.fderiv
  rw [hderiv_eval (stdReVec j) (stdReVec c), hderiv_eval (stdReVec j) (stdImVec c)]
  have hsymm : fderiv ℝ (fderiv ℝ φ) w.1 (stdImVec c) (stdReVec j) =
      fderiv ℝ (fderiv ℝ φ) w.1 (stdReVec j) (stdImVec c) :=
    (hφ_cd.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).isSymmSndFDerivAt (by simp) (stdImVec c) (stdReVec j)
  have hI_ev : (fun u ↦ fderiv ℝ φ u (stdImVec c)) =ᶠ[𝓝 w.1]
      fun u ↦ Complex.I • fderiv ℝ φ u (stdReVec c) := by
    filter_upwards [V.isOpen.mem_nhds w.2] with u hu
    rw [← I_smul_stdReVec c]
    exact (holo_fderiv_comm_I hΦ ⟨u, hu⟩).1 (stdReVec c)
  have hI_deriv : fderiv ℝ (fderiv ℝ φ) w.1 (stdReVec j) (stdImVec c) =
      Complex.I • fderiv ℝ (fderiv ℝ φ) w.1 (stdReVec j) (stdReVec c) := by
    have hL : HasFDerivAt (fun u ↦ fderiv ℝ φ u (stdImVec c))
        ((ContinuousLinearMap.apply ℝ (Fin n → ℂ) (stdImVec c)).comp (fderiv ℝ (fderiv ℝ φ) w.1))
        w.1 :=
      (ContinuousLinearMap.apply ℝ (Fin n → ℂ) (stdImVec c)).hasFDerivAt.comp w.1
        hfd_diff.hasFDerivAt
    let mulI : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
      (Complex.I • ContinuousLinearMap.id ℂ (Fin n → ℂ)).restrictScalars ℝ
    have hR : HasFDerivAt (fun u ↦ Complex.I • fderiv ℝ φ u (stdReVec c))
        (mulI.comp ((ContinuousLinearMap.apply ℝ (Fin n → ℂ) (stdReVec c)).comp
          (fderiv ℝ (fderiv ℝ φ) w.1))) w.1 :=
      mulI.hasFDerivAt.comp w.1
        ((ContinuousLinearMap.apply ℝ (Fin n → ℂ) (stdReVec c)).hasFDerivAt.comp w.1
          hfd_diff.hasFDerivAt)
    have heq := hI_ev.fderiv_eq (𝕜 := ℝ)
    rw [hL.fderiv, hR.fderiv] at heq
    have hpt := congrArg (fun M ↦ M (stdReVec j)) heq
    simpa [mulI, ContinuousLinearMap.comp_apply] using hpt
  have hsymm2 : fderiv ℝ (fderiv ℝ φ) w.1 (stdReVec j) (stdReVec c) =
      fderiv ℝ (fderiv ℝ φ) w.1 (stdReVec c) (stdReVec j) :=
    (hφ_cd.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).isSymmSndFDerivAt (by simp) (stdReVec j) (stdReVec c)
  rw [hsymm, hI_deriv, hsymm2, Pi.smul_apply, smul_eq_mul]
  linear_combination (1 / 2 : ℂ) * fderiv ℝ (fderiv ℝ φ) w.1 (stdReVec c) (stdReVec j) i *
    Complex.I_sq

/-- Holomorphic chain rule for `wirtDel`:
`∂_c (g ∘ Φ)(w) = ∑ δ, (∂_δ g)(Φ w) * (holoJac Φ w)_{δ c}`. -/
private lemma wirtDel_comp_holo {V U : Opens (Fin n → ℂ)} {Φ : V → U}
    (hΦ : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ Φ)
    {g : (Fin n → ℂ) → ℂ} {w : V} (hg : DifferentiableAt ℝ g (Φ w).1) (c : Fin n) :
    let φ : (Fin n → ℂ) → (Fin n → ℂ) := extZero (F := Fin n → ℂ) (fun y : V ↦ (Φ y : Fin n → ℂ))
    wirtDel (fun u ↦ g (φ u)) w.1 c =
      ∑ δ : Fin n, wirtDel g (Φ w).1 δ * holoJac Φ w δ c := by
  intro φ
  have hΦR : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ Φ := by
    simpa using hΦ.restrictScalars ℝ
  have hφ_cd : ContDiffAt ℝ ∞ φ w.1 :=
    contDiffAt_extZero_of_contMDiffAt (k := ∞) ((contMDiff_subtype_val (U := U)).comp hΦR w)
  have hφw : φ w.1 = (Φ w).1 := extZero_of_mem _ w.2
  have hcomp : HasFDerivAt (g ∘ φ) ((fderiv ℝ g (Φ w).1).comp (fderiv ℝ φ w.1)) w.1 := by
    have hg' : HasFDerivAt g (fderiv ℝ g (Φ w).1) (φ w.1) := hφw.symm ▸ hg.hasFDerivAt
    exact hg'.comp w.1 (hφ_cd.differentiableAt (by simp)).hasFDerivAt
  have hI_comm := (holo_fderiv_comm_I hΦ w).1
  have hmulVec := (holo_fderiv_comm_I hΦ w).2
  change wirtDel (g ∘ φ) w.1 c = _
  rw [wirtDel_def, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← I_smul_stdReVec c, hI_comm (stdReVec c)]
  have hv : fderiv ℝ φ w.1 (stdReVec c) =
      ∑ δ : Fin n, (holoJac Φ w δ c).re • stdReVec δ +
        ∑ δ : Fin n, (holoJac Φ w δ c).im • stdImVec δ := by
    rw [hmulVec (stdReVec c)]
    ext k
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
      stdReVec_apply, stdImVec_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Complex.real_smul, Finset.sum_ite_eq]
    exact (Complex.re_add_im _).symm
  have hIv : Complex.I • fderiv ℝ φ w.1 (stdReVec c) =
      ∑ δ : Fin n, (holoJac Φ w δ c).re • stdImVec δ -
        ∑ δ : Fin n, (holoJac Φ w δ c).im • stdReVec δ := by
    rw [hv, smul_add, Finset.smul_sum, Finset.smul_sum]
    ext k
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, stdReVec_apply,
      stdImVec_apply, Complex.real_smul, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    linear_combination ((holoJac Φ w k c).im : ℂ) * Complex.I_sq
  rw [hIv, hv, map_add, map_sub, map_sum, map_sum, map_sum, map_sum]
  simp only [map_smul, Complex.real_smul, wirtDel_def, smul_eq_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  conv_rhs => rw [← Complex.re_add_im (holoJac Φ w δ c)]
  linear_combination
    (2⁻¹ : ℂ) * ((holoJac Φ w δ c).im : ℂ) * (fderiv ℝ g (Φ w).1 (stdImVec δ)) * Complex.I_sq

/-- Transformation law of `kahlerChristoffel` under a local biholomorphism `Φ : V → U`. -/
private lemma kahlerChristoffel_mpullback_holo {V U : Opens (Fin n → ℂ)} {Φ : V → U}
    (hΦ : IsLocalDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ Φ)
    {σ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U} (hσ : σ.IsKahlerForm (Fin n → ℂ))
    (w : V) (k c b : Fin n) :
    let hσV := hσ.mpullback_of_isLocalDiffeomorph hΦ
    let J := holoJac Φ w
    kahlerChristoffel hσV c b w k =
      (∑ γ : Fin n, ∑ δ : Fin n, ∑ β : Fin n,
        J⁻¹ k γ * kahlerChristoffel hσ δ β (Φ w) γ * J δ c * J β b) +
      ∑ γ : Fin n, J⁻¹ k γ * wirtDel (fun u ↦ extZero (holoJac Φ) u γ b) w.1 c := by
  intro hσV J
  have hΦC : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ Φ := hΦ.contMDiff
  have hΦR : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ Φ := (hΦ.restrictScalars ℝ).contMDiff
  let σV := SmoothForm.mpullback Φ hΦR σ
  let φ : (Fin n → ℂ) → (Fin n → ℂ) := extZero (F := Fin n → ℂ) (fun y : V ↦ (Φ y : Fin n → ℂ))
  have hJ_unit : IsUnit J.det := by
    have hHV := hermMat_mpullback_holo hΦC hσ.invariant w
    have hdetV : (hermMat σV w).det ≠ 0 := (hermMat_posDef hσV w).det_pos.ne'
    change (hermMat σV w) = Jᴴ * hermMat σ (Φ w) * J at hHV
    rw [hHV, Matrix.det_mul, Matrix.det_mul] at hdetV
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hdetV)
  have hJH_unit : IsUnit Jᴴ.det := by
    rw [Matrix.det_conjTranspose, isUnit_iff_ne_zero]
    exact star_ne_zero.mpr (isUnit_iff_ne_zero.mp hJ_unit)
  have hHU_unit : IsUnit (hermMat σ (Φ w)).det :=
    isUnit_iff_ne_zero.mpr (hermMat_posDef hσ (Φ w)).det_pos.ne'
  have hHV_eq : hermMat σV w = Jᴴ * hermMat σ (Φ w) * J := hermMat_mpullback_holo hΦC hσ.invariant w
  have hHV_inv : (hermMat σV w)⁻¹ = J⁻¹ * (hermMat σ (Φ w))⁻¹ * Jᴴ⁻¹ := by
    rw [hHV_eq]
    refine Matrix.inv_eq_right_inv ?_
    calc (Jᴴ * hermMat σ (Φ w) * J) * (J⁻¹ * (hermMat σ (Φ w))⁻¹ * Jᴴ⁻¹)
        = Jᴴ * hermMat σ (Φ w) * (J * J⁻¹) * (hermMat σ (Φ w))⁻¹ * Jᴴ⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = Jᴴ * (hermMat σ (Φ w) * (hermMat σ (Φ w))⁻¹) * Jᴴ⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hJ_unit, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [Matrix.mul_nonsing_inv _ hHU_unit, Matrix.mul_one,
              Matrix.mul_nonsing_inv _ hJH_unit]
  have hdel_HV (a : Fin n) :
      wirtDel (fun u ↦ extZero (hermMat σV) u a b) w.1 c =
        (∑ μ : Fin n, ∑ ν : Fin n, ∑ δ : Fin n,
          star (J μ a) * wirtDel (fun z ↦ extZero (hermMat σ) z μ ν) (Φ w).1 δ * J δ c * J ν b) +
        ∑ μ : Fin n, ∑ ν : Fin n,
          star (J μ a) * hermMat σ (Φ w) μ ν *
            wirtDel (fun u ↦ extZero (holoJac Φ) u ν b) w.1 c := by
    have hev : (fun u ↦ extZero (hermMat σV) u a b) =ᶠ[𝓝 w.1]
        fun u ↦ ∑ μ : Fin n, ∑ ν : Fin n,
          star (extZero (holoJac Φ) u μ a) *
            extZero (hermMat σ) (φ u) μ ν * extZero (holoJac Φ) u ν b := by
      filter_upwards [V.isOpen.mem_nhds w.2] with u hu
      have hpu : extZero (hermMat σV) u = hermMat σV ⟨u, hu⟩ := extZero_of_mem _ hu
      have hju : extZero (holoJac Φ) u = holoJac Φ ⟨u, hu⟩ := extZero_of_mem _ hu
      have hφu : φ u = (Φ ⟨u, hu⟩).1 := extZero_of_mem _ hu
      rw [hpu, hermMat_mpullback_holo hΦC hσ.invariant ⟨u, hu⟩]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hju, hφu,
        extZero_of_mem _ (Φ ⟨u, hu⟩).2, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hφ_cd : ContDiffAt ℝ ∞ φ w.1 :=
      contDiffAt_extZero_of_contMDiffAt (k := ∞) ((contMDiff_subtype_val (U := U)).comp hΦR w)
    have hJ_d (i j : Fin n) : DifferentiableAt ℝ (fun u ↦ extZero (holoJac Φ) u i j) w.1 :=
      (contDiffAt_and_wirtDelBar_holoJac hΦC w i j c).1.differentiableAt (by simp)
    have hJstar_d (i j : Fin n) :
        DifferentiableAt ℝ (fun u ↦ star (extZero (holoJac Φ) u i j)) w.1 :=
      Complex.conjCLE.differentiableAt.comp w.1 (hJ_d i j)
    have hHcomp_d (μ ν : Fin n) :
        DifferentiableAt ℝ (fun u ↦ extZero (hermMat σ) (φ u) μ ν) w.1 := by
      have hφw : φ w.1 = (Φ w).1 := extZero_of_mem _ w.2
      have h1 : DifferentiableAt ℝ (fun z ↦ extZero (hermMat σ) z μ ν) (φ w.1) := by
        rw [hφw]
        exact (contDiffAt_extZero_hermMat_entry σ (Φ w) μ ν).differentiableAt (by simp)
      exact h1.comp w.1 (hφ_cd.differentiableAt (by simp))
    rw [wirtDel_congr_of_eventuallyEq hev c,
      wirtDel_sum Finset.univ (fun μ _ ↦ DifferentiableAt.fun_sum fun ν _ ↦
        ((hJstar_d μ a).fun_mul (hHcomp_d μ ν)).fun_mul (hJ_d ν b)) c]
    have hterm (μ ν : Fin n) :
        wirtDel (fun u ↦ star (extZero (holoJac Φ) u μ a) *
            extZero (hermMat σ) (φ u) μ ν * extZero (holoJac Φ) u ν b) w.1 c =
          (∑ δ : Fin n, star (J μ a) * wirtDel (fun z ↦ extZero (hermMat σ) z μ ν) (Φ w).1 δ *
            J δ c * J ν b) +
          star (J μ a) * hermMat σ (Φ w) μ ν *
            wirtDel (fun u ↦ extZero (holoJac Φ) u ν b) w.1 c := by
      rw [wirtDel_mul ((hJstar_d μ a).fun_mul (hHcomp_d μ ν)) (hJ_d ν b) c,
        wirtDel_mul (hJstar_d μ a) (hHcomp_d μ ν) c]
      have hstar0 : wirtDel (fun u ↦ star (extZero (holoJac Φ) u μ a)) w.1 c = 0 := by
        rw [wirtDel_conj (hJ_d μ a) c, (contDiffAt_and_wirtDelBar_holoJac hΦC w μ a c).2,
          star_zero]
      have hcomp := wirtDel_comp_holo hΦC
        ((contDiffAt_extZero_hermMat_entry σ (Φ w) μ ν).differentiableAt (by simp)) c
      rw [hstar0, zero_mul, zero_add, hcomp]
      have hφw : φ w.1 = (Φ w).1 := extZero_of_mem _ w.2
      simp only [extZero_of_mem _ w.2, hφw, extZero_of_mem _ (Φ w).2, Finset.mul_sum,
        Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun δ _ ↦ by ring
    simp_rw [wirtDel_sum Finset.univ (fun ν _ ↦
      ((hJstar_d _ a).fun_mul (hHcomp_d _ ν)).fun_mul (hJ_d ν b)) c, hterm,
      Finset.sum_add_distrib]
  rw [kahlerChristoffel_eq_inv_hermMat_mul_wirtDel hσV c b w]
  change ∑ a : Fin n, (hermMat σV w)⁻¹ k a *
    wirtDel (fun u ↦ extZero (hermMat σV) u a b) w.1 c = _
  simp_rw [hdel_HV, mul_add, Finset.sum_add_distrib]
  have hA1 (μ : Fin n) :
      ∑ a : Fin n, (hermMat σV w)⁻¹ k a * star (J μ a) =
        ∑ γ : Fin n, J⁻¹ k γ * (hermMat σ (Φ w))⁻¹ γ μ := by
    have hmat : (hermMat σV w)⁻¹ * Jᴴ = J⁻¹ * (hermMat σ (Φ w))⁻¹ := by
      rw [hHV_inv, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hJH_unit, Matrix.mul_one]
    have hent := congrFun (congrFun hmat k) μ
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hent
  have hA2 (ν : Fin n) :
      ∑ a : Fin n, ∑ μ : Fin n, (hermMat σV w)⁻¹ k a * star (J μ a) * hermMat σ (Φ w) μ ν =
        J⁻¹ k ν := by
    have hmat : (hermMat σV w)⁻¹ * Jᴴ * hermMat σ (Φ w) = J⁻¹ := by
      rw [hHV_inv]
      calc J⁻¹ * (hermMat σ (Φ w))⁻¹ * Jᴴ⁻¹ * Jᴴ * hermMat σ (Φ w)
          = J⁻¹ * (hermMat σ (Φ w))⁻¹ * (Jᴴ⁻¹ * Jᴴ) * hermMat σ (Φ w) := by
              simp only [Matrix.mul_assoc]
        _ = J⁻¹ * ((hermMat σ (Φ w))⁻¹ * hermMat σ (Φ w)) := by
              rw [Matrix.nonsing_inv_mul _ hJH_unit, Matrix.mul_one, Matrix.mul_assoc]
        _ = J⁻¹ := by rw [Matrix.nonsing_inv_mul _ hHU_unit, Matrix.mul_one]
    have hent := congrFun (congrFun hmat k) ν
    rw [← hent]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  congr 1
  · simp only [Finset.mul_sum]
    have hswap :
        (∑ a : Fin n, ∑ μ : Fin n, ∑ ν : Fin n, ∑ δ : Fin n,
          (hermMat σV w)⁻¹ k a * (star (J μ a) *
            wirtDel (fun z ↦ extZero (hermMat σ) z μ ν) (Φ w).1 δ * J δ c * J ν b)) =
        ∑ μ : Fin n, ∑ ν : Fin n, ∑ δ : Fin n,
          (∑ a : Fin n, (hermMat σV w)⁻¹ k a * star (J μ a)) *
            wirtDel (fun z ↦ extZero (hermMat σ) z μ ν) (Φ w).1 δ * J δ c * J ν b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hswap]
    simp_rw [hA1, kahlerChristoffel_eq_inv_hermMat_mul_wirtDel hσ, Matrix.mulVec, dotProduct]
    simp only [Finset.sum_mul, Finset.mul_sum]
    have hswap2 :
        (∑ μ : Fin n, ∑ β : Fin n, ∑ δ : Fin n, ∑ γ : Fin n,
          J⁻¹ k γ * (hermMat σ (Φ w))⁻¹ γ μ *
            wirtDel (fun z ↦ extZero (hermMat σ) z μ β) (Φ w).1 δ * J δ c * J β b) =
        ∑ γ : Fin n, ∑ δ : Fin n, ∑ β : Fin n, ∑ μ : Fin n,
          J⁻¹ k γ * ((hermMat σ (Φ w))⁻¹ γ μ *
            wirtDel (fun z ↦ extZero (hermMat σ) z μ β) (Φ w).1 δ) * J δ c * J β b := by
      have hperm (f : Fin n → Fin n → Fin n → Fin n → ℂ) :
          (∑ μ, ∑ β, ∑ δ, ∑ γ, f μ β δ γ) = ∑ γ, ∑ δ, ∑ β, ∑ μ, f μ β δ γ := by
        calc ∑ μ, ∑ β, ∑ δ, ∑ γ, f μ β δ γ
            = ∑ β, ∑ μ, ∑ δ, ∑ γ, f μ β δ γ := Finset.sum_comm
          _ = ∑ β, ∑ δ, ∑ μ, ∑ γ, f μ β δ γ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ β, ∑ δ, ∑ γ, ∑ μ, f μ β δ γ :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ δ, ∑ β, ∑ γ, ∑ μ, f μ β δ γ := Finset.sum_comm
          _ = ∑ δ, ∑ γ, ∑ β, ∑ μ, f μ β δ γ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ γ, ∑ δ, ∑ β, ∑ μ, f μ β δ γ := Finset.sum_comm
      rw [hperm]
      refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦
        Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun μ _ ↦ by ring
    exact hswap2
  · simp only [Finset.mul_sum]
    have hswap :
        (∑ a : Fin n, ∑ μ : Fin n, ∑ ν : Fin n,
          (hermMat σV w)⁻¹ k a * (star (J μ a) * hermMat σ (Φ w) μ ν *
            wirtDel (fun u ↦ extZero (holoJac Φ) u ν b) w.1 c)) =
        ∑ ν : Fin n,
          (∑ a : Fin n, ∑ μ : Fin n, (hermMat σV w)⁻¹ k a * star (J μ a) * hermMat σ (Φ w) μ ν) *
            wirtDel (fun u ↦ extZero (holoJac Φ) u ν b) w.1 c := by
      have h1 :
          (∑ a : Fin n, ∑ μ : Fin n, ∑ ν : Fin n,
            (hermMat σV w)⁻¹ k a * (star (J μ a) * hermMat σ (Φ w) μ ν *
              wirtDel (fun u ↦ extZero (holoJac Φ) u ν b) w.1 c)) =
          ∑ ν : Fin n, ∑ a : Fin n, ∑ μ : Fin n,
            (hermMat σV w)⁻¹ k a * (star (J μ a) * hermMat σ (Φ w) μ ν *
              wirtDel (fun u ↦ extZero (holoJac Φ) u ν b) w.1 c) := by
        calc _ = ∑ a, ∑ ν, ∑ μ, _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ ν, ∑ a, ∑ μ, _ := Finset.sum_comm
      rw [h1]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun μ _ ↦ by ring
    rw [hswap]
    refine Finset.sum_congr rfl fun ν _ ↦ by rw [hA2 ν]

/-- **Biholomorphic invariance of `calabiSChart`**: for any local biholomorphism `Φ : V → U`,
`calabiSChart (Φ^* σ) (Φ^* τ) w = calabiSChart σ τ (Φ w)`. -/
theorem calabiSChart_mpullback_holo {V U : Opens (Fin n → ℂ)} {Φ : V → U}
    (hΦ : IsLocalDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ Φ)
    {σ τ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hσ : σ.IsKahlerForm (Fin n → ℂ)) (hτ : τ.IsKahlerForm (Fin n → ℂ)) (w : V) :
    calabiSChart (hσ.mpullback_of_isLocalDiffeomorph hΦ)
      (hτ.mpullback_of_isLocalDiffeomorph hΦ) w = calabiSChart hσ hτ (Φ w) := by
  let hσV := hσ.mpullback_of_isLocalDiffeomorph hΦ
  let hτV := hτ.mpullback_of_isLocalDiffeomorph hΦ
  let J := holoJac Φ w
  have hHV : hermMat (SmoothForm.mpullback Φ (hΦ.restrictScalars ℝ).contMDiff τ) w =
      Jᴴ * hermMat τ (Φ w) * J := hermMat_mpullback_holo hΦ.contMDiff hτ.invariant w
  have hJ_unit : IsUnit J.det := by
    have hdetV : (hermMat (SmoothForm.mpullback Φ (hΦ.restrictScalars ℝ).contMDiff τ) w).det ≠ 0 :=
      (hermMat_posDef hτV w).det_pos.ne'
    rw [hHV, Matrix.det_mul, Matrix.det_mul] at hdetV
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hdetV)
  have hHU_unit : IsUnit (hermMat τ (Φ w)).det :=
    isUnit_iff_ne_zero.mpr (hermMat_posDef hτ (Φ w)).det_pos.ne'
  have hD_eq : calabiTensorD hσV hτV w = fun k c b ↦
      ∑ γ : Fin n, ∑ δ : Fin n, ∑ β : Fin n,
        J⁻¹ k γ * calabiTensorD hσ hτ (Φ w) γ δ β * J δ c * J β b := by
    funext k c b
    rw [calabiTensorD, kahlerChristoffel_mpullback_holo hΦ hτ w k c b,
      kahlerChristoffel_mpullback_holo hΦ hσ w k c b, add_sub_add_right_eq_sub]
    simp only [J, calabiTensorD, ← Finset.sum_sub_distrib, mul_sub, sub_mul]
  rw [calabiSChart, calabiSChart, hHV, hD_eq]
  exact congrArg Complex.re
    (calabiInner_conj_transform hHU_unit hJ_unit (calabiTensorD hσ hτ (Φ w))
      (calabiTensorD hσ hτ (Φ w)))

end BiholomorphicInvariance

/-! ### Part 4: Global smooth Calabi invariant `calabiS` on a complex manifold -/

section GlobalCalabiScalar

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Canonical local holomorphic parameterization around `x : M` built from `chartAt E x` and
`Module.finBasis ℂ E`. -/
private def canonicalChartOpen (x : M) : Opens (Fin (Module.finrank ℂ E) → ℂ) :=
  let L : (Fin (Module.finrank ℂ E) → ℂ) ≃L[ℂ] E :=
    (Module.finBasis ℂ E).equivFun.symm.toContinuousLinearEquiv
  ⟨L ⁻¹' (chartAt E x).target, (chartAt E x).open_target.preimage L.continuous⟩

private def canonicalChartMap (x : M) (w : canonicalChartOpen (E := E) x) : M :=
  let L : (Fin (Module.finrank ℂ E) → ℂ) ≃L[ℂ] E :=
    (Module.finBasis ℂ E).equivFun.symm.toContinuousLinearEquiv
  (chartAt E x).symm (L w.1)

private def canonicalChartBasePt (x : M) : canonicalChartOpen (E := E) x :=
  let L : (Fin (Module.finrank ℂ E) → ℂ) ≃L[ℂ] E :=
    (Module.finBasis ℂ E).equivFun.symm.toContinuousLinearEquiv
  ⟨L.symm (chartAt E x x), by
    change L (L.symm (chartAt E x x)) ∈ (chartAt E x).target
    rw [L.apply_symm_apply]
    exact (chartAt E x).map_source (mem_chart_source E x)⟩

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
private lemma canonicalChartMap_basePt (x : M) :
    canonicalChartMap (E := E) x (canonicalChartBasePt x) = x := by
  simp only [canonicalChartMap, canonicalChartBasePt]
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (chartAt E x).left_inv (mem_chart_source E x)

private lemma canonicalChartMap_isLocalDiffeomorph (x : M) :
    IsLocalDiffeomorph 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) 𝓘(ℂ, E) ∞
      (canonicalChartMap (E := E) x) := by
  classical
  let L : (Fin (Module.finrank ℂ E) → ℂ) ≃L[ℂ] E :=
    (Module.finBasis ℂ E).equivFun.symm.toContinuousLinearEquiv
  let e₀ := chartAt E x
  let W := canonicalChartOpen (E := E) x
  have hmap_eq (z : W) : canonicalChartMap (E := E) x z = e₀.symm (L z.1) := rfl
  have hsmooth : ContMDiff 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) 𝓘(ℂ, E) ∞
      (canonicalChartMap (E := E) x) := fun z ↦ by
    have hz : L z.1 ∈ e₀.target := z.2
    have h1 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ e₀.symm (L z.1) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (x := x) (L z.1) hz).contMDiffAt
        (e₀.open_target.mem_nhds hz)
    have h2 : ContMDiffAt 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) 𝓘(ℂ, E) ∞ (fun w : W ↦ L w.1) z :=
      (L.contDiff.contMDiff z.1).comp z (contMDiff_subtype_val (U := W) z)
    exact h1.comp z h2
  let invF : M → W := fun y ↦
    if hy : y ∈ e₀.source then
      ⟨L.symm (e₀ y), by
        change L (L.symm (e₀ y)) ∈ e₀.target
        rw [L.apply_symm_apply]; exact e₀.map_source hy⟩
    else canonicalChartBasePt x
  let Φ : PartialDiffeomorph 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) 𝓘(ℂ, E) W M ∞ :=
    { toFun := canonicalChartMap (E := E) x
      invFun := invF
      source := Set.univ
      target := e₀.source
      map_source' := fun z _ ↦ e₀.map_target z.2
      map_target' := fun _ _ ↦ trivial
      left_inv' := fun z _ ↦ by
        have hmem : canonicalChartMap (E := E) x z ∈ e₀.source := e₀.map_target z.2
        simp only [invF, hmem, ↓reduceDIte]
        apply Subtype.ext
        dsimp only
        rw [hmap_eq z, e₀.right_inv z.2, L.symm_apply_apply]
      right_inv' := fun y hy ↦ by
        simp only [invF, hy, ↓reduceDIte]
        rw [hmap_eq]
        dsimp only
        rw [L.apply_symm_apply]
        exact e₀.left_inv hy
      open_source := isOpen_univ
      open_target := e₀.open_source
      contMDiffOn_toFun := hsmooth.contMDiffOn
      contMDiffOn_invFun := fun y hy ↦ by
        have h1 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) ∞
            (fun q : M ↦ L.symm (e₀ q)) y :=
          (L.symm.contDiff.contMDiff (e₀ y)).comp y
            ((contMDiffOn_chart (I := 𝓘(ℂ, E)) (x := x) y hy).contMDiffAt
              (e₀.open_source.mem_nhds hy))
        have hval : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) ∞
            (fun q : M ↦ (invF q).1) y :=
          h1.congr_of_eventuallyEq (by
            filter_upwards [e₀.open_source.mem_nhds hy] with q hq
            simp only [invF, hq, ↓reduceDIte])
        exact ((TauCeti.ContMDiffAt.subtypeVal_comp_iff W invF y).mp hval).contMDiffWithinAt }
  exact fun z ↦ Φ.isLocalDiffeomorphAt 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) 𝓘(ℂ, E) ∞ (mem_univ z)

/-- **Global Calabi third-order invariant** `S(x) = ‖Γ̃ - Γ‖²_{g̃}(x)` on a complex manifold `M`. -/
def calabiS {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E)
    (x : M) : ℝ :=
  calabiSChart
    (hσ.mpullback_of_isLocalDiffeomorph (canonicalChartMap_isLocalDiffeomorph (E := E) x))
    (hτ.mpullback_of_isLocalDiffeomorph (canonicalChartMap_isLocalDiffeomorph (E := E) x))
    (canonicalChartBasePt x)

private lemma calabiSChart_congr {n : ℕ} {U : Opens (Fin n → ℂ)}
    {σ₁ σ₂ τ₁ τ₂ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hσ₁ : σ₁.IsKahlerForm (Fin n → ℂ)) (hσ₂ : σ₂.IsKahlerForm (Fin n → ℂ))
    (hτ₁ : τ₁.IsKahlerForm (Fin n → ℂ)) (hτ₂ : τ₂.IsKahlerForm (Fin n → ℂ))
    (hσeq : σ₁ = σ₂) (hτeq : τ₁ = τ₂) (w : U) :
    calabiSChart hσ₁ hτ₁ w = calabiSChart hσ₂ hτ₂ w := by
  subst hσeq; subst hτeq; rfl

/-- Pulling back `calabiS` along ANY local biholomorphism `Ψ : W → M` (`W ⊆ ℂⁿ`) recovers
`calabiSChart (Ψ^* σ) (Ψ^* τ)`. -/
theorem calabiS_comp_holo {n : ℕ} (hn : Module.finrank ℂ E = n)
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E)
    {W : Opens (Fin n → ℂ)} {Ψ : W → M}
    (hΨ : IsLocalDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) ∞ Ψ) (w : W) :
    calabiS hσ hτ (Ψ w) =
      calabiSChart (hσ.mpullback_of_isLocalDiffeomorph hΨ)
        (hτ.mpullback_of_isLocalDiffeomorph hΨ) w := by
  classical
  subst hn
  let x : M := Ψ w
  let Wx := canonicalChartOpen (E := E) x
  let Ψx := canonicalChartMap (E := E) x
  have hΨx := canonicalChartMap_isLocalDiffeomorph (E := E) x
  let e₀ := chartAt E x
  let L : (Fin (Module.finrank ℂ E) → ℂ) ≃L[ℂ] E :=
    (Module.finBasis ℂ E).equivFun.symm.toContinuousLinearEquiv
  let V : Opens (Fin (Module.finrank ℂ E) → ℂ) :=
    ⟨Subtype.val '' (Ψ ⁻¹' e₀.source),
      W.isOpen.isOpenMap_subtype_val _ (e₀.open_source.preimage hΨ.contMDiff.continuous)⟩
  have hwV : w.1 ∈ V := ⟨w, mem_chart_source E x, rfl⟩
  let wV : V := ⟨w.1, hwV⟩
  let ι : V → W := fun v ↦ ⟨v.1, by obtain ⟨y, _, hy⟩ := v.2; exact hy ▸ y.2⟩
  have hι_mem (v : V) : Ψ (ι v) ∈ e₀.source := by
    obtain ⟨y, hy, hy1⟩ := v.2
    have : ι v = y := Subtype.ext hy1.symm
    rwa [this]
  have hι_diffeo : IsLocalDiffeomorph 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ)
      𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) ∞ ι := by
    let Φι : PartialDiffeomorph 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ)
        𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) V W ∞ :=
      { toFun := ι
        invFun := fun y ↦ if hy : y.1 ∈ V then ⟨y.1, hy⟩ else wV
        source := Set.univ
        target := {y : W | y.1 ∈ V}
        map_source' := fun z _ ↦ z.2
        map_target' := fun _ _ ↦ trivial
        left_inv' := fun z _ ↦ by
          have hz : (ι z).1 ∈ V := z.2
          simp only [hz, ↓reduceDIte]
          exact Subtype.ext rfl
        right_inv' := fun y hy ↦ by
          have hy' : y.1 ∈ V := hy
          simp only [hy', ↓reduceDIte]
          exact Subtype.ext rfl
        open_source := isOpen_univ
        open_target := V.isOpen.preimage continuous_subtype_val
        contMDiffOn_toFun := fun z _ ↦
          ((TauCeti.ContMDiffAt.subtypeVal_comp_iff W ι z).mp
            (contMDiff_subtype_val (U := V) z)).contMDiffWithinAt
        contMDiffOn_invFun := fun y hy ↦ by
          have h1 : ContMDiffAt 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ)
              𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) ∞
              (fun q : W ↦ (if hq : q.1 ∈ V then (⟨q.1, hq⟩ : V) else wV).1) y :=
            (contMDiff_subtype_val (U := W) y).congr_of_eventuallyEq (by
              filter_upwards [(V.isOpen.preimage continuous_subtype_val).mem_nhds hy] with q hq
              have hq' : q.1 ∈ V := hq
              simp only [hq', ↓reduceDIte])
          exact ((TauCeti.ContMDiffAt.subtypeVal_comp_iff V _ y).mp h1).contMDiffWithinAt }
    exact fun v ↦ Φι.isLocalDiffeomorphAt 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ)
      𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) ∞ (mem_univ v)
  let Φ : V → Wx := fun v ↦
    ⟨L.symm (e₀ (Ψ (ι v))), by
      change L (L.symm (e₀ (Ψ (ι v)))) ∈ e₀.target
      rw [L.apply_symm_apply]; exact e₀.map_source (hι_mem v)⟩
  have hcomp_eq : Ψx ∘ Φ = Ψ ∘ ι := by
    funext v
    change e₀.symm (L (L.symm (e₀ (Ψ (ι v))))) = Ψ (ι v)
    rw [L.apply_symm_apply]
    exact e₀.left_inv (hι_mem v)
  have hΦ_wV : Φ wV = canonicalChartBasePt x := Subtype.ext rfl
  have hΦ_diffeo : IsLocalDiffeomorph 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ)
      𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) ∞ Φ := by
    have hcomp_d : IsLocalDiffeomorph 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) 𝓘(ℂ, E) ∞ (Ψ ∘ ι) :=
      fun v ↦ (hι_diffeo v).comp (hg := hΨ (ι v))
    have hΦ_cont : Continuous Φ := by
      refine Continuous.subtype_mk ?_ _
      exact L.symm.continuous.comp
        ((e₀.continuousOn.comp_continuous (hΨ.contMDiff.continuous.comp
          hι_diffeo.contMDiff.continuous) hι_mem))
    intro v
    have hcomp_v : IsLocalDiffeomorphAt 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) 𝓘(ℂ, E) ∞
        (Ψx ∘ Φ) v := by
      rw [hcomp_eq]; exact hcomp_d v
    exact hcomp_v.of_comp_left (hΨx (Φ v)) hΦ_cont.continuousAt
  have hpull_eq (α : SmoothTwoForm 𝓘(ℝ, E) M) :
      SmoothForm.mpullback Φ (hΦ_diffeo.restrictScalars ℝ).contMDiff
          (SmoothForm.mpullback Ψx (hΨx.restrictScalars ℝ).contMDiff α) =
        SmoothForm.mpullback ι (hι_diffeo.restrictScalars ℝ).contMDiff
          (SmoothForm.mpullback Ψ (hΨ.restrictScalars ℝ).contMDiff α) := by
    rw [← LinearMap.comp_apply, ← SmoothForm.mpullback_comp,
      ← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]
    simp only [hcomp_eq]
  have h1 := calabiSChart_mpullback_holo hΦ_diffeo
    (hσ.mpullback_of_isLocalDiffeomorph hΨx) (hτ.mpullback_of_isLocalDiffeomorph hΨx) wV
  have h2 := calabiSChart_mpullback_holo hι_diffeo
    (hσ.mpullback_of_isLocalDiffeomorph hΨ) (hτ.mpullback_of_isLocalDiffeomorph hΨ) wV
  have heq_chart := calabiSChart_congr
    ((hσ.mpullback_of_isLocalDiffeomorph hΨx).mpullback_of_isLocalDiffeomorph hΦ_diffeo)
    ((hσ.mpullback_of_isLocalDiffeomorph hΨ).mpullback_of_isLocalDiffeomorph hι_diffeo)
    ((hτ.mpullback_of_isLocalDiffeomorph hΨx).mpullback_of_isLocalDiffeomorph hΦ_diffeo)
    ((hτ.mpullback_of_isLocalDiffeomorph hΨ).mpullback_of_isLocalDiffeomorph hι_diffeo)
    (hpull_eq σ) (hpull_eq τ) wV
  calc calabiS hσ hτ (Ψ w)
      = calabiSChart (hσ.mpullback_of_isLocalDiffeomorph hΨx)
          (hτ.mpullback_of_isLocalDiffeomorph hΨx) (Φ wV) := by rw [hΦ_wV]; rfl
    _ = calabiSChart ((hσ.mpullback_of_isLocalDiffeomorph hΨx).mpullback_of_isLocalDiffeomorph
          hΦ_diffeo)
          ((hτ.mpullback_of_isLocalDiffeomorph hΨx).mpullback_of_isLocalDiffeomorph
          hΦ_diffeo) wV := h1.symm
    _ = calabiSChart ((hσ.mpullback_of_isLocalDiffeomorph hΨ).mpullback_of_isLocalDiffeomorph
          hι_diffeo)
          ((hτ.mpullback_of_isLocalDiffeomorph hΨ).mpullback_of_isLocalDiffeomorph
          hι_diffeo) wV := heq_chart
    _ = calabiSChart (hσ.mpullback_of_isLocalDiffeomorph hΨ)
          (hτ.mpullback_of_isLocalDiffeomorph hΨ) (ι wV) := h2
    _ = calabiSChart (hσ.mpullback_of_isLocalDiffeomorph hΨ)
          (hτ.mpullback_of_isLocalDiffeomorph hΨ) w := by
        have : ι wV = w := Subtype.ext rfl
        rw [this]

/-- Smoothness of the global Calabi invariant `calabiS hσ hτ : M → ℝ`. -/
theorem contMDiff_calabiS {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (calabiS hσ hτ) := by
  intro x
  let hΨx := canonicalChartMap_isLocalDiffeomorph (E := E) x
  have hΨxR := (hΨx.restrictScalars ℝ) (canonicalChartBasePt x)
  have hcomp_sm : ContMDiffAt 𝓘(ℝ, Fin (Module.finrank ℂ E) → ℂ) 𝓘(ℝ, ℝ) ∞
      (calabiS hσ hτ ∘ canonicalChartMap (E := E) x) (canonicalChartBasePt x) := by
    have hfun : (calabiS hσ hτ ∘ canonicalChartMap (E := E) x) =
        calabiSChart (hσ.mpullback_of_isLocalDiffeomorph hΨx)
          (hτ.mpullback_of_isLocalDiffeomorph hΨx) :=
      funext fun w ↦ calabiS_comp_holo rfl hσ hτ hΨx w
    rw [hfun]
    exact contMDiff_calabiSChart _ _ _
  have h1 := (hΨxR.contMDiffAt_comp_iff (m := ∞) le_rfl).mp hcomp_sm
  rwa [canonicalChartMap_basePt (E := E) x] at h1

theorem calabiS_nonneg {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E) (x : M) :
    0 ≤ calabiS hσ hτ x :=
  calabiSChart_nonneg _ _ _

end GlobalCalabiScalar

end TauCeti

end
