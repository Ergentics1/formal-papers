/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.CalabiInvariant

/-!
# Calabi Bochner Formula and Kähler 2nd Bianchi Identity

This module defines coordinate `(1, 0)` and `(0, 1)` covariant derivatives on `(1, 2)`-tensors,
proves metric compatibility of `calabiInner`, derives the pointwise Bochner lower bound for
`(∂̄_p ∂_p S).re`, and establishes the lowered curvature symmetries, Monge–Ampère Ricci trace,
and Kähler 2nd Bianchi identity.

## Main declarations

* `TauCeti.covDel`, `TauCeti.covDelBar`: coordinate `(1, 0)` and `(0, 1)` covariant derivatives on
  `(1, 2)`-tensors with respect to a Kähler metric.
* `TauCeti.wirtDel_calabiInner`, `TauCeti.wirtDelBar_calabiInner`: metric compatibility of
  `calabiInner` with `covDel` and `covDelBar`.
* `TauCeti.wirtDelBar_wirtDel_calabiS_ge`: pointwise Bochner lower bound for `(∂̄_p ∂_p S).re`.
* `TauCeti.curvT`, `TauCeti.rTarget`: lowered Kähler curvature tensor and Monge–Ampère Ricci
  target.
* `TauCeti.sum_inv_curvT_eq_rTarget`, `TauCeti.bianchi_symm`: Monge–Ampère Ricci trace and
  Kähler 2nd Bianchi symmetry.
-/

public section

noncomputable section

open scoped Manifold ContDiff Matrix Topology ComplexConjugate ComplexOrder
open scoped Matrix.Norms.Elementwise TauCeti.ComplexManifold
open Set Filter TopologicalSpace Matrix

namespace TauCeti

/-! ### Part 1: Covariant derivatives and Bochner inequality for `calabiSChart` -/

section CovariantDerivatives

variable {n : ℕ} {U : Opens (Fin n → ℂ)}

/-- Coordinate `(1, 0)` covariant derivative `(∇_p X)^k_{c b}` of a `(1, 2)`-tensor field `X`
with respect to a Kähler form `η`. -/
def covDel (η : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U)
    (X : (Fin n → ℂ) → Fin n → Fin n → Fin n → ℂ) (p : Fin n)
    (w : Fin n → ℂ) (k c b : Fin n) : ℂ :=
  wirtDel (fun u ↦ X u k c b) w p +
    (∑ m : Fin n, chrExt η w k p m * X w m c b) -
    (∑ m : Fin n, chrExt η w m p c * X w k m b) -
    ∑ m : Fin n, chrExt η w m p b * X w k c m

/-- Coordinate `(0, 1)` covariant derivative `(∇̄_q X)^k_{c b} = ∂̄_q X^k_{c b}` of a
`(1, 2)`-tensor field `X`. -/
def covDelBar (X : (Fin n → ℂ) → Fin n → Fin n → Fin n → ℂ) (q : Fin n)
    (w : Fin n → ℂ) (k c b : Fin n) : ℂ :=
  wirtDelBar (fun u ↦ X u k c b) w q

theorem covDel_def (η : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U)
    (X : (Fin n → ℂ) → Fin n → Fin n → Fin n → ℂ) (p : Fin n)
    (w : Fin n → ℂ) (k c b : Fin n) :
    covDel η X p w k c b =
      wirtDel (fun u ↦ X u k c b) w p +
        (∑ m : Fin n, chrExt η w k p m * X w m c b) -
        (∑ m : Fin n, chrExt η w m p c * X w k m b) -
        ∑ m : Fin n, chrExt η w m p b * X w k c m := by
  rw [covDel]

theorem covDelBar_def (X : (Fin n → ℂ) → Fin n → Fin n → Fin n → ℂ) (q : Fin n)
    (w : Fin n → ℂ) (k c b : Fin n) :
    covDelBar X q w k c b = wirtDelBar (fun u ↦ X u k c b) w q := by
  rw [covDelBar]

@[simp]
theorem covDel_zero (η : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U) (p : Fin n)
    (w : Fin n → ℂ) (k c b : Fin n) :
    covDel η 0 p w k c b = 0 := by
  rw [covDel]
  have h0 : wirtDel (fun _ : Fin n → ℂ ↦ (0 : ℂ)) w p = 0 := by
    rw [wirtDel_def]; simp
  simp [h0]

@[simp]
theorem covDelBar_zero (q : Fin n) (w : Fin n → ℂ) (k c b : Fin n) :
    covDelBar (n := n) 0 q w k c b = 0 := by
  rw [covDelBar]
  rw [wirtDelBar_def]; simp

theorem covDel_sub (η : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U)
    {X Y : (Fin n → ℂ) → Fin n → Fin n → Fin n → ℂ} {w : Fin n → ℂ}
    (hX : ∀ k c b, DifferentiableAt ℝ (fun u ↦ X u k c b) w)
    (hY : ∀ k c b, DifferentiableAt ℝ (fun u ↦ Y u k c b) w) (p k c b : Fin n) :
    covDel η (fun u a d e ↦ X u a d e - Y u a d e) p w k c b =
      covDel η X p w k c b - covDel η Y p w k c b := by
  simp only [covDel, wirtDel_sub (hX k c b) (hY k c b) p, mul_sub, Finset.sum_sub_distrib]
  ring

theorem covDelBar_sub {X Y : (Fin n → ℂ) → Fin n → Fin n → Fin n → ℂ} {w : Fin n → ℂ}
    (hX : ∀ k c b, DifferentiableAt ℝ (fun u ↦ X u k c b) w)
    (hY : ∀ k c b, DifferentiableAt ℝ (fun u ↦ Y u k c b) w) (q k c b : Fin n) :
    covDelBar (fun u a d e ↦ X u a d e - Y u a d e) q w k c b =
      covDelBar X q w k c b - covDelBar Y q w k c b := by
  simp only [covDelBar, wirtDelBar_sub (hX k c b) (hY k c b) q]

theorem contDiffAt_covDel {η : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hη : η.IsKahlerForm (Fin n → ℂ))
    {X : (Fin n → ℂ) → Fin n → Fin n → Fin n → ℂ} {z : U}
    (hX : ∀ k c b, ContDiffAt ℝ ∞ (fun u ↦ X u k c b) z.1) (p k c b : Fin n) :
    ContDiffAt ℝ ∞ (fun w ↦ covDel η X p w k c b) z.1 := by
  unfold covDel
  refine (((contDiffAt_wirtDel (k := ∞) (hX k c b) p).add
    (ContDiffAt.sum fun m _ ↦ (contDiffAt_chrExt hη z k p m).mul (hX m c b))).sub
    (ContDiffAt.sum fun m _ ↦ (contDiffAt_chrExt hη z m p c).mul (hX k m b))).sub
    (ContDiffAt.sum fun m _ ↦ (contDiffAt_chrExt hη z m p b).mul (hX k c m))

theorem contDiffAt_covDelBar {X : (Fin n → ℂ) → Fin n → Fin n → Fin n → ℂ} {z : Fin n → ℂ}
    (hX : ∀ k c b, ContDiffAt ℝ ∞ (fun u ↦ X u k c b) z) (q k c b : Fin n) :
    ContDiffAt ℝ ∞ (fun w ↦ covDelBar X q w k c b) z :=
  contDiffAt_wirtDelBar (k := ∞) (hX k c b) q

/-- Matrix identity `∂_p H_{l k} = ∑ m, H_{l m} Γ^m_{p k}`. -/
theorem wirtDel_extZero_hermMat_eq_sum_chrExt {η : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hη : η.IsKahlerForm (Fin n → ℂ)) (z : U) (l k p : Fin n) :
    wirtDel (fun u ↦ extZero (hermMat η) u l k) z.1 p =
      ∑ m : Fin n, extZero (hermMat η) z.1 l m * chrExt η z.1 m p k := by
  have hunit : IsUnit (extZero (hermMat η) z.1).det := by
    rw [extZero_of_mem _ z.2]
    exact isUnit_iff_ne_zero.mpr (hermMat_posDef hη z).det_pos.ne'
  simp only [chrExt_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hid (a : Fin n) :
      ∑ m : Fin n, extZero (hermMat η) z.1 l m * (extZero (hermMat η) z.1)⁻¹ m a =
        if l = a then 1 else 0 := by
    have h := congrFun (congrFun (Matrix.mul_nonsing_inv _ hunit) l) a
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  calc wirtDel (fun u ↦ extZero (hermMat η) u l k) z.1 p
      = ∑ a : Fin n, (if l = a then (1 : ℂ) else 0) *
          wirtDel (fun u ↦ extZero (hermMat η) u a k) z.1 p := by simp
    _ = ∑ a : Fin n, (∑ m : Fin n, extZero (hermMat η) z.1 l m *
          (extZero (hermMat η) z.1)⁻¹ m a) *
          wirtDel (fun u ↦ extZero (hermMat η) u a k) z.1 p :=
        Finset.sum_congr rfl fun a _ ↦ by rw [hid a]
    _ = _ := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- Inverse matrix identity `∂_p (H⁻¹)_{c c'} = -∑ m, Γ^c_{p m} (H⁻¹)_{m c'}`. -/
theorem wirtDel_inv_extZero_hermMat_eq_neg_sum_chrExt {η : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hη : η.IsKahlerForm (Fin n → ℂ)) (z : U) (c c' p : Fin n) :
    wirtDel (fun u ↦ (extZero (hermMat η) u)⁻¹ c c') z.1 p =
      -∑ m : Fin n, chrExt η z.1 c p m * (extZero (hermMat η) z.1)⁻¹ m c' := by
  have hunit : IsUnit (extZero (hermMat η) z.1).det := by
    rw [extZero_of_mem _ z.2]
    exact isUnit_iff_ne_zero.mpr (hermMat_posDef hη z).det_pos.ne'
  rw [wirtDel_matrix_inv_entry
    (fun i j ↦ (contDiffAt_extZero_hermMat_entry η z i j).differentiableAt (by simp))
    hunit c c' p]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [chrExt_def, Finset.sum_mul]

private lemma sum6_neg {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℂ) :
    (∑ k, ∑ l, ∑ c, ∑ c', ∑ b, ∑ b', -f k l c c' b b') =
    -∑ k, ∑ l, ∑ c, ∑ c', ∑ b, ∑ b', f k l c c' b b' := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_neg_distrib _

private lemma sum7_swap_1_7 {n : ℕ}
    (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℂ) :
    (∑ k, ∑ l, ∑ c, ∑ c', ∑ b, ∑ b', ∑ m, f k l c c' b b' m) =
    ∑ m, ∑ l, ∑ c, ∑ c', ∑ b, ∑ b', ∑ k, f k l c c' b b' m := by
  calc _ = ∑ k, ∑ l, ∑ c, ∑ c', ∑ b, ∑ m, ∑ b', f k l c c' b b' m :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ c, ∑ c', ∑ m, ∑ b, ∑ b', f k l c c' b b' m :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ c, ∑ m, ∑ c', ∑ b, ∑ b', f k l c c' b b' m :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ m, ∑ c, ∑ c', ∑ b, ∑ b', f k l c c' b b' m :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k, ∑ m, ∑ l, ∑ c, ∑ c', ∑ b, ∑ b', f k l c c' b b' m :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ m, ∑ k, ∑ l, ∑ c, ∑ c', ∑ b, ∑ b', f k l c c' b b' m := Finset.sum_comm
    _ = ∑ m, ∑ l, ∑ k, ∑ c, ∑ c', ∑ b, ∑ b', f k l c c' b b' m :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ m, ∑ l, ∑ c, ∑ k, ∑ c', ∑ b, ∑ b', f k l c c' b b' m :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ m, ∑ l, ∑ c, ∑ c', ∑ k, ∑ b, ∑ b', f k l c c' b b' m :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ m, ∑ l, ∑ c, ∑ c', ∑ b, ∑ k, ∑ b', f k l c c' b b' m :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum5_swap_1_5 {n : ℕ}
    (f : Fin n → Fin n → Fin n → Fin n → Fin n → ℂ) :
    (∑ c, ∑ c', ∑ b, ∑ b', ∑ m, f c c' b b' m) =
    ∑ m, ∑ c', ∑ b, ∑ b', ∑ c, f c c' b b' m := by
  calc _ = ∑ c, ∑ c', ∑ b, ∑ m, ∑ b', f c c' b b' m :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ c', ∑ m, ∑ b, ∑ b', f c c' b b' m :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ m, ∑ c', ∑ b, ∑ b', f c c' b b' m :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ m, ∑ c, ∑ c', ∑ b, ∑ b', f c c' b b' m := Finset.sum_comm
    _ = ∑ m, ∑ c', ∑ c, ∑ b, ∑ b', f c c' b b' m :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ m, ∑ c', ∑ b, ∑ c, ∑ b', f c c' b b' m :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma calabiInner_relabel_1 {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) (G : Fin n → Fin n → ℂ)
    (X Y : Fin n → Fin n → Fin n → ℂ) :
    (∑ k : Fin n, ∑ l : Fin n, ∑ c : Fin n, ∑ c' : Fin n, ∑ b : Fin n, ∑ b' : Fin n,
      (∑ m : Fin n, A l m * G m k) * B c c' * B b b' * star (X l c' b') * Y k c b) =
    ∑ k : Fin n, ∑ l : Fin n, ∑ c : Fin n, ∑ c' : Fin n, ∑ b : Fin n, ∑ b' : Fin n,
      A l k * B c c' * B b b' * star (X l c' b') * (∑ m : Fin n, G k m * Y m c b) := by
  calc _ = ∑ k, ∑ l, ∑ c, ∑ c', ∑ b, ∑ b', ∑ m,
          A l m * B c c' * B b b' * star (X l c' b') * (G m k * Y k c b) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
              simp only [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ m, ∑ l, ∑ c, ∑ c', ∑ b, ∑ b', ∑ k,
          A l m * B c c' * B b b' * star (X l c' b') * (G m k * Y k c b) :=
        sum7_swap_1_7 (fun k l c c' b b' m ↦
          A l m * B c c' * B b b' * star (X l c' b') * (G m k * Y k c b))
    _ = _ :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              (Finset.mul_sum _ _ _).symm

private lemma calabiInner_relabel_2 {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) (G : Fin n → Fin n → ℂ)
    (X Y : Fin n → Fin n → Fin n → ℂ) :
    (∑ k : Fin n, ∑ l : Fin n, ∑ c : Fin n, ∑ c' : Fin n, ∑ b : Fin n, ∑ b' : Fin n,
      A l k * (-∑ m : Fin n, G c m * B m c') * B b b' * star (X l c' b') * Y k c b) =
    -∑ k : Fin n, ∑ l : Fin n, ∑ c : Fin n, ∑ c' : Fin n, ∑ b : Fin n, ∑ b' : Fin n,
      A l k * B c c' * B b b' * star (X l c' b') * (∑ m : Fin n, G m c * Y k m b) := by
  calc _ = ∑ k, ∑ l, ∑ c, ∑ c', ∑ b, ∑ b',
          -(∑ m, A l k * B m c' * B b b' * star (X l c' b') * (G c m * Y k c b)) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
              rw [mul_neg, neg_mul, neg_mul, neg_mul]; congr 1
              simp only [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = -∑ k, ∑ l, ∑ c, ∑ c', ∑ b, ∑ b',
          ∑ m, A l k * B m c' * B b b' * star (X l c' b') * (G c m * Y k c b) :=
        sum6_neg (fun k l c c' b b' ↦
          ∑ m, A l k * B m c' * B b b' * star (X l c' b') * (G c m * Y k c b))
    _ = -∑ k, ∑ l, ∑ m, ∑ c', ∑ b, ∑ b',
          ∑ c, A l k * B m c' * B b b' * star (X l c' b') * (G c m * Y k c b) := by
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
          sum5_swap_1_5 (fun c c' b b' m ↦
            A l k * B m c' * B b b' * star (X l c' b') * (G c m * Y k c b))
    _ = _ := by
        congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              (Finset.mul_sum _ _ _).symm

private lemma calabiInner_relabel_3 {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) (G : Fin n → Fin n → ℂ)
    (X Y : Fin n → Fin n → Fin n → ℂ) :
    (∑ k : Fin n, ∑ l : Fin n, ∑ c : Fin n, ∑ c' : Fin n, ∑ b : Fin n, ∑ b' : Fin n,
      A l k * B c c' * (-∑ m : Fin n, G b m * B m b') * star (X l c' b') * Y k c b) =
    -∑ k : Fin n, ∑ l : Fin n, ∑ c : Fin n, ∑ c' : Fin n, ∑ b : Fin n, ∑ b' : Fin n,
      A l k * B c c' * B b b' * star (X l c' b') * (∑ m : Fin n, G m b * Y k c m) := by
  calc _ = ∑ k, ∑ l, ∑ c, ∑ c', ∑ b, ∑ b',
          -(∑ m, A l k * B c c' * B m b' * star (X l c' b') * (G b m * Y k c b)) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
              rw [mul_neg, neg_mul, neg_mul]; congr 1
              simp only [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = -∑ k, ∑ l, ∑ c, ∑ c', ∑ b, ∑ b',
          ∑ m, A l k * B c c' * B m b' * star (X l c' b') * (G b m * Y k c b) :=
        sum6_neg (fun k l c c' b b' ↦
          ∑ m, A l k * B c c' * B m b' * star (X l c' b') * (G b m * Y k c b))
    _ = -∑ k, ∑ l, ∑ c, ∑ c', ∑ m, ∑ b',
          ∑ b, A l k * B c c' * B m b' * star (X l c' b') * (G b m * Y k c b) := by
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
          Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
        calc (∑ b, ∑ b', ∑ m, A l k * B c c' * B m b' * star (X l c' b') * (G b m * Y k c b))
            = ∑ b, ∑ m, ∑ b', A l k * B c c' * B m b' * star (X l c' b') * (G b m * Y k c b) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ m, ∑ b, ∑ b', A l k * B c c' * B m b' * star (X l c' b') * (G b m * Y k c b) :=
              Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := by
        congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              (Finset.mul_sum _ _ _).symm

/-- Metric compatibility of `calabiInner` for `wirtDel`:
`∂_p ⟨X, Y⟩_H = ⟨∇̄_p X, Y⟩_H + ⟨X, ∇_p Y⟩_H`. -/
theorem wirtDel_calabiInner {η : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hη : η.IsKahlerForm (Fin n → ℂ))
    {X Y : (Fin n → ℂ) → Fin n → Fin n → Fin n → ℂ} {z : U}
    (hX : ∀ k c b, DifferentiableAt ℝ (fun u ↦ X u k c b) z.1)
    (hY : ∀ k c b, DifferentiableAt ℝ (fun u ↦ Y u k c b) z.1) (p : Fin n) :
    wirtDel (fun u ↦ calabiInner (extZero (hermMat η) u) (X u) (Y u)) z.1 p =
      calabiInner (hermMat η z) (covDelBar X p z.1) (Y z.1) +
        calabiInner (hermMat η z) (X z.1) (covDel η Y p z.1) := by
  let H : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := extZero (hermMat η)
  have hH_at : H z.1 = hermMat η z := extZero_of_mem _ z.2
  have hdet_ne : (H z.1).det ≠ 0 := by rw [hH_at]; exact (hermMat_posDef hη z).det_pos.ne'
  have hH_d (i j : Fin n) : DifferentiableAt ℝ (fun u ↦ H u i j) z.1 :=
    (contDiffAt_extZero_hermMat_entry η z i j).differentiableAt (by simp)
  have hHi_d (i j : Fin n) : DifferentiableAt ℝ (fun u ↦ (H u)⁻¹ i j) z.1 :=
    (contDiffAt_matrix_inv_entry (N := 1)
      (fun r s ↦ (contDiffAt_extZero_hermMat_entry η z r s).of_le (by simp))
      hdet_ne i j).differentiableAt one_ne_zero
  have hXs_d (l c' b' : Fin n) : DifferentiableAt ℝ (fun u ↦ star (X u l c' b')) z.1 :=
    Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp z.1 (hX l c' b')
  have hprod_d (k l c c' b b' : Fin n) :
      DifferentiableAt ℝ (fun u ↦
        H u l k * (H u)⁻¹ c c' * (H u)⁻¹ b b' * star (X u l c' b') * Y u k c b) z.1 :=
    ((((hH_d l k).mul (hHi_d c c')).mul (hHi_d b b')).mul (hXs_d l c' b')).mul (hY k c b)
  have hterm (k l c c' b b' : Fin n) :
      wirtDel (fun u ↦
        H u l k * (H u)⁻¹ c c' * (H u)⁻¹ b b' * star (X u l c' b') * Y u k c b) z.1 p =
      wirtDel (fun u ↦ H u l k) z.1 p * (H z.1)⁻¹ c c' * (H z.1)⁻¹ b b' *
          star (X z.1 l c' b') * Y z.1 k c b +
        H z.1 l k * wirtDel (fun u ↦ (H u)⁻¹ c c') z.1 p * (H z.1)⁻¹ b b' *
          star (X z.1 l c' b') * Y z.1 k c b +
        H z.1 l k * (H z.1)⁻¹ c c' * wirtDel (fun u ↦ (H u)⁻¹ b b') z.1 p *
          star (X z.1 l c' b') * Y z.1 k c b +
        H z.1 l k * (H z.1)⁻¹ c c' * (H z.1)⁻¹ b b' *
          star (covDelBar X p z.1 l c' b') * Y z.1 k c b +
        H z.1 l k * (H z.1)⁻¹ c c' * (H z.1)⁻¹ b b' *
          star (X z.1 l c' b') * wirtDel (fun u ↦ Y u k c b) z.1 p := by
    have h4 : DifferentiableAt ℝ (fun u ↦
        H u l k * (H u)⁻¹ c c' * (H u)⁻¹ b b' * star (X u l c' b')) z.1 :=
      (((hH_d l k).mul (hHi_d c c')).mul (hHi_d b b')).mul (hXs_d l c' b')
    have h3 : DifferentiableAt ℝ (fun u ↦ H u l k * (H u)⁻¹ c c' * (H u)⁻¹ b b') z.1 :=
      ((hH_d l k).mul (hHi_d c c')).mul (hHi_d b b')
    have h2 : DifferentiableAt ℝ (fun u ↦ H u l k * (H u)⁻¹ c c') z.1 :=
      (hH_d l k).mul (hHi_d c c')
    rw [wirtDel_mul h4 (hY k c b) p, wirtDel_mul h3 (hXs_d l c' b') p,
      wirtDel_mul h2 (hHi_d b b') p, wirtDel_mul (hH_d l k) (hHi_d c c') p,
      wirtDel_conj (hX l c' b') p]
    simp only [covDelBar]
    ring
  have hcal_eq : (fun u ↦ calabiInner (extZero (hermMat η) u) (X u) (Y u)) =
      fun u ↦ ∑ k, ∑ l, ∑ c, ∑ c', ∑ b, ∑ b',
        H u l k * (H u)⁻¹ c c' * (H u)⁻¹ b b' * star (X u l c' b') * Y u k c b := by
    funext u; exact calabiInner_def _ _ _
  rw [hcal_eq]
  rw [wirtDel_sum Finset.univ (fun k _ ↦ DifferentiableAt.fun_sum fun l _ ↦
    DifferentiableAt.fun_sum fun c _ ↦ DifferentiableAt.fun_sum fun c' _ ↦
    DifferentiableAt.fun_sum fun b _ ↦ DifferentiableAt.fun_sum fun b' _ ↦
      hprod_d k l c c' b b')]
  have hsum_push :
      (∑ k, wirtDel (fun u ↦ ∑ l, ∑ c, ∑ c', ∑ b, ∑ b',
        H u l k * (H u)⁻¹ c c' * (H u)⁻¹ b b' * star (X u l c' b') * Y u k c b) z.1 p) =
      ∑ k, ∑ l, ∑ c, ∑ c', ∑ b, ∑ b',
        wirtDel (fun u ↦
          H u l k * (H u)⁻¹ c c' * (H u)⁻¹ b b' * star (X u l c' b') * Y u k c b) z.1 p := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [wirtDel_sum Finset.univ (fun l _ ↦ DifferentiableAt.fun_sum fun c _ ↦
      DifferentiableAt.fun_sum fun c' _ ↦ DifferentiableAt.fun_sum fun b _ ↦
      DifferentiableAt.fun_sum fun b' _ ↦ hprod_d k l c c' b b')]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [wirtDel_sum Finset.univ (fun c _ ↦ DifferentiableAt.fun_sum fun c' _ ↦
      DifferentiableAt.fun_sum fun b _ ↦ DifferentiableAt.fun_sum fun b' _ ↦
        hprod_d k l c c' b b')]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [wirtDel_sum Finset.univ (fun c' _ ↦ DifferentiableAt.fun_sum fun b _ ↦
      DifferentiableAt.fun_sum fun b' _ ↦ hprod_d k l c c' b b')]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    rw [wirtDel_sum Finset.univ (fun b _ ↦
      DifferentiableAt.fun_sum fun b' _ ↦ hprod_d k l c c' b b')]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    exact wirtDel_sum Finset.univ (fun b' _ ↦ hprod_d k l c c' b b') p
  rw [hsum_push]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hw1 (l k : Fin n) :
      wirtDel (fun u ↦ H u l k) z.1 p = ∑ m, H z.1 l m * chrExt η z.1 m p k :=
    wirtDel_extZero_hermMat_eq_sum_chrExt hη z l k p
  have hw2 (c c' : Fin n) :
      wirtDel (fun u ↦ (H u)⁻¹ c c') z.1 p = -∑ m, chrExt η z.1 c p m * (H z.1)⁻¹ m c' :=
    wirtDel_inv_extZero_hermMat_eq_neg_sum_chrExt hη z c c' p
  have hT1 :
      (∑ k, ∑ l, ∑ c, ∑ c', ∑ b, ∑ b',
        wirtDel (fun u ↦ H u l k) z.1 p * (H z.1)⁻¹ c c' * (H z.1)⁻¹ b b' *
          star (X z.1 l c' b') * Y z.1 k c b) =
      ∑ k, ∑ l, ∑ c, ∑ c', ∑ b, ∑ b',
        H z.1 l k * (H z.1)⁻¹ c c' * (H z.1)⁻¹ b b' *
          star (X z.1 l c' b') * (∑ m, chrExt η z.1 k p m * Y z.1 m c b) := by
    simp_rw [hw1]
    exact calabiInner_relabel_1 (H z.1) (H z.1)⁻¹ (fun a b ↦ chrExt η z.1 a p b) (X z.1) (Y z.1)
  have hT2 :
      (∑ k, ∑ l, ∑ c, ∑ c', ∑ b, ∑ b',
        H z.1 l k * wirtDel (fun u ↦ (H u)⁻¹ c c') z.1 p * (H z.1)⁻¹ b b' *
          star (X z.1 l c' b') * Y z.1 k c b) =
      -∑ k, ∑ l, ∑ c, ∑ c', ∑ b, ∑ b',
        H z.1 l k * (H z.1)⁻¹ c c' * (H z.1)⁻¹ b b' *
          star (X z.1 l c' b') * (∑ m, chrExt η z.1 m p c * Y z.1 k m b) := by
    simp_rw [hw2]
    exact calabiInner_relabel_2 (H z.1) (H z.1)⁻¹ (fun a b ↦ chrExt η z.1 a p b) (X z.1) (Y z.1)
  have hT3 :
      (∑ k, ∑ l, ∑ c, ∑ c', ∑ b, ∑ b',
        H z.1 l k * (H z.1)⁻¹ c c' * wirtDel (fun u ↦ (H u)⁻¹ b b') z.1 p *
          star (X z.1 l c' b') * Y z.1 k c b) =
      -∑ k, ∑ l, ∑ c, ∑ c', ∑ b, ∑ b',
        H z.1 l k * (H z.1)⁻¹ c c' * (H z.1)⁻¹ b b' *
          star (X z.1 l c' b') * (∑ m, chrExt η z.1 m p b * Y z.1 k c m) := by
    simp_rw [hw2]
    exact calabiInner_relabel_3 (H z.1) (H z.1)⁻¹ (fun a b ↦ chrExt η z.1 a p b) (X z.1) (Y z.1)
  rw [hT1, hT2, hT3]
  simp only [calabiInner_def, covDel, hH_at, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring

/-- Metric compatibility of `calabiInner` for `wirtDelBar`:
`∂̄_q ⟨X, Y⟩_H = ⟨∇_q X, Y⟩_H + ⟨X, ∇̄_q Y⟩_H`. -/
theorem wirtDelBar_calabiInner {η : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hη : η.IsKahlerForm (Fin n → ℂ))
    {X Y : (Fin n → ℂ) → Fin n → Fin n → Fin n → ℂ} {z : U}
    (hX : ∀ k c b, DifferentiableAt ℝ (fun u ↦ X u k c b) z.1)
    (hY : ∀ k c b, DifferentiableAt ℝ (fun u ↦ Y u k c b) z.1) (q : Fin n) :
    wirtDelBar (fun u ↦ calabiInner (extZero (hermMat η) u) (X u) (Y u)) z.1 q =
      calabiInner (hermMat η z) (covDel η X q z.1) (Y z.1) +
        calabiInner (hermMat η z) (X z.1) (covDelBar Y q z.1) := by
  have hev : (fun u ↦ calabiInner (extZero (hermMat η) u) (X u) (Y u)) =ᶠ[nhds z.1]
      fun u ↦ star (calabiInner (extZero (hermMat η) u) (Y u) (X u)) := by
    filter_upwards [U.isOpen.mem_nhds z.2] with u hu
    rw [extZero_of_mem _ hu]
    exact (star_calabiInner (hermMat_isHermitian hη.invariant ⟨u, hu⟩) (Y u) (X u)).symm
  have hYX_diff : DifferentiableAt ℝ
      (fun u ↦ calabiInner (extZero (hermMat η) u) (Y u) (X u)) z.1 := by
    have hdet_ne : (extZero (hermMat η) z.1).det ≠ 0 := by
      rw [extZero_of_mem _ z.2]; exact (hermMat_posDef hη z).det_pos.ne'
    have hH_d (i j : Fin n) : DifferentiableAt ℝ (fun u ↦ extZero (hermMat η) u i j) z.1 :=
      (contDiffAt_extZero_hermMat_entry η z i j).differentiableAt (by simp)
    have hHi_d (i j : Fin n) : DifferentiableAt ℝ (fun u ↦ (extZero (hermMat η) u)⁻¹ i j) z.1 :=
      (contDiffAt_matrix_inv_entry (N := 1)
        (fun r s ↦ (contDiffAt_extZero_hermMat_entry η z r s).of_le (by simp))
        hdet_ne i j).differentiableAt one_ne_zero
    simp_rw [calabiInner_def]
    refine DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun l _ ↦
      DifferentiableAt.fun_sum fun c _ ↦ DifferentiableAt.fun_sum fun c' _ ↦
      DifferentiableAt.fun_sum fun b _ ↦ DifferentiableAt.fun_sum fun b' _ ↦ ?_
    exact ((((hH_d l k).mul (hHi_d c c')).mul (hHi_d b b')).mul
      (Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp z.1 (hY l c' b'))).mul
      (hX k c b)
  rw [wirtDelBar_congr_of_eventuallyEq hev q, wirtDelBar_conj hYX_diff q,
    wirtDel_calabiInner hη hY hX q, star_add,
    star_calabiInner (hermMat_isHermitian hη.invariant z),
    star_calabiInner (hermMat_isHermitian hη.invariant z), add_comm]

/-- Pointwise Bochner inequality for `calabiSChart`: dropping the nonnegative gradient-squared
terms `‖∇̄_p D‖² + ‖∇_p D‖² ≥ 0` yields
`(∂̄_p ∂_p S).re ≥ ⟨D, ∇_p (∇̄_p D) + ∇̄_p (∇_p D)⟩_{H̃}.re`. -/
theorem wirtDelBar_wirtDel_calabiS_ge {σ τ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hσ : σ.IsKahlerForm (Fin n → ℂ)) (hτ : τ.IsKahlerForm (Fin n → ℂ)) (z : U) (p : Fin n) :
    let D : (Fin n → ℂ) → Fin n → Fin n → Fin n → ℂ := fun u k c b ↦
      chrExt τ u k c b - chrExt σ u k c b
    (calabiInner (hermMat τ z) (D z.1)
        (fun k c b ↦ covDel τ (covDelBar D p) p z.1 k c b +
          covDelBar (covDel τ D p) p z.1 k c b)).re ≤
      (wirtDelBar (fun w ↦ wirtDel
        (fun u ↦ (extZero (F := ℝ) (calabiSChart hσ hτ) u : ℂ)) w p) z.1 p).re := by
  intro D
  have hD_cd (y : U) (k c b : Fin n) : ContDiffAt ℝ ∞ (fun u ↦ D u k c b) y.1 :=
    (contDiffAt_chrExt hτ y k c b).sub (contDiffAt_chrExt hσ y k c b)
  have hS_ev : (fun u ↦ (extZero (F := ℝ) (calabiSChart hσ hτ) u : ℂ)) =ᶠ[nhds z.1]
      fun u ↦ calabiInner (extZero (hermMat τ) u) (D u) (D u) := by
    filter_upwards [U.isOpen.mem_nhds z.2] with u hu
    rw [extZero_of_mem _ hu, extZero_of_mem _ hu, calabiSChart_def]
    have hD_eq : calabiTensorD hσ hτ ⟨u, hu⟩ = D u := by
      funext k c b; exact calabiTensorD_eq_chrExt_sub hσ hτ ⟨u, hu⟩ k c b
    rw [hD_eq]
    have hreal : star (calabiInner (hermMat τ ⟨u, hu⟩) (D u) (D u)) =
        calabiInner (hermMat τ ⟨u, hu⟩) (D u) (D u) :=
      star_calabiInner (hermMat_isHermitian hτ.invariant ⟨u, hu⟩) (D u) (D u)
    exact Complex.ext rfl (by
      have him := congrArg Complex.im hreal
      simp only [Complex.star_def, Complex.conj_im] at him
      simpa using (by linarith : (0 : ℝ) = (calabiInner (hermMat τ ⟨u, hu⟩) (D u) (D u)).im))
  have hdel_ev : (fun w ↦ wirtDel
      (fun u ↦ (extZero (F := ℝ) (calabiSChart hσ hτ) u : ℂ)) w p) =ᶠ[nhds z.1]
      fun w ↦ calabiInner (extZero (hermMat τ) w) (covDelBar D p w) (D w) +
        calabiInner (extZero (hermMat τ) w) (D w) (covDel τ D p w) := by
    filter_upwards [hS_ev.eventually_nhds, U.isOpen.mem_nhds z.2] with w hw1 hw2
    rw [wirtDel_congr_of_eventuallyEq hw1 p,
      wirtDel_calabiInner hτ (fun k c b ↦ (hD_cd ⟨w, hw2⟩ k c b).differentiableAt (by simp))
        (fun k c b ↦ (hD_cd ⟨w, hw2⟩ k c b).differentiableAt (by simp)) p,
      extZero_of_mem _ hw2]
  have hD_d (k c b : Fin n) : DifferentiableAt ℝ (fun u ↦ D u k c b) z.1 :=
    (hD_cd z k c b).differentiableAt (by simp)
  have hdelD_d (k c b : Fin n) : DifferentiableAt ℝ (fun u ↦ covDel τ D p u k c b) z.1 :=
    (contDiffAt_covDel hτ (hD_cd z) p k c b).differentiableAt (by simp)
  have hbarD_d (k c b : Fin n) : DifferentiableAt ℝ (fun u ↦ covDelBar D p u k c b) z.1 :=
    (contDiffAt_covDelBar (hD_cd z) p k c b).differentiableAt (by simp)
  have hinner_d (X Y : (Fin n → ℂ) → Fin n → Fin n → Fin n → ℂ)
      (hXd : ∀ k c b, DifferentiableAt ℝ (fun u ↦ X u k c b) z.1)
      (hYd : ∀ k c b, DifferentiableAt ℝ (fun u ↦ Y u k c b) z.1) :
      DifferentiableAt ℝ (fun u ↦ calabiInner (extZero (hermMat τ) u) (X u) (Y u)) z.1 := by
    have hdet_ne : (extZero (hermMat τ) z.1).det ≠ 0 := by
      rw [extZero_of_mem _ z.2]; exact (hermMat_posDef hτ z).det_pos.ne'
    have hH_d (i j : Fin n) : DifferentiableAt ℝ (fun u ↦ extZero (hermMat τ) u i j) z.1 :=
      (contDiffAt_extZero_hermMat_entry τ z i j).differentiableAt (by simp)
    have hHi_d (i j : Fin n) : DifferentiableAt ℝ (fun u ↦ (extZero (hermMat τ) u)⁻¹ i j) z.1 :=
      (contDiffAt_matrix_inv_entry (N := 1)
        (fun r s ↦ (contDiffAt_extZero_hermMat_entry τ z r s).of_le (by simp))
        hdet_ne i j).differentiableAt one_ne_zero
    simp_rw [calabiInner_def]
    refine DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun l _ ↦
      DifferentiableAt.fun_sum fun c _ ↦ DifferentiableAt.fun_sum fun c' _ ↦
      DifferentiableAt.fun_sum fun b _ ↦ DifferentiableAt.fun_sum fun b' _ ↦ ?_
    exact ((((hH_d l k).mul (hHi_d c c')).mul (hHi_d b b')).mul
      (Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp z.1 (hXd l c' b'))).mul
      (hYd k c b)
  rw [wirtDelBar_congr_of_eventuallyEq hdel_ev p,
    wirtDelBar_add (hinner_d _ _ hbarD_d hD_d) (hinner_d _ _ hD_d hdelD_d) p,
    wirtDelBar_calabiInner hτ hbarD_d hD_d p,
    wirtDelBar_calabiInner hτ hD_d hdelD_d p]
  have h1_nn : 0 ≤ (calabiInner (hermMat τ z) (covDelBar D p z.1) (covDelBar D p z.1)).re :=
    calabiInner_self_re_nonneg (hermMat_posDef hτ z) _
  have h2_nn : 0 ≤ (calabiInner (hermMat τ z) (covDel τ D p z.1) (covDel τ D p z.1)).re :=
    calabiInner_self_re_nonneg (hermMat_posDef hτ z) _
  have hsym : (calabiInner (hermMat τ z) (covDel τ (covDelBar D p) p z.1) (D z.1)).re =
      (calabiInner (hermMat τ z) (D z.1) (covDel τ (covDelBar D p) p z.1)).re := by
    have hst := star_calabiInner (hermMat_isHermitian hτ.invariant z)
      (D z.1) (covDel τ (covDelBar D p) p z.1)
    rw [← hst]; exact Complex.conj_re _
  have hadd : calabiInner (hermMat τ z) (D z.1)
      (fun k c b ↦ covDel τ (covDelBar D p) p z.1 k c b +
        covDelBar (covDel τ D p) p z.1 k c b) =
      calabiInner (hermMat τ z) (D z.1) (covDel τ (covDelBar D p) p z.1) +
        calabiInner (hermMat τ z) (D z.1) (covDelBar (covDel τ D p) p z.1) :=
    calabiInner_add_right _ _ _ _
  rw [hadd, Complex.add_re, Complex.add_re, Complex.add_re, Complex.add_re, hsym]
  linarith

end CovariantDerivatives

/-! ### Part 2: Ricci commutator, curvature symmetries, and Kähler 2nd Bianchi identity -/

section CurvatureAndBianchi

variable {n : ℕ} {U : Opens (Fin n → ℂ)}

/-- Commutator identity `(∇̄_p ∇_p X - ∇_p ∇̄_p X)^k_{c b}` on `(1, 2)`-tensors. -/
theorem covDelBar_covDel_sub {η : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hη : η.IsKahlerForm (Fin n → ℂ))
    {X : (Fin n → ℂ) → Fin n → Fin n → Fin n → ℂ} {z : U}
    (hX : ∀ k c b, ContDiffAt ℝ 2 (fun u ↦ X u k c b) z.1) (p k c b : Fin n) :
    covDelBar (covDel η X p) p z.1 k c b - covDel η (covDelBar X p) p z.1 k c b =
      (∑ m : Fin n, wirtDelBar (fun u ↦ chrExt η u k p m) z.1 p * X z.1 m c b) -
        (∑ m : Fin n, wirtDelBar (fun u ↦ chrExt η u m p c) z.1 p * X z.1 k m b) -
        ∑ m : Fin n, wirtDelBar (fun u ↦ chrExt η u m p b) z.1 p * X z.1 k c m := by
  have hXd (a d e : Fin n) : DifferentiableAt ℝ (fun u ↦ X u a d e) z.1 :=
    (hX a d e).differentiableAt (by simp)
  have hGd (a d e : Fin n) : DifferentiableAt ℝ (fun u ↦ chrExt η u a d e) z.1 :=
    (contDiffAt_chrExt hη z a d e).differentiableAt (by simp)
  have hdelX_d : DifferentiableAt ℝ (fun u ↦ wirtDel (fun v ↦ X v k c b) u p) z.1 :=
    (contDiffAt_wirtDel (k := 1) (hX k c b) p).differentiableAt (by simp)
  have hs1 : DifferentiableAt ℝ (fun u ↦ ∑ m, chrExt η u k p m * X u m c b) z.1 :=
    DifferentiableAt.fun_sum fun m _ ↦ (hGd k p m).mul (hXd m c b)
  have hs2 : DifferentiableAt ℝ (fun u ↦ ∑ m, chrExt η u m p c * X u k m b) z.1 :=
    DifferentiableAt.fun_sum fun m _ ↦ (hGd m p c).mul (hXd k m b)
  have hs3 : DifferentiableAt ℝ (fun u ↦ ∑ m, chrExt η u m p b * X u k c m) z.1 :=
    DifferentiableAt.fun_sum fun m _ ↦ (hGd m p b).mul (hXd k c m)
  dsimp only [covDelBar, covDel]
  rw [wirtDelBar_sub ((hdelX_d.fun_add hs1).fun_sub hs2) hs3 p,
    wirtDelBar_sub (hdelX_d.fun_add hs1) hs2 p,
    wirtDelBar_add hdelX_d hs1 p,
    wirtDelBar_sum Finset.univ (fun m _ ↦ (hGd k p m).fun_mul (hXd m c b)),
    wirtDelBar_sum Finset.univ (fun m _ ↦ (hGd m p c).fun_mul (hXd k m b)),
    wirtDelBar_sum Finset.univ (fun m _ ↦ (hGd m p b).fun_mul (hXd k c m)),
    wirtDelBar_wirtDel_comm (hX k c b) p p]
  have hr1 : (∑ m, wirtDelBar (fun u ↦ chrExt η u k p m * X u m c b) z.1 p) =
      (∑ m, wirtDelBar (fun u ↦ chrExt η u k p m) z.1 p * X z.1 m c b) +
        ∑ m, chrExt η z.1 k p m * wirtDelBar (fun u ↦ X u m c b) z.1 p := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ wirtDelBar_mul (hGd k p m) (hXd m c b) p
  have hr2 : (∑ m, wirtDelBar (fun u ↦ chrExt η u m p c * X u k m b) z.1 p) =
      (∑ m, wirtDelBar (fun u ↦ chrExt η u m p c) z.1 p * X z.1 k m b) +
        ∑ m, chrExt η z.1 m p c * wirtDelBar (fun u ↦ X u k m b) z.1 p := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ wirtDelBar_mul (hGd m p c) (hXd k m b) p
  have hr3 : (∑ m, wirtDelBar (fun u ↦ chrExt η u m p b * X u k c m) z.1 p) =
      (∑ m, wirtDelBar (fun u ↦ chrExt η u m p b) z.1 p * X z.1 k c m) +
        ∑ m, chrExt η z.1 m p b * wirtDelBar (fun u ↦ X u k c m) z.1 p := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ wirtDelBar_mul (hGd m p b) (hXd k c m) p
  rw [hr1, hr2, hr3]
  ring

/-- Lowered Kähler curvature tensor `R_{l b c q} = ∑ k, H_{l k} ∂̄_q Γ^k_{c b}`. -/
def curvT (η : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U) (w : Fin n → ℂ) (l b c q : Fin n) : ℂ :=
  ∑ k : Fin n, extZero (hermMat η) w l k * wirtDelBar (fun u ↦ chrExt η u k c b) w q

@[simp]
theorem curvT_apply (η : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U) (w : Fin n → ℂ) (l b c q : Fin n) :
    curvT η w l b c q =
      ∑ k : Fin n, extZero (hermMat η) w l k * wirtDelBar (fun u ↦ chrExt η u k c b) w q := by
  rw [curvT]

theorem contDiffAt_curvT {η : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U} (hη : η.IsKahlerForm (Fin n → ℂ))
    (z : U) (l b c q : Fin n) :
    ContDiffAt ℝ ∞ (fun w ↦ curvT η w l b c q) z.1 :=
  ContDiffAt.sum fun k _ ↦
    (contDiffAt_extZero_hermMat_entry η z l k).mul
      (contDiffAt_wirtDelBar (k := ∞) (contDiffAt_chrExt hη z k c b) q)

/-- Coordinate formula `curvT η z.1 l b c q = ∂̄_q ∂_c H_{l b} - ∑ s, (∂̄_q H_{l s}) Γ^s_{c b}`. -/
theorem curvT_eq_wirtDelBar_wirtDel_sub {η : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hη : η.IsKahlerForm (Fin n → ℂ)) (z : U) (l b c q : Fin n) :
    curvT η z.1 l b c q =
      wirtDelBar (fun u ↦ wirtDel (fun v ↦ extZero (hermMat η) v l b) u c) z.1 q -
        ∑ s : Fin n, wirtDelBar (fun u ↦ extZero (hermMat η) u l s) z.1 q *
          chrExt η z.1 s c b := by
  have hev : (fun u ↦ wirtDel (fun v ↦ extZero (hermMat η) v l b) u c) =ᶠ[nhds z.1]
      fun u ↦ ∑ s : Fin n, extZero (hermMat η) u l s * chrExt η u s c b := by
    filter_upwards [U.isOpen.mem_nhds z.2] with u hu
    exact wirtDel_extZero_hermMat_eq_sum_chrExt hη ⟨u, hu⟩ l b c
  have hH_d (s : Fin n) : DifferentiableAt ℝ (fun u ↦ extZero (hermMat η) u l s) z.1 :=
    (contDiffAt_extZero_hermMat_entry η z l s).differentiableAt (by simp)
  have hG_d (s : Fin n) : DifferentiableAt ℝ (fun u ↦ chrExt η u s c b) z.1 :=
    (contDiffAt_chrExt hη z s c b).differentiableAt (by simp)
  have hbar := wirtDelBar_congr_of_eventuallyEq hev q
  rw [wirtDelBar_sum Finset.univ (fun s _ ↦ (hH_d s).fun_mul (hG_d s))] at hbar
  have hexp : (∑ s : Fin n, wirtDelBar (fun u ↦ extZero (hermMat η) u l s * chrExt η u s c b)
        z.1 q) =
      (∑ s : Fin n, wirtDelBar (fun u ↦ extZero (hermMat η) u l s) z.1 q * chrExt η z.1 s c b) +
        curvT η z.1 l b c q := by
    rw [curvT, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ wirtDelBar_mul (hH_d s) (hG_d s) q
  rw [hexp] at hbar
  linear_combination -hbar

theorem curvT_symm_bc {η : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hη : η.IsKahlerForm (Fin n → ℂ)) (z : U) (l b c q : Fin n) :
    curvT η z.1 l b c q = curvT η z.1 l c b q := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine wirtDelBar_congr_of_eventuallyEq ?_ q
  filter_upwards [U.isOpen.mem_nhds z.2] with u hu
  exact chrExt_comm hη ⟨u, hu⟩ k c b

theorem curvT_symm_lq {η : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hη : η.IsKahlerForm (Fin n → ℂ)) (z : U) (l b c q : Fin n) :
    curvT η z.1 l b c q = curvT η z.1 q b c l := by
  rw [curvT_eq_wirtDelBar_wirtDel_sub hη z l b c q,
    curvT_eq_wirtDelBar_wirtDel_sub hη z q b c l]
  have h1 : wirtDelBar (fun u ↦ wirtDel (fun v ↦ extZero (hermMat η) v l b) u c) z.1 q =
      wirtDelBar (fun u ↦ wirtDel (fun v ↦ extZero (hermMat η) v q b) u c) z.1 l := by
    have hcd1 : ContDiffAt ℝ 2 (fun v ↦ extZero (hermMat η) v l b) z.1 :=
      (contDiffAt_extZero_hermMat_entry η z l b).of_le (by simp)
    have hcd2 : ContDiffAt ℝ 2 (fun v ↦ extZero (hermMat η) v q b) z.1 :=
      (contDiffAt_extZero_hermMat_entry η z q b).of_le (by simp)
    have hev : (fun u ↦ wirtDelBar (fun v ↦ extZero (hermMat η) v l b) u q) =ᶠ[nhds z.1]
        fun u ↦ wirtDelBar (fun v ↦ extZero (hermMat η) v q b) u l := by
      filter_upwards [U.isOpen.mem_nhds z.2] with u hu
      exact wirtDelBar_hermMat_comm hη ⟨u, hu⟩ l b q
    rw [wirtDelBar_wirtDel_comm hcd1 q c, wirtDel_congr_of_eventuallyEq hev c,
      ← wirtDelBar_wirtDel_comm hcd2 l c]
  have h2 (s : Fin n) :
      wirtDelBar (fun u ↦ extZero (hermMat η) u l s) z.1 q =
        wirtDelBar (fun u ↦ extZero (hermMat η) u q s) z.1 l :=
    wirtDelBar_hermMat_comm hη z l s q
  rw [h1]
  congr 1
  exact Finset.sum_congr rfl fun s _ ↦ by rw [h2 s]

/-- Ricci trace of `curvT`: `∑ p q, (H⁻¹)_{p q} curvT_{l b p q} = ∑ p, ∂̄_l Γ^p_{b p}`. -/
theorem sum_inv_curvT_eq_sum_wirtDelBar_chrExt {η : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hη : η.IsKahlerForm (Fin n → ℂ)) (z : U) (l b : Fin n) :
    ∑ p : Fin n, ∑ q : Fin n, (extZero (hermMat η) z.1)⁻¹ p q * curvT η z.1 l b p q =
      ∑ p : Fin n, wirtDelBar (fun u ↦ chrExt η u p b p) z.1 l := by
  have hunit : IsUnit (extZero (hermMat η) z.1).det := by
    rw [extZero_of_mem _ z.2]
    exact isUnit_iff_ne_zero.mpr (hermMat_posDef hη z).det_pos.ne'
  have hrew (p q : Fin n) :
      curvT η z.1 l b p q =
        ∑ k : Fin n, extZero (hermMat η) z.1 q k * wirtDelBar (fun u ↦ chrExt η u k b p) z.1 l := by
    rw [curvT_symm_lq hη z l b p q, curvT_symm_bc hη z q b p l, curvT]
  simp_rw [hrew, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]
  have hid (k : Fin n) :
      ∑ q : Fin n, (extZero (hermMat η) z.1)⁻¹ p q * extZero (hermMat η) z.1 q k =
        if p = k then 1 else 0 := by
    have h := congrFun (congrFun (Matrix.nonsing_inv_mul _ hunit) p) k
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  calc ∑ k : Fin n, ∑ q : Fin n, (extZero (hermMat η) z.1)⁻¹ p q *
          (extZero (hermMat η) z.1 q k * wirtDelBar (fun u ↦ chrExt η u k b p) z.1 l)
      = ∑ k : Fin n, (∑ q : Fin n, (extZero (hermMat η) z.1)⁻¹ p q *
          extZero (hermMat η) z.1 q k) * wirtDelBar (fun u ↦ chrExt η u k b p) z.1 l := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ ↦ by ring
    _ = ∑ k : Fin n, (if p = k then (1 : ℂ) else 0) *
          wirtDelBar (fun u ↦ chrExt η u k b p) z.1 l :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hid k]
    _ = wirtDelBar (fun u ↦ chrExt η u p b p) z.1 l := by simp

/-- Holomorphic log-determinant identity: `∂_b (log (det H).re) = ∑ p, Γ^p_{b p}`. -/
private lemma wirtDel_log_det_eq_sum_chrExt {η : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hη : η.IsKahlerForm (Fin n → ℂ)) (z : U) (b : Fin n) :
    wirtDel (fun u ↦ (Real.log (extZero (hermMat η) u).det.re : ℂ)) z.1 b =
      ∑ p : Fin n, chrExt η z.1 p b p := by
  have hH_eq : extZero (hermMat η) z.1 = hermMat η z := extZero_of_mem _ z.2
  have hpos := hermMat_posDef hη z
  have hdet_ne : (extZero (hermMat η) z.1).det ≠ 0 := by rw [hH_eq]; exact hpos.det_pos.ne'
  have hdet_pos : 0 < (extZero (hermMat η) z.1).det.re := by
    rw [hH_eq]; exact (RCLike.pos_iff.mp hpos.det_pos).1
  have hdet_real : (extZero (hermMat η) z.1).det = ((extZero (hermMat η) z.1).det.re : ℂ) := by
    rw [hH_eq]; exact Complex.ext rfl (RCLike.pos_iff.mp hpos.det_pos).2
  have hH_diff : DifferentiableAt ℝ (extZero (hermMat η)) z.1 :=
    (contDiffAt_extZero_hermMat η z).differentiableAt (by simp)
  have hdet_cd : ContDiffAt ℝ 1 (fun u ↦ (extZero (hermMat η) u).det) z.1 := by
    have hleib : (fun u ↦ (extZero (hermMat η) u).det) =
        fun u ↦ ∑ p : Equiv.Perm (Fin n),
          (Equiv.Perm.sign p : ℂ) * ∏ i : Fin n, extZero (hermMat η) u (p i) i := by
      ext u; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [hleib]
    exact ContDiffAt.sum fun p _ ↦ contDiffAt_const.mul
      (contDiffAt_prod fun i _ ↦ (contDiffAt_extZero_hermMat_entry η z (p i) i).of_le (by simp))
  have hdet_re_diff : DifferentiableAt ℝ (fun u ↦ (extZero (hermMat η) u).det.re) z.1 :=
    Complex.reCLM.differentiableAt.comp z.1 (hdet_cd.differentiableAt one_ne_zero)
  have hdet_ev : (fun u ↦ ((extZero (hermMat η) u).det.re : ℂ)) =ᶠ[nhds z.1]
      fun u ↦ (extZero (hermMat η) u).det := by
    filter_upwards [U.isOpen.mem_nhds z.2] with u hu
    rw [extZero_of_mem _ hu]
    have him := (RCLike.pos_iff.mp (hermMat_posDef hη ⟨u, hu⟩).det_pos).2
    exact Complex.ext rfl (by simpa using him.symm)
  rw [wirtDel_ofReal_log hdet_re_diff hdet_pos b,
    wirtDel_congr_of_eventuallyEq hdet_ev b,
    wirtDel_det_eq_det_mul_trace hH_diff hdet_ne b,
    ← hdet_real, ← mul_assoc, inv_mul_cancel₀ hdet_ne, one_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, chrExt_def]

/-- Monge–Ampère Ricci target `∂̄_l ∂_b F₂ + ∑ p, ∂̄_l Γ^p_{b p}`. -/
def rTarget (σ₂ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U) (F₂ : (Fin n → ℂ) → ℝ)
    (w : Fin n → ℂ) (l b : Fin n) : ℂ :=
  wirtDelBar (fun u ↦ wirtDel (fun v ↦ (F₂ v : ℂ)) u b) w l +
    ∑ p : Fin n, wirtDelBar (fun u ↦ chrExt σ₂ u p b p) w l

@[simp]
theorem rTarget_apply (σ₂ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U) (F₂ : (Fin n → ℂ) → ℝ)
    (w : Fin n → ℂ) (l b : Fin n) :
    rTarget σ₂ F₂ w l b =
      wirtDelBar (fun u ↦ wirtDel (fun v ↦ (F₂ v : ℂ)) u b) w l +
        ∑ p : Fin n, wirtDelBar (fun u ↦ chrExt σ₂ u p b p) w l := by
  rw [rTarget]

/-- For a Monge–Ampère solution `det H̃ = exp(F₂) · det H`, the Ricci trace of `curvT τ₂` equals
`rTarget σ₂ F₂` at every point of `U`. -/
theorem sum_inv_curvT_eq_rTarget {σ₂ τ₂ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hσ₂ : σ₂.IsKahlerForm (Fin n → ℂ)) (hτ₂ : τ₂.IsKahlerForm (Fin n → ℂ))
    {F₂ : (Fin n → ℂ) → ℝ}
    (hMA : ∀ w : U, (hermMat τ₂ w).det.re = Real.exp (F₂ w.1) * (hermMat σ₂ w).det.re)
    (z : U) (l b : Fin n) :
    ∑ p : Fin n, ∑ q : Fin n, (extZero (hermMat τ₂) z.1)⁻¹ p q * curvT τ₂ z.1 l b p q =
      rTarget σ₂ F₂ z.1 l b := by
  rw [sum_inv_curvT_eq_sum_wirtDelBar_chrExt hτ₂ z l b, rTarget]
  have hlog_ev : (fun u ↦ (Real.log (extZero (hermMat τ₂) u).det.re : ℂ)) =ᶠ[nhds z.1]
      fun u ↦ (F₂ u : ℂ) + (Real.log (extZero (hermMat σ₂) u).det.re : ℂ) := by
    filter_upwards [U.isOpen.mem_nhds z.2] with u hu
    rw [extZero_of_mem _ hu, extZero_of_mem _ hu, hMA ⟨u, hu⟩]
    have hpos : 0 < (hermMat σ₂ ⟨u, hu⟩).det.re :=
      (RCLike.pos_iff.mp (hermMat_posDef hσ₂ ⟨u, hu⟩).det_pos).1
    rw [Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp, Complex.ofReal_add]
  have hdel_ev : (fun u ↦ ∑ p : Fin n, chrExt τ₂ u p b p) =ᶠ[nhds z.1]
      fun u ↦ wirtDel (fun v ↦ (F₂ v : ℂ)) u b + ∑ p : Fin n, chrExt σ₂ u p b p := by
    filter_upwards [hlog_ev.eventually_nhds, U.isOpen.mem_nhds z.2] with u hu1 hu2
    rw [← wirtDel_log_det_eq_sum_chrExt hτ₂ ⟨u, hu2⟩ b,
      ← wirtDel_log_det_eq_sum_chrExt hσ₂ ⟨u, hu2⟩ b,
      wirtDel_congr_of_eventuallyEq hu1 b]
    have hlogσ_d : DifferentiableAt ℝ
        (fun v ↦ (Real.log (extZero (hermMat σ₂) v).det.re : ℂ)) u := by
      have hcd : ContDiffAt ℝ 1 (fun v ↦ (extZero (hermMat σ₂) v).det) u := by
        have hleib : (fun v ↦ (extZero (hermMat σ₂) v).det) =
            fun v ↦ ∑ p : Equiv.Perm (Fin n),
              (Equiv.Perm.sign p : ℂ) * ∏ i : Fin n, extZero (hermMat σ₂) v (p i) i := by
          ext v; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
        rw [hleib]
        exact ContDiffAt.sum fun p _ ↦ contDiffAt_const.mul
          (contDiffAt_prod fun i _ ↦
            (contDiffAt_extZero_hermMat_entry σ₂ ⟨u, hu2⟩ (p i) i).of_le (by simp))
      have hpos : 0 < (hermMat σ₂ ⟨u, hu2⟩).det.re :=
        (RCLike.pos_iff.mp (hermMat_posDef hσ₂ ⟨u, hu2⟩).det_pos).1
      have hre : DifferentiableAt ℝ (fun v ↦ (extZero (hermMat σ₂) v).det.re) u :=
        Complex.reCLM.differentiableAt.comp u (hcd.differentiableAt one_ne_zero)
      have hlog : DifferentiableAt ℝ (fun v ↦ Real.log (extZero (hermMat σ₂) v).det.re) u :=
        (Real.hasDerivAt_log (by rw [extZero_of_mem _ hu2]; exact hpos.ne')).differentiableAt.comp
          u hre
      exact Complex.ofRealCLM.differentiableAt.comp u hlog
    have hlogτ_d : DifferentiableAt ℝ
        (fun v ↦ (Real.log (extZero (hermMat τ₂) v).det.re : ℂ)) u := by
      have hcd : ContDiffAt ℝ 1 (fun v ↦ (extZero (hermMat τ₂) v).det) u := by
        have hleib : (fun v ↦ (extZero (hermMat τ₂) v).det) =
            fun v ↦ ∑ p : Equiv.Perm (Fin n),
              (Equiv.Perm.sign p : ℂ) * ∏ i : Fin n, extZero (hermMat τ₂) v (p i) i := by
          ext v; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
        rw [hleib]
        exact ContDiffAt.sum fun p _ ↦ contDiffAt_const.mul
          (contDiffAt_prod fun i _ ↦
            (contDiffAt_extZero_hermMat_entry τ₂ ⟨u, hu2⟩ (p i) i).of_le (by simp))
      have hpos : 0 < (hermMat τ₂ ⟨u, hu2⟩).det.re :=
        (RCLike.pos_iff.mp (hermMat_posDef hτ₂ ⟨u, hu2⟩).det_pos).1
      have hre : DifferentiableAt ℝ (fun v ↦ (extZero (hermMat τ₂) v).det.re) u :=
        Complex.reCLM.differentiableAt.comp u (hcd.differentiableAt one_ne_zero)
      have hlog : DifferentiableAt ℝ (fun v ↦ Real.log (extZero (hermMat τ₂) v).det.re) u :=
        (Real.hasDerivAt_log (by rw [extZero_of_mem _ hu2]; exact hpos.ne')).differentiableAt.comp
          u hre
      exact Complex.ofRealCLM.differentiableAt.comp u hlog
    have hF_d : DifferentiableAt ℝ (fun v ↦ (F₂ v : ℂ)) u := by
      have hsub : (fun v ↦ (F₂ v : ℂ)) =ᶠ[nhds u]
          fun v ↦ (Real.log (extZero (hermMat τ₂) v).det.re : ℂ) -
            (Real.log (extZero (hermMat σ₂) v).det.re : ℂ) := by
        filter_upwards [hu1] with v hv
        linear_combination -hv
      exact (hlogτ_d.sub hlogσ_d).congr_of_eventuallyEq hsub
    exact wirtDel_add hF_d hlogσ_d b
  have hchrσ_d : DifferentiableAt ℝ (fun u ↦ ∑ p : Fin n, chrExt σ₂ u p b p) z.1 :=
    DifferentiableAt.fun_sum fun p _ ↦ (contDiffAt_chrExt hσ₂ z p b p).differentiableAt (by simp)
  have hchrτ_d : DifferentiableAt ℝ (fun u ↦ ∑ p : Fin n, chrExt τ₂ u p b p) z.1 :=
    DifferentiableAt.fun_sum fun p _ ↦ (contDiffAt_chrExt hτ₂ z p b p).differentiableAt (by simp)
  have hdelF_d : DifferentiableAt ℝ (fun u ↦ wirtDel (fun v ↦ (F₂ v : ℂ)) u b) z.1 := by
    have hsub : (fun u ↦ wirtDel (fun v ↦ (F₂ v : ℂ)) u b) =ᶠ[nhds z.1]
        fun u ↦ (∑ p : Fin n, chrExt τ₂ u p b p) - ∑ p : Fin n, chrExt σ₂ u p b p := by
      filter_upwards [hdel_ev] with u hu
      linear_combination -hu
    exact (hchrτ_d.sub hchrσ_d).congr_of_eventuallyEq hsub
  rw [← wirtDelBar_sum Finset.univ (fun p _ ↦
      (contDiffAt_chrExt hτ₂ z p b p).differentiableAt (by simp)),
    wirtDelBar_congr_of_eventuallyEq hdel_ev l,
    wirtDelBar_add hdelF_d hchrσ_d l,
    wirtDelBar_sum Finset.univ (fun p _ ↦
      (contDiffAt_chrExt hσ₂ z p b p).differentiableAt (by simp))]

/-- Lowered covariant derivative of curvature:
`∑ k, H_{l k} (∇_p ∂̄_q Γ)^k_{c b} = ∂_p curvT_{l b c q} - ∑ m, Γ^m_{p c} curvT_{l b m q}
 - ∑ m, Γ^m_{p b} curvT_{l m c q}`. -/
theorem sum_hermMat_covDel_wirtDelBar_chrExt {η : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hη : η.IsKahlerForm (Fin n → ℂ)) (z : U) (p q l c b : Fin n) :
    ∑ k : Fin n, extZero (hermMat η) z.1 l k *
        covDel η (covDelBar (chrExt η) q) p z.1 k c b =
      wirtDel (fun u ↦ curvT η u l b c q) z.1 p -
        (∑ m : Fin n, chrExt η z.1 m p c * curvT η z.1 l b m q) -
        ∑ m : Fin n, chrExt η z.1 m p b * curvT η z.1 l m c q := by
  have hH_d (k : Fin n) : DifferentiableAt ℝ (fun u ↦ extZero (hermMat η) u l k) z.1 :=
    (contDiffAt_extZero_hermMat_entry η z l k).differentiableAt (by simp)
  have hbarG_d (k : Fin n) :
      DifferentiableAt ℝ (fun u ↦ wirtDelBar (fun v ↦ chrExt η v k c b) u q) z.1 :=
    (contDiffAt_wirtDelBar (k := ∞) (contDiffAt_chrExt hη z k c b) q).differentiableAt (by simp)
  have hdel_curv : wirtDel (fun u ↦ curvT η u l b c q) z.1 p =
      (∑ k : Fin n, wirtDel (fun u ↦ extZero (hermMat η) u l k) z.1 p *
          wirtDelBar (fun v ↦ chrExt η v k c b) z.1 q) +
        ∑ k : Fin n, extZero (hermMat η) z.1 l k *
          wirtDel (fun u ↦ wirtDelBar (fun v ↦ chrExt η v k c b) u q) z.1 p := by
    rw [show (fun u ↦ curvT η u l b c q) =
        fun u ↦ ∑ k, extZero (hermMat η) u l k * wirtDelBar (fun v ↦ chrExt η v k c b) u q from
      rfl,
      wirtDel_sum Finset.univ (fun k _ ↦ (hH_d k).fun_mul (hbarG_d k)), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ wirtDel_mul (hH_d k) (hbarG_d k) p
  have hterm1 :
      (∑ k : Fin n, wirtDel (fun u ↦ extZero (hermMat η) u l k) z.1 p *
          wirtDelBar (fun v ↦ chrExt η v k c b) z.1 q) =
      ∑ k : Fin n, extZero (hermMat η) z.1 l k *
        ∑ m : Fin n, chrExt η z.1 k p m * wirtDelBar (fun v ↦ chrExt η v m c b) z.1 q := by
    simp_rw [wirtDel_extZero_hermMat_eq_sum_chrExt hη z, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  have hterm2 :
      (∑ k : Fin n, extZero (hermMat η) z.1 l k *
        ∑ m : Fin n, chrExt η z.1 m p c * wirtDelBar (fun v ↦ chrExt η v k m b) z.1 q) =
      ∑ m : Fin n, chrExt η z.1 m p c * curvT η z.1 l b m q := by
    simp_rw [curvT, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hterm3 :
      (∑ k : Fin n, extZero (hermMat η) z.1 l k *
        ∑ m : Fin n, chrExt η z.1 m p b * wirtDelBar (fun v ↦ chrExt η v k c m) z.1 q) =
      ∑ m : Fin n, chrExt η z.1 m p b * curvT η z.1 l m c q := by
    simp_rw [curvT, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [covDel, covDelBar, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hterm2, hterm3, hdel_curv, hterm1]
  ring

/-- Symmetry of `∂_p Γ^s_{c b} + ∑ m, Γ^s_{p m} Γ^m_{c b}` in `(p, c)` from
`∂_p ∂_c H = ∂_c ∂_p H`. -/
private lemma wirtDel_chrExt_add_sum_comm {η : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hη : η.IsKahlerForm (Fin n → ℂ)) (z : U) (s b p c : Fin n) :
    wirtDel (fun u ↦ chrExt η u s c b) z.1 p +
        ∑ m : Fin n, chrExt η z.1 s p m * chrExt η z.1 m c b =
      wirtDel (fun u ↦ chrExt η u s p b) z.1 c +
        ∑ m : Fin n, chrExt η z.1 s c m * chrExt η z.1 m p b := by
  have hmul (a p' c' : Fin n) :
      ∑ r : Fin n, extZero (hermMat η) z.1 a r *
          (wirtDel (fun u ↦ chrExt η u r c' b) z.1 p' +
            ∑ m : Fin n, chrExt η z.1 r p' m * chrExt η z.1 m c' b) =
        wirtDel (fun u ↦ wirtDel (fun v ↦ extZero (hermMat η) v a b) u c') z.1 p' := by
    have hev : (fun u ↦ wirtDel (fun v ↦ extZero (hermMat η) v a b) u c') =ᶠ[nhds z.1]
        fun u ↦ ∑ r : Fin n, extZero (hermMat η) u a r * chrExt η u r c' b := by
      filter_upwards [U.isOpen.mem_nhds z.2] with u hu
      exact wirtDel_extZero_hermMat_eq_sum_chrExt hη ⟨u, hu⟩ a b c'
    have hH_d (r : Fin n) : DifferentiableAt ℝ (fun u ↦ extZero (hermMat η) u a r) z.1 :=
      (contDiffAt_extZero_hermMat_entry η z a r).differentiableAt (by simp)
    have hG_d (r : Fin n) : DifferentiableAt ℝ (fun u ↦ chrExt η u r c' b) z.1 :=
      (contDiffAt_chrExt hη z r c' b).differentiableAt (by simp)
    rw [wirtDel_congr_of_eventuallyEq hev p',
      wirtDel_sum Finset.univ (fun r _ ↦ (hH_d r).fun_mul (hG_d r))]
    simp_rw [wirtDel_mul (hH_d _) (hG_d _) p', mul_add, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    simp_rw [wirtDel_extZero_hermMat_eq_sum_chrExt hη z, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  have hunit : IsUnit (extZero (hermMat η) z.1).det := by
    rw [extZero_of_mem _ z.2]
    exact isUnit_iff_ne_zero.mpr (hermMat_posDef hη z).det_pos.ne'
  have hid (r : Fin n) :
      ∑ a : Fin n, (extZero (hermMat η) z.1)⁻¹ s a * extZero (hermMat η) z.1 a r =
        if s = r then 1 else 0 := by
    have h := congrFun (congrFun (Matrix.nonsing_inv_mul _ hunit) s) r
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hrec (p' c' : Fin n) :
      wirtDel (fun u ↦ chrExt η u s c' b) z.1 p' +
          ∑ m : Fin n, chrExt η z.1 s p' m * chrExt η z.1 m c' b =
        ∑ a : Fin n, (extZero (hermMat η) z.1)⁻¹ s a *
          wirtDel (fun u ↦ wirtDel (fun v ↦ extZero (hermMat η) v a b) u c') z.1 p' := by
    simp_rw [← hmul _ p' c', Finset.mul_sum]
    rw [Finset.sum_comm]
    calc _ = ∑ r : Fin n, (if s = r then (1 : ℂ) else 0) *
            (wirtDel (fun u ↦ chrExt η u r c' b) z.1 p' +
              ∑ m : Fin n, chrExt η z.1 r p' m * chrExt η z.1 m c' b) := by simp
      _ = ∑ r : Fin n, (∑ a : Fin n, (extZero (hermMat η) z.1)⁻¹ s a *
            extZero (hermMat η) z.1 a r) *
            (wirtDel (fun u ↦ chrExt η u r c' b) z.1 p' +
              ∑ m : Fin n, chrExt η z.1 r p' m * chrExt η z.1 m c' b) :=
          Finset.sum_congr rfl fun r _ ↦ by rw [hid r]
      _ = _ := Finset.sum_congr rfl fun r _ ↦ by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hrec p c, hrec c p]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [wirtDel_wirtDel_comm ((contDiffAt_extZero_hermMat_entry η z a b).of_le (by simp)) p c]

/-- **Kähler 2nd Bianchi identity**: `∑ k, H_{l k} (∇_p ∂̄_q Γ)^k_{c b}` is symmetric
in `(p, c)`. -/
theorem bianchi_symm {η : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U} (hη : η.IsKahlerForm (Fin n → ℂ))
    (z : U) (p q l c b : Fin n) :
    ∑ k : Fin n, extZero (hermMat η) z.1 l k *
        covDel η (covDelBar (chrExt η) q) p z.1 k c b =
      ∑ k : Fin n, extZero (hermMat η) z.1 l k *
        covDel η (covDelBar (chrExt η) q) c z.1 k p b := by
  have hexpand (p' c' : Fin n) :
      ∑ k : Fin n, extZero (hermMat η) z.1 l k *
          covDel η (covDelBar (chrExt η) q) p' z.1 k c' b =
        wirtDel (fun w ↦ wirtDelBar (fun u ↦ wirtDel
            (fun v ↦ extZero (hermMat η) v l b) u c') w q) z.1 p' -
          (∑ m : Fin n, chrExt η z.1 m p' c' * curvT η z.1 l b m q) -
          (∑ s : Fin n, wirtDelBar (fun u ↦ wirtDel (fun v ↦ extZero (hermMat η) v l s) u p')
              z.1 q * chrExt η z.1 s c' b +
            ∑ s : Fin n, wirtDelBar (fun u ↦ wirtDel (fun v ↦ extZero (hermMat η) v l s) u c')
              z.1 q * chrExt η z.1 s p' b) -
          ∑ s : Fin n, wirtDelBar (fun u ↦ extZero (hermMat η) u l s) z.1 q *
            (wirtDel (fun u ↦ chrExt η u s c' b) z.1 p' -
              ∑ m : Fin n, chrExt η z.1 s c' m * chrExt η z.1 m p' b) := by
    rw [sum_hermMat_covDel_wirtDelBar_chrExt hη z p' q l c' b]
    have hev : (fun u ↦ curvT η u l b c' q) =ᶠ[nhds z.1]
        fun u ↦ wirtDelBar (fun w ↦ wirtDel (fun v ↦ extZero (hermMat η) v l b) w c') u q -
          ∑ s : Fin n, wirtDelBar (fun v ↦ extZero (hermMat η) v l s) u q *
            chrExt η u s c' b := by
      filter_upwards [U.isOpen.mem_nhds z.2] with u hu
      exact curvT_eq_wirtDelBar_wirtDel_sub hη ⟨u, hu⟩ l b c' q
    have hd1 : DifferentiableAt ℝ
        (fun u ↦ wirtDelBar (fun w ↦ wirtDel (fun v ↦ extZero (hermMat η) v l b) w c') u q) z.1 :=
      (contDiffAt_wirtDelBar (k := ∞)
        (contDiffAt_wirtDel (k := ∞) (contDiffAt_extZero_hermMat_entry η z l b) c')
        q).differentiableAt (by simp)
    have hbarH_d (s : Fin n) :
        DifferentiableAt ℝ (fun u ↦ wirtDelBar (fun v ↦ extZero (hermMat η) v l s) u q) z.1 :=
      (contDiffAt_wirtDelBar (k := ∞)
        (contDiffAt_extZero_hermMat_entry η z l s) q).differentiableAt (by simp)
    have hG_d (s : Fin n) : DifferentiableAt ℝ (fun u ↦ chrExt η u s c' b) z.1 :=
      (contDiffAt_chrExt hη z s c' b).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ
        (fun u ↦ ∑ s : Fin n, wirtDelBar (fun v ↦ extZero (hermMat η) v l s) u q *
          chrExt η u s c' b) z.1 :=
      DifferentiableAt.fun_sum fun s _ ↦ (hbarH_d s).mul (hG_d s)
    rw [wirtDel_congr_of_eventuallyEq hev p', wirtDel_sub hd1 hd2 p',
      wirtDel_sum Finset.univ (fun s _ ↦ (hbarH_d s).fun_mul (hG_d s))]
    have hprod_s :
        (∑ s : Fin n, wirtDel (fun u ↦ wirtDelBar (fun v ↦ extZero (hermMat η) v l s) u q *
            chrExt η u s c' b) z.1 p') =
        (∑ s : Fin n, wirtDelBar (fun u ↦ wirtDel (fun v ↦ extZero (hermMat η) v l s) u p')
            z.1 q * chrExt η z.1 s c' b) +
          ∑ s : Fin n, wirtDelBar (fun u ↦ extZero (hermMat η) u l s) z.1 q *
            wirtDel (fun u ↦ chrExt η u s c' b) z.1 p' := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [wirtDel_mul (hbarH_d s) (hG_d s) p',
        ← wirtDelBar_wirtDel_comm ((contDiffAt_extZero_hermMat_entry η z l s).of_le (by simp))
          q p']
    have hlast :
        (∑ m : Fin n, chrExt η z.1 m p' b * curvT η z.1 l m c' q) =
        (∑ s : Fin n, wirtDelBar (fun u ↦ wirtDel (fun v ↦ extZero (hermMat η) v l s) u c')
            z.1 q * chrExt η z.1 s p' b) -
          ∑ s : Fin n, wirtDelBar (fun u ↦ extZero (hermMat η) u l s) z.1 q *
            ∑ m : Fin n, chrExt η z.1 s c' m * chrExt η z.1 m p' b := by
      simp_rw [curvT_eq_wirtDelBar_wirtDel_sub hη z l _ c' q, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun s _ ↦ by ring
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hprod_s, hlast]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hexpand p c, hexpand c p]
  have hA : wirtDel (fun w ↦ wirtDelBar (fun u ↦ wirtDel
        (fun v ↦ extZero (hermMat η) v l b) u c) w q) z.1 p =
      wirtDel (fun w ↦ wirtDelBar (fun u ↦ wirtDel
        (fun v ↦ extZero (hermMat η) v l b) u p) w q) z.1 c := by
    have hcd (a : Fin n) : ContDiffAt ℝ 2
        (fun u ↦ wirtDel (fun v ↦ extZero (hermMat η) v l b) u a) z.1 :=
      (contDiffAt_wirtDel (k := ∞) (contDiffAt_extZero_hermMat_entry η z l b) a).of_le (by simp)
    have hev : (fun w ↦ wirtDel (fun u ↦ wirtDel
        (fun v ↦ extZero (hermMat η) v l b) u c) w p) =ᶠ[nhds z.1]
        fun w ↦ wirtDel (fun u ↦ wirtDel
          (fun v ↦ extZero (hermMat η) v l b) u p) w c := by
      filter_upwards [U.isOpen.mem_nhds z.2] with w hw
      exact wirtDel_wirtDel_comm
        ((contDiffAt_extZero_hermMat_entry η ⟨w, hw⟩ l b).of_le (by simp)) p c
    rw [← wirtDelBar_wirtDel_comm (hcd c) q p, wirtDelBar_congr_of_eventuallyEq hev q,
      wirtDelBar_wirtDel_comm (hcd p) q c]
  have hB : (∑ m : Fin n, chrExt η z.1 m p c * curvT η z.1 l b m q) =
      ∑ m : Fin n, chrExt η z.1 m c p * curvT η z.1 l b m q :=
    Finset.sum_congr rfl fun m _ ↦ by rw [chrExt_comm hη z m p c]
  have hE : (∑ s : Fin n, wirtDelBar (fun u ↦ extZero (hermMat η) u l s) z.1 q *
        (wirtDel (fun u ↦ chrExt η u s c b) z.1 p -
          ∑ m : Fin n, chrExt η z.1 s c m * chrExt η z.1 m p b)) =
      ∑ s : Fin n, wirtDelBar (fun u ↦ extZero (hermMat η) u l s) z.1 q *
        (wirtDel (fun u ↦ chrExt η u s p b) z.1 c -
          ∑ m : Fin n, chrExt η z.1 s p m * chrExt η z.1 m c b) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    have hcomm := wirtDel_chrExt_add_sum_comm hη z s b p c
    linear_combination hcomm
  rw [hA, hB, hE]
  ring

end CurvatureAndBianchi

end TauCeti

end
