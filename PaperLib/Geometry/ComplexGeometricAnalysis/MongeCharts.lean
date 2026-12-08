/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeBridge
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Realification, Local Kähler Chart Matrices, Kähler Symmetry, and Finite Atlases

This module bridges complex coordinate analysis on `Fin n → ℂ` with real uniformly elliptic PDE
operators on `EuclideanSpace ℝ (Fin (2 * n))`, represents smooth `(1,1)`-forms and perturbed Kähler
metrics in centered holomorphic charts, derives the Kähler first-derivative symmetry `∂_p G_{kq} =
∂_q G_{kp}` from closedness `dσ = 0`, and constructs a fixed finite holomorphic atlas on compact `M`
with nested Euclidean balls ready for interior elliptic estimates.

## Main declarations

* `TauCeti.MongeAmpere.realIdx`, `TauCeti.MongeAmpere.imagIdx`,
  `TauCeti.MongeAmpere.realifyComplex`, `TauCeti.MongeAmpere.realifyHermitian`
* `TauCeti.MongeAmpere.isSymm_realifyHermitian`,
  `TauCeti.MongeAmpere.dotProduct_realifyHermitian_mulVec`,
  `TauCeti.MongeAmpere.toQuadraticForm'_realifyHermitian`,
  `TauCeti.MongeAmpere.uniformlyEllipticOn_realifyHermitian`,
  `TauCeti.MongeAmpere.sum_realifyHermitian_fderiv_fderiv_eq_four_trace_leviMatrix`
* `TauCeti.MongeAmpere.chartCenter`, `TauCeti.MongeAmpere.chartPoint`,
  `TauCeti.MongeAmpere.chartHermitian`, `TauCeti.MongeAmpere.contDiffOn_chartHermitian`,
  `TauCeti.MongeAmpere.chartHermitian_eq_conjTranspose_mul`,
  `TauCeti.MongeAmpere.posDef_chartHermitian`,
  `TauCeti.MongeAmpere.chartHermitian_perturbedForm`,
  `TauCeti.MongeAmpere.chartHermitian_inv_mul_trace_eq`,
  `TauCeti.MongeAmpere.chartHermitian_det_ratio_eq`
* `TauCeti.MongeAmpere.kahler_symmetry_of_extDeriv_eq_zero`,
  `TauCeti.MongeAmpere.kahler_symmetry_chartHermitian`
* `TauCeti.MongeAmpere.exists_finite_holomorphic_atlas`.
-/

public section
noncomputable section

open Complex ContinuousAlternatingMap Matrix Metric Set TauCeti TauCeti.PDE
open scoped ComplexConjugate ComplexOrder ContDiff Manifold MatrixOrder
  RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace TauCeti.MongeAmpere

/-! ### Realification Bridge `(Fin n → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * n))` -/

section Realification

/-- Real coordinate index `p ↦ p` inside `Fin (2 * n)`. -/
def realIdx {n : ℕ} (p : Fin n) : Fin (2 * n) :=
  ⟨p.1, by omega⟩

/-- Imaginary coordinate index `p ↦ n + p` inside `Fin (2 * n)`. -/
def imagIdx {n : ℕ} (p : Fin n) : Fin (2 * n) :=
  ⟨n + p.1, by omega⟩

@[simp] theorem realIdx_val {n : ℕ} (p : Fin n) : (realIdx p).1 = p.1 := by rfl

@[simp] theorem imagIdx_val {n : ℕ} (p : Fin n) : (imagIdx p).1 = n + p.1 := by rfl

theorem realIdx_ne_imagIdx {n : ℕ} (p q : Fin n) : realIdx p ≠ imagIdx q := by
  intro h
  have hv := congrArg Fin.val h
  simp only [realIdx_val, imagIdx_val] at hv
  omega

/-- Split a sum over `Fin (2 * n)` into its real (`realIdx`) and imaginary (`imagIdx`) halves. -/
theorem sum_fin_two_mul {α : Type*} [AddCommMonoid α] (n : ℕ) (f : Fin (2 * n) → α) :
    ∑ k : Fin (2 * n), f k = ∑ p : Fin n, f (realIdx p) + ∑ p : Fin n, f (imagIdx p) := by
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    finSumFinEquiv.trans (finCongr (two_mul n).symm)
  rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun p _ ↦ congrArg f ?_
    ext; simp [e, realIdx]
  · refine Finset.sum_congr rfl fun p _ ↦ congrArg f ?_
    ext; simp [e, imagIdx]; ring

/-- Canonical `ℝ`-linear equivalence `(Fin n → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * n))` sending
`z` to `(Re z₀, ..., Re z_{n-1}, Im z₀, ..., Im z_{n-1})`. -/
def realifyComplex (n : ℕ) : (Fin n → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun z := WithLp.toLp 2 fun k : Fin (2 * n) ↦
        if h : k.1 < n then (z ⟨k.1, h⟩).re else (z ⟨k.1 - n, by omega⟩).im
      invFun x := fun p : Fin n ↦ ⟨x (realIdx p), x (imagIdx p)⟩
      map_add' z w := by
        ext k
        by_cases hk : k.1 < n <;> simp [hk]
      map_smul' r z := by
        ext k
        by_cases hk : k.1 < n <;> simp [hk]
      left_inv z := by
        funext p
        apply Complex.ext
        · change (if h : p.1 < n then (z ⟨p.1, h⟩).re else _) = (z p).re
          simp [p.2]
        · change (if h : n + p.1 < n then _ else (z ⟨n + p.1 - n, _⟩).im) = (z p).im
          have hn : ¬ n + p.1 < n := by omega
          simp [hn]
      right_inv x := by
        ext k
        change (if h : k.1 < n then x (realIdx ⟨k.1, h⟩) else x (imagIdx ⟨k.1 - n, _⟩)) = x k
        by_cases hk : k.1 < n
        · simp only [hk, ↓reduceDIte]
          exact congrArg (fun j : Fin (2 * n) ↦ x j) (Fin.ext rfl)
        · simp only [hk, ↓reduceDIte]
          exact congrArg (fun j : Fin (2 * n) ↦ x j) (Fin.ext (by simp; omega)) }

@[simp] theorem realifyComplex_apply_realIdx {n : ℕ} (z : Fin n → ℂ) (p : Fin n) :
    realifyComplex n z (realIdx p) = (z p).re := by
  change (if h : p.1 < n then (z ⟨p.1, h⟩).re else _) = (z p).re
  simp [p.2]

@[simp] theorem realifyComplex_apply_imagIdx {n : ℕ} (z : Fin n → ℂ) (p : Fin n) :
    realifyComplex n z (imagIdx p) = (z p).im := by
  change (if h : n + p.1 < n then _ else (z ⟨n + p.1 - n, _⟩).im) = (z p).im
  have hn : ¬ n + p.1 < n := by omega
  simp [hn]

@[simp] theorem realifyComplex_symm_apply_re {n : ℕ} (x : EuclideanSpace ℝ (Fin (2 * n)))
    (p : Fin n) : ((realifyComplex n).symm x p).re = x (realIdx p) := by rfl

@[simp] theorem realifyComplex_symm_apply_im {n : ℕ} (x : EuclideanSpace ℝ (Fin (2 * n)))
    (p : Fin n) : ((realifyComplex n).symm x p).im = x (imagIdx p) := by rfl

theorem realifyComplex_symm_single_realIdx {n : ℕ} (p : Fin n) :
    (realifyComplex n).symm (EuclideanSpace.single (realIdx p) (1 : ℝ)) =
      Pi.single p (1 : ℂ) := by
  apply (realifyComplex n).injective
  rw [(realifyComplex n).apply_symm_apply]
  ext k
  by_cases hk : k.1 < n
  · have hEq : k = realIdx ⟨k.1, hk⟩ := Fin.ext rfl
    rw [hEq, realifyComplex_apply_realIdx]
    simp only [EuclideanSpace.single, Pi.single_apply]
    by_cases hp : ⟨k.1, hk⟩ = p
    · subst hp; simp
    · have hne : realIdx ⟨k.1, hk⟩ ≠ realIdx p := fun h ↦ hp <| Fin.ext <| by
        have := congrArg Fin.val h; simpa [realIdx_val] using this
      simp [hp, hne]
  · have hEq : k = imagIdx ⟨k.1 - n, by omega⟩ := Fin.ext (by simp; omega)
    rw [hEq, realifyComplex_apply_imagIdx]
    have hne : imagIdx ⟨k.1 - n, by omega⟩ ≠ realIdx p := (realIdx_ne_imagIdx p _).symm
    by_cases hp : ⟨k.1 - n, by omega⟩ = p
    · subst hp; simp [EuclideanSpace.single, hne]
    · simp [EuclideanSpace.single, hp, hne]

theorem realifyComplex_symm_single_imagIdx {n : ℕ} (p : Fin n) :
    (realifyComplex n).symm (EuclideanSpace.single (imagIdx p) (1 : ℝ)) =
      Pi.single p Complex.I := by
  apply (realifyComplex n).injective
  rw [(realifyComplex n).apply_symm_apply]
  ext k
  by_cases hk : k.1 < n
  · have hEq : k = realIdx ⟨k.1, hk⟩ := Fin.ext rfl
    rw [hEq, realifyComplex_apply_realIdx]
    have hne : realIdx ⟨k.1, hk⟩ ≠ imagIdx p := realIdx_ne_imagIdx _ p
    by_cases hp : ⟨k.1, hk⟩ = p
    · subst hp; simp [EuclideanSpace.single, hne]
    · simp [EuclideanSpace.single, hp, hne]
  · have hEq : k = imagIdx ⟨k.1 - n, by omega⟩ := Fin.ext (by simp; omega)
    rw [hEq, realifyComplex_apply_imagIdx]
    simp only [EuclideanSpace.single, Pi.single_apply]
    by_cases hp : ⟨k.1 - n, by omega⟩ = p
    · subst hp; simp
    · have hne : imagIdx ⟨k.1 - n, by omega⟩ ≠ imagIdx p := fun h ↦ hp <| Fin.ext <| by
        have := congrArg Fin.val h; simp at this; omega
      simp [hp, hne]

theorem norm_sq_realifyComplex {n : ℕ} (z : Fin n → ℂ) :
    ‖realifyComplex n z‖ ^ 2 = ∑ p : Fin n, ((z p).re ^ 2 + (z p).im ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, sum_fin_two_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [realifyComplex_apply_realIdx, realifyComplex_apply_imagIdx, Real.norm_eq_abs, sq_abs]

theorem dotProduct_star_self_re_eq_norm_sq {n : ℕ} (z : Fin n → ℂ) :
    (star z ⬝ᵥ z).re = ‖realifyComplex n z‖ ^ 2 := by
  rw [norm_sq_realifyComplex, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Block realification `[[Re A, -Im A], [Im A, Re A]]` of an `n × n` complex matrix `A`. -/
def realifyHermitian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of fun k l ↦
    if hk : k.1 < n then
      if hl : l.1 < n then (A ⟨k.1, hk⟩ ⟨l.1, hl⟩).re
      else -(A ⟨k.1, hk⟩ ⟨l.1 - n, by omega⟩).im
    else
      if hl : l.1 < n then (A ⟨k.1 - n, by omega⟩ ⟨l.1, hl⟩).im
      else (A ⟨k.1 - n, by omega⟩ ⟨l.1 - n, by omega⟩).re

@[simp] theorem realifyHermitian_real_real {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (p q : Fin n) :
    realifyHermitian A (realIdx p) (realIdx q) = (A p q).re := by
  simp [realifyHermitian, p.2, q.2]

@[simp] theorem realifyHermitian_real_imag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (p q : Fin n) :
    realifyHermitian A (realIdx p) (imagIdx q) = -(A p q).im := by
  have hq : ¬ n + q.1 < n := by omega
  simp [realifyHermitian, p.2, hq]

@[simp] theorem realifyHermitian_imag_real {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (p q : Fin n) :
    realifyHermitian A (imagIdx p) (realIdx q) = (A p q).im := by
  have hp : ¬ n + p.1 < n := by omega
  simp [realifyHermitian, hp, q.2]

@[simp] theorem realifyHermitian_imag_imag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (p q : Fin n) :
    realifyHermitian A (imagIdx p) (imagIdx q) = (A p q).re := by
  have hp : ¬ n + p.1 < n := by omega
  have hq : ¬ n + q.1 < n := by omega
  simp [realifyHermitian, hp, hq]

theorem realifyHermitian_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k l : Fin (2 * n)) :
    realifyHermitian A k l =
      if hk : k.1 < n then
        if hl : l.1 < n then (A ⟨k.1, hk⟩ ⟨l.1, hl⟩).re
        else -(A ⟨k.1, hk⟩ ⟨l.1 - n, by omega⟩).im
      else
        if hl : l.1 < n then (A ⟨k.1 - n, by omega⟩ ⟨l.1, hl⟩).im
        else (A ⟨k.1 - n, by omega⟩ ⟨l.1 - n, by omega⟩).re := by rfl

/-- The realification of a Hermitian matrix is real symmetric. -/
theorem isSymm_realifyHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    (realifyHermitian A).IsSymm := by
  ext k l
  rw [Matrix.transpose_apply]
  have hconj (p q : Fin n) : A q p = conj (A p q) := by
    have := congrFun (congrFun hA.eq q) p
    simpa [Matrix.conjTranspose_apply] using this.symm
  by_cases hk : k.1 < n <;> by_cases hl : l.1 < n
  · have h1 := congrArg Complex.re (hconj ⟨k.1, hk⟩ ⟨l.1, hl⟩)
    simp only [realifyHermitian, Matrix.of_apply, hk, hl, ↓reduceDIte]
    simpa using h1
  · have h1 := congrArg Complex.im (hconj ⟨k.1, hk⟩ ⟨l.1 - n, by omega⟩)
    simp only [realifyHermitian, Matrix.of_apply, hk, hl, ↓reduceDIte]
    simpa using h1
  · have h1 := congrArg Complex.im (hconj ⟨k.1 - n, by omega⟩ ⟨l.1, hl⟩)
    simp only [realifyHermitian, Matrix.of_apply, hk, hl, ↓reduceDIte]
    simp only [Complex.conj_im] at h1
    linarith
  · have h1 := congrArg Complex.re (hconj ⟨k.1 - n, by omega⟩ ⟨l.1 - n, by omega⟩)
    simp only [realifyHermitian, Matrix.of_apply, hk, hl, ↓reduceDIte]
    simpa using h1

/-- Bilinear realification identity:
`(realifyComplex n w)ᵀ (realifyHermitian A) (realifyComplex n z) = Re(wᴴ A z)`. -/
theorem dotProduct_realifyHermitian_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (w z : Fin n → ℂ) :
    (realifyComplex n w) ⬝ᵥ (realifyHermitian A *ᵥ (realifyComplex n z)) =
      (star w ⬝ᵥ (A *ᵥ z)).re := by
  simp only [dotProduct, Matrix.mulVec, Complex.re_sum, Finset.mul_sum]
  rw [sum_fin_two_mul]
  simp_rw [sum_fin_two_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [realifyComplex_apply_realIdx, realifyComplex_apply_imagIdx,
    realifyHermitian_real_real, realifyHermitian_real_imag,
    realifyHermitian_imag_real, realifyHermitian_imag_imag,
    Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Quadratic realification identity:
`(realifyHermitian A).toQuadraticForm' (realifyComplex n z) = Re(zᴴ A z)`. -/
theorem toQuadraticForm'_realifyHermitian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (z : Fin n → ℂ) :
    (realifyHermitian A).toQuadraticForm' (realifyComplex n z) = (star z ⬝ᵥ (A *ᵥ z)).re := by
  rw [Matrix.toQuadraticForm'_apply, dotProduct_realifyHermitian_mulVec]

/-- Realification preserves uniform ellipticity with the exact same constants `0 < λ ≤ Λ`. -/
theorem uniformlyEllipticOn_realifyHermitian {X : Type*} {n : ℕ} {Ω : Set X}
    {A : X → Matrix (Fin n) (Fin n) ℂ} {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hHerm : ∀ x ∈ Ω, (A x).IsHermitian)
    (hbounds : ∀ x ∈ Ω, ∀ z : Fin n → ℂ,
      lam * (star z ⬝ᵥ z).re ≤ (star z ⬝ᵥ (A x *ᵥ z)).re ∧
        (star z ⬝ᵥ (A x *ᵥ z)).re ≤ Lam * (star z ⬝ᵥ z).re) :
    UniformlyEllipticOn Ω (fun x ↦ realifyHermitian (A x)) lam Lam := by
  refine uniformlyEllipticOn_iff.mpr ⟨hlam, hlamLam, fun x hx ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩
  · let z := (realifyComplex n).symm ξ
    have hξ : ξ = realifyComplex n z := ((realifyComplex n).apply_symm_apply ξ).symm
    rw [hξ, toQuadraticForm'_realifyHermitian, ← dotProduct_star_self_re_eq_norm_sq]
    exact (hbounds x hx z).1
  · let B := realifyHermitian (A x)
    have hsym : B.IsSymm := isSymm_realifyHermitian (hHerm x hx)
    have hq (w : EuclideanSpace ℝ (Fin (2 * n))) :
        0 ≤ w.ofLp ⬝ᵥ (B *ᵥ w.ofLp) ∧ w.ofLp ⬝ᵥ (B *ᵥ w.ofLp) ≤ Lam * ‖w‖ ^ 2 := by
      let z := (realifyComplex n).symm w
      have hw : w = realifyComplex n z := ((realifyComplex n).apply_symm_apply w).symm
      rw [hw, dotProduct_realifyHermitian_mulVec, ← dotProduct_star_self_re_eq_norm_sq]
      have hb := hbounds x hx z
      have hnn : 0 ≤ (star z ⬝ᵥ z).re := by
        rw [dotProduct_star_self_re_eq_norm_sq]; positivity
      exact ⟨le_trans (mul_nonneg hlam.le hnn) hb.1, hb.2⟩
    by_cases hη0 : η = 0
    · simp [hη0]
    by_cases hξ0 : ξ = 0
    · simp [hξ0]
    have hnη : 0 < ‖η‖ := norm_pos_iff.mpr hη0
    have hnξ : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
    let u : EuclideanSpace ℝ (Fin (2 * n)) := ‖η‖⁻¹ • η
    let v : EuclideanSpace ℝ (Fin (2 * n)) := ‖ξ‖⁻¹ • ξ
    have hu1 : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hnη.ne']
    have hv1 : ‖v‖ = 1 := by
      simp [v, norm_smul, inv_mul_cancel₀ hnξ.ne']
    have hpol : 4 * (u.ofLp ⬝ᵥ (B *ᵥ v.ofLp)) =
        (u + v).ofLp ⬝ᵥ (B *ᵥ (u + v).ofLp) - (u - v).ofLp ⬝ᵥ (B *ᵥ (u - v).ofLp) := by
      have hcomm : v.ofLp ⬝ᵥ (B *ᵥ u.ofLp) = u.ofLp ⬝ᵥ (B *ᵥ v.ofLp) := by
        rw [← Matrix.dotProduct_transpose_mulVec, hsym.eq]
      simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Matrix.mulVec_add, Matrix.mulVec_sub,
        dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, hcomm]
      ring
    have hpar : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 4 := by
      have h := parallelogram_law_with_norm ℝ u v
      rw [hu1, hv1] at h
      linarith
    have hq1 := hq (u + v)
    have hq2 := hq (u - v)
    have hLam0 : 0 ≤ Lam := le_trans hlam.le hlamLam
    have huv : |u.ofLp ⬝ᵥ (B *ᵥ v.ofLp)| ≤ Lam := by
      rw [abs_le]
      constructor <;> nlinarith
    have hscale : η.ofLp ⬝ᵥ (B *ᵥ ξ.ofLp) = (‖η‖ * ‖ξ‖) * (u.ofLp ⬝ᵥ (B *ᵥ v.ofLp)) := by
      simp only [u, v, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul,
        smul_dotProduct, smul_eq_mul]
      field_simp [hnη.ne', hnξ.ne']
    change |η.ofLp ⬝ᵥ (B *ᵥ ξ.ofLp)| ≤ Lam * ‖η‖ * ‖ξ‖
    rw [hscale, abs_mul, abs_of_nonneg (mul_nonneg hnη.le hnξ.le)]
    calc ‖η‖ * ‖ξ‖ * |u.ofLp ⬝ᵥ (B *ᵥ v.ofLp)| ≤ ‖η‖ * ‖ξ‖ * Lam :=
          mul_le_mul_of_nonneg_left huv (mul_nonneg hnη.le hnξ.le)
      _ = Lam * ‖η‖ * ‖ξ‖ := by ring

/-- **Second-order realification trace identity**: for `v = u ∘ (realifyComplex n).symm` and
`x = realifyComplex n z`,
`∑_{k,l} (realifyHermitian A)_{k l} ∂_k ∂_l v(x) = 4 * Re tr_ℂ(A * L_u(z))`. -/
theorem sum_realifyHermitian_fderiv_fderiv_eq_four_trace_leviMatrix {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {u : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hu : ContDiffAt ℝ 2 u z) :
    let v : EuclideanSpace ℝ (Fin (2 * n)) → ℝ := u ∘ (realifyComplex n).symm
    let x : EuclideanSpace ℝ (Fin (2 * n)) := realifyComplex n z
    ∑ k : Fin (2 * n), ∑ l : Fin (2 * n),
        realifyHermitian A k l *
          fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) =
      4 * ((A * leviMatrix (Pi.basisFun ℂ (Fin n)) u z).trace).re := by
  intro v x
  let L : EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] (Fin n → ℂ) := (realifyComplex n).symm
  have hLx : L x = z := (realifyComplex n).symm_apply_apply z
  have hD2 (a b : EuclideanSpace ℝ (Fin (2 * n))) :
      fderiv ℝ (fderiv ℝ v) x a b = fderiv ℝ (fderiv ℝ u) z (L a) (L b) := by
    have hv1 : ∀ᶠ y in 𝓝 x, fderiv ℝ v y = (fderiv ℝ u (L y)).comp L := by
      have hu1 : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ u w :=
        hu.eventually (by norm_num) |>.mono fun w hw ↦ hw.differentiableAt (by norm_num)
      filter_upwards [(L.continuous.continuousAt.tendsto.eventually (by rwa [hLx]))] with y hy
      exact (hy.hasFDerivAt.comp y L.hasFDerivAt).fderiv
    have hcomp_der : fderiv ℝ (fderiv ℝ v) x =
        ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (2 * n))) (Fin n → ℂ) ℝ).flip L).comp
          ((fderiv ℝ (fderiv ℝ u) z).comp L) := by
      have hu2 : DifferentiableAt ℝ (fderiv ℝ u) z :=
        (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hhas : HasFDerivAt (fun y ↦ (fderiv ℝ u (L y)).comp L)
          (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (2 * n)))
            (Fin n → ℂ) ℝ).flip L).comp ((fderiv ℝ (fderiv ℝ u) z).comp L)) x := by
        have h1 : HasFDerivAt (fun y ↦ fderiv ℝ u (L y)) ((fderiv ℝ (fderiv ℝ u) z).comp L) x := by
          rw [← hLx] at hu2 ⊢
          exact hu2.hasFDerivAt.comp x L.hasFDerivAt
        exact ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (2 * n)))
          (Fin n → ℂ) ℝ).flip L).hasFDerivAt.comp x h1
      rw [Filter.EventuallyEq.fderiv_eq hv1, hhas.fderiv]
    rw [hcomp_der]
    simp
  have hsymm := hu.isSymmSndFDerivAt (by norm_num)
  rw [Matrix.trace, Complex.re_sum, Finset.mul_sum]
  rw [sum_fin_two_mul]
  simp_rw [sum_fin_two_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.diag, Matrix.mul_apply, Complex.re_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [realifyHermitian_real_real, realifyHermitian_real_imag,
    realifyHermitian_imag_real, realifyHermitian_imag_imag, hD2, L,
    ContinuousLinearEquiv.coe_coe,
    realifyComplex_symm_single_realIdx, realifyComplex_symm_single_imagIdx,
    leviMatrix_apply, Pi.basisFun_apply, Complex.mul_re,
    re_leviForm_apply, im_leviForm_apply]
  have hI_p : Complex.I • Pi.single p (1 : ℂ) = Pi.single p Complex.I := by
    ext j; by_cases h : j = p <;> simp [h]
  have hI_q : Complex.I • Pi.single q (1 : ℂ) = Pi.single q Complex.I := by
    ext j; by_cases h : j = q <;> simp [h]
  rw [hI_p, hI_q]
  have hs1 : fderiv ℝ (fderiv ℝ u) z (Pi.single q 1) (Pi.single p 1) =
      fderiv ℝ (fderiv ℝ u) z (Pi.single p 1) (Pi.single q 1) := hsymm _ _
  have hs2 : fderiv ℝ (fderiv ℝ u) z (Pi.single q Complex.I) (Pi.single p Complex.I) =
      fderiv ℝ (fderiv ℝ u) z (Pi.single p Complex.I) (Pi.single q Complex.I) := hsymm _ _
  have hs3 : fderiv ℝ (fderiv ℝ u) z (Pi.single q Complex.I) (Pi.single p 1) =
      fderiv ℝ (fderiv ℝ u) z (Pi.single p 1) (Pi.single q Complex.I) := hsymm _ _
  have hs4 : fderiv ℝ (fderiv ℝ u) z (Pi.single q 1) (Pi.single p Complex.I) =
      fderiv ℝ (fderiv ℝ u) z (Pi.single p Complex.I) (Pi.single q 1) := hsymm _ _
  rw [hs1, hs2, hs3, hs4]
  ring

/-- Euclidean Laplacian of `u ∘ (realifyComplex n).symm` equals `4 * Re tr_ℂ(L_u)`. -/
theorem sum_fderiv_fderiv_diag_eq_four_trace_leviMatrix {n : ℕ} {u : (Fin n → ℂ) → ℝ}
    {z : Fin n → ℂ} (hu : ContDiffAt ℝ 2 u z) :
    let v : EuclideanSpace ℝ (Fin (2 * n)) → ℝ := u ∘ (realifyComplex n).symm
    let x : EuclideanSpace ℝ (Fin (2 * n)) := realifyComplex n z
    ∑ k : Fin (2 * n),
        fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) =
      4 * ((leviMatrix (Pi.basisFun ℂ (Fin n)) u z).trace).re := by
  intro v x
  have h1 := sum_realifyHermitian_fderiv_fderiv_eq_four_trace_leviMatrix
    (1 : Matrix (Fin n) (Fin n) ℂ) hu
  dsimp only at h1
  rw [Matrix.one_mul] at h1
  rw [← h1]
  have hdiag (k l : Fin (2 * n)) : realifyHermitian (1 : Matrix (Fin n) (Fin n) ℂ) k l =
      if k = l then 1 else 0 := by
    by_cases hk : k.1 < n <;> by_cases hl : l.1 < n
    · simp only [realifyHermitian, Matrix.of_apply, hk, hl, ↓reduceDIte, Matrix.one_apply]
      by_cases hkl : (⟨k.1, hk⟩ : Fin n) = ⟨l.1, hl⟩
      · have hEq : k = l := Fin.ext (by simpa using congrArg Fin.val hkl)
        simp [hEq]
      · have hne : k ≠ l := fun h ↦ hkl (Fin.ext (by simpa using congrArg Fin.val h))
        simp [hkl, hne]
    · have hne : k ≠ l := fun h ↦ hl (h ▸ hk)
      simp only [realifyHermitian, Matrix.of_apply, hk, hl, ↓reduceDIte, hne, ↓reduceIte,
        Matrix.one_apply]
      split_ifs <;> simp
    · have hne : k ≠ l := fun h ↦ hk (h.symm ▸ hl)
      simp only [realifyHermitian, Matrix.of_apply, hk, hl, ↓reduceDIte, hne, ↓reduceIte,
        Matrix.one_apply]
      split_ifs <;> simp
    · simp only [realifyHermitian, Matrix.of_apply, hk, hl, ↓reduceDIte, Matrix.one_apply]
      by_cases hkl : (⟨k.1 - n, by omega⟩ : Fin n) = ⟨l.1 - n, by omega⟩
      · have hEq : k = l := Fin.ext (by have := congrArg Fin.val hkl; dsimp at this; omega)
        simp [hEq]
      · have hne : k ≠ l := fun h ↦ hkl (Fin.ext (by simp [h]))
        simp [hkl, hne]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [v, x, hdiag, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

end Realification

/-! ### Local Holomorphic Chart Matrices and Kähler Symmetry -/

section ChartMatrices

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Centered affine coordinate map `(Fin n → ℂ) → E` into the target of `chartAt E p`. -/
def chartCenter {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (p : M) (w : Fin n → ℂ) : E :=
  chartAt E p p + b.equivFun.symm w

/-- Centered holomorphic chart inverse `(Fin n → ℂ) → M` around `p : M`. -/
def chartPoint {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (p : M) (w : Fin n → ℂ) : M :=
  (chartAt E p).symm (chartCenter b p w)

/-- Hermitian matrix of a smooth 2-form `τ` in the centered holomorphic chart at `p`. -/
def chartHermitian {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (τ : SmoothTwoForm 𝓘(ℝ, E) M)
    (p : M) (w : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  twoFormMatrix b (RoughForm.inChartAt τ.1 p (chartCenter b p w))

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem chartCenter_def {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (p : M) (w : Fin n → ℂ) :
    chartCenter b p w = chartAt E p p + b.equivFun.symm w := by rfl

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem chartPoint_def {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (p : M) (w : Fin n → ℂ) :
    chartPoint b p w = (chartAt E p).symm (chartCenter b p w) := by rfl

theorem chartHermitian_apply {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    (τ : SmoothTwoForm 𝓘(ℝ, E) M) (p : M) (w : Fin n → ℂ) (i j : Fin n) :
    chartHermitian b τ p w i j =
      hermitianFormOfTwoForm (RoughForm.inChartAt τ.1 p (chartCenter b p w)) (b i) (b j) :=
  twoFormMatrix_apply b _ i j

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem contDiff_chartCenter {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (p : M) :
    ContDiff ℂ ∞ (chartCenter b p) :=
  contDiff_const.add b.equivFun.symm.toContinuousLinearEquiv.contDiff

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem contDiff_chartCenter_real {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (p : M) :
    ContDiff ℝ ∞ (chartCenter b p) :=
  (contDiff_chartCenter b p).restrict_scalars ℝ

private theorem contDiffOn_inChartAt_target (τ : SmoothTwoForm 𝓘(ℝ, E) M) (p : M) :
    ContDiffOn ℝ ∞ (RoughForm.inChartAt τ.1 p) (chartAt E p).target := by
  have htgt : interior (extChartAt 𝓘(ℝ, E) p).target = (chartAt E p).target := by
    have hEq : (extChartAt 𝓘(ℝ, E) p).target = (chartAt E p).target := by
      ext z; simp [extChartAt]
    rw [hEq, (chartAt E p).open_target.interior_eq]
  rw [← htgt]
  have hle : ((∞ : WithTop ℕ∞) + 1) ≤ ∞ := by
    change ((⊤ : ℕ∞) : WithTop ℕ∞) + ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    rw [← WithTop.coe_add]
    exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤)
  have hm : IsManifold 𝓘(ℝ, E) ((∞ : WithTop ℕ∞) + 1) M := IsManifold.of_le (m := ∞) hle
  exact @IsSmoothForm.contDiffOn_inChartAt_interior_target E E M ℝ _ _ _ 𝓘(ℝ, E) _ _ _ _ 2 ∞
    inferInstance hm τ.1 τ.isSmoothForm p

/-- Every entry of `chartHermitian b τ p` is smooth on
`chartCenter b p ⁻¹' (chartAt E p).target`. -/
theorem contDiffOn_chartHermitian {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    (τ : SmoothTwoForm 𝓘(ℝ, E) M) (p : M) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun w ↦ chartHermitian b τ p w i j)
      (chartCenter b p ⁻¹' (chartAt E p).target) := by
  have hform : ContDiffOn ℝ ∞ (RoughForm.inChartAt τ.1 p) (chartAt E p).target :=
    contDiffOn_inChartAt_target τ p
  have hcomp : ContDiffOn ℝ ∞ (fun w ↦ RoughForm.inChartAt τ.1 p (chartCenter b p w))
      (chartCenter b p ⁻¹' (chartAt E p).target) :=
    hform.comp (contDiff_chartCenter_real b p).contDiffOn (mapsTo_preimage _ _)
  let evRe : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousAlternatingMap.apply ℝ E ℝ ![b i, Complex.I • b j]
  let evIm : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousAlternatingMap.apply ℝ E ℝ ![b i, b j]
  have hRe : ContDiffOn ℝ ∞ (fun w ↦ (chartHermitian b τ p w i j).re)
      (chartCenter b p ⁻¹' (chartAt E p).target) := by
    refine (evRe.contDiff.comp_contDiffOn hcomp).congr fun w _ ↦ ?_
    simp [chartHermitian, twoFormMatrix_apply, hermitianFormOfTwoForm_re, evRe]
  have hIm : ContDiffOn ℝ ∞ (fun w ↦ (chartHermitian b τ p w i j).im)
      (chartCenter b p ⁻¹' (chartAt E p).target) := by
    refine (evIm.contDiff.comp_contDiffOn hcomp).congr fun w _ ↦ ?_
    simp [chartHermitian, twoFormMatrix_apply, hermitianFormOfTwoForm_im, evIm]
  have hcombine : (fun w ↦ chartHermitian b τ p w i j) =
      fun w ↦ Complex.ofRealCLM ((chartHermitian b τ p w i j).re) +
        Complex.I • Complex.ofRealCLM ((chartHermitian b τ p w i j).im) := by
    funext w; apply Complex.ext <;> simp
  rw [hcombine]
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hRe).add
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn hIm).const_smul Complex.I)

private theorem mdifferentiableAt_chartAt_symm (p : M) {z : E}
    (hz : z ∈ (chartAt E p).target) :
    MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p).symm z := by
  have h1 : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (extChartAt 𝓘(ℂ, E) p).symm
      (extChartAt 𝓘(ℂ, E) p).target := contMDiffOn_extChartAt_symm p
  have hz' : z ∈ (extChartAt 𝓘(ℂ, E) p).target := by simpa [extChartAt] using hz
  exact (h1.contMDiffAt ((isOpen_extChartAt_target p).mem_nhds hz')).mdifferentiableAt (by simp)

private theorem mdifferentiableAt_chartAt (p : M) {x : M}
    (hx : x ∈ (chartAt E p).source) :
    MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p) x := by
  have h1 : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (extChartAt 𝓘(ℂ, E) p)
      (chartAt E p).source := contMDiffOn_extChartAt (x := p)
  exact (h1.contMDiffAt ((chartAt E p).open_source.mem_nhds hx)).mdifferentiableAt (by simp)

private theorem mfderiv_chartAt_comp_symm (p : M) {z : E}
    (hz : z ∈ (chartAt E p).target) (v : E) :
    mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p) ((chartAt E p).symm z)
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p).symm z v) = v := by
  have hdiff_symm := mdifferentiableAt_chartAt_symm p hz
  have hdiff_fwd := mdifferentiableAt_chartAt p ((chartAt E p).map_target hz)
  have hcomp := mfderiv_comp z hdiff_fwd hdiff_symm
  have hev : (fun y ↦ (chartAt E p) ((chartAt E p).symm y)) =ᶠ[𝓝 z] id := by
    filter_upwards [(chartAt E p).open_target.mem_nhds hz] with y hy
    exact (chartAt E p).right_inv hy
  have hcomp' : mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (fun y ↦ (chartAt E p) ((chartAt E p).symm y)) z =
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p) ((chartAt E p).symm z)).comp
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p).symm z) := hcomp
  rw [hev.mfderiv_eq, mfderiv_id] at hcomp'
  exact congrArg (fun L : TangentSpace 𝓘(ℂ, E) z →L[ℂ] TangentSpace 𝓘(ℂ, E) z ↦ L v) hcomp'.symm

private theorem mfderivWithin_extChartAt_symm_eq_complex (p : M) {z : E}
    (hz : z ∈ (chartAt E p).target) (v : E) :
    mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (Set.range 𝓘(ℝ, E)) z v =
      mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p).symm z v := by
  have hsymm_eq : ((extChartAt 𝓘(ℝ, E) p).symm : E → M) = (chartAt E p).symm := by
    funext y; simp [extChartAt]
  rw [hsymm_eq, modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
  have h := DFunLike.congr_fun ((mdifferentiableAt_chartAt_symm p hz).mfderiv_restrictScalars ℝ) v
  exact h

/-- At any `w` with `chartCenter b p w ∈ (chartAt E p).target`, there is a single invertible complex
matrix `P` (depending only on `b, p, w`) relating `chartHermitian b τ p w` to
`twoFormMatrix b (smoothTwoFormAt τ (chartPoint b p w))` for every `J_M`-invariant 2-form `τ`. -/
theorem chartHermitian_eq_conjTranspose_mul {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (p : M)
    {w : Fin n → ℂ} (hw : chartCenter b p w ∈ (chartAt E p).target) :
    ∃ P : Matrix (Fin n) (Fin n) ℂ, IsUnit P ∧
      ∀ τ : SmoothTwoForm 𝓘(ℝ, E) M,
        τ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M) →
        chartHermitian b τ p w =
          Pᴴ * twoFormMatrix b (smoothTwoFormAt τ (chartPoint b p w)) * P := by
  let z : E := chartCenter b p w
  let x : M := chartPoint b p w
  let Jc : E →ₗ[ℂ] E := (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p).symm z).toLinearMap
  let Kc : E →ₗ[ℂ] E := (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p) x).toLinearMap
  have hKJ : Kc.comp Jc = LinearMap.id := by
    ext v
    exact mfderiv_chartAt_comp_symm p hw v
  let P : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix b b Jc
  let Q : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix b b Kc
  have hQP : Q * P = 1 := by
    rw [← LinearMap.toMatrix_comp, hKJ, LinearMap.toMatrix_id]
  have hPunit : IsUnit P := isUnit_iff_exists_inv'.mpr ⟨Q, hQP⟩
  refine ⟨P, hPunit, fun τ hτ ↦ ?_⟩
  have hJ_col (j : Fin n) : Jc (b j) = ∑ k, P k j • b k := by
    rw [← b.sum_repr (Jc (b j))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    exact (LinearMap.toMatrix_apply b b Jc k j).symm
  have hinvx := invariant_coe_apply hτ x
  ext i j
  rw [chartHermitian, twoFormMatrix_apply]
  have heval (u v : E) :
      RoughForm.inChartAt τ.1 p z ![u, v] = smoothTwoFormAt τ x ![Jc u, Jc v] := by
    rw [RoughForm.inChartAt_apply]
    have hfun : (fun k : Fin 2 ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm
        (Set.range 𝓘(ℝ, E)) z (![u, v] k)) = ![Jc u, Jc v] := by
      ext k; fin_cases k
      · exact mfderivWithin_extChartAt_symm_eq_complex p hw u
      · exact mfderivWithin_extChartAt_symm_eq_complex p hw v
    have hx_eq : (extChartAt 𝓘(ℝ, E) p).symm z = x := by rfl
    rw [hfun, hx_eq, smoothTwoFormAt_apply]
  have hH : hermitianFormOfTwoForm (RoughForm.inChartAt τ.1 p z) (b i) (b j) =
      hermitianFormOfTwoForm (smoothTwoFormAt τ x) (Jc (b i)) (Jc (b j)) := by
    apply Complex.ext
    · rw [hermitianFormOfTwoForm_re, hermitianFormOfTwoForm_re, heval, Jc.map_smul]
    · rw [hermitianFormOfTwoForm_im, hermitianFormOfTwoForm_im, heval]
  rw [hH]
  have hbasis : basisOfUnitMatrix b hPunit = fun k ↦ Jc (b k) := by
    funext k
    rw [basisOfUnitMatrix_apply, hJ_col]
  have h2 := hermitianFormOfTwoForm_basisOfUnitMatrix b hinvx hPunit i j
  simpa [hbasis] using h2

/-- For Kähler `σ`, `chartHermitian b σ p w` is positive definite everywhere on the chart. -/
theorem posDef_chartHermitian [FiniteDimensional ℂ E] {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (p : M)
    {w : Fin n → ℂ} (hw : chartCenter b p w ∈ (chartAt E p).target) :
    (chartHermitian b σ p w).PosDef := by
  obtain ⟨P, hP, hEq⟩ := chartHermitian_eq_conjTranspose_mul b p hw
  rw [hEq σ hσ.invariant]
  have hpos := posDef_twoFormMatrix_of_isKahler b hσ (chartPoint b p w)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by unfold Matrix.IsHermitian; rw [conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, hpos.isHermitian.eq, Matrix.mul_assoc], fun v hv ↦ ?_⟩
  have hPv : P *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
    obtain ⟨Q, hQP⟩ := isUnit_iff_exists_inv'.mp hP
    calc v = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (Q * P) *ᵥ v := by rw [hQP]
      _ = Q *ᵥ (P *ᵥ v) := (Matrix.mulVec_mulVec v Q P).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hquad :
      star v ⬝ᵥ ((Pᴴ * twoFormMatrix b (smoothTwoFormAt σ (chartPoint b p w)) * P) *ᵥ v) =
      star (P *ᵥ v) ⬝ᵥ (twoFormMatrix b (smoothTwoFormAt σ (chartPoint b p w)) *ᵥ (P *ᵥ v)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  rw [hquad]
  exact (Matrix.posDef_iff_dotProduct_mulVec.mp hpos).2 hPv

/-- Coordinate invariance of `tr(M_σ⁻¹ M_τ)` in centered charts. -/
theorem chartHermitian_inv_mul_trace_eq [FiniteDimensional ℂ E]
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (hτ : τ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M)) (p : M)
    {w : Fin n → ℂ} (hw : chartCenter b p w ∈ (chartAt E p).target) :
    ((chartHermitian b σ p w)⁻¹ * chartHermitian b τ p w).trace =
      ((twoFormMatrix b (smoothTwoFormAt σ (chartPoint b p w)))⁻¹ *
        twoFormMatrix b (smoothTwoFormAt τ (chartPoint b p w))).trace := by
  obtain ⟨P, hP, hEq⟩ := chartHermitian_eq_conjTranspose_mul b p hw
  rw [hEq σ hσ.invariant, hEq τ hτ]
  let A := twoFormMatrix b (smoothTwoFormAt σ (chartPoint b p w))
  let B := twoFormMatrix b (smoothTwoFormAt τ (chartPoint b p w))
  have hPhunit : IsUnit Pᴴ := by
    obtain ⟨Q, hQP⟩ := isUnit_iff_exists_inv'.mp hP
    exact isUnit_iff_exists_inv.mpr ⟨Qᴴ, by rw [← conjTranspose_mul, hQP, conjTranspose_one]⟩
  have hinv : (Pᴴ * A * P)⁻¹ = P⁻¹ * A⁻¹ * (Pᴴ)⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  rw [hinv]
  have hmul : P⁻¹ * A⁻¹ * (Pᴴ)⁻¹ * (Pᴴ * B * P) = P⁻¹ * (A⁻¹ * B) * P := by
    have hPh : (Pᴴ)⁻¹ * Pᴴ = 1 :=
      Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hPhunit)
    calc P⁻¹ * A⁻¹ * (Pᴴ)⁻¹ * (Pᴴ * B * P)
        = P⁻¹ * A⁻¹ * ((Pᴴ)⁻¹ * Pᴴ) * B * P := by simp only [Matrix.mul_assoc]
      _ = P⁻¹ * (A⁻¹ * B) * P := by rw [hPh, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_cycle,
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hP), Matrix.one_mul]

/-- Coordinate invariance of `det(M_τ).re / det(M_σ).re` in centered charts. -/
theorem chartHermitian_det_ratio_eq [FiniteDimensional ℂ E]
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (hτ : τ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M)) (p : M)
    {w : Fin n → ℂ} (hw : chartCenter b p w ∈ (chartAt E p).target) :
    (chartHermitian b τ p w).det.re / (chartHermitian b σ p w).det.re =
      (twoFormMatrix b (smoothTwoFormAt τ (chartPoint b p w))).det.re /
        (twoFormMatrix b (smoothTwoFormAt σ (chartPoint b p w))).det.re := by
  obtain ⟨P, hP, hEq⟩ := chartHermitian_eq_conjTranspose_mul b p hw
  rw [hEq σ hσ.invariant, hEq τ hτ]
  let A := twoFormMatrix b (smoothTwoFormAt σ (chartPoint b p w))
  let B := twoFormMatrix b (smoothTwoFormAt τ (chartPoint b p w))
  have hdetP_pos : 0 < Complex.normSq P.det := by
    have hne : P.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det P).mp hP)
    exact Complex.normSq_pos.mpr hne
  have hmul_det (X : Matrix (Fin n) (Fin n) ℂ) :
      (Pᴴ * X * P).det.re = Complex.normSq P.det * X.det.re := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, mul_right_comm,
      RCLike.star_def, ← Complex.normSq_eq_conj_mul_self]
    simp [Complex.mul_re]
  rw [hmul_det B, hmul_det A, mul_div_mul_left _ _ hdetP_pos.ne']

/-- Perturbed form decomposition in centered holomorphic coordinates:
`chartHermitian b (σ.perturbedForm φ) p w =`
`chartHermitian b σ p w + 2 • L_{φ ∘ chartPoint b p}(w)`. -/
theorem chartHermitian_perturbedForm {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    (σ : SmoothTwoForm 𝓘(ℝ, E) M) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (p : M)
    {w : Fin n → ℂ} (hw : chartCenter b p w ∈ (chartAt E p).target) :
    chartHermitian b (σ.perturbedForm φ) p w =
      chartHermitian b σ p w +
        (2 : ℂ) • leviMatrix (Pi.basisFun ℂ (Fin n)) (φ ∘ chartPoint b p) w := by
  let z : E := chartCenter b p w
  let x : M := chartPoint b p w
  have hx : x ∈ (chartAt E p).source := (chartAt E p).map_target hw
  have hKJ (v : E) :
      mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p) x
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p).symm z v) = v :=
    mfderiv_chartAt_comp_symm p hw v
  have hmem : chartAt E p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 2 M :=
    IsManifold.chart_mem_maximalAtlas p
  have hLevi_chart (u v : E) :
      manifoldLeviForm E φ x (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p).symm z u)
          (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p).symm z v) =
        leviForm (φ ∘ (chartAt E p).symm) z u v := by
    have h1 := leviForm_comp_symm_apply_of_mem_maximalAtlas hmem hx
      (φ.contMDiff.of_le (by simp) x)
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p).symm z u)
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p).symm z v)
    rw [hKJ u, hKJ v, show (chartAt E p) x = z from (chartAt E p).right_inv hw] at h1
    exact h1.symm
  have hLevi_lin (i j : Fin n) :
      leviForm (φ ∘ (chartAt E p).symm) z (b i) (b j) =
        leviForm (φ ∘ chartPoint b p) w (Pi.single i 1) (Pi.single j 1) := by
    have hφu : ContDiffAt ℝ 2 (φ ∘ (chartAt E p).symm) z := by
      have h1 := (contMDiffAt_iff_contDiffAt_comp_extend_symm
        (IsManifold.maximalAtlas_subset_restrictScalars ℝ hmem) hx).mp
        (φ.contMDiff.of_le (by simp) x)
      simpa [x, chartPoint, (chartAt E p).right_inv hw] using h1
    have haff : ContDiffAt ℂ 2 (chartCenter b p) w :=
      (contDiff_chartCenter b p).of_le (by simp) |>.contDiffAt
    have hDf : fderiv ℂ (chartCenter b p) w = b.equivFun.symm.toContinuousLinearEquiv := by
      have hhas : HasFDerivAt (chartCenter b p)
          (b.equivFun.symm.toContinuousLinearEquiv : (Fin n → ℂ) →L[ℂ] E) w :=
        (b.equivFun.symm.toContinuousLinearEquiv.hasFDerivAt (x := w)).const_add (chartAt E p p)
      exact hhas.fderiv
    have hcomp := TauCeti.leviForm_comp_apply (f := φ ∘ (chartAt E p).symm) (g := chartCenter b p)
      hφu haff (Pi.single i 1) (Pi.single j 1)
    rw [hDf] at hcomp
    have hbi : (b.equivFun.symm.toContinuousLinearEquiv : (Fin n → ℂ) →L[ℂ] E) (Pi.single i 1) =
        b i := by
      change b.equivFun.symm (Pi.single i 1) = b i
      rw [Module.Basis.equivFun_symm_apply, Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hbj : (b.equivFun.symm.toContinuousLinearEquiv : (Fin n → ℂ) →L[ℂ] E) (Pi.single j 1) =
        b j := by
      change b.equivFun.symm (Pi.single j 1) = b j
      rw [Module.Basis.equivFun_symm_apply, Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hbi, hbj] at hcomp
    exact hcomp.symm
  ext i j
  rw [chartHermitian, SmoothTwoForm.perturbedForm_def]
  change twoFormMatrix b (RoughForm.inChartAt (σ.1 + (realIDelDelBar E φ).1) p z) i j = _
  rw [RoughForm.inChartAt_add, Pi.add_apply, twoFormMatrix_apply, hermitianFormOfTwoForm_add,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, chartHermitian, twoFormMatrix_apply,
    leviMatrix_apply, Pi.basisFun_apply, Pi.basisFun_apply]
  congr 1
  let dφ : E →L[ℂ] E := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p).symm z
  have heval (u v : E) :
      RoughForm.inChartAt (realIDelDelBar E φ).1 p z ![u, v] =
        smoothTwoFormAt (realIDelDelBar E φ) x ![dφ u, dφ v] := by
    rw [RoughForm.inChartAt_apply]
    have hfun : (fun k : Fin 2 ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm
        (Set.range 𝓘(ℝ, E)) z (![u, v] k)) = ![dφ u, dφ v] := by
      ext k; fin_cases k
      · exact mfderivWithin_extChartAt_symm_eq_complex p hw u
      · exact mfderivWithin_extChartAt_symm_eq_complex p hw v
    have hx_eq : (extChartAt 𝓘(ℝ, E) p).symm z = x := by rfl
    rw [hfun, hx_eq, smoothTwoFormAt_apply]
  have hH : hermitianFormOfTwoForm (RoughForm.inChartAt (realIDelDelBar E φ).1 p z) (b i) (b j) =
      hermitianFormOfTwoForm (smoothTwoFormAt (realIDelDelBar E φ) x) (dφ (b i)) (dφ (b j)) := by
    apply Complex.ext
    · rw [hermitianFormOfTwoForm_re, hermitianFormOfTwoForm_re, heval, dφ.map_smul]
    · rw [hermitianFormOfTwoForm_im, hermitianFormOfTwoForm_im, heval]
  rw [hH, hermitianFormOfTwoForm_realIDelDelBar]
  change 2 * manifoldLeviForm E φ x (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p).symm z (b i))
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p).symm z (b j)) = _
  rw [hLevi_chart, hLevi_lin]

omit [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem differentiableAt_twoFormMatrix_entry {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {η : E → (E [⋀^Fin 2]→L[ℝ] ℝ)} {z : E} (hdiff : DifferentiableAt ℝ η z) (a c : Fin n) :
    DifferentiableAt ℝ (fun y ↦ twoFormMatrix b (η y) a c) z := by
  have hRe : DifferentiableAt ℝ (fun y ↦ η y ![b a, Complex.I • b c]) z :=
    (ContinuousAlternatingMap.apply ℝ E ℝ ![b a, Complex.I • b c]).differentiableAt.comp z hdiff
  have hIm : DifferentiableAt ℝ (fun y ↦ η y ![b a, b c]) z :=
    (ContinuousAlternatingMap.apply ℝ E ℝ ![b a, b c]).differentiableAt.comp z hdiff
  have heq : (fun y ↦ twoFormMatrix b (η y) a c) =
      fun y ↦ Complex.ofRealCLM (η y ![b a, Complex.I • b c]) +
        Complex.I • Complex.ofRealCLM (η y ![b a, b c]) := by
    funext y
    apply Complex.ext <;>
      simp [twoFormMatrix_apply, hermitianFormOfTwoForm_re, hermitianFormOfTwoForm_im]
  rw [heq]
  exact (Complex.ofRealCLM.differentiableAt.comp z hRe).add
    ((Complex.ofRealCLM.differentiableAt.comp z hIm).const_smul Complex.I)

omit [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- **Kähler first-derivative symmetry from `extDeriv η z = 0`**:
for any `C¹` `I`-invariant 2-form field `η` on an open set `U ⊆ E` with `extDeriv η z = 0`,
`∂_{z_p} M_{k q}(z) = ∂_{z_q} M_{k p}(z)` where `M(y) = twoFormMatrix b (η y)`. -/
theorem kahler_symmetry_of_extDeriv_eq_zero {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {η : E → (E [⋀^Fin 2]→L[ℝ] ℝ)} {U : Set E} (hU : IsOpen U) {z : E} (hz : z ∈ U)
    (hdiff : DifferentiableAt ℝ η z)
    (hinv : ∀ y ∈ U, ∀ u v : E, η y ![Complex.I • u, Complex.I • v] = η y ![u, v])
    (hclosed : extDeriv η z = 0) (k p q : Fin n) :
    fderiv ℝ (fun y ↦ twoFormMatrix b (η y) k q) z (b p) -
        Complex.I * fderiv ℝ (fun y ↦ twoFormMatrix b (η y) k q) z (Complex.I • b p) =
      fderiv ℝ (fun y ↦ twoFormMatrix b (η y) k p) z (b q) -
        Complex.I * fderiv ℝ (fun y ↦ twoFormMatrix b (η y) k p) z (Complex.I • b q) := by
  have hd (u v w : E) :
      fderiv ℝ (fun y ↦ η y ![v, w]) z u - fderiv ℝ (fun y ↦ η y ![u, w]) z v +
        fderiv ℝ (fun y ↦ η y ![u, v]) z w = 0 := by
    have h0 := congrArg (fun α : E [⋀^Fin 3]→L[ℝ] ℝ ↦ α ![u, v, w]) hclosed
    rw [extDeriv_apply hdiff] at h0
    change ∑ i : Fin 3, (-1) ^ (i : ℕ) •
        fderiv ℝ (fun y ↦ η y (i.removeNth ![u, v, w])) z (![u, v, w] i) = 0 at h0
    rw [Fin.sum_univ_three] at h0
    have h0' : Fin.removeNth (0 : Fin 3) ![u, v, w] = ![v, w] := by ext i; fin_cases i <;> rfl
    have h1' : Fin.removeNth (1 : Fin 3) ![u, v, w] = ![u, w] := by ext i; fin_cases i <;> rfl
    have h2' : Fin.removeNth (2 : Fin 3) ![u, v, w] = ![u, v] := by ext i; fin_cases i <;> rfl
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      Fin.val_two, even_two, Even.neg_pow, one_pow, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      h0', h1', h2'] at h0
    linarith
  have hre_fn (a c : Fin n) :
      (fun y ↦ (twoFormMatrix b (η y) a c).re) = fun y ↦ η y ![b a, Complex.I • b c] := by
    funext y; rw [twoFormMatrix_apply, hermitianFormOfTwoForm_re]
  have him_fn (a c : Fin n) :
      (fun y ↦ (twoFormMatrix b (η y) a c).im) = fun y ↦ η y ![b a, b c] := by
    funext y; rw [twoFormMatrix_apply, hermitianFormOfTwoForm_im]
  have hf_re (a c : Fin n) (v : E) :
      (fderiv ℝ (fun y ↦ twoFormMatrix b (η y) a c) z v).re =
        fderiv ℝ (fun y ↦ η y ![b a, Complex.I • b c]) z v := by
    have hda := differentiableAt_twoFormMatrix_entry b hdiff a c
    have h1 := (Complex.reCLM.hasFDerivAt.comp z hda.hasFDerivAt).fderiv
    have h2 := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) h1
    simpa [Function.comp_def, hre_fn] using h2.symm
  have hf_im (a c : Fin n) (v : E) :
      (fderiv ℝ (fun y ↦ twoFormMatrix b (η y) a c) z v).im =
        fderiv ℝ (fun y ↦ η y ![b a, b c]) z v := by
    have hda := differentiableAt_twoFormMatrix_entry b hdiff a c
    have h1 := (Complex.imCLM.hasFDerivAt.comp z hda.hasFDerivAt).fderiv
    have h2 := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) h1
    simpa [Function.comp_def, him_fn] using h2.symm
  have hcancel1 : fderiv ℝ (fun y ↦ η y ![b p, Complex.I • b q]) z (b k) +
      fderiv ℝ (fun y ↦ η y ![Complex.I • b p, b q]) z (b k) = 0 := by
    have hev : (fun y ↦ η y ![b p, Complex.I • b q]) =ᶠ[𝓝 z]
        -(fun y ↦ η y ![Complex.I • b p, b q]) := by
      filter_upwards [hU.mem_nhds hz] with y hy
      have h1 := hinv y hy (Complex.I • b p) (b q)
      rw [smul_smul, Complex.I_mul_I, neg_one_smul] at h1
      have h2 := (η y).map_update_neg ![b p, Complex.I • b q] 0 (b p)
      have hvec : Function.update ![b p, Complex.I • b q] 0 (-(b p)) =
          ![-(b p), Complex.I • b q] := by ext i; fin_cases i <;> rfl
      have hvec0 : Function.update ![b p, Complex.I • b q] 0 (b p) =
          ![b p, Complex.I • b q] := by ext i; fin_cases i <;> rfl
      rw [hvec, hvec0] at h2
      change η y ![-b p, Complex.I • b q] = -(η y ![b p, Complex.I • b q]) at h2
      change η y ![b p, Complex.I • b q] = -(η y ![Complex.I • b p, b q])
      linarith
    rw [hev.fderiv_eq, fderiv_neg]
    simp
  have hcancel2 : fderiv ℝ (fun y ↦ η y ![b p, b q]) z (b k) =
      fderiv ℝ (fun y ↦ η y ![Complex.I • b p, Complex.I • b q]) z (b k) := by
    have hev : (fun y ↦ η y ![b p, b q]) =ᶠ[𝓝 z]
        fun y ↦ η y ![Complex.I • b p, Complex.I • b q] := by
      filter_upwards [hU.mem_nhds hz] with y hy
      exact (hinv y hy (b p) (b q)).symm
    rw [hev.fderiv_eq]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, sub_neg_eq_add, hf_re, hf_im]
    have hd1 := hd (b k) (b p) (Complex.I • b q)
    have hd2 := hd (b k) (Complex.I • b p) (b q)
    linarith
  · simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, hf_re, hf_im]
    have hd3 := hd (b k) (b p) (b q)
    have hd4 := hd (b k) (Complex.I • b p) (Complex.I • b q)
    linarith

/-- Kähler symmetry for `chartHermitian b τ p` whenever `τ` is closed and `J_M`-invariant. -/
theorem kahler_symmetry_chartHermitian {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ_cl : τ.IsClosed)
    (hτ_inv : τ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M)) (p : M)
    {w : Fin n → ℂ} (hw : chartCenter b p w ∈ (chartAt E p).target) (k i j : Fin n) :
    fderiv ℝ (fun y ↦ chartHermitian b τ p y k j) w (Pi.single i 1) -
        Complex.I * fderiv ℝ (fun y ↦ chartHermitian b τ p y k j) w (Complex.I • Pi.single i 1) =
      fderiv ℝ (fun y ↦ chartHermitian b τ p y k i) w (Pi.single j 1) -
        Complex.I *
          fderiv ℝ (fun y ↦ chartHermitian b τ p y k i) w (Complex.I • Pi.single j 1) := by
  let z : E := chartCenter b p w
  have htgt : interior (extChartAt 𝓘(ℝ, E) p).target = (chartAt E p).target := by
    have hEq : (extChartAt 𝓘(ℝ, E) p).target = (chartAt E p).target := by
      ext y; simp [extChartAt]
    rw [hEq, (chartAt E p).open_target.interior_eq]
  have hω_smooth : ContDiffOn ℝ ∞ (RoughForm.inChartAt τ.1 p) (chartAt E p).target :=
    contDiffOn_inChartAt_target τ p
  have hω_diff : DifferentiableAt ℝ (RoughForm.inChartAt τ.1 p) z :=
    (hω_smooth.contDiffAt ((chartAt E p).open_target.mem_nhds hw)).differentiableAt (by simp)
  have hω_closed : extDeriv (RoughForm.inChartAt τ.1 p) z = 0 :=
    hτ_cl.extDeriv_inChartAt_eq_zero p (by rwa [htgt])
  have hω_inv : ∀ y ∈ (chartAt E p).target, ∀ u v : E,
      RoughForm.inChartAt τ.1 p y ![Complex.I • u, Complex.I • v] =
        RoughForm.inChartAt τ.1 p y ![u, v] := by
    intro y hy u v
    rw [RoughForm.inChartAt_apply, RoughForm.inChartAt_apply]
    let u' : E := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p).symm y u
    let v' : E := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p).symm y v
    have hfun1 : (fun m : Fin 2 ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm
        (Set.range 𝓘(ℝ, E)) y (![Complex.I • u, Complex.I • v] m)) =
        ![Complex.I • u', Complex.I • v'] := by
      ext m; fin_cases m
      · exact (mfderivWithin_extChartAt_symm_eq_complex p hy (Complex.I • u)).trans
          ((mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p).symm y).map_smul Complex.I u)
      · exact (mfderivWithin_extChartAt_symm_eq_complex p hy (Complex.I • v)).trans
          ((mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p).symm y).map_smul Complex.I v)
    have hfun2 : (fun m : Fin 2 ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm
        (Set.range 𝓘(ℝ, E)) y (![u, v] m)) = ![u', v'] := by
      ext m; fin_cases m
      · exact mfderivWithin_extChartAt_symm_eq_complex p hy u
      · exact mfderivWithin_extChartAt_symm_eq_complex p hy v
    rw [hfun1, hfun2]
    simpa only [smoothTwoFormAt_apply] using
      invariant_coe_apply hτ_inv ((extChartAt 𝓘(ℝ, E) p).symm y) u' v'
  have hsym := kahler_symmetry_of_extDeriv_eq_zero b (chartAt E p).open_target hw hω_diff
    hω_inv hω_closed k i j
  have hchain (a c : Fin n) (v : Fin n → ℂ) :
      fderiv ℝ (fun y ↦ chartHermitian b τ p y a c) w v =
        fderiv ℝ (fun y ↦ twoFormMatrix b (RoughForm.inChartAt τ.1 p y) a c) z
          (b.equivFun.symm v) := by
    have h1 := differentiableAt_twoFormMatrix_entry b hω_diff a c
    have haff : HasFDerivAt (chartCenter b p)
        ((b.equivFun.symm.toContinuousLinearEquiv : (Fin n → ℂ) →L[ℂ] E).restrictScalars ℝ) w :=
      (b.equivFun.symm.toContinuousLinearEquiv.hasFDerivAt.restrictScalars ℝ).const_add
        (chartAt E p p)
    have hc := (h1.hasFDerivAt.comp w haff).fderiv
    have hcomp := congrArg (fun L : (Fin n → ℂ) →L[ℝ] ℂ ↦ L v) hc
    simpa [chartHermitian, Function.comp_def] using hcomp
  rw [hchain k j (Pi.single i 1), hchain k j (Complex.I • Pi.single i 1),
    hchain k i (Pi.single j 1), hchain k i (Complex.I • Pi.single j 1)]
  have hbi : b.equivFun.symm (Pi.single i 1) = b i := by
    rw [Module.Basis.equivFun_symm_apply, Finset.sum_eq_single i]
    · simp
    · intro r _ hr; simp [Pi.single_eq_of_ne hr]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hbj : b.equivFun.symm (Pi.single j 1) = b j := by
    rw [Module.Basis.equivFun_symm_apply, Finset.sum_eq_single j]
    · simp
    · intro r _ hr; simp [Pi.single_eq_of_ne hr]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [b.equivFun.symm.map_smul, b.equivFun.symm.map_smul, hbi, hbj]
  exact hsym

end ChartMatrices

/-! ### Fixed Finite Holomorphic Atlas on Compact `M` -/

section FiniteAtlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Every compact complex manifold admits a finite family of centered holomorphic charts whose
radius-`4 r_a` closed Euclidean balls lie in the chart targets and whose radius-`r_a` open balls
cover `M`. -/
theorem exists_finite_holomorphic_atlas [CompactSpace M] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ E) :
    ∃ (N : ℕ) (p : Fin N → M) (r : Fin N → ℝ),
      (∀ a, 0 < r a) ∧
      (∀ a, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r a),
        chartCenter b (p a) ((realifyComplex n).symm x) ∈ (chartAt E (p a)).target) ∧
      (∀ x : M, ∃ a : Fin N, ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (r a),
        chartPoint b (p a) ((realifyComplex n).symm y) = x) := by
  have hloc (q : M) : ∃ r > 0,
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r),
        chartCenter b q ((realifyComplex n).symm x) ∈ (chartAt E q).target := by
    let ψ : EuclideanSpace ℝ (Fin (2 * n)) → E :=
      fun x ↦ chartCenter b q ((realifyComplex n).symm x)
    have hcont : Continuous ψ :=
      (contDiff_chartCenter_real b q).continuous.comp (realifyComplex n).symm.continuous
    have h0 : ψ 0 ∈ (chartAt E q).target := by
      simp [ψ, chartCenter]
    have hnhds : ψ ⁻¹' (chartAt E q).target ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin (2 * n))) :=
      (hcont.isOpen_preimage _ (chartAt E q).open_target).mem_nhds h0
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨δ / 5, by linarith, fun x hx ↦ hball ?_⟩
    rw [Metric.mem_ball]
    have hx' := Metric.mem_closedBall.mp hx
    linarith
  choose rad hrad_pos hrad_mem using hloc
  let U (q : M) : Set M :=
    (chartAt E q).source ∩
      (chartAt E q) ⁻¹' ((chartCenter b q ∘ (realifyComplex n).symm) ''
        ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (rad q))
  have hU_open (q : M) : IsOpen (U q) := by
    let e : EuclideanSpace ℝ (Fin (2 * n)) ≃ₜ E :=
      ((realifyComplex n).symm.toHomeomorph.trans
        b.equivFun.symm.toContinuousLinearEquiv.toHomeomorph).trans
          (Homeomorph.addLeft (chartAt E q q))
    have himg : (chartCenter b q ∘ (realifyComplex n).symm) ''
        ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (rad q) =
        e '' ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (rad q) := rfl
    dsimp only [U]
    rw [himg]
    have hopen : IsOpen (e '' ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (rad q)) :=
      e.isOpenMap _ isOpen_ball
    exact (chartAt E q).continuousOn_toFun.isOpen_inter_preimage (chartAt E q).open_source hopen
  have hq_mem (q : M) : q ∈ U q := by
    refine ⟨mem_chart_source E q, 0, Metric.mem_ball_self (hrad_pos q), ?_⟩
    simp [chartCenter]
  have hcov : (Set.univ : Set M) ⊆ ⋃ q : M, U q := fun q _ ↦ Set.mem_iUnion.mpr ⟨q, hq_mem q⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open hcov
  let eFin : Fin s.card ≃ s := s.equivFin.symm
  refine ⟨s.card, fun a ↦ (eFin a).1, fun a ↦ rad (eFin a).1,
    fun a ↦ hrad_pos (eFin a).1, fun a ↦ hrad_mem (eFin a).1, fun x ↦ ?_⟩
  have hx := hs (Set.mem_univ x)
  rw [Set.mem_iUnion₂] at hx
  obtain ⟨q, hqs, hxq_src, y, hy_ball, hy_eq⟩ := hx
  refine ⟨s.equivFin ⟨q, hqs⟩, y, ?_, ?_⟩
  · simpa [eFin] using hy_ball
  · have hEq : (eFin (s.equivFin ⟨q, hqs⟩)).1 = q := by simp [eFin]
    simp only [hEq, chartPoint]
    have hy_eq' : chartCenter b q ((realifyComplex n).symm y) = chartAt E q x := hy_eq
    rw [hy_eq', (chartAt E q).left_inv hxq_src]

end FiniteAtlas

end TauCeti.MongeAmpere

end
