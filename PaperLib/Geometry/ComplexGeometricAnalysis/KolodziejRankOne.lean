/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Complex.LeviForm

import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv

/-!
# Levi Matrix, Real Elliptic Correspondence, and Rank-1 Decomposition

This module develops foundational ingredients for the Euclidean complex Monge–Ampère equation
`log (det (leviMatrix u z)).re = G z` on balls in `ℂ^n`:

* `TauCeti.leviMatrix`, `TauCeti.leviMatrix_apply`, `TauCeti.isHermitian_leviMatrix`,
  `TauCeti.leviForm_eq_dotProduct_leviMatrix`: Hermitian matrix representation of the Levi form.
* `TauCeti.realCoordEquiv`, `TauCeti.realEllipticMatrix`,
  `TauCeti.realEllipticMatrix_dotProduct_mulVec`, `TauCeti.realEllipticMatrix_toQuadraticForm`:
  real elliptic correspondence for Hermitian matrices.
* `TauCeti.posDef_and_inv_bounds_of_loewner`, `TauCeti.log_det_sub_log_det_le_trace_inv_mul_sub`:
  spectral/inverse bounds and concavity of `A ↦ log (det A).re` on positive-definite Hermitian
  matrices.
* `TauCeti.re_leviForm_le_sum_realEllipticMatrix_fderiv_fderiv`: subsolution inequality for pure
  directional second derivatives `y ↦ (leviForm u y γ γ).re`.
* `TauCeti.exists_finite_rankOne_decomp`: finite-direction positive rank-1 decomposition of
  uniformly elliptic Hermitian matrices (Gilbarg–Trudinger Lemma 17.13 / Blocki Proposition 5.2).
-/

public section
noncomputable section

open Metric Set MeasureTheory
open scoped ContDiff NNReal ENNReal Topology Matrix ComplexOrder RealInnerProductSpace
  InnerProductSpace

namespace TauCeti

/-! ### Levi matrix, real elliptic correspondence, and rank-1 decomposition -/

section ComplexEvansKrylov

/-- The complex Levi matrix `(leviMatrix u z) j k = leviForm u z e_j e_k` of a real function
`u : EuclideanSpace ℂ (Fin n) → ℝ` at `z`. -/
@[expose] def leviMatrix {n : ℕ} (u : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k ↦ leviForm u z (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)

/-- Entrywise evaluation of `leviMatrix`. -/
@[simp]
theorem leviMatrix_apply {n : ℕ} (u : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) (j k : Fin n) :
    leviMatrix u z j k = leviForm u z (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) :=
  rfl

/-- The Levi matrix of a `C²` function is Hermitian. -/
theorem isHermitian_leviMatrix {n : ℕ} {u : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (hu : ContDiffAt ℝ 2 u z) :
    (leviMatrix u z).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, leviMatrix_apply, Complex.star_def]
  exact (isSymm_leviForm hu).eq (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)

/-- Expanding the Levi form in the standard basis yields the Hermitian quadratic form of
`leviMatrix u z`. -/
theorem leviForm_eq_dotProduct_leviMatrix {n : ℕ} (u : EuclideanSpace ℂ (Fin n) → ℝ)
    (z v w : EuclideanSpace ℂ (Fin n)) :
    leviForm u z v w = star (WithLp.ofLp v) ⬝ᵥ (leviMatrix u z *ᵥ WithLp.ofLp w) := by
  have hv : v = ∑ j : Fin n, v.ofLp j • EuclideanSpace.single j (1 : ℂ) := by
    ext k; simp [PiLp.ofLp_single, Pi.single_apply]
  have hw : w = ∑ k : Fin n, w.ofLp k • EuclideanSpace.single k (1 : ℂ) := by
    ext k; simp [PiLp.ofLp_single, Pi.single_apply]
  conv_lhs => rw [hv, hw]
  simp only [map_sum, map_smulₛₗ, RingHom.id_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    starRingEnd_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Pi.star_apply, leviMatrix_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Isometric real coordinate identification `EuclideanSpace ℝ (Fin n × Fin 2) ≃ₗᵢ[ℝ]
EuclideanSpace ℂ (Fin n)` mapping `(x_{j,0}, x_{j,1})` to `x_{j,0} + I * x_{j,1}`. -/
@[expose] def realCoordEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin n × Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) where
  toFun x := WithLp.toLp 2 fun j ↦ ⟨x.ofLp (j, 0), x.ofLp (j, 1)⟩
  map_add' x y := by ext j; apply Complex.ext <;> simp
  map_smul' r x := by ext j; apply Complex.ext <;> simp
  invFun z := WithLp.toLp 2 fun p ↦ if p.2 = 0 then (z.ofLp p.1).re else (z.ofLp p.1).im
  left_inv x := by ext ⟨j, k⟩; fin_cases k <;> simp
  right_inv z := by ext j; apply Complex.ext <;> simp
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two]
    simp only [Complex.norm_def, Complex.normSq_apply, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)), sq, sq]
    rfl

/-- `realCoordEquiv n` sends `(j, 0)` to the `j`-th standard basis vector `e_j`. -/
lemma realCoordEquiv_single_zero (n : ℕ) (j : Fin n) :
    realCoordEquiv n (EuclideanSpace.single (j, (0 : Fin 2)) (1 : ℝ)) =
      EuclideanSpace.single j (1 : ℂ) := by
  ext k
  by_cases h : k = j
  · subst h; apply Complex.ext <;> simp [realCoordEquiv]
  · apply Complex.ext <;> simp [realCoordEquiv, h]

/-- `realCoordEquiv n` sends `(j, 1)` to `I • e_j`. -/
lemma realCoordEquiv_single_one (n : ℕ) (j : Fin n) :
    realCoordEquiv n (EuclideanSpace.single (j, (1 : Fin 2)) (1 : ℝ)) =
      Complex.I • EuclideanSpace.single j (1 : ℂ) := by
  ext k
  by_cases h : k = j
  · subst h; apply Complex.ext <;> simp [realCoordEquiv]
  · apply Complex.ext <;> simp [realCoordEquiv, h]

/-- Real `2n × 2n` symmetric block matrix associated to a Hermitian `n × n` complex matrix `A`. -/
@[expose] def realEllipticMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  Matrix.of fun p q ↦
    match p.2, q.2 with
    | 0, 0 => (A p.1 q.1).re / 4
    | 1, 1 => (A p.1 q.1).re / 4
    | 0, 1 => -(A p.1 q.1).im / 4
    | 1, 0 => (A p.1 q.1).im / 4

private lemma realEllipticMatrix_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) : (realEllipticMatrix A).IsSymm := by
  ext ⟨j, a⟩ ⟨k, b⟩
  have hjk : A k j = star (A j k) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hA.eq k) j).symm
  fin_cases a <;> fin_cases b <;> simp [Matrix.transpose_apply, realEllipticMatrix, hjk]

/-- Bilinear pairing of `realEllipticMatrix A` equals `Re (v* A w) / 4`. -/
lemma realEllipticMatrix_dotProduct_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (η ξ : EuclideanSpace ℝ (Fin n × Fin 2)) :
    WithLp.ofLp η ⬝ᵥ (realEllipticMatrix A *ᵥ WithLp.ofLp ξ) =
      (star (WithLp.ofLp (realCoordEquiv n η)) ⬝ᵥ
        (A *ᵥ WithLp.ofLp (realCoordEquiv n ξ))).re / 4 := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    realEllipticMatrix, Matrix.of_apply, Pi.star_apply, Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum,
    Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hη : ((realCoordEquiv n η).ofLp j) = ⟨η.ofLp (j, 0), η.ofLp (j, 1)⟩ := rfl
  have hξ : ((realCoordEquiv n ξ).ofLp k) = ⟨ξ.ofLp (k, 0), ξ.ofLp (k, 1)⟩ := rfl
  rw [hη, hξ]
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Quadratic form of `realEllipticMatrix A` equals `Re (v* A v) / 4`. -/
lemma realEllipticMatrix_toQuadraticForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (ξ : EuclideanSpace ℝ (Fin n × Fin 2)) :
    (realEllipticMatrix A).toQuadraticForm' (WithLp.ofLp ξ) =
      (star (WithLp.ofLp (realCoordEquiv n ξ)) ⬝ᵥ
        (A *ᵥ WithLp.ofLp (realCoordEquiv n ξ))).re / 4 := by
  rw [← realEllipticMatrix_dotProduct_mulVec A ξ ξ]
  simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  ring

/-- For any `C²` function `f` on `EuclideanSpace ℂ (Fin n)` and matrix `A`, the real
non-divergence operator of `realEllipticMatrix A` applied to `f ∘ realCoordEquiv n` equals
`(Matrix.trace (A * leviMatrix f (realCoordEquiv n x))).re`. -/
private lemma sum_realEllipticMatrix_fderiv_fderiv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {f : EuclideanSpace ℂ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n × Fin 2)}
    (hf : ContDiffAt ℝ 2 f (realCoordEquiv n x)) :
    ∑ p : Fin n × Fin 2, ∑ q : Fin n × Fin 2,
      realEllipticMatrix A p q * fderiv ℝ (fderiv ℝ (f ∘ realCoordEquiv n)) x
        (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
      (Matrix.trace (A * leviMatrix f (realCoordEquiv n x))).re := by
  set Φ := realCoordEquiv n
  have hcomp (p q : Fin n × Fin 2) :
      fderiv ℝ (fderiv ℝ (f ∘ Φ)) x (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
        fderiv ℝ (fderiv ℝ f) (Φ x) (Φ (EuclideanSpace.single p 1))
          (Φ (EuclideanSpace.single q 1)) :=
    Φ.toContinuousLinearEquiv.fderiv_fderiv_comp_right_apply_apply f x _ _
  simp_rw [hcomp]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, realEllipticMatrix, Matrix.of_apply,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib (s := (Finset.univ : Finset (Fin n)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h0 : ∀ i, Φ (EuclideanSpace.single (i, (0 : Fin 2)) 1) = EuclideanSpace.single i 1 :=
    realCoordEquiv_single_zero n
  have h1 : ∀ i, Φ (EuclideanSpace.single (i, (1 : Fin 2)) 1) =
      Complex.I • EuclideanSpace.single i 1 :=
    realCoordEquiv_single_one n
  simp only [h0, h1, Complex.mul_re, leviMatrix_apply, re_leviForm_apply, im_leviForm_apply]
  have hs1 := hf.isSymmSndFDerivAt (by simp) (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)
  have hs2 := hf.isSymmSndFDerivAt (by simp) (Complex.I • EuclideanSpace.single k 1)
    (Complex.I • EuclideanSpace.single j 1)
  have hs3 := hf.isSymmSndFDerivAt (by simp) (Complex.I • EuclideanSpace.single k 1)
    (EuclideanSpace.single j 1)
  have hs4 := hf.isSymmSndFDerivAt (by simp) (EuclideanSpace.single k 1)
    (Complex.I • EuclideanSpace.single j 1)
  rw [hs1, hs2, hs3, hs4]; ring

/-- Helper: `star v ⬝ᵥ v` has real part `‖v‖ ^ 2`. -/
private lemma re_star_dotProduct_self {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    (star (WithLp.ofLp v) ⬝ᵥ WithLp.ofLp v).re = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Helper: Hermitian positive-definite square root `S` and inverse square root `Si` extracted from
`Matrix.IsHermitian.spectral_theorem`, together with `S * S = A`, `Si * Si = A⁻¹`, `S * Si = 1`,
`Si * S = 1`, and `0 < A.det.re`. -/
private lemma posDef_spectral_sqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) :
    ∃ S Si : Matrix (Fin n) (Fin n) ℂ,
      S.IsHermitian ∧ Si.IsHermitian ∧
      S * S = A ∧ Si * Si = A⁻¹ ∧ S * Si = 1 ∧ Si * S = 1 ∧
      0 < A.det.re ∧ A.det = (A.det.re : ℂ) ∧ S.det = (Real.sqrt A.det.re : ℂ) := by
  set U : Matrix (Fin n) (Fin n) ℂ := (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  set d : Fin n → ℝ := hA.1.eigenvalues
  have hd : ∀ i, 0 < d i := hA.eigenvalues_pos
  have hu1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.1.eigenvectorUnitary.prop
  have hu2 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.1.eigenvectorUnitary.prop
  have hspec : A = U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ := by
    have h := hA.1.spectral_theorem
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, Function.comp_def,
      RCLike.ofReal_real_eq_id, Complex.coe_algebraMap, Matrix.star_eq_conjTranspose] using h
  have hconj (f g : Fin n → ℂ) :
      (U * Matrix.diagonal f * Uᴴ) * (U * Matrix.diagonal g * Uᴴ) =
        U * Matrix.diagonal (fun i ↦ f i * g i) * Uᴴ := by
    calc (U * Matrix.diagonal f * Uᴴ) * (U * Matrix.diagonal g * Uᴴ)
        = U * (Matrix.diagonal f * (Uᴴ * U) * Matrix.diagonal g) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ f i * g i) * Uᴴ := by
          rw [hu1, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  set S := U * Matrix.diagonal (fun i ↦ (Real.sqrt (d i) : ℂ)) * Uᴴ
  set Si := U * Matrix.diagonal (fun i ↦ ((Real.sqrt (d i))⁻¹ : ℂ)) * Uᴴ
  have hS_h : S.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [S, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    have h1 : star (fun i ↦ (Real.sqrt (d i) : ℂ)) = fun i ↦ (Real.sqrt (d i) : ℂ) := by
      ext i; simp
    rw [h1]
  have hSi_h : Si.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [Si, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    have h1 : star (fun i ↦ ((Real.sqrt (d i))⁻¹ : ℂ)) = fun i ↦ ((Real.sqrt (d i))⁻¹ : ℂ) := by
      ext i; simp
    rw [h1]
  have hSS : S * S = A := by
    rw [hconj, hspec]
    congr 1; congr 1; congr 1; ext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd i).le]
  have hSSi : S * Si = 1 := by
    rw [hconj]
    have h1 : Matrix.diagonal (fun i ↦ (Real.sqrt (d i) : ℂ) * ((Real.sqrt (d i))⁻¹ : ℂ)) = 1 := by
      rw [← Matrix.diagonal_one]; congr 1; ext i
      exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hd i)).ne')
    rw [h1, Matrix.mul_one, hu2]
  have hSiS : Si * S = 1 := by
    rw [hconj]
    have h1 : Matrix.diagonal (fun i ↦ ((Real.sqrt (d i))⁻¹ : ℂ) * (Real.sqrt (d i) : ℂ)) = 1 := by
      rw [← Matrix.diagonal_one]; congr 1; ext i
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hd i)).ne')
    rw [h1, Matrix.mul_one, hu2]
  have hSiSi : Si * Si = A⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    calc A * (Si * Si) = (S * S) * (Si * Si) := by rw [hSS]
      _ = S * (S * Si) * Si := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSSi, Matrix.mul_one, hSSi]
  have hAdet_eq : A.det = ((∏ i, d i : ℝ) : ℂ) := by
    rw [hA.1.det_eq_prod_eigenvalues, Complex.ofReal_prod]; rfl
  have hAdet_re : A.det.re = ∏ i, d i := by rw [hAdet_eq, Complex.ofReal_re]
  have hAdet_pos : 0 < A.det.re := hAdet_re ▸ Finset.prod_pos fun i _ ↦ hd i
  have hSdet : S.det = (Real.sqrt A.det.re : ℂ) := by
    have hUdet : U.det * Uᴴ.det = 1 := by rw [← Matrix.det_mul, hu2, Matrix.det_one]
    have h1 : S.det = ∏ i, (Real.sqrt (d i) : ℂ) := by
      calc S.det = U.det * (Matrix.diagonal (fun i ↦ (Real.sqrt (d i) : ℂ))).det * Uᴴ.det := by
              simp [S, Matrix.det_mul]
        _ = (U.det * Uᴴ.det) * ∏ i, (Real.sqrt (d i) : ℂ) := by rw [Matrix.det_diagonal]; ring
        _ = ∏ i, (Real.sqrt (d i) : ℂ) := by rw [hUdet, one_mul]
    rw [h1, ← Complex.ofReal_prod, hAdet_re, Real.sqrt_prod Finset.univ fun i _ ↦ (hd i).le]
  exact ⟨S, Si, hS_h, hSi_h, hSS, hSiSi, hSSi, hSiS, hAdet_pos,
    by rw [hAdet_eq, Complex.ofReal_re], hSdet⟩

/-- Spectral, inverse, and bilinear bounds for a Hermitian matrix with `lam ≤ A ≤ Lam`. -/
lemma posDef_and_inv_bounds_of_loewner {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {lam Lam : ℝ} (hlam : 0 < lam) (hA : A.IsHermitian)
    (hlo : ∀ v : EuclideanSpace ℂ (Fin n),
      lam * ‖v‖ ^ 2 ≤ (star (WithLp.ofLp v) ⬝ᵥ (A *ᵥ WithLp.ofLp v)).re)
    (hhi : ∀ v : EuclideanSpace ℂ (Fin n),
      (star (WithLp.ofLp v) ⬝ᵥ (A *ᵥ WithLp.ofLp v)).re ≤ Lam * ‖v‖ ^ 2) :
    A.PosDef ∧ 0 < A.det.re ∧ A⁻¹.IsHermitian ∧
      (∀ v : EuclideanSpace ℂ (Fin n),
        Lam⁻¹ * ‖v‖ ^ 2 ≤ (star (WithLp.ofLp v) ⬝ᵥ (A⁻¹ *ᵥ WithLp.ofLp v)).re ∧
        (star (WithLp.ofLp v) ⬝ᵥ (A⁻¹ *ᵥ WithLp.ofLp v)).re ≤ lam⁻¹ * ‖v‖ ^ 2) ∧
      (∀ u v : EuclideanSpace ℂ (Fin n),
        |(star (WithLp.ofLp u) ⬝ᵥ (A⁻¹ *ᵥ WithLp.ofLp v)).re| ≤ lam⁻¹ * ‖u‖ * ‖v‖) := by
  have heig (i : Fin n) : lam ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ Lam := by
    set u : EuclideanSpace ℂ (Fin n) := hA.eigenvectorBasis i
    have hnorm : ‖u‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
    have heq : hA.eigenvalues i = (star (WithLp.ofLp u) ⬝ᵥ (A *ᵥ WithLp.ofLp u)).re :=
      hA.eigenvalues_eq i
    have h1 := hlo u; have h2 := hhi u
    rw [hnorm, one_pow, mul_one, ← heq] at h1 h2
    exact ⟨h1, h2⟩
  have hpd : A.PosDef := hA.posDef_iff_eigenvalues_pos.mpr fun i ↦ lt_of_lt_of_le hlam (heig i).1
  obtain ⟨S, Si, hS_h, hSi_h, hSS, hSiSi, hSSi, hSiS, hdet, -, -⟩ := posDef_spectral_sqrt hpd
  have hinv_h : A⁻¹.IsHermitian := by
    rw [← hSiSi, Matrix.IsHermitian, Matrix.conjTranspose_mul, hSi_h.eq]
  have hq_inv (v : EuclideanSpace ℂ (Fin n)) :
      (star (WithLp.ofLp v) ⬝ᵥ (A⁻¹ *ᵥ WithLp.ofLp v)).re =
        ‖(WithLp.toLp 2 (Si *ᵥ WithLp.ofLp v) : EuclideanSpace ℂ (Fin n))‖ ^ 2 := by
    rw [← re_star_dotProduct_self]; congr 1
    simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hSi_h.eq, hSiSi]
  have hq_A (w : EuclideanSpace ℂ (Fin n)) :
      (star (WithLp.ofLp w) ⬝ᵥ (A *ᵥ WithLp.ofLp w)).re =
        ‖(WithLp.toLp 2 (S *ᵥ WithLp.ofLp w) : EuclideanSpace ℂ (Fin n))‖ ^ 2 := by
    rw [← re_star_dotProduct_self]; congr 1
    simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hS_h.eq, hSS]
  have hinv_b (v : EuclideanSpace ℂ (Fin n)) :
      Lam⁻¹ * ‖v‖ ^ 2 ≤ (star (WithLp.ofLp v) ⬝ᵥ (A⁻¹ *ᵥ WithLp.ofLp v)).re ∧
      (star (WithLp.ofLp v) ⬝ᵥ (A⁻¹ *ᵥ WithLp.ofLp v)).re ≤ lam⁻¹ * ‖v‖ ^ 2 := by
    by_cases hv : v = 0
    · subst hv; simp
    have hLam_pos : 0 < Lam := by
      by_contra h
      have h1 := hlo v; have h2 := hhi v
      have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
      nlinarith
    set w : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (Si *ᵥ WithLp.ofLp v)
    have hSw : (WithLp.toLp 2 (S *ᵥ WithLp.ofLp w) : EuclideanSpace ℂ (Fin n)) = v := by
      apply WithLp.ofLp_injective 2
      simp [w, Matrix.mulVec_mulVec, hSSi]
    have h1 := hlo w; have h2 := hhi w
    rw [hq_A w, hSw] at h1 h2
    rw [hq_inv v]
    constructor
    · rw [inv_mul_le_iff₀ hLam_pos]; linarith
    · rw [le_inv_mul_iff₀ hlam]; linarith
  have hbilin (u v : EuclideanSpace ℂ (Fin n)) :
      |(star (WithLp.ofLp u) ⬝ᵥ (A⁻¹ *ᵥ WithLp.ofLp v)).re| ≤ lam⁻¹ * ‖u‖ * ‖v‖ := by
    set su : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (Si *ᵥ WithLp.ofLp u)
    set sv : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (Si *ᵥ WithLp.ofLp v)
    have hid : star (WithLp.ofLp u) ⬝ᵥ (A⁻¹ *ᵥ WithLp.ofLp v) = @inner ℂ _ _ su sv := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm (WithLp.ofLp sv)]
      simp only [su, sv, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        hSi_h.eq, hSiSi]
    have hsu : ‖su‖ ≤ Real.sqrt lam⁻¹ * ‖u‖ := by
      have hsq : ‖su‖ ^ 2 ≤ (Real.sqrt lam⁻¹ * ‖u‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hlam.le), ← hq_inv u]
        exact (hinv_b u).2
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hsv : ‖sv‖ ≤ Real.sqrt lam⁻¹ * ‖v‖ := by
      have hsq : ‖sv‖ ^ 2 ≤ (Real.sqrt lam⁻¹ * ‖v‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hlam.le), ← hq_inv v]
        exact (hinv_b v).2
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    calc |(star (WithLp.ofLp u) ⬝ᵥ (A⁻¹ *ᵥ WithLp.ofLp v)).re|
        ≤ ‖(star (WithLp.ofLp u) ⬝ᵥ (A⁻¹ *ᵥ WithLp.ofLp v) : ℂ)‖ := Complex.abs_re_le_norm _
      _ = ‖@inner ℂ _ _ su sv‖ := by rw [hid]
      _ ≤ ‖su‖ * ‖sv‖ := norm_inner_le_norm su sv
      _ ≤ (Real.sqrt lam⁻¹ * ‖u‖) * (Real.sqrt lam⁻¹ * ‖v‖) :=
            mul_le_mul hsu hsv (norm_nonneg _) (by positivity)
      _ = (Real.sqrt lam⁻¹ * Real.sqrt lam⁻¹) * ‖u‖ * ‖v‖ := by ring
      _ = lam⁻¹ * ‖u‖ * ‖v‖ := by rw [Real.mul_self_sqrt (inv_nonneg.mpr hlam.le)]
  exact ⟨hpd, hdet, hinv_h, hinv_b, hbilin⟩

/-- Concavity of `A ↦ log (det A).re` on Hermitian positive definite matrices:
`log (det B).re - log (det A).re ≤ (trace (A⁻¹ * (B - A))).re`. -/
lemma log_det_sub_log_det_le_trace_inv_mul_sub {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    Real.log (B.det.re) - Real.log (A.det.re) ≤ (Matrix.trace (A⁻¹ * (B - A))).re := by
  obtain ⟨S, Si, -, hSi_h, -, hSiSi, hSSi, hSiS, hAdet_pos, hAdet_real, -⟩ :=
    posDef_spectral_sqrt hA
  obtain ⟨-, -, -, -, -, -, -, -, hBdet_pos, hBdet_real, -⟩ := posDef_spectral_sqrt hB
  have hSi_unit : IsUnit Si := ⟨⟨Si, S, hSiS, hSSi⟩, rfl⟩
  set C : Matrix (Fin n) (Fin n) ℂ := Si * B * Si
  have hC_pd : C.PosDef := by
    simpa only [C, hSi_h.eq] using
      hB.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hSi_unit)
  have hA_unit : IsUnit A.det :=
    isUnit_iff_ne_zero.mpr (by rw [hAdet_real]; exact Complex.ofReal_ne_zero.mpr hAdet_pos.ne')
  have hCdet : C.det.re = B.det.re / A.det.re := by
    have hC_eq : C.det = A⁻¹.det * B.det := by
      calc C.det = Si.det * B.det * Si.det := by simp [C, Matrix.det_mul]
        _ = (Si * Si).det * B.det := by rw [Matrix.det_mul]; ring
        _ = A⁻¹.det * B.det := by rw [hSiSi]
    conv_lhs => rw [hC_eq, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hAdet_real, hBdet_real,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re, inv_mul_eq_div]
  have hCre : C.det.re = ∏ i, hC_pd.1.eigenvalues i := by
    have h1 : C.det = ((∏ i, hC_pd.1.eigenvalues i : ℝ) : ℂ) := by
      rw [hC_pd.1.det_eq_prod_eigenvalues, Complex.ofReal_prod]; rfl
    rw [h1, Complex.ofReal_re]
  have hlog : Real.log (B.det.re) - Real.log (A.det.re) =
      ∑ i, Real.log (hC_pd.1.eigenvalues i) := by
    rw [← Real.log_div hBdet_pos.ne' hAdet_pos.ne', ← hCdet, hCre,
      Real.log_prod fun i _ ↦ (hC_pd.eigenvalues_pos i).ne']
  have htr : (Matrix.trace (A⁻¹ * (B - A))).re = ∑ i, (hC_pd.1.eigenvalues i - 1) := by
    have h1 : Matrix.trace (A⁻¹ * (B - A)) = Matrix.trace C - (n : ℂ) := by
      rw [mul_sub, Matrix.nonsing_inv_mul A hA_unit, Matrix.trace_sub, Matrix.trace_one,
        Fintype.card_fin]
      congr 1
      calc Matrix.trace (A⁻¹ * B) = Matrix.trace (Si * (Si * B)) := by
            rw [← hSiSi, Matrix.mul_assoc]
        _ = Matrix.trace ((Si * B) * Si) := Matrix.trace_mul_comm Si (Si * B)
    have htrC : Matrix.trace C = ∑ i, (hC_pd.1.eigenvalues i : ℂ) := by
      conv_lhs => rw [hC_pd.1.spectral_theorem, Unitary.conjStarAlgAut_apply,
        Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
      rfl
    rw [h1, htrC, Complex.sub_re, Complex.re_sum, Complex.natCast_re, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    simp only [Complex.ofReal_re]
  rw [hlog, htr]
  exact Finset.sum_le_sum fun i _ ↦ Real.log_le_sub_one_of_pos (hC_pd.eigenvalues_pos i)

/-- Symmetry of fourth-order real Fréchet derivatives: swapping the outer pair `(a, b)` with the
inner pair `(v, w)`. -/
private lemma fderiv_fderiv_swap_pairs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {z : E} (hu : ContDiffAt ℝ 4 u z) (a b v w : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y v w)) z a b =
      fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y a b)) z v w := by
  have hD2 : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ u)) z :=
    (hu.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)
  have hD2_diff_nhds : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) y := by
    filter_upwards [hD2.eventually (by norm_num)] with y hy
    exact hy.differentiableAt (by norm_num)
  have hD3_diff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) z :=
    (hD2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have heval (p q r s : E) :
      fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y r s)) z p q =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) z p q r s :=
    fderiv_fderiv_clm_apply_const_apply₂ hD2_diff_nhds hD3_diff r s p q
  rw [heval a b v w, heval v w a b]
  have h12 (p q r s : E) :
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) z p q r s =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) z q p r s := by
    rw [hD2.isSymmSndFDerivAt (by norm_num) p q]
  have h23 (p q r s : E) :
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) z p q r s =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) z p r q s := by
    have hsym : ∀ᶠ y in 𝓝 z, ∀ x₁ x₂,
        fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y x₁ x₂ = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y x₂ x₁ := by
      filter_upwards [(hu.fderiv_right (m := 3) (by norm_num)).eventually (by norm_num)] with
        y hy x₁ x₂
      exact (hy.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).isSymmSndFDerivAt (by norm_num) x₁ x₂
    exact congrArg (fun L : E →L[ℝ] ℝ ↦ L s) (fderiv_apply_apply_comm hsym p q r)
  have h34 (p q r s : E) :
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) z p q r s =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) z p q s r := by
    have heq : (fun y ↦ fderiv ℝ (fderiv ℝ u) y r s) =ᶠ[𝓝 z]
        (fun y ↦ fderiv ℝ (fderiv ℝ u) y s r) := by
      filter_upwards [hu.eventually (by norm_num)] with y hy
      exact (hy.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).isSymmSndFDerivAt (by norm_num) r s
    rw [← heval p q r s, ← heval p q s r, heq.fderiv.fderiv_eq]
  calc fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) z a b v w
      = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) z a v b w := h23 a b v w
    _ = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) z v a b w := h12 a v b w
    _ = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) z v a w b := h34 v a b w
    _ = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) z v w a b := h23 v a w b

/-- **Subsolution inequality for directional pure second derivatives** of a complex Monge–Ampère
solution: if `Real.log ((leviMatrix u y).det.re) = G y` near `z`, then for every direction `γ`,
`w_γ(y) := (leviForm u y γ γ).re` satisfies `(leviForm G z γ γ).re ≤ L_u w_γ(z)`. -/
lemma re_leviForm_le_sum_realEllipticMatrix_fderiv_fderiv {n : ℕ}
    {u G : EuclideanSpace ℂ (Fin n) → ℝ} {z : EuclideanSpace ℂ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hu : ContDiffOn ℝ 4 u (ball z r)) (hG : ContDiffOn ℝ 2 G (ball z r))
    (hpd : ∀ y ∈ ball z r, (leviMatrix u y).PosDef)
    (heq : ∀ y ∈ ball z r, Real.log ((leviMatrix u y).det.re) = G y)
    (γ : EuclideanSpace ℂ (Fin n)) :
    let Φ := realCoordEquiv n
    let x := Φ.symm z
    (leviForm G z γ γ).re ≤
      ∑ p : Fin n × Fin 2, ∑ q : Fin n × Fin 2,
        realEllipticMatrix (leviMatrix u z)⁻¹ p q *
          fderiv ℝ (fderiv ℝ ((fun y ↦ (leviForm u y γ γ).re) ∘ Φ)) x
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
  intro Φ x
  set A : Matrix (Fin n) (Fin n) ℂ := (leviMatrix u z)⁻¹
  set a := realEllipticMatrix A
  have hu_at : ContDiffAt ℝ 4 u z :=
    (hu z (mem_ball_self hr)).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hG_at : ContDiffAt ℝ 2 G z :=
    (hG z (mem_ball_self hr)).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  let g : EuclideanSpace ℂ (Fin n) → ℝ := fun y ↦
    G y - G z - ∑ p : Fin n × Fin 2, ∑ q : Fin n × Fin 2,
      a p q * (fderiv ℝ (fderiv ℝ u) y (Φ (EuclideanSpace.single p 1))
        (Φ (EuclideanSpace.single q 1)) -
        fderiv ℝ (fderiv ℝ u) z (Φ (EuclideanSpace.single p 1)) (Φ (EuclideanSpace.single q 1)))
  have htr_id (y : EuclideanSpace ℂ (Fin n)) (hy : y ∈ ball z r) :
      ∑ p : Fin n × Fin 2, ∑ q : Fin n × Fin 2,
        a p q * fderiv ℝ (fderiv ℝ u) y (Φ (EuclideanSpace.single p 1))
          (Φ (EuclideanSpace.single q 1)) = (Matrix.trace (A * leviMatrix u y)).re := by
    have huy : ContDiffAt ℝ 2 u y :=
      ((hu y hy).contDiffAt (isOpen_ball.mem_nhds hy)).of_le (by norm_num)
    have hsum := sum_realEllipticMatrix_fderiv_fderiv A (f := u) (x := Φ.symm y)
      (by simpa [Φ] using huy)
    rw [LinearIsometryEquiv.apply_symm_apply] at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    congr 1
    simpa [Φ] using (Φ.toContinuousLinearEquiv.fderiv_fderiv_comp_right_apply_apply u (Φ.symm y)
      (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)).symm
  have hg_max : IsLocalMax g z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with y hy
    have hgz : g z = 0 := by simp [g]
    rw [hgz]
    have hconc := log_det_sub_log_det_le_trace_inv_mul_sub (hpd z (mem_ball_self hr)) (hpd y hy)
    rw [heq y hy, heq z (mem_ball_self hr)] at hconc
    have hdiff : (Matrix.trace (A * (leviMatrix u y - leviMatrix u z))).re =
        (Matrix.trace (A * leviMatrix u y)).re - (Matrix.trace (A * leviMatrix u z)).re := by
      rw [mul_sub, Matrix.trace_sub, Complex.sub_re]
    have hsum_diff : ∑ p : Fin n × Fin 2, ∑ q : Fin n × Fin 2,
        a p q * (fderiv ℝ (fderiv ℝ u) y (Φ (EuclideanSpace.single p 1))
          (Φ (EuclideanSpace.single q 1)) -
          fderiv ℝ (fderiv ℝ u) z (Φ (EuclideanSpace.single p 1)) (Φ (EuclideanSpace.single q 1))) =
        (Matrix.trace (A * leviMatrix u y)).re - (Matrix.trace (A * leviMatrix u z)).re := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; rw [htr_id y hy, htr_id z (mem_ball_self hr)]
    dsimp only [g]; linarith
  have hD2u : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ u)) z :=
    (hu_at.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)
  have hfc (v₁ v₂ : EuclideanSpace ℂ (Fin n)) :
      ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ (fderiv ℝ u) y v₁ v₂) z :=
    (hD2u.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hsum_c2 : ContDiffAt ℝ 2 (fun y ↦ ∑ p : Fin n × Fin 2, ∑ q : Fin n × Fin 2,
      a p q * (fderiv ℝ (fderiv ℝ u) y (Φ (EuclideanSpace.single p 1))
        (Φ (EuclideanSpace.single q 1)) -
        fderiv ℝ (fderiv ℝ u) z (Φ (EuclideanSpace.single p 1))
          (Φ (EuclideanSpace.single q 1)))) z :=
    ContDiffAt.sum fun p _ ↦ ContDiffAt.sum fun q _ ↦
      contDiffAt_const.mul ((hfc _ _).sub contDiffAt_const)
  have hle0 : (leviForm g z γ γ).re ≤ 0 :=
    re_leviForm_nonpos_of_isLocalMax ((hG_at.sub contDiffAt_const).sub hsum_c2) hg_max γ
  have hlevi_const (c : ℝ) : leviForm (fun _ ↦ c) z = 0 := by
    ext v w; apply Complex.ext
    · simp [re_leviForm_apply]
    · simp [im_leviForm_apply]
  have hlevi_sub {f₁ f₂ : EuclideanSpace ℂ (Fin n) → ℝ}
      (hf₁ : ContDiffAt ℝ 2 f₁ z) (hf₂ : ContDiffAt ℝ 2 f₂ z) :
      leviForm (fun y ↦ f₁ y - f₂ y) z = leviForm f₁ z - leviForm f₂ z := by
    have h : (fun y ↦ f₁ y - f₂ y) = f₁ + fun y ↦ -f₂ y := by ext y; simp [sub_eq_add_neg]
    rw [h, leviForm_add hf₁ hf₂.neg]
    change leviForm f₁ z + leviForm (-f₂) z = leviForm f₁ z - leviForm f₂ z
    rw [leviForm_neg, sub_eq_add_neg]
  have hlevi_g : (leviForm g z γ γ).re = (leviForm G z γ γ).re -
      ∑ p : Fin n × Fin 2, ∑ q : Fin n × Fin 2,
        a p q * (leviForm (fun y ↦ fderiv ℝ (fderiv ℝ u) y
          (Φ (EuclideanSpace.single p 1)) (Φ (EuclideanSpace.single q 1))) z γ γ).re := by
    have h1 : (leviForm g z γ γ).re = (leviForm G z γ γ).re -
        (leviForm (fun y ↦ ∑ p : Fin n × Fin 2, ∑ q : Fin n × Fin 2,
          a p q * (fderiv ℝ (fderiv ℝ u) y (Φ (EuclideanSpace.single p 1))
            (Φ (EuclideanSpace.single q 1)) -
            fderiv ℝ (fderiv ℝ u) z (Φ (EuclideanSpace.single p 1))
              (Φ (EuclideanSpace.single q 1)))) z γ γ).re := by
      dsimp only [g]
      rw [hlevi_sub (hG_at.sub contDiffAt_const) hsum_c2, LinearMap.sub_apply, LinearMap.sub_apply,
        Complex.sub_re, hlevi_sub hG_at contDiffAt_const, LinearMap.sub_apply, LinearMap.sub_apply,
        hlevi_const]; simp
    rw [h1]; congr 1
    let term (p q : Fin n × Fin 2) : EuclideanSpace ℂ (Fin n) → ℝ :=
      a p q • fun y ↦ fderiv ℝ (fderiv ℝ u) y (Φ (EuclideanSpace.single p 1))
        (Φ (EuclideanSpace.single q 1)) -
        fderiv ℝ (fderiv ℝ u) z (Φ (EuclideanSpace.single p 1)) (Φ (EuclideanSpace.single q 1))
    have hterm_c2 (p q : Fin n × Fin 2) : ContDiffAt ℝ 2 (term p q) z :=
      contDiffAt_const.mul ((hfc _ _).sub contDiffAt_const)
    have hpi : (fun y ↦ ∑ p : Fin n × Fin 2, ∑ q : Fin n × Fin 2,
        a p q * (fderiv ℝ (fderiv ℝ u) y (Φ (EuclideanSpace.single p 1))
          (Φ (EuclideanSpace.single q 1)) -
          fderiv ℝ (fderiv ℝ u) z (Φ (EuclideanSpace.single p 1))
            (Φ (EuclideanSpace.single q 1)))) =
        ∑ p : Fin n × Fin 2, ∑ q : Fin n × Fin 2, term p q := by
      ext y; simp [term, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hpi, leviForm_sum Finset.univ (f := fun p ↦ ∑ q : Fin n × Fin 2, term p q) (fun p _ ↦ by
      have hq : (∑ q : Fin n × Fin 2, term p q) = fun y ↦ ∑ q, term p q y := by
        ext y; simp [Finset.sum_apply]
      rw [hq]; exact ContDiffAt.sum fun q _ ↦ hterm_c2 p q)]
    simp only [LinearMap.sum_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [leviForm_sum Finset.univ (f := fun q ↦ term p q) (fun q _ ↦ hterm_c2 p q)]
    simp only [LinearMap.sum_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [term]
    rw [leviForm_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      hlevi_sub (hfc _ _) contDiffAt_const, LinearMap.sub_apply, LinearMap.sub_apply,
      hlevi_const]; simp
  have hterm (p q : Fin n × Fin 2) :
      (leviForm (fun y ↦ fderiv ℝ (fderiv ℝ u) y
          (Φ (EuclideanSpace.single p 1)) (Φ (EuclideanSpace.single q 1))) z γ γ).re =
        fderiv ℝ (fderiv ℝ ((fun y ↦ (leviForm u y γ γ).re) ∘ Φ)) x
          (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
    have hcomp := Φ.toContinuousLinearEquiv.fderiv_fderiv_comp_right_apply_apply
      (fun y ↦ (leviForm u y γ γ).re) x (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)
    change _ = fderiv ℝ (fderiv ℝ ((fun y ↦ (leviForm u y γ γ).re) ∘ Φ.toContinuousLinearEquiv))
      x (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)
    rw [hcomp, show Φ.toContinuousLinearEquiv x = z from Φ.apply_symm_apply z]
    set vp := Φ (EuclideanSpace.single p 1); set vq := Φ (EuclideanSpace.single q 1)
    have hvp : Φ.toContinuousLinearEquiv (EuclideanSpace.single p 1) = vp := rfl
    have hvq : Φ.toContinuousLinearEquiv (EuclideanSpace.single q 1) = vq := rfl
    rw [hvp, hvq, re_leviForm_apply]
    have hw_eq : (fun y ↦ (leviForm u y γ γ).re) =
        (4⁻¹ : ℝ) • ((fun y ↦ fderiv ℝ (fderiv ℝ u) y γ γ) +
          (fun y ↦ fderiv ℝ (fderiv ℝ u) y (Complex.I • γ) (Complex.I • γ))) := by
      ext y; simp [re_leviForm_apply, div_eq_inv_mul]
    have h1 := hfc γ γ; have h2 := hfc (Complex.I • γ) (Complex.I • γ)
    have hsum_fderiv : fderiv ℝ (fderiv ℝ (fun y ↦ (leviForm u y γ γ).re)) z vp vq =
        (fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y γ γ)) z vp vq +
          fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y (Complex.I • γ) (Complex.I • γ)))
            z vp vq) / 4 := by
      rw [hw_eq]
      have hfd1 : fderiv ℝ ((4⁻¹ : ℝ) • ((fun y ↦ fderiv ℝ (fderiv ℝ u) y γ γ) +
          (fun y ↦ fderiv ℝ (fderiv ℝ u) y (Complex.I • γ) (Complex.I • γ)))) =ᶠ[𝓝 z]
          (4⁻¹ : ℝ) • (fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y γ γ) +
            fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y (Complex.I • γ) (Complex.I • γ))) := by
        filter_upwards [h1.eventually (by norm_num), h2.eventually (by norm_num)] with y hy1 hy2
        rw [fderiv_const_smul ((hy1.differentiableAt (by norm_num)).add
            (hy2.differentiableAt (by norm_num))),
          fderiv_add (hy1.differentiableAt (by norm_num)) (hy2.differentiableAt (by norm_num))]; rfl
      rw [hfd1.fderiv_eq, fderiv_const_smul
          ((h1.fderiv_right (m := 1) (by norm_num)).differentiableAt
            one_ne_zero |>.add
            ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)),
        fderiv_add ((h1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
          ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
      simp only [smul_apply, add_apply, smul_eq_mul]; ring
    rw [hsum_fderiv, fderiv_fderiv_swap_pairs hu_at γ γ vp vq,
      fderiv_fderiv_swap_pairs hu_at (Complex.I • γ) (Complex.I • γ) vp vq]
  rw [hlevi_g] at hle0
  have hsum_eq : ∑ p : Fin n × Fin 2, ∑ q : Fin n × Fin 2,
      a p q * (leviForm (fun y ↦ fderiv ℝ (fderiv ℝ u) y
        (Φ (EuclideanSpace.single p 1)) (Φ (EuclideanSpace.single q 1))) z γ γ).re =
      ∑ p : Fin n × Fin 2, ∑ q : Fin n × Fin 2,
        a p q * fderiv ℝ (fderiv ℝ ((fun y ↦ (leviForm u y γ γ).re) ∘ Φ)) x
          (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) :=
    Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by rw [hterm p q]
  linarith

/-- Helper: `T * (v ⊗ v*) * Tᴴ = (T v) ⊗ (T v)*`. -/
private lemma mul_vecMulVec_mul_conjTranspose {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin n → ℂ) :
    T * Matrix.vecMulVec v (star v) * Tᴴ = Matrix.vecMulVec (T *ᵥ v) (star (T *ᵥ v)) := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- Explicit positive rank-1 decomposition on a neighborhood of the identity matrix `1`. -/
private lemma rankOne_decomp_near_one {n : ℕ} (hn : 0 < n) :
    ∃ (ι₀ : Type) (_ : Fintype ι₀) (baseVec : ι₀ → EuclideanSpace ℂ (Fin n))
      (V : Set (Matrix (Fin n) (Fin n) ℂ)),
      IsOpen V ∧ (1 : Matrix (Fin n) (Fin n) ℂ) ∈ V ∧ (∀ idx, ‖baseVec idx‖ = 1) ∧
      ∀ B ∈ V, B.IsHermitian →
        ∃ w : ι₀ → ℝ, (∀ idx, 0 ≤ w idx ∧ w idx ≤ 2) ∧
          B = ∑ idx : ι₀, (w idx : ℂ) •
            Matrix.vecMulVec (WithLp.ofLp (baseVec idx)) (star (WithLp.ofLp (baseVec idx))) := by
  classical
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let rk1 (v : EuclideanSpace ℂ (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.vecMulVec (WithLp.ofLp v) (star (WithLp.ofLp v))
  let Off := {p : Fin n × Fin n // p.1 ≠ p.2}
  let ι₀ := Fin n ⊕ (Off × Fin 4)
  let s2 : ℝ := (Real.sqrt 2)⁻¹
  let eOf (j : Fin n) : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single j (1 : ℂ)
  let pairVec (r : Off) (c : Fin 4) : EuclideanSpace ℂ (Fin n) :=
    match c with
    | 0 => s2 • (eOf r.1.1 + eOf r.1.2)
    | 1 => s2 • (eOf r.1.1 - eOf r.1.2)
    | 2 => s2 • (eOf r.1.1 + Complex.I • eOf r.1.2)
    | 3 => s2 • (eOf r.1.1 - Complex.I • eOf r.1.2)
  let baseVec : ι₀ → EuclideanSpace ℂ (Fin n) := fun idx ↦
    match idx with | Sum.inl j => eOf j | Sum.inr (r, c) => pairVec r c
  have hbase_norm (idx : ι₀) : ‖baseVec idx‖ = 1 := by
    cases idx with
    | inl j => simp [baseVec, eOf]
    | inr rc =>
      rcases rc with ⟨⟨⟨j, k⟩, hne⟩, c⟩
      have hsq : ‖pairVec ⟨(j, k), hne⟩ c‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        fin_cases c <;>
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k⟩),
            Finset.sum_eq_zero fun m hm ↦ by
              have hm1 : m ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
              have hm2 : m ≠ k := (Finset.mem_erase.mp hm).1
              simp [pairVec, eOf, hm1, hm2]]
          simp [pairVec, eOf, hne, hne.symm, s2]
          norm_num
      nlinarith [norm_nonneg (pairVec ⟨(j, k), hne⟩ c)]
  let V : Set (Matrix (Fin n) (Fin n) ℂ) :=
    {B | ∀ p q : Fin n, ‖B p q - (1 : Matrix (Fin n) (Fin n) ℂ) p q‖ < (8 * (n : ℝ))⁻¹}
  have hV_open : IsOpen V := by
    simp_rw [V, Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun p ↦ isOpen_iInter_of_finite fun q ↦
      isOpen_lt (by fun_prop) continuous_const
  refine ⟨ι₀, inferInstance, baseVec, V, hV_open,
    fun p q ↦ by simp only [sub_self, norm_zero]; positivity, hbase_norm, fun B hBV hB ↦ ?_⟩
  let w : ι₀ → ℝ := fun idx ↦
    match idx with
    | Sum.inl j => (B j j).re - ((n : ℝ) - 1) / (4 * (n : ℝ))
    | Sum.inr (r, c) =>
        match c with
        | 0 => (16 * (n : ℝ))⁻¹ + (B r.1.1 r.1.2).re / 2
        | 1 => (16 * (n : ℝ))⁻¹ - (B r.1.1 r.1.2).re / 2
        | 2 => (16 * (n : ℝ))⁻¹ - (B r.1.1 r.1.2).im / 2
        | 3 => (16 * (n : ℝ))⁻¹ + (B r.1.1 r.1.2).im / 2
  have hw_b (idx : ι₀) : 0 ≤ w idx ∧ w idx ≤ 2 := by
    cases idx with
    | inl j =>
      have hre : |(B j j).re - 1| < (8 * (n : ℝ))⁻¹ :=
        (Complex.abs_re_le_norm (B j j - 1)).trans_lt (by simpa [Matrix.one_apply_eq] using hBV j j)
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      have h8 : (8 * (n : ℝ))⁻¹ ≤ 8⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      have h4 : ((n : ℝ) - 1) / (4 * (n : ℝ)) ≤ 4⁻¹ := by rw [div_le_iff₀ (by positivity)]; linarith
      have h4nn : 0 ≤ ((n : ℝ) - 1) / (4 * (n : ℝ)) := div_nonneg (by linarith) (by positivity)
      rw [abs_lt] at hre; exact ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩
    | inr rc =>
      rcases rc with ⟨⟨⟨j, k⟩, hne⟩, c⟩
      have hlt : ‖B j k‖ < (8 * (n : ℝ))⁻¹ := by simpa [Matrix.one_apply_ne hne] using hBV j k
      have hre : |(B j k).re| ≤ (8 * (n : ℝ))⁻¹ := (Complex.abs_re_le_norm _).trans hlt.le
      have him : |(B j k).im| ≤ (8 * (n : ℝ))⁻¹ := (Complex.abs_im_le_norm _).trans hlt.le
      have h16 : (16 * (n : ℝ))⁻¹ = (8 * (n : ℝ))⁻¹ / 2 := by field_simp [hnR.ne']; ring
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      have h8 : (8 * (n : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      rw [abs_le] at hre him
      fin_cases c <;> exact ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩
  refine ⟨w, hw_b, ?_⟩
  have hs2_sq : (s2 : ℂ) * (s2 : ℂ) = (2⁻¹ : ℂ) := by
    rw [← Complex.ofReal_mul]
    simp only [s2, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; rfl
  have hpair_sum (r : Off) (p q : Fin n) :
      ∑ c : Fin 4, ((w (Sum.inr (r, c)) : ℂ) • rk1 (pairVec r c)) p q =
        (if p = r.1.1 ∧ q = r.1.1 then ((8 * (n : ℝ))⁻¹ : ℂ) else 0) +
        (if p = r.1.2 ∧ q = r.1.2 then ((8 * (n : ℝ))⁻¹ : ℂ) else 0) +
        (if p = r.1.1 ∧ q = r.1.2 then B r.1.1 r.1.2 / 2 else 0) +
        (if p = r.1.2 ∧ q = r.1.1 then star (B r.1.1 r.1.2) / 2 else 0) := by
    rcases r with ⟨⟨j, k⟩, hne⟩
    have hreim : B j k = ((B j k).re : ℂ) + ((B j k).im : ℂ) * Complex.I :=
      (Complex.re_add_im (B j k)).symm
    have hst : star (B j k) = ((B j k).re : ℂ) - ((B j k).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have heval (c : Fin 4) (a : Fin n) :
        (pairVec ⟨(j, k), hne⟩ c).ofLp a =
          (s2 : ℂ) * ((if a = j then 1 else 0) +
            (match c with | 0 => 1 | 1 => -1 | 2 => Complex.I | 3 => -Complex.I) *
              (if a = k then 1 else 0)) := by
      fin_cases c <;> by_cases h1 : a = j <;> by_cases h2 : a = k <;>
        simp [pairVec, eOf, Complex.real_smul, h1, h2, hne, hne.symm, sub_eq_add_neg]
    have hstep (x a b : ℂ) :
        x * ((s2 : ℂ) * a * ((s2 : ℂ) * b)) = x * (2⁻¹ : ℂ) * (a * b) := by
      calc x * ((s2 : ℂ) * a * ((s2 : ℂ) * b)) = x * ((s2 : ℂ) * (s2 : ℂ)) * (a * b) := by ring
        _ = x * (2⁻¹ : ℂ) * (a * b) := by rw [hs2_sq]
    have hterm (c : Fin 4) :
        ((w (Sum.inr (⟨(j, k), hne⟩, c)) : ℂ) • rk1 (pairVec ⟨(j, k), hne⟩ c)) p q =
          (w (Sum.inr (⟨(j, k), hne⟩, c)) : ℂ) * (2⁻¹ : ℂ) *
            (((if p = j then (1 : ℂ) else 0) +
              (match c with | 0 => 1 | 1 => -1 | 2 => Complex.I | 3 => -Complex.I) *
                (if p = k then 1 else 0)) *
             ((if q = j then (1 : ℂ) else 0) +
              (match c with | 0 => 1 | 1 => -1 | 2 => -Complex.I | 3 => Complex.I) *
                (if q = k then 1 else 0))) := by
      simp only [rk1, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, heval]
      fin_cases c <;>
      · simp only [star_mul', star_add, star_neg, star_one, Complex.star_def,
          Complex.conj_ofReal, Complex.conj_I, apply_ite (starRingEnd ℂ), map_one, map_zero,
          neg_neg]
        exact hstep _ _ _
    rw [Fin.sum_univ_four]
    simp_rw [hterm]
    by_cases hpj : p = j <;> by_cases hpk : p = k <;> by_cases hqj : q = j <;> by_cases hqk : q = k
    all_goals try exact (hne (hpj.symm.trans hpk)).elim
    all_goals try exact (hne (hqj.symm.trans hqk)).elim
    all_goals
      simp only [hpj, hpk, hqj, hqk, hne, hne.symm, ↓reduceIte, and_self, and_false, false_and,
        mul_zero, zero_mul, add_zero, mul_one, one_mul]
    · simp only [w]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hnR.ne']; ring
    · simp only [w]; conv_rhs => rw [hreim]
      push_cast; ring
    · simp only [w]; conv_rhs => rw [hst]
      push_cast; ring
    · simp only [w]; push_cast; ring_nf; rw [Complex.I_sq]
      field_simp [Complex.ofReal_ne_zero.mpr hnR.ne']; ring
  ext p q
  rw [Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hdiag_term : ∑ j : Fin n, ((w (Sum.inl j) : ℂ) • rk1 (baseVec (Sum.inl j))) p q =
      if p = q then ((B p p).re - ((n : ℝ) - 1) / (4 * (n : ℝ)) : ℂ) else 0 := by
    rw [Finset.sum_eq_single p]
    · by_cases hpq : p = q
      · subst hpq; simp [w, rk1, baseVec, eOf, Matrix.vecMulVec_apply, PiLp.ofLp_single]
      · simp [rk1, baseVec, eOf, Matrix.vecMulVec_apply, PiLp.ofLp_single, hpq]
    · intro j _ hjp
      simp [rk1, baseVec, eOf, Matrix.vecMulVec_apply, PiLp.ofLp_single, Pi.single_apply, hjp.symm]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  rw [hdiag_term]
  have hpair_eq : ∑ r : Off, ∑ c : Fin 4,
      ((w (Sum.inr (r, c)) : ℂ) • rk1 (baseVec (Sum.inr (r, c)))) p q =
      ∑ r : Off, ((if p = r.1.1 ∧ q = r.1.1 then ((8 * (n : ℝ))⁻¹ : ℂ) else 0) +
        (if p = r.1.2 ∧ q = r.1.2 then ((8 * (n : ℝ))⁻¹ : ℂ) else 0) +
        (if p = r.1.1 ∧ q = r.1.2 then B r.1.1 r.1.2 / 2 else 0) +
        (if p = r.1.2 ∧ q = r.1.1 then star (B r.1.1 r.1.2) / 2 else 0)) :=
    Finset.sum_congr rfl fun r _ ↦ hpair_sum r p q
  rw [hpair_eq]
  simp only [Finset.sum_add_distrib]
  by_cases hpq : p = q
  · subst hpq
    have h3 : (∑ r : Off, if p = r.1.1 ∧ p = r.1.2 then B r.1.1 r.1.2 / 2 else 0) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ ite_eq_right fun ⟨h1, h2⟩ ↦ (r.2 (h1.symm.trans h2)).elim
    have h4 : (∑ r : Off, if p = r.1.2 ∧ p = r.1.1 then star (B r.1.1 r.1.2) / 2 else 0) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ ite_eq_right fun ⟨h1, h2⟩ ↦ (r.2 (h2.symm.trans h1)).elim
    have hc1 : (Finset.univ.filter fun r : Off ↦ p = r.1.1).card = n - 1 := by
      rw [← show (Finset.univ.erase p).card = n - 1 by simp]
      refine Finset.card_bij (fun r _ ↦ r.1.2)
        (fun r hr ↦ Finset.mem_erase.mpr
          ⟨((Finset.mem_filter.mp hr).2 ▸ r.2).symm, Finset.mem_univ _⟩)
        (fun r₁ h₁ r₂ h₂ heq ↦ Subtype.ext (Prod.ext
          ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2) heq))
        (fun k hk ↦ ⟨⟨(p, k), (Finset.mem_erase.mp hk).1.symm⟩, by simp, rfl⟩)
    have hc2 : (Finset.univ.filter fun r : Off ↦ p = r.1.2).card = n - 1 := by
      rw [← show (Finset.univ.erase p).card = n - 1 by simp]
      refine Finset.card_bij (fun r _ ↦ r.1.1)
        (fun r hr ↦ Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hr).2 ▸ r.2, Finset.mem_univ _⟩)
        (fun r₁ h₁ r₂ h₂ heq ↦ Subtype.ext (Prod.ext heq
          ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)))
        (fun k hk ↦ ⟨⟨(k, p), (Finset.mem_erase.mp hk).1⟩, by simp, rfl⟩)
    have hBpp : B p p = ((B p p).re : ℂ) := by
      have h := congrFun (congrFun hB.eq p) p
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
      exact (Complex.conj_eq_iff_re.mp h).symm
    simp only [↓reduceIte, and_self, h3, h4, add_zero, Finset.sum_ite, Finset.sum_const,
      nsmul_eq_mul, hc1, hc2]
    conv_lhs => rw [hBpp]
    rw [show ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 by rw [Nat.cast_sub hn, Nat.cast_one]]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hnR.ne']; ring
  · have h1 : (∑ r : Off, if p = r.1.1 ∧ q = r.1.1 then ((8 * (n : ℝ))⁻¹ : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ ite_eq_right fun ⟨h1, h2⟩ ↦ (hpq (h1.trans h2.symm)).elim
    have h2 : (∑ r : Off, if p = r.1.2 ∧ q = r.1.2 then ((8 * (n : ℝ))⁻¹ : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ ite_eq_right fun ⟨h1, h2⟩ ↦ (hpq (h1.trans h2.symm)).elim
    have h3 : (∑ r : Off, if p = r.1.1 ∧ q = r.1.2 then B r.1.1 r.1.2 / 2 else 0) = B p q / 2 := by
      rw [Finset.sum_eq_single (⟨(p, q), hpq⟩ : Off)]
      · simp
      · intro r _ hne
        exact ite_eq_right fun ⟨h1, h2⟩ ↦ (hne (Subtype.ext (Prod.ext h1.symm h2.symm))).elim
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    have h4 : (∑ r : Off, if p = r.1.2 ∧ q = r.1.1 then star (B r.1.1 r.1.2) / 2 else 0) =
        star (B q p) / 2 := by
      rw [Finset.sum_eq_single (⟨(q, p), Ne.symm hpq⟩ : Off)]
      · simp
      · intro r _ hne
        exact ite_eq_right fun ⟨h1, h2⟩ ↦ (hne (Subtype.ext (Prod.ext h2.symm h1.symm))).elim
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    have hBpq : star (B q p) = B p q := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hB.eq p) q
    simp only [hpq, ↓reduceIte, h1, h2, h3, h4, hBpq, zero_add]; ring

/-- **Finite-direction positive rank-1 decomposition of uniformly elliptic Hermitian matrices**
(Gilbarg–Trudinger Lemma 17.13 / Blocki Proposition 5.2). -/
lemma exists_finite_rankOne_decomp {n : ℕ} (hn : 0 < n) {κ : ℝ} (hκ : 1 ≤ κ) :
    ∃ (N : ℕ) (γ : Fin N → EuclideanSpace ℂ (Fin n)) (c₁ c₂ : ℝ),
      0 < N ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧
      (∀ ν, ‖γ ν‖ = 1) ∧
      (∀ j : Fin n, ∃ ν, γ ν = EuclideanSpace.single j 1) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.IsHermitian →
        (∀ v : EuclideanSpace ℂ (Fin n),
          κ⁻¹ * ‖v‖ ^ 2 ≤ (star (WithLp.ofLp v) ⬝ᵥ (A *ᵥ WithLp.ofLp v)).re ∧
          (star (WithLp.ofLp v) ⬝ᵥ (A *ᵥ WithLp.ofLp v)).re ≤ ‖v‖ ^ 2) →
        ∃ β : Fin N → ℝ, (∀ ν, c₁ ≤ β ν ∧ β ν ≤ c₂) ∧
          A = ∑ ν : Fin N, (β ν : ℂ) • Matrix.vecMulVec (WithLp.ofLp (γ ν))
            (star (WithLp.ofLp (γ ν))) := by
  classical
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  let rk1 (v : EuclideanSpace ℂ (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.vecMulVec (WithLp.ofLp v) (star (WithLp.ofLp v))
  have hrk1_herm (v : EuclideanSpace ℂ (Fin n)) : (rk1 v).IsHermitian := by
    ext p q; simp [rk1, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hrk1_q (u v : EuclideanSpace ℂ (Fin n)) :
      (star (WithLp.ofLp v) ⬝ᵥ (rk1 u *ᵥ WithLp.ofLp v)).re = ‖@inner ℂ _ _ u v‖ ^ 2 := by
    have h1 : star (WithLp.ofLp v) ⬝ᵥ (rk1 u *ᵥ WithLp.ofLp v) =
        star (@inner ℂ _ _ u v) * @inner ℂ _ _ u v := by
      simp only [rk1, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_sum, star_mul', Complex.star_def,
        starRingEnd_self_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  obtain ⟨ι₀, _, baseVec, V, hV_open, h1_mem_V, hbase_norm, hV_rep⟩ := rankOne_decomp_near_one hn
  have hconj_cont : Continuous (fun B : Matrix (Fin n) (Fin n) ℂ ↦ Bᴴ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      Complex.continuous_conj.comp
        ((continuous_apply i).comp
          (continuous_apply j : Continuous fun B : Matrix (Fin n) (Fin n) ℂ ↦ B j))
  let K' : Set (Matrix (Fin n) (Fin n) ℂ) :=
    {A | A.IsHermitian ∧ ∀ v : EuclideanSpace ℂ (Fin n),
      (2 * κ)⁻¹ * ‖v‖ ^ 2 ≤ (star (WithLp.ofLp v) ⬝ᵥ (A *ᵥ WithLp.ofLp v)).re ∧
      (star (WithLp.ofLp v) ⬝ᵥ (A *ᵥ WithLp.ofLp v)).re ≤ 2 * ‖v‖ ^ 2}
  have hK'_compact : IsCompact K' := by
    have hK'eq : K' = {A : Matrix (Fin n) (Fin n) ℂ | Aᴴ = A} ∩
        ⋂ v : EuclideanSpace ℂ (Fin n), {A : Matrix (Fin n) (Fin n) ℂ |
          (2 * κ)⁻¹ * ‖v‖ ^ 2 ≤ (star (WithLp.ofLp v) ⬝ᵥ (A *ᵥ WithLp.ofLp v)).re ∧
          (star (WithLp.ofLp v) ⬝ᵥ (A *ᵥ WithLp.ofLp v)).re ≤ 2 * ‖v‖ ^ 2} := by
      ext A; simp [K', Matrix.IsHermitian]
    have hq_cont (v : EuclideanSpace ℂ (Fin n)) :
        Continuous (fun A : Matrix (Fin n) (Fin n) ℂ ↦
          (star (WithLp.ofLp v) ⬝ᵥ (A *ᵥ WithLp.ofLp v)).re) := by
      simp only [dotProduct, Matrix.mulVec]; fun_prop
    have hclosed : IsClosed K' := by
      rw [hK'eq]
      exact (isClosed_eq hconj_cont continuous_id).inter (isClosed_iInter fun v ↦ IsClosed.inter
        (isClosed_le continuous_const (hq_cont v)) (isClosed_le (hq_cont v) continuous_const))
    have hsub_box : K' ⊆ Set.pi Set.univ fun _ : Fin n ↦
        Set.pi Set.univ fun _ : Fin n ↦ closedBall (0 : ℂ) (2 * (n : ℝ)) := by
      intro A hA j _ k _
      have hAh : A.IsHermitian := hA.1
      rw [Metric.mem_closedBall, dist_zero_right]
      set U := (hAh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
      have hspec : A = U * Matrix.diagonal (fun i ↦ (hAh.eigenvalues i : ℂ)) * Uᴴ := by
        simpa only [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, Function.comp_def,
          RCLike.ofReal_real_eq_id, Complex.coe_algebraMap, Matrix.star_eq_conjTranspose] using
          hAh.spectral_theorem
      have hUle (a b : Fin n) : ‖U a b‖ ≤ 1 := by
        have hU : U a b = (hAh.eigenvectorBasis b).ofLp a := rfl
        rw [hU]; exact (PiLp.norm_apply_le _ a).trans_eq (hAh.eigenvectorBasis.orthonormal.1 b)
      have hAjk : A j k = ∑ i : Fin n, U j i * (hAh.eigenvalues i : ℂ) * star (U k i) := by
        conv_lhs => rw [hspec]
        simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
      rw [hAjk]
      calc ‖∑ i : Fin n, U j i * (hAh.eigenvalues i : ℂ) * star (U k i)‖
          ≤ ∑ i : Fin n, ‖U j i * (hAh.eigenvalues i : ℂ) * star (U k i)‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin n, (2 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have h1 := (hA.2 (hAh.eigenvectorBasis i)).1
            have h2 := (hA.2 (hAh.eigenvectorBasis i)).2
            have hev : hAh.eigenvalues i =
                (star (WithLp.ofLp (hAh.eigenvectorBasis i)) ⬝ᵥ
                  (A *ᵥ WithLp.ofLp (hAh.eigenvectorBasis i))).re := hAh.eigenvalues_eq i
            rw [hAh.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one, ← hev] at h1 h2
            have heig_lo : 0 ≤ hAh.eigenvalues i := le_trans (by positivity) h1
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg heig_lo, norm_star]
            calc ‖U j i‖ * hAh.eigenvalues i * ‖U k i‖ ≤ 1 * 2 * 1 :=
                  mul_le_mul (mul_le_mul (hUle j i) h2 heig_lo zero_le_one) (hUle k i)
                    (norm_nonneg _) (by norm_num)
              _ = 2 := by ring
        _ = 2 * (n : ℝ) := by simp [mul_comm]
    exact (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_closedBall (0 : ℂ) (2 * (n : ℝ))).of_isClosed_subset hclosed hsub_box
  have hpatch (A₀ : Matrix (Fin n) (Fin n) ℂ) (hA₀ : A₀ ∈ K') :
      ∃ (U : Set (Matrix (Fin n) (Fin n) ℂ)) (vecs : ι₀ → EuclideanSpace ℂ (Fin n)),
        IsOpen U ∧ A₀ ∈ U ∧ (∀ idx, ‖vecs idx‖ = 1) ∧
        ∀ A ∈ U, A.IsHermitian → ∃ w : ι₀ → ℝ, (∀ idx, 0 ≤ w idx ∧ w idx ≤ 4) ∧
          A = ∑ idx : ι₀, (w idx : ℂ) • rk1 (vecs idx) := by
    obtain ⟨hpd₀, -, -, -, -⟩ := posDef_and_inv_bounds_of_loewner
      (by positivity : (0 : ℝ) < (2 * κ)⁻¹)
      hA₀.1 (fun v ↦ (hA₀.2 v).1) (fun v ↦ (hA₀.2 v).2)
    obtain ⟨S₀, S₀i, hS₀_h, hS₀i_h, hS₀_sq, -, hS₀_r, hS₀_l, -, -, -⟩ := posDef_spectral_sqrt hpd₀
    have hS₀iA₀ : S₀i * A₀ * S₀iᴴ = 1 := by
      rw [hS₀i_h.eq, ← hS₀_sq]
      calc S₀i * (S₀ * S₀) * S₀i = (S₀i * S₀) * (S₀ * S₀i) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hS₀_l, hS₀_r, Matrix.mul_one]
    let img (idx : ι₀) : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (S₀ *ᵥ WithLp.ofLp (baseVec idx))
    have himg_sq (idx : ι₀) :
        ‖img idx‖ ^ 2 =
          (star (WithLp.ofLp (baseVec idx)) ⬝ᵥ (A₀ *ᵥ WithLp.ofLp (baseVec idx))).re := by
      rw [← re_star_dotProduct_self]; congr 1
      simp only [img, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        hS₀_h.eq, hS₀_sq]
    have himg_pos (idx : ι₀) : 0 < ‖img idx‖ := by
      have h := (hA₀.2 (baseVec idx)).1
      rw [hbase_norm idx, one_pow, mul_one, ← himg_sq idx] at h
      by_contra h0; push Not at h0
      rw [le_antisymm h0 (norm_nonneg _), zero_pow two_ne_zero] at h
      linarith [show (0 : ℝ) < (2 * κ)⁻¹ by positivity]
    have himg_le (idx : ι₀) : ‖img idx‖ ^ 2 ≤ 2 := by
      have h := (hA₀.2 (baseVec idx)).2; rwa [hbase_norm idx, one_pow, mul_one, ← himg_sq idx] at h
    let vecs : ι₀ → EuclideanSpace ℂ (Fin n) := fun idx ↦ (‖img idx‖⁻¹ : ℝ) • img idx
    refine ⟨{A | S₀i * A * S₀iᴴ ∈ V}, vecs,
      hV_open.preimage ((continuous_const.mul continuous_id).mul continuous_const),
      by simpa [hS₀iA₀] using h1_mem_V,
      fun idx ↦ by simp [vecs, norm_smul, inv_mul_cancel₀ (himg_pos idx).ne'], fun A hAU hA ↦ ?_⟩
    set B := S₀i * A * S₀iᴴ
    have hB_h : B.IsHermitian := by
      rw [Matrix.IsHermitian]; simp only [B, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
    obtain ⟨w₀, hw₀_b, hw₀_eq⟩ := hV_rep B hAU hB_h
    refine ⟨fun idx ↦ w₀ idx * ‖img idx‖ ^ 2,
      fun idx ↦ ⟨mul_nonneg (hw₀_b idx).1 (sq_nonneg _),
        by nlinarith [(hw₀_b idx).2, himg_le idx, sq_nonneg ‖img idx‖]⟩, ?_⟩
    have hA_eq : A = S₀ * B * S₀ᴴ := by
      dsimp only [B]; rw [hS₀_h.eq, hS₀i_h.eq]
      calc A = (S₀ * S₀i) * A * (S₀i * S₀) := by rw [hS₀_r, hS₀_l, Matrix.one_mul, Matrix.mul_one]
        _ = S₀ * (S₀i * A * S₀i) * S₀ := by simp only [Matrix.mul_assoc]
    rw [hA_eq, show B = ∑ idx : ι₀, (w₀ idx : ℂ) • rk1 (baseVec idx) from hw₀_eq,
      Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec_mul_conjTranspose]
    ext p q
    simp only [rk1, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, vecs, img,
      PiLp.smul_apply, Complex.real_smul, smul_eq_mul, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    have hinv : ((‖img idx‖ ^ 2 : ℝ) : ℂ) * ((‖img idx‖⁻¹ : ℂ) * (‖img idx‖⁻¹ : ℂ)) = 1 := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        show ‖img idx‖ ^ 2 * (‖img idx‖⁻¹ * ‖img idx‖⁻¹) = 1 by field_simp [(himg_pos idx).ne'],
        Complex.ofReal_one]
    push_cast
    calc (w₀ idx : ℂ) * ((S₀ *ᵥ WithLp.ofLp (baseVec idx)) p *
          (starRingEnd ℂ) ((S₀ *ᵥ WithLp.ofLp (baseVec idx)) q))
        = (w₀ idx : ℂ) * ((((‖img idx‖ ^ 2 : ℝ) : ℂ) * ((‖img idx‖⁻¹ : ℂ) * (‖img idx‖⁻¹ : ℂ))) *
            ((S₀ *ᵥ WithLp.ofLp (baseVec idx)) p *
              (starRingEnd ℂ) ((S₀ *ᵥ WithLp.ofLp (baseVec idx)) q))) := by rw [hinv, one_mul]
      _ = _ := by push_cast; ring
  choose U_of vecs_of hU_open hU_mem hvecs_norm hvecs_rep using hpatch
  let U_fam (A₀ : Matrix (Fin n) (Fin n) ℂ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
    if h : A₀ ∈ K' then U_of A₀ h else ∅
  obtain ⟨t_cov, ht_sub, ht_fin, ht_cov⟩ := hK'_compact.elim_finite_subcover_image
    (c := U_fam)
    (fun A₀ hA₀ ↦ by simp only [U_fam, hA₀, ↓reduceDIte]; exact hU_open A₀ hA₀)
    (fun A₀ hA₀ ↦ Set.mem_biUnion hA₀ (by simp only [U_fam, hA₀, ↓reduceDIte]; exact hU_mem A₀ hA₀))
  let s : Finset (Matrix (Fin n) (Fin n) ℂ) := ht_fin.toFinset
  have hs_sub : ∀ A₀ ∈ s, A₀ ∈ K' := fun A₀ h ↦ ht_sub (ht_fin.mem_toFinset.mp h)
  let ιAll := Fin n ⊕ ({x // x ∈ s} × ι₀)
  let eFin : Fin (Fintype.card ιAll) ≃ ιAll := (Fintype.equivFin ιAll).symm
  set N : ℕ := Fintype.card ιAll
  have hN_pos : 0 < N := Fintype.card_pos_iff.mpr ⟨Sum.inl ⟨0, hn⟩⟩
  let γAll : ιAll → EuclideanSpace ℂ (Fin n) := fun x ↦
    match x with
    | Sum.inl j => EuclideanSpace.single j (1 : ℂ)
    | Sum.inr (⟨A₀, hA₀⟩, idx) => vecs_of A₀ (hs_sub A₀ hA₀) idx
  let γ : Fin N → EuclideanSpace ℂ (Fin n) := γAll ∘ eFin
  have hγ_norm (ν : Fin N) : ‖γ ν‖ = 1 := by
    change ‖γAll (eFin ν)‖ = 1
    rcases eFin ν with j | ⟨⟨A₀, hA₀⟩, idx⟩
    · simp [γAll]
    · exact hvecs_norm A₀ (hs_sub A₀ hA₀) idx
  set η : ℝ := (2 * κ * (N : ℝ))⁻¹
  have hη : 0 < η := by positivity
  refine ⟨N, γ, η, 4 + η, hN_pos, hη, by linarith, hγ_norm,
    fun j ↦ ⟨eFin.symm (Sum.inl j), by simp [γ, γAll]⟩, fun A hA hAb ↦ ?_⟩
  set M₀ : Matrix (Fin n) (Fin n) ℂ := ∑ ν : Fin N, rk1 (γ ν)
  have hM₀_herm : M₀.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun ν _ ↦ (hrk1_herm (γ ν)).eq
  have hM₀_q (v : EuclideanSpace ℂ (Fin n)) :
      0 ≤ (star (WithLp.ofLp v) ⬝ᵥ (M₀ *ᵥ WithLp.ofLp v)).re ∧
      (star (WithLp.ofLp v) ⬝ᵥ (M₀ *ᵥ WithLp.ofLp v)).re ≤ (N : ℝ) * ‖v‖ ^ 2 := by
    rw [show (star (WithLp.ofLp v) ⬝ᵥ (M₀ *ᵥ WithLp.ofLp v)).re =
        ∑ ν : Fin N, ‖@inner ℂ _ _ (γ ν) v‖ ^ 2 by
      simp only [M₀, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, hrk1_q]]
    refine ⟨Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, (Finset.sum_le_sum fun ν _ ↦ ?_).trans
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])⟩
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (γ ν) v; rw [hγ_norm ν, one_mul] at hcs
    exact pow_le_pow_left₀ (norm_nonneg _) hcs 2
  set A' : Matrix (Fin n) (Fin n) ℂ := A - (η : ℂ) • M₀
  have hA'_mem : A' ∈ K' := by
    refine ⟨hA.sub (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hM₀_herm.eq]; simp),
      fun v ↦ ?_⟩
    rw [show (star (WithLp.ofLp v) ⬝ᵥ (A' *ᵥ WithLp.ofLp v)).re =
        (star (WithLp.ofLp v) ⬝ᵥ (A *ᵥ WithLp.ofLp v)).re -
          η * (star (WithLp.ofLp v) ⬝ᵥ (M₀ *ᵥ WithLp.ofLp v)).re by
      simp [A', Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]]
    have hηN : η * (N : ℝ) = (2 * κ)⁻¹ := by
      simp only [η]; field_simp [hκ_pos.ne', (Nat.cast_pos.mpr hN_pos).ne']
    have h1 : η * (star (WithLp.ofLp v) ⬝ᵥ (M₀ *ᵥ WithLp.ofLp v)).re ≤ (2 * κ)⁻¹ * ‖v‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left (hM₀_q v).2 hη.le).trans (by rw [← mul_assoc, hηN])
    have h3 : κ⁻¹ - (2 * κ)⁻¹ = (2 * κ)⁻¹ := by field_simp [hκ_pos.ne']; ring
    exact ⟨by nlinarith [(hAb v).1, h1, h3],
      by nlinarith [(hAb v).2, mul_nonneg hη.le (hM₀_q v).1, sq_nonneg ‖v‖]⟩
  obtain ⟨A₀, hA₀t, hA'U⟩ := Set.mem_iUnion₂.mp (ht_cov hA'_mem)
  have hA₀s : A₀ ∈ s := ht_fin.mem_toFinset.mpr hA₀t
  obtain ⟨w, hw_b, hw_eq⟩ := hvecs_rep A₀ (ht_sub hA₀t) A'
    (by simpa only [U_fam, ht_sub hA₀t, ↓reduceDIte] using hA'U) hA'_mem.1
  let βAll : ιAll → ℝ := fun x ↦
    match x with | Sum.inl _ => η | Sum.inr (⟨B₀, _⟩, idx) => if B₀ = A₀ then w idx + η else η
  refine ⟨βAll ∘ eFin, fun ν ↦ ?_, ?_⟩
  · change η ≤ βAll (eFin ν) ∧ βAll (eFin ν) ≤ 4 + η
    rcases eFin ν with j | ⟨⟨B₀, _⟩, idx⟩
    · exact ⟨le_rfl, by linarith⟩
    · by_cases hB : B₀ = A₀
      · simp only [βAll, hB, ↓reduceIte, le_add_iff_nonneg_left, add_le_add_iff_right]
        exact ⟨(hw_b idx).1, (hw_b idx).2⟩
      · simp only [βAll, hB, ↓reduceIte, le_refl, true_and]; linarith
  · have hsum_split : ∑ ν : Fin N, ((βAll (eFin ν) : ℝ) : ℂ) • rk1 (γ ν) =
        (∑ x : ιAll, ((βAll x - η : ℝ) : ℂ) • rk1 (γAll x)) + (η : ℂ) • M₀ := by
      rw [show (η : ℂ) • M₀ = ∑ ν : Fin N, (η : ℂ) • rk1 (γ ν) by simp [M₀, Finset.smul_sum],
        ← Fintype.sum_equiv eFin (fun ν ↦ ((βAll (eFin ν) - η : ℝ) : ℂ) • rk1 (γ ν))
          (fun x ↦ ((βAll x - η : ℝ) : ℂ) • rk1 (γAll x)) (fun _ ↦ rfl), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ν _ ↦ by
        rw [← add_smul, ← Complex.ofReal_add, sub_add_cancel]
    change A = ∑ ν : Fin N, ((βAll (eFin ν) : ℝ) : ℂ) • rk1 (γ ν)
    rw [hsum_split, show A = A' + (η : ℂ) • M₀ from (sub_add_cancel A _).symm]
    congr 1; rw [hw_eq, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have h0 : ∑ j : Fin n, ((βAll (Sum.inl j) - η : ℝ) : ℂ) • rk1 (γAll (Sum.inl j)) = 0 := by
      simp [βAll]
    rw [h0, zero_add, Finset.sum_eq_single (⟨A₀, hA₀s⟩ : {x // x ∈ s})]
    · exact Finset.sum_congr rfl fun idx _ ↦ by simp [βAll, γAll]
    · rintro ⟨B₀, hB₀⟩ _ hne
      have hBA : B₀ ≠ A₀ := fun h ↦ hne (Subtype.ext h)
      exact Finset.sum_eq_zero fun idx _ ↦ by simp [βAll, hBA]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim


end ComplexEvansKrylov

end TauCeti
