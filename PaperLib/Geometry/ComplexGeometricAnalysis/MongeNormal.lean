/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeLaplacian

/-!
# Quadratic Holomorphic Normal Coordinates

Builds quadratic holomorphic normal coordinates `quadCoord` killing the first derivatives of a
Kähler background metric at a point, establishes Kähler symmetry preservation for `christoffel`
and the Levi-matrix pullback formula `leviMatrix_comp_mulVec_quadCoord`, and derives the exact
normal-coordinate curvature formula `Δ_i Gn_{aa}(0) = Δ_i A_{aa}(0) - 4 ∑_r ‖Γ^r_{ia}‖²`
(`quadNormal_deriv_and_laplacian`) together with its polynomial upper bound
(`quadNormal_curvature_bound`).
-/

public section
noncomputable section

open Complex ContinuousLinearMap Filter Matrix Metric Set TauCeti
open scoped ComplexConjugate ComplexOrder ContDiff Manifold MatrixOrder
  RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace TauCeti.MongeAmpere

/-! ### Quadratic Holomorphic Normal Coordinates -/

section QuadraticNormalCoords

variable {n : ℕ}

/-- Christoffel coefficients `Γ^k_{pq} = (1/2)(∂_{x_p} A_{kq} - I ∂_{y_p} A_{kq})(0)` for a
normalized background Hermitian matrix `A` (`A 0 = 1`). -/
def christoffel (A : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) (k p q : Fin n) : ℂ :=
  (2 : ℂ)⁻¹ *
    (dirDeriv (eReal p) (fun w ↦ A w k q) 0 - Complex.I * dirDeriv (eImag p) (fun w ↦ A w k q) 0)

/-- Quadratic holomorphic normal coordinate map `Φ(w)_k = w_k - (1/2) ∑_{p,q} Γ^k_{pq} w_p w_q`. -/
def quadCoord (Γ : Fin n → Fin n → Fin n → ℂ) (w : Fin n → ℂ) : Fin n → ℂ :=
  fun k ↦ w k - (2 : ℂ)⁻¹ * ∑ p : Fin n, ∑ q : Fin n, Γ k p q * w p * w q

/-- Complex Jacobian matrix `J(w)_{kj} = δ_{kj} - ∑_p Γ^k_{pj} w_p` of `quadCoord Γ`. -/
def quadJac (Γ : Fin n → Fin n → Fin n → ℂ) (w : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k j ↦ (1 : Matrix (Fin n) (Fin n) ℂ) k j - ∑ p : Fin n, Γ k p j * w p

@[simp]
theorem quadCoord_zero (Γ : Fin n → Fin n → Fin n → ℂ) : quadCoord Γ 0 = 0 := by
  ext k; simp [quadCoord]

@[simp]
theorem quadJac_zero (Γ : Fin n → Fin n → Fin n → ℂ) : quadJac Γ 0 = 1 := by
  ext k j; simp [quadJac]

@[simp]
theorem quadJac_apply (Γ : Fin n → Fin n → Fin n → ℂ) (w : Fin n → ℂ) (k j : Fin n) :
    quadJac Γ w k j = (1 : Matrix (Fin n) (Fin n) ℂ) k j - ∑ p : Fin n, Γ k p j * w p := by
  simp [quadJac]

theorem contDiff_quadCoord (Γ : Fin n → Fin n → Fin n → ℂ) : ContDiff ℂ ∞ (quadCoord Γ) := by
  refine contDiff_pi.mpr fun k ↦
    (contDiff_apply ℂ (fun _ : Fin n ↦ ℂ) k).sub (contDiff_const.mul ?_)
  refine ContDiff.sum fun p _ ↦ ContDiff.sum fun q _ ↦ ?_
  exact (contDiff_const.mul (contDiff_apply ℂ (fun _ : Fin n ↦ ℂ) p)).mul
    (contDiff_apply ℂ (fun _ : Fin n ↦ ℂ) q)

theorem contDiff_quadJac_entry (Γ : Fin n → Fin n → Fin n → ℂ) (k j : Fin n) :
    ContDiff ℝ ∞ (fun w ↦ quadJac Γ w k j) := by
  simp only [quadJac_apply]
  refine contDiff_const.sub (ContDiff.sum fun p _ ↦ ?_)
  exact contDiff_const.mul ((contDiff_apply ℂ (fun _ : Fin n ↦ ℂ) p).restrict_scalars ℝ)

theorem hasFDerivAt_quadCoord {Γ : Fin n → Fin n → Fin n → ℂ}
    (hΓ : ∀ k p q, Γ k p q = Γ k q p) (w : Fin n → ℂ) :
    HasFDerivAt (quadCoord Γ)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (quadJac Γ w))) w := by
  have hpi : HasFDerivAt (fun z k ↦ quadCoord Γ z k)
      (ContinuousLinearMap.pi fun k ↦
        (ContinuousLinearMap.proj (R := ℂ) k).comp
          (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (quadJac Γ w)))) w := by
    refine hasFDerivAt_pi.mpr fun k ↦ ?_
    let pr (p : Fin n) : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) p
    have hterm (p q : Fin n) : HasFDerivAt (fun z : Fin n → ℂ ↦ Γ k p q * z p * z q)
        ((Γ k p q * w q) • pr p + (Γ k p q * w p) • pr q) w := by
      have h1 : HasFDerivAt (fun z : Fin n → ℂ ↦ Γ k p q * z p) (Γ k p q • pr p) w :=
        (pr p).hasFDerivAt.const_mul (Γ k p q)
      have h2 : HasFDerivAt (fun z : Fin n → ℂ ↦ z q) (pr q) w := (pr q).hasFDerivAt
      convert h1.mul h2 using 1
      ext v
      simp only [pr, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
    have hsum : HasFDerivAt
        (fun z : Fin n → ℂ ↦ ∑ p : Fin n, ∑ q : Fin n, Γ k p q * z p * z q)
        (∑ p : Fin n, ∑ q : Fin n, ((Γ k p q * w q) • pr p + (Γ k p q * w p) • pr q)) w := by
      simpa only [Finset.sum_fn] using
        HasFDerivAt.sum fun p _ ↦ by
          simpa only [Finset.sum_fn] using HasFDerivAt.sum fun q _ ↦ hterm p q
    have hall : HasFDerivAt (fun z : Fin n → ℂ ↦ quadCoord Γ z k)
        (pr k - (2 : ℂ)⁻¹ •
          ∑ p : Fin n, ∑ q : Fin n, ((Γ k p q * w q) • pr p + (Γ k p q * w p) • pr q)) w := by
      convert (pr k).hasFDerivAt.sub (hsum.const_mul (2 : ℂ)⁻¹) using 1
      ext z
      simp [quadCoord, pr]
    convert hall using 1
    ext v
    simp only [pr, ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      quadJac_apply, sub_apply, smul_apply, sum_apply, add_apply, smul_eq_mul]
    have h1sum :
        ∑ j : Fin n, ((1 : Matrix (Fin n) (Fin n) ℂ) k j - ∑ p, Γ k p j * w p) * v j =
        v k - ∑ j : Fin n, ∑ p : Fin n, Γ k p j * w p * v j := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
      congr 1
      rw [Finset.sum_eq_single k]
      · simp [Matrix.one_apply_eq]
      · intro j _ hjk; simp [Matrix.one_apply_ne (Ne.symm hjk)]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [h1sum]
    have hsym_sum :
        ∑ p : Fin n, ∑ q : Fin n, (Γ k p q * w q * v p + Γ k p q * w p * v q) =
          2 * ∑ j : Fin n, ∑ p : Fin n, Γ k p j * w p * v j := by
      simp_rw [Finset.sum_add_distrib]
      have hswap : ∑ p : Fin n, ∑ q : Fin n, Γ k p q * w q * v p =
          ∑ j : Fin n, ∑ p : Fin n, Γ k p j * w p * v j := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
        rw [hΓ k j p]
      have hswap2 : ∑ p : Fin n, ∑ q : Fin n, Γ k p q * w p * v q =
          ∑ j : Fin n, ∑ p : Fin n, Γ k p j * w p * v j := Finset.sum_comm
      rw [hswap, hswap2]; ring
    rw [hsym_sum]; ring
  convert hpi using 1
  ext v k
  rfl

theorem fderiv_mulVec_quadCoord_apply {Γ : Fin n → Fin n → Fin n → ℂ}
    (hΓ : ∀ k p q, Γ k p q = Γ k q p) (w₀ : Fin n → ℂ) (P : Matrix (Fin n) (Fin n) ℂ)
    (w v : Fin n → ℂ) :
    fderiv ℂ (fun z ↦ w₀ + P *ᵥ quadCoord Γ z) w v = (P * quadJac Γ w) *ᵥ v := by
  let L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin P)
  have h1 : HasFDerivAt (fun z ↦ w₀ + P *ᵥ quadCoord Γ z)
      (L.comp (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (quadJac Γ w)))) w :=
    (L.hasFDerivAt.comp w (hasFDerivAt_quadCoord hΓ w)).const_add w₀
  rw [h1.fderiv]
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, L]

/-- Pullback of the Levi matrix under the shifted quadratic holomorphic coordinate map
`z ↦ w₀ + P *ᵥ quadCoord Γ z`. -/
theorem leviMatrix_comp_mulVec_quadCoord {Γ : Fin n → Fin n → Fin n → ℂ}
    (hΓ : ∀ k p q, Γ k p q = Γ k q p) (w₀ : Fin n → ℂ) (P : Matrix (Fin n) (Fin n) ℂ)
    {u₀ : (Fin n → ℂ) → ℝ} {w : Fin n → ℂ}
    (hu : ContDiffAt ℝ 2 u₀ (w₀ + P *ᵥ quadCoord Γ w)) :
    leviMatrix (Pi.basisFun ℂ (Fin n)) (fun z ↦ u₀ (w₀ + P *ᵥ quadCoord Γ z)) w =
      (P * quadJac Γ w)ᴴ *
        leviMatrix (Pi.basisFun ℂ (Fin n)) u₀ (w₀ + P *ᵥ quadCoord Γ w) *
        (P * quadJac Γ w) := by
  let Ψ : (Fin n → ℂ) → (Fin n → ℂ) := fun z ↦ w₀ + P *ᵥ quadCoord Γ z
  let Q : Matrix (Fin n) (Fin n) ℂ := P * quadJac Γ w
  have hΨ : ContDiff ℂ ∞ Ψ :=
    contDiff_const.add
      ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin P)).contDiff.comp
        (contDiff_quadCoord Γ))
  ext i j
  rw [leviMatrix_apply]
  have hcomp : leviForm (u₀ ∘ Ψ) w (Pi.basisFun ℂ (Fin n) i) (Pi.basisFun ℂ (Fin n) j) =
      leviForm u₀ (Ψ w) (Q *ᵥ Pi.single i 1) (Q *ᵥ Pi.single j 1) := by
    have h1 := TauCeti.leviForm_comp_apply (g := Ψ) (b := w) hu
      (hΨ.contDiffAt.of_le (by simp))
      (Pi.basisFun ℂ (Fin n) i) (Pi.basisFun ℂ (Fin n) j)
    rw [Pi.basisFun_apply, Pi.basisFun_apply] at h1 ⊢
    rwa [fderiv_mulVec_quadCoord_apply hΓ w₀ P w,
      fderiv_mulVec_quadCoord_apply hΓ w₀ P w] at h1
  change leviForm (u₀ ∘ Ψ) w (Pi.basisFun ℂ (Fin n) i) (Pi.basisFun ℂ (Fin n) j) =
    (Qᴴ * leviMatrix (Pi.basisFun ℂ (Fin n)) u₀ (Ψ w) * Q) i j
  rw [hcomp]
  have hcol (k : Fin n) :
      Q *ᵥ Pi.single k (1 : ℂ) = ∑ r : Fin n, Q r k • Pi.single r (1 : ℂ) := by
    ext m
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    rw [Finset.sum_eq_single m]
    · simp
    · intro r _ hrm; simp [hrm.symm]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  rw [hcol i, hcol j, map_sum]
  generalize hQ_gen : Q = Q₀
  simp only [LinearMap.sum_apply, map_smulₛₗ, RingHom.id_apply, LinearMap.smul_apply,
    map_sum, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
    leviMatrix_apply, Pi.basisFun_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  ring

private theorem vec_decomp_eReal_eImag (u : Fin n → ℂ) :
    u = ∑ r : Fin n, ((u r).re • eReal r + (u r).im • eImag r) := by
  ext m
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul, eReal_def,
    eImag_def, Pi.single_apply]
  rw [Finset.sum_eq_single m]
  · simp [Complex.re_add_im]
  · intro r _ hrm; simp [hrm.symm]
  · intro hm; exact absurd (Finset.mem_univ m) hm

private theorem clm_real_complex_holo_deriv (L : (Fin n → ℂ) →L[ℝ] ℂ)
    (P : Matrix (Fin n) (Fin n) ℂ) (p : Fin n) :
    L (P *ᵥ eReal p) - Complex.I * L (P *ᵥ eImag p) =
      ∑ r : Fin n, P r p * (L (eReal r) - Complex.I * L (eImag r)) := by
  have h1 : P *ᵥ eReal p = ∑ r : Fin n, ((P r p).re • eReal r + (P r p).im • eImag r) := by
    rw [vec_decomp_eReal_eImag (P *ᵥ eReal p)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mulVec_eReal]
  have h2 : P *ᵥ eImag p = ∑ r : Fin n, ((-(P r p).im) • eReal r + (P r p).re • eImag r) := by
    rw [vec_decomp_eReal_eImag (P *ᵥ eImag p)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mulVec_eImag, Complex.mul_I_re, Complex.mul_I_im]
  rw [h1, h2, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    Complex.real_smul, Complex.real_smul, Complex.real_smul, Complex.real_smul]
  let a : ℝ := (P r p).re
  let b : ℝ := (P r p).im
  have hP : P r p = (a : ℂ) + Complex.I * (b : ℂ) := by
    simpa [a, b, mul_comm] using (Complex.re_add_im (P r p)).symm
  change ((a : ℂ) * L (eReal r) + (b : ℂ) * L (eImag r)) -
      Complex.I * (((-b : ℝ) : ℂ) * L (eReal r) + (a : ℂ) * L (eImag r)) =
    P r p * (L (eReal r) - Complex.I * L (eImag r))
  rw [hP]
  push_cast
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination ((b : ℂ) * L (eImag r)) * hI2

/-- Linear holomorphic pullback `A(w) = Pᴴ G₀(P w) P` preserves Kähler symmetry at `0`, making
`christoffel A k p q` symmetric in `(p, q)`. -/
theorem christoffel_symm_of_kahler_symm {G₀ : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (P : Matrix (Fin n) (Fin n) ℂ)
    (hG_diff : ∀ a b, DifferentiableAt ℝ (fun w ↦ G₀ w a b) 0)
    (hG_symm : ∀ a p q,
      dirDeriv (eReal p) (fun w ↦ G₀ w a q) 0 - Complex.I * dirDeriv (eImag p) (fun w ↦ G₀ w a q) 0
        = dirDeriv (eReal q) (fun w ↦ G₀ w a p) 0 -
            Complex.I * dirDeriv (eImag q) (fun w ↦ G₀ w a p) 0) :
    ∀ k p q, christoffel (fun w ↦ Pᴴ * G₀ (P *ᵥ w) * P) k p q =
      christoffel (fun w ↦ Pᴴ * G₀ (P *ᵥ w) * P) k q p := by
  intro k p q
  let A : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun w ↦ Pᴴ * G₀ (P *ᵥ w) * P
  let L_P : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin P)).restrictScalars ℝ
  have hA_der (v : Fin n → ℂ) (r s : Fin n) :
      dirDeriv v (fun w ↦ A w r s) 0 =
        ∑ a : Fin n, ∑ b : Fin n,
          conj (P a r) * P b s * fderiv ℝ (fun w ↦ G₀ w a b) 0 (P *ᵥ v) := by
    have hfun : (fun w ↦ A w r s) =
        fun w ↦ ∑ a : Fin n, ∑ b : Fin n, conj (P a r) * P b s * G₀ (P *ᵥ w) a b := by
      funext w
      simp only [A, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have hcomp (a b : Fin n) :
        HasFDerivAt (fun w ↦ conj (P a r) * P b s * G₀ (P *ᵥ w) a b)
          ((conj (P a r) * P b s) • ((fderiv ℝ (fun w ↦ G₀ w a b) 0).comp L_P)) 0 := by
      have h0 : L_P 0 = 0 := map_zero L_P
      have hG0 : HasFDerivAt (fun w ↦ G₀ w a b) (fderiv ℝ (fun w ↦ G₀ w a b) 0) (L_P 0) := by
        rw [h0]; exact (hG_diff a b).hasFDerivAt
      exact (hG0.comp 0 L_P.hasFDerivAt).const_mul _
    have hsum : HasFDerivAt (fun w ↦ A w r s)
        (∑ a : Fin n, ∑ b : Fin n,
          (conj (P a r) * P b s) • ((fderiv ℝ (fun w ↦ G₀ w a b) 0).comp L_P)) 0 := by
      rw [hfun]
      simpa only [Finset.sum_fn] using
        HasFDerivAt.sum fun a _ ↦ by
          simpa only [Finset.sum_fn] using HasFDerivAt.sum fun b _ ↦ hcomp a b
    rw [dirDeriv_def, hsum.fderiv]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, L_P,
      LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.coe_restrictScalars',
      Matrix.mulVecLin_apply]
  have hexpand (u v : Fin n) :
      dirDeriv (eReal u) (fun w ↦ A w k v) 0 - Complex.I * dirDeriv (eImag u) (fun w ↦ A w k v) 0 =
        ∑ a : Fin n, ∑ b : Fin n, ∑ r : Fin n,
          conj (P a k) * P b v * P r u *
            (dirDeriv (eReal r) (fun w ↦ G₀ w a b) 0 -
              Complex.I * dirDeriv (eImag r) (fun w ↦ G₀ w a b) 0) := by
    rw [hA_der (eReal u) k v, hA_der (eImag u) k v, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hfactor :
        conj (P a k) * P b v * fderiv ℝ (fun w ↦ G₀ w a b) 0 (P *ᵥ eReal u) -
          Complex.I * (conj (P a k) * P b v * fderiv ℝ (fun w ↦ G₀ w a b) 0 (P *ᵥ eImag u)) =
        conj (P a k) * P b v *
          (fderiv ℝ (fun w ↦ G₀ w a b) 0 (P *ᵥ eReal u) -
            Complex.I * fderiv ℝ (fun w ↦ G₀ w a b) 0 (P *ᵥ eImag u)) := by ring
    rw [hfactor, clm_real_complex_holo_deriv (fderiv ℝ (fun w ↦ G₀ w a b) 0) P u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [dirDeriv_def]; ring
  dsimp only [christoffel]
  congr 1
  rw [hexpand p q, hexpand q p]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hG_symm a r b]
  ring

private theorem contDiffAt_deriv_real {p : ℝ → ℂ} {m : ℕ} {t₀ : ℝ}
    (hp : ContDiffAt ℝ (m + 1) p t₀) : ContDiffAt ℝ m (deriv p) t₀ := by
  have h1 : ContDiffAt ℝ m (fderiv ℝ p) t₀ := hp.fderiv_right (by exact_mod_cast le_rfl)
  have h2 : ContDiffAt ℝ m (fun t : ℝ ↦ fderiv ℝ p t 1) t₀ :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff.contDiffAt.comp t₀ h1
  have heq : (fun t : ℝ ↦ fderiv ℝ p t 1) = deriv p := by
    funext t; exact fderiv_apply_one_eq_deriv
  rwa [heq] at h2

private theorem hasDerivAt_ofReal_complex (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
  simpa using (hasDerivAt_id t).ofReal_comp

private theorem deriv_and_second_deriv_t_mul {p : ℝ → ℂ} (hp : ContDiffAt ℝ 2 p 0) :
    deriv (fun t : ℝ ↦ (t : ℂ) * p t) 0 = p 0 ∧
      deriv (deriv (fun t : ℝ ↦ (t : ℂ) * p t)) 0 = 2 * deriv p 0 := by
  have hd : ∀ᶠ (t : ℝ) in 𝓝 0,
      HasDerivAt (fun s : ℝ ↦ (s : ℂ) * p s) (p t + (t : ℂ) * deriv p t) t := by
    filter_upwards [(hp.eventually (by norm_num))] with t ht
    have hpt : HasDerivAt p (deriv p t) t := (ht.differentiableAt (by norm_num)).hasDerivAt
    simpa [one_mul] using (hasDerivAt_ofReal_complex t).fun_mul hpt
  have h1 : deriv (fun t : ℝ ↦ (t : ℂ) * p t) 0 = p 0 := by
    simpa using hd.self_of_nhds.deriv
  have hev : deriv (fun t : ℝ ↦ (t : ℂ) * p t) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ p t + (t : ℂ) * deriv p t :=
    hd.mono fun _ ht ↦ ht.deriv
  have hp1 : HasDerivAt p (deriv p 0) 0 := (hp.differentiableAt (by norm_num)).hasDerivAt
  have hp2 : DifferentiableAt ℝ (deriv p) 0 :=
    (contDiffAt_deriv_real (m := 1) hp).differentiableAt (by norm_num)
  have hprod : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * deriv p t) (deriv p 0) 0 := by
    simpa using (hasDerivAt_ofReal_complex 0).fun_mul hp2.hasDerivAt
  have h2 : deriv (deriv (fun t : ℝ ↦ (t : ℂ) * p t)) 0 = 2 * deriv p 0 := by
    rw [hev.deriv_eq, (hp1.fun_add hprod).deriv]; ring
  exact ⟨h1, h2⟩

private theorem deriv_and_second_deriv_t_sq_mul {q : ℝ → ℂ} (hq : ContDiffAt ℝ 2 q 0) :
    deriv (fun t : ℝ ↦ (t : ℂ) ^ 2 * q t) 0 = 0 ∧
      deriv (deriv (fun t : ℝ ↦ (t : ℂ) ^ 2 * q t)) 0 = 2 * q 0 := by
  have hd : ∀ᶠ (t : ℝ) in 𝓝 0,
      HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2 * q s)
        (2 * (t : ℂ) * q t + (t : ℂ) ^ 2 * deriv q t) t := by
    filter_upwards [(hq.eventually (by norm_num))] with t ht
    have hqt : HasDerivAt q (deriv q t) t := (ht.differentiableAt (by norm_num)).hasDerivAt
    have hsq : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2) (2 * (t : ℂ)) t := by
      simpa using (hasDerivAt_ofReal_complex t).fun_pow 2
    exact hsq.fun_mul hqt
  have h1 : deriv (fun t : ℝ ↦ (t : ℂ) ^ 2 * q t) 0 = 0 := by
    simpa using hd.self_of_nhds.deriv
  have hev : deriv (fun t : ℝ ↦ (t : ℂ) ^ 2 * q t) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ 2 * (t : ℂ) * q t + (t : ℂ) ^ 2 * deriv q t :=
    hd.mono fun _ ht ↦ ht.deriv
  have hterm1 : HasDerivAt (fun t : ℝ ↦ 2 * (t : ℂ) * q t) (2 * q 0) 0 := by
    simpa using ((hasDerivAt_ofReal_complex 0).const_mul (2 : ℂ)).fun_mul
      (hq.differentiableAt (by norm_num)).hasDerivAt
  have hq2 : DifferentiableAt ℝ (deriv q) 0 :=
    (contDiffAt_deriv_real (m := 1) hq).differentiableAt (by norm_num)
  have hterm2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2 * deriv q t) 0 0 := by
    have hsq : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2) 0 0 := by
      simpa using (hasDerivAt_ofReal_complex 0).fun_pow 2
    simpa using hsq.fun_mul hq2.hasDerivAt
  have h2 : deriv (deriv (fun t : ℝ ↦ (t : ℂ) ^ 2 * q t)) 0 = 2 * q 0 := by
    rw [hev.deriv_eq, (hterm1.fun_add hterm2).deriv, add_zero]
  exact ⟨h1, h2⟩

private theorem deriv_and_second_deriv_comp_quadCurve {h : (Fin n → ℂ) → ℂ}
    (hh : ContDiffAt ℝ 2 h 0) (v c : Fin n → ℂ) :
    deriv (fun t : ℝ ↦ h ((t : ℂ) • v - ((t ^ 2 / 2 : ℝ) : ℂ) • c)) 0 = fderiv ℝ h 0 v ∧
      deriv (deriv (fun t : ℝ ↦ h ((t : ℂ) • v - ((t ^ 2 / 2 : ℝ) : ℂ) • c))) 0 =
        fderiv ℝ (fderiv ℝ h) 0 v v - fderiv ℝ h 0 c := by
  let φ : ℝ → (Fin n → ℂ) := fun t ↦ (t : ℂ) • v - ((t ^ 2 / 2 : ℝ) : ℂ) • c
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ_deriv (t : ℝ) : HasDerivAt φ (v - (t : ℂ) • c) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) • v) v t := by
      have := (Complex.ofRealCLM.hasDerivAt (x := t)).smul_const v
      simpa [Complex.ofRealCLM_apply] using this
    have h2 : HasDerivAt (fun s : ℝ ↦ ((s ^ 2 / 2 : ℝ) : ℂ) • c) ((t : ℂ) • c) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        have := ((hasDerivAt_id' t).fun_pow 2).div_const 2
        convert this using 1; ring
      have hc : HasDerivAt (fun s : ℝ ↦ ((s ^ 2 / 2 : ℝ) : ℂ)) (t : ℂ) t := by
        have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hsq
        simpa [Function.comp_def, Complex.ofRealCLM_apply] using h
      exact hc.smul_const c
    exact h1.fun_sub h2
  have hφ_cont : ContinuousAt φ 0 := (hφ_deriv 0).continuousAt
  have hd : ∀ᶠ (t : ℝ) in 𝓝 0,
      HasDerivAt (fun s : ℝ ↦ h (φ s)) (fderiv ℝ h (φ t) (v - (t : ℂ) • c)) t := by
    have hnhds : ∀ᶠ (t : ℝ) in 𝓝 0, ContDiffAt ℝ 2 h (φ t) :=
      hφ_cont.tendsto (by rw [hφ0]; exact hh.eventually (by norm_num))
    exact hnhds.mono fun t ht ↦
      (ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hφ_deriv t)
  have h1 : deriv (fun t : ℝ ↦ h (φ t)) 0 = fderiv ℝ h 0 v := by
    simpa [hφ0] using hd.self_of_nhds.deriv
  have hev : deriv (fun t : ℝ ↦ h (φ t)) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ fderiv ℝ h (φ t) (v - (t : ℂ) • c) :=
    hd.mono fun _ ht ↦ ht.deriv
  have hdf : HasDerivAt (fun t : ℝ ↦ fderiv ℝ h (φ t)) (fderiv ℝ (fderiv ℝ h) 0 v) 0 := by
    have hd2 : DifferentiableAt ℝ (fderiv ℝ h) (φ 0) := by
      rw [hφ0]
      exact (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h0 := hd2.hasFDerivAt.comp_hasDerivAt 0 (hφ_deriv 0)
    rw [hφ0] at h0
    simpa only [Function.comp_def, Complex.ofReal_zero, zero_smul, sub_zero] using h0
  have hvel : HasDerivAt (fun t : ℝ ↦ v - (t : ℂ) • c) (-c) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) • c) c 0 := by
      have := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).smul_const c
      simpa [Complex.ofRealCLM_apply] using this
    have h2 := (hasDerivAt_const (0 : ℝ) v).fun_sub h1
    simpa using h2
  have hclm := hdf.clm_apply hvel
  have h2 : deriv (deriv (fun t : ℝ ↦ h (φ t))) 0 =
      fderiv ℝ (fderiv ℝ h) 0 v v - fderiv ℝ h 0 c := by
    rw [hev.deriv_eq, hclm.deriv, hφ0]
    simp only [Complex.ofReal_zero, zero_smul, sub_zero, map_neg]
    ring
  exact ⟨h1, h2⟩

/-- **Normal-coordinate vanishing of first derivatives and exact curvature formula**:
for `A` normalized at `0` (`A 0 = 1`), Hermitian near `0`, and `C²` at `0`, with
`Γ = christoffel A`, the quadratic pullback
`Gn(w) = (quadJac Γ w)ᴴ * A (quadCoord Γ w) * quadJac Γ w` satisfies:
1. `Gn 0 = 1`;
2. `dirDeriv v (Gn · k q) 0 = 0` for all `k, q, v`;
3. `dirLap i (fun w ↦ (Gn w a a).re) 0 = dirLap i (fun w ↦ (A w a a).re) 0 - 4 ∑_r ‖Γ r i a‖²`. -/
theorem quadNormal_deriv_and_laplacian {A : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hA_cd : ∀ i j, ContDiffAt ℝ 2 (fun w ↦ A w i j) 0)
    (hA_herm : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), (A w).IsHermitian)
    (hA0 : A 0 = 1) :
    let Γ := christoffel A
    let Gn : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ :=
      fun w ↦ (quadJac Γ w)ᴴ * A (quadCoord Γ w) * quadJac Γ w
    Gn 0 = 1 ∧
      (∀ k q v, dirDeriv v (fun w ↦ Gn w k q) 0 = 0) ∧
      (∀ i a, dirLap i (fun w ↦ (Gn w a a).re) 0 =
        dirLap i (fun w ↦ (A w a a).re) 0 - 4 * ∑ r : Fin n, ‖Γ r i a‖ ^ 2) := by
  intro Γ Gn
  have hG0 : Gn 0 = 1 := by simp [Gn, hA0]
  have hG_cd (k q : Fin n) : ContDiffAt ℝ 2 (fun w ↦ Gn w k q) 0 := by
    have hmul : (fun w ↦ Gn w k q) = fun w ↦
        ∑ r : Fin n, ∑ s : Fin n,
          conj (quadJac Γ w r k) * A (quadCoord Γ w) r s * quadJac Γ w s q := by
      funext w
      simp only [Gn, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hmul]
    refine ContDiffAt.sum fun r _ ↦ ContDiffAt.sum fun s _ ↦ ?_
    have h1 : ContDiffAt ℝ 2 (fun w ↦ conj (quadJac Γ w r k)) 0 :=
      (Complex.conjCLE.contDiff.contDiffAt.comp _
        ((contDiff_quadJac_entry Γ r k).of_le (by simp) |>.contDiffAt))
    have h2 : ContDiffAt ℝ 2 (fun w ↦ A (quadCoord Γ w) r s) 0 := by
      have hA0' : ContDiffAt ℝ 2 (fun w ↦ A w r s) (quadCoord Γ 0) := by
        simpa using hA_cd r s
      exact hA0'.comp 0 (((contDiff_quadCoord Γ).restrict_scalars ℝ).of_le (by simp) |>.contDiffAt)
    have h3 : ContDiffAt ℝ 2 (fun w ↦ quadJac Γ w s q) 0 :=
      ((contDiff_quadJac_entry Γ s q).of_le (by simp)).contDiffAt
    exact (h1.mul h2).mul h3
  -- Matrix `B v` and vector `c v` for line `t ↦ t • v`
  let B (v : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun r s ↦ ∑ p : Fin n, Γ r p s * v p
  let c (v : Fin n → ℂ) : Fin n → ℂ :=
    fun r ↦ ∑ p : Fin n, ∑ q : Fin n, Γ r p q * v p * v q
  have hDA_herm (k q : Fin n) (v : Fin n → ℂ) :
      dirDeriv v (fun w ↦ A w q k) 0 = conj (dirDeriv v (fun w ↦ A w k q) 0) := by
    have hev : (fun w ↦ A w q k) =ᶠ[𝓝 (0 : Fin n → ℂ)] fun w ↦ conj (A w k q) :=
      hA_herm.mono fun w hw ↦ by
        have h := congrFun (congrFun hw.eq q) k
        simpa [Matrix.conjTranspose_apply] using h.symm
    rw [dirDeriv_congr_of_eventuallyEq hev v,
      dirDeriv_conj ((hA_cd k q).differentiableAt (by norm_num)) v]
  have hDA_eq_B (k q : Fin n) (v : Fin n → ℂ) :
      dirDeriv v (fun w ↦ A w k q) 0 = (B v)ᴴ k q + B v k q := by
    have heReal (p : Fin n) :
        dirDeriv (eReal p) (fun w ↦ A w k q) 0 = (B (eReal p))ᴴ k q + B (eReal p) k q := by
      have hB1 : B (eReal p) k q = Γ k p q := by
        simp [B, eReal_def, Pi.single_apply]
      have hB2 : (B (eReal p))ᴴ k q = conj (Γ q p k) := by
        simp [B, eReal_def, Matrix.conjTranspose_apply, Pi.single_apply]
      rw [hB1, hB2]
      dsimp only [Γ, christoffel]
      rw [map_mul, map_sub, map_mul, Complex.conj_I,
        hDA_herm k q (eReal p), hDA_herm k q (eImag p)]
      have hhalf : conj ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by rw [map_inv₀, map_ofNat]
      rw [hhalf, Complex.conj_conj, Complex.conj_conj]
      ring
    have heImag (p : Fin n) :
        dirDeriv (eImag p) (fun w ↦ A w k q) 0 = (B (eImag p))ᴴ k q + B (eImag p) k q := by
      have hB1 : B (eImag p) k q = Complex.I * Γ k p q := by
        simp [B, eImag_def, Pi.single_apply, mul_comm]
      have hB2 : (B (eImag p))ᴴ k q = -(Complex.I * conj (Γ q p k)) := by
        simp [B, eImag_def, Matrix.conjTranspose_apply, Pi.single_apply]; ring
      rw [hB1, hB2]
      dsimp only [Γ, christoffel]
      rw [map_mul, map_sub, map_mul, Complex.conj_I,
        hDA_herm k q (eReal p), hDA_herm k q (eImag p)]
      have hhalf : conj ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by rw [map_inv₀, map_ofNat]
      rw [hhalf, Complex.conj_conj, Complex.conj_conj]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (dirDeriv (eImag p) (fun w ↦ A w k q) 0) * hI2
    rw [vec_decomp_eReal_eImag v]
    have hL : dirDeriv (∑ r : Fin n, ((v r).re • eReal r + (v r).im • eImag r))
        (fun w ↦ A w k q) 0 =
        ∑ r : Fin n, (((v r).re : ℂ) * dirDeriv (eReal r) (fun w ↦ A w k q) 0 +
          ((v r).im : ℂ) * dirDeriv (eImag r) (fun w ↦ A w k q) 0) := by
      simp only [dirDeriv_def, map_sum, map_add, map_smul, Complex.real_smul]
    rw [hL]
    simp_rw [heReal, heImag]
    have hB_lin (r s : Fin n) :
        B (∑ p : Fin n, ((v p).re • eReal p + (v p).im • eImag p)) r s =
          ∑ p : Fin n, (((v p).re : ℂ) * B (eReal p) r s +
            ((v p).im : ℂ) * B (eImag p) r s) := by
      simp only [B, Matrix.of_apply, eReal_def, eImag_def, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul, Pi.single_apply]
      rw [Finset.sum_eq_single p]
      · simp only [↓reduceIte, mul_one]
        ring
      · intro m _ hmp; simp [hmp.symm]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    rw [Matrix.conjTranspose_apply, RCLike.star_def, hB_lin q k, hB_lin k q, map_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [map_add, map_mul, Complex.conj_ofReal, Matrix.conjTranspose_apply, RCLike.star_def]
    ring
  -- Line expansion of `Gn (t • v)`
  have hline_eq (v : Fin n → ℂ) (t : ℝ) :
      Gn ((t : ℝ) • v) =
        let φt : Fin n → ℂ := (t : ℂ) • v - ((t ^ 2 / 2 : ℝ) : ℂ) • c v
        A φt - (t : ℂ) • ((B v)ᴴ * A φt + A φt * B v) +
          ((t : ℂ) ^ 2) • ((B v)ᴴ * A φt * B v) := by
    have hq_line : quadCoord Γ ((t : ℝ) • v) = (t : ℂ) • v - ((t ^ 2 / 2 : ℝ) : ℂ) • c v := by
      ext r
      simp only [quadCoord, Pi.sub_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul, c,
        Finset.mul_sum]
      congr 1
      push_cast
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    have hj_line : quadJac Γ ((t : ℝ) • v) = 1 - (t : ℂ) • B v := by
      ext r s
      simp only [quadJac_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, B,
        Matrix.of_apply, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    have hjh_line : (quadJac Γ ((t : ℝ) • v))ᴴ = 1 - (t : ℂ) • (B v)ᴴ := by
      rw [hj_line, conjTranspose_sub, conjTranspose_one, conjTranspose_smul]
      simp
    dsimp only [Gn]
    rw [hq_line, hjh_line, hj_line]
    let M0 := A ((t : ℂ) • v - ((t ^ 2 / 2 : ℝ) : ℂ) • c v)
    change (1 - (t : ℂ) • (B v)ᴴ) * M0 * (1 - (t : ℂ) • B v) =
      M0 - (t : ℂ) • ((B v)ᴴ * M0 + M0 * B v) + (t : ℂ) ^ 2 • ((B v)ᴴ * M0 * B v)
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_add, sq]
    ext r s
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  -- Compute 1st and 2nd derivatives along `t ↦ t • v`
  have hline_derivs (v : Fin n → ℂ) (k q : Fin n) :
      dirDeriv v (fun w ↦ Gn w k q) 0 = 0 ∧
        fderiv ℝ (fderiv ℝ (fun w ↦ Gn w k q)) 0 v v =
          fderiv ℝ (fderiv ℝ (fun w ↦ A w k q)) 0 v v - dirDeriv (c v) (fun w ↦ A w k q) 0 -
            2 * (((B v)ᴴ * (B v)ᴴ + B v * B v + (B v)ᴴ * B v) k q) := by
    let φ : ℝ → (Fin n → ℂ) := fun t ↦ (t : ℂ) • v - ((t ^ 2 / 2 : ℝ) : ℂ) • c v
    have hφ_cd : ContDiff ℝ ∞ φ := by
      refine ContDiff.sub ?_ ?_
      · exact (Complex.ofRealCLM.contDiff).smul contDiff_const
      · exact (Complex.ofRealCLM.contDiff.comp ((contDiff_id.pow 2).div_const 2)).smul
          contDiff_const
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hAφ_cd (r s : Fin n) : ContDiffAt ℝ 2 (fun t : ℝ ↦ A (φ t) r s) 0 := by
      have h0 : ContDiffAt ℝ 2 (fun w ↦ A w r s) (φ 0) := by simpa [hφ0] using hA_cd r s
      exact h0.comp 0 ((hφ_cd.of_le (by simp)).contDiffAt)
    let g : ℝ → ℂ := fun t ↦ A (φ t) k q
    let p : ℝ → ℂ := fun t ↦ ((B v)ᴴ * A (φ t) + A (φ t) * B v) k q
    let qf : ℝ → ℂ := fun t ↦ ((B v)ᴴ * A (φ t) * B v) k q
    have hg_cd : ContDiffAt ℝ 2 g 0 := hAφ_cd k q
    have hp_cd : ContDiffAt ℝ 2 p 0 := by
      have h1 : p = fun t ↦ ∑ r : Fin n, (B v)ᴴ k r * A (φ t) r q +
          ∑ r : Fin n, A (φ t) k r * B v r q := by
        funext t; simp [p, Matrix.mul_apply]
      rw [h1]
      exact (ContDiffAt.sum fun r _ ↦ contDiffAt_const.mul (hAφ_cd r q)).add
        (ContDiffAt.sum fun r _ ↦ (hAφ_cd k r).mul contDiffAt_const)
    have hq_cd : ContDiffAt ℝ 2 qf 0 := by
      have h1 : qf = fun t ↦ ∑ r : Fin n, ∑ s : Fin n,
          (B v)ᴴ k r * A (φ t) r s * B v s q := by
        funext t
        simp only [qf, Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [h1]
      exact ContDiffAt.sum fun r _ ↦ ContDiffAt.sum fun s _ ↦
        (contDiffAt_const.mul (hAφ_cd r s)).mul contDiffAt_const
    have hdecomp : (fun t : ℝ ↦ Gn ((t : ℝ) • v) k q) =
        fun t ↦ g t - (t : ℂ) * p t + (t : ℂ) ^ 2 * qf t := by
      funext t
      have h := congrFun (congrFun (hline_eq v t) k) q
      rw [h]
      simp only [g, p, qf, φ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hg_der := deriv_and_second_deriv_comp_quadCurve (hA_cd k q) v (c v)
    have hp_der := deriv_and_second_deriv_t_mul hp_cd
    have hq_der := deriv_and_second_deriv_t_sq_mul hq_cd
    have ht1_cd : ContDiffAt ℝ 2 (fun t : ℝ ↦ (t : ℂ) * p t) 0 :=
      Complex.ofRealCLM.contDiff.contDiffAt.mul hp_cd
    have ht2_cd : ContDiffAt ℝ 2 (fun t : ℝ ↦ (t : ℂ) ^ 2 * qf t) 0 :=
      (Complex.ofRealCLM.contDiff.pow 2).contDiffAt.mul hq_cd
    have hder1 : deriv (fun t : ℝ ↦ Gn ((t : ℝ) • v) k q) 0 =
        deriv g 0 - deriv (fun t : ℝ ↦ (t : ℂ) * p t) 0 +
          deriv (fun t : ℝ ↦ (t : ℂ) ^ 2 * qf t) 0 := by
      rw [hdecomp]
      have hsub := (hg_cd.differentiableAt (by norm_num)).hasDerivAt.fun_sub
        (ht1_cd.differentiableAt (by norm_num)).hasDerivAt
      exact (hsub.fun_add (ht2_cd.differentiableAt (by norm_num)).hasDerivAt).deriv
    have hder2 : deriv (deriv (fun t : ℝ ↦ Gn ((t : ℝ) • v) k q)) 0 =
        deriv (deriv g) 0 - deriv (deriv (fun t : ℝ ↦ (t : ℂ) * p t)) 0 +
          deriv (deriv (fun t : ℝ ↦ (t : ℂ) ^ 2 * qf t)) 0 := by
      have hev : deriv (fun t : ℝ ↦ Gn ((t : ℝ) • v) k q) =ᶠ[𝓝 (0 : ℝ)]
          fun t ↦ deriv g t - deriv (fun s : ℝ ↦ (s : ℂ) * p s) t +
            deriv (fun s : ℝ ↦ (s : ℂ) ^ 2 * qf s) t := by
        rw [hdecomp]
        filter_upwards [hg_cd.eventually (by norm_num), ht1_cd.eventually (by norm_num),
          ht2_cd.eventually (by norm_num)] with t hgt h1t h2t
        exact (((hgt.differentiableAt (by norm_num)).hasDerivAt.fun_sub
          (h1t.differentiableAt (by norm_num)).hasDerivAt).fun_add
          (h2t.differentiableAt (by norm_num)).hasDerivAt).deriv
      rw [hev.deriv_eq]
      have hd1 : DifferentiableAt ℝ (deriv g) 0 :=
        (contDiffAt_deriv_real (m := 1) hg_cd).differentiableAt (by norm_num)
      have hd2 : DifferentiableAt ℝ (deriv (fun s : ℝ ↦ (s : ℂ) * p s)) 0 :=
        (contDiffAt_deriv_real (m := 1) ht1_cd).differentiableAt (by norm_num)
      have hd3 : DifferentiableAt ℝ (deriv (fun s : ℝ ↦ (s : ℂ) ^ 2 * qf s)) 0 :=
        (contDiffAt_deriv_real (m := 1) ht2_cd).differentiableAt (by norm_num)
      exact ((hd1.hasDerivAt.fun_sub hd2.hasDerivAt).fun_add hd3.hasDerivAt).deriv
    have hp0 : p 0 = (B v)ᴴ k q + B v k q := by
      simp [p, hφ0, hA0]
    have hq0 : qf 0 = ((B v)ᴴ * B v) k q := by
      simp [qf, hφ0, hA0]
    have hp_d0 : deriv p 0 =
        ((B v)ᴴ * (B v)ᴴ + (2 : ℂ) • ((B v)ᴴ * B v) + B v * B v) k q := by
      have h1 : p = fun t ↦ ∑ r : Fin n, (B v)ᴴ k r * A (φ t) r q +
          ∑ r : Fin n, A (φ t) k r * B v r q := by
        funext t; simp [p, Matrix.mul_apply]
      have hd_r (r s : Fin n) : deriv (fun t : ℝ ↦ A (φ t) r s) 0 = (B v)ᴴ r s + B v r s := by
        rw [(deriv_and_second_deriv_comp_quadCurve (hA_cd r s) v (c v)).1]
        simpa [dirDeriv_def] using hDA_eq_B r s v
      have hsum1 : HasDerivAt (fun t : ℝ ↦ ∑ r : Fin n, (B v)ᴴ k r * A (φ t) r q)
          (∑ r : Fin n, (B v)ᴴ k r * ((B v)ᴴ r q + B v r q)) 0 := by
        simpa only [Finset.sum_fn] using HasDerivAt.sum fun r _ ↦ by
          have h := ((hAφ_cd r q).differentiableAt (by norm_num)).hasDerivAt.const_mul ((B v)ᴴ k r)
          rwa [hd_r r q] at h
      have hsum2 : HasDerivAt (fun t : ℝ ↦ ∑ r : Fin n, A (φ t) k r * B v r q)
          (∑ r : Fin n, ((B v)ᴴ k r + B v k r) * B v r q) 0 := by
        simpa only [Finset.sum_fn] using HasDerivAt.sum fun r _ ↦ by
          have h := ((hAφ_cd k r).differentiableAt (by norm_num)).hasDerivAt.mul_const (B v r q)
          rwa [hd_r k r] at h
      rw [h1, (hsum1.fun_add hsum2).deriv]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, mul_add,
        add_mul, Finset.sum_add_distrib]
      ring
    have hfirst : dirDeriv v (fun w ↦ Gn w k q) 0 = 0 := by
      have hline1 : dirDeriv v (fun w ↦ Gn w k q) 0 =
          deriv (fun t : ℝ ↦ Gn ((t : ℝ) • v) k q) 0 := by
        simpa using dirDeriv_eq_deriv_line ((hG_cd k q).differentiableAt (by norm_num)) v
      rw [hline1, hder1, hg_der.1, hp_der.1, hq_der.1, hp0]
      have hB := hDA_eq_B k q v
      rw [dirDeriv_def] at hB
      rw [hB]; ring
    have hsecond : fderiv ℝ (fderiv ℝ (fun w ↦ Gn w k q)) 0 v v =
        fderiv ℝ (fderiv ℝ (fun w ↦ A w k q)) 0 v v - dirDeriv (c v) (fun w ↦ A w k q) 0 -
          2 * (((B v)ᴴ * (B v)ᴴ + B v * B v + (B v)ᴴ * B v) k q) := by
      have hline2 : fderiv ℝ (fderiv ℝ (fun w ↦ Gn w k q)) 0 v v =
          deriv (deriv (fun t : ℝ ↦ Gn ((t : ℝ) • v) k q)) 0 := by
        simpa using fderiv_fderiv_eq_deriv_deriv_line (hG_cd k q) v
      rw [hline2, hder2, hg_der.2, hp_der.2, hq_der.2, hp_d0, hq0]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, dirDeriv_def]
      ring
    exact ⟨hfirst, hsecond⟩
  refine ⟨hG0, fun k q v ↦ (hline_derivs v k q).1, fun i a ↦ ?_⟩
  have hre_lap {f : (Fin n → ℂ) → ℂ} (hf : ContDiffAt ℝ 2 f 0) :
      dirLap i (fun w ↦ (f w).re) 0 = (dirLap i f 0).re := by
    have hre_cd : ContDiffAt ℝ 2 (fun w ↦ (f w).re) 0 :=
      Complex.reCLM.contDiff.contDiffAt.comp 0 hf
    rw [dirLap_eq_dirDeriv hre_cd, dirLap_eq_dirDeriv hf, Complex.add_re]
    have hstep (v : Fin n → ℂ) :
        dirDeriv v (dirDeriv v (fun w ↦ (f w).re)) 0 = (dirDeriv v (dirDeriv v f) 0).re := by
      have hev : dirDeriv v (fun w ↦ (f w).re) =ᶠ[𝓝 (0 : Fin n → ℂ)]
          fun w ↦ (dirDeriv v f w).re :=
        (hf.eventually (by norm_num)).mono fun w hw ↦
          dirDeriv_re (hw.differentiableAt (by norm_num)) v
      rw [dirDeriv_congr_of_eventuallyEq hev v,
        dirDeriv_re ((contDiffAt_dirDeriv (m := 1) hf v).differentiableAt (by norm_num)) v]
    rw [hstep (eReal i), hstep (eImag i)]
  rw [hre_lap (hG_cd a a), hre_lap (hA_cd a a)]
  have hsum_c : c (eReal i) + c (eImag i) = 0 := by
    ext r
    simp only [c, Pi.add_apply, Pi.zero_apply, eReal_def, eImag_def, Pi.single_apply, mul_ite,
      ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (Γ r i i) * hI2
  have hB_im : B (eImag i) = Complex.I • B (eReal i) := by
    ext r s
    simp only [B, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, eReal_def, eImag_def,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hBh_im : (B (eImag i))ᴴ = (-Complex.I) • (B (eReal i))ᴴ := by
    rw [hB_im, conjTranspose_smul]; simp
  have hB_cancel :
      (B (eReal i))ᴴ * (B (eReal i))ᴴ + B (eReal i) * B (eReal i) + (B (eReal i))ᴴ * B (eReal i) +
      ((B (eImag i))ᴴ * (B (eImag i))ᴴ + B (eImag i) * B (eImag i) +
        (B (eImag i))ᴴ * B (eImag i)) =
      (2 : ℂ) • ((B (eReal i))ᴴ * B (eReal i)) := by
    rw [hBh_im, hB_im]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have h1 : (-Complex.I) * (-Complex.I) = -1 := by simp [Complex.I_mul_I]
    have h2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have h3 : Complex.I * (-Complex.I) = 1 := by simp [Complex.I_mul_I]
    rw [h1, h2, h3, neg_one_smul, one_smul]
    ext r s; simp; ring
  have hG_lap : dirLap i (fun w ↦ Gn w a a) 0 =
      dirLap i (fun w ↦ A w a a) 0 - 4 * ((B (eReal i))ᴴ * B (eReal i)) a a := by
    rw [dirLap_def, dirLap_def]
    rw [(hline_derivs (eReal i) a a).2, (hline_derivs (eImag i) a a).2]
    have hc_zero : dirDeriv (c (eReal i)) (fun w ↦ A w a a) 0 +
        dirDeriv (c (eImag i)) (fun w ↦ A w a a) 0 = 0 := by
      rw [dirDeriv_def, dirDeriv_def]
      rw [← map_add, hsum_c, map_zero]
    have hmat := congrFun (congrFun hB_cancel a) a
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hmat ⊢
    linear_combination -hc_zero - 2 * hmat
  rw [hG_lap, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero]
  congr 2
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hBr : B (eReal i) r a = Γ r i a := by simp [B, eReal_def, Pi.single_apply]
  rw [hBr, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Polynomial curvature bound in quadratic normal coordinates from uniform lower ellipticity
`lamG` and `C¹`/`C²` operator-norm bounds `B₁, B₂` on `G₀` at `0`. -/
theorem quadNormal_curvature_bound {G₀ : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {P : Matrix (Fin n) (Fin n) ℂ} {lamG B₁ B₂ : ℝ}
    (hlamG : 0 < lamG) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hG_cd : ∀ i j, ContDiffAt ℝ 2 (fun w ↦ G₀ w i j) 0)
    (hG_herm : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), (G₀ w).IsHermitian)
    (hG_lo : ∀ v : Fin n → ℂ, lamG * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (G₀ 0 *ᵥ v)).re)
    (hPG : Pᴴ * G₀ 0 * P = 1)
    (hG_d1 : ∀ c d, ‖fderiv ℝ (fun w ↦ G₀ w c d) 0‖ ≤ B₁)
    (hG_d2 : ∀ c d, ‖fderiv ℝ (fderiv ℝ (fun w ↦ G₀ w c d)) 0‖ ≤ B₂) :
    let A : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun w ↦ Pᴴ * G₀ (P *ᵥ w) * P
    let Γ := christoffel A
    let Gn : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ :=
      fun w ↦ (quadJac Γ w)ᴴ * A (quadCoord Γ w) * quadJac Γ w
    let C_P : ℝ := (Real.sqrt lamG)⁻¹
    (∀ r j, ‖P r j‖ ≤ C_P) ∧
      (∀ j, ‖P *ᵥ eReal j‖ ≤ C_P ∧ ‖P *ᵥ eImag j‖ ≤ C_P) ∧
      (∀ i a, |dirLap i (fun w ↦ (Gn w a a).re) 0| ≤
        2 * (n : ℝ) ^ 2 * C_P ^ 4 * B₂ +
          4 * (n : ℝ) * ((n : ℝ) ^ 2 * C_P ^ 3 * B₁) ^ 2) := by
  intro A Γ Gn C_P
  have hCP_nn : 0 ≤ C_P := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hP_entry (r j : Fin n) : ‖P r j‖ ≤ C_P := by
    let v : Fin n → ℂ := P *ᵥ eReal j
    have hv_apply (k : Fin n) : v k = P k j := mulVec_eReal P j k
    have h1 : lamG * (star v ⬝ᵥ v).re ≤ 1 := by
      have hle := hG_lo v
      have hquad : star v ⬝ᵥ (G₀ 0 *ᵥ v) = star (eReal j) ⬝ᵥ ((Pᴴ * G₀ 0 * P) *ᵥ eReal j) := by
        dsimp only [v]
        calc star (P *ᵥ eReal j) ⬝ᵥ (G₀ 0 *ᵥ (P *ᵥ eReal j))
            = (star (eReal j) ᵥ* Pᴴ) ⬝ᵥ (G₀ 0 *ᵥ (P *ᵥ eReal j)) := by rw [Matrix.star_mulVec]
          _ = star (eReal j) ⬝ᵥ (Pᴴ *ᵥ (G₀ 0 *ᵥ (P *ᵥ eReal j))) :=
              (Matrix.dotProduct_mulVec _ _ _).symm
          _ = star (eReal j) ⬝ᵥ ((Pᴴ * G₀ 0 * P) *ᵥ eReal j) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hquad, hPG, Matrix.one_mulVec] at hle
      have hre1 : (star (eReal j) ⬝ᵥ eReal j).re = 1 := dotProduct_star_eReal_self_re j
      rwa [hre1] at hle
    have hsum : (star v ⬝ᵥ v).re = ∑ k : Fin n, ‖P k j‖ ^ 2 := by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def, hv_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hsq : ‖P r j‖ ^ 2 ≤ lamG⁻¹ := by
      have hle_sum : ‖P r j‖ ^ 2 ≤ ∑ k : Fin n, ‖P k j‖ ^ 2 :=
        Finset.single_le_sum (f := fun k ↦ ‖P k j‖ ^ 2) (fun k _ ↦ sq_nonneg _) (Finset.mem_univ r)
      have hprod : lamG * ‖P r j‖ ^ 2 ≤ 1 := by
        rw [hsum] at h1
        exact (mul_le_mul_of_nonneg_left hle_sum hlamG.le).trans h1
      rw [← mul_one lamG⁻¹, le_inv_mul_iff₀ hlamG]
      exact hprod
    have hCP_sq : C_P ^ 2 = lamG⁻¹ := by
      dsimp only [C_P]
      rw [inv_pow, Real.sq_sqrt hlamG.le]
    nlinarith [sq_nonneg (‖P r j‖ - C_P), norm_nonneg (P r j)]
  have hPv_norm (j : Fin n) : ‖P *ᵥ eReal j‖ ≤ C_P ∧ ‖P *ᵥ eImag j‖ ≤ C_P := by
    constructor
    · refine (pi_norm_le_iff_of_nonneg hCP_nn).mpr fun r ↦ ?_
      have hv : (P *ᵥ eReal j) r = P r j := mulVec_eReal P j r
      rw [hv]; exact hP_entry r j
    · refine (pi_norm_le_iff_of_nonneg hCP_nn).mpr fun r ↦ ?_
      have hv : (P *ᵥ eImag j) r = P r j * Complex.I := mulVec_eImag P j r
      rw [hv, norm_mul, Complex.norm_I, mul_one]; exact hP_entry r j
  let L_P : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin P)).restrictScalars ℝ
  have hA_cd (r s : Fin n) : ContDiffAt ℝ 2 (fun w ↦ A w r s) 0 := by
    have hfun : (fun w ↦ A w r s) =
        fun w ↦ ∑ c : Fin n, ∑ d : Fin n, conj (P c r) * P d s * G₀ (L_P w) c d := by
      funext w
      simp only [A, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Finset.sum_mul,
        L_P, LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.coe_restrictScalars',
        Matrix.mulVecLin_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
    rw [hfun]
    refine ContDiffAt.sum fun c _ ↦ ContDiffAt.sum fun d _ ↦ contDiffAt_const.mul ?_
    have h0 : ContDiffAt ℝ 2 (fun w ↦ G₀ w c d) (L_P 0) := by simpa using hG_cd c d
    exact h0.comp 0 L_P.contDiff.contDiffAt
  have hA_herm : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), (A w).IsHermitian := by
    have hG_herm' : ∀ᶠ w in 𝓝 (L_P 0), (G₀ w).IsHermitian := by rwa [map_zero]
    have hnhds : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), (G₀ (L_P w)).IsHermitian :=
      L_P.continuous.continuousAt.tendsto hG_herm'
    exact hnhds.mono fun w hw ↦ by
      have hw' : (G₀ (P *ᵥ w)).IsHermitian := hw
      unfold Matrix.IsHermitian
      simp only [A, conjTranspose_mul, conjTranspose_conjTranspose, hw'.eq, Matrix.mul_assoc]
  have hA0 : A 0 = 1 := by simp [A, hPG]
  have hnorm := quadNormal_deriv_and_laplacian hA_cd hA_herm hA0
  refine ⟨hP_entry, hPv_norm, fun i a ↦ ?_⟩
  rw [hnorm.2.2 i a]
  -- Bound `‖Γ r i a‖`
  have hΓ_le (r : Fin n) : ‖Γ r i a‖ ≤ (n : ℝ) ^ 2 * C_P ^ 3 * B₁ := by
    have hDA_le (v : Fin n → ℂ) (hv : ‖P *ᵥ v‖ ≤ C_P) :
        ‖dirDeriv v (fun w ↦ A w r a) 0‖ ≤ (n : ℝ) ^ 2 * C_P ^ 3 * B₁ := by
      have hfun : (fun w ↦ A w r a) =
          fun w ↦ ∑ c : Fin n, ∑ d : Fin n, conj (P c r) * P d a * G₀ (L_P w) c d := by
        funext w
        simp only [A, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Finset.sum_mul,
          L_P, LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.coe_restrictScalars',
          Matrix.mulVecLin_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
      have hder : dirDeriv v (fun w ↦ A w r a) 0 =
          ∑ c : Fin n, ∑ d : Fin n,
            conj (P c r) * P d a * fderiv ℝ (fun w ↦ G₀ w c d) 0 (P *ᵥ v) := by
        have hcomp (c d : Fin n) :
            HasFDerivAt (fun w ↦ conj (P c r) * P d a * G₀ (L_P w) c d)
              ((conj (P c r) * P d a) • ((fderiv ℝ (fun w ↦ G₀ w c d) 0).comp L_P)) 0 := by
          have h0 : HasFDerivAt (fun w ↦ G₀ w c d) (fderiv ℝ (fun w ↦ G₀ w c d) 0) (L_P 0) := by
            simpa using ((hG_cd c d).differentiableAt (by norm_num)).hasFDerivAt
          exact (h0.comp 0 L_P.hasFDerivAt).const_mul _
        have hsum : HasFDerivAt (fun w ↦ A w r a)
            (∑ c : Fin n, ∑ d : Fin n,
              (conj (P c r) * P d a) • ((fderiv ℝ (fun w ↦ G₀ w c d) 0).comp L_P)) 0 := by
          rw [hfun]
          simpa only [Finset.sum_fn] using
            HasFDerivAt.sum fun c _ ↦ by
              simpa only [Finset.sum_fn] using HasFDerivAt.sum fun d _ ↦ hcomp c d
        rw [dirDeriv_def, hsum.fderiv]
        simp only [sum_apply, smul_apply,
          ContinuousLinearMap.comp_apply, smul_eq_mul, L_P, LinearMap.coe_toContinuousLinearMap',
          ContinuousLinearMap.coe_restrictScalars', Matrix.mulVecLin_apply]
      rw [hder]
      calc ‖∑ c : Fin n, ∑ d : Fin n,
              conj (P c r) * P d a * fderiv ℝ (fun w ↦ G₀ w c d) 0 (P *ᵥ v)‖
          ≤ ∑ c : Fin n, ∑ d : Fin n,
              ‖conj (P c r) * P d a * fderiv ℝ (fun w ↦ G₀ w c d) 0 (P *ᵥ v)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ norm_sum_le _ _)
        _ ≤ ∑ _c : Fin n, ∑ _d : Fin n, (C_P * C_P * (B₁ * C_P)) := by
            refine Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun d _ ↦ ?_
            rw [norm_mul, norm_mul, Complex.norm_conj]
            have hfd : ‖fderiv ℝ (fun w ↦ G₀ w c d) 0 (P *ᵥ v)‖ ≤ B₁ * C_P :=
              (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul (hG_d1 c d) hv (norm_nonneg _) hB₁)
            exact mul_le_mul (mul_le_mul (hP_entry c r) (hP_entry d a) (norm_nonneg _) hCP_nn)
              hfd (norm_nonneg _) (mul_nonneg hCP_nn hCP_nn)
        _ = (n : ℝ) ^ 2 * C_P ^ 3 * B₁ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    dsimp only [Γ, christoffel]
    rw [norm_mul, norm_inv, Complex.norm_ofNat]
    have htri := norm_sub_le (dirDeriv (eReal i) (fun w ↦ A w r a) 0)
      (Complex.I * dirDeriv (eImag i) (fun w ↦ A w r a) 0)
    rw [norm_mul, Complex.norm_I, one_mul] at htri
    have h1 := hDA_le (eReal i) (hPv_norm i).1
    have h2 := hDA_le (eImag i) (hPv_norm i).2
    linarith
  -- Bound `|dirLap i (fun w ↦ (A w a a).re) 0|`
  have hA_lap_le : |dirLap i (fun w ↦ (A w a a).re) 0| ≤ 2 * (n : ℝ) ^ 2 * C_P ^ 4 * B₂ := by
    have hre_lap : dirLap i (fun w ↦ (A w a a).re) 0 = (dirLap i (fun w ↦ A w a a) 0).re := by
      have hre_cd : ContDiffAt ℝ 2 (fun w ↦ (A w a a).re) 0 :=
        Complex.reCLM.contDiff.contDiffAt.comp 0 (hA_cd a a)
      rw [dirLap_eq_dirDeriv hre_cd, dirLap_eq_dirDeriv (hA_cd a a), Complex.add_re]
      have hstep (v : Fin n → ℂ) :
          dirDeriv v (dirDeriv v (fun w ↦ (A w a a).re)) 0 =
            (dirDeriv v (dirDeriv v (fun w ↦ A w a a)) 0).re := by
        have hev : dirDeriv v (fun w ↦ (A w a a).re) =ᶠ[𝓝 (0 : Fin n → ℂ)]
            fun w ↦ (dirDeriv v (fun z ↦ A z a a) w).re :=
          ((hA_cd a a).eventually (by norm_num)).mono fun w hw ↦
            dirDeriv_re (hw.differentiableAt (by norm_num)) v
        rw [dirDeriv_congr_of_eventuallyEq hev v,
          dirDeriv_re ((contDiffAt_dirDeriv (m := 1) (hA_cd a a) v).differentiableAt (by norm_num))
            v]
      rw [hstep (eReal i), hstep (eImag i)]
    rw [hre_lap]
    refine (Complex.abs_re_le_norm _).trans ?_
    have hD2_le (v : Fin n → ℂ) (hv : ‖P *ᵥ v‖ ≤ C_P) :
        ‖fderiv ℝ (fderiv ℝ (fun w ↦ A w a a)) 0 v v‖ ≤ (n : ℝ) ^ 2 * C_P ^ 4 * B₂ := by
      have hline : fderiv ℝ (fderiv ℝ (fun w ↦ A w a a)) 0 v v =
          ∑ c : Fin n, ∑ d : Fin n,
            conj (P c a) * P d a *
              fderiv ℝ (fderiv ℝ (fun w ↦ G₀ w c d)) 0 (P *ᵥ v) (P *ᵥ v) := by
        have hcomp_d2 (c d : Fin n) :
            fderiv ℝ (fderiv ℝ (fun w ↦ G₀ (L_P w) c d)) 0 v v =
              fderiv ℝ (fderiv ℝ (fun w ↦ G₀ w c d)) 0 (P *ᵥ v) (P *ᵥ v) := by
          have h0 : ContDiffAt ℝ 2 (fun w ↦ G₀ w c d) (L_P 0) := by simpa using hG_cd c d
          have hcd_comp : ContDiffAt ℝ 2 (fun w ↦ G₀ (L_P w) c d) 0 :=
            h0.comp 0 L_P.contDiff.contDiffAt
          rw [fderiv_fderiv_eq_deriv_deriv_line hcd_comp v,
            fderiv_fderiv_eq_deriv_deriv_line (hG_cd c d) (P *ᵥ v)]
          have hline_eq' : (fun t : ℝ ↦ G₀ (L_P (0 + t • v)) c d) =
              fun t : ℝ ↦ G₀ (0 + t • (P *ᵥ v)) c d := by
            funext t
            simp [L_P, map_smul, LinearMap.coe_toContinuousLinearMap',
              ContinuousLinearMap.coe_restrictScalars']
          rw [hline_eq']
        have hfun : (fun w ↦ A w a a) =
            fun w ↦ ∑ c : Fin n, ∑ d : Fin n, conj (P c a) * P d a * G₀ (L_P w) c d := by
          funext w
          simp only [A, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
            Finset.sum_mul, L_P, LinearMap.coe_toContinuousLinearMap',
            ContinuousLinearMap.coe_restrictScalars', Matrix.mulVecLin_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
        have hcomp_cd (c d : Fin n) : ContDiffAt ℝ 2 (fun w ↦ G₀ (L_P w) c d) 0 := by
          have h0 : ContDiffAt ℝ 2 (fun w ↦ G₀ w c d) (L_P 0) := by simpa using hG_cd c d
          exact h0.comp 0 L_P.contDiff.contDiffAt
        rw [fderiv_fderiv_eq_deriv_deriv_line (hA_cd a a) v]
        have hlineA : (fun t : ℝ ↦ A (0 + t • v) a a) =
            fun t : ℝ ↦ ∑ c : Fin n, ∑ d : Fin n,
              conj (P c a) * P d a * G₀ (L_P (0 + t • v)) c d := by
          funext t; exact congrFun hfun (0 + t • v)
        rw [hlineA]
        have hct (c d : Fin n) : ContDiffAt ℝ 2 (fun t : ℝ ↦ G₀ (L_P (0 + t • v)) c d) 0 := by
          have hline : ContDiffAt ℝ 2 (fun t : ℝ ↦ (0 : Fin n → ℂ) + t • v) 0 :=
            contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
          have h0 : ContDiffAt ℝ 2 (fun w ↦ G₀ (L_P w) c d) ((0 : Fin n → ℂ) + (0 : ℝ) • v) := by
            simpa using hcomp_cd c d
          exact h0.comp (0 : ℝ) hline
        have hder1 : deriv (fun t : ℝ ↦ ∑ c : Fin n, ∑ d : Fin n,
              conj (P c a) * P d a * G₀ (L_P (0 + t • v)) c d) =ᶠ[𝓝 (0 : ℝ)]
            fun t : ℝ ↦ ∑ c : Fin n, ∑ d : Fin n,
              conj (P c a) * P d a * deriv (fun s : ℝ ↦ G₀ (L_P (0 + s • v)) c d) t := by
          have hall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ c d,
              ContDiffAt ℝ 2 (fun s : ℝ ↦ G₀ (L_P (0 + s • v)) c d) t :=
            Filter.eventually_all.mpr fun c ↦ Filter.eventually_all.mpr fun d ↦
              (hct c d).eventually (by norm_num)
          refine hall.mono fun t ht ↦ ?_
          have hsum : HasDerivAt
              (fun s : ℝ ↦ ∑ c : Fin n, ∑ d : Fin n,
                conj (P c a) * P d a * G₀ (L_P (0 + s • v)) c d)
              (∑ c : Fin n, ∑ d : Fin n,
                conj (P c a) * P d a * deriv (fun s : ℝ ↦ G₀ (L_P (0 + s • v)) c d) t) t := by
            simpa only [Finset.sum_fn] using HasDerivAt.sum fun c _ ↦ by
              simpa only [Finset.sum_fn] using HasDerivAt.sum fun d _ ↦
                ((ht c d).differentiableAt (by norm_num)).hasDerivAt.const_mul _
          exact hsum.deriv
        rw [hder1.deriv_eq]
        have hsum2 : HasDerivAt
            (fun t : ℝ ↦ ∑ c : Fin n, ∑ d : Fin n,
              conj (P c a) * P d a * deriv (fun s : ℝ ↦ G₀ (L_P (0 + s • v)) c d) t)
            (∑ c : Fin n, ∑ d : Fin n,
              conj (P c a) * P d a *
                deriv (deriv (fun s : ℝ ↦ G₀ (L_P (0 + s • v)) c d)) 0) 0 := by
          simpa only [Finset.sum_fn] using HasDerivAt.sum fun c _ ↦ by
            simpa only [Finset.sum_fn] using HasDerivAt.sum fun d _ ↦
              ((contDiffAt_deriv_real (m := 1) (hct c d)).differentiableAt
                (by norm_num)).hasDerivAt.const_mul _
        rw [hsum2.deriv]
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
        rw [← fderiv_fderiv_eq_deriv_deriv_line (hcomp_cd c d) v, hcomp_d2 c d]
      rw [hline]
      calc ‖∑ c : Fin n, ∑ d : Fin n,
              conj (P c a) * P d a *
                fderiv ℝ (fderiv ℝ (fun w ↦ G₀ w c d)) 0 (P *ᵥ v) (P *ᵥ v)‖
          ≤ ∑ c : Fin n, ∑ d : Fin n,
              ‖conj (P c a) * P d a *
                fderiv ℝ (fderiv ℝ (fun w ↦ G₀ w c d)) 0 (P *ᵥ v) (P *ᵥ v)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ norm_sum_le _ _)
        _ ≤ ∑ _c : Fin n, ∑ _d : Fin n, (C_P * C_P * (B₂ * C_P * C_P)) := by
            refine Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun d _ ↦ ?_
            rw [norm_mul, norm_mul, Complex.norm_conj]
            have hfd2 : ‖fderiv ℝ (fderiv ℝ (fun w ↦ G₀ w c d)) 0 (P *ᵥ v) (P *ᵥ v)‖ ≤
                B₂ * C_P * C_P := by
              have h1 := ContinuousLinearMap.le_opNorm
                (fderiv ℝ (fderiv ℝ (fun w ↦ G₀ w c d)) 0 (P *ᵥ v)) (P *ᵥ v)
              have h2 := ContinuousLinearMap.le_opNorm
                (fderiv ℝ (fderiv ℝ (fun w ↦ G₀ w c d)) 0) (P *ᵥ v)
              exact h1.trans (mul_le_mul (h2.trans (mul_le_mul (hG_d2 c d) hv (norm_nonneg _) hB₂))
                hv (norm_nonneg _) (mul_nonneg hB₂ hCP_nn))
            exact mul_le_mul (mul_le_mul (hP_entry c a) (hP_entry d a) (norm_nonneg _) hCP_nn)
              hfd2 (norm_nonneg _) (mul_nonneg hCP_nn hCP_nn)
        _ = (n : ℝ) ^ 2 * C_P ^ 4 * B₂ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    rw [dirLap_def]
    have htri := norm_add_le (fderiv ℝ (fderiv ℝ (fun w ↦ A w a a)) 0 (eReal i) (eReal i))
      (fderiv ℝ (fderiv ℝ (fun w ↦ A w a a)) 0 (eImag i) (eImag i))
    have h1 := hD2_le (eReal i) (hPv_norm i).1
    have h2 := hD2_le (eImag i) (hPv_norm i).2
    linarith
  have hsum_Γ : ∑ r : Fin n, ‖Γ r i a‖ ^ 2 ≤ (n : ℝ) * ((n : ℝ) ^ 2 * C_P ^ 3 * B₁) ^ 2 := by
    have h1 : ∑ r : Fin n, ‖Γ r i a‖ ^ 2 ≤
        ∑ _r : Fin n, ((n : ℝ) ^ 2 * C_P ^ 3 * B₁) ^ 2 :=
      Finset.sum_le_sum fun r _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (hΓ_le r) 2
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  have hsum_nn : 0 ≤ ∑ r : Fin n, ‖Γ r i a‖ ^ 2 :=
    Finset.sum_nonneg fun r _ ↦ sq_nonneg _
  have habs : |dirLap i (fun w ↦ (A w a a).re) 0 - 4 * ∑ r : Fin n, ‖Γ r i a‖ ^ 2| ≤
      |dirLap i (fun w ↦ (A w a a).re) 0| + 4 * ∑ r : Fin n, ‖Γ r i a‖ ^ 2 := by
    have h := abs_sub (dirLap i (fun w ↦ (A w a a).re) 0) (4 * ∑ r : Fin n, ‖Γ r i a‖ ^ 2)
    rwa [abs_of_nonneg (mul_nonneg (by norm_num) hsum_nn)] at h
  linarith

end QuadraticNormalCoords

end TauCeti.MongeAmpere

end
