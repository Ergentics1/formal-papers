/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import PaperLib.LinearAlgebra.Matrix.TwistedCirculant
public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals

/-!
# 1D Circulant Fourier Diagonalization and `2n × 2n` Toeplitz-to-Circulant Embedding

One-dimensional unitary DFT spectral theory for circulant matrices (`Matrix.circulant`), bridging
`Matrix.unitaryDFT1D`, `Matrix.dftMatrix`, `Matrix.posDFTMatrix`, and `ZMod.dft` /
`ZMod.cyclicConv`. It also develops the canonical `2n × 2n` circulant embedding of `n × n` Toeplitz
matrices for exact $O(n \log n)$ FFT-based matrix-vector multiplication (`T *ᵥ x`, `Tᵀ *ᵥ x`,
`Tᴴ *ᵥ x`).

## Main declarations

1. **1D unitary DFT bridges and circulant convolution/diagonalization**:
   - `Matrix.unitaryDFT1D_eq_dftMatrix`,
     `Matrix.posDFTMatrix_eq_conjTranspose_unitaryDFT1D`,
     `Matrix.conjTranspose_posDFTMatrix_eq_unitaryDFT1D`,
     `Matrix.posDFTMatrix_mulVec_apply`.
   - `Matrix.circulant_mulVec_apply`, `Matrix.circulant_mulVec_comm`.
   - `Matrix.unitaryDFT1D_mulVec_circulant_mulVec`, `Matrix.unitaryDFT1D_mul_circulant`,
     `Matrix.unitaryDFT1D_mul_circulant_mul_conjTranspose`,
     `Matrix.circulant_eq_conjTranspose_mul_diagonal_mul_unitaryDFT1D`,
     `Matrix.conjTranspose_circulant_eq_conjTranspose_mul_diagonal`,
     `Matrix.transpose_circulant_eq_conjTranspose_mul_diagonal`,
     `Matrix.circulant_ofReal_eq_conjTranspose_mul_diagonal`,
     `Matrix.star_sqrt_mul_unitaryDFT1D_mulVec_real`,
     `Matrix.exists_circulant_iff_exists_diagonal_unitaryDFT1D`,
     `Matrix.det_circulant_eq_prod_unitaryDFT1D`,
     `Matrix.isUnit_circulant_iff_forall_unitaryDFT1D_ne_zero`,
     `Matrix.circulant_inv_eq_conjTranspose_mul_diagonal`,
     `Matrix.circulant_inv_eq_circulant`,
     `Matrix.circulant_mul_eq_conjTranspose_mul_diagonal`,
     `Matrix.isHermitian_circulant_eigenvalue_im_eq_zero`.
   - `Matrix.posDFTMatrix_mulVec_circulant_mulVec`, `Matrix.posDFTMatrix_mul_circulant`,
     `Matrix.posDFTMatrix_mul_circulant_mul_conjTranspose`,
     `Matrix.circulant_eq_conjTranspose_mul_diagonal_mul_posDFTMatrix`,
     `Matrix.conjTranspose_circulant_eq_conjTranspose_mul_diagonal_posDFTMatrix`.
   - `Matrix.unitaryDFT1D_mulVec_eq_zmod_dft`, `Matrix.unitaryDFT1D_mulVec_eq_zmod_unitaryDFT`,
     `ZMod.unitaryDFT_circulant_mulVec`.
2. **Zero-padding, head truncation, and `2n × 2n` circulant embeddings**:
   - `Matrix.zeroPadFin`, `Matrix.headFin`, `Matrix.toeplitzCirculantVec`,
     `Matrix.toeplitzCirculant`, `Matrix.circulantEmbedVec`, `Matrix.circulantEmbed`.
   - Algebraic compatibility (`add`, `smul`, `map`, `transpose`, `conjTranspose`, `IsSymm`,
     `IsHermitian`), Hermitian real-eigenvalue preservation
     (`Matrix.IsHermitian.im_sqrt_mul_unitaryDFT1D_mulVec_circulantEmbedVec`), block extraction
     (`Matrix.IsToeplitz.circulantEmbed_castLE`, `Matrix.IsToeplitz.circulantEmbed_castAdd`,
     `Matrix.IsToeplitz.circulantEmbed_submatrix_castLE`), `2n × 2n` block symmetry
     (`Matrix.circulant_castAdd_natAdd_eq_natAdd_castAdd`), and Toeplitz coincidence
     (`Matrix.circulantEmbed_toeplitz`).
3. **Exact block-embedding and FFT Toeplitz matvec theorems**:
   - `Matrix.headFin_toeplitzCirculant_mulVec_zeroPadFin`,
     `Matrix.headFin_circulantEmbed_mulVec_zeroPadFin`,
     `Matrix.headFin_transpose_circulantEmbed_mulVec_zeroPadFin`,
     `Matrix.headFin_conjTranspose_circulantEmbed_mulVec_zeroPadFin`.
   - `Matrix.toeplitz_mulVec_eq_headFin_unitaryDFT1D`,
     `Matrix.IsToeplitz.mulVec_eq_headFin_unitaryDFT1D`,
     `Matrix.IsToeplitz.transpose_mulVec_eq_headFin_unitaryDFT1D`,
     `Matrix.IsToeplitz.conjTranspose_mulVec_eq_headFin_unitaryDFT1D`,
     `Matrix.IsToeplitz.mulVec_eq_headFin_posDFTMatrix`,
     `Matrix.IsToeplitz.conjTranspose_mulVec_eq_headFin_posDFTMatrix`,
     `Matrix.IsToeplitz.map_ofReal_mulVec_eq_headFin_unitaryDFT1D`.
4. **Non-vacuity and sharpness witnesses** on `Fin 2` and `Fin 3`:
   - `Matrix.exists_nontrivial_circulant_diag`, `Matrix.exists_not_circulant_diag`,
     `Matrix.toeplitzCirculant_fin_two_witness`, `Matrix.exists_not_isToeplitz_circulantEmbed_ne`.
-/

@[expose] public section

open scoped BigOperators Matrix Real

namespace Matrix

/-! ### 1D Unitary DFT Phase Identities and Circulant Convolution / Diagonalization -/

section UnitaryDFT1DBridge

/-- `Matrix.unitaryDFT1D n` coincides entrywise with `Matrix.dftMatrix n`. -/
theorem unitaryDFT1D_eq_dftMatrix (n : ℕ) : unitaryDFT1D n = dftMatrix n := by
  ext k j; rw [unitaryDFT1D_apply, dftMatrix_apply]; congr 2; ring

/-- `Matrix.posDFTMatrix n` equals the conjugate transpose of `Matrix.unitaryDFT1D n`. -/
theorem posDFTMatrix_eq_conjTranspose_unitaryDFT1D (n : ℕ) :
    posDFTMatrix n = (unitaryDFT1D n)ᴴ := by
  rw [posDFTMatrix_def, unitaryDFT1D_eq_dftMatrix]

/-- The conjugate transpose of `Matrix.posDFTMatrix n` equals `Matrix.unitaryDFT1D n`. -/
theorem conjTranspose_posDFTMatrix_eq_unitaryDFT1D (n : ℕ) :
    (posDFTMatrix n)ᴴ = unitaryDFT1D n := by
  rw [posDFTMatrix_eq_conjTranspose_unitaryDFT1D, conjTranspose_conjTranspose]

private lemma unitaryDFT1D_add_right {n : ℕ} [NeZero n] (k a b : Fin n) :
    unitaryDFT1D n k (a + b) = (Real.sqrt n : ℂ) * unitaryDFT1D n k a * unitaryDFT1D n k b := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsqrt : (Real.sqrt n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'
  set q : ℕ := (a.val + b.val) / n
  have hdiv : (a.val : ℂ) + (b.val : ℂ) = ((a + b).val : ℂ) + (q : ℂ) * (n : ℂ) := by
    exact_mod_cast (by rw [Fin.val_add, mul_comm q n]; exact (Nat.mod_add_div _ _).symm :
      a.val + b.val = (a + b).val + q * n)
  have hexp : Complex.exp (-(2 * ↑Real.pi * Complex.I * (k.val : ℂ) * ((a + b).val : ℂ) /
      (n : ℂ))) =
      Complex.exp (-(2 * ↑Real.pi * Complex.I * (k.val : ℂ) * (a.val : ℂ) / (n : ℂ))) *
      Complex.exp (-(2 * ↑Real.pi * Complex.I * (k.val : ℂ) * (b.val : ℂ) / (n : ℂ))) := by
    rw [← Complex.exp_add]
    have hdiff : -(2 * ↑Real.pi * Complex.I * (k.val : ℂ) * (a.val : ℂ) / (n : ℂ)) +
        -(2 * ↑Real.pi * Complex.I * (k.val : ℂ) * (b.val : ℂ) / (n : ℂ)) =
        -(2 * ↑Real.pi * Complex.I * (k.val : ℂ) * ((a + b).val : ℂ) / (n : ℂ)) +
        ((-((k.val * q : ℕ) : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      calc -(2 * ↑Real.pi * Complex.I * (k.val : ℂ) * (a.val : ℂ) / (n : ℂ)) +
            -(2 * ↑Real.pi * Complex.I * (k.val : ℂ) * (b.val : ℂ) / (n : ℂ))
        _ = -(2 * ↑Real.pi * Complex.I * (k.val : ℂ) * ((a.val : ℂ) + (b.val : ℂ)) / (n : ℂ)) :=
          by ring
        _ = -(2 * ↑Real.pi * Complex.I * (k.val : ℂ) *
            (((a + b).val : ℂ) + (q : ℂ) * (n : ℂ)) / (n : ℂ)) := by rw [hdiv]
        _ = -(2 * ↑Real.pi * Complex.I * (k.val : ℂ) * ((a + b).val : ℂ) / (n : ℂ)) +
            ((-((k.val * q : ℕ) : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
          push_cast; field_simp [hn]; ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [unitaryDFT1D_apply, unitaryDFT1D_apply, unitaryDFT1D_apply, hexp]
  field_simp [hsqrt]

private lemma unitaryDFT1D_neg_right {n : ℕ} [NeZero n] (k j : Fin n) :
    unitaryDFT1D n k (-j) = star (unitaryDFT1D n k j) := by
  have hsqrt : (Real.sqrt n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'
  have h1 := unitaryDFT1D_add_right k j (-j)
  rw [add_neg_cancel, unitaryDFT1D_apply, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, neg_zero,
    Complex.exp_zero, mul_one] at h1
  have hnorm : unitaryDFT1D n k j * star (unitaryDFT1D n k j) = ((Real.sqrt n : ℂ)⁻¹) ^ 2 := by
    rw [unitaryDFT1D_apply, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal,
      ← Complex.exp_conj]
    have hconj : starRingEnd ℂ
        (-(2 * ↑Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (n : ℂ))) =
        2 * ↑Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (n : ℂ) := by
      simp [map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj, mul_mul_mul_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one, sq]
  have h2 := congrArg (star (unitaryDFT1D n k j) * ·) h1
  have h3 : (Real.sqrt n : ℂ)⁻¹ * star (unitaryDFT1D n k j) =
      (Real.sqrt n : ℂ)⁻¹ * unitaryDFT1D n k (-j) := by
    calc (Real.sqrt n : ℂ)⁻¹ * star (unitaryDFT1D n k j)
      _ = (Real.sqrt n : ℂ) * (unitaryDFT1D n k j * star (unitaryDFT1D n k j)) *
          unitaryDFT1D n k (-j) := by rw [mul_comm (Real.sqrt n : ℂ)⁻¹, h2]; ring
      _ = (Real.sqrt n : ℂ) * ((Real.sqrt n : ℂ)⁻¹) ^ 2 * unitaryDFT1D n k (-j) := by rw [hnorm]
      _ = (Real.sqrt n : ℂ)⁻¹ * unitaryDFT1D n k (-j) := by field_simp [hsqrt]
  exact (mul_left_cancel₀ (inv_ne_zero hsqrt) h3).symm

private lemma unitaryDFT1D_symm {n : ℕ} (k j : Fin n) :
    unitaryDFT1D n k j = unitaryDFT1D n j k := by
  have h := congrFun (congrFun (unitaryDFT1D_transpose n) k) j
  simpa [transpose_apply] using h.symm

private lemma unitaryDFT1D_neg_left {n : ℕ} [NeZero n] (k j : Fin n) :
    unitaryDFT1D n (-k) j = star (unitaryDFT1D n k j) := by
  rw [unitaryDFT1D_symm (-k) j, unitaryDFT1D_neg_right, unitaryDFT1D_symm]

/-- Evaluation of `Matrix.posDFTMatrix n *ᵥ v` in terms of `Matrix.unitaryDFT1D n *ᵥ v`. -/
theorem posDFTMatrix_mulVec_apply {n : ℕ} [NeZero n] (v : Fin n → ℂ) (k : Fin n) :
    (posDFTMatrix n *ᵥ v) k = (unitaryDFT1D n *ᵥ v) (-k) := by
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [posDFTMatrix_eq_conjTranspose_unitaryDFT1D, conjTranspose_apply, unitaryDFT1D_symm j k,
    unitaryDFT1D_neg_left]

end UnitaryDFT1DBridge

section Circulant1D

/-- Entrywise convolution formula for `circulant v *ᵥ x` over any non-unital semiring. -/
theorem circulant_mulVec_apply {R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ}
    (v x : Fin n → R) (i : Fin n) :
    (circulant v *ᵥ x) i = ∑ q : Fin n, v q * x (i - q) := by
  have : NeZero n := ⟨i.pos.ne'⟩
  simp only [mulVec, dotProduct, circulant_apply]
  exact Fintype.sum_equiv (Equiv.subLeft i) _ _ fun q ↦ by simp [Equiv.subLeft_apply]

/-- Commutativity of 1D circular convolution: `circulant v *ᵥ x = circulant x *ᵥ v`. -/
theorem circulant_mulVec_comm {R : Type*} [NonUnitalCommSemiring R] {n : ℕ} (v x : Fin n → R) :
    circulant v *ᵥ x = circulant x *ᵥ v := by
  ext i
  rw [circulant_mulVec_apply, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [circulant_apply, mul_comm]

/-- **1D Circular Convolution Theorem** for `Matrix.unitaryDFT1D`:
$F_n (C(v) x) = \sqrt{n}\,(F_n v) \odot (F_n x)$. -/
theorem unitaryDFT1D_mulVec_circulant_mulVec {n : ℕ} (v x : Fin n → ℂ) :
    unitaryDFT1D n *ᵥ (circulant v *ᵥ x) =
      fun k ↦ (Real.sqrt n : ℂ) * (unitaryDFT1D n *ᵥ v) k * (unitaryDFT1D n *ᵥ x) k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext k; exact k.elim0
  · have : NeZero n := ⟨hn.ne'⟩
    ext k
    conv_lhs =>
      simp only [mulVec, dotProduct, circulant_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
    have hinner (j : Fin n) :
        ∑ i : Fin n, unitaryDFT1D n k i * (v (i - j) * x j) =
          (Real.sqrt n : ℂ) * (∑ q : Fin n, unitaryDFT1D n k q * v q) *
            (unitaryDFT1D n k j * x j) := by
      have hbij :
          ∑ i : Fin n, unitaryDFT1D n k i * (v (i - j) * x j) =
            ∑ q : Fin n, unitaryDFT1D n k (q + j) * (v q * x j) :=
        (Fintype.sum_equiv (Equiv.addRight j)
          (fun q ↦ unitaryDFT1D n k (q + j) * (v q * x j))
          (fun i ↦ unitaryDFT1D n k i * (v (i - j) * x j))
          fun q ↦ by simp).symm
      calc ∑ i : Fin n, unitaryDFT1D n k i * (v (i - j) * x j)
        _ = ∑ q : Fin n, unitaryDFT1D n k (q + j) * (v q * x j) := hbij
        _ = ∑ q : Fin n, ((Real.sqrt n : ℂ) * (unitaryDFT1D n k q * v q)) *
            (unitaryDFT1D n k j * x j) :=
          Finset.sum_congr rfl fun q _ ↦ by rw [unitaryDFT1D_add_right k q j]; ring
        _ = (Real.sqrt n : ℂ) * (∑ q : Fin n, unitaryDFT1D n k q * v q) *
            (unitaryDFT1D n k j * x j) := by rw [← Finset.sum_mul, ← Finset.mul_sum]
    calc ∑ j : Fin n, ∑ i : Fin n, unitaryDFT1D n k i * (v (i - j) * x j)
      _ = ∑ j : Fin n, (Real.sqrt n : ℂ) * (∑ q : Fin n, unitaryDFT1D n k q * v q) *
          (unitaryDFT1D n k j * x j) := Finset.sum_congr rfl fun j _ ↦ hinner j
      _ = (Real.sqrt n : ℂ) * (unitaryDFT1D n *ᵥ v) k * (unitaryDFT1D n *ᵥ x) k := by
        rw [← Finset.mul_sum]; rfl

/-- Intertwining identity $F_n\,C(v) = \mathrm{diag}(\sqrt{n}\,F_n v)\,F_n$. -/
theorem unitaryDFT1D_mul_circulant {n : ℕ} (v : Fin n → ℂ) :
    unitaryDFT1D n * circulant v =
      diagonal (fun k ↦ (Real.sqrt n : ℂ) * (unitaryDFT1D n *ᵥ v) k) * unitaryDFT1D n := by
  apply ext_iff_mulVec.mpr; intro x
  rw [← mulVec_mulVec, unitaryDFT1D_mulVec_circulant_mulVec, ← mulVec_mulVec]
  ext k; simp only [mulVec_diagonal, mul_assoc]

/-- Similarity diagonalization $F_n\,C(v)\,F_n^{\mathrm{H}} = \mathrm{diag}(\sqrt{n}\,F_n v)$. -/
theorem unitaryDFT1D_mul_circulant_mul_conjTranspose {n : ℕ} (v : Fin n → ℂ) :
    unitaryDFT1D n * circulant v * (unitaryDFT1D n)ᴴ =
      diagonal (fun k ↦ (Real.sqrt n : ℂ) * (unitaryDFT1D n *ᵥ v) k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact i.elim0
  · have : NeZero n := ⟨hn.ne'⟩
    rw [unitaryDFT1D_mul_circulant, Matrix.mul_assoc, unitaryDFT1D_mul_conjTranspose,
      Matrix.mul_one]

/-- **1D Circulant Spectral Decomposition**:
$C(v) = F_n^{\mathrm{H}}\,\mathrm{diag}(\sqrt{n}\,F_n v)\,F_n$. -/
theorem circulant_eq_conjTranspose_mul_diagonal_mul_unitaryDFT1D {n : ℕ} (v : Fin n → ℂ) :
    circulant v = (unitaryDFT1D n)ᴴ *
      diagonal (fun k ↦ (Real.sqrt n : ℂ) * (unitaryDFT1D n *ᵥ v) k) * unitaryDFT1D n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact i.elim0
  · have : NeZero n := ⟨hn.ne'⟩
    rw [Matrix.mul_assoc, ← unitaryDFT1D_mul_circulant, ← Matrix.mul_assoc,
      conjTranspose_mul_unitaryDFT1D, Matrix.one_mul]

/-- Conjugate-transpose spectral decomposition of a 1D circulant matrix:
$C(v)^{\mathrm{H}} = F_n^{\mathrm{H}}\,\mathrm{diag}(\overline{\sqrt{n}\,F_n v})\,F_n$. -/
theorem conjTranspose_circulant_eq_conjTranspose_mul_diagonal {n : ℕ} (v : Fin n → ℂ) :
    (circulant v)ᴴ = (unitaryDFT1D n)ᴴ *
      diagonal (fun k ↦ star ((Real.sqrt n : ℂ) * (unitaryDFT1D n *ᵥ v) k)) * unitaryDFT1D n := by
  conv_lhs => rw [circulant_eq_conjTranspose_mul_diagonal_mul_unitaryDFT1D]
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
    Matrix.mul_assoc]
  rfl

/-- Transpose spectral decomposition of a 1D circulant matrix:
$C(v)^\top = F_n^{\mathrm{H}}\,\mathrm{diag}(k \mapsto \sqrt{n}\,(F_n v)_{-k})\,F_n$. -/
theorem transpose_circulant_eq_conjTranspose_mul_diagonal {n : ℕ} (v : Fin n → ℂ) :
    (circulant v)ᵀ = (unitaryDFT1D n)ᴴ *
      diagonal (fun k ↦ (Real.sqrt n : ℂ) * (unitaryDFT1D n *ᵥ v) (-k)) * unitaryDFT1D n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact i.elim0
  · have : NeZero n := ⟨hn.ne'⟩
    rw [transpose_circulant, circulant_eq_conjTranspose_mul_diagonal_mul_unitaryDFT1D]
    congr 2; ext k j
    simp only [diagonal_apply]
    split_ifs with hkj
    · subst hkj; congr 1
      simp only [mulVec, dotProduct]
      exact Fintype.sum_equiv (Equiv.neg (Fin n)) _ _ fun i ↦ by
        rw [Equiv.neg_apply, unitaryDFT1D_symm k i, unitaryDFT1D_neg_right, unitaryDFT1D_symm,
          ← unitaryDFT1D_neg_left, neg_neg]
    · rfl

/-- Complexified spectral decomposition of a real 1D circulant matrix. -/
theorem circulant_ofReal_eq_conjTranspose_mul_diagonal {n : ℕ} (v : Fin n → ℝ) :
    (circulant v).map Complex.ofReal = (unitaryDFT1D n)ᴴ *
      diagonal (fun k ↦ (Real.sqrt n : ℂ) * (unitaryDFT1D n *ᵥ (fun j ↦ (v j : ℂ))) k) *
      unitaryDFT1D n := by
  rw [map_circulant, circulant_eq_conjTranspose_mul_diagonal_mul_unitaryDFT1D]

/-- Hermitian conjugate symmetry of the eigenvalues of a real 1D circulant matrix:
$\overline{\sqrt{n}\,(F_n v)_k} = \sqrt{n}\,(F_n v)_{-k}$. -/
theorem star_sqrt_mul_unitaryDFT1D_mulVec_real {n : ℕ} [NeZero n] (v : Fin n → ℝ) (k : Fin n) :
    star ((Real.sqrt n : ℂ) * (unitaryDFT1D n *ᵥ (fun j ↦ (v j : ℂ))) k) =
      (Real.sqrt n : ℂ) * (unitaryDFT1D n *ᵥ (fun j ↦ (v j : ℂ))) (-k) := by
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
    star_unitaryDFT1D_mulVec_real, mul_comm]

/-- A complex `n × n` matrix is circulant if and only if it is unitarily diagonalized by
`Matrix.unitaryDFT1D n`. -/
theorem exists_circulant_iff_exists_diagonal_unitaryDFT1D {n : ℕ} [NeZero n]
    (M : Matrix (Fin n) (Fin n) ℂ) :
    (∃ v : Fin n → ℂ, M = circulant v) ↔
      ∃ lam : Fin n → ℂ, M = (unitaryDFT1D n)ᴴ * diagonal lam * unitaryDFT1D n := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, circulant_eq_conjTranspose_mul_diagonal_mul_unitaryDFT1D v⟩
  · rintro ⟨lam, rfl⟩
    have hsqrt : (Real.sqrt n : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'
    refine ⟨(unitaryDFT1D n)ᴴ *ᵥ (fun k ↦ (Real.sqrt n : ℂ)⁻¹ * lam k), ?_⟩
    rw [circulant_eq_conjTranspose_mul_diagonal_mul_unitaryDFT1D]
    congr 2; ext i j
    simp only [diagonal_apply]
    split_ifs with hij
    · subst hij
      rw [mulVec_mulVec, unitaryDFT1D_mul_conjTranspose, one_mulVec]
      field_simp [hsqrt]
    · rfl

/-- Exact determinant formula for a 1D complex circulant matrix:
$\det C(v) = \prod_{k} \sqrt{n}\,(F_n v)_k$. -/
theorem det_circulant_eq_prod_unitaryDFT1D {n : ℕ} (v : Fin n → ℂ) :
    (circulant v).det = ∏ k : Fin n, (Real.sqrt n : ℂ) * (unitaryDFT1D n *ᵥ v) k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : NeZero n := ⟨hn.ne'⟩
    conv_lhs => rw [circulant_eq_conjTranspose_mul_diagonal_mul_unitaryDFT1D]
    rw [det_mul, det_mul, mul_right_comm, ← det_mul, conjTranspose_mul_unitaryDFT1D, det_one,
      one_mul, det_diagonal]

/-- Invertibility criterion for a 1D complex circulant matrix (`[NeZero n]`): `C(v)` is a unit
iff all DFT eigenvalues `(F_n v)_k` are nonzero. -/
theorem isUnit_circulant_iff_forall_unitaryDFT1D_ne_zero {n : ℕ} [NeZero n] (v : Fin n → ℂ) :
    IsUnit (circulant v) ↔ ∀ k : Fin n, (unitaryDFT1D n *ᵥ v) k ≠ 0 := by
  have hsqrt : (Real.sqrt n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'
  rw [isUnit_iff_isUnit_det, det_circulant_eq_prod_unitaryDFT1D, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, true_implies, ne_eq, mul_eq_zero, hsqrt, false_or]

/-- Spectral inverse formula for a nonsingular 1D complex circulant matrix. -/
theorem circulant_inv_eq_conjTranspose_mul_diagonal {n : ℕ} {v : Fin n → ℂ}
    (hv : ∀ k : Fin n, (unitaryDFT1D n *ᵥ v) k ≠ 0) :
    (circulant v)⁻¹ = (unitaryDFT1D n)ᴴ *
      diagonal (fun k ↦ ((Real.sqrt n : ℂ) * (unitaryDFT1D n *ᵥ v) k)⁻¹) * unitaryDFT1D n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact i.elim0
  · have : NeZero n := ⟨hn.ne'⟩
    have hsqrt : (Real.sqrt n : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
    refine Matrix.inv_eq_right_inv ?_
    conv_lhs => rw [circulant_eq_conjTranspose_mul_diagonal_mul_unitaryDFT1D]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (unitaryDFT1D n) ((unitaryDFT1D n)ᴴ),
      unitaryDFT1D_mul_conjTranspose, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _),
      diagonal_mul_diagonal]
    have hdiag : (fun k ↦ ((Real.sqrt n : ℂ) * (unitaryDFT1D n *ᵥ v) k) *
        ((Real.sqrt n : ℂ) * (unitaryDFT1D n *ᵥ v) k)⁻¹) = fun _ ↦ 1 :=
      funext fun k ↦ mul_inv_cancel₀ (mul_ne_zero hsqrt (hv k))
    rw [hdiag, diagonal_one, Matrix.one_mul, conjTranspose_mul_unitaryDFT1D]

/-- The inverse of a nonsingular 1D complex circulant matrix is again circulant, generated by the
inverse DFT of `((n : ℂ) * (unitaryDFT1D n *ᵥ v) k)⁻¹`. -/
theorem circulant_inv_eq_circulant {n : ℕ} [NeZero n] {v : Fin n → ℂ}
    (hv : ∀ k : Fin n, (unitaryDFT1D n *ᵥ v) k ≠ 0) :
    (circulant v)⁻¹ =
      circulant ((unitaryDFT1D n)ᴴ *ᵥ (fun k ↦ ((n : ℂ) * (unitaryDFT1D n *ᵥ v) k)⁻¹)) := by
  have hsqrt : (Real.sqrt n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'
  have hsq : (Real.sqrt n : ℂ) * (Real.sqrt n : ℂ) = (n : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
  rw [circulant_inv_eq_conjTranspose_mul_diagonal hv,
    circulant_eq_conjTranspose_mul_diagonal_mul_unitaryDFT1D]
  congr 2; ext i j
  simp only [diagonal_apply]
  split_ifs with hij
  · subst hij
    rw [mulVec_mulVec, unitaryDFT1D_mul_conjTranspose, one_mulVec, ← hsq]
    field_simp [hsqrt, hv i]
  · rfl

/-- Spectral product decomposition of two 1D complex circulant matrices:
$C(v)\,C(w) = F_n^{\mathrm{H}}\,\mathrm{diag}(k \mapsto (\sqrt{n}\,(F_n v)_k)
(\sqrt{n}\,(F_n w)_k))\,F_n$. -/
theorem circulant_mul_eq_conjTranspose_mul_diagonal {n : ℕ} (v w : Fin n → ℂ) :
    circulant v * circulant w = (unitaryDFT1D n)ᴴ *
      diagonal (fun k ↦ ((Real.sqrt n : ℂ) * (unitaryDFT1D n *ᵥ v) k) *
        ((Real.sqrt n : ℂ) * (unitaryDFT1D n *ᵥ w) k)) * unitaryDFT1D n := by
  rw [Fin.circulant_mul, circulant_eq_conjTranspose_mul_diagonal_mul_unitaryDFT1D,
    unitaryDFT1D_mulVec_circulant_mulVec]
  congr 2; ext k j; simp only [diagonal_apply]; split_ifs <;> [ring; rfl]

/-- All DFT eigenvalues of a Hermitian 1D complex circulant matrix are real (`im = 0`). -/
theorem isHermitian_circulant_eigenvalue_im_eq_zero {n : ℕ} {v : Fin n → ℂ}
    (hv : (circulant v).IsHermitian) (k : Fin n) :
    ((Real.sqrt n : ℂ) * (unitaryDFT1D n *ᵥ v) k).im = 0 := by
  have : NeZero n := ⟨k.pos.ne'⟩
  have h := hv.eq
  rw [conjTranspose_circulant_eq_conjTranspose_mul_diagonal,
    circulant_eq_conjTranspose_mul_diagonal_mul_unitaryDFT1D] at h
  have hdiag : diagonal (fun j ↦ star ((Real.sqrt n : ℂ) * (unitaryDFT1D n *ᵥ v) j)) =
      diagonal (fun j ↦ (Real.sqrt n : ℂ) * (unitaryDFT1D n *ᵥ v) j) := by
    have h' := congrArg (fun M ↦ unitaryDFT1D n * M * (unitaryDFT1D n)ᴴ) h
    simpa only [Matrix.mul_assoc, unitaryDFT1D_mul_conjTranspose, Matrix.mul_one,
      ← Matrix.mul_assoc (unitaryDFT1D n) ((unitaryDFT1D n)ᴴ), Matrix.one_mul] using h'
  have hk := congrFun (congrFun hdiag k) k
  simp only [diagonal_apply_eq, Complex.star_def] at hk
  exact Complex.conj_eq_iff_im.mp hk

/-- **1D Circular Convolution Theorem** for `Matrix.posDFTMatrix`:
$F_n^+\,(C(v) x) = \sqrt{n}\,(F_n^+ v) \odot (F_n^+ x)$. -/
theorem posDFTMatrix_mulVec_circulant_mulVec {n : ℕ} (v x : Fin n → ℂ) :
    posDFTMatrix n *ᵥ (circulant v *ᵥ x) =
      fun k ↦ (Real.sqrt n : ℂ) * (posDFTMatrix n *ᵥ v) k * (posDFTMatrix n *ᵥ x) k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext k; exact k.elim0
  · have : NeZero n := ⟨hn.ne'⟩
    ext k
    rw [posDFTMatrix_mulVec_apply, unitaryDFT1D_mulVec_circulant_mulVec,
      posDFTMatrix_mulVec_apply, posDFTMatrix_mulVec_apply]

/-- Intertwining identity for `Matrix.posDFTMatrix`:
$F_n^+\,C(v) = \mathrm{diag}(\sqrt{n}\,F_n^+ v)\,F_n^+$. -/
theorem posDFTMatrix_mul_circulant {n : ℕ} (v : Fin n → ℂ) :
    posDFTMatrix n * circulant v =
      diagonal (fun k ↦ (Real.sqrt n : ℂ) * (posDFTMatrix n *ᵥ v) k) * posDFTMatrix n := by
  apply ext_iff_mulVec.mpr; intro x
  rw [← mulVec_mulVec, posDFTMatrix_mulVec_circulant_mulVec, ← mulVec_mulVec]
  ext k; simp only [mulVec_diagonal, mul_assoc]

/-- Similarity diagonalization for `Matrix.posDFTMatrix`:
$F_n^+\,C(v)\,(F_n^+)^{\mathrm{H}} = \mathrm{diag}(\sqrt{n}\,F_n^+ v)$. -/
theorem posDFTMatrix_mul_circulant_mul_conjTranspose {n : ℕ} (v : Fin n → ℂ) :
    posDFTMatrix n * circulant v * (posDFTMatrix n)ᴴ =
      diagonal (fun k ↦ (Real.sqrt n : ℂ) * (posDFTMatrix n *ᵥ v) k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact i.elim0
  · have : NeZero n := ⟨hn.ne'⟩
    rw [posDFTMatrix_mul_circulant, Matrix.mul_assoc, posDFTMatrix_mul_conjTranspose_self,
      Matrix.mul_one]

/-- Spectral decomposition of a 1D circulant matrix via `Matrix.posDFTMatrix`:
$C(v) = (F_n^+)^{\mathrm{H}}\,\mathrm{diag}(\sqrt{n}\,F_n^+ v)\,F_n^+$. -/
theorem circulant_eq_conjTranspose_mul_diagonal_mul_posDFTMatrix {n : ℕ} (v : Fin n → ℂ) :
    circulant v = (posDFTMatrix n)ᴴ *
      diagonal (fun k ↦ (Real.sqrt n : ℂ) * (posDFTMatrix n *ᵥ v) k) * posDFTMatrix n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact i.elim0
  · have : NeZero n := ⟨hn.ne'⟩
    rw [Matrix.mul_assoc, ← posDFTMatrix_mul_circulant, ← Matrix.mul_assoc,
      posDFTMatrix_conjTranspose_mul_self, Matrix.one_mul]

/-- Conjugate-transpose spectral decomposition of a 1D circulant matrix via
`Matrix.posDFTMatrix`. -/
theorem conjTranspose_circulant_eq_conjTranspose_mul_diagonal_posDFTMatrix {n : ℕ} (v : Fin n → ℂ) :
    (circulant v)ᴴ = (posDFTMatrix n)ᴴ *
      diagonal (fun k ↦ star ((Real.sqrt n : ℂ) * (posDFTMatrix n *ᵥ v) k)) * posDFTMatrix n := by
  conv_lhs => rw [circulant_eq_conjTranspose_mul_diagonal_mul_posDFTMatrix]
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
    Matrix.mul_assoc]
  rfl

/-- Bridge between `Matrix.unitaryDFT1D n *ᵥ x` on `Fin n` and `ZMod.dft` on `ZMod n`. -/
theorem unitaryDFT1D_mulVec_eq_zmod_dft {n : ℕ} [NeZero n] (x : Fin n → ℂ) (k : Fin n) :
    (unitaryDFT1D n *ᵥ x) k =
      (Real.sqrt n : ℂ)⁻¹ * ZMod.dft (x ∘ (ZMod.finEquiv n).symm) (ZMod.finEquiv n k) := by
  simp only [mulVec, dotProduct, ZMod.dft_apply (x ∘ (ZMod.finEquiv n).symm), smul_eq_mul,
    Finset.mul_sum]
  refine Fintype.sum_equiv (M := ℂ) (ZMod.finEquiv n).toEquiv _ _ fun j ↦ ?_
  change unitaryDFT1D n k j * x j = (Real.sqrt n : ℂ)⁻¹ *
    (ZMod.stdAddChar (-(ZMod.finEquiv n j * ZMod.finEquiv n k)) *
      x ((ZMod.finEquiv n).symm (ZMod.finEquiv n j)))
  rw [RingEquiv.symm_apply_apply, unitaryDFT1D_apply]
  have hchar : ZMod.stdAddChar (-(ZMod.finEquiv n j * ZMod.finEquiv n k)) =
      Complex.exp (-(2 * ↑Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (n : ℂ))) := by
    have hmod : -(ZMod.finEquiv n j * ZMod.finEquiv n k) =
        (((-((j.val * k.val : ℕ) : ℤ) : ℤ)) : ZMod n) := by
      cases n with
      | zero => exact absurd rfl (NeZero.ne 0)
      | succ m =>
        let j' : ZMod (m + 1) := ZMod.finEquiv (m + 1) j
        let k' : ZMod (m + 1) := ZMod.finEquiv (m + 1) k
        have hj' : j'.val = j.val := rfl
        have hk' : k'.val = k.val := rfl
        change -(j' * k') = _
        rw [← ZMod.natCast_zmod_val j', ← ZMod.natCast_zmod_val k', hj', hk']
        push_cast; rfl
    rw [hmod, ZMod.stdAddChar_coe]
    congr 1; push_cast; ring
  rw [hchar]; ring

/-- Bridge between `Matrix.unitaryDFT1D n *ᵥ x` on `Fin n` and `ZMod.unitaryDFT n` on
`EuclideanSpace ℂ (ZMod n)`. -/
theorem unitaryDFT1D_mulVec_eq_zmod_unitaryDFT {n : ℕ} [NeZero n] (x : Fin n → ℂ) (k : Fin n) :
    (unitaryDFT1D n *ᵥ x) k =
      ZMod.unitaryDFT n (WithLp.toLp 2 (x ∘ (ZMod.finEquiv n).symm)) (ZMod.finEquiv n k) := by
  rw [ZMod.unitaryDFT_apply, WithLp.ofLp_toLp, unitaryDFT1D_mulVec_eq_zmod_dft]

end Circulant1D

end Matrix

namespace ZMod

/-- Convolution theorem for `Matrix.circulant` under `ZMod.unitaryDFT`. -/
theorem unitaryDFT_circulant_mulVec {n : ℕ} [NeZero n] (v x : ZMod n → ℂ) (k : ZMod n) :
    unitaryDFT n (WithLp.toLp 2 (Matrix.circulant v *ᵥ x)) k =
      (Real.sqrt n : ℂ) * unitaryDFT n (WithLp.toLp 2 v) k *
        unitaryDFT n (WithLp.toLp 2 x) k := by
  have hconv : Matrix.circulant v *ᵥ x = cyclicConv v x := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply, cyclicConv_apply]
    exact Fintype.sum_equiv (Equiv.subLeft i) _ _ fun q ↦ by simp [Equiv.subLeft_apply]
  have hsqrt : (Real.sqrt n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'
  rw [unitaryDFT_apply, unitaryDFT_apply, unitaryDFT_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    WithLp.ofLp_toLp, hconv, dft_cyclicConv, Pi.mul_apply]
  field_simp [hsqrt]

end ZMod

namespace Matrix

/-! ### Zero-Padding, Head Truncation, and `2n × 2n` Circulant Embeddings -/

section ZeroPadHead

private lemma sum_fin_two_mul {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (2 * n) → M) :
    ∑ k : Fin (2 * n), f k =
      (∑ j : Fin n, f (Fin.castLE (Nat.le_mul_of_pos_left n zero_lt_two) j)) +
        ∑ j : Fin n, f ⟨n + j.1, by omega⟩ := by
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    finSumFinEquiv.trans (Fin.castOrderIso (two_mul n).symm).toEquiv
  rw [← e.sum_comp, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j _ ↦ congrArg f (Fin.ext (by simp [e])))
    (Finset.sum_congr rfl fun j _ ↦ congrArg f (Fin.ext (by simp [e, Nat.add_comm])))

/-- Zero-pad a length-`n` vector `x : Fin n → R` to length `2 * n` (`x` on `0 .. n - 1`, `0` on
`n .. 2 * n - 1`). -/
def zeroPadFin {R : Type*} [Zero R] (n : ℕ) (x : Fin n → R) : Fin (2 * n) → R :=
  fun (k : Fin (2 * n)) ↦ if hk : (k : ℕ) < n then x ⟨k, hk⟩ else 0

/-- Definitional expansion of `Matrix.zeroPadFin`. -/
theorem zeroPadFin_def {R : Type*} [Zero R] (n : ℕ) (x : Fin n → R) :
    zeroPadFin n x = fun (k : Fin (2 * n)) ↦ if hk : (k : ℕ) < n then x ⟨k, hk⟩ else 0 := by rfl

@[grind =]
theorem zeroPadFin_apply {R : Type*} [Zero R] (n : ℕ) (x : Fin n → R) (k : Fin (2 * n)) :
    zeroPadFin n x k = if hk : (k : ℕ) < n then x ⟨k, hk⟩ else 0 := by rfl

/-- Evaluation of `Matrix.zeroPadFin` on indices below `n`. -/
theorem zeroPadFin_lt {R : Type*} [Zero R] {n : ℕ} (x : Fin n → R) {k : Fin (2 * n)}
    (hk : (k : ℕ) < n) : zeroPadFin n x k = x ⟨k, hk⟩ :=
  dite_eq_left hk

/-- `Matrix.zeroPadFin` vanishes on indices `n ≤ k`. -/
theorem zeroPadFin_ge {R : Type*} [Zero R] {n : ℕ} (x : Fin n → R) {k : Fin (2 * n)}
    (hk : n ≤ (k : ℕ)) : zeroPadFin n x k = 0 :=
  dite_eq_right (Nat.not_lt.mpr hk)

@[simp, grind =]
theorem zeroPadFin_castLE {R : Type*} [Zero R] (n : ℕ) (x : Fin n → R) (i : Fin n) :
    zeroPadFin n x (Fin.castLE (Nat.le_mul_of_pos_left n zero_lt_two) i) = x i :=
  zeroPadFin_lt x i.isLt

@[simp, grind =]
theorem zeroPadFin_castAdd {R : Type*} [Zero R] (n : ℕ) (x : Fin n → R) (i : Fin n) :
    zeroPadFin n x ((Fin.castAdd n i).cast (two_mul n).symm) = x i :=
  zeroPadFin_lt x i.isLt

/-- `Matrix.zeroPadFin` vanishes on the upper shifted block `Fin.natAdd n i`. -/
@[grind =]
theorem zeroPadFin_natAdd {R : Type*} [Zero R] (n : ℕ) (x : Fin n → R) (i : Fin n) :
    zeroPadFin n x ((Fin.natAdd n i).cast (two_mul n).symm) = 0 :=
  zeroPadFin_ge x (Nat.le_add_right n i.1)

@[simp]
theorem zeroPadFin_zero {R : Type*} [Zero R] (n : ℕ) : zeroPadFin n (0 : Fin n → R) = 0 := by
  ext k; simp [zeroPadFin_apply]

/-- Additivity of `Matrix.zeroPadFin`. -/
theorem zeroPadFin_add {R : Type*} [AddZeroClass R] (n : ℕ) (x y : Fin n → R) :
    zeroPadFin n (x + y) = zeroPadFin n x + zeroPadFin n y := by
  ext k; by_cases hk : (k : ℕ) < n <;> simp [zeroPadFin_apply, hk]

/-- Scalar homogeneity of `Matrix.zeroPadFin`. -/
theorem zeroPadFin_smul {S R : Type*} [Zero R] [SMulZeroClass S R] (n : ℕ) (c : S)
    (x : Fin n → R) : zeroPadFin n (c • x) = c • zeroPadFin n x := by
  ext k; by_cases hk : (k : ℕ) < n <;> simp [zeroPadFin_apply, hk]

/-- Negation commutes with `Matrix.zeroPadFin`. -/
theorem zeroPadFin_neg {R : Type*} [AddGroup R] (n : ℕ) (x : Fin n → R) :
    zeroPadFin n (-x) = -zeroPadFin n x := by
  ext k; by_cases hk : (k : ℕ) < n <;> simp [zeroPadFin_apply, hk]

/-- Subtraction commutes with `Matrix.zeroPadFin`. -/
theorem zeroPadFin_sub {R : Type*} [AddGroup R] (n : ℕ) (x y : Fin n → R) :
    zeroPadFin n (x - y) = zeroPadFin n x - zeroPadFin n y := by
  ext k; by_cases hk : (k : ℕ) < n <;> simp [zeroPadFin_apply, hk]

/-- Zero-preserving maps commute with `Matrix.zeroPadFin`. -/
theorem zeroPadFin_map {R S : Type*} [Zero R] [Zero S] (n : ℕ) (f : R → S) (hf : f 0 = 0)
    (x : Fin n → R) : f ∘ zeroPadFin n x = zeroPadFin n (f ∘ x) := by
  ext k; by_cases hk : (k : ℕ) < n <;> simp [zeroPadFin_apply, hk, hf]

/-- Extract the leading length-`n` prefix of a vector `y : Fin (2 * n) → R`. -/
def headFin {R : Type*} (n : ℕ) (y : Fin (2 * n) → R) : Fin n → R :=
  fun i ↦ y (Fin.castLE (Nat.le_mul_of_pos_left n zero_lt_two) i)

/-- Definitional expansion of `Matrix.headFin`. -/
theorem headFin_def {R : Type*} (n : ℕ) (y : Fin (2 * n) → R) :
    headFin n y = fun i ↦ y (Fin.castLE (Nat.le_mul_of_pos_left n zero_lt_two) i) := by rfl

@[simp, grind =]
theorem headFin_apply {R : Type*} (n : ℕ) (y : Fin (2 * n) → R) (i : Fin n) :
    headFin n y i = y (Fin.castLE (Nat.le_mul_of_pos_left n zero_lt_two) i) := by rfl

/-- Evaluation of `Matrix.headFin` at a `Fin.castAdd` index. -/
theorem headFin_apply_castAdd {R : Type*} (n : ℕ) (y : Fin (2 * n) → R) (i : Fin n) :
    headFin n y i = y ((Fin.castAdd n i).cast (two_mul n).symm) := by rfl

/-- Evaluation of `Matrix.headFin` in explicit `Fin.mk` index form. -/
theorem headFin_apply_mk {R : Type*} (n : ℕ) (y : Fin (2 * n) → R) (i : Fin n) :
    headFin n y i = y ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left n zero_lt_two)⟩ := by rfl

@[simp, grind =]
theorem headFin_zeroPadFin {R : Type*} [Zero R] (n : ℕ) (x : Fin n → R) :
    headFin n (zeroPadFin n x) = x := by
  ext i; simp [headFin_apply]

@[simp]
theorem headFin_zero {R : Type*} [Zero R] (n : ℕ) : headFin n (0 : Fin (2 * n) → R) = 0 := by rfl

/-- Additivity of `Matrix.headFin`. -/
theorem headFin_add {R : Type*} [Add R] (n : ℕ) (y₁ y₂ : Fin (2 * n) → R) :
    headFin n (y₁ + y₂) = headFin n y₁ + headFin n y₂ := by rfl

/-- Scalar homogeneity of `Matrix.headFin`. -/
theorem headFin_smul {S R : Type*} [SMul S R] (n : ℕ) (c : S) (y : Fin (2 * n) → R) :
    headFin n (c • y) = c • headFin n y := by rfl

/-- Negation commutes with `Matrix.headFin`. -/
theorem headFin_neg {R : Type*} [Neg R] (n : ℕ) (y : Fin (2 * n) → R) :
    headFin n (-y) = -headFin n y := by rfl

/-- Subtraction commutes with `Matrix.headFin`. -/
theorem headFin_sub {R : Type*} [Sub R] (n : ℕ) (y₁ y₂ : Fin (2 * n) → R) :
    headFin n (y₁ - y₂) = headFin n y₁ - headFin n y₂ := by rfl

/-- Post-composition commutes with `Matrix.headFin`. -/
theorem headFin_map {R S : Type*} (n : ℕ) (f : R → S) (y : Fin (2 * n) → R) :
    f ∘ headFin n y = headFin n (f ∘ y) := by rfl

end ZeroPadHead

section ToeplitzCirculantEmbedding

private lemma fin_two_mul_castLE_sub_castLE {n : ℕ} (i j : Fin n) :
    let i' : Fin (2 * n) := Fin.castLE (Nat.le_mul_of_pos_left n zero_lt_two) i
    let j' : Fin (2 * n) := Fin.castLE (Nat.le_mul_of_pos_left n zero_lt_two) j
    (i' - j').val = if j.1 ≤ i.1 then i.1 - j.1 else 2 * n + i.1 - j.1 := by
  have hi := i.isLt; have hj := j.isLt
  have h2n : NeZero (2 * n) := ⟨by omega⟩
  dsimp only
  simp only [Fin.val_sub, Fin.val_castLE]
  split_ifs with hji
  · rw [show 2 * n - j.1 + i.1 = (i.1 - j.1) + 2 * n * 1 by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

private lemma fin_two_mul_natAdd_sub_natAdd {n : ℕ} (i j : Fin n) :
    ((Fin.natAdd n i).cast (two_mul n).symm - (Fin.natAdd n j).cast (two_mul n).symm :
      Fin (2 * n)) =
      Fin.castLE (Nat.le_mul_of_pos_left n zero_lt_two) i -
        Fin.castLE (Nat.le_mul_of_pos_left n zero_lt_two) j := by
  have h2n : NeZero (2 * n) := ⟨by have := i.isLt; omega⟩
  apply Fin.ext
  simp only [Fin.val_sub, Fin.val_cast, Fin.val_natAdd, Fin.val_castLE]
  have hi := i.isLt; have hj := j.isLt
  have h1 : 2 * n - (n + j.1) + (n + i.1) = 2 * n - j.1 + i.1 := by omega
  rw [h1]

/-- First column of the canonical `2n × 2n` circulant embedding of `Matrix.diagToeplitz n c`:
`[c(0), c(-1), ..., c(-(n-1)), 0, c(n-1), ..., c(1)]`. -/
def toeplitzCirculantVec {R : Type*} [Zero R] (n : ℕ) (c : ℤ → R) : Fin (2 * n) → R :=
  fun (k : Fin (2 * n)) ↦ if (k : ℕ) < n then c (-(k : ℤ))
    else if (k : ℕ) = n then 0 else c (2 * (n : ℤ) - (k : ℤ))

/-- Definitional expansion of `Matrix.toeplitzCirculantVec`. -/
theorem toeplitzCirculantVec_def {R : Type*} [Zero R] (n : ℕ) (c : ℤ → R) :
    toeplitzCirculantVec n c = fun (k : Fin (2 * n)) ↦ if (k : ℕ) < n then c (-(k : ℤ))
      else if (k : ℕ) = n then 0 else c (2 * (n : ℤ) - (k : ℤ)) := by rfl

@[simp, grind =]
theorem toeplitzCirculantVec_apply {R : Type*} [Zero R] (n : ℕ) (c : ℤ → R)
    (k : Fin (2 * n)) :
    toeplitzCirculantVec n c k = if (k : ℕ) < n then c (-(k : ℤ))
      else if (k : ℕ) = n then 0 else c (2 * (n : ℤ) - (k : ℤ)) := by rfl

/-- Evaluation of `Matrix.toeplitzCirculantVec n c` for `k < n`. -/
theorem toeplitzCirculantVec_lt {R : Type*} [Zero R] {n : ℕ} (c : ℤ → R) {k : Fin (2 * n)}
    (hk : (k : ℕ) < n) : toeplitzCirculantVec n c k = c (-(k : ℤ)) := by
  simp [toeplitzCirculantVec_apply, hk]

/-- `Matrix.toeplitzCirculantVec n c` vanishes at the midpoint index `k = n`. -/
theorem toeplitzCirculantVec_mid {R : Type*} [Zero R] {n : ℕ} (c : ℤ → R) {k : Fin (2 * n)}
    (hk : (k : ℕ) = n) : toeplitzCirculantVec n c k = 0 := by
  simp [toeplitzCirculantVec_apply, hk]

/-- Evaluation of `Matrix.toeplitzCirculantVec n c` for `n < k`. -/
theorem toeplitzCirculantVec_gt {R : Type*} [Zero R] {n : ℕ} (c : ℤ → R) {k : Fin (2 * n)}
    (hk : n < (k : ℕ)) : toeplitzCirculantVec n c k = c (2 * (n : ℤ) - (k : ℤ)) := by
  rw [toeplitzCirculantVec_apply, ite_eq_right_iff.mpr (fun h ↦ by omega),
    ite_eq_right_iff.mpr (fun h ↦ by omega)]

@[simp]
theorem toeplitzCirculantVec_zero {R : Type*} [Zero R] (n : ℕ) :
    toeplitzCirculantVec n (0 : ℤ → R) = 0 := by
  ext k; simp only [toeplitzCirculantVec_apply, Pi.zero_apply]; split_ifs <;> rfl

/-- Additivity of `Matrix.toeplitzCirculantVec`. -/
theorem toeplitzCirculantVec_add {R : Type*} [AddZeroClass R] (n : ℕ) (c₁ c₂ : ℤ → R) :
    toeplitzCirculantVec n (c₁ + c₂) =
      toeplitzCirculantVec n c₁ + toeplitzCirculantVec n c₂ := by
  ext k; simp only [toeplitzCirculantVec_apply, Pi.add_apply]; split_ifs <;> simp

/-- Scalar homogeneity of `Matrix.toeplitzCirculantVec`. -/
theorem toeplitzCirculantVec_smul {S R : Type*} [Zero R] [SMulZeroClass S R] (n : ℕ) (s : S)
    (c : ℤ → R) : toeplitzCirculantVec n (s • c) = s • toeplitzCirculantVec n c := by
  ext k; simp only [toeplitzCirculantVec_apply, Pi.smul_apply]; split_ifs <;> simp

/-- Zero-preserving maps commute with `Matrix.toeplitzCirculantVec`. -/
theorem toeplitzCirculantVec_map {R S : Type*} [Zero R] [Zero S] (n : ℕ) (f : R → S)
    (hf : f 0 = 0) (c : ℤ → R) :
    f ∘ toeplitzCirculantVec n c = toeplitzCirculantVec n (f ∘ c) := by
  ext k; simp only [Function.comp_apply, toeplitzCirculantVec_apply]; split_ifs <;> simp [hf]

/-- The canonical `2n × 2n` circulant embedding of `Matrix.diagToeplitz n c`. -/
def toeplitzCirculant {R : Type*} [Zero R] (n : ℕ) (c : ℤ → R) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  circulant (toeplitzCirculantVec n c)

/-- Definitional expansion of `Matrix.toeplitzCirculant`. -/
theorem toeplitzCirculant_def {R : Type*} [Zero R] (n : ℕ) (c : ℤ → R) :
    toeplitzCirculant n c = circulant (toeplitzCirculantVec n c) := by rfl

@[simp, grind =]
theorem toeplitzCirculant_apply {R : Type*} [Zero R] (n : ℕ) (c : ℤ → R)
    (i j : Fin (2 * n)) :
    toeplitzCirculant n c i j = toeplitzCirculantVec n c (i - j) := by rfl

@[simp]
theorem toeplitzCirculant_zero {R : Type*} [Zero R] (n : ℕ) :
    toeplitzCirculant n (0 : ℤ → R) = 0 := by
  rw [toeplitzCirculant_def, toeplitzCirculantVec_zero, circulant_zero]

/-- Additivity of `Matrix.toeplitzCirculant`. -/
theorem toeplitzCirculant_add {R : Type*} [AddZeroClass R] (n : ℕ) (c₁ c₂ : ℤ → R) :
    toeplitzCirculant n (c₁ + c₂) = toeplitzCirculant n c₁ + toeplitzCirculant n c₂ := by
  rw [toeplitzCirculant_def, toeplitzCirculantVec_add, circulant_add]; rfl

/-- Scalar homogeneity of `Matrix.toeplitzCirculant`. -/
theorem toeplitzCirculant_smul {S R : Type*} [Zero R] [SMulZeroClass S R] (n : ℕ) (s : S)
    (c : ℤ → R) : toeplitzCirculant n (s • c) = s • toeplitzCirculant n c := by
  rw [toeplitzCirculant_def, toeplitzCirculantVec_smul, circulant_smul]; rfl

/-- Zero-preserving entrywise maps commute with `Matrix.toeplitzCirculant`. -/
theorem toeplitzCirculant_map {R S : Type*} [Zero R] [Zero S] (n : ℕ) (f : R → S) (hf : f 0 = 0)
    (c : ℤ → R) : (toeplitzCirculant n c).map f = toeplitzCirculant n (f ∘ c) := by
  rw [toeplitzCirculant_def, map_circulant,
    show (fun i ↦ f (toeplitzCirculantVec n c i)) = f ∘ toeplitzCirculantVec n c from rfl,
    toeplitzCirculantVec_map n f hf c]
  rfl

/-- First column of the canonical `2n × 2n` circulant embedding constructed directly from an
`n × n` matrix `T` via its first column (subdiagonals) and first row (superdiagonals). -/
def circulantEmbedVec {R : Type*} [Zero R] {n : ℕ} (T : Matrix (Fin n) (Fin n) R) :
    Fin (2 * n) → R :=
  fun (k : Fin (2 * n)) ↦
    if h : k.1 < n then T ⟨k.1, h⟩ ⟨0, Nat.zero_lt_of_lt h⟩
    else if heq : k.1 = n then 0
    else T ⟨0, by have := k.isLt; omega⟩ ⟨2 * n - k.1, by have := k.isLt; omega⟩

/-- Definitional expansion of `Matrix.circulantEmbedVec`. -/
theorem circulantEmbedVec_def {R : Type*} [Zero R] {n : ℕ} (T : Matrix (Fin n) (Fin n) R) :
    circulantEmbedVec T = fun (k : Fin (2 * n)) ↦
      if h : k.1 < n then T ⟨k.1, h⟩ ⟨0, Nat.zero_lt_of_lt h⟩
      else if heq : k.1 = n then 0
      else T ⟨0, by have := k.isLt; omega⟩ ⟨2 * n - k.1, by have := k.isLt; omega⟩ := by rfl

@[simp, grind =]
theorem circulantEmbedVec_apply {R : Type*} [Zero R] {n : ℕ} (T : Matrix (Fin n) (Fin n) R)
    (k : Fin (2 * n)) :
    circulantEmbedVec T k =
      if h : k.1 < n then T ⟨k.1, h⟩ ⟨0, Nat.zero_lt_of_lt h⟩
      else if heq : k.1 = n then 0
      else T ⟨0, by have := k.isLt; omega⟩ ⟨2 * n - k.1, by have := k.isLt; omega⟩ := by rfl

/-- Evaluation of `Matrix.circulantEmbedVec T` in the lower subdiagonal range `k < n`. -/
theorem circulantEmbedVec_lt {R : Type*} [Zero R] {n : ℕ} (T : Matrix (Fin n) (Fin n) R)
    {k : Fin (2 * n)} (hk : (k : ℕ) < n) :
    circulantEmbedVec T k = T ⟨k, hk⟩ ⟨0, Nat.zero_lt_of_lt hk⟩ :=
  dite_eq_left hk

/-- `Matrix.circulantEmbedVec T` vanishes at the midpoint index `k = n`. -/
theorem circulantEmbedVec_mid {R : Type*} [Zero R] {n : ℕ} (T : Matrix (Fin n) (Fin n) R)
    {k : Fin (2 * n)} (hk : (k : ℕ) = n) : circulantEmbedVec T k = 0 := by
  rw [circulantEmbedVec_apply, dite_eq_right (by omega), dite_eq_left hk]

/-- Evaluation of `Matrix.circulantEmbedVec T` in the upper superdiagonal range `n < k`. -/
theorem circulantEmbedVec_gt {R : Type*} [Zero R] {n : ℕ} (T : Matrix (Fin n) (Fin n) R)
    {k : Fin (2 * n)} (hk : n < (k : ℕ)) :
    circulantEmbedVec T k =
      T ⟨0, by have := k.isLt; omega⟩ ⟨2 * n - k, by have := k.isLt; omega⟩ := by
  rw [circulantEmbedVec_apply, dite_eq_right (by omega), dite_eq_right (by omega)]

@[simp]
theorem circulantEmbedVec_zero {R : Type*} [Zero R] (n : ℕ) :
    circulantEmbedVec (0 : Matrix (Fin n) (Fin n) R) = 0 := by
  ext k; simp only [circulantEmbedVec_apply, Pi.zero_apply]; split_ifs <;> rfl

@[simp]
theorem circulantEmbedVec_one {R : Type*} [Zero R] [One R] (n : ℕ) [NeZero n] :
    circulantEmbedVec (1 : Matrix (Fin n) (Fin n) R) = Pi.single 0 1 := by
  ext k
  have hk2 := k.isLt
  rcases Nat.lt_trichotomy (k : ℕ) n with hlt | heq | hgt
  · rw [circulantEmbedVec_lt _ hlt]
    by_cases hk0 : (k : ℕ) = 0
    · obtain rfl : k = 0 := Fin.ext hk0
      simp [Matrix.one_apply]
    · have hk0' : k ≠ 0 := fun h ↦ hk0 (by subst h; rfl)
      rw [Pi.single_eq_of_ne hk0',
        Matrix.one_apply_ne (fun h ↦ hk0 (by simpa using congrArg Fin.val h))]
  · rw [circulantEmbedVec_mid _ heq,
      Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp [heq, NeZero.ne n]))]
  · rw [circulantEmbedVec_gt _ hgt, Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega)),
      Matrix.one_apply_ne (Fin.ne_of_val_ne (by dsimp; omega))]

/-- Additivity of `Matrix.circulantEmbedVec`. -/
theorem circulantEmbedVec_add {R : Type*} [AddZeroClass R] {n : ℕ}
    (T₁ T₂ : Matrix (Fin n) (Fin n) R) :
    circulantEmbedVec (T₁ + T₂) = circulantEmbedVec T₁ + circulantEmbedVec T₂ := by
  ext k; simp only [circulantEmbedVec_apply, Pi.add_apply]; split_ifs <;> simp

/-- Scalar homogeneity of `Matrix.circulantEmbedVec`. -/
theorem circulantEmbedVec_smul {S R : Type*} [Zero R] [SMulZeroClass S R] {n : ℕ} (s : S)
    (T : Matrix (Fin n) (Fin n) R) :
    circulantEmbedVec (s • T) = s • circulantEmbedVec T := by
  ext k; simp only [circulantEmbedVec_apply, Pi.smul_apply]; split_ifs <;> simp

/-- Zero-preserving entrywise maps commute with `Matrix.circulantEmbedVec`. -/
theorem circulantEmbedVec_map {R S : Type*} [Zero R] [Zero S] {n : ℕ} (f : R → S) (hf : f 0 = 0)
    (T : Matrix (Fin n) (Fin n) R) :
    f ∘ circulantEmbedVec T = circulantEmbedVec (T.map f) := by
  ext k; simp only [Function.comp_apply, circulantEmbedVec_apply]; split_ifs <;> simp [hf]

/-- On `Matrix.diagToeplitz n c`, `Matrix.circulantEmbedVec` equals
`Matrix.toeplitzCirculantVec n c`. -/
theorem circulantEmbedVec_toeplitz {R : Type*} [Zero R] (n : ℕ) (c : ℤ → R) :
    circulantEmbedVec (diagToeplitz n c) = toeplitzCirculantVec n c := by
  ext k
  have hk2 := k.isLt
  rcases Nat.lt_trichotomy (k : ℕ) n with hlt | heq | hgt
  · rw [circulantEmbedVec_lt _ hlt, toeplitzCirculantVec_lt _ hlt, diagToeplitz_apply]
    simp
  · rw [circulantEmbedVec_mid _ heq, toeplitzCirculantVec_mid _ heq]
  · rw [circulantEmbedVec_gt _ hgt, toeplitzCirculantVec_gt _ hgt, diagToeplitz_apply]
    congr 1; dsimp; omega

/-- The canonical `2n × 2n` circulant embedding of an `n × n` matrix `T`:
`circulantEmbed T = circulant (circulantEmbedVec T)`. -/
def circulantEmbed {R : Type*} [Zero R] {n : ℕ} (T : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  circulant (circulantEmbedVec T)

/-- Definitional expansion of `Matrix.circulantEmbed`. -/
theorem circulantEmbed_def {R : Type*} [Zero R] {n : ℕ} (T : Matrix (Fin n) (Fin n) R) :
    circulantEmbed T = circulant (circulantEmbedVec T) := by rfl

@[simp, grind =]
theorem circulantEmbed_apply {R : Type*} [Zero R] {n : ℕ} (T : Matrix (Fin n) (Fin n) R)
    (i j : Fin (2 * n)) :
    circulantEmbed T i j = circulantEmbedVec T (i - j) := by rfl

@[simp]
theorem circulantEmbed_zero {R : Type*} [Zero R] (n : ℕ) :
    circulantEmbed (0 : Matrix (Fin n) (Fin n) R) = 0 := by
  rw [circulantEmbed_def, circulantEmbedVec_zero, circulant_zero]

@[simp]
theorem circulantEmbed_one {R : Type*} [Zero R] [One R] (n : ℕ) :
    circulantEmbed (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact i.elim0
  · have : NeZero n := ⟨hn.ne'⟩
    have : NeZero (2 * n) := ⟨by omega⟩
    rw [circulantEmbed_def, circulantEmbedVec_one, circulant_single_one]

/-- Additivity of `Matrix.circulantEmbed`. -/
theorem circulantEmbed_add {R : Type*} [AddZeroClass R] {n : ℕ} (T₁ T₂ : Matrix (Fin n) (Fin n) R) :
    circulantEmbed (T₁ + T₂) = circulantEmbed T₁ + circulantEmbed T₂ := by
  rw [circulantEmbed_def, circulantEmbedVec_add, circulant_add]; rfl

/-- Scalar homogeneity of `Matrix.circulantEmbed`. -/
theorem circulantEmbed_smul {S R : Type*} [Zero R] [SMulZeroClass S R] {n : ℕ} (s : S)
    (T : Matrix (Fin n) (Fin n) R) : circulantEmbed (s • T) = s • circulantEmbed T := by
  rw [circulantEmbed_def, circulantEmbedVec_smul, circulant_smul]; rfl

/-- Zero-preserving entrywise maps commute with `Matrix.circulantEmbed`. -/
theorem circulantEmbed_map {R S : Type*} [Zero R] [Zero S] {n : ℕ} (f : R → S) (hf : f 0 = 0)
    (T : Matrix (Fin n) (Fin n) R) :
    (circulantEmbed T).map f = circulantEmbed (T.map f) := by
  rw [circulantEmbed_def, map_circulant,
    show (fun i ↦ f (circulantEmbedVec T i)) = f ∘ circulantEmbedVec T from rfl,
    circulantEmbedVec_map f hf T]
  rfl

/-- On `Matrix.diagToeplitz n c`, `Matrix.circulantEmbed` coincides with
`Matrix.toeplitzCirculant n c`. -/
theorem circulantEmbed_toeplitz {R : Type*} [Zero R] (n : ℕ) (c : ℤ → R) :
    circulantEmbed (diagToeplitz n c) = toeplitzCirculant n c := by
  rw [circulantEmbed_def, circulantEmbedVec_toeplitz]; rfl

private lemma circulantEmbedVec_neg {R : Type*} [Zero R] {n : ℕ} (T : Matrix (Fin n) (Fin n) R)
    (k : Fin (2 * n)) : circulantEmbedVec T (-k) = circulantEmbedVec Tᵀ k := by
  have hk2 := k.isLt
  have h2n : NeZero (2 * n) := ⟨by omega⟩
  by_cases hk0 : (k : ℕ) = 0
  · obtain rfl : k = 0 := Fin.ext hk0
    have hn0 : 0 < n := by omega
    rw [neg_zero, circulantEmbedVec_lt _ hn0, circulantEmbedVec_lt _ hn0, transpose_apply]
    rfl
  · have hneg_val : ((-k : Fin (2 * n)) : ℕ) = 2 * n - (k : ℕ) := by
      rw [Fin.val_neg', Nat.mod_eq_of_lt (by omega)]
    rcases Nat.lt_trichotomy (k : ℕ) n with hlt | heq | hgt
    · have hgt' : n < ((-k : Fin (2 * n)) : ℕ) := by rw [hneg_val]; omega
      rw [circulantEmbedVec_gt _ hgt', circulantEmbedVec_lt _ hlt, transpose_apply]
      exact congrArg (T ⟨0, _⟩) (Fin.ext (by dsimp; rw [hneg_val]; omega))
    · have heq' : ((-k : Fin (2 * n)) : ℕ) = n := by rw [hneg_val]; omega
      rw [circulantEmbedVec_mid _ heq', circulantEmbedVec_mid _ heq]
    · have hlt' : ((-k : Fin (2 * n)) : ℕ) < n := by rw [hneg_val]; omega
      rw [circulantEmbedVec_lt _ hlt', circulantEmbedVec_gt _ hgt, transpose_apply]
      exact congrArg (fun idx ↦ T idx ⟨0, _⟩) (Fin.ext (by dsimp; rw [hneg_val]))

/-- Transposing commutes with `Matrix.circulantEmbed`: `(circulantEmbed T)ᵀ = circulantEmbed Tᵀ`. -/
theorem transpose_circulantEmbed {R : Type*} [Zero R] {n : ℕ} (T : Matrix (Fin n) (Fin n) R) :
    (circulantEmbed T)ᵀ = circulantEmbed Tᵀ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact i.elim0
  · have : NeZero (2 * n) := ⟨by omega⟩
    rw [circulantEmbed_def, transpose_circulant, circulantEmbed_def]
    congr 1; ext k; exact circulantEmbedVec_neg T k

/-- Conjugate transpose commutes with `Matrix.circulantEmbed`:
`(circulantEmbed T)ᴴ = circulantEmbed Tᴴ`. -/
theorem conjTranspose_circulantEmbed {R : Type*} [AddMonoid R] [StarAddMonoid R] {n : ℕ}
    (T : Matrix (Fin n) (Fin n) R) : (circulantEmbed T)ᴴ = circulantEmbed Tᴴ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact i.elim0
  · have : NeZero (2 * n) := ⟨by omega⟩
    rw [circulantEmbed_def, conjTranspose_circulant, circulantEmbed_def]
    congr 1; ext k
    simp only [Pi.star_apply]
    rw [circulantEmbedVec_neg T k, circulantEmbedVec_apply, circulantEmbedVec_apply]
    split_ifs <;> simp [conjTranspose_apply]

/-- Symmetry is preserved by `Matrix.circulantEmbed`. -/
theorem IsSymm.circulantEmbed {R : Type*} [Zero R] {n : ℕ} {T : Matrix (Fin n) (Fin n) R}
    (hT : T.IsSymm) : (Matrix.circulantEmbed T).IsSymm := by
  rw [IsSymm, transpose_circulantEmbed, hT]

/-- Hermitianness is preserved by `Matrix.circulantEmbed`. -/
theorem IsHermitian.circulantEmbed {R : Type*} [AddMonoid R] [StarAddMonoid R] {n : ℕ}
    {T : Matrix (Fin n) (Fin n) R} (hT : T.IsHermitian) :
    (Matrix.circulantEmbed T).IsHermitian := by
  rw [IsHermitian, conjTranspose_circulantEmbed, hT]

/-- For a Hermitian matrix `T : Matrix (Fin n) (Fin n) ℂ`, all DFT eigenvalues of its `2n × 2n`
circulant embedding `circulantEmbed T` are real (`im = 0`). -/
theorem IsHermitian.im_sqrt_mul_unitaryDFT1D_mulVec_circulantEmbedVec {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.IsHermitian) (k : Fin (2 * n)) :
    ((Real.sqrt (2 * n) : ℂ) * (unitaryDFT1D (2 * n) *ᵥ circulantEmbedVec T) k).im = 0 := by
  simpa [Nat.cast_mul, Nat.cast_ofNat] using
    isHermitian_circulant_eigenvalue_im_eq_zero hT.circulantEmbed k

/-- Transpose of `Matrix.toeplitzCirculant n c` reverses the kernel `c k ↦ c (-k)`. -/
theorem transpose_toeplitzCirculant {R : Type*} [Zero R] (n : ℕ) (c : ℤ → R) :
    (toeplitzCirculant n c)ᵀ = toeplitzCirculant n (fun k ↦ c (-k)) := by
  rw [← circulantEmbed_toeplitz, transpose_circulantEmbed,
    show (diagToeplitz n c)ᵀ = diagToeplitz n (fun k ↦ c (-k)) by
      ext i j; simp only [transpose_apply, diagToeplitz_apply]; congr 1; ring,
    circulantEmbed_toeplitz]

/-- Conjugate transpose of `Matrix.toeplitzCirculant n c` reverses and conjugates the kernel
`c k ↦ star (c (-k))`. -/
theorem conjTranspose_toeplitzCirculant {R : Type*} [AddMonoid R] [StarAddMonoid R] (n : ℕ)
    (c : ℤ → R) :
    (toeplitzCirculant n c)ᴴ = toeplitzCirculant n (fun k ↦ star (c (-k))) := by
  rw [← circulantEmbed_toeplitz, conjTranspose_circulantEmbed,
    show (diagToeplitz n c)ᴴ = diagToeplitz n (fun k ↦ star (c (-k))) by
      ext i j; simp only [conjTranspose_apply, diagToeplitz_apply]; congr 2; ring,
    circulantEmbed_toeplitz]

/-- Top-left `n × n` block extraction for `Matrix.toeplitzCirculant`. -/
theorem toeplitzCirculant_castLE {R : Type*} [Zero R] (n : ℕ) (c : ℤ → R) (i j : Fin n) :
    toeplitzCirculant n c (Fin.castLE (Nat.le_mul_of_pos_left n zero_lt_two) i)
      (Fin.castLE (Nat.le_mul_of_pos_left n zero_lt_two) j) = diagToeplitz n c i j := by
  rw [toeplitzCirculant_apply, diagToeplitz_apply, toeplitzCirculantVec_apply]
  have hval := fin_two_mul_castLE_sub_castLE i j
  split_ifs at hval with hji
  · have hlt : ((Fin.castLE (Nat.le_mul_of_pos_left n zero_lt_two) i -
        Fin.castLE (Nat.le_mul_of_pos_left n zero_lt_two) j : Fin (2 * n)) : ℕ) < n := by
      have := i.isLt; omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), hval]; congr 1; omega
  · have hlt : ¬ ((Fin.castLE (Nat.le_mul_of_pos_left n zero_lt_two) i -
        Fin.castLE (Nat.le_mul_of_pos_left n zero_lt_two) j : Fin (2 * n)) : ℕ) < n := by
      have := i.isLt; have := j.isLt; omega
    have heq : ((Fin.castLE (Nat.le_mul_of_pos_left n zero_lt_two) i -
        Fin.castLE (Nat.le_mul_of_pos_left n zero_lt_two) j : Fin (2 * n)) : ℕ) ≠ n := by
      have := i.isLt; have := j.isLt; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt), ite_eq_right_iff.mpr (fun h ↦ absurd h heq),
      hval]
    congr 1; omega

/-- Submatrix form of top-left `n × n` block extraction for `Matrix.toeplitzCirculant`. -/
theorem toeplitzCirculant_submatrix_castLE {R : Type*} [Zero R] (n : ℕ) (c : ℤ → R) :
    (toeplitzCirculant n c).submatrix (Fin.castLE (Nat.le_mul_of_pos_left n zero_lt_two))
      (Fin.castLE (Nat.le_mul_of_pos_left n zero_lt_two)) = diagToeplitz n c := by
  ext i j; exact toeplitzCirculant_castLE n c i j

/-- Bottom-right `n × n` block extraction for `Matrix.toeplitzCirculant`. -/
theorem toeplitzCirculant_natAdd {R : Type*} [Zero R] (n : ℕ) (c : ℤ → R) (i j : Fin n) :
    toeplitzCirculant n c ((Fin.natAdd n i).cast (two_mul n).symm)
      ((Fin.natAdd n j).cast (two_mul n).symm) = diagToeplitz n c i j := by
  rw [toeplitzCirculant_apply, fin_two_mul_natAdd_sub_natAdd]
  exact toeplitzCirculant_castLE n c i j

/-- Top-left `n × n` block extraction for `Matrix.circulantEmbed T` when `T` is Toeplitz. -/
theorem IsToeplitz.circulantEmbed_castLE {R : Type*} [Zero R] {n : ℕ}
    {T : Matrix (Fin n) (Fin n) R} (hT : T.IsToeplitz) (i j : Fin n) :
    Matrix.circulantEmbed T (Fin.castLE (Nat.le_mul_of_pos_left n zero_lt_two) i)
      (Fin.castLE (Nat.le_mul_of_pos_left n zero_lt_two) j) = T i j := by
  rcases (isToeplitz_iff_exists_diagToeplitz).mp hT with ⟨c, rfl⟩
  rw [circulantEmbed_toeplitz, toeplitzCirculant_castLE]

/-- Submatrix form of top-left `n × n` block extraction for `Matrix.circulantEmbed T`. -/
theorem IsToeplitz.circulantEmbed_submatrix_castLE {R : Type*} [Zero R] {n : ℕ}
    {T : Matrix (Fin n) (Fin n) R} (hT : T.IsToeplitz) :
    (Matrix.circulantEmbed T).submatrix (Fin.castLE (Nat.le_mul_of_pos_left n zero_lt_two))
      (Fin.castLE (Nat.le_mul_of_pos_left n zero_lt_two)) = T := by
  ext i j; exact hT.circulantEmbed_castLE i j

/-- Bottom-right `n × n` block extraction for `Matrix.circulantEmbed T` when `T` is Toeplitz. -/
theorem IsToeplitz.circulantEmbed_natAdd {R : Type*} [Zero R] {n : ℕ}
    {T : Matrix (Fin n) (Fin n) R} (hT : T.IsToeplitz) (i j : Fin n) :
    Matrix.circulantEmbed T ((Fin.natAdd n i).cast (two_mul n).symm)
      ((Fin.natAdd n j).cast (two_mul n).symm) = T i j := by
  rcases (isToeplitz_iff_exists_diagToeplitz).mp hT with ⟨c, rfl⟩
  rw [circulantEmbed_toeplitz, toeplitzCirculant_natAdd]

/-- Top-left `n × n` block extraction via `Fin.castAdd` for `Matrix.circulantEmbed T`. -/
theorem IsToeplitz.circulantEmbed_castAdd {R : Type*} [Zero R] {n : ℕ}
    {T : Matrix (Fin n) (Fin n) R} (hT : T.IsToeplitz) (i j : Fin n) :
    Matrix.circulantEmbed T ((Fin.castAdd n i).cast (two_mul n).symm)
      ((Fin.castAdd n j).cast (two_mul n).symm) = T i j :=
  hT.circulantEmbed_castLE i j

/-- Off-diagonal block symmetry of any `2n × 2n` circulant matrix: the top-right `n × n` block
equals the bottom-left `n × n` block. -/
theorem circulant_castAdd_natAdd_eq_natAdd_castAdd {R : Type*} {n : ℕ} (v : Fin (2 * n) → R)
    (i j : Fin n) :
    circulant v ((Fin.castAdd n i).cast (two_mul n).symm)
        ((Fin.natAdd n j).cast (two_mul n).symm) =
      circulant v ((Fin.natAdd n i).cast (two_mul n).symm)
        ((Fin.castAdd n j).cast (two_mul n).symm) := by
  have h2n : NeZero (2 * n) := ⟨by have := i.isLt; omega⟩
  simp only [circulant_apply]
  congr 1
  apply Fin.ext
  simp only [Fin.val_sub, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
  have hi := i.isLt; have hj := j.isLt
  rw [show 2 * n - j.1 + (n + i.1) = (2 * n - (n + j.1) + i.1) + 2 * n * 1 by omega,
    Nat.add_mul_mod_self_left]

end ToeplitzCirculantEmbedding

/-! ### Exact Block-Embedding and FFT Toeplitz Matrix-Vector Multiplication -/

section FastToeplitzMatVec

private lemma headFin_mulVec_zeroPadFin_eq_submatrix {R : Type*} [NonUnitalNonAssocSemiring R]
    {n : ℕ} (M : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (x : Fin n → R) :
    headFin n (M *ᵥ zeroPadFin n x) =
      (M.submatrix (Fin.castLE (Nat.le_mul_of_pos_left n zero_lt_two))
        (Fin.castLE (Nat.le_mul_of_pos_left n zero_lt_two))) *ᵥ x := by
  ext i
  rw [headFin_apply, mulVec, dotProduct, sum_fin_two_mul]
  have hzero : ∑ j : Fin n, M (Fin.castLE (Nat.le_mul_of_pos_left n zero_lt_two) i)
      ⟨n + j.1, by omega⟩ * zeroPadFin n x ⟨n + j.1, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [zeroPadFin_ge x (Nat.le_add_right n j.1), mul_zero]
  rw [hzero, add_zero, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [submatrix_apply, zeroPadFin_castLE]

/-- Exact block-embedding identity for `Matrix.diagToeplitz n c`:
`headFin n (toeplitzCirculant n c *ᵥ zeroPadFin n x) = diagToeplitz n c *ᵥ x`. -/
theorem headFin_toeplitzCirculant_mulVec_zeroPadFin {R : Type*} [NonUnitalNonAssocSemiring R]
    (n : ℕ) (c : ℤ → R) (x : Fin n → R) :
    headFin n (toeplitzCirculant n c *ᵥ zeroPadFin n x) = diagToeplitz n c *ᵥ x := by
  rw [headFin_mulVec_zeroPadFin_eq_submatrix, toeplitzCirculant_submatrix_castLE]

/-- Exact block-embedding identity for any Toeplitz matrix `T`:
`headFin n (circulantEmbed T *ᵥ zeroPadFin n x) = T *ᵥ x`. -/
theorem headFin_circulantEmbed_mulVec_zeroPadFin {R : Type*} [NonUnitalNonAssocSemiring R]
    {n : ℕ} {T : Matrix (Fin n) (Fin n) R} (hT : T.IsToeplitz) (x : Fin n → R) :
    headFin n (circulantEmbed T *ᵥ zeroPadFin n x) = T *ᵥ x := by
  rw [headFin_mulVec_zeroPadFin_eq_submatrix, hT.circulantEmbed_submatrix_castLE]

/-- Exact transpose block-embedding identity for any Toeplitz matrix `T`:
`headFin n ((circulantEmbed T)ᵀ *ᵥ zeroPadFin n x) = Tᵀ *ᵥ x`. -/
theorem headFin_transpose_circulantEmbed_mulVec_zeroPadFin {R : Type*}
    [NonUnitalNonAssocSemiring R] {n : ℕ} {T : Matrix (Fin n) (Fin n) R} (hT : T.IsToeplitz)
    (x : Fin n → R) :
    headFin n ((circulantEmbed T)ᵀ *ᵥ zeroPadFin n x) = Tᵀ *ᵥ x := by
  rw [transpose_circulantEmbed]
  exact headFin_circulantEmbed_mulVec_zeroPadFin hT.transpose x

/-- Exact conjugate-transpose block-embedding identity for any Toeplitz matrix `T`:
`headFin n ((circulantEmbed T)ᴴ *ᵥ zeroPadFin n x) = Tᴴ *ᵥ x`. -/
theorem headFin_conjTranspose_circulantEmbed_mulVec_zeroPadFin {R : Type*}
    [NonUnitalNonAssocSemiring R] [StarAddMonoid R] {n : ℕ} {T : Matrix (Fin n) (Fin n) R}
    (hT : T.IsToeplitz) (x : Fin n → R) :
    headFin n ((circulantEmbed T)ᴴ *ᵥ zeroPadFin n x) = Tᴴ *ᵥ x := by
  rw [conjTranspose_circulantEmbed]
  exact headFin_circulantEmbed_mulVec_zeroPadFin hT.conjTranspose x

private lemma circulant_mulVec_eq_conjTranspose_unitaryDFT1D {n : ℕ} (v x : Fin n → ℂ) :
    circulant v *ᵥ x = (unitaryDFT1D n)ᴴ *ᵥ
      (fun k ↦ (Real.sqrt n : ℂ) * (unitaryDFT1D n *ᵥ v) k * (unitaryDFT1D n *ᵥ x) k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact i.elim0
  · have : NeZero n := ⟨hn.ne'⟩
    rw [← unitaryDFT1D_mulVec_circulant_mulVec, mulVec_mulVec, conjTranspose_mul_unitaryDFT1D,
      one_mulVec]

private lemma sqrt_two_mul_cast (n : ℕ) :
    (Real.sqrt ((2 * n : ℕ) : ℝ) : ℂ) = (Real.sqrt (2 * (n : ℝ)) : ℂ) := by
  push_cast; rfl

/-- **Fast FFT Toeplitz matrix-vector product** for `Matrix.diagToeplitz n c` over `ℂ`. -/
theorem toeplitz_mulVec_eq_headFin_unitaryDFT1D (n : ℕ) (c : ℤ → ℂ) (x : Fin n → ℂ) :
    diagToeplitz n c *ᵥ x = headFin n ((unitaryDFT1D (2 * n))ᴴ *ᵥ
      (fun k ↦ (Real.sqrt (2 * n) : ℂ) * (unitaryDFT1D (2 * n) *ᵥ toeplitzCirculantVec n c) k *
        (unitaryDFT1D (2 * n) *ᵥ zeroPadFin n x) k)) := by
  rw [← headFin_toeplitzCirculant_mulVec_zeroPadFin n c x, toeplitzCirculant_def,
    circulant_mulVec_eq_conjTranspose_unitaryDFT1D, sqrt_two_mul_cast]

/-- **Fast FFT Toeplitz matrix-vector product** for any Toeplitz matrix `T` over `ℂ` via
`Matrix.unitaryDFT1D (2 * n)`. -/
theorem IsToeplitz.mulVec_eq_headFin_unitaryDFT1D {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsToeplitz) (x : Fin n → ℂ) :
    T *ᵥ x = headFin n ((unitaryDFT1D (2 * n))ᴴ *ᵥ
      (fun k ↦ (Real.sqrt (2 * n) : ℂ) * (unitaryDFT1D (2 * n) *ᵥ circulantEmbedVec T) k *
        (unitaryDFT1D (2 * n) *ᵥ zeroPadFin n x) k)) := by
  rw [← headFin_circulantEmbed_mulVec_zeroPadFin hT x, circulantEmbed_def,
    circulant_mulVec_eq_conjTranspose_unitaryDFT1D, sqrt_two_mul_cast]

/-- **Fast FFT Toeplitz transpose matrix-vector product** `Tᵀ *ᵥ x` over `ℂ`, reusing the DFT of
`circulantEmbedVec T` at negated frequencies `-k`. -/
theorem IsToeplitz.transpose_mulVec_eq_headFin_unitaryDFT1D {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsToeplitz) (x : Fin n → ℂ) :
    Tᵀ *ᵥ x = headFin n ((unitaryDFT1D (2 * n))ᴴ *ᵥ
      (fun k ↦ (Real.sqrt (2 * n) : ℂ) * (unitaryDFT1D (2 * n) *ᵥ circulantEmbedVec T) (-k) *
        (unitaryDFT1D (2 * n) *ᵥ zeroPadFin n x) k)) := by
  rw [← headFin_transpose_circulantEmbed_mulVec_zeroPadFin hT x, circulantEmbed_def,
    transpose_circulant_eq_conjTranspose_mul_diagonal, Matrix.mul_assoc, ← mulVec_mulVec,
    ← mulVec_mulVec]
  congr 2; ext k; simp only [mulVec_diagonal, sqrt_two_mul_cast, mul_assoc]

/-- **Fast FFT Toeplitz conjugate-transpose matrix-vector product** `Tᴴ *ᵥ x` over `ℂ`, reusing the
conjugated DFT eigenvalues of `circulantEmbedVec T`. -/
theorem IsToeplitz.conjTranspose_mulVec_eq_headFin_unitaryDFT1D {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.IsToeplitz) (x : Fin n → ℂ) :
    Tᴴ *ᵥ x = headFin n ((unitaryDFT1D (2 * n))ᴴ *ᵥ
      (fun k ↦ star ((Real.sqrt (2 * n) : ℂ) * (unitaryDFT1D (2 * n) *ᵥ circulantEmbedVec T) k) *
        (unitaryDFT1D (2 * n) *ᵥ zeroPadFin n x) k)) := by
  rw [← headFin_conjTranspose_circulantEmbed_mulVec_zeroPadFin hT x, circulantEmbed_def,
    conjTranspose_circulant_eq_conjTranspose_mul_diagonal, Matrix.mul_assoc, ← mulVec_mulVec,
    ← mulVec_mulVec]
  congr 2; ext k; simp only [mulVec_diagonal, sqrt_two_mul_cast]

/-- **Fast FFT Toeplitz matrix-vector product** `T *ᵥ x` over `ℂ` using `Matrix.posDFTMatrix`. -/
theorem IsToeplitz.mulVec_eq_headFin_posDFTMatrix {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsToeplitz) (x : Fin n → ℂ) :
    T *ᵥ x = headFin n ((posDFTMatrix (2 * n))ᴴ *ᵥ
      (fun k ↦ (Real.sqrt (2 * n) : ℂ) * (posDFTMatrix (2 * n) *ᵥ circulantEmbedVec T) k *
        (posDFTMatrix (2 * n) *ᵥ zeroPadFin n x) k)) := by
  rw [← headFin_circulantEmbed_mulVec_zeroPadFin hT x, circulantEmbed_def,
    circulant_eq_conjTranspose_mul_diagonal_mul_posDFTMatrix, Matrix.mul_assoc, ← mulVec_mulVec,
    ← mulVec_mulVec]
  congr 2; ext k; simp only [mulVec_diagonal, sqrt_two_mul_cast, mul_assoc]

/-- **Fast FFT Toeplitz conjugate-transpose matrix-vector product** `Tᴴ *ᵥ x` over `ℂ` using
`Matrix.posDFTMatrix`. -/
theorem IsToeplitz.conjTranspose_mulVec_eq_headFin_posDFTMatrix {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.IsToeplitz) (x : Fin n → ℂ) :
    Tᴴ *ᵥ x = headFin n ((posDFTMatrix (2 * n))ᴴ *ᵥ
      (fun k ↦ star ((Real.sqrt (2 * n) : ℂ) * (posDFTMatrix (2 * n) *ᵥ circulantEmbedVec T) k) *
        (posDFTMatrix (2 * n) *ᵥ zeroPadFin n x) k)) := by
  rw [← headFin_conjTranspose_circulantEmbed_mulVec_zeroPadFin hT x, circulantEmbed_def,
    conjTranspose_circulant_eq_conjTranspose_mul_diagonal_posDFTMatrix, Matrix.mul_assoc,
    ← mulVec_mulVec, ← mulVec_mulVec]
  congr 2; ext k; simp only [mulVec_diagonal, sqrt_two_mul_cast]

/-- Real Toeplitz matrix-vector product embedded into `ℂ` via `Matrix.unitaryDFT1D (2 * n)`. -/
theorem IsToeplitz.map_ofReal_mulVec_eq_headFin_unitaryDFT1D {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsToeplitz) (x : Fin n → ℝ) :
    (fun i ↦ ((T *ᵥ x) i : ℂ)) = headFin n ((unitaryDFT1D (2 * n))ᴴ *ᵥ
      (fun k ↦ (Real.sqrt (2 * n) : ℂ) *
        (unitaryDFT1D (2 * n) *ᵥ (Complex.ofReal ∘ circulantEmbedVec T)) k *
        (unitaryDFT1D (2 * n) *ᵥ (Complex.ofReal ∘ zeroPadFin n x)) k)) := by
  have hTC : (T.map Complex.ofReal).IsToeplitz :=
    fun i₁ j₁ i₂ j₂ h ↦ by simp [Matrix.map_apply, hT i₁ j₁ i₂ j₂ h]
  have hvec : (fun i ↦ ((T *ᵥ x) i : ℂ)) = T.map Complex.ofReal *ᵥ (Complex.ofReal ∘ x) := by
    ext i; simp [mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  have h1 := hTC.mulVec_eq_headFin_unitaryDFT1D (Complex.ofReal ∘ x)
  rw [← circulantEmbedVec_map Complex.ofReal Complex.ofReal_zero T,
    ← zeroPadFin_map n Complex.ofReal Complex.ofReal_zero x] at h1
  exact hvec.trans h1

end FastToeplitzMatVec

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive nontrivial `Fin 3` witness for circulant matrices, unitary DFT diagonalization,
and exact determinant / invertibility. -/
theorem exists_nontrivial_circulant_diag :
    ∃ M : Matrix (Fin 3) (Fin 3) ℂ,
      M ≠ 0 ∧ (∀ c : ℂ, M ≠ c • 1) ∧ IsUnit M ∧
        (∃ v : Fin 3 → ℂ, M = circulant v) ∧
        (∃ lam : Fin 3 → ℂ, M = (unitaryDFT1D 3)ᴴ * diagonal lam * unitaryDFT1D 3) := by
  let v : Fin 3 → ℂ := ![1, 2, 3]
  let M : Matrix (Fin 3) (Fin 3) ℂ := circulant v
  have hm1 : (-1 : Fin 3) = 2 := by decide
  have hm2 : (-2 : Fin 3) = 1 := by decide
  have hdet : M.det = 18 := by
    simp [M, v, Matrix.det_fin_three, circulant_apply, hm1, hm2]
    norm_num
  refine ⟨M, ?_, ?_, M.isUnit_iff_isUnit_det.mpr (by rw [hdet]; norm_num), ⟨v, rfl⟩,
    ⟨_, circulant_eq_conjTranspose_mul_diagonal_mul_unitaryDFT1D v⟩⟩
  · intro h0; have h := congrFun (congrFun h0 0) 0; simp [M, v] at h
  · intro c hc; have h := congrFun (congrFun hc 1) 0
    have hne : (1 : Fin 3) ≠ 0 := by decide
    simp [M, v, hne] at h

/-- Negative `Fin 2` witness: a nonzero matrix that is neither circulant nor diagonalized by
`Matrix.unitaryDFT1D 2`. -/
theorem exists_not_circulant_diag :
    ∃ M : Matrix (Fin 2) (Fin 2) ℂ,
      M ≠ 0 ∧ ¬ (∃ v : Fin 2 → ℂ, M = circulant v) ∧
        ¬ (∃ lam : Fin 2 → ℂ, M = (unitaryDFT1D 2)ᴴ * diagonal lam * unitaryDFT1D 2) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)
  have hnot_circ : ¬ (∃ v : Fin 2 → ℂ, M = circulant v) := by
    rintro ⟨v, hv⟩
    have h0 := congrFun (congrFun hv 0) 0
    have h1 := congrFun (congrFun hv 1) 1
    simp [M, single] at h0 h1
    exact zero_ne_one (h1.trans h0.symm)
  refine ⟨M, ?_, hnot_circ, fun hdiag ↦
    hnot_circ ((exists_circulant_iff_exists_diagonal_unitaryDFT1D M).mpr hdiag)⟩
  intro h0; have h := congrFun (congrFun h0 0) 0; simp [M, single] at h

/-- Positive `Fin 2` witness for `toeplitzCirculant`, `circulantEmbed`, and head-truncated matvec
with explicit nonzero tail entries demonstrating why `headFin 2` and `2 * n` padding are needed. -/
theorem toeplitzCirculant_fin_two_witness :
    let c : ℤ → ℂ := fun | 0 => 2 | 1 => 1 | -1 => 3 | _ => 0
    let T : Matrix (Fin 2) (Fin 2) ℂ := diagToeplitz 2 c
    let x : Fin 2 → ℂ := ![1, 2]
    T.IsToeplitz ∧ T ≠ 0 ∧ ¬ T.IsSymm ∧
      toeplitzCirculantVec 2 c = ![2, 3, 0, 1] ∧
      headFin 2 (circulantEmbed T *ᵥ zeroPadFin 2 x) = T *ᵥ x ∧
      T *ᵥ x = ![4, 7] ∧
      headFin 2 ((circulantEmbed T)ᴴ *ᵥ zeroPadFin 2 x) = Tᴴ *ᵥ x ∧
      (circulantEmbed T *ᵥ zeroPadFin 2 x) 2 = 6 ∧
      (circulantEmbed T *ᵥ zeroPadFin 2 x) 3 = 1 := by
  dsimp only
  let c : ℤ → ℂ := fun | 0 => 2 | 1 => 1 | -1 => 3 | _ => 0
  let T : Matrix (Fin 2) (Fin 2) ℂ := diagToeplitz 2 c
  let x : Fin 2 → ℂ := ![1, 2]
  have hT : T.IsToeplitz := isToeplitz_diagToeplitz 2 c
  have hvec : toeplitzCirculantVec 2 c = ![2, 3, 0, 1] := by
    ext k; fin_cases k <;> simp [c]
  have hmul : T *ᵥ x = ![4, 7] := by
    ext i; fin_cases i <;> simp [T, x, c, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have htail2 : (circulantEmbed T *ᵥ zeroPadFin 2 x) 2 = 6 := by
    rw [circulantEmbed_toeplitz, toeplitzCirculant_def, hvec, mulVec, dotProduct, Fin.sum_univ_four]
    simp [x, zeroPadFin_apply]; norm_num
  have htail3 : (circulantEmbed T *ᵥ zeroPadFin 2 x) 3 = 1 := by
    rw [circulantEmbed_toeplitz, toeplitzCirculant_def, hvec, mulVec, dotProduct, Fin.sum_univ_four]
    simp [x, zeroPadFin_apply]
  refine ⟨hT, ?_, ?_, hvec, headFin_circulantEmbed_mulVec_zeroPadFin hT x, hmul,
    headFin_conjTranspose_circulantEmbed_mulVec_zeroPadFin hT x, htail2, htail3⟩
  · intro h0; have h := congrFun (congrFun h0 0) 0; simp at h
  · intro hs; have h := congrFun (congrFun hs 0) 1; simp at h

/-- Sharpness witness: dropping `IsToeplitz` breaks `circulantEmbed` matvec, since a nonzero
non-Toeplitz matrix supported off row `0` and column `0` embeds to `0`. -/
theorem exists_not_isToeplitz_circulantEmbed_ne :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      ¬ A.IsToeplitz ∧ A ≠ 0 ∧ circulantEmbed A = 0 ∧
        ∃ x : Fin 2 → ℂ, headFin 2 (circulantEmbed A *ᵥ zeroPadFin 2 x) ≠ A *ᵥ x := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := single (1 : Fin 2) (1 : Fin 2) (1 : ℂ)
  have hnotT : ¬ A.IsToeplitz := by
    intro hT
    have h := hT 0 0 1 1 rfl
    simp [A, single] at h
  have hemb0 : circulantEmbed A = 0 := by
    rw [circulantEmbed_def, show circulantEmbedVec A = 0 from by
      ext k; fin_cases k <;> simp [A, single, circulantEmbedVec_apply], circulant_zero]
  refine ⟨A, hnotT, ?_, hemb0, ![0, 1], ?_⟩
  · intro h0; have h := congrFun (congrFun h0 1) 1; simp [A, single] at h
  · intro heq
    have h1 := congrFun heq 1
    rw [hemb0] at h1
    simp [A, single, mulVec, dotProduct] at h1

end Witnesses

end Matrix
