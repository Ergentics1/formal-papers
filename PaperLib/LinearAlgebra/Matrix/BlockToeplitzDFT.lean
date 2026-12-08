/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT.Basic
public import PaperLib.LinearAlgebra.Matrix.TwistedCirculant

/-!
# Rectangular Block-Diagonal Matrices, Kronecker DFT, and Block-Toeplitz FFT Matvecs

Rectangular block-diagonal matrices (`Matrix.blockDiagRect`), Kronecker DFT block-diagonalization
of rectangular block-circulant matrices, forward and adjoint FFT matrix-vector products for complex
and real block-Toeplitz matrices using one precomputed frequency array, and finite non-vacuity and
sharpness witnesses. Builds on `PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT.Basic`.

## Main declarations

1. **Rectangular block-diagonal**: `Matrix.blockDiagRect`, `Matrix.blockDiagRect_eq_blockDiagLeft`,
   `Matrix.blockDiagRect_conjTranspose`, `Matrix.blockDiagRect_mul`, `Matrix.blockDiagRect_mulVec`.
2. **Fourier frequency blocks & Kronecker DFT**: `Matrix.blockCirculantFreq`,
   `Matrix.blockCirculantFreq_eq_sqrt_smul_sum`, `Matrix.blockCirculantFreq_conjTranspose_neg`,
   `Matrix.posDFTMatrix_kronecker_one_mul_blockCirculant_mul_conjTranspose`,
   `Matrix.blockCirculant_eq_conjTranspose_posDFTMatrix_mul_blockDiagRect`,
   `Matrix.conjTranspose_blockCirculant_eq_conjTranspose_posDFTMatrix_mul_blockDiagRect`.
3. **FFT matvecs**: `Matrix.mulVec_blockCirculant_eq_fft`,
   `Matrix.conjTranspose_mulVec_blockCirculant_eq_fft`,
   `Matrix.mulVec_blockToeplitz_complex_eq_fft`,
   `Matrix.conjTranspose_mulVec_blockToeplitz_complex_eq_fft`,
   `Matrix.mulVec_blockToeplitz_real_eq_fft`,
   `Matrix.conjTranspose_mulVec_blockToeplitz_real_eq_fft`,
   and `Matrix.transpose_mulVec_blockToeplitz_real_eq_fft`.
4. **Witnesses**: `Matrix.exists_blockToeplitz_not_mul_witness_fin2`,
   `Matrix.blockToeplitz_fin2_fin2_fft_witness`.
-/

@[expose] public section

open scoped BigOperators Kronecker

namespace Matrix

/-! ### 1. Rectangular block-diagonal matrices -/

section BlockDiagRect

/-- Rectangular block-diagonal matrix `Matrix (ι × α) (ι × β) R`. -/
def blockDiagRect {ι α β R : Type*} [DecidableEq ι] [Zero R] (B : ι → Matrix α β R) :
    Matrix (ι × α) (ι × β) R :=
  Matrix.of fun p q ↦ if p.1 = q.1 then B p.1 p.2 q.2 else 0

theorem blockDiagRect_def {ι α β R : Type*} [DecidableEq ι] [Zero R] (B : ι → Matrix α β R) :
    blockDiagRect B = Matrix.of fun p q ↦ if p.1 = q.1 then B p.1 p.2 q.2 else 0 := rfl

@[simp, grind =]
theorem blockDiagRect_apply {ι α β R : Type*} [DecidableEq ι] [Zero R]
    (B : ι → Matrix α β R) (i j : ι) (a : α) (b : β) :
    blockDiagRect B (i, a) (j, b) = if i = j then B i a b else 0 := rfl

/-- When blocks are square (`α = β`), `blockDiagRect` coincides with `Matrix.blockDiagLeft`. -/
theorem blockDiagRect_eq_blockDiagLeft {ι α R : Type*} [DecidableEq ι] [Zero R]
    (B : ι → Matrix α α R) : blockDiagRect B = blockDiagLeft B := by
  ext ⟨i, a⟩ ⟨j, b⟩; rw [blockDiagRect_apply, blockDiagLeft_apply]

@[simp]
theorem blockDiagRect_zero {ι α β R : Type*} [DecidableEq ι] [Zero R] :
    blockDiagRect (fun _ : ι ↦ (0 : Matrix α β R)) = 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp [blockDiagRect_apply]

@[simp]
theorem blockDiagRect_one {ι α R : Type*} [DecidableEq ι] [DecidableEq α] [Zero R] [One R] :
    blockDiagRect (fun _ : ι ↦ (1 : Matrix α α R)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [blockDiagRect_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hij : i = j
  · subst hij; by_cases hab : a = b <;> simp [hab]
  · simp [hij]

/-- Blockwise additivity of `blockDiagRect`. -/
theorem blockDiagRect_add {ι α β R : Type*} [DecidableEq ι] [AddZeroClass R]
    (B C : ι → Matrix α β R) :
    blockDiagRect (fun i ↦ B i + C i) = blockDiagRect B + blockDiagRect C := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp only [blockDiagRect_apply, Matrix.add_apply]; split_ifs <;> simp

/-- Blockwise negation compatibility of `blockDiagRect`. -/
theorem blockDiagRect_neg {ι α β R : Type*} [DecidableEq ι] [NegZeroClass R]
    (B : ι → Matrix α β R) :
    blockDiagRect (fun i ↦ -B i) = -blockDiagRect B := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp only [blockDiagRect_apply, Matrix.neg_apply]; split_ifs <;> simp

/-- Blockwise subtraction compatibility of `blockDiagRect`. -/
theorem blockDiagRect_sub {ι α β R : Type*} [DecidableEq ι] [SubNegZeroMonoid R]
    (B C : ι → Matrix α β R) :
    blockDiagRect (fun i ↦ B i - C i) = blockDiagRect B - blockDiagRect C := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp only [blockDiagRect_apply, Matrix.sub_apply]; split_ifs <;> simp

/-- Blockwise scalar-multiplication compatibility of `blockDiagRect`. -/
theorem blockDiagRect_smul {ι α β R S : Type*} [DecidableEq ι] [Zero R] [SMulZeroClass S R]
    (s : S) (B : ι → Matrix α β R) :
    blockDiagRect (fun i ↦ s • B i) = s • blockDiagRect B := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp only [blockDiagRect_apply, Matrix.smul_apply]; split_ifs <;> simp

@[simp]
theorem blockDiagRect_transpose {ι α β R : Type*} [DecidableEq ι] [Zero R]
    (B : ι → Matrix α β R) :
    (blockDiagRect B)ᵀ = blockDiagRect (fun i ↦ (B i)ᵀ) := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp only [Matrix.transpose_apply, blockDiagRect_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Conjugate transpose of `blockDiagRect B` is `blockDiagRect` of `(B i)ᴴ`. -/
@[simp]
theorem blockDiagRect_conjTranspose {ι α β R : Type*} [DecidableEq ι] [AddMonoid R]
    [StarAddMonoid R] (B : ι → Matrix α β R) :
    (blockDiagRect B)ᴴ = blockDiagRect (fun i ↦ (B i)ᴴ) := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp only [Matrix.conjTranspose_apply, blockDiagRect_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Entrywise map compatibility of `blockDiagRect` for zero-preserving maps. -/
theorem blockDiagRect_map {ι α β R S : Type*} [DecidableEq ι] [Zero R] [Zero S]
    (B : ι → Matrix α β R) {f : R → S} (hf : f 0 = 0) :
    (blockDiagRect B).map f = blockDiagRect (fun i ↦ (B i).map f) := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp only [Matrix.map_apply, blockDiagRect_apply]; split_ifs <;> simp [hf]

/-- Blockwise multiplication of two compatible `blockDiagRect` matrices. -/
@[simp]
theorem blockDiagRect_mul {ι α β γ R : Type*} [DecidableEq ι] [Fintype ι] [Fintype β]
    [NonUnitalNonAssocSemiring R] (B : ι → Matrix α β R) (C : ι → Matrix β γ R) :
    blockDiagRect B * blockDiagRect C = blockDiagRect (fun i ↦ B i * C i) := by
  ext ⟨i, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagRect_apply, Finset.sum_eq_single i]
  · simp only [blockDiagRect_apply, ↓reduceIte]
    split_ifs with hij
    · subst hij; simp [Matrix.mul_apply]
    · simp
  · intro k _ hk; simp [blockDiagRect_apply, hk.symm]
  · exact fun hm ↦ absurd (Finset.mem_univ i) hm

/-- Action of `blockDiagRect B` on a block vector evaluates blockwise `B i *ᵥ (x (i, ·))`. -/
theorem blockDiagRect_mulVec {ι α β R : Type*} [DecidableEq ι] [Fintype ι] [Fintype β]
    [NonUnitalNonAssocSemiring R] (B : ι → Matrix α β R) (x : ι × β → R) (i : ι) (a : α) :
    (blockDiagRect B *ᵥ x) (i, a) = (B i *ᵥ fun b ↦ x (i, b)) a := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp [Matrix.mulVec, dotProduct, blockDiagRect_apply]
  · intro k _ hk; simp [blockDiagRect_apply, hk.symm]
  · exact fun hm ↦ absurd (Finset.mem_univ i) hm

end BlockDiagRect

/-! ### 2. Kronecker DFT block-diagonalization and FFT forward/adjoint matvecs -/

section KroneckerDFT

/-- The `k`-th Fourier frequency block `∑ d : Fin N, exp(2πi k d / N) • B d`. -/
noncomputable def blockCirculantFreq {N : ℕ} {α β : Type*} (B : Fin N → Matrix α β ℂ)
    (k : Fin N) : Matrix α β ℂ :=
  ∑ d : Fin N, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N : ℂ)) • B d

theorem blockCirculantFreq_def {N : ℕ} {α β : Type*} (B : Fin N → Matrix α β ℂ) (k : Fin N) :
    blockCirculantFreq B k =
      ∑ d : Fin N, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N : ℂ)) • B d :=
  rfl

@[simp, grind =]
theorem blockCirculantFreq_apply {N : ℕ} {α β : Type*} (B : Fin N → Matrix α β ℂ)
    (k : Fin N) (a : α) (c : β) :
    blockCirculantFreq B k a c =
      ∑ d : Fin N,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N : ℂ)) * B d a c := by
  rw [blockCirculantFreq_def, Matrix.sum_apply]; rfl

/-- Expression of `blockCirculantFreq B k` in terms of `posDFTMatrix N`. -/
theorem blockCirculantFreq_eq_sqrt_smul_sum {N : ℕ} {α β : Type*}
    (B : Fin N → Matrix α β ℂ) (k : Fin N) :
    blockCirculantFreq B k = (Real.sqrt N : ℂ) • ∑ d : Fin N, posDFTMatrix N k d • B d := by
  have hsqrt_ne : (Real.sqrt N : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Fin.pos k)))
  rw [blockCirculantFreq_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [smul_smul, posDFTMatrix_apply, mul_inv_cancel_left₀ hsqrt_ne]

/-- Entrywise formula for `blockCirculantFreq B k` as `√N` times the `posDFTMatrix N` transform. -/
theorem blockCirculantFreq_apply_eq_sqrt_mul_posDFTMatrix_mulVec {N : ℕ} {α β : Type*}
    (B : Fin N → Matrix α β ℂ) (k : Fin N) (a : α) (c : β) :
    blockCirculantFreq B k a c =
      (Real.sqrt N : ℂ) * (posDFTMatrix N *ᵥ fun d ↦ B d a c) k := by
  rw [blockCirculantFreq_eq_sqrt_smul_sum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct]; rfl

private lemma exp_two_pi_I_neg_fin {N : ℕ} (k d : Fin N) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((-d : Fin N) : ℂ) / (N : ℂ)) =
      starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N : ℂ))) := by
  have hNpos : 0 < N := Fin.pos d
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  rw [← Complex.exp_conj, show starRingEnd ℂ
      (2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N : ℂ)) =
      -(2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N : ℂ)) by
    simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, neg_div]]
  by_cases hd0 : (d : ℕ) = 0
  · have hneg_val : ((-d : Fin N) : ℕ) = 0 := by
      rw [Fin.val_neg' d, hd0, Nat.sub_zero, Nat.mod_self]
    rw [hneg_val, hd0]; simp
  · have hneg : ((-d : Fin N) : ℕ) = N - d := by
      rw [Fin.val_neg' d, Nat.mod_eq_of_lt (by omega)]
    rw [hneg, Nat.cast_sub d.isLt.le,
      show 2 * Real.pi * Complex.I * (k : ℂ) * ((N : ℂ) - (d : ℂ)) / (N : ℂ) =
        ((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          (-(2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N : ℂ))) by
        field_simp [hNne]; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- Adjoint-conjugation symmetry in Fourier space: the frequency blocks of `(blockCirculant B)ᴴ`
are the pointwise block conjugate transposes `(blockCirculantFreq B k)ᴴ`. -/
@[simp]
theorem blockCirculantFreq_conjTranspose_neg {N : ℕ} {α β : Type*}
    (B : Fin N → Matrix α β ℂ) (k : Fin N) :
    blockCirculantFreq (fun d ↦ (B (-d))ᴴ) k = (blockCirculantFreq B k)ᴴ := by
  ext c a
  rw [blockCirculantFreq_apply, Matrix.conjTranspose_apply, blockCirculantFreq_apply,
    RCLike.star_def, map_sum]
  refine (Fintype.sum_equiv (Equiv.neg (Fin N)) _ _ fun d ↦ ?_).symm
  simp only [Equiv.neg_apply, neg_neg, Matrix.conjTranspose_apply, RCLike.star_def, map_mul,
    ← exp_two_pi_I_neg_fin k d]

private lemma posDFTMatrix_apply_add_right {N : ℕ} [NeZero N] (k m d : Fin N) :
    posDFTMatrix N k (m + d) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N : ℂ)) *
        posDFTMatrix N k m := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [posDFTMatrix_apply, posDFTMatrix_apply, mul_left_comm, ← Complex.exp_add]
  congr 1
  by_cases hmd : (m : ℕ) + d < N
  · congr 1
    rw [show ((m + d : Fin N) : ℕ) = (m : ℕ) + d by rw [Fin.val_add, Nat.mod_eq_of_lt hmd],
      Nat.cast_add]; ring
  · have hm := m.isLt; have hd := d.isLt
    rw [show ((m + d : Fin N) : ℕ) = (m : ℕ) + d - N by
        rw [Fin.val_add, Nat.mod_eq_sub_mod (not_lt.mp hmd), Nat.mod_eq_of_lt (by omega)],
      Nat.cast_sub (not_lt.mp hmd), Nat.cast_add]
    have hsplit : 2 * Real.pi * Complex.I * (k : ℂ) * ((m : ℂ) + (d : ℂ) - (N : ℂ)) / (N : ℂ) =
        (2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N : ℂ) +
          2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ)) +
          ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hNne]; push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Entry formula for left multiplication `(M ⊗ₖ 1) * A`. -/
theorem kronecker_one_mul_apply {m n α κ R : Type*} [Fintype n] [Fintype α] [DecidableEq α]
    [Semiring R] (M : Matrix m n R) (A : Matrix (n × α) κ R) (k : m) (a : α) (q : κ) :
    ((M ⊗ₖ (1 : Matrix α α R)) * A) (k, a) q = ∑ j : n, M k j * A (j, a) q := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'; simp [Matrix.one_apply_ne ha'.symm]
  · exact fun hm ↦ absurd (Finset.mem_univ a) hm

/-- Entry formula for right multiplication `A * (M ⊗ₖ 1)`. -/
theorem mul_kronecker_one_apply {m n β κ R : Type*} [Fintype m] [Fintype β] [DecidableEq β]
    [Semiring R] (A : Matrix κ (m × β) R) (M : Matrix m n R) (p : κ) (l : n) (c : β) :
    (A * (M ⊗ₖ (1 : Matrix β β R))) p (l, c) = ∑ r : m, A p (r, c) * M r l := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single c]
  · simp
  · intro c' _ hc'; simp [Matrix.one_apply_ne hc']
  · exact fun hm ↦ absurd (Finset.mem_univ c) hm

/-- **Kronecker DFT block-diagonalization**: `(posDFTMatrix N ⊗ I_α) * blockCirculant B *
((posDFTMatrix N)ᴴ ⊗ I_β) = blockDiagRect (blockCirculantFreq B)`. -/
theorem posDFTMatrix_kronecker_one_mul_blockCirculant_mul_conjTranspose {N : ℕ} [NeZero N]
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (B : Fin N → Matrix α β ℂ) :
    (posDFTMatrix N ⊗ₖ (1 : Matrix α α ℂ)) * blockCirculant B *
        ((posDFTMatrix N)ᴴ ⊗ₖ (1 : Matrix β β ℂ)) =
      blockDiagRect (blockCirculantFreq B) := by
  ext ⟨k, a⟩ ⟨l, c⟩
  rw [mul_kronecker_one_apply, blockDiagRect_apply]
  simp_rw [kronecker_one_mul_apply, blockCirculant_apply]
  have hreidx (m : Fin N) :
      ∑ j : Fin N, posDFTMatrix N k j * B (j - m) a c =
        ∑ d : Fin N, posDFTMatrix N k (m + d) * B d a c :=
    (Fintype.sum_equiv (Equiv.addLeft m) _ _ fun d ↦ by simp).symm
  simp_rw [hreidx, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner (d : Fin N) :
      ∑ m : Fin N, posDFTMatrix N k (m + d) * B d a c * (posDFTMatrix N)ᴴ m l =
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N : ℂ)) * B d a c *
          (posDFTMatrix N * (posDFTMatrix N)ᴴ) k l := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [posDFTMatrix_apply_add_right]; ring
  simp_rw [hinner, posDFTMatrix_mul_conjTranspose_self N, Matrix.one_apply]
  split_ifs with hkl
  · simp [blockCirculantFreq_apply]
  · simp

/-- Inverted Kronecker DFT factorization of `blockCirculant B`. -/
theorem blockCirculant_eq_conjTranspose_posDFTMatrix_mul_blockDiagRect {N : ℕ} [NeZero N]
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (B : Fin N → Matrix α β ℂ) :
    blockCirculant B =
      ((posDFTMatrix N)ᴴ ⊗ₖ (1 : Matrix α α ℂ)) *
        blockDiagRect (blockCirculantFreq B) *
        (posDFTMatrix N ⊗ₖ (1 : Matrix β β ℂ)) := by
  have hleft : ((posDFTMatrix N)ᴴ ⊗ₖ (1 : Matrix α α ℂ)) *
      (posDFTMatrix N ⊗ₖ (1 : Matrix α α ℂ)) = 1 := by
    rw [← mul_kronecker_mul, posDFTMatrix_conjTranspose_mul_self N, Matrix.one_mul,
      one_kronecker_one]
  have hright : ((posDFTMatrix N)ᴴ ⊗ₖ (1 : Matrix β β ℂ)) *
      (posDFTMatrix N ⊗ₖ (1 : Matrix β β ℂ)) = 1 := by
    rw [← mul_kronecker_mul, posDFTMatrix_conjTranspose_mul_self N, Matrix.one_mul,
      one_kronecker_one]
  calc
    blockCirculant B =
        ((posDFTMatrix N)ᴴ ⊗ₖ (1 : Matrix α α ℂ)) *
          ((posDFTMatrix N ⊗ₖ (1 : Matrix α α ℂ)) * blockCirculant B *
            ((posDFTMatrix N)ᴴ ⊗ₖ (1 : Matrix β β ℂ))) *
          (posDFTMatrix N ⊗ₖ (1 : Matrix β β ℂ)) := by
      simp only [Matrix.mul_assoc]
      rw [hright, Matrix.mul_one, ← Matrix.mul_assoc, hleft, Matrix.one_mul]
    _ = ((posDFTMatrix N)ᴴ ⊗ₖ (1 : Matrix α α ℂ)) * blockDiagRect (blockCirculantFreq B) *
          (posDFTMatrix N ⊗ₖ (1 : Matrix β β ℂ)) := by
      rw [posDFTMatrix_kronecker_one_mul_blockCirculant_mul_conjTranspose]

/-- Adjoint Kronecker DFT factorization of `(blockCirculant B)ᴴ`. -/
theorem conjTranspose_blockCirculant_eq_conjTranspose_posDFTMatrix_mul_blockDiagRect {N : ℕ}
    [NeZero N] {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (B : Fin N → Matrix α β ℂ) :
    (blockCirculant B)ᴴ =
      ((posDFTMatrix N)ᴴ ⊗ₖ (1 : Matrix β β ℂ)) *
        blockDiagRect (fun k ↦ (blockCirculantFreq B k)ᴴ) *
        (posDFTMatrix N ⊗ₖ (1 : Matrix α α ℂ)) := by
  rw [conjTranspose_blockCirculant,
    blockCirculant_eq_conjTranspose_posDFTMatrix_mul_blockDiagRect (fun k ↦ (B (-k))ᴴ),
    show blockCirculantFreq (fun k ↦ (B (-k))ᴴ) = fun k ↦ (blockCirculantFreq B k)ᴴ from
      funext (blockCirculantFreq_conjTranspose_neg B)]

end KroneckerDFT

end Matrix

namespace PaperLib.LinearAlgebra.Matrix

open _root_.Matrix

/-- Action of `M ⊗ₖ 1` on a block vector acts componentwise by `M`. -/
theorem kronecker_one_mulVec_apply {m n β R : Type*} [Fintype n] [Fintype β] [DecidableEq β]
    [Semiring R] (M : Matrix m n R) (x : n × β → R) (i : m) (b : β) :
    ((M ⊗ₖ (1 : Matrix β β R)) *ᵥ x) (i, b) = (M *ᵥ fun j ↦ x (j, b)) i := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'; simp [Matrix.one_apply_ne hb'.symm]
  · exact fun hm ↦ absurd (Finset.mem_univ b) hm

end PaperLib.LinearAlgebra.Matrix

namespace Matrix

section KroneckerDFT

/-- Matrix-vector Kronecker FFT form for `blockCirculant B *ᵥ x`. -/
theorem mulVec_blockCirculant_eq_kronecker_fft {N : ℕ} [NeZero N] {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (B : Fin N → Matrix α β ℂ) (x : Fin N × β → ℂ) :
    blockCirculant B *ᵥ x =
      ((posDFTMatrix N)ᴴ ⊗ₖ (1 : Matrix α α ℂ)) *ᵥ
        (blockDiagRect (blockCirculantFreq B) *ᵥ
          ((posDFTMatrix N ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ x)) := by
  rw [blockCirculant_eq_conjTranspose_posDFTMatrix_mul_blockDiagRect,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Componentwise FFT forward matvec formula for `blockCirculant B *ᵥ x`. -/
theorem mulVec_blockCirculant_eq_fft {N : ℕ} [NeZero N] {α β : Type*} [Fintype β]
    (B : Fin N → Matrix α β ℂ) (x : Fin N × β → ℂ) (i : Fin N) (a : α) :
    (blockCirculant B *ᵥ x) (i, a) =
      ((posDFTMatrix N)ᴴ *ᵥ fun k ↦
        (blockCirculantFreq B k *ᵥ fun b ↦
          (posDFTMatrix N *ᵥ fun j ↦ x (j, b)) k) a) i := by
  classical
  let B' : Fin N → Matrix Unit β ℂ := fun d ↦ Matrix.of fun _ b ↦ B d a b
  have hkr := congrFun (mulVec_blockCirculant_eq_kronecker_fft B' x) (i, ())
  rw [PaperLib.LinearAlgebra.Matrix.kronecker_one_mulVec_apply] at hkr
  have hfreq (k : Fin N) (b : β) : blockCirculantFreq B' k () b = blockCirculantFreq B k a b := by
    simp [blockCirculantFreq_apply, B']
  have hmul : (blockCirculant B *ᵥ x) (i, a) = (blockCirculant B' *ᵥ x) (i, ()) := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockCirculant_apply, B']
  rw [hmul, hkr]
  congr 1; ext k
  rw [blockDiagRect_mulVec, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hfreq k b, PaperLib.LinearAlgebra.Matrix.kronecker_one_mulVec_apply]

/-- Matrix-vector Kronecker FFT form for `(blockCirculant B)ᴴ *ᵥ y`. -/
theorem conjTranspose_mulVec_blockCirculant_eq_kronecker_fft {N : ℕ} [NeZero N] {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (B : Fin N → Matrix α β ℂ) (y : Fin N × α → ℂ) :
    (blockCirculant B)ᴴ *ᵥ y =
      ((posDFTMatrix N)ᴴ ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ
        (blockDiagRect (fun k ↦ (blockCirculantFreq B k)ᴴ) *ᵥ
          ((posDFTMatrix N ⊗ₖ (1 : Matrix α α ℂ)) *ᵥ y)) := by
  rw [conjTranspose_blockCirculant_eq_conjTranspose_posDFTMatrix_mul_blockDiagRect,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Componentwise FFT adjoint matvec formula for `(blockCirculant B)ᴴ *ᵥ y`. -/
theorem conjTranspose_mulVec_blockCirculant_eq_fft {N : ℕ} [NeZero N] {α β : Type*} [Fintype α]
    (B : Fin N → Matrix α β ℂ) (y : Fin N × α → ℂ) (j : Fin N) (b : β) :
    ((blockCirculant B)ᴴ *ᵥ y) (j, b) =
      ((posDFTMatrix N)ᴴ *ᵥ fun k ↦
        ((blockCirculantFreq B k)ᴴ *ᵥ fun a ↦
          (posDFTMatrix N *ᵥ fun i ↦ y (i, a)) k) b) j := by
  rw [conjTranspose_blockCirculant]
  have h := mulVec_blockCirculant_eq_fft (fun k ↦ (B (-k))ᴴ) y j b
  simpa only [blockCirculantFreq_conjTranspose_neg] using h

/-- Complex FFT forward matvec for any `IsBlockToeplitz` matrix. -/
theorem mulVec_blockToeplitz_complex_eq_fft {N : ℕ} [NeZero N] {α β : Type*} [Fintype β]
    {T : Matrix (Fin N × α) (Fin N × β) ℂ} (hT : IsBlockToeplitz T)
    (x : Fin N × β → ℂ) (i : Fin N) (a : α) :
    (T *ᵥ x) (i, a) =
      ((posDFTMatrix (2 * N))ᴴ *ᵥ fun k ↦
        (blockCirculantFreq (blockToeplitzEmbedBlocks T) k *ᵥ fun b ↦
          (posDFTMatrix (2 * N) *ᵥ fun q ↦ zeroPadBlock x (q, b)) k) a)
        (Fin.castLE (Nat.le_mul_of_pos_left N two_pos) i) := by
  have : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
  rw [mulVec_blockToeplitz_eq_sub_blockToeplitzEmbed hT x i a, blockToeplitzEmbed_def,
    mulVec_blockCirculant_eq_fft]

/-- Complex FFT adjoint matvec for any `IsBlockToeplitz` matrix via the same
`blockCirculantFreq`. -/
theorem conjTranspose_mulVec_blockToeplitz_complex_eq_fft {N : ℕ} [NeZero N] {α β : Type*}
    [Fintype α] {T : Matrix (Fin N × α) (Fin N × β) ℂ} (hT : IsBlockToeplitz T)
    (y : Fin N × α → ℂ) (j : Fin N) (b : β) :
    (Tᴴ *ᵥ y) (j, b) =
      ((posDFTMatrix (2 * N))ᴴ *ᵥ fun k ↦
        ((blockCirculantFreq (blockToeplitzEmbedBlocks T) k)ᴴ *ᵥ fun a ↦
          (posDFTMatrix (2 * N) *ᵥ fun p ↦ zeroPadBlock y (p, a)) k) b)
        (Fin.castLE (Nat.le_mul_of_pos_left N two_pos) j) := by
  have : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
  rw [conjTranspose_mulVec_blockToeplitz_eq_sub_blockToeplitzEmbed hT y j b, blockToeplitzEmbed_def,
    conjTranspose_mulVec_blockCirculant_eq_fft]

/-- Real block Toeplitz forward FFT matvec via one precomputed `blockCirculantFreq` array. -/
theorem mulVec_blockToeplitz_real_eq_fft {N : ℕ} [NeZero N] {α β : Type*} [Fintype β]
    {T : Matrix (Fin N × α) (Fin N × β) ℝ} (hT : IsBlockToeplitz T)
    (x : Fin N × β → ℝ) (i : Fin N) (a : α) :
    ((T *ᵥ x) (i, a) : ℂ) =
      ((posDFTMatrix (2 * N))ᴴ *ᵥ fun k ↦
        (blockCirculantFreq (fun m ↦ (blockToeplitzEmbedBlocks T m).map Complex.ofReal) k *ᵥ
          fun b ↦ (posDFTMatrix (2 * N) *ᵥ fun q ↦
            zeroPadBlock (fun p ↦ (x p : ℂ)) (q, b)) k) a)
        (Fin.castLE (Nat.le_mul_of_pos_left N two_pos) i) := by
  have hcast : ((T *ᵥ x) (i, a) : ℂ) =
      ((T.map Complex.ofReal) *ᵥ fun p ↦ (x p : ℂ)) (i, a) := by simp [Matrix.mulVec, dotProduct]
  rw [hcast, blockToeplitzEmbedBlocks_map T Complex.ofReal_zero]
  exact mulVec_blockToeplitz_complex_eq_fft (hT.map Complex.ofReal) (fun p ↦ (x p : ℂ)) i a

/-- Real block Toeplitz adjoint FFT matvec `Tᴴ *ᵥ y` via the pointwise block conjugate transposes
of the same precomputed `blockCirculantFreq` array. -/
theorem conjTranspose_mulVec_blockToeplitz_real_eq_fft {N : ℕ} [NeZero N] {α β : Type*} [Fintype α]
    {T : Matrix (Fin N × α) (Fin N × β) ℝ} (hT : IsBlockToeplitz T)
    (y : Fin N × α → ℝ) (j : Fin N) (b : β) :
    ((Tᴴ *ᵥ y) (j, b) : ℂ) =
      ((posDFTMatrix (2 * N))ᴴ *ᵥ fun k ↦
        ((blockCirculantFreq (fun m ↦ (blockToeplitzEmbedBlocks T m).map Complex.ofReal) k)ᴴ *ᵥ
          fun a ↦ (posDFTMatrix (2 * N) *ᵥ fun p ↦
            zeroPadBlock (fun q ↦ (y q : ℂ)) (p, a)) k) b)
        (Fin.castLE (Nat.le_mul_of_pos_left N two_pos) j) := by
  have hTH : (T.map Complex.ofReal)ᴴ = Tᴴ.map Complex.ofReal := by
    ext p q; simp [Matrix.conjTranspose_apply]
  have hcast : ((Tᴴ *ᵥ y) (j, b) : ℂ) =
      ((T.map Complex.ofReal)ᴴ *ᵥ fun q ↦ (y q : ℂ)) (j, b) := by
    rw [hTH]; simp [Matrix.mulVec, dotProduct]
  rw [hcast, blockToeplitzEmbedBlocks_map T Complex.ofReal_zero]
  exact conjTranspose_mulVec_blockToeplitz_complex_eq_fft (hT.map Complex.ofReal)
    (fun q ↦ (y q : ℂ)) j b

/-- Real block Toeplitz transpose FFT matvec `Tᵀ *ᵥ y` via the pointwise block conjugate
transposes of the same precomputed `blockCirculantFreq` array. -/
theorem transpose_mulVec_blockToeplitz_real_eq_fft {N : ℕ} [NeZero N] {α β : Type*} [Fintype α]
    {T : Matrix (Fin N × α) (Fin N × β) ℝ} (hT : IsBlockToeplitz T)
    (y : Fin N × α → ℝ) (j : Fin N) (b : β) :
    ((Tᵀ *ᵥ y) (j, b) : ℂ) =
      ((posDFTMatrix (2 * N))ᴴ *ᵥ fun k ↦
        ((blockCirculantFreq (fun m ↦ (blockToeplitzEmbedBlocks T m).map Complex.ofReal) k)ᴴ *ᵥ
          fun a ↦ (posDFTMatrix (2 * N) *ᵥ fun p ↦
            zeroPadBlock (fun q ↦ (y q : ℂ)) (p, a)) k) b)
        (Fin.castLE (Nat.le_mul_of_pos_left N two_pos) j) := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial T]
  exact conjTranspose_mulVec_blockToeplitz_real_eq_fft hT y j b

end KroneckerDFT

/-! ### 3. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Sharpness witness on `Fin 2 × Unit`: a product of two real Toeplitz matrices need not be
Toeplitz (showing the lower-triangular hypothesis in `IsBlockToeplitz.mul_of_isBlockLowerTriangular`
cannot be dropped). -/
theorem exists_blockToeplitz_not_mul_witness_fin2 :
    ∃ A B : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℝ,
      IsBlockToeplitz A ∧ IsBlockToeplitz B ∧ ¬ IsBlockLowerTriangular A ∧
        ¬ IsBlockToeplitz (A * B) := by
  let A : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℝ :=
    Matrix.of fun p q ↦ if (p.1 : ℕ) = 0 ∧ (q.1 : ℕ) = 1 then 1 else 0
  let B : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℝ :=
    Matrix.of fun p q ↦ if (p.1 : ℕ) = 1 ∧ (q.1 : ℕ) = 0 then 1 else 0
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · intro i₁ j₁ i₂ j₂ _ _ heq
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> simp_all [A]
  · intro i₁ j₁ i₂ j₂ _ _ heq
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> simp_all [B]
  · intro hAL; have h01 := hAL 0 1 () () (by decide); simp [A] at h01
  · intro hAB
    have heq := hAB 0 0 1 1 () () rfl
    have h00 : (A * B) (0, ()) (0, ()) = 1 := by
      simp [A, B, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    have h11 : (A * B) (1, ()) (1, ()) = 0 := by simp [A, B, Matrix.mul_apply]
    linarith

private lemma exp_pi_div_two_mul_I : Complex.exp (Real.pi * Complex.I / 2) = Complex.I := by
  rw [show Real.pi * Complex.I / 2 = ↑(Real.pi / 2) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- Non-vacuity witness on `Fin 2 × Fin 2`: nontrivial real block Toeplitz matvec, adjoint matvec,
explicit 4-point frequency blocks, and forward/adjoint FFT identities. -/
theorem blockToeplitz_fin2_fin2_fft_witness :
    let C₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 0 | 1, 1 => 3
    let C₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun | 0, 0 => 4 | 0, 1 => -1 | 1, 0 => 2 | 1, 1 => 0
    let R₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -2 | 1, 1 => 1
    let T : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      blockToeplitz (fun | 0 => C₀ | 1 => C₁) (fun | 0 => C₀ | 1 => R₁)
    let x : Fin 2 × Fin 2 → ℝ := fun | (0, 0) => 1 | (0, 1) => 0 | (1, 0) => -1 | (1, 1) => 2
    let y : Fin 2 × Fin 2 → ℝ := fun | (0, 0) => 1 | (0, 1) => 1 | (1, 0) => 0 | (1, 1) => -1
    let F := blockCirculantFreq (fun m ↦ (blockToeplitzEmbedBlocks T m).map Complex.ofReal)
    IsBlockToeplitz T ∧ ¬ IsBlockLowerTriangular T ∧
      T *ᵥ x = (fun | (0, 0) => 3 | (0, 1) => 4 | (1, 0) => 7 | (1, 1) => 8) ∧
      Tᴴ *ᵥ y = (fun | (0, 0) => -1 | (0, 1) => 5 | (1, 0) => -2 | (1, 1) => -1) ∧
      F 0 = Matrix.of (fun | 0, 0 => (5 : ℂ) | 0, 1 => 2 | 1, 0 => 0 | 1, 1 => 4) ∧
      F 1 = Matrix.of (fun
        | 0, 0 => 1 + 4 * Complex.I | 0, 1 => 2 - 2 * Complex.I
        | 1, 0 => 4 * Complex.I | 1, 1 => 3 - Complex.I) ∧
      F 2 = Matrix.of (fun | 0, 0 => (-3 : ℂ) | 0, 1 => 2 | 1, 0 => 0 | 1, 1 => 2) ∧
      F 3 = Matrix.of (fun
        | 0, 0 => 1 - 4 * Complex.I | 0, 1 => 2 + 2 * Complex.I
        | 1, 0 => -4 * Complex.I | 1, 1 => 3 + Complex.I) ∧
      (∀ (i a : Fin 2), ((T *ᵥ x) (i, a) : ℂ) =
        ((posDFTMatrix 4)ᴴ *ᵥ fun k ↦
          (F k *ᵥ fun b ↦ (posDFTMatrix 4 *ᵥ fun q ↦
            zeroPadBlock (fun p ↦ (x p : ℂ)) (q, b)) k) a)
          (Fin.castLE (Nat.le_mul_of_pos_left 2 two_pos) i)) ∧
      (∀ (j b : Fin 2), ((Tᴴ *ᵥ y) (j, b) : ℂ) =
        ((posDFTMatrix 4)ᴴ *ᵥ fun k ↦
          ((F k)ᴴ *ᵥ fun a ↦ (posDFTMatrix 4 *ᵥ fun p ↦
            zeroPadBlock (fun q ↦ (y q : ℂ)) (p, a)) k) b)
          (Fin.castLE (Nat.le_mul_of_pos_left 2 two_pos) j)) := by
  dsimp only
  set C₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 0 | 1, 1 => 3
  set C₁ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun | 0, 0 => 4 | 0, 1 => -1 | 1, 0 => 2 | 1, 1 => 0
  set R₁ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -2 | 1, 1 => 1
  set T : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    blockToeplitz (fun | 0 => C₀ | 1 => C₁) (fun | 0 => C₀ | 1 => R₁)
  set x : Fin 2 × Fin 2 → ℝ := fun | (0, 0) => 1 | (0, 1) => 0 | (1, 0) => -1 | (1, 1) => 2
  set y : Fin 2 × Fin 2 → ℝ := fun | (0, 0) => 1 | (0, 1) => 1 | (1, 0) => 0 | (1, 1) => -1
  set F := blockCirculantFreq (fun m ↦ (blockToeplitzEmbedBlocks T m).map Complex.ofReal)
  have hT : IsBlockToeplitz T := isBlockToeplitz_blockToeplitz _ _
  have hnL : ¬ IsBlockLowerTriangular T := by
    intro hL; have h01 := hL 0 1 0 1 (by decide); simp [T, blockToeplitz_apply, R₁] at h01
  have hTx : T *ᵥ x = (fun | (0, 0) => 3 | (0, 1) => 4 | (1, 0) => 7 | (1, 1) => 8) := by
    ext ⟨i, a⟩
    fin_cases i <;> fin_cases a <;>
      simp [T, x, C₀, C₁, R₁, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    all_goals norm_num
  have hTHy : Tᴴ *ᵥ y = (fun | (0, 0) => -1 | (0, 1) => 5 | (1, 0) => -2 | (1, 1) => -1) := by
    ext ⟨j, b⟩
    fin_cases j <;> fin_cases b <;>
      simp [T, y, C₀, C₁, R₁, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.conjTranspose_apply]
    all_goals norm_num
  have hF_expand (k : Fin 4) (a c : Fin 2) :
      F k a c = (C₀ a c : ℂ) +
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) * (C₁ a c : ℂ) +
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * 3 / 4) * (R₁ a c : ℂ) := by
    rw [show F k a c = _ from blockCirculantFreq_apply _ k a c, Fin.sum_univ_four]
    have h0 : blockToeplitzEmbedBlocks T 0 = C₀ := by
      rw [blockToeplitzEmbedBlocks_of_lt T (by decide)]; ext r s; simp [T, blockToeplitz_apply]
    have h1 : blockToeplitzEmbedBlocks T 1 = C₁ := by
      rw [blockToeplitzEmbedBlocks_of_lt T (by decide)]; ext r s; simp [T, blockToeplitz_apply]
    have h2 : blockToeplitzEmbedBlocks T 2 = 0 := blockToeplitzEmbedBlocks_of_eq T rfl
    have h3 : blockToeplitzEmbedBlocks T 3 = R₁ := by
      rw [blockToeplitzEmbedBlocks_of_gt T (by decide)]; ext r s; simp [T, blockToeplitz_apply]
    have h3v : ((3 : Fin 4) : ℕ) = 3 := rfl
    simp only [h0, h1, h2, h3, Matrix.map_apply, Matrix.zero_apply, Complex.ofReal_zero, mul_zero,
      add_zero, Fin.val_zero, Fin.val_one, h3v, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      mul_one, zero_div, Complex.exp_zero, one_mul]
  have hF0 : F 0 = Matrix.of (fun | 0, 0 => (5 : ℂ) | 0, 1 => 2 | 1, 0 => 0 | 1, 1 => 4) := by
    ext a c; rw [hF_expand]; fin_cases a <;> fin_cases c <;> simp [C₀, C₁, R₁] <;> ring
  have hF1 : F 1 = Matrix.of (fun
      | 0, 0 => 1 + 4 * Complex.I | 0, 1 => 2 - 2 * Complex.I
      | 1, 0 => 4 * Complex.I | 1, 1 => 3 - Complex.I) := by
    have e1 : Complex.exp (2 * Real.pi * Complex.I * ((1 : Fin 4) : ℂ) / 4) = Complex.I := by
      rw [show 2 * Real.pi * Complex.I * ((1 : Fin 4) : ℂ) / 4 = Real.pi * Complex.I / 2 by
        norm_num; ring, exp_pi_div_two_mul_I]
    have e3 : Complex.exp (2 * Real.pi * Complex.I * ((1 : Fin 4) : ℂ) * 3 / 4) = -Complex.I := by
      rw [show 2 * Real.pi * Complex.I * ((1 : Fin 4) : ℂ) * 3 / 4 =
        Real.pi * Complex.I + Real.pi * Complex.I / 2 by norm_num; ring,
        Complex.exp_add, Complex.exp_pi_mul_I, exp_pi_div_two_mul_I]; ring
    ext a c; rw [hF_expand, e1, e3]; fin_cases a <;> fin_cases c <;> simp [C₀, C₁, R₁] <;> ring
  have hF2 : F 2 = Matrix.of (fun | 0, 0 => (-3 : ℂ) | 0, 1 => 2 | 1, 0 => 0 | 1, 1 => 2) := by
    have e1 : Complex.exp (2 * Real.pi * Complex.I * ((2 : Fin 4) : ℂ) / 4) = -1 := by
      rw [show 2 * Real.pi * Complex.I * ((2 : Fin 4) : ℂ) / 4 = Real.pi * Complex.I by
        norm_num; ring, Complex.exp_pi_mul_I]
    have e3 : Complex.exp (2 * Real.pi * Complex.I * ((2 : Fin 4) : ℂ) * 3 / 4) = -1 := by
      rw [show 2 * Real.pi * Complex.I * ((2 : Fin 4) : ℂ) * 3 / 4 =
        2 * Real.pi * Complex.I + Real.pi * Complex.I by norm_num; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]
    ext a c; rw [hF_expand, e1, e3]; fin_cases a <;> fin_cases c <;> simp [C₀, C₁, R₁] <;> ring
  have hF3 : F 3 = Matrix.of (fun
      | 0, 0 => 1 - 4 * Complex.I | 0, 1 => 2 + 2 * Complex.I
      | 1, 0 => -4 * Complex.I | 1, 1 => 3 + Complex.I) := by
    have e1 : Complex.exp (2 * Real.pi * Complex.I * ((3 : Fin 4) : ℂ) / 4) = -Complex.I := by
      rw [show 2 * Real.pi * Complex.I * ((3 : Fin 4) : ℂ) / 4 =
        Real.pi * Complex.I + Real.pi * Complex.I / 2 by norm_num; ring,
        Complex.exp_add, Complex.exp_pi_mul_I, exp_pi_div_two_mul_I]; ring
    have e3 : Complex.exp (2 * Real.pi * Complex.I * ((3 : Fin 4) : ℂ) * 3 / 4) = Complex.I := by
      rw [show 2 * Real.pi * Complex.I * ((3 : Fin 4) : ℂ) * 3 / 4 =
        ((2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I / 2 by norm_num; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, exp_pi_div_two_mul_I, one_mul]
    ext a c; rw [hF_expand, e1, e3]; fin_cases a <;> fin_cases c <;> simp [C₀, C₁, R₁] <;> ring
  refine ⟨hT, hnL, hTx, hTHy, hF0, hF1, hF2, hF3, ?_, ?_⟩
  · intro i a; exact mulVec_blockToeplitz_real_eq_fft hT x i a
  · intro j b; exact conjTranspose_mulVec_blockToeplitz_real_eq_fft hT y j b

end Witnesses

end Matrix
