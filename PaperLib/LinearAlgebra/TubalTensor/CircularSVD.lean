module

public import PaperLib.LinearAlgebra.TensorProduct.TProduct
public import PaperLib.LinearAlgebra.TubalTensor.Basic
public import PaperLib.LinearAlgebra.TubalTensor.LogProximal

import Mathlib.Analysis.Complex.Norm
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.HoffmanWielandt

/-!
# Canonical Real T-SVD and Mode-3 LTNN Global Proximal Optimality

This module bridges `TubalTensor` (`PaperLib.LinearAlgebra.TubalTensor.Basic`) with
`Matrix.TProduct` (`PaperLib.LinearAlgebra.TensorProduct.TProduct`), constructs the canonical
real t-SVD factorization `TubalTensor.canonicalRealTSVD` witnessing unconditional existence of
`TubalTensor.RealTSVD` for all real third-order tensors (`0 < I₃`), and proves global proximal
optimality of the canonical mode-3 logarithmic tensor nuclear norm proximal operator
`TubalTensor.ltnnProx` via the Frobenius Parseval identity and the rectangular singular-value
Hoffman–Wielandt inequality.

## Main declarations

- **Fourier and t-product bridges**: `TubalTensor.frontalSlice_mode3DFT_eq_fft3`,
  `TubalTensor.mode3IDFT_eq_ifft3`, `TubalTensor.mode3IDFT_im_eq_zero_of_conjSymm`,
  `TubalTensor.mode3DFT_ofReal_mode3IDFT`, `TubalTensor.tProd_eq_tMul`,
  `TubalTensor.tTranspose_eq_tTranspose`, `TubalTensor.tEye_eq_tId`,
  `TubalTensor.isOrthogonalTensor_iff_tProduct`, `TubalTensor.isFDiagonal_iff_tProduct`,
  `TubalTensor.frobNorm_sq_eq_div_sum_mode3DFT`, `TubalTensor.frontalSlice_mode3DFT_tProd`,
  `TubalTensor.frontalSlice_mode3DFT_tTranspose`, `TubalTensor.frontalSlice_mode3DFT_sub`,
  `TubalTensor.tProd_sub_left`, `TubalTensor.tProd_sub_right`,
  `TubalTensor.isOrthogonalTensor_tTranspose`,
  `TubalTensor.frobNorm_tProd_orthogonal_left`, `TubalTensor.frobNorm_tProd_orthogonal_right`.
- **Canonical real t-SVD**: `TubalTensor.canonicalRealTSVD`, `TubalTensor.exists_realTSVD`,
  `TubalTensor.frontalSlice_mode3DFT_canonicalRealTSVD_S`,
  `TubalTensor.singularValues_frontalSlice_mode3DFT_tSVD_diag`,
  `TubalTensor.mode3DFT_ofReal_mode3IDFT_diagMap`,
  `TubalTensor.frobNorm_tProd_canonicalRealTSVD_diagMap_sub_sq`.
- **Mode-3 LTNN proximal operator & global optimality**: `TubalTensor.ltnnProx`,
  `TubalTensor.ltnnProx_def`, `TubalTensor.ltnnProx_eq_tProd`,
  `TubalTensor.singularValues_frontalSlice_mode3DFT_ltnnProx`,
  `TubalTensor.frobNorm_sq_add_ltnnNorm_prox_le`, `TubalTensor.ltnnProx_isMin`.
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius

namespace TubalTensor

section Bridge

variable {I₁ I₂ I₃ I₄ : ℕ}

private lemma zmod_finEquiv_eq_natCast {n : ℕ} [NeZero n] (x : Fin n) :
    ZMod.finEquiv n x = ((x : ℕ) : ZMod n) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    have hval : (ZMod.finEquiv (m + 1) x).val = (x : ℕ) := rfl
    rw [← ZMod.natCast_zmod_val (ZMod.finEquiv (m + 1) x), hval]

private lemma dftMatrix_eq_stdAddChar [NeZero I₃] (k t : Fin I₃) :
    dftMatrix I₃ k t =
      (ZMod.stdAddChar (-(ZMod.finEquiv I₃ t * ZMod.finEquiv I₃ k)) : ℂ) := by
  rw [zmod_finEquiv_eq_natCast, zmod_finEquiv_eq_natCast]
  have hcast :
      -(((t : ℕ) : ZMod I₃) * ((k : ℕ) : ZMod I₃)) =
        (((-((t : ℤ) * (k : ℤ)) : ℤ)) : ZMod I₃) := by
    push_cast; ring
  rw [hcast, ZMod.stdAddChar_coe]
  have hdft : dftMatrix I₃ k t =
      Complex.exp (-2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) * ((t : ℕ) : ℂ) / (I₃ : ℂ)) :=
    rfl
  rw [hdft]
  congr 1
  push_cast
  ring

private lemma star_dftMatrix_eq_stdAddChar [NeZero I₃] (k t : Fin I₃) :
    star (dftMatrix I₃ k t) =
      (ZMod.stdAddChar (ZMod.finEquiv I₃ k * ZMod.finEquiv I₃ t) : ℂ) := by
  rw [dftMatrix_eq_stdAddChar, Complex.star_def, ← Complex.star_def,
    ZMod.stdAddChar_apply, ZMod.stdAddChar_apply]
  have hmul :
      ZMod.finEquiv I₃ k * ZMod.finEquiv I₃ t = ZMod.finEquiv I₃ t * ZMod.finEquiv I₃ k :=
    mul_comm _ _
  rw [hmul, ← neg_neg (ZMod.finEquiv I₃ t * ZMod.finEquiv I₃ k)]
  simp [AddChar.map_neg_eq_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, Circle.norm_coe]

/-- The `k`-th frontal slice of `mode3DFT (ofRealTensor X)` coincides identically with
`Matrix.TProduct.fft3 X k`. -/
theorem frontalSlice_mode3DFT_eq_fft3 [NeZero I₃] (X : Tensor3 ℝ I₁ I₂ I₃) (k : Fin I₃) :
    frontalSlice (mode3DFT (ofRealTensor X)) k = Matrix.TProduct.fft3 X k := by
  ext i j
  rw [frontalSlice_apply, mode3DFT_def, mode3Prod_apply, Matrix.TProduct.fft3_apply]
  refine Fintype.sum_equiv (ZMod.finEquiv I₃).toEquiv _ _ fun t ↦ ?_
  have heq : (ZMod.finEquiv I₃).toEquiv t = ZMod.finEquiv I₃ t := rfl
  rw [heq, RingEquiv.symm_apply_apply, ofRealTensor_apply, dftMatrix_eq_stdAddChar, mul_comm]

/-- `mode3IDFT Y` coincides identically with `Matrix.TProduct.ifft3 (frontalSlice Y)`. -/
theorem mode3IDFT_eq_ifft3 [NeZero I₃] (Y : Tensor3 ℂ I₁ I₂ I₃) :
    mode3IDFT Y = Matrix.TProduct.ifft3 (frontalSlice Y) := by
  ext i j t
  have hidft : mode3IDFT Y =
      mode3Prod Y (((I₃ : ℂ)⁻¹) • (dftMatrix I₃).conjTranspose) := rfl
  rw [hidft, mode3Prod_apply, Matrix.TProduct.ifft3_apply, Finset.mul_sum]
  refine Fintype.sum_equiv (ZMod.finEquiv I₃).toEquiv _ _ fun k ↦ ?_
  have heq : (ZMod.finEquiv I₃).toEquiv k = ZMod.finEquiv I₃ k := rfl
  rw [heq, RingEquiv.symm_apply_apply, frontalSlice_apply, Matrix.smul_apply,
    Matrix.conjTranspose_apply, smul_eq_mul, star_dftMatrix_eq_stdAddChar]
  ring

/-- Conjugate symmetry of `Y : Tensor3 ℂ I₁ I₂ I₃` across negated `ZMod I₃` indices guarantees
that every entry of `mode3IDFT Y` has zero imaginary part. -/
theorem mode3IDFT_im_eq_zero_of_conjSymm [NeZero I₃] {Y : Tensor3 ℂ I₁ I₂ I₃}
    (hY : ∀ m : ZMod I₃,
      frontalSlice Y ((ZMod.finEquiv I₃).symm (-m)) =
        (frontalSlice Y ((ZMod.finEquiv I₃).symm m)).map star)
    (i : Fin I₁) (j : Fin I₂) (k : Fin I₃) :
    (mode3IDFT Y i j k).im = 0 := by
  rw [mode3IDFT_eq_ifft3]
  exact Matrix.TProduct.ifft3_im_eq_zero_of_conjSymm hY i j k

/-- Inverting and re-transforming a conjugate-symmetric frequency tensor `Y : Tensor3 ℂ I₁ I₂ I₃`
recovers `Y`. -/
theorem mode3DFT_ofReal_mode3IDFT [NeZero I₃] {Y : Tensor3 ℂ I₁ I₂ I₃}
    (hY : ∀ m : ZMod I₃,
      frontalSlice Y ((ZMod.finEquiv I₃).symm (-m)) =
        (frontalSlice Y ((ZMod.finEquiv I₃).symm m)).map star) :
    mode3DFT (ofRealTensor (fun i j k ↦ (mode3IDFT Y i j k).re)) = Y := by
  ext i j k
  have hk := congrFun (Matrix.TProduct.fft3_ifft3 hY) k
  have hent := congrFun (congrFun hk i) j
  rw [← frontalSlice_mode3DFT_eq_fft3, frontalSlice_apply] at hent
  have hre : (fun a b c ↦ (mode3IDFT Y a b c).re) =
      (Matrix.TProduct.ifft3 (frontalSlice Y)).map Complex.re := by
    ext a b c
    rw [mode3IDFT_eq_ifft3]
    rfl
  rw [hre]
  exact hent

private lemma fin_sub_index_eq [NeZero I₃] (t m : Fin I₃) :
    (⟨((t : ℕ) + I₃ - (m : ℕ)) % I₃, Nat.mod_lt _ (NeZero.pos I₃)⟩ : Fin I₃) = t - m := by
  refine eq_sub_of_add_eq ?_
  ext
  rw [Fin.val_add]
  dsimp only [Fin.val_mk]
  rcases le_or_gt (m : ℕ) (t : ℕ) with hmt | htm
  · have hmod : ((t : ℕ) + I₃ - (m : ℕ)) % I₃ = (t : ℕ) - (m : ℕ) := by
      have h1 : (t : ℕ) + I₃ - (m : ℕ) = ((t : ℕ) - (m : ℕ)) + I₃ := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have h2 : (t : ℕ) - (m : ℕ) + (m : ℕ) = (t : ℕ) := by omega
    rw [h2, Nat.mod_eq_of_lt t.isLt]
  · have hlt : (t : ℕ) + I₃ - (m : ℕ) < I₃ := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have h2 : (t : ℕ) + I₃ - (m : ℕ) + (m : ℕ) = (t : ℕ) + I₃ := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]

private lemma fin_neg_index_eq [NeZero I₃] (t : Fin I₃) :
    (⟨(I₃ - (t : ℕ)) % I₃, Nat.mod_lt _ (NeZero.pos I₃)⟩ : Fin I₃) = -t := by
  refine eq_neg_of_add_eq_zero_left ?_
  ext
  rw [Fin.val_add, Fin.val_zero]
  dsimp only [Fin.val_mk]
  by_cases ht : (t : ℕ) = 0
  · simp [ht]
  · have hlt : I₃ - (t : ℕ) < I₃ := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hsum : I₃ - (t : ℕ) + (t : ℕ) = I₃ := by omega
    rw [hsum, Nat.mod_self]

/-- `TubalTensor.tProd` over `ℝ` coincides with `Matrix.TProduct.tMul`. -/
theorem tProd_eq_tMul [NeZero I₃] (A : Tensor3 ℝ I₁ I₂ I₃) (B : Tensor3 ℝ I₂ I₄ I₃) :
    tProd A B = Matrix.TProduct.tMul A B := by
  ext i j t
  have htprod : tProd A B i j t =
      ∑ m : Fin I₂, ∑ s : Fin I₃,
        A i m ⟨((t : ℕ) + I₃ - (s : ℕ)) % I₃, Nat.mod_lt _ (NeZero.pos I₃)⟩ * B m j s := rfl
  rw [htprod, Matrix.TProduct.tMul_apply, Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.subLeft t) _ _ fun m ↦ ?_
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Equiv.subLeft_apply, fin_sub_index_eq, sub_sub_cancel]

/-- `TubalTensor.tTranspose` over `ℝ` coincides with `Matrix.TProduct.tTranspose`. -/
theorem tTranspose_eq_tTranspose [NeZero I₃] (X : Tensor3 ℝ I₁ I₂ I₃) :
    tTranspose X = Matrix.TProduct.tTranspose X := by
  ext i j t
  have httr : tTranspose X i j t =
      star (X j i ⟨(I₃ - (t : ℕ)) % I₃, Nat.mod_lt _ (NeZero.pos I₃)⟩) := rfl
  rw [httr, Matrix.TProduct.tTranspose_apply, star_trivial, fin_neg_index_eq]

/-- `TubalTensor.tEye ℝ m` coincides with `Matrix.TProduct.tId m I₃`. -/
theorem tEye_eq_tId (m : ℕ) [NeZero I₃] :
    (tEye ℝ m : Tensor3 ℝ m m I₃) = Matrix.TProduct.tId m I₃ := by
  ext i j t
  have hteye : (tEye ℝ m : Tensor3 ℝ m m I₃) i j t =
      if i = j ∧ (t : ℕ) = 0 then 1 else 0 := rfl
  rw [hteye, Matrix.TProduct.tId_apply]
  by_cases ht : t = 0
  · subst ht
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  · have ht' : (t : ℕ) ≠ 0 := fun h ↦ ht (Fin.ext h)
    simp [ht, ht']

/-- Equivalence between `TubalTensor.IsOrthogonalTensor` and
`Matrix.TProduct.IsOrthogonalTensor`. -/
theorem isOrthogonalTensor_iff_tProduct {m : ℕ} [NeZero I₃] (Q : Tensor3 ℝ m m I₃) :
    IsOrthogonalTensor Q ↔ Matrix.TProduct.IsOrthogonalTensor Q := by
  have h1 : IsOrthogonalTensor Q ↔
      tProd (tTranspose Q) Q = tEye ℝ m ∧ tProd Q (tTranspose Q) = tEye ℝ m := Iff.rfl
  have h2 : Matrix.TProduct.IsOrthogonalTensor Q ↔
      Matrix.TProduct.tMul (Matrix.TProduct.tTranspose Q) Q = Matrix.TProduct.tId m I₃ ∧
        Matrix.TProduct.tMul Q (Matrix.TProduct.tTranspose Q) = Matrix.TProduct.tId m I₃ :=
    Iff.rfl
  rw [h1, h2, tProd_eq_tMul, tProd_eq_tMul, tTranspose_eq_tTranspose, tEye_eq_tId]

/-- Equivalence between `TubalTensor.IsFDiagonal` and `Matrix.TProduct.IsFDiagonal`. -/
theorem isFDiagonal_iff_tProduct (S : Tensor3 ℝ I₁ I₂ I₃) :
    IsFDiagonal S ↔ Matrix.TProduct.IsFDiagonal S :=
  ⟨fun h k i j hij ↦ h i j k hij, fun h i j k hij ↦ h k i j hij⟩

private lemma frobInner_self_eq_tFrobNormSq (X : Tensor3 ℝ I₁ I₂ I₃) :
    RCLike.re (frobInner X X) = Matrix.TProduct.tFrobNormSq X := by
  have ht : Matrix.TProduct.tFrobNormSq X =
      ∑ i : Fin I₁, ∑ j : Fin I₂, ∑ k : Fin I₃, (X i j k) ^ 2 := rfl
  rw [RCLike.re_to_real, frobInner_def, ht]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  rw [star_trivial, sq]

/-- **Frobenius Parseval identity** for `TubalTensor.frobNorm`:
`‖X‖_F^2 = (1 / I₃) ∑_{k < I₃} ‖X̄(:, :, k)‖_F^2`. -/
theorem frobNorm_sq_eq_div_sum_mode3DFT [NeZero I₃] (X : Tensor3 ℝ I₁ I₂ I₃) :
    frobNorm X ^ 2 =
      (1 / (I₃ : ℝ)) * ∑ k : Fin I₃, ‖frontalSlice (mode3DFT (ofRealTensor X)) k‖ ^ 2 := by
  rw [frobNorm_sq, frobInner_self_eq_tFrobNormSq, Matrix.TProduct.tFrobNormSq_eq_div_sum_fft3]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [frontalSlice_mode3DFT_eq_fft3]

/-- Fourier diagonalization of `TubalTensor.tProd`. -/
theorem frontalSlice_mode3DFT_tProd [NeZero I₃] (A : Tensor3 ℝ I₁ I₂ I₃) (B : Tensor3 ℝ I₂ I₄ I₃)
    (k : Fin I₃) :
    frontalSlice (mode3DFT (ofRealTensor (tProd A B))) k =
      frontalSlice (mode3DFT (ofRealTensor A)) k *
        frontalSlice (mode3DFT (ofRealTensor B)) k := by
  simp only [frontalSlice_mode3DFT_eq_fft3, tProd_eq_tMul, Matrix.TProduct.fft3_tMul]

/-- Fourier conjugate transposition law for `TubalTensor.tTranspose`. -/
theorem frontalSlice_mode3DFT_tTranspose [NeZero I₃] (X : Tensor3 ℝ I₁ I₂ I₃) (k : Fin I₃) :
    frontalSlice (mode3DFT (ofRealTensor (tTranspose X))) k =
      (frontalSlice (mode3DFT (ofRealTensor X)) k)ᴴ := by
  simp only [frontalSlice_mode3DFT_eq_fft3, tTranspose_eq_tTranspose,
    Matrix.TProduct.fft3_tTranspose]

/-- Linearity of `frontalSlice (mode3DFT (ofRealTensor ·)) k` under subtraction. -/
theorem frontalSlice_mode3DFT_sub [NeZero I₃] (A B : Tensor3 ℝ I₁ I₂ I₃) (k : Fin I₃) :
    frontalSlice (mode3DFT (ofRealTensor (A - B))) k =
      frontalSlice (mode3DFT (ofRealTensor A)) k -
        frontalSlice (mode3DFT (ofRealTensor B)) k := by
  simp only [frontalSlice_mode3DFT_eq_fft3, Matrix.TProduct.fft3_sub]

/-- Right distributivity of `TubalTensor.tProd` over subtraction. -/
theorem tProd_sub_left [NeZero I₃] (A B : Tensor3 ℝ I₁ I₂ I₃) (C : Tensor3 ℝ I₂ I₄ I₃) :
    tProd (A - B) C = tProd A C - tProd B C := by
  simp only [tProd_eq_tMul, Matrix.TProduct.sub_tMul]

/-- Left distributivity of `TubalTensor.tProd` over subtraction. -/
theorem tProd_sub_right [NeZero I₃] (A : Tensor3 ℝ I₁ I₂ I₃) (B C : Tensor3 ℝ I₂ I₄ I₃) :
    tProd A (B - C) = tProd A B - tProd A C := by
  simp only [tProd_eq_tMul, Matrix.TProduct.tMul_sub]

/-- Transpose of an orthogonal tensor is orthogonal. -/
theorem isOrthogonalTensor_tTranspose {m : ℕ} [NeZero I₃] {Q : Tensor3 ℝ m m I₃}
    (hQ : IsOrthogonalTensor Q) : IsOrthogonalTensor (tTranspose Q) := by
  rw [isOrthogonalTensor_iff_tProduct, Matrix.TProduct.isOrthogonalTensor_iff_unitary] at hQ ⊢
  intro k
  rw [tTranspose_eq_tTranspose, Matrix.TProduct.fft3_tTranspose]
  have hk := Matrix.mem_unitaryGroup_iff'.1 (hQ k)
  rw [Matrix.star_eq_conjTranspose] at hk
  exact Matrix.mem_unitaryGroup_iff.2 (by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] using hk)

/-- Left multiplication by an orthogonal tensor preserves `TubalTensor.frobNorm`. -/
theorem frobNorm_tProd_orthogonal_left [NeZero I₃] {U : Tensor3 ℝ I₁ I₁ I₃}
    (hU : IsOrthogonalTensor U) (X : Tensor3 ℝ I₁ I₂ I₃) :
    frobNorm (tProd U X) = frobNorm X := by
  rw [frobNorm_def, frobNorm_def]
  congr 1
  rw [frobInner_self_eq_tFrobNormSq, frobInner_self_eq_tFrobNormSq, tProd_eq_tMul]
  exact Matrix.TProduct.tFrobNormSq_tMul_orthogonal_left
    ((isOrthogonalTensor_iff_tProduct U).1 hU) X

/-- Right multiplication by an orthogonal tensor preserves `TubalTensor.frobNorm`. -/
theorem frobNorm_tProd_orthogonal_right [NeZero I₃] (X : Tensor3 ℝ I₁ I₂ I₃)
    {V : Tensor3 ℝ I₂ I₂ I₃} (hV : IsOrthogonalTensor V) :
    frobNorm (tProd X V) = frobNorm X := by
  rw [frobNorm_def, frobNorm_def]
  congr 1
  rw [frobInner_self_eq_tFrobNormSq, frobInner_self_eq_tFrobNormSq, tProd_eq_tMul]
  exact Matrix.TProduct.tFrobNormSq_tMul_orthogonal_right X
    ((isOrthogonalTensor_iff_tProduct V).1 hV)

end Bridge

/-! ### 2. Canonical Real T-SVD and Existence -/

section CanonicalRealTSVD

variable {I₁ I₂ I₃ : ℕ}

/-- Canonical real t-SVD factorization `X = U *ₜ S *ₜ Vᵀ` for any third-order real tensor `X`
(`0 < I₃`), constructed via mode-3 DFT, conjugate-symmetric slicewise SVD, and inverse DFT. -/
def canonicalRealTSVD [NeZero I₃] (X : Tensor3 ℝ I₁ I₂ I₃) : RealTSVD I₁ I₂ I₃ X :=
  let h := Matrix.TProduct.exists_tsvd X
  let U := Classical.choose h
  let S := Classical.choose (Classical.choose_spec h)
  let V := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
  { U := U
    S := S
    V := V
    orth_U := (isOrthogonalTensor_iff_tProduct U).2 hspec.1
    orth_V := (isOrthogonalTensor_iff_tProduct V).2 hspec.2.1
    fdiag_S := (isFDiagonal_iff_tProduct S).2 hspec.2.2.1
    eq_tProd := by
      rw [tProd_eq_tMul, tProd_eq_tMul, tTranspose_eq_tTranspose,
        ← Matrix.TProduct.tMul_assoc]
      exact hspec.2.2.2.1
    fourier_diag_re := fun j k ↦ by
      rw [frontalSlice_mode3DFT_eq_fft3,
        hspec.2.2.2.2 k ⟨j, lt_of_lt_of_le j.2 (min_le_left _ _)⟩
          ⟨j, lt_of_lt_of_le j.2 (min_le_right _ _)⟩,
        ite_eq_left rfl, Complex.ofReal_re]
      exact LinearMap.singularValues_nonneg _ _
    fourier_diag_im := fun j k ↦ by
      rw [frontalSlice_mode3DFT_eq_fft3,
        hspec.2.2.2.2 k ⟨j, lt_of_lt_of_le j.2 (min_le_left _ _)⟩
          ⟨j, lt_of_lt_of_le j.2 (min_le_right _ _)⟩,
        ite_eq_left rfl, Complex.ofReal_im] }

/-- Every real third-order tensor (`0 < I₃`) admits a `TubalTensor.RealTSVD` factorization. -/
theorem exists_realTSVD [NeZero I₃] (X : Tensor3 ℝ I₁ I₂ I₃) :
    Nonempty (RealTSVD I₁ I₂ I₃ X) :=
  ⟨canonicalRealTSVD X⟩

/-- Exact Fourier slices of the singular-value tensor `(canonicalRealTSVD X).S`:
each slice is rectangular-diagonal with the ordered singular values of
`frontalSlice (mode3DFT (ofRealTensor X)) k` along the main diagonal. -/
theorem frontalSlice_mode3DFT_canonicalRealTSVD_S [NeZero I₃] (X : Tensor3 ℝ I₁ I₂ I₃)
    (k : Fin I₃) (i : Fin I₁) (j : Fin I₂) :
    frontalSlice (mode3DFT (ofRealTensor (canonicalRealTSVD X).S)) k i j =
      if (i : ℕ) = (j : ℕ) then
        ((Matrix.toEuclideanLin
          (frontalSlice (mode3DFT (ofRealTensor X)) k)).singularValues j : ℂ)
      else 0 := by
  have hspec := Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Matrix.TProduct.exists_tsvd X)))
  change frontalSlice (mode3DFT (ofRealTensor
    (Classical.choose (Classical.choose_spec (Matrix.TProduct.exists_tsvd X))))) k i j = _
  rw [frontalSlice_mode3DFT_eq_fft3, frontalSlice_mode3DFT_eq_fft3]
  exact hspec.2.2.2.2 k i j

/-- Singular values of `U *ₜ D *ₜ Vᵀ` for orthogonal `U, V` and a tensor `D` whose Fourier slices
are rectangular-diagonal with nonnegative nonincreasing entries `d k` supported below `I₁`. -/
theorem singularValues_frontalSlice_mode3DFT_tSVD_diag [NeZero I₃]
    {U : Tensor3 ℝ I₁ I₁ I₃} (hU : IsOrthogonalTensor U)
    {V : Tensor3 ℝ I₂ I₂ I₃} (hV : IsOrthogonalTensor V)
    (D : Tensor3 ℝ I₁ I₂ I₃) (d : Fin I₃ → Fin I₂ → ℝ)
    (hd : ∀ k j, 0 ≤ d k j) (hanti : ∀ k, Antitone (d k))
    (hzero : ∀ k (j : Fin I₂), I₁ ≤ (j : ℕ) → d k j = 0)
    (hD : ∀ (k : Fin I₃) (i : Fin I₁) (j : Fin I₂),
      frontalSlice (mode3DFT (ofRealTensor D)) k i j =
        if (i : ℕ) = (j : ℕ) then (d k j : ℂ) else 0)
    (k : Fin I₃) (j : Fin I₂) :
    (Matrix.toEuclideanLin
      (frontalSlice
        (mode3DFT (ofRealTensor (tProd U (tProd D (tTranspose V))))) k)).singularValues j =
      d k j := by
  have hUk := (Matrix.TProduct.isOrthogonalTensor_iff_unitary U).1
    ((isOrthogonalTensor_iff_tProduct U).1 hU) k
  have hVk := (Matrix.TProduct.isOrthogonalTensor_iff_unitary V).1
    ((isOrthogonalTensor_iff_tProduct V).1 hV) k
  rw [frontalSlice_mode3DFT_eq_fft3]
  have hfact :
      Matrix.TProduct.fft3 (tProd U (tProd D (tTranspose V))) k =
        Matrix.TProduct.fft3 U k *
          (Matrix.of fun (i : Fin I₁) (j : Fin I₂) ↦
            if (i : ℕ) = (j : ℕ) then (d k j : ℂ) else 0) *
          (Matrix.TProduct.fft3 V k)ᴴ := by
    have hDk : Matrix.TProduct.fft3 D k =
        Matrix.of fun (i : Fin I₁) (j : Fin I₂) ↦
          if (i : ℕ) = (j : ℕ) then (d k j : ℂ) else 0 := by
      rw [← frontalSlice_mode3DFT_eq_fft3]
      ext i l
      exact hD k i l
    rw [← frontalSlice_mode3DFT_eq_fft3, frontalSlice_mode3DFT_tProd,
      frontalSlice_mode3DFT_tProd, frontalSlice_mode3DFT_tTranspose,
      frontalSlice_mode3DFT_eq_fft3, frontalSlice_mode3DFT_eq_fft3,
      frontalSlice_mode3DFT_eq_fft3, hDk, Matrix.mul_assoc]
  exact Matrix.TProduct.singularValues_toEuclideanLin_of_unitary_mul_rectDiag_mul_unitary
    _ (d k) (hd k) (hanti k) (hzero k)
    ⟨Matrix.TProduct.fft3 U k, hUk⟩ ⟨Matrix.TProduct.fft3 V k, hVk⟩ hfact j

private lemma diagMap_conjSymm [NeZero I₃] (f : ℝ → ℝ) (X : Tensor3 ℝ I₁ I₂ I₃)
    (m : ZMod I₃) :
    let svd := canonicalRealTSVD X
    let S_hat : Tensor3 ℂ I₁ I₂ I₃ := fun i j k ↦
      if (i : ℕ) = (j : ℕ) then
        (f (mode3DFT (ofRealTensor svd.S) i j k).re : ℂ)
      else 0
    frontalSlice S_hat ((ZMod.finEquiv I₃).symm (-m)) =
      (frontalSlice S_hat ((ZMod.finEquiv I₃).symm m)).map star := by
  intro svd S_hat
  have hsv_neg :
      (Matrix.toEuclideanLin
        (frontalSlice (mode3DFT (ofRealTensor X))
          ((ZMod.finEquiv I₃).symm (-m)))).singularValues =
      (Matrix.toEuclideanLin
        (frontalSlice (mode3DFT (ofRealTensor X))
          ((ZMod.finEquiv I₃).symm m))).singularValues := by
    rw [frontalSlice_mode3DFT_eq_fft3, frontalSlice_mode3DFT_eq_fft3,
      Matrix.TProduct.fft3_neg_eq_map_star,
      Matrix.TProduct.singularValues_toEuclideanLin_map_star]
  ext i j
  simp only [frontalSlice_apply, S_hat, Matrix.map_apply]
  change (if (i : ℕ) = (j : ℕ) then
      (f (frontalSlice (mode3DFT (ofRealTensor (canonicalRealTSVD X).S))
        ((ZMod.finEquiv I₃).symm (-m)) i j).re : ℂ) else 0) =
    star (if (i : ℕ) = (j : ℕ) then
      (f (frontalSlice (mode3DFT (ofRealTensor (canonicalRealTSVD X).S))
        ((ZMod.finEquiv I₃).symm m) i j).re : ℂ) else 0)
  rw [frontalSlice_mode3DFT_canonicalRealTSVD_S, frontalSlice_mode3DFT_canonicalRealTSVD_S,
    hsv_neg]
  split_ifs <;> simp

/-- Re-transforming the inverse DFT of any diagonal singular-value shrinkage `f` applied to
`mode3DFT (ofRealTensor (canonicalRealTSVD X).S)` recovers the exact diagonal Fourier tensor. -/
theorem mode3DFT_ofReal_mode3IDFT_diagMap [NeZero I₃] (f : ℝ → ℝ) (X : Tensor3 ℝ I₁ I₂ I₃) :
    let svd := canonicalRealTSVD X
    let S_hat : Tensor3 ℂ I₁ I₂ I₃ := fun i j k ↦
      if (i : ℕ) = (j : ℕ) then
        (f (mode3DFT (ofRealTensor svd.S) i j k).re : ℂ)
      else 0
    let S_real : Tensor3 ℝ I₁ I₂ I₃ := fun i j k ↦ (mode3IDFT S_hat i j k).re
    mode3DFT (ofRealTensor S_real) = S_hat :=
  mode3DFT_ofReal_mode3IDFT (diagMap_conjSymm f X)

private lemma frobenius_norm_sq_rectDiag_sub {m n : ℕ} (a b : Fin n → ℝ) :
    ‖(Matrix.of fun (i : Fin m) (j : Fin n) ↦ if (i : ℕ) = j then (a j : ℂ) else 0) -
      (Matrix.of fun (i : Fin m) (j : Fin n) ↦ if (i : ℕ) = j then (b j : ℂ) else 0)‖ ^ 2 =
      ∑ l : Fin (min m n), (a ⟨l, lt_of_lt_of_le l.isLt (min_le_right m n)⟩ -
        b ⟨l, lt_of_lt_of_le l.isLt (min_le_right m n)⟩) ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  have h1 : (∑ i : Fin m, ∑ j : Fin n, Complex.normSq
      (((Matrix.of fun (i : Fin m) (j : Fin n) ↦ if (i : ℕ) = j then (a j : ℂ) else 0) -
        (Matrix.of fun (i : Fin m) (j : Fin n) ↦
          if (i : ℕ) = j then (b j : ℂ) else 0)) i j)) =
      ∑ i : Fin m, if h : (i : ℕ) < n then (a ⟨i, h⟩ - b ⟨i, h⟩) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rw [Finset.sum_eq_single ⟨i, hi⟩
        (fun j _ hj ↦ by simp [show (i : ℕ) ≠ j from fun h' ↦ hj (Fin.ext h'.symm)])
        (by simp)]
      simp only [Matrix.sub_apply, Matrix.of_apply, ↓reduceIte, ← Complex.ofReal_sub,
        Complex.normSq_ofReal]
      ring
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [show (i : ℕ) ≠ j from fun h' ↦ hi (h' ▸ j.isLt)]
  let term : ℕ → ℝ := fun k ↦ if h : k < n then (a ⟨k, h⟩ - b ⟨k, h⟩) ^ 2 else 0
  rw [h1, Fin.sum_univ_eq_sum_range term]
  have hR : (∑ l : Fin (min m n), (a ⟨l, lt_of_lt_of_le l.isLt (min_le_right m n)⟩ -
      b ⟨l, lt_of_lt_of_le l.isLt (min_le_right m n)⟩) ^ 2) =
      ∑ k ∈ Finset.range (min m n), term k := by
    rw [← Fin.sum_univ_eq_sum_range term]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hl : (l : ℕ) < n := lt_of_lt_of_le l.isLt (min_le_right m n)
    simp only [term, hl, ↓reduceDIte]
  rw [hR]
  rcases le_total m n with hmn | hnm
  · rw [min_eq_left hmn]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hnm
    rw [min_eq_right hnm, hd, Finset.sum_range_add]
    have htail : ∑ k ∈ Finset.range d, term (n + k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        simp only [term, show ¬ n + k < n by omega, ↓reduceDIte]
    rw [htail, add_zero]

/-- Exact squared Frobenius distance from any singular-value shrinkage `U *ₜ S_f *ₜ Vᵀ` of
`canonicalRealTSVD X` back to `X`, expressed via Parseval's identity in terms of the singular values
of the Fourier slices of `X`. -/
theorem frobNorm_tProd_canonicalRealTSVD_diagMap_sub_sq [NeZero I₃] (f : ℝ → ℝ)
    (X : Tensor3 ℝ I₁ I₂ I₃) :
    let svd := canonicalRealTSVD X
    let S_hat : Tensor3 ℂ I₁ I₂ I₃ := fun i j k ↦
      if (i : ℕ) = (j : ℕ) then
        (f (mode3DFT (ofRealTensor svd.S) i j k).re : ℂ)
      else 0
    let S_real : Tensor3 ℝ I₁ I₂ I₃ := fun i j k ↦ (mode3IDFT S_hat i j k).re
    frobNorm (tProd svd.U (tProd S_real (tTranspose svd.V)) - X) ^ 2 =
      (1 / (I₃ : ℝ)) * ∑ k : Fin I₃, ∑ l : Fin (min I₁ I₂),
        (f ((Matrix.toEuclideanLin
          (frontalSlice (mode3DFT (ofRealTensor X)) k)).singularValues l) -
          (Matrix.toEuclideanLin
            (frontalSlice (mode3DFT (ofRealTensor X)) k)).singularValues l) ^ 2 := by
  intro svd S_hat S_real
  have hdiff : tProd svd.U (tProd S_real (tTranspose svd.V)) - X =
      tProd svd.U (tProd (S_real - svd.S) (tTranspose svd.V)) := by
    have hTX : tProd svd.U (tProd S_real (tTranspose svd.V)) - X =
        tProd svd.U (tProd S_real (tTranspose svd.V)) -
          tProd svd.U (tProd svd.S (tTranspose svd.V)) :=
      congrArg (tProd svd.U (tProd S_real (tTranspose svd.V)) - ·) svd.eq_tProd
    rw [hTX, ← tProd_sub_right, ← tProd_sub_left]
  have hnorm : frobNorm (tProd svd.U (tProd S_real (tTranspose svd.V)) - X) =
      frobNorm (S_real - svd.S) := by
    rw [hdiff, frobNorm_tProd_orthogonal_left svd.orth_U,
      frobNorm_tProd_orthogonal_right _ (isOrthogonalTensor_tTranspose svd.orth_V)]
  rw [hnorm, frobNorm_sq_eq_div_sum_mode3DFT]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [frontalSlice_mode3DFT_sub]
  have hSr : frontalSlice (mode3DFT (ofRealTensor S_real)) k =
      Matrix.of fun (i : Fin I₁) (j : Fin I₂) ↦
        if (i : ℕ) = (j : ℕ) then
          (f ((Matrix.toEuclideanLin
            (frontalSlice (mode3DFT (ofRealTensor X)) k)).singularValues j) : ℂ)
        else 0 := by
    rw [mode3DFT_ofReal_mode3IDFT_diagMap f X]
    ext i j
    simp only [frontalSlice_apply, Matrix.of_apply]
    change (if (i : ℕ) = (j : ℕ) then
        (f (frontalSlice (mode3DFT (ofRealTensor svd.S)) k i j).re : ℂ) else 0) = _
    rw [frontalSlice_mode3DFT_canonicalRealTSVD_S]
    split_ifs <;> simp
  have hS : frontalSlice (mode3DFT (ofRealTensor svd.S)) k =
      Matrix.of fun (i : Fin I₁) (j : Fin I₂) ↦
        if (i : ℕ) = (j : ℕ) then
          ((Matrix.toEuclideanLin
            (frontalSlice (mode3DFT (ofRealTensor X)) k)).singularValues j : ℂ)
        else 0 := by
    ext i j
    exact frontalSlice_mode3DFT_canonicalRealTSVD_S X k i j
  rw [hSr, hS]
  exact frobenius_norm_sq_rectDiag_sub
    (fun j : Fin I₂ ↦
      f ((Matrix.toEuclideanLin (frontalSlice (mode3DFT (ofRealTensor X)) k)).singularValues j))
    (fun j : Fin I₂ ↦
      (Matrix.toEuclideanLin (frontalSlice (mode3DFT (ofRealTensor X)) k)).singularValues j)

end CanonicalRealTSVD

/-! ### 3. Mode-3 LTNN Proximal Operator and Global Optimality -/

section LTNNProx

variable {I₁ I₂ I₃ : ℕ}

/-- Canonical global-comparison proximal operator of the mode-3 logarithmic tensor nuclear norm
`‖·‖_{LTNN, ε}`, applying `TubalTensor.logGlobalProx τ ε` entrywise to the Fourier singular values
of `canonicalRealTSVD Y`. -/
def ltnnProx (τ ε : ℝ) [NeZero I₃] (Y : Tensor3 ℝ I₁ I₂ I₃) : Tensor3 ℝ I₁ I₂ I₃ :=
  let svd := canonicalRealTSVD Y
  let S_hat : Tensor3 ℂ I₁ I₂ I₃ := fun i j k ↦
    if (i : ℕ) = (j : ℕ) then
      (logGlobalProx τ ε (mode3DFT (ofRealTensor svd.S) i j k).re : ℂ)
    else 0
  let S_real : Tensor3 ℝ I₁ I₂ I₃ := fun i j k ↦ (mode3IDFT S_hat i j k).re
  tProd svd.U (tProd S_real (tTranspose svd.V))

/-- Defining formula of `TubalTensor.ltnnProx`. -/
theorem ltnnProx_def (τ ε : ℝ) [NeZero I₃] (Y : Tensor3 ℝ I₁ I₂ I₃) :
    ltnnProx τ ε Y =
      let svd := canonicalRealTSVD Y
      let S_hat : Tensor3 ℂ I₁ I₂ I₃ := fun i j k ↦
        if (i : ℕ) = (j : ℕ) then
          (logGlobalProx τ ε (mode3DFT (ofRealTensor svd.S) i j k).re : ℂ)
        else 0
      let S_real : Tensor3 ℝ I₁ I₂ I₃ := fun i j k ↦ (mode3IDFT S_hat i j k).re
      tProd svd.U (tProd S_real (tTranspose svd.V)) := by rfl

/-- Reconstruction factorization of `ltnnProx τ ε Y` in terms of `canonicalRealTSVD Y`. -/
theorem ltnnProx_eq_tProd (τ ε : ℝ) [NeZero I₃] (Y : Tensor3 ℝ I₁ I₂ I₃) :
    let svd := canonicalRealTSVD Y
    let S_hat : Tensor3 ℂ I₁ I₂ I₃ := fun i j k ↦
      if (i : ℕ) = (j : ℕ) then
        (logGlobalProx τ ε (mode3DFT (ofRealTensor svd.S) i j k).re : ℂ)
      else 0
    let S_real : Tensor3 ℝ I₁ I₂ I₃ := fun i j k ↦ (mode3IDFT S_hat i j k).re
    ltnnProx τ ε Y = tProd svd.U (tProd S_real (tTranspose svd.V)) := by rfl

/-- Exact singular values of the Fourier slices of `ltnnProx τ ε Y` for `τ ≥ 0` and `ε > 0`. -/
theorem singularValues_frontalSlice_mode3DFT_ltnnProx {τ ε : ℝ} (hτ : 0 ≤ τ) (hε : 0 < ε)
    [NeZero I₃] (Y : Tensor3 ℝ I₁ I₂ I₃) (k : Fin I₃) (j : Fin I₂) :
    (Matrix.toEuclideanLin
      (frontalSlice (mode3DFT (ofRealTensor (ltnnProx τ ε Y))) k)).singularValues j =
      logGlobalProx τ ε
        ((Matrix.toEuclideanLin
          (frontalSlice (mode3DFT (ofRealTensor Y)) k)).singularValues j) := by
  let svd := canonicalRealTSVD Y
  let S_hat : Tensor3 ℂ I₁ I₂ I₃ := fun i j k ↦
    if (i : ℕ) = (j : ℕ) then
      (logGlobalProx τ ε (mode3DFT (ofRealTensor svd.S) i j k).re : ℂ)
    else 0
  let S_real : Tensor3 ℝ I₁ I₂ I₃ := fun i j k ↦ (mode3IDFT S_hat i j k).re
  let d : Fin I₃ → Fin I₂ → ℝ := fun k l ↦
    logGlobalProx τ ε
      ((Matrix.toEuclideanLin (frontalSlice (mode3DFT (ofRealTensor Y)) k)).singularValues l)
  have hd : ∀ m l, 0 ≤ d m l := fun _ _ ↦ logGlobalProx_nonneg _ _ _
  have hanti : ∀ m, Antitone (d m) := fun m a b hab ↦
    monotoneOn_logGlobalProx hτ hε (LinearMap.singularValues_nonneg _ _)
      (LinearMap.singularValues_antitone _ hab)
  have hzero : ∀ m (l : Fin I₂), I₁ ≤ (l : ℕ) → d m l = 0 := fun m l hl ↦ by
    have hfr : Module.finrank ℂ (EuclideanSpace ℂ (Fin I₁)) ≤ (l : ℕ) := by
      simpa [finrank_euclideanSpace] using hl
    simp only [d, LinearMap.singularValues_of_finrank_le_right _ hfr,
      logGlobalProx_zero hτ hε]
  have hD : ∀ (m : Fin I₃) (i : Fin I₁) (l : Fin I₂),
      frontalSlice (mode3DFT (ofRealTensor S_real)) m i l =
        if (i : ℕ) = (l : ℕ) then (d m l : ℂ) else 0 := by
    intro m i l
    rw [mode3DFT_ofReal_mode3IDFT_diagMap (logGlobalProx τ ε) Y]
    simp only [frontalSlice_apply, d]
    change (if (i : ℕ) = (l : ℕ) then
        (logGlobalProx τ ε (frontalSlice (mode3DFT (ofRealTensor svd.S)) m i l).re : ℂ) else 0) = _
    rw [frontalSlice_mode3DFT_canonicalRealTSVD_S]
    split_ifs <;> simp
  rw [ltnnProx_def]
  exact singularValues_frontalSlice_mode3DFT_tSVD_diag svd.orth_U svd.orth_V S_real d
    hd hanti hzero hD k j

/-- **Global proximal optimality of `TubalTensor.ltnnProx`**: for `τ ≥ 0`, `ε > 0`, `0 < I₃`, and
all `Y, H : Tensor3 ℝ I₁ I₂ I₃`, `ltnnProx τ ε Y` globally minimizes
`H ↦ (1 / 2) * ‖H - Y‖_F^2 + τ * ‖H‖_{LTNN, ε}`. -/
theorem frobNorm_sq_add_ltnnNorm_prox_le {τ ε : ℝ} (hτ : 0 ≤ τ) (hε : 0 < ε)
    [NeZero I₃] (Y H : Tensor3 ℝ I₁ I₂ I₃) :
    (1 / 2 : ℝ) * frobNorm (ltnnProx τ ε Y - Y) ^ 2 + τ * ltnnNorm ε (ltnnProx τ ε Y) ≤
      (1 / 2 : ℝ) * frobNorm (H - Y) ^ 2 + τ * ltnnNorm ε H := by
  have hI₃_pos : (0 : ℝ) < (I₃ : ℝ) := Nat.cast_pos.2 (NeZero.pos I₃)
  have hF_prox :
      frobNorm (ltnnProx τ ε Y - Y) ^ 2 =
        (1 / (I₃ : ℝ)) * ∑ k : Fin I₃, ∑ l : Fin (min I₁ I₂),
          (logGlobalProx τ ε ((Matrix.toEuclideanLin
            (frontalSlice (mode3DFT (ofRealTensor Y)) k)).singularValues l) -
            (Matrix.toEuclideanLin
              (frontalSlice (mode3DFT (ofRealTensor Y)) k)).singularValues l) ^ 2 := by
    rw [ltnnProx_eq_tProd]
    exact frobNorm_tProd_canonicalRealTSVD_diagMap_sub_sq (logGlobalProx τ ε) Y
  have hF_H := frobNorm_sq_eq_div_sum_mode3DFT (H - Y)
  have hsv_l : ∀ (k : Fin I₃) (l : Fin (min I₁ I₂)),
      (Matrix.toEuclideanLin
        (frontalSlice (mode3DFT (ofRealTensor (ltnnProx τ ε Y))) k)).singularValues (l : ℕ) =
        logGlobalProx τ ε
          ((Matrix.toEuclideanLin
            (frontalSlice (mode3DFT (ofRealTensor Y)) k)).singularValues (l : ℕ)) :=
    fun k l ↦ singularValues_frontalSlice_mode3DFT_ltnnProx hτ hε Y k
      ⟨l, lt_of_lt_of_le l.2 (min_le_right _ _)⟩
  have hL :
      (1 / 2 : ℝ) * frobNorm (ltnnProx τ ε Y - Y) ^ 2 + τ * ltnnNorm ε (ltnnProx τ ε Y) =
        (1 / (I₃ : ℝ)) * ∑ k : Fin I₃, ∑ l : Fin (min I₁ I₂),
          logProxScalarObj τ ε
            ((Matrix.toEuclideanLin
              (frontalSlice (mode3DFT (ofRealTensor Y)) k)).singularValues l)
            (logGlobalProx τ ε
              ((Matrix.toEuclideanLin
                (frontalSlice (mode3DFT (ofRealTensor Y)) k)).singularValues l)) := by
    rw [hF_prox, ltnnNorm_def]
    simp_rw [hsv_l, logProxScalarObj_def, one_div]
    rw [mul_left_comm (2⁻¹ : ℝ), mul_left_comm τ, ← mul_add]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hR_le :
      (1 / (I₃ : ℝ)) * ∑ k : Fin I₃, ∑ l : Fin (min I₁ I₂),
        logProxScalarObj τ ε
          ((Matrix.toEuclideanLin
            (frontalSlice (mode3DFT (ofRealTensor Y)) k)).singularValues l)
          ((Matrix.toEuclideanLin
            (frontalSlice (mode3DFT (ofRealTensor H)) k)).singularValues l) ≤
      (1 / 2 : ℝ) * frobNorm (H - Y) ^ 2 + τ * ltnnNorm ε H := by
    rw [hF_H, ltnnNorm_def, one_div]
    have hsum_k :
        ∑ k : Fin I₃, ∑ l : Fin (min I₁ I₂),
          logProxScalarObj τ ε
            ((Matrix.toEuclideanLin
              (frontalSlice (mode3DFT (ofRealTensor Y)) k)).singularValues l)
            ((Matrix.toEuclideanLin
              (frontalSlice (mode3DFT (ofRealTensor H)) k)).singularValues l) ≤
          ∑ k : Fin I₃,
            ((1 / 2 : ℝ) * ‖frontalSlice (mode3DFT (ofRealTensor (H - Y))) k‖ ^ 2 +
              τ * ∑ l : Fin (min I₁ I₂),
                Real.log ((Matrix.toEuclideanLin
                  (frontalSlice (mode3DFT (ofRealTensor H)) k)).singularValues l + ε)) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      simp_rw [logProxScalarObj_def, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hhw := Matrix.sum_sq_singularValues_toEuclideanLin_sub_le_frobenius_norm_sub_sq
        (frontalSlice (mode3DFT (ofRealTensor H)) k)
        (frontalSlice (mode3DFT (ofRealTensor Y)) k) (k := min I₁ I₂)
      rw [← frontalSlice_mode3DFT_sub] at hhw
      exact add_le_add (mul_le_mul_of_nonneg_left hhw (by positivity)) le_rfl
    have hscaled := mul_le_mul_of_nonneg_left hsum_k (inv_nonneg.2 hI₃_pos.le)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hscaled
    linarith
  have hpt :
      (1 / (I₃ : ℝ)) * ∑ k : Fin I₃, ∑ l : Fin (min I₁ I₂),
        logProxScalarObj τ ε
          ((Matrix.toEuclideanLin
            (frontalSlice (mode3DFT (ofRealTensor Y)) k)).singularValues l)
          (logGlobalProx τ ε
            ((Matrix.toEuclideanLin
              (frontalSlice (mode3DFT (ofRealTensor Y)) k)).singularValues l)) ≤
      (1 / (I₃ : ℝ)) * ∑ k : Fin I₃, ∑ l : Fin (min I₁ I₂),
        logProxScalarObj τ ε
          ((Matrix.toEuclideanLin
            (frontalSlice (mode3DFT (ofRealTensor Y)) k)).singularValues l)
          ((Matrix.toEuclideanLin
            (frontalSlice (mode3DFT (ofRealTensor H)) k)).singularValues l) := by
    refine mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_) (by positivity)
    exact logProxScalarObj_logGlobalProx_le hτ hε
      (LinearMap.singularValues_nonneg _ _) (LinearMap.singularValues_nonneg _ _)
  exact (hL.le.trans hpt).trans hR_le

/-- `IsMinOn` phrasing of global optimality of `TubalTensor.ltnnProx`. -/
theorem ltnnProx_isMin {τ ε : ℝ} (hτ : 0 ≤ τ) (hε : 0 < ε)
    [NeZero I₃] (Y : Tensor3 ℝ I₁ I₂ I₃) :
    IsMinOn (fun H ↦ (1 / 2 : ℝ) * frobNorm (H - Y) ^ 2 + τ * ltnnNorm ε H)
      Set.univ (ltnnProx τ ε Y) :=
  fun H _ ↦ frobNorm_sq_add_ltnnNorm_prox_le hτ hε Y H

end LTNNProx

end TubalTensor

end
