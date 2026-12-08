module

public import PaperLib.Analysis.Analytic.PartialDeriv
public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Geometry.SubRiemannian.FrameMetric
public import PaperLib.KnotTheory.TristramLevine.Nullity
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Matrix.PencilInertia
import PaperLib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Topology.Instances.Matrix

/-!
# Loewner Order for Moore–Penrose Pseudoinverses and Hermitian Inertia

Spectral, kernel–inertia, and constant-rank characterizations of Moore–Penrose pseudoinverse
Loewner monotonicity `D.pinv ≤ C.pinv` for Hermitian matrices `C ≤ D` over `[RCLike 𝕜]`,
together with Hermitian inertia helpers for pseudoinverses, block Schur complements, and
eigenvalue interlacing, plus standard Lean axioms `Fin 2` positive and sharpness witnesses.

## Main declarations

- **Hermitian pseudoinverse inertia and interlacing helpers**:
  `Matrix.IsHermitian.posInertia_pinv`, `Matrix.IsHermitian.negInertia_pinv`,
  `Matrix.IsHermitian.posInertia_le_of_sub_posSemidef`,
  `Matrix.IsHermitian.posInertia_fromBlocks_isUnit₂₂`, `Matrix.Interlaces.posInertia_le`,
  `Matrix.IsHermitian.exists_unitary_fromBlocks_diag_zero`.
- **Spectral characterization of inverse Loewner monotonicity**:
  `Matrix.cplxEmbed_star`, `Matrix.IsHermitian.map_cplxEmbed`,
  `Matrix.mem_spectrum_cplxEmbed_iff_det_eq_zero`,
  `Matrix.mem_spectrum_cplxEmbed_iff_isRoot_charpoly`,
  `Matrix.det_convex_combo_ne_zero_iff_disjoint_spectrum`,
  `Matrix.IsHermitian.spectrum_cplxEmbed_inv_mul_subset_real`,
  `Matrix.isUnit_of_inv_le_inv`,
  `Matrix.IsHermitian.disjoint_spectrum_iff_inv_le_inv`,
  `Matrix.IsHermitian.inv_le_inv_iff_det_convex_combo_ne_zero`.
- **Kernel–inertia characterization of pseudoinverse monotonicity**:
  `Matrix.IsHermitian.pinv_le_pinv_iff_ker_eq_and_negInertia_eq`,
  `Matrix.PosSemidef.pinv_le_pinv_iff_ker_eq`.
- **Constant-rank equivalence for pseudoinverse monotonicity**:
  `Matrix.IsHermitian.tfae_pinv_le_pinv`,
  `Matrix.IsHermitian.pinv_le_pinv_iff_rank_convex_combo_eq`,
  `Matrix.IsHermitian.pinv_le_pinv_iff_rank_convex_combo_const`.
- **`Fin 2` positive and sharpness witnesses (under standard Lean axioms)**:
  `Matrix.exists_fin_two_singular_psd_pinv_le_pinv`,
  `Matrix.exists_fin_two_indefinite_pinv_le_pinv`,
  `Matrix.exists_fin_two_ker_eq_not_pinv_le_pinv`,
  `Matrix.exists_fin_two_negInertia_eq_not_pinv_le_pinv`.
-/

public section

noncomputable section

open scoped MatrixOrder ComplexOrder

namespace Matrix

/-! ### 1. Hermitian Pseudoinverse, Inertia, and Interlacing Helpers -/

section Helpers

private lemma posInertia_congr_eq {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] {A B : Matrix m m 𝕜}
    (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.posInertia = hB.posInertia := by
  subst h; rfl

private lemma negInertia_congr_eq {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] {A B : Matrix m m 𝕜}
    (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.negInertia = hB.negInertia := by
  subst h; rfl

private lemma pinv_diagonal {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (d : m → 𝕜) : (diagonal d).pinv = diagonal (fun i ↦ (d i)⁻¹) := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij; by_cases hi : d i = 0 <;> simp [hi]
    · simp [hij]
  · ext i j
    by_cases hij : i = j
    · subst hij; by_cases hi : d i = 0 <;> simp [hi]
    · simp [hij]
  · rw [diagonal_mul_diagonal]
    refine isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ ?_)
    by_cases hi : d i = 0 <;> simp [hi]
  · rw [diagonal_mul_diagonal]
    refine isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ ?_)
    by_cases hi : d i = 0 <;> simp [hi]

private lemma pinv_mul_conjTranspose_of_isometry {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n]
    {U : Matrix m n 𝕜} (hU : Uᴴ * U = 1) (B : Matrix n n 𝕜) :
    (U * B * Uᴴ).pinv = U * B.pinv * Uᴴ := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc (U * B * Uᴴ) * (U * B.pinv * Uᴴ) * (U * B * Uᴴ)
        = U * (B * (Uᴴ * U) * B.pinv * (Uᴴ * U) * B) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (B * B.pinv * B) * Uᴴ := by rw [hU, Matrix.mul_one, Matrix.mul_one]
      _ = U * B * Uᴴ := by rw [mul_pinv_mul_self]
  · calc (U * B.pinv * Uᴴ) * (U * B * Uᴴ) * (U * B.pinv * Uᴴ)
        = U * (B.pinv * (Uᴴ * U) * B * (Uᴴ * U) * B.pinv) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (B.pinv * B * B.pinv) * Uᴴ := by rw [hU, Matrix.mul_one, Matrix.mul_one]
      _ = U * B.pinv * Uᴴ := by rw [pinv_mul_self_mul_pinv]
  · rw [show (U * B * Uᴴ) * (U * B.pinv * Uᴴ) = U * (B * (Uᴴ * U) * B.pinv) * Uᴴ by
        simp only [Matrix.mul_assoc], hU, Matrix.mul_one]
    exact isHermitian_mul_mul_conjTranspose U (isHermitian_mul_pinv B)
  · rw [show (U * B.pinv * Uᴴ) * (U * B * Uᴴ) = U * (B.pinv * (Uᴴ * U) * B) * Uᴴ by
        simp only [Matrix.mul_assoc], hU, Matrix.mul_one]
    exact isHermitian_mul_mul_conjTranspose U (isHermitian_pinv_mul B)

private lemma pinv_conj_fromBlocks_zero {𝕜 m n₁ n₂ : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {V : Matrix m (n₁ ⊕ n₂) 𝕜} (hV₁ : Vᴴ * V = 1)
    {A₀ : Matrix n₁ n₁ 𝕜} (hA₀u : IsUnit A₀) {A : Matrix m m 𝕜}
    (hA : A = V * Matrix.fromBlocks A₀ 0 0 0 * Vᴴ) :
    A.pinv = V * Matrix.fromBlocks A₀⁻¹ 0 0 0 * Vᴴ := by
  have hA₀det : IsUnit A₀.det := (isUnit_iff_isUnit_det A₀).mp hA₀u
  have hfb :
      (Matrix.fromBlocks A₀ (0 : Matrix n₁ n₂ 𝕜) (0 : Matrix n₂ n₁ 𝕜)
        (0 : Matrix n₂ n₂ 𝕜)).pinv =
      Matrix.fromBlocks A₀⁻¹ (0 : Matrix n₁ n₂ 𝕜) (0 : Matrix n₂ n₁ 𝕜)
        (0 : Matrix n₂ n₂ 𝕜) := by
    refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero]
      rw [Matrix.mul_assoc, nonsing_inv_mul _ hA₀det, Matrix.mul_one]
    · simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero]
      rw [Matrix.mul_assoc, mul_nonsing_inv _ hA₀det, Matrix.mul_one]
    · simp [fromBlocks_multiply, mul_nonsing_inv _ hA₀det, isHermitian_fromBlocks_iff]
    · simp [fromBlocks_multiply, nonsing_inv_mul _ hA₀det, isHermitian_fromBlocks_iff]
  rw [hA, pinv_mul_conjTranspose_of_isometry hV₁, hfb]

private lemma posSemidef_fromBlocks_zero_left {𝕜 n₁ n₂ : Type*} [RCLike 𝕜]
    [Finite n₁] [Finite n₂] {A : Matrix n₁ n₁ 𝕜} (hA : A.PosSemidef) :
    (Matrix.fromBlocks A (0 : Matrix n₁ n₂ 𝕜) (0 : Matrix n₂ n₁ 𝕜) 0).PosSemidef := by
  classical
  have := Fintype.ofFinite n₁
  have := Fintype.ofFinite n₂
  let P : Matrix n₁ (n₁ ⊕ n₂) 𝕜 := Matrix.fromCols 1 0
  have hmul : Pᴴ * A * P = Matrix.fromBlocks A (0 : Matrix n₁ n₂ 𝕜) 0 0 := by
    simp only [P, conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_one,
      conjTranspose_zero, Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul,
      Matrix.mul_fromCols, Matrix.mul_one, Matrix.mul_zero]
    ext (i | i) (j | j) <;> rfl
  exact hmul ▸ hA.conjTranspose_mul_mul_same P

private lemma pinv_le_pinv_of_conj_fromBlocks_zero {𝕜 m n₁ n₂ : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n₁] [DecidableEq n₁] [Fintype n₂]
    {V : Matrix m (n₁ ⊕ n₂) 𝕜} {C D : Matrix m m 𝕜} {C₀ D₁₁ : Matrix n₁ n₁ 𝕜}
    (hCpinv : C.pinv = V * Matrix.fromBlocks C₀⁻¹ (0 : Matrix n₁ n₂ 𝕜) 0 0 * Vᴴ)
    (hDpinv : D.pinv = V * Matrix.fromBlocks D₁₁⁻¹ (0 : Matrix n₁ n₂ 𝕜) 0 0 * Vᴴ)
    (hinv : D₁₁⁻¹ ≤ C₀⁻¹) : D.pinv ≤ C.pinv := by
  rw [Matrix.le_iff, hCpinv, hDpinv, ← Matrix.sub_mul, ← Matrix.mul_sub]
  have hblk :
      Matrix.fromBlocks C₀⁻¹ (0 : Matrix n₁ n₂ 𝕜) (0 : Matrix n₂ n₁ 𝕜) (0 : Matrix n₂ n₂ 𝕜) -
        Matrix.fromBlocks D₁₁⁻¹ (0 : Matrix n₁ n₂ 𝕜) (0 : Matrix n₂ n₁ 𝕜) (0 : Matrix n₂ n₂ 𝕜) =
      Matrix.fromBlocks (C₀⁻¹ - D₁₁⁻¹) (0 : Matrix n₁ n₂ 𝕜) (0 : Matrix n₂ n₁ 𝕜)
        (0 : Matrix n₂ n₂ 𝕜) := by
    ext (i | i) (j | j) <;> simp
  rw [hblk]
  exact (posSemidef_fromBlocks_zero_left (Matrix.le_iff.mp hinv)).mul_mul_conjTranspose_same V

private lemma rank_eq_zero_iff_of_field {𝕜 m n : Type*} [Field 𝕜] [Fintype n]
    {A : Matrix m n 𝕜} : A.rank = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hbot : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h
  classical
  ext i j
  have hmem : A.mulVecLin (Pi.single j 1) ∈ LinearMap.range A.mulVecLin := ⟨Pi.single j 1, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  simpa using congrFun hmem i

private lemma rank_conjTranspose_mul_mul_of_unitary {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n]
    {V : Matrix m n 𝕜} (hV₂ : V * Vᴴ = 1) (A : Matrix m m 𝕜) :
    (Vᴴ * A * V).rank = A.rank := by
  refine le_antisymm ((rank_mul_le_left _ V).trans (rank_mul_le_right Vᴴ A)) ?_
  have hA : A = V * (Vᴴ * A * V) * Vᴴ := by
    calc A = (V * Vᴴ) * A * (V * Vᴴ) := by rw [hV₂, Matrix.one_mul, Matrix.mul_one]
      _ = V * (Vᴴ * A * V) * Vᴴ := by simp only [Matrix.mul_assoc]
  conv_lhs => rw [hA]
  exact (rank_mul_le_left _ Vᴴ).trans (rank_mul_le_right V _)

end Helpers

section HermInertia

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]

private lemma IsHermitian.pinv_eq_spectral [DecidableEq m] {C : Matrix m m 𝕜}
    (hC : C.IsHermitian) :
    C.pinv = (hC.eigenvectorUnitary : Matrix m m 𝕜) *
      diagonal (fun i ↦ (((hC.eigenvalues i)⁻¹ : ℝ) : 𝕜)) *
      (hC.eigenvectorUnitary : Matrix m m 𝕜)ᴴ := by
  let U : Matrix m m 𝕜 := (hC.eigenvectorUnitary : Matrix m m 𝕜)
  have hspec : C = U * diagonal (fun i ↦ (hC.eigenvalues i : 𝕜)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hC.spectral_theorem
  have hU₁ : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hC.eigenvectorUnitary
  conv_lhs => rw [hspec]
  rw [pinv_mul_conjTranspose_of_isometry hU₁, pinv_diagonal]
  simp [U]

/-- The Moore–Penrose pseudoinverse of a Hermitian matrix has the same positive inertia as the
matrix itself. -/
theorem IsHermitian.posInertia_pinv {C : Matrix m m 𝕜} (hC : C.IsHermitian) :
    hC.pinv.posInertia = hC.posInertia := by
  classical
  let U : Matrix m m 𝕜 := (hC.eigenvectorUnitary : Matrix m m 𝕜)
  have hU_det : IsUnit U.det := (isUnit_iff_isUnit_det U).mp Unitary.isUnit_coe
  have hspec : C = U * diagonal (fun i ↦ (hC.eigenvalues i : 𝕜)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hC.spectral_theorem
  have hd : (diagonal fun i ↦ (hC.eigenvalues i : 𝕜)).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
  have hdinv : (diagonal fun i ↦ (((hC.eigenvalues i)⁻¹ : ℝ) : 𝕜)).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
  rw [posInertia_congr_eq hspec hC (isHermitian_mul_mul_conjTranspose U hd),
    posInertia_congr_eq hC.pinv_eq_spectral hC.pinv (isHermitian_mul_mul_conjTranspose U hdinv),
    posInertia_congr hU_det hd, posInertia_congr hU_det hdinv,
    posInertia_diagonal, posInertia_diagonal]
  exact congrArg Finset.card (Finset.filter_congr fun i _ ↦ inv_pos)

/-- The Moore–Penrose pseudoinverse of a Hermitian matrix has the same negative inertia as the
matrix itself. -/
theorem IsHermitian.negInertia_pinv {C : Matrix m m 𝕜} (hC : C.IsHermitian) :
    hC.pinv.negInertia = hC.negInertia := by
  classical
  let U : Matrix m m 𝕜 := (hC.eigenvectorUnitary : Matrix m m 𝕜)
  have hU_det : IsUnit U.det := (isUnit_iff_isUnit_det U).mp Unitary.isUnit_coe
  have hspec : C = U * diagonal (fun i ↦ (hC.eigenvalues i : 𝕜)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hC.spectral_theorem
  have hd : (diagonal fun i ↦ (hC.eigenvalues i : 𝕜)).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
  have hdinv : (diagonal fun i ↦ (((hC.eigenvalues i)⁻¹ : ℝ) : 𝕜)).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
  rw [negInertia_congr_eq hspec hC (isHermitian_mul_mul_conjTranspose U hd),
    negInertia_congr_eq hC.pinv_eq_spectral hC.pinv (isHermitian_mul_mul_conjTranspose U hdinv),
    negInertia_congr hU_det hd, negInertia_congr hU_det hdinv,
    negInertia_diagonal, negInertia_diagonal]
  exact congrArg Finset.card (Finset.filter_congr fun i _ ↦ inv_lt_zero)

/-- **Loewner monotonicity of positive inertia**: if `A ≤ B` for Hermitian `A, B`, then
`hA.posInertia ≤ hB.posInertia`. -/
theorem IsHermitian.posInertia_le_of_sub_posSemidef {A B : Matrix m m 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B) :
    hA.posInertia ≤ hB.posInertia := by
  have hneg := hB.neg.negInertia_le_of_sub_posSemidef hA.neg
    (by rw [show (-A) - (-B) = B - A by abel]; exact Matrix.le_iff.mp hAB)
  rw [hA.negInertia_neg, hB.negInertia_neg] at hneg
  exact hneg

/-- **Haynsworth positive-inertia additivity** around an invertible `(2,2)` block `D`. -/
theorem IsHermitian.posInertia_fromBlocks_isUnit₂₂ {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₂] {A : Matrix m₁ m₁ 𝕜} {B : Matrix m₁ m₂ 𝕜} {D : Matrix m₂ m₂ 𝕜}
    (hM : (Matrix.fromBlocks A B Bᴴ D).IsHermitian) (hDu : IsUnit D) :
    hM.posInertia =
      ((isHermitian_fromBlocks_iff.mp hM).1.sub
        (isHermitian_mul_mul_conjTranspose B
          (isHermitian_fromBlocks_iff.mp hM).2.2.2.inv)).posInertia +
        (isHermitian_fromBlocks_iff.mp hM).2.2.2.posInertia := by
  classical
  have ⟨hA, _, _, hD⟩ := isHermitian_fromBlocks_iff.mp hM
  have hSchur : (A - B * D⁻¹ * Bᴴ).IsHermitian :=
    hA.sub (isHermitian_mul_mul_conjTranspose B hD.inv)
  have hDdet : IsUnit D.det := (isUnit_iff_isUnit_det D).mp hDu
  let U : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) 𝕜 := blockUpperShear (-(B * D⁻¹))
  have hUdet : IsUnit U.det := by rw [det_blockUpperShear]; exact isUnit_one
  have hUconj : Uᴴ = Matrix.fromBlocks (1 : Matrix m₁ m₁ 𝕜) 0 (-(D⁻¹ * Bᴴ)) 1 := by
    dsimp only [U]
    have h1 : (1 : Matrix m₁ m₁ 𝕜)ᴴ = 1 := conjTranspose_one
    have h2 : (1 : Matrix m₂ m₂ 𝕜)ᴴ = 1 := conjTranspose_one
    rw [blockUpperShear_def, fromBlocks_conjTranspose, h1, h2, conjTranspose_zero,
      conjTranspose_neg, conjTranspose_mul, hD.inv.eq]
  have hBD : B * D⁻¹ * D = B := by rw [Matrix.mul_assoc, nonsing_inv_mul _ hDdet, Matrix.mul_one]
  have hDB : D * (D⁻¹ * Bᴴ) = Bᴴ := by
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ hDdet, Matrix.one_mul]
  have hcongr : U * Matrix.fromBlocks A B Bᴴ D * Uᴴ =
      Matrix.fromBlocks (A - B * D⁻¹ * Bᴴ) 0 0 D := by
    dsimp only [U]
    rw [hUconj, blockUpperShear_def, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add,
      Matrix.neg_mul, Matrix.mul_neg, hBD, hDB]
    ext (i | i) (j | j) <;> simp [sub_eq_add_neg, Matrix.mul_assoc]
  have hdiag : (Matrix.fromBlocks (A - B * D⁻¹ * Bᴴ) 0 0 D).IsHermitian :=
    hSchur.fromBlocks Matrix.conjTranspose_zero hD
  rw [← posInertia_congr hUdet hM,
    posInertia_congr_eq hcongr (isHermitian_mul_mul_conjTranspose U hM) hdiag,
    posInertia_fromBlocks_zero hSchur hD]

/-- **Interlacing monotonicity of positive inertia**: if `B` interlaces `A`, then
`hB.posInertia ≤ hA.posInertia`. -/
theorem Interlaces.posInertia_le {n : Type*} [Fintype n] [DecidableEq m] [DecidableEq n]
    {B : Matrix m m 𝕜} {A : Matrix n n 𝕜} {hB : B.IsHermitian} {hA : A.IsHermitian}
    (h : Interlaces hB hA) : hB.posInertia ≤ hA.posInertia := by
  rw [hB.posInertia_def, hA.posInertia_def,
    hB.card_eigenvalues_eq_card_eigenvaluesInc (fun x ↦ 0 < x),
    hA.card_eigenvalues_eq_card_eigenvaluesInc (fun x ↦ 0 < x)]
  let f : Fin (Fintype.card m) → Fin (Fintype.card n) :=
    fun j ↦ ⟨j.1 + (Fintype.card n - Fintype.card m), by have := j.2; have := h.card_le; omega⟩
  refine Finset.card_le_card_of_injOn f (fun j hj ↦ ?_) (fun j₁ _ j₂ _ hEq ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.trans_le (h.eigenvaluesInc_le j)
  · exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val hEq))

/-- Unitary block-diagonalization of a Hermitian matrix `C` into its nonsingular rank block `C₀`
and zero kernel block, together with the corresponding block formula for `C.pinv`. -/
theorem IsHermitian.exists_unitary_fromBlocks_diag_zero [DecidableEq m] {C : Matrix m m 𝕜}
    (hC : C.IsHermitian) :
    let rType := {i : m // hC.eigenvalues i ≠ 0}
    let kType := {i : m // hC.eigenvalues i = 0}
    ∃ (V : Matrix m (rType ⊕ kType) 𝕜) (C₀ : Matrix rType rType 𝕜),
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ Vᴴ * C * V = Matrix.fromBlocks C₀ 0 0 0 ∧
      IsUnit C₀ ∧ C₀.IsHermitian ∧ Fintype.card rType = C.rank ∧
      C.pinv = V * Matrix.fromBlocks C₀⁻¹ 0 0 0 * Vᴴ := by
  intro rType kType
  let e : rType ⊕ kType ≃ m :=
    (Equiv.sumCongr (Equiv.refl rType)
      (Equiv.subtypeEquivRight fun _ ↦ not_ne_iff.symm)).trans
      (Equiv.sumCompl (fun i : m ↦ hC.eigenvalues i ≠ 0))
  let U : Matrix m m 𝕜 := (hC.eigenvectorUnitary : Matrix m m 𝕜)
  have hU₁ : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hC.eigenvectorUnitary
  have hU₂ : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hC.eigenvectorUnitary
  let V : Matrix m (rType ⊕ kType) 𝕜 := U.submatrix id e
  let C₀ : Matrix rType rType 𝕜 := diagonal fun i ↦ (hC.eigenvalues i.1 : 𝕜)
  have hVV₁ : Vᴴ * V = 1 := by
    ext j₁ j₂
    have h1 := congrFun (congrFun hU₁ (e j₁)) (e j₂)
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    simp only [e.apply_eq_iff_eq] at h1
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [V, conjTranspose_apply, submatrix_apply, id_eq] using h1
  have hVV₂ : V * Vᴴ = 1 := by
    ext i₁ i₂
    have h2 := congrFun (congrFun hU₂ i₁) i₂
    rw [Matrix.mul_apply, ← e.sum_comp] at h2
    simpa [V, Matrix.mul_apply, conjTranspose_apply, submatrix_apply] using h2
  have hUCU : Uᴴ * C * U = diagonal (fun i ↦ (hC.eigenvalues i : 𝕜)) := by
    simpa [U, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hC.conjStarAlgAut_star_eigenvectorUnitary
  have hVCV : Vᴴ * C * V = Matrix.fromBlocks C₀ 0 0 0 := by
    have hsub : Vᴴ * C * V = (Uᴴ * C * U).submatrix e e := by
      ext j₁ j₂
      simp [V, Matrix.mul_apply, conjTranspose_apply, submatrix_apply]
    rw [hsub, hUCU]
    ext (i₁ | i₁) (i₂ | i₂)
    · have hi₁ : e (Sum.inl i₁) = i₁.1 := rfl
      have hi₂ : e (Sum.inl i₂) = i₂.1 := rfl
      simp [C₀, hi₁, hi₂, diagonal_apply, Subtype.coe_inj]
    · have hne : e (Sum.inl i₁) ≠ e (Sum.inr i₂) := e.injective.ne Sum.inl_ne_inr
      simp [hne]
    · have hne : e (Sum.inr i₁) ≠ e (Sum.inl i₂) := e.injective.ne Sum.inr_ne_inl
      simp [hne]
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, submatrix_apply, diagonal_apply]
      split_ifs with h
      · have hi : e (Sum.inr i₁) = i₁.1 := rfl
        rw [hi]; simp [i₁.2]
      · rfl
  have hC₀u : IsUnit C₀ := by
    rw [isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    exact RCLike.ofReal_ne_zero.mpr i.2
  have hC₀h : C₀.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
  have hCeq : C = V * Matrix.fromBlocks C₀ 0 0 0 * Vᴴ := by
    calc C = (V * Vᴴ) * C * (V * Vᴴ) := by rw [hVV₂, Matrix.one_mul, Matrix.mul_one]
      _ = V * (Vᴴ * C * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * Matrix.fromBlocks C₀ 0 0 0 * Vᴴ := by rw [hVCV]
  exact ⟨V, C₀, hVV₁, hVV₂, hVCV, hC₀u, hC₀h, hC.rank_eq_card_non_zero_eigs.symm,
    pinv_conj_fromBlocks_zero hVV₁ hC₀u hCeq⟩

end HermInertia

section UnitaryHelpers

private lemma posInertia_conjTranspose_mul_mul_of_unitary {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {V : Matrix m n 𝕜} (hV₁ : Vᴴ * V = 1) (hV₂ : V * Vᴴ = 1)
    {A : Matrix m m 𝕜} (hA : A.IsHermitian) :
    (isHermitian_conjTranspose_mul_mul V hA).posInertia = hA.posInertia := by
  have hB : (Vᴴ * A * V).IsHermitian := isHermitian_conjTranspose_mul_mul V hA
  have hinter₁ : Interlaces hB hA := Interlaces.conjTranspose_mul_mul hA hV₁
  have hVH : (Vᴴ)ᴴ * Vᴴ = 1 := by simpa using hV₂
  have hinter₂ : Interlaces (isHermitian_conjTranspose_mul_mul Vᴴ hB) hB :=
    Interlaces.conjTranspose_mul_mul hB hVH
  have hAeq : V * (Vᴴ * A * V) * Vᴴ = A := by
    calc V * (Vᴴ * A * V) * Vᴴ = (V * Vᴴ) * A * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hV₂, Matrix.one_mul, Matrix.mul_one]
  refine le_antisymm hinter₁.posInertia_le ?_
  rw [posInertia_congr_eq (by simpa only [conjTranspose_conjTranspose] using hAeq.symm)
    hA (isHermitian_conjTranspose_mul_mul Vᴴ hB)]
  exact hinter₂.posInertia_le

private lemma negInertia_conj_fromBlocks_zero {𝕜 m n₁ n₂ : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {V : Matrix m (n₁ ⊕ n₂) 𝕜} (hV₁ : Vᴴ * V = 1) (hV₂ : V * Vᴴ = 1)
    {A : Matrix m m 𝕜} (hA : A.IsHermitian) {A₀ : Matrix n₁ n₁ 𝕜} (hA₀ : A₀.IsHermitian)
    (hVAV : Vᴴ * A * V = Matrix.fromBlocks A₀ 0 0 0) :
    hA₀.negInertia = hA.negInertia := by
  have h0 : (0 : Matrix n₂ n₂ 𝕜).IsHermitian := isHermitian_zero
  rw [← hA.posInertia_neg, ← hA₀.posInertia_neg]
  have hneg_blk := hA₀.neg.fromBlocks Matrix.conjTranspose_zero h0
  have hneg_eq : Vᴴ * (-A) * V = Matrix.fromBlocks (-A₀) 0 0 0 := by
    simp only [Matrix.mul_neg, Matrix.neg_mul, hVAV, fromBlocks_neg, neg_zero]
  rw [← posInertia_conjTranspose_mul_mul_of_unitary hV₁ hV₂ hA.neg,
    posInertia_congr_eq hneg_eq (isHermitian_conjTranspose_mul_mul V hA.neg) hneg_blk,
    IsHermitian.posInertia_fromBlocks_zero hA₀.neg h0, IsHermitian.posInertia_zero, add_zero]

private lemma posInertia_conj_fromBlocks_zero {𝕜 m n₁ n₂ : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {V : Matrix m (n₁ ⊕ n₂) 𝕜} (hV₁ : Vᴴ * V = 1) (hV₂ : V * Vᴴ = 1)
    {A : Matrix m m 𝕜} (hA : A.IsHermitian) {A₀ : Matrix n₁ n₁ 𝕜} (hA₀ : A₀.IsHermitian)
    (hVAV : Vᴴ * A * V = Matrix.fromBlocks A₀ 0 0 0) :
    hA₀.posInertia = hA.posInertia := by
  have h0 : (0 : Matrix n₂ n₂ 𝕜).IsHermitian := isHermitian_zero
  have hpos_blk := hA₀.fromBlocks Matrix.conjTranspose_zero h0
  rw [← posInertia_conjTranspose_mul_mul_of_unitary hV₁ hV₂ hA,
    posInertia_congr_eq hVAV (isHermitian_conjTranspose_mul_mul V hA) hpos_blk,
    IsHermitian.posInertia_fromBlocks_zero hA₀ h0, IsHermitian.posInertia_zero, add_zero]

end UnitaryHelpers

/-! ### 2. Spectral Characterization of Inverse Loewner Monotonicity -/

section SpectralChar

/-- `cplxEmbed 𝕜` commutes with `star`. -/
@[grind =]
theorem cplxEmbed_star {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜) :
    cplxEmbed 𝕜 (star c) = star (cplxEmbed 𝕜 c) := by
  apply Complex.ext <;> simp [RCLike.star_def]

/-- Mapping a Hermitian matrix along `cplxEmbed 𝕜` yields a complex Hermitian matrix. -/
theorem IsHermitian.map_cplxEmbed {𝕜 m : Type*} [RCLike 𝕜] {A : Matrix m m 𝕜}
    (hA : A.IsHermitian) : (A.map (cplxEmbed 𝕜)).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, map_apply, ← cplxEmbed_star]
  exact congrArg (cplxEmbed 𝕜) (hA.apply i j)

/-- A complex number `μ` lies in `spectrum ℂ (A.map (cplxEmbed 𝕜))` if and only if
`det (μ • 1 - A.map (cplxEmbed 𝕜)) = 0`. -/
theorem mem_spectrum_cplxEmbed_iff_det_eq_zero {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] (A : Matrix m m 𝕜) (μ : ℂ) :
    μ ∈ spectrum ℂ (A.map (cplxEmbed 𝕜)) ↔
      (μ • (1 : Matrix m m ℂ) - A.map (cplxEmbed 𝕜)).det = 0 := by
  rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one]

/-- A complex number `μ` lies in `spectrum ℂ (A.map (cplxEmbed 𝕜))` if and only if it is a root
of `A.charpoly.map (cplxEmbed 𝕜)`. -/
theorem mem_spectrum_cplxEmbed_iff_isRoot_charpoly {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] (A : Matrix m m 𝕜) (μ : ℂ) :
    μ ∈ spectrum ℂ (A.map (cplxEmbed 𝕜)) ↔ (A.charpoly.map (cplxEmbed 𝕜)).IsRoot μ := by
  rw [mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map]

private lemma ofReal_mem_spectrum_cplxEmbed_iff {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] (A : Matrix m m 𝕜) (r : ℝ) :
    (r : ℂ) ∈ spectrum ℂ (A.map (cplxEmbed 𝕜)) ↔ ((r : 𝕜) • (1 : Matrix m m 𝕜) - A).det = 0 := by
  have hmap : (r : ℂ) • (1 : Matrix m m ℂ) - A.map (cplxEmbed 𝕜) =
      ((r : 𝕜) • (1 : Matrix m m 𝕜) - A).map (cplxEmbed 𝕜) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, RCLike.real_smul_eq_coe_mul]
  rw [mem_spectrum_cplxEmbed_iff_det_eq_zero, hmap, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, map_eq_zero]

private lemma det_smul_real {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (c : ℝ) (M : Matrix m m 𝕜) : (c • M).det = (c : 𝕜) ^ Fintype.card m * M.det := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), det_smul]

/-- **Pencil nonsingularity vs. nonpositive real spectrum**: for square matrices `C, D` with
`IsUnit D`, `(1 - t) • C + t • D` is nonsingular for all `t ∈ [0, 1]` iff `D⁻¹ * C` has no
eigenvalues in `(-∞, 0]`. -/
theorem det_convex_combo_ne_zero_iff_disjoint_spectrum {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] {C D : Matrix m m 𝕜} (hDu : IsUnit D) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (((1 - t) • C + t • D)).det ≠ 0) ↔
      ∀ r : ℝ, r ≤ 0 → (r : ℂ) ∉ spectrum ℂ ((D⁻¹ * C).map (cplxEmbed 𝕜)) := by
  have hDdet : IsUnit D.det := (isUnit_iff_isUnit_det D).mp hDu
  have hfac (t : ℝ) : (1 - t) • C + t • D = D * ((1 - t) • (D⁻¹ * C) + t • 1) := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hDdet, Matrix.one_mul, Matrix.mul_one]
  have hdet_iff (t : ℝ) :
      ((1 - t) • C + t • D).det ≠ 0 ↔ ((1 - t) • (D⁻¹ * C) + t • 1).det ≠ 0 := by
    rw [hfac t, det_mul]
    exact ⟨fun h h0 ↦ h (by simp [h0]), fun h ↦ mul_ne_zero hDdet.ne_zero h⟩
  constructor
  · intro h r hr hmem
    rw [ofReal_mem_spectrum_cplxEmbed_iff] at hmem
    rcases eq_or_lt_of_le hr with rfl | hlt
    · have h0 := h 0 ⟨le_rfl, zero_le_one⟩
      rw [hdet_iff] at h0
      simp only [sub_zero, one_smul, zero_smul, add_zero] at h0
      have hneg : (-(D⁻¹ * C)).det = 0 := by
        simpa only [RCLike.ofReal_zero, zero_smul, zero_sub] using hmem
      rw [det_neg] at hneg
      exact h0 ((mul_eq_zero.mp hneg).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
    · let t : ℝ := -r / (1 - r)
      have hden : 0 < 1 - r := by linarith
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) hden.le,
        (div_le_one hden).mpr (by linarith)⟩
      have htr : -(1 - t) * r = t := by dsimp [t]; field_simp; ring
      have heq : (1 - t) • (D⁻¹ * C) + t • 1 =
          (-(1 - t)) • ((r : 𝕜) • (1 : Matrix m m 𝕜) - D⁻¹ * C) := by
        rw [smul_sub, ← RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, htr, neg_smul,
          sub_neg_eq_add, add_comm]
      have hdet0 := h t htIcc
      rw [hdet_iff, heq, det_smul_real, hmem, mul_zero] at hdet0
      exact hdet0 rfl
  · intro hspec t ht hdet0
    have hdet0' : ((1 - t) • (D⁻¹ * C) + t • 1).det = 0 :=
      by_contra fun hne ↦ (hdet_iff t).mpr hne hdet0
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simp at hdet0'
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · apply hspec 0 le_rfl
      rw [ofReal_mem_spectrum_cplxEmbed_iff]
      simp only [sub_zero, one_smul, zero_smul, add_zero] at hdet0'
      simp [det_neg, hdet0']
    · have h1t : 0 < 1 - t := sub_pos.mpr ht1
      let r : ℝ := -t / (1 - t)
      have hr : r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h1t.le
      have htr : -(1 - t) * r = t := by dsimp [r]; field_simp
      have heq : (1 - t) • (D⁻¹ * C) + t • 1 =
          (-(1 - t)) • ((r : 𝕜) • (1 : Matrix m m 𝕜) - D⁻¹ * C) := by
        rw [smul_sub, ← RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, htr, neg_smul,
          sub_neg_eq_add, add_comm]
      rw [heq, det_smul_real] at hdet0'
      have hpow : ((-(1 - t) : ℝ) : 𝕜) ^ Fintype.card m ≠ 0 :=
        pow_ne_zero _ (RCLike.ofReal_ne_zero.mpr (neg_ne_zero.mpr h1t.ne'))
      apply hspec r hr
      rw [ofReal_mem_spectrum_cplxEmbed_iff]
      exact (mul_eq_zero.mp hdet0').resolve_left hpow

private lemma spectrum_cplxEmbed_inv_mul_eq {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    {C D : Matrix m m 𝕜} (hDu : IsUnit D) (hCD : C ≤ D) :
    let S := CFC.sqrt (D - C)
    spectrum ℂ ((D⁻¹ * C).map (cplxEmbed 𝕜)) =
      spectrum ℂ ((1 - S * D⁻¹ * S).map (cplxEmbed 𝕜)) := by
  intro S
  have hE : (D - C).PosSemidef := Matrix.le_iff.mp hCD
  have hSS : S * S = D - C := CFC.sqrt_mul_sqrt_self (D - C) hE.nonneg
  have hDdet : IsUnit D.det := (isUnit_iff_isUnit_det D).mp hDu
  have hDC : D⁻¹ * C = 1 - (D⁻¹ * S) * S := by
    calc D⁻¹ * C = D⁻¹ * (D - (D - C)) := by rw [sub_sub_cancel]
      _ = D⁻¹ * D - D⁻¹ * (S * S) := by rw [Matrix.mul_sub, hSS]
      _ = 1 - (D⁻¹ * S) * S := by rw [nonsing_inv_mul _ hDdet, Matrix.mul_assoc]
  ext μ
  rw [mem_spectrum_cplxEmbed_iff_det_eq_zero, mem_spectrum_cplxEmbed_iff_det_eq_zero]
  by_cases hμ : μ = 1
  · subst hμ
    rw [one_smul]
    have hL : (1 : Matrix m m ℂ) - (D⁻¹ * C).map (cplxEmbed 𝕜) =
        (D⁻¹ * S * S).map (cplxEmbed 𝕜) := by
      rw [hDC]
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have hR : (1 : Matrix m m ℂ) - (1 - S * D⁻¹ * S).map (cplxEmbed 𝕜) =
        (S * D⁻¹ * S).map (cplxEmbed 𝕜) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hL, hR, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, ← RingHom.map_det, map_eq_zero, map_eq_zero,
      Matrix.mul_assoc S D⁻¹ S, det_mul_comm S (D⁻¹ * S)]
  · have hμ1 : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ
    let c : ℂ := (μ - 1)⁻¹
    let X : Matrix m m ℂ := (D⁻¹ * S).map (cplxEmbed 𝕜)
    let Y : Matrix m m ℂ := S.map (cplxEmbed 𝕜)
    have hXY : X * Y = ((D⁻¹ * S) * S).map (cplxEmbed 𝕜) := by
      simp only [X, Y, ← RingHom.mapMatrix_apply, ← map_mul]
    have hYX : Y * X = (S * (D⁻¹ * S)).map (cplxEmbed 𝕜) := by
      simp only [X, Y, ← RingHom.mapMatrix_apply, ← map_mul]
    have hDCmap : (D⁻¹ * C).map (cplxEmbed 𝕜) = 1 - X * Y := by
      rw [hDC, hXY]
      ext i j
      by_cases hij : i = j <;>
        simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply, hij, ↓reduceIte,
          map_sub, map_one, map_zero]
    have hMmap : (1 - S * D⁻¹ * S).map (cplxEmbed 𝕜) = 1 - Y * X := by
      rw [Matrix.mul_assoc S D⁻¹ S, hYX]
      ext i j
      by_cases hij : i = j <;>
        simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply, hij, ↓reduceIte,
          map_sub, map_one, map_zero]
    have hL : μ • (1 : Matrix m m ℂ) - (D⁻¹ * C).map (cplxEmbed 𝕜) =
        (μ - 1) • (1 + (c • X) * Y) := by
      rw [hDCmap, smul_add, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hμ1, one_smul,
        sub_smul, one_smul]
      abel
    have hR : μ • (1 : Matrix m m ℂ) - (1 - S * D⁻¹ * S).map (cplxEmbed 𝕜) =
        (μ - 1) • (1 + Y * (c • X)) := by
      rw [hMmap, smul_add, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hμ1, one_smul,
        sub_smul, one_smul]
      abel
    rw [hL, hR, det_smul, det_smul, det_one_add_mul_comm]

/-- If `C ≤ D` with `D.IsHermitian` and `IsUnit D`, then every complex eigenvalue of `D⁻¹ * C`
is real (`μ.im = 0`). -/
theorem IsHermitian.spectrum_cplxEmbed_inv_mul_subset_real {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] {C D : Matrix m m 𝕜}
    (hD : D.IsHermitian) (hDu : IsUnit D) (hCD : C ≤ D) :
    ∀ μ ∈ spectrum ℂ ((D⁻¹ * C).map (cplxEmbed 𝕜)), μ.im = 0 := by
  intro μ hμ
  rw [spectrum_cplxEmbed_inv_mul_eq hDu hCD] at hμ
  let S := CFC.sqrt (D - C)
  have hS : S.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (D - C))).isHermitian
  have hSDS : (S * D⁻¹ * S).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hS.eq, hD.inv.eq, Matrix.mul_assoc]
  have hM : (1 - S * D⁻¹ * S).IsHermitian := isHermitian_one.sub hSDS
  have hM' := hM.map_cplxEmbed
  rw [hM'.spectrum_eq_image_range] at hμ
  obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hμ
  simp

/-- **Totalized-inverse invertibility guard**: under `C ≤ D` with `IsUnit D`, `D⁻¹ ≤ C⁻¹`
automatically forces `IsUnit C`. -/
theorem isUnit_of_inv_le_inv {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    {C D : Matrix m m 𝕜} (hDu : IsUnit D) (hCD : C ≤ D) (hinv : D⁻¹ ≤ C⁻¹) : IsUnit C := by
  by_contra hCu
  have hCdet : ¬ IsUnit C.det := fun h ↦ hCu ((isUnit_iff_isUnit_det C).mpr h)
  rw [nonsing_inv_apply_not_isUnit C hCdet] at hinv
  have hnegDinv_psd : (-D⁻¹).PosSemidef := by
    simpa only [zero_sub] using Matrix.le_iff.mp hinv
  have hnegDinv_unit : IsUnit (-D⁻¹) := (isUnit_nonsing_inv_iff.mpr hDu).neg
  have hnegDinv_pd : (-D⁻¹).PosDef := hnegDinv_psd.posDef_iff_isUnit.mpr hnegDinv_unit
  have hnegD_eq : (-D⁻¹)⁻¹ = -D := by
    have hDdet : IsUnit D.det := (isUnit_iff_isUnit_det D).mp hDu
    refine inv_eq_right_inv ?_
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, nonsing_inv_mul _ hDdet]
  have hnegD_pd : (-D).PosDef := hnegD_eq ▸ hnegDinv_pd.inv
  have hnegC_pd : (-C).PosDef := by
    rw [show -C = -D + (D - C) by abel]
    exact hnegD_pd.add_posSemidef (Matrix.le_iff.mp hCD)
  exact hCu (neg_neg C ▸ hnegC_pd.isUnit.neg)

private lemma disjoint_spectrum_iff_inv_le_inv_of_isUnit {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] {C D : Matrix m m 𝕜}
    (hD : D.IsHermitian) (hCu : IsUnit C) (hDu : IsUnit D) (hCD : C ≤ D) :
    (∀ r : ℝ, r ≤ 0 → (r : ℂ) ∉ spectrum ℂ ((D⁻¹ * C).map (cplxEmbed 𝕜))) ↔ D⁻¹ ≤ C⁻¹ := by
  let E := D - C
  have hE : E.PosSemidef := Matrix.le_iff.mp hCD
  let S := CFC.sqrt E
  have hS : S.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg E)).isHermitian
  have hSS : S * S = E := CFC.sqrt_mul_sqrt_self E hE.nonneg
  let M : Matrix m m 𝕜 := 1 - S * D⁻¹ * S
  have hSDS : (S * D⁻¹ * S).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hS.eq, hD.inv.eq, Matrix.mul_assoc]
  have hM : M.IsHermitian := isHermitian_one.sub hSDS
  have hCdet : IsUnit C.det := (isUnit_iff_isUnit_det C).mp hCu
  have hDdet : IsUnit D.det := (isUnit_iff_isUnit_det D).mp hDu
  have hMdet : IsUnit M.det := by
    have heq : M.det = (D⁻¹ * C).det := by
      have hDC : D⁻¹ * C = 1 - (D⁻¹ * S) * S := by
        calc D⁻¹ * C = D⁻¹ * (D - E) := by simp [E]
          _ = D⁻¹ * D - D⁻¹ * (S * S) := by rw [Matrix.mul_sub, hSS]
          _ = 1 - (D⁻¹ * S) * S := by rw [nonsing_inv_mul _ hDdet, Matrix.mul_assoc]
      rw [hDC, show M = 1 - S * (D⁻¹ * S) by simp [M, Matrix.mul_assoc], det_one_sub_mul_comm]
    rw [heq, det_mul]
    exact (isUnit_nonsing_inv_det D hDdet).mul hCdet
  have hwood : C⁻¹ - D⁻¹ = (S * D⁻¹)ᴴ * M⁻¹ * (S * D⁻¹) := by
    have hwood_mul : C * (D⁻¹ + D⁻¹ * S * M⁻¹ * S * D⁻¹) = 1 := by
      calc C * (D⁻¹ + D⁻¹ * S * M⁻¹ * S * D⁻¹)
          = (D - S * S) * (D⁻¹ + D⁻¹ * S * M⁻¹ * S * D⁻¹) := by simp [E, hSS]
        _ = D * D⁻¹ + D * (D⁻¹ * S * M⁻¹ * S * D⁻¹) -
              (S * S * D⁻¹ + S * S * (D⁻¹ * S * M⁻¹ * S * D⁻¹)) := by
            rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
        _ = 1 + S * M⁻¹ * S * D⁻¹ - S * S * D⁻¹ - S * (S * D⁻¹ * S) * M⁻¹ * S * D⁻¹ := by
            simp only [← Matrix.mul_assoc, mul_nonsing_inv _ hDdet, Matrix.one_mul]
            abel
        _ = 1 - S * S * D⁻¹ + S * (M * M⁻¹) * S * D⁻¹ := by
            simp only [M, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]
            abel
        _ = 1 - S * S * D⁻¹ + S * S * D⁻¹ := by
            rw [show S * (M * M⁻¹) * S * D⁻¹ = S * (M * M⁻¹) * (S * D⁻¹) by
              simp only [Matrix.mul_assoc], mul_nonsing_inv _ hMdet, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = 1 := sub_add_cancel _ _
    have hCinv : C⁻¹ = D⁻¹ + D⁻¹ * S * M⁻¹ * S * D⁻¹ := inv_eq_right_inv hwood_mul
    rw [hCinv, add_sub_cancel_left, conjTranspose_mul, hD.inv.eq, hS.eq]
    simp only [Matrix.mul_assoc]
  have hspec_eq : spectrum ℂ ((D⁻¹ * C).map (cplxEmbed 𝕜)) =
      spectrum ℂ (M.map (cplxEmbed 𝕜)) := spectrum_cplxEmbed_inv_mul_eq hDu hCD
  constructor
  · intro hspec
    have hM_pd : M.PosDef := by
      rw [hM.posDef_iff_eigenvalues_pos]
      intro i
      by_contra hle
      push Not at hle
      have hmemR : hM.eigenvalues i ∈ spectrum ℝ M := hM.eigenvalues_mem_spectrum_real i
      rw [spectrum.mem_iff, isUnit_iff_isUnit_det, Algebra.algebraMap_eq_smul_one] at hmemR
      have hdet0 : ((hM.eigenvalues i : 𝕜) • (1 : Matrix m m 𝕜) - M).det = 0 := by
        simpa [isUnit_iff_ne_zero] using hmemR
      have hmemC : ((hM.eigenvalues i : ℝ) : ℂ) ∈ spectrum ℂ (M.map (cplxEmbed 𝕜)) :=
        (ofReal_mem_spectrum_cplxEmbed_iff M (hM.eigenvalues i)).mpr hdet0
      rw [← hspec_eq] at hmemC
      exact hspec (hM.eigenvalues i) hle hmemC
    rw [Matrix.le_iff, hwood]
    exact hM_pd.inv.posSemidef.conjTranspose_mul_mul_same (S * D⁻¹)
  · intro hinv r hr hmem
    rw [hspec_eq, ofReal_mem_spectrum_cplxEmbed_iff] at hmem
    have hmemR : r ∈ spectrum ℝ M := by
      rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
        Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      exact hmem
    rw [hM.spectrum_real_eq_range_eigenvalues] at hmemR
    obtain ⟨i, hi⟩ := hmemR
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [RCLike.ofReal_zero, zero_smul, zero_sub, det_neg] at hmem
      exact hMdet.ne_zero
        ((mul_eq_zero.mp hmem).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
    have hr_lt : r < 0 := lt_of_le_of_ne hr hr0
    let v : m → 𝕜 := ⇑(hM.eigenvectorBasis i)
    have hv_norm : star v ⬝ᵥ v = 1 := by
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
        hM.eigenvectorBasis.inner_eq_one i
    have hMv : M *ᵥ v = (r : 𝕜) • v := by
      rw [← hi, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      exact hM.mulVec_eigenvectorBasis i
    have hMinv_v : M⁻¹ *ᵥ v = ((r⁻¹ : ℝ) : 𝕜) • v := by
      have hmul : M *ᵥ (((r⁻¹ : ℝ) : 𝕜) • v) = v := by
        rw [mulVec_smul, hMv, smul_smul, ← RCLike.ofReal_mul, inv_mul_cancel₀ hr0,
          RCLike.ofReal_one, one_smul]
      calc M⁻¹ *ᵥ v = M⁻¹ *ᵥ (M *ᵥ (((r⁻¹ : ℝ) : 𝕜) • v)) := by rw [hmul]
        _ = (M⁻¹ * M) *ᵥ (((r⁻¹ : ℝ) : 𝕜) • v) := by rw [mulVec_mulVec]
        _ = ((r⁻¹ : ℝ) : 𝕜) • v := by rw [nonsing_inv_mul _ hMdet, one_mulVec]
    have hSDSv : (S * D⁻¹ * S) *ᵥ v = ((1 - r : ℝ) : 𝕜) • v := by
      have hsub : v - (S * D⁻¹ * S) *ᵥ v = (r : 𝕜) • v := by
        simpa [M, sub_mulVec, one_mulVec] using hMv
      calc (S * D⁻¹ * S) *ᵥ v = v - (r : 𝕜) • v := by rw [← hsub, sub_sub_cancel]
        _ = ((1 - r : ℝ) : 𝕜) • v := by
            rw [RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul]
    let u : m → 𝕜 := (((1 - r)⁻¹ : ℝ) : 𝕜) • (S *ᵥ v)
    have hSDu : (S * D⁻¹) *ᵥ u = v := by
      calc (S * D⁻¹) *ᵥ u = (((1 - r)⁻¹ : ℝ) : 𝕜) • ((S * D⁻¹) *ᵥ (S *ᵥ v)) := by
            rw [mulVec_smul]
        _ = (((1 - r)⁻¹ : ℝ) : 𝕜) • ((S * D⁻¹ * S) *ᵥ v) := by rw [mulVec_mulVec]
        _ = (((1 - r)⁻¹ : ℝ) : 𝕜) • (((1 - r : ℝ) : 𝕜) • v) := by rw [hSDSv]
        _ = v := by
            rw [smul_smul, ← RCLike.ofReal_mul, inv_mul_cancel₀ (by linarith),
              RCLike.ofReal_one, one_smul]
    have hpsd := (Matrix.le_iff.mp hinv).dotProduct_mulVec_nonneg u
    have hq : star u ⬝ᵥ (C⁻¹ - D⁻¹) *ᵥ u = ((r⁻¹ : ℝ) : 𝕜) := by
      calc star u ⬝ᵥ (C⁻¹ - D⁻¹) *ᵥ u
          = star u ⬝ᵥ ((S * D⁻¹)ᴴ * (M⁻¹ * (S * D⁻¹))) *ᵥ u := by
            rw [hwood, Matrix.mul_assoc]
        _ = star u ⬝ᵥ (S * D⁻¹)ᴴ *ᵥ ((M⁻¹ * (S * D⁻¹)) *ᵥ u) := by
            nth_rw 1 [← mulVec_mulVec]
        _ = star ((S * D⁻¹) *ᵥ u) ⬝ᵥ (M⁻¹ * (S * D⁻¹)) *ᵥ u := by
            rw [dotProduct_mulVec, vecMul_conjTranspose, star_star]
        _ = star ((S * D⁻¹) *ᵥ u) ⬝ᵥ M⁻¹ *ᵥ ((S * D⁻¹) *ᵥ u) := by
            nth_rw 2 [← mulVec_mulVec]
        _ = star v ⬝ᵥ M⁻¹ *ᵥ v := by rw [hSDu]
        _ = star v ⬝ᵥ (((r⁻¹ : ℝ) : 𝕜) • v) := by rw [hMinv_v]
        _ = ((r⁻¹ : ℝ) : 𝕜) := by rw [dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
    rw [hq, RCLike.ofReal_nonneg] at hpsd
    have : r⁻¹ < 0 := inv_lt_zero.mpr hr_lt
    linarith

/-- **Spectral characterization of inverse Loewner monotonicity**: under `C ≤ D` with
`D.IsHermitian` and `IsUnit D`, `D⁻¹ * C` has no eigenvalues in `(-∞, 0]` iff `D⁻¹ ≤ C⁻¹`. -/
theorem IsHermitian.disjoint_spectrum_iff_inv_le_inv {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] {C D : Matrix m m 𝕜}
    (hD : D.IsHermitian) (hDu : IsUnit D) (hCD : C ≤ D) :
    (∀ r : ℝ, r ≤ 0 → (r : ℂ) ∉ spectrum ℂ ((D⁻¹ * C).map (cplxEmbed 𝕜))) ↔ D⁻¹ ≤ C⁻¹ := by
  constructor
  · intro hspec
    have hCu : IsUnit C := by
      by_contra hCnot
      have hCdet : C.det = 0 := by
        rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hCnot
        exact hCnot
      apply hspec 0 le_rfl
      rw [ofReal_mem_spectrum_cplxEmbed_iff, RCLike.ofReal_zero, zero_smul, zero_sub,
        det_neg, det_mul, hCdet, mul_zero, mul_zero]
    exact (disjoint_spectrum_iff_inv_le_inv_of_isUnit hD hCu hDu hCD).mp hspec
  · intro hinv
    have hCu : IsUnit C := isUnit_of_inv_le_inv hDu hCD hinv
    exact (disjoint_spectrum_iff_inv_le_inv_of_isUnit hD hCu hDu hCD).mpr hinv

/-- **Convex-segment nonsingularity characterization of inverse Loewner monotonicity**: under
`C ≤ D` with `D.IsHermitian` and `IsUnit D`, `((1 - t) • C + t • D).det ≠ 0` for all `t ∈ [0, 1]`
iff `D⁻¹ ≤ C⁻¹`. -/
theorem IsHermitian.inv_le_inv_iff_det_convex_combo_ne_zero {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] {C D : Matrix m m 𝕜}
    (hD : D.IsHermitian) (hDu : IsUnit D) (hCD : C ≤ D) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (((1 - t) • C + t • D)).det ≠ 0) ↔ D⁻¹ ≤ C⁻¹ :=
  (det_convex_combo_ne_zero_iff_disjoint_spectrum hDu).trans
    (hD.disjoint_spectrum_iff_inv_le_inv hDu hCD)

end SpectralChar

/-! ### 3. Kernel–Inertia Characterization of Pseudoinverse Monotonicity -/

section KernelInertiaChar

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]

private lemma ker_mulVecLin_conj_fromBlocks_zero {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] {V : Matrix m (n₁ ⊕ n₂) 𝕜} (hV₁ : Vᴴ * V = 1)
    {A₀ : Matrix n₁ n₁ 𝕜} (hA₀u : IsUnit A₀) {A : Matrix m m 𝕜}
    (hA : A = V * Matrix.fromBlocks A₀ 0 0 0 * Vᴴ) (x : m → 𝕜) :
    A *ᵥ x = 0 ↔ (Vᴴ *ᵥ x) ∘ Sum.inl = 0 := by
  have hmulVec_V : ∀ z : n₁ ⊕ n₂ → 𝕜, V *ᵥ z = 0 ↔ z = 0 := fun z ↦
    ⟨fun hz ↦ by
      have := congrArg (Vᴴ *ᵥ ·) hz
      rwa [mulVec_mulVec, hV₁, one_mulVec, mulVec_zero] at this,
     fun hz ↦ by rw [hz, mulVec_zero]⟩
  rw [hA, ← mulVec_mulVec, ← mulVec_mulVec, hmulVec_V, fromBlocks_mulVec]
  constructor
  · intro h
    have hinl : A₀ *ᵥ ((Vᴴ *ᵥ x) ∘ Sum.inl) = 0 := by
      ext i; simpa using congrFun h (Sum.inl i)
    exact (mulVec_injective_of_isUnit hA₀u).eq_iff' (mulVec_zero A₀) |>.mp hinl
  · intro h
    ext (i | i) <;> simp [h]

private lemma isHermitian_block_decomp [DecidableEq m] {C D : Matrix m m 𝕜}
    (hC : C.IsHermitian) (hD : D.IsHermitian) (hCD : C ≤ D) :
    let rType := {i : m // hC.eigenvalues i ≠ 0}
    let kType := {i : m // hC.eigenvalues i = 0}
    ∃ (V : Matrix m (rType ⊕ kType) 𝕜) (C₀ D₁₁ : Matrix rType rType 𝕜)
      (D₁₂ : Matrix rType kType 𝕜) (D₂₂ : Matrix kType kType 𝕜),
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ Vᴴ * C * V = Matrix.fromBlocks C₀ 0 0 0 ∧
      C = V * Matrix.fromBlocks C₀ 0 0 0 * Vᴴ ∧
      IsUnit C₀ ∧ C₀.IsHermitian ∧ Fintype.card rType = C.rank ∧
      C.pinv = V * Matrix.fromBlocks C₀⁻¹ 0 0 0 * Vᴴ ∧
      Vᴴ * D * V = Matrix.fromBlocks D₁₁ D₁₂ D₁₂ᴴ D₂₂ ∧
      D = V * Matrix.fromBlocks D₁₁ D₁₂ D₁₂ᴴ D₂₂ * Vᴴ ∧
      D₁₁.IsHermitian ∧ D₂₂.IsHermitian ∧
      (Matrix.fromBlocks (D₁₁ - C₀) D₁₂ D₁₂ᴴ D₂₂).PosSemidef := by
  intro rType kType
  obtain ⟨V, C₀, hVV₁, hVV₂, hVCV, hC₀u, hC₀h, hcard, hCpinv⟩ :=
    hC.exists_unitary_fromBlocks_diag_zero
  let Dblk := Vᴴ * D * V
  let D₁₁ := Dblk.toBlocks₁₁
  let D₁₂ := Dblk.toBlocks₁₂
  let D₂₂ := Dblk.toBlocks₂₂
  have hDblk_herm : Dblk.IsHermitian := isHermitian_conjTranspose_mul_mul V hD
  have hD₂₁_eq : Dblk.toBlocks₂₁ = D₁₂ᴴ := by
    ext i j; exact (hDblk_herm.apply (Sum.inr i) (Sum.inl j)).symm
  have hDblk_eq : Dblk = Matrix.fromBlocks D₁₁ D₁₂ D₁₂ᴴ D₂₂ := by
    rw [← hD₂₁_eq]; exact (fromBlocks_toBlocks Dblk).symm
  have hCeq : C = V * Matrix.fromBlocks C₀ 0 0 0 * Vᴴ := by
    calc C = (V * Vᴴ) * C * (V * Vᴴ) := by rw [hVV₂, Matrix.one_mul, Matrix.mul_one]
      _ = V * (Vᴴ * C * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * Matrix.fromBlocks C₀ 0 0 0 * Vᴴ := by rw [hVCV]
  have hDeq : D = V * Matrix.fromBlocks D₁₁ D₁₂ D₁₂ᴴ D₂₂ * Vᴴ := by
    calc D = (V * Vᴴ) * D * (V * Vᴴ) := by rw [hVV₂, Matrix.one_mul, Matrix.mul_one]
      _ = V * Dblk * Vᴴ := by simp only [Dblk, Matrix.mul_assoc]
      _ = V * Matrix.fromBlocks D₁₁ D₁₂ D₁₂ᴴ D₂₂ * Vᴴ := by rw [hDblk_eq]
  have hdiff_psd : (Matrix.fromBlocks (D₁₁ - C₀) D₁₂ D₁₂ᴴ D₂₂).PosSemidef := by
    have hVdiff : Vᴴ * (D - C) * V = Matrix.fromBlocks (D₁₁ - C₀) D₁₂ D₁₂ᴴ D₂₂ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, show Vᴴ * D * V = Dblk from rfl, hDblk_eq, hVCV]
      ext (i | i) (j | j) <;> simp
    rw [← hVdiff]
    exact (Matrix.le_iff.mp hCD).conjTranspose_mul_mul_same V
  exact ⟨V, C₀, D₁₁, D₁₂, D₂₂, hVV₁, hVV₂, hVCV, hCeq, hC₀u, hC₀h, hcard, hCpinv,
    hDblk_eq, hDeq, hDblk_herm.submatrix Sum.inl, hDblk_herm.submatrix Sum.inr, hdiff_psd⟩

private lemma block_toBlocks₂₂_eq_zero_of_posInertia_le {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Finite n₂] [DecidableEq n₂]
    {V : Matrix m (n₁ ⊕ n₂) 𝕜} (hVV₁ : Vᴴ * V = 1)
    {D : Matrix m m 𝕜} (hD : D.IsHermitian)
    {C₀ D₁₁ : Matrix n₁ n₁ 𝕜} {D₁₂ : Matrix n₁ n₂ 𝕜} {D₂₂ : Matrix n₂ n₂ 𝕜}
    (hC₀h : C₀.IsHermitian) (hD₁₁h : D₁₁.IsHermitian) (hD₂₂h : D₂₂.IsHermitian)
    (hVDV : Vᴴ * D * V = Matrix.fromBlocks D₁₁ D₁₂ D₁₂ᴴ D₂₂)
    (hdiff_psd : (Matrix.fromBlocks (D₁₁ - C₀) D₁₂ D₁₂ᴴ D₂₂).PosSemidef)
    (hpos_le : hD.posInertia ≤ hC₀h.posInertia) : D₂₂ = 0 := by
  classical
  have := Fintype.ofFinite n₂
  have hD₂₂_psd : D₂₂.PosSemidef := by
    simpa only [toBlocks_fromBlocks₂₂] using hdiff_psd.toBlocks₂₂
  by_contra hD₂₂_ne
  have heigs_ne : hD₂₂h.eigenvalues ≠ 0 := fun h0 ↦
    hD₂₂_ne (hD₂₂h.eigenvalues_eq_zero_iff.mp h0)
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp heigs_ne
  let d : ℝ := hD₂₂h.eigenvalues k₀
  have hd_pos : 0 < d := lt_of_le_of_ne (hD₂₂_psd.eigenvalues_nonneg k₀) (Ne.symm hk₀)
  let y : n₂ → 𝕜 := ⇑(hD₂₂h.eigenvectorBasis k₀)
  have hy1 : star y ⬝ᵥ y = 1 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
      hD₂₂h.eigenvectorBasis.inner_eq_one k₀
  have hD₂₂y : D₂₂ *ᵥ y = (d : 𝕜) • y := by
    rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact hD₂₂h.mulVec_eigenvectorBasis k₀
  let Ycol : Matrix n₂ Unit 𝕜 := Matrix.replicateCol Unit y
  let W₀ : Matrix (n₁ ⊕ n₂) (n₁ ⊕ Unit) 𝕜 := Matrix.fromBlocks 1 0 0 Ycol
  have hYcol_mul : Ycolᴴ * Ycol = 1 := by
    ext i j; fin_cases i; fin_cases j
    simpa [Ycol, Matrix.mul_apply, conjTranspose_apply, dotProduct] using hy1
  have hW₀_conj : W₀ᴴ = Matrix.fromBlocks (1 : Matrix n₁ n₁ 𝕜) 0 0 Ycolᴴ := by
    simp [W₀, fromBlocks_conjTranspose]
  have hW₀_iso : W₀ᴴ * W₀ = 1 := by
    rw [hW₀_conj]; simp [W₀, fromBlocks_multiply, hYcol_mul]
  let W : Matrix m (n₁ ⊕ Unit) 𝕜 := V * W₀
  have hW_iso : Wᴴ * W = 1 := by
    calc Wᴴ * W = W₀ᴴ * (Vᴴ * V) * W₀ := by simp only [W, conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hVV₁, Matrix.mul_one, hW₀_iso]
  have hW_pos_le : (isHermitian_conjTranspose_mul_mul W hD).posInertia ≤ hC₀h.posInertia :=
    (Interlaces.conjTranspose_mul_mul hD hW_iso).posInertia_le.trans hpos_le
  let b : Matrix n₁ Unit 𝕜 := D₁₂ * Ycol
  let dMat : Matrix Unit Unit 𝕜 := diagonal (fun _ : Unit ↦ (d : 𝕜))
  have hdMat_def : Ycolᴴ * D₂₂ * Ycol = dMat := by
    ext i j; fin_cases i; fin_cases j
    have hdot : star y ⬝ᵥ D₂₂ *ᵥ y = (d : 𝕜) := by
      rw [hD₂₂y, dotProduct_smul, hy1, smul_eq_mul, mul_one]
    calc (Ycolᴴ * D₂₂ * Ycol) () ()
        = ∑ k, (∑ r, star (y r) * D₂₂ r k) * y k := by simp [Ycol, Matrix.mul_apply]
      _ = ∑ r, star (y r) * ∑ k, D₂₂ r k * y k := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
      _ = dMat () () := by simpa [dMat, dotProduct, mulVec] using hdot
  have hWDW : Wᴴ * D * W = Matrix.fromBlocks D₁₁ b bᴴ dMat := by
    calc Wᴴ * D * W = W₀ᴴ * (Vᴴ * D * V) * W₀ := by
          simp only [W, conjTranspose_mul, Matrix.mul_assoc]
      _ = Matrix.fromBlocks 1 0 0 Ycolᴴ * Matrix.fromBlocks D₁₁ D₁₂ D₁₂ᴴ D₂₂ *
            Matrix.fromBlocks 1 0 0 Ycol := by rw [hW₀_conj, hVDV]
      _ = Matrix.fromBlocks D₁₁ b bᴴ dMat := by
          rw [fromBlocks_multiply, fromBlocks_multiply]
          simp [b, hdMat_def, conjTranspose_mul]
  have hdMat_pd : dMat.PosDef := PosDef.diagonal (fun _ ↦ RCLike.ofReal_pos.mpr hd_pos)
  have hM_h : (Matrix.fromBlocks D₁₁ b bᴴ dMat).IsHermitian := by
    rw [← hWDW]; exact isHermitian_conjTranspose_mul_mul W hD
  have hhayn := hM_h.posInertia_fromBlocks_isUnit₂₂ hdMat_pd.isUnit
  have hdMat_pos : hdMat_pd.isHermitian.posInertia = 1 := by
    rw [posInertia_congr_eq rfl hdMat_pd.isHermitian
        (isHermitian_diagonal_of_self_adjoint _ (by ext; simp)),
      IsHermitian.posInertia_diagonal]
    simp [hd_pos]
  have hdiff_W : (Matrix.fromBlocks (D₁₁ - C₀) b bᴴ dMat).PosSemidef := by
    have hWdiff : W₀ᴴ * Matrix.fromBlocks (D₁₁ - C₀) D₁₂ D₁₂ᴴ D₂₂ * W₀ =
        Matrix.fromBlocks (D₁₁ - C₀) b bᴴ dMat := by
      rw [hW₀_conj, fromBlocks_multiply, fromBlocks_multiply]
      simp [b, hdMat_def, conjTranspose_mul]
    rw [← hWdiff]
    exact hdiff_psd.conjTranspose_mul_mul_same W₀
  let _ : Invertible dMat := hdMat_pd.isUnit.invertible
  have hC₀_le_schur : C₀ ≤ D₁₁ - b * dMat⁻¹ * bᴴ := by
    rw [Matrix.le_iff, show (D₁₁ - b * dMat⁻¹ * bᴴ) - C₀ = (D₁₁ - C₀) - b * dMat⁻¹ * bᴴ by abel]
    exact (hdMat_pd.fromBlocks₂₂ (D₁₁ - C₀) b).mp hdiff_W
  have hschur_h : (D₁₁ - b * dMat⁻¹ * bᴴ).IsHermitian :=
    hD₁₁h.sub (isHermitian_mul_mul_conjTranspose b hdMat_pd.isHermitian.inv)
  have hle_pos := hC₀h.posInertia_le_of_sub_posSemidef hschur_h hC₀_le_schur
  have hM_pos_eq : (isHermitian_conjTranspose_mul_mul W hD).posInertia =
      hschur_h.posInertia + 1 := by
    rw [posInertia_congr_eq hWDW (isHermitian_conjTranspose_mul_mul W hD) hM_h, hhayn, hdMat_pos]
  omega

/-- **Kernel–inertia characterization of pseudoinverse Loewner monotonicity**: for Hermitian
`C ≤ D`, `D.pinv ≤ C.pinv` holds if and only if `ker C = ker D` and
`hC.negInertia = hD.negInertia`. -/
theorem IsHermitian.pinv_le_pinv_iff_ker_eq_and_negInertia_eq {C D : Matrix m m 𝕜}
    (hC : C.IsHermitian) (hD : D.IsHermitian) (hCD : C ≤ D) :
    D.pinv ≤ C.pinv ↔
      LinearMap.ker C.mulVecLin = LinearMap.ker D.mulVecLin ∧ hC.negInertia = hD.negInertia := by
  classical
  obtain ⟨V, C₀, D₁₁, D₁₂, D₂₂, hVV₁, hVV₂, hVCV, hCeq, hC₀u, hC₀h, hcard, hCpinv,
      hVDV, hDeq, hD₁₁h, hD₂₂h, hdiff_psd⟩ := isHermitian_block_decomp hC hD hCD
  have hC₀_neg : hC₀h.negInertia = hC.negInertia :=
    negInertia_conj_fromBlocks_zero hVV₁ hVV₂ hC hC₀h hVCV
  have hC₀_pos : hC₀h.posInertia = hC.posInertia :=
    posInertia_conj_fromBlocks_zero hVV₁ hVV₂ hC hC₀h hVCV
  constructor
  · intro hpinv
    have hneg_eq : hC.negInertia = hD.negInertia := le_antisymm
      (by rw [← hC.negInertia_pinv, ← hD.negInertia_pinv]
          exact hD.pinv.negInertia_le_of_sub_posSemidef hC.pinv (Matrix.le_iff.mp hpinv))
      (hC.negInertia_le_of_sub_posSemidef hD (Matrix.le_iff.mp hCD))
    have hpos_eq : hC.posInertia = hD.posInertia := le_antisymm
      (hC.posInertia_le_of_sub_posSemidef hD hCD)
      (by rw [← hC.posInertia_pinv, ← hD.posInertia_pinv]
          exact hD.pinv.posInertia_le_of_sub_posSemidef hC.pinv hpinv)
    have hrank_eq : D.rank = C.rank := by
      rw [← hD.posInertia_add_negInertia_eq_rank, ← hC.posInertia_add_negInertia_eq_rank,
        hpos_eq, hneg_eq]
    have hD₂₂_zero : D₂₂ = 0 :=
      block_toBlocks₂₂_eq_zero_of_posInertia_le hVV₁ hD hC₀h hD₁₁h hD₂₂h hVDV hdiff_psd
        (by rw [← hpos_eq, hC₀_pos])
    have hD₁₂_zero : D₁₂ = 0 := by
      have h22 : (Matrix.fromBlocks (D₁₁ - C₀) D₁₂ D₁₂ᴴ D₂₂).toBlocks₂₂ = 0 := by
        simpa only [toBlocks_fromBlocks₂₂] using hD₂₂_zero
      simpa only [toBlocks_fromBlocks₁₂] using
        hdiff_psd.toBlocks₁₂_eq_zero_of_toBlocks₂₂_eq_zero h22
    have hDeq_diag : D = V * Matrix.fromBlocks D₁₁ 0 0 0 * Vᴴ := by
      rw [hDeq, hD₁₂_zero, hD₂₂_zero, conjTranspose_zero]
    have hD₁₁_rank : D₁₁.rank = Fintype.card {i : m // hC.eigenvalues i ≠ 0} := by
      rw [hcard, ← hrank_eq, ← rank_conjTranspose_mul_mul_of_unitary hVV₂ D,
        hVDV, hD₁₂_zero, hD₂₂_zero, conjTranspose_zero, rank_fromBlocks_zero, rank_zero, add_zero]
    have hD₁₁u : IsUnit D₁₁ :=
      mulVec_injective_iff_isUnit.mp ((Matrix.rank_eq_card_iff_mulVec_injective D₁₁).mp hD₁₁_rank)
    refine ⟨?_, hneg_eq⟩
    ext x
    simp only [LinearMap.mem_ker, mulVecLin_apply]
    rw [ker_mulVecLin_conj_fromBlocks_zero hVV₁ hC₀u hCeq x,
      ker_mulVecLin_conj_fromBlocks_zero hVV₁ hD₁₁u hDeq_diag x]
  · rintro ⟨hker, hneg_eq⟩
    have hD_off_zero : D₁₂ = 0 ∧ D₂₂ = 0 := by
      have hcol : ∀ k : {i : m // hC.eigenvalues i = 0},
          D₁₂.col k = 0 ∧ D₂₂.col k = 0 := fun k ↦ by
        let z : {i : m // hC.eigenvalues i ≠ 0} ⊕ {i : m // hC.eigenvalues i = 0} → 𝕜 :=
          Sum.elim 0 (Pi.single k 1)
        let y : m → 𝕜 := V *ᵥ z
        have hVHy_vec : Vᴴ *ᵥ y = z := by
          dsimp [y]; rw [mulVec_mulVec, hVV₁, one_mulVec]
        have hyC : C *ᵥ y = 0 := by
          rw [hCeq, ← mulVec_mulVec, ← mulVec_mulVec, hVHy_vec, fromBlocks_mulVec,
            show z ∘ Sum.inl = 0 from rfl, show z ∘ Sum.inr = Pi.single k 1 from rfl]
          simp only [Matrix.mulVec_zero, Matrix.zero_mulVec, add_zero, Sum.elim_zero_zero]
        have hy_ker : y ∈ LinearMap.ker D.mulVecLin := by
          rw [← hker, LinearMap.mem_ker, mulVecLin_apply]; exact hyC
        rw [LinearMap.mem_ker, mulVecLin_apply] at hy_ker
        have hVHy : (Vᴴ * D * V) *ᵥ z = 0 := by
          rw [← mulVec_mulVec, ← mulVec_mulVec, show V *ᵥ z = y from rfl, hy_ker, mulVec_zero]
        rw [hVDV, fromBlocks_mulVec,
          show z ∘ Sum.inl = 0 from rfl, show z ∘ Sum.inr = Pi.single k 1 from rfl] at hVHy
        simp only [mulVec_zero, zero_add] at hVHy
        refine ⟨?_, ?_⟩
        · ext i; simpa using congrFun hVHy (Sum.inl i)
        · ext i; simpa using congrFun hVHy (Sum.inr i)
      exact ⟨by ext i k; exact congrFun (hcol k).1 i, by ext i k; exact congrFun (hcol k).2 i⟩
    have hVDV_diag : Vᴴ * D * V = Matrix.fromBlocks D₁₁ 0 0 0 := by
      rw [hVDV, hD_off_zero.1, hD_off_zero.2, conjTranspose_zero]
    have hDeq_diag : D = V * Matrix.fromBlocks D₁₁ 0 0 0 * Vᴴ := by
      rw [hDeq, hD_off_zero.1, hD_off_zero.2, conjTranspose_zero]
    have hrank_eq : C.rank = D.rank := by
      have hc := C.rank_add_nullity; have hd := D.rank_add_nullity
      rw [nullity_def] at hc hd; rw [hker] at hc; omega
    have hD₁₁_rank : D₁₁.rank = Fintype.card {i : m // hC.eigenvalues i ≠ 0} := by
      rw [hcard, hrank_eq, ← rank_conjTranspose_mul_mul_of_unitary hVV₂ D,
        hVDV_diag, rank_fromBlocks_zero, rank_zero, add_zero]
    have hD₁₁u : IsUnit D₁₁ :=
      mulVec_injective_iff_isUnit.mp ((Matrix.rank_eq_card_iff_mulVec_injective D₁₁).mp hD₁₁_rank)
    have hC₀_le_D₁₁ : C₀ ≤ D₁₁ := by
      rw [Matrix.le_iff]
      simpa only [toBlocks_fromBlocks₁₁] using hdiff_psd.toBlocks₁₁
    have hD₁₁_neg : hD₁₁h.negInertia = hD.negInertia :=
      negInertia_conj_fromBlocks_zero hVV₁ hVV₂ hD hD₁₁h hVDV_diag
    have hpos_C₀_D₁₁ : hC₀h.posInertia = hD₁₁h.posInertia := by
      have hrc := hC₀h.posInertia_add_negInertia_eq_rank
      have hrd := hD₁₁h.posInertia_add_negInertia_eq_rank
      rw [rank_of_isUnit C₀ hC₀u, hC₀_neg, hneg_eq] at hrc
      rw [hD₁₁_rank, hD₁₁_neg] at hrd
      omega
    have hdet_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (((1 - t) • C₀ + t • D₁₁)).det ≠ 0 := by
      intro t ht
      let H := (1 - t) • C₀ + t • D₁₁
      have hHh : H.IsHermitian :=
        (hC₀h.smul (IsSelfAdjoint.all (1 - t))).add (hD₁₁h.smul (IsSelfAdjoint.all t))
      have hC₀H : C₀ ≤ H := by
        rw [Matrix.le_iff, show H - C₀ = t • (D₁₁ - C₀) by
          dsimp [H]; rw [sub_smul, one_smul, smul_sub]; abel]
        exact (Matrix.le_iff.mp hC₀_le_D₁₁).smul ht.1
      have hHD₁₁ : H ≤ D₁₁ := by
        rw [Matrix.le_iff, show D₁₁ - H = (1 - t) • (D₁₁ - C₀) by
          dsimp [H]; rw [sub_smul, one_smul, sub_smul, one_smul, smul_sub]; abel]
        exact (Matrix.le_iff.mp hC₀_le_D₁₁).smul (sub_nonneg.mpr ht.2)
      have hposH : hHh.posInertia = hC₀h.posInertia := by
        have h1 := hHh.posInertia_le_of_sub_posSemidef hD₁₁h hHD₁₁
        have h2 := hC₀h.posInertia_le_of_sub_posSemidef hHh hC₀H
        omega
      have hnegH : hHh.negInertia = hC₀h.negInertia := by
        have h1 := hC₀h.negInertia_le_of_sub_posSemidef hHh (Matrix.le_iff.mp hC₀H)
        have h2 := hHh.negInertia_le_of_sub_posSemidef hD₁₁h (Matrix.le_iff.mp hHD₁₁)
        omega
      have hrankH : H.rank = Fintype.card {i : m // hC.eigenvalues i ≠ 0} := by
        rw [← hHh.posInertia_add_negInertia_eq_rank, hposH, hnegH,
          hC₀h.posInertia_add_negInertia_eq_rank, rank_of_isUnit C₀ hC₀u]
      exact ((isUnit_iff_isUnit_det H).mp
        (mulVec_injective_iff_isUnit.mp
          ((Matrix.rank_eq_card_iff_mulVec_injective H).mp hrankH))).ne_zero
    have hinv_le : D₁₁⁻¹ ≤ C₀⁻¹ :=
      (hD₁₁h.inv_le_inv_iff_det_convex_combo_ne_zero hD₁₁u hC₀_le_D₁₁).mp hdet_seg
    exact pinv_le_pinv_of_conj_fromBlocks_zero hCpinv
      (pinv_conj_fromBlocks_zero hVV₁ hD₁₁u hDeq_diag) hinv_le

/-- **Positive-semidefinite pseudoinverse monotonicity**: for positive-semidefinite `C ≤ D`,
`D.pinv ≤ C.pinv` holds if and only if `ker C = ker D`. -/
theorem PosSemidef.pinv_le_pinv_iff_ker_eq {C D : Matrix m m 𝕜} (hC : C.PosSemidef)
    (hCD : C ≤ D) :
    D.pinv ≤ C.pinv ↔ LinearMap.ker C.mulVecLin = LinearMap.ker D.mulVecLin := by
  have hD : D.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (hC.nonneg.trans hCD)
  rw [hC.isHermitian.pinv_le_pinv_iff_ker_eq_and_negInertia_eq hD.isHermitian hCD]
  exact and_iff_left (by rw [hC.negInertia_eq_zero, hD.negInertia_eq_zero])

end KernelInertiaChar

/-! ### 4. Constant-Rank Equivalence for Pseudoinverse Monotonicity -/

section ConstantRank

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]

/-- **Constant-rank equivalence for pseudoinverse monotonicity**: for Hermitian `C ≤ D`,
the following are equivalent:
1. `D.pinv ≤ C.pinv`;
2. `((1 - t) • C + t • D).rank = C.rank` for every `t ∈ [0, 1]`;
3. `ker C = ker D` and `hC.negInertia = hD.negInertia`. -/
theorem IsHermitian.tfae_pinv_le_pinv {C D : Matrix m m 𝕜}
    (hC : C.IsHermitian) (hD : D.IsHermitian) (hCD : C ≤ D) :
    List.TFAE [
      D.pinv ≤ C.pinv,
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (((1 - t) • C + t • D)).rank = C.rank,
      LinearMap.ker C.mulVecLin = LinearMap.ker D.mulVecLin ∧ hC.negInertia = hD.negInertia
    ] := by
  classical
  tfae_have 1 ↔ 3 := hC.pinv_le_pinv_iff_ker_eq_and_negInertia_eq hD hCD
  tfae_have 1 → 2 := fun hpinv t ht ↦ by
    have hH : ((1 - t) • C + t • D).IsHermitian :=
      (hC.smul (IsSelfAdjoint.all (1 - t))).add (hD.smul (IsSelfAdjoint.all t))
    have hCH : C ≤ (1 - t) • C + t • D := by
      rw [Matrix.le_iff, show (1 - t) • C + t • D - C = t • (D - C) by
        rw [sub_smul, one_smul, smul_sub]; abel]
      exact (Matrix.le_iff.mp hCD).smul ht.1
    have hHD : (1 - t) • C + t • D ≤ D := by
      rw [Matrix.le_iff, show D - ((1 - t) • C + t • D) = (1 - t) • (D - C) by
        rw [sub_smul, one_smul, sub_smul, one_smul, smul_sub]; abel]
      exact (Matrix.le_iff.mp hCD).smul (sub_nonneg.mpr ht.2)
    have ⟨_, hneg⟩ := (hC.pinv_le_pinv_iff_ker_eq_and_negInertia_eq hD hCD).mp hpinv
    have hpos : hC.posInertia = hD.posInertia := le_antisymm
      (hC.posInertia_le_of_sub_posSemidef hD hCD)
      (by rw [← hC.posInertia_pinv, ← hD.posInertia_pinv]
          exact hD.pinv.posInertia_le_of_sub_posSemidef hC.pinv hpinv)
    have hposH : hH.posInertia = hC.posInertia := by
      have h1 := hH.posInertia_le_of_sub_posSemidef hD hHD
      have h2 := hC.posInertia_le_of_sub_posSemidef hH hCH
      omega
    have hnegH : hH.negInertia = hC.negInertia := by
      have h1 := hC.negInertia_le_of_sub_posSemidef hH (Matrix.le_iff.mp hCH)
      have h2 := hH.negInertia_le_of_sub_posSemidef hD (Matrix.le_iff.mp hHD)
      omega
    rw [← hH.posInertia_add_negInertia_eq_rank, hposH, hnegH, hC.posInertia_add_negInertia_eq_rank]
  tfae_have 2 → 1 := fun hrank ↦ by
    obtain ⟨V, C₀, D₁₁, D₁₂, D₂₂, hVV₁, hVV₂, hVCV, _, hC₀u, hC₀h, hcard, hCpinv,
        hVDV, hDeq, hD₁₁h, _, hdiff_psd⟩ := isHermitian_block_decomp hC hD hCD
    let H₁₁ : ℝ → Matrix {i : m // hC.eigenvalues i ≠ 0} {i : m // hC.eigenvalues i ≠ 0} 𝕜 :=
      fun t ↦ (1 - t) • C₀ + t • D₁₁
    have hVHV (t : ℝ) :
        Vᴴ * ((1 - t) • C + t • D) * V =
          Matrix.fromBlocks (H₁₁ t) (t • D₁₂) (t • D₁₂ᴴ) (t • D₂₂) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, hVCV, hVDV]
      ext (i | i) (j | j) <;> simp [H₁₁]
    have hcont_H₁₁ : Continuous H₁₁ :=
      Continuous.add (Continuous.smul (continuous_const.sub continuous_id) continuous_const)
        (Continuous.smul continuous_id continuous_const)
    have hC₀det : C₀.det ≠ 0 := ((isUnit_iff_isUnit_det C₀).mp hC₀u).ne_zero
    have hopen : IsOpen {t : ℝ | (H₁₁ t).det ≠ 0} :=
      isOpen_ne.preimage (continuous_id.matrix_det.comp hcont_H₁₁)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 (by simpa [H₁₁] using hC₀det)
    have hD₂₂_eq : ∀ t ∈ Set.Ioo (0 : ℝ) (min ε 1),
        D₂₂ = t • (D₁₂ᴴ * (H₁₁ t)⁻¹ * D₁₂) := fun t ht ↦ by
      have ht_ball : t ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
        exact ht.2.trans_le (min_le_left ε 1)
      have hHt_u : IsUnit (H₁₁ t) :=
        (isUnit_iff_isUnit_det (H₁₁ t)).mpr (isUnit_iff_ne_zero.mpr (hball ht_ball))
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans (min_le_right ε 1)⟩
      have hrk_t : (Matrix.fromBlocks (H₁₁ t) (t • D₁₂) (t • D₁₂ᴴ) (t • D₂₂)).rank = C.rank := by
        rw [← hVHV t, rank_conjTranspose_mul_mul_of_unitary hVV₂ ((1 - t) • C + t • D),
          hrank t htIcc]
      rw [rank_fromBlocks_eq_card_add_of_isUnit₁₁ _ _ _ hHt_u, hcard] at hrk_t
      have hmat0 : t • D₂₂ - (t • D₁₂ᴴ) * (H₁₁ t)⁻¹ * (t • D₁₂) = 0 :=
        rank_eq_zero_iff_of_field.mp (by omega)
      have hmat : t • D₂₂ = t • (t • (D₁₂ᴴ * (H₁₁ t)⁻¹ * D₁₂)) := by
        rw [sub_eq_zero] at hmat0
        simpa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc] using hmat0
      have hinv := congrArg (t⁻¹ • ·) hmat
      simpa [smul_smul, ← mul_assoc, inv_mul_cancel₀ ht.1.ne'] using hinv
    have htend_rhs :
        Filter.Tendsto (fun t : ℝ ↦ t • (D₁₂ᴴ * (H₁₁ t)⁻¹ * D₁₂))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hinv_cont : ContinuousAt (fun t : ℝ ↦ (H₁₁ t)⁻¹) 0 :=
        hcont_H₁₁.continuousAt.matrix_inv (by simpa [H₁₁] using hC₀det)
      have hmul_cont : ContinuousAt (fun t : ℝ ↦ D₁₂ᴴ * (H₁₁ t)⁻¹ * D₁₂) 0 :=
        ((continuous_const.matrix_mul continuous_id).matrix_mul
          continuous_const).continuousAt.comp hinv_cont
      exact ((continuousAt_id.smul hmul_cont).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
        (by simp)
    have hD₂₂_zero : D₂₂ = 0 := by
      have hIoo : Set.Ioo (0 : ℝ) (min ε 1) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        Ioo_mem_nhdsGT (lt_min hε zero_lt_one)
      exact tendsto_nhds_unique
        (tendsto_const_nhds.congr' (Filter.eventually_of_mem hIoo hD₂₂_eq)) htend_rhs
    have hD₁₂_zero : D₁₂ = 0 := by
      simpa only [toBlocks_fromBlocks₁₂] using
        hdiff_psd.toBlocks₁₂_eq_zero_of_toBlocks₂₂_eq_zero (by simpa using hD₂₂_zero)
    have hDeq_diag : D = V * Matrix.fromBlocks D₁₁ 0 0 0 * Vᴴ := by
      rw [hDeq, hD₁₂_zero, hD₂₂_zero, conjTranspose_zero]
    have hC₀_le_D₁₁ : C₀ ≤ D₁₁ := by
      rw [Matrix.le_iff]
      simpa only [toBlocks_fromBlocks₁₁] using hdiff_psd.toBlocks₁₁
    have hH₁₁_rank : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (H₁₁ t).rank = Fintype.card {i : m // hC.eigenvalues i ≠ 0} := fun t ht ↦ by
      have hVHV_diag : Vᴴ * ((1 - t) • C + t • D) * V = Matrix.fromBlocks (H₁₁ t) 0 0 0 := by
        rw [hVHV t, hD₁₂_zero, hD₂₂_zero, conjTranspose_zero]
        simp only [smul_zero]
      rw [hcard, ← hrank t ht, ← rank_conjTranspose_mul_mul_of_unitary hVV₂ ((1 - t) • C + t • D),
        hVHV_diag, rank_fromBlocks_zero, rank_zero, add_zero]
    have hD₁₁u : IsUnit D₁₁ := by
      have hrk1 := hH₁₁_rank 1 ⟨zero_le_one, le_rfl⟩
      simp only [H₁₁, sub_self, zero_smul, one_smul, zero_add] at hrk1
      exact mulVec_injective_iff_isUnit.mp
        ((Matrix.rank_eq_card_iff_mulVec_injective D₁₁).mp hrk1)
    have hdet_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (H₁₁ t).det ≠ 0 := fun t ht ↦
      ((isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp
        ((Matrix.rank_eq_card_iff_mulVec_injective (H₁₁ t)).mp (hH₁₁_rank t ht)))).ne_zero
    have hinv_le : D₁₁⁻¹ ≤ C₀⁻¹ :=
      (hD₁₁h.inv_le_inv_iff_det_convex_combo_ne_zero hD₁₁u hC₀_le_D₁₁).mp hdet_seg
    exact pinv_le_pinv_of_conj_fromBlocks_zero hCpinv
      (pinv_conj_fromBlocks_zero hVV₁ hD₁₁u hDeq_diag) hinv_le
  tfae_finish

/-- For Hermitian `C ≤ D`, `D.pinv ≤ C.pinv` holds iff `((1 - t) • C + t • D).rank = C.rank`
for all `t ∈ [0, 1]`. -/
theorem IsHermitian.pinv_le_pinv_iff_rank_convex_combo_eq {C D : Matrix m m 𝕜}
    (hC : C.IsHermitian) (hD : D.IsHermitian) (hCD : C ≤ D) :
    D.pinv ≤ C.pinv ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, (((1 - t) • C + t • D)).rank = C.rank :=
  (hC.tfae_pinv_le_pinv hD hCD).out 1 2

/-- For Hermitian `C ≤ D`, `D.pinv ≤ C.pinv` holds iff `t ↦ ((1 - t) • C + t • D).rank` is
constant on `[0, 1]`. -/
theorem IsHermitian.pinv_le_pinv_iff_rank_convex_combo_const {C D : Matrix m m 𝕜}
    (hC : C.IsHermitian) (hD : D.IsHermitian) (hCD : C ≤ D) :
    D.pinv ≤ C.pinv ↔ ∃ r : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, (((1 - t) • C + t • D)).rank = r := by
  rw [hC.pinv_le_pinv_iff_rank_convex_combo_eq hD hCD]
  refine ⟨fun h ↦ ⟨C.rank, h⟩, fun ⟨r, hr⟩ t ht ↦ ?_⟩
  have h0 := hr 0 ⟨le_rfl, zero_le_one⟩
  simp only [sub_zero, one_smul, zero_smul, add_zero] at h0
  rw [hr t ht, h0]

end ConstantRank

/-! ### 5. `Fin 2` Positive and Sharpness Witnesses (under standard Lean axioms)-/

section Witnesses

/-- Nontrivial `Fin 2` singular positive-semidefinite witness: `C = diag(1, 0) ≤ D = diag(2, 0)`
satisfies `D.pinv ≤ C.pinv` with `ker C = ker D` and constant rank `1` on `[0, 1]`. -/
theorem exists_fin_two_singular_psd_pinv_le_pinv {𝕜 : Type*} [RCLike 𝕜] :
    ∃ C D : Matrix (Fin 2) (Fin 2) 𝕜,
      C.PosSemidef ∧ D.PosSemidef ∧ C.det = 0 ∧ D.det = 0 ∧ C ≤ D ∧
      LinearMap.ker C.mulVecLin = LinearMap.ker D.mulVecLin ∧
      D.pinv ≤ C.pinv ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (((1 - t) • C + t • D)).rank = 1 := by
  let C : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal (fun i ↦ ((![1, 0] i : ℝ) : 𝕜))
  let D : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal (fun i ↦ ((![2, 0] i : ℝ) : 𝕜))
  have hC_psd : C.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp
  have hD_psd : D.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp
  have hCD : C ≤ D := by
    rw [Matrix.le_iff, show D - C = diagonal (fun i ↦ ((![1, 0] i : ℝ) : 𝕜)) by
      ext i j; fin_cases i <;> fin_cases j <;> simp [C, D]; norm_cast]
    exact hC_psd
  have hCker : ∀ x : Fin 2 → 𝕜, C *ᵥ x = 0 ↔ x 0 = 0 := fun x ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa [C, mulVec_diagonal] using congrFun h 0
    · ext i; fin_cases i <;> simp [C, mulVec_diagonal, h]
  have hDker : ∀ x : Fin 2 → 𝕜, D *ᵥ x = 0 ↔ x 0 = 0 := fun x ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa [D, mulVec_diagonal] using congrFun h 0
    · ext i; fin_cases i <;> simp [D, mulVec_diagonal, h]
  have hker : LinearMap.ker C.mulVecLin = LinearMap.ker D.mulVecLin := by
    ext x; simp only [LinearMap.mem_ker, mulVecLin_apply, hCker, hDker]
  have hpinv : D.pinv ≤ C.pinv :=
    (hC_psd.pinv_le_pinv_iff_ker_eq hCD).mpr hker
  have hrank : ∀ t ∈ Set.Icc (0 : ℝ) 1, (((1 - t) • C + t • D)).rank = 1 := by
    have h1 := (hC_psd.isHermitian.pinv_le_pinv_iff_rank_convex_combo_eq
      hD_psd.isHermitian hCD).mp hpinv
    have hCrank : C.rank = 1 := by
      rw [rank_diagonal]
      have : Fintype.card {i : Fin 2 // ((![1, 0] i : ℝ) : 𝕜) ≠ 0} = 1 := by
        rw [Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_two]; simp
      exact this
    simpa only [hCrank] using h1
  refine ⟨C, D, hC_psd, hD_psd, ?_, ?_, hCD, hker, hpinv, hrank⟩
  · rw [det_diagonal, Fin.prod_univ_two]; simp
  · rw [det_diagonal, Fin.prod_univ_two]; simp

/-- Nontrivial `Fin 2` indefinite witness: `C = diag(1, -2) ≤ D = diag(2, -1)` satisfies
`D.pinv ≤ C.pinv`, positive-segment nonsingularity, and spectral disjointness from `(-∞, 0]`. -/
theorem exists_fin_two_indefinite_pinv_le_pinv {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (C D : Matrix (Fin 2) (Fin 2) 𝕜) (hC : C.IsHermitian) (hD : D.IsHermitian),
      ¬ C.PosSemidef ∧ ¬ D.PosSemidef ∧ C ≤ D ∧ IsUnit C ∧ IsUnit D ∧
      hC.negInertia = 1 ∧ hD.negInertia = 1 ∧ D.pinv ≤ C.pinv ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (((1 - t) • C + t • D)).det ≠ 0) ∧
      (∀ r : ℝ, r ≤ 0 → (r : ℂ) ∉ spectrum ℂ ((D⁻¹ * C).map (cplxEmbed 𝕜))) := by
  let C₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -2]
  let D₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, -1]
  let C : Matrix (Fin 2) (Fin 2) 𝕜 := C₀.map (algebraMap ℝ 𝕜)
  let D : Matrix (Fin 2) (Fin 2) 𝕜 := D₀.map (algebraMap ℝ 𝕜)
  have hC : C.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [C, C₀]
  have hD : D.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [D, D₀]
  have hC_npsd : ¬ C.PosSemidef := fun h ↦ by
    have h1 := h.diag_nonneg (i := 1)
    simp only [C, C₀, map_apply, diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.algebraMap_eq_ofReal, RCLike.ofReal_neg, RCLike.ofReal_ofNat,
      Left.nonneg_neg_iff] at h1
    exact absurd h1 (by norm_num : (0 : 𝕜) < 2).not_ge
  have hD_npsd : ¬ D.PosSemidef := fun h ↦ by
    have h1 := h.diag_nonneg (i := 1)
    simp only [D, D₀, map_apply, diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.algebraMap_eq_ofReal, RCLike.ofReal_neg, RCLike.ofReal_one,
      Left.nonneg_neg_iff] at h1
    exact absurd h1 one_pos.not_ge
  have hCD : C ≤ D := by
    have hsub : D₀ - C₀ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [C₀, D₀] <;> norm_num
    rw [Matrix.le_iff, show D - C = (D₀ - C₀).map (algebraMap ℝ 𝕜) by ext i j; simp [C, D], hsub]
    simpa using (PosSemidef.one : (1 : Matrix (Fin 2) (Fin 2) 𝕜).PosSemidef)
  have hCu : IsUnit C := by
    dsimp only [C]; rw [isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      isUnit_iff_ne_zero, det_diagonal, Fin.prod_univ_two]; simp
  have hDu : IsUnit D := by
    dsimp only [D]; rw [isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      isUnit_iff_ne_zero, det_diagonal, Fin.prod_univ_two]; simp
  have hCneg : hC.negInertia = 1 := by
    have hCeq : C = diagonal (fun i : Fin 2 ↦ ((![1, -2] i : ℝ) : 𝕜)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [C, C₀]
    rw [negInertia_congr_eq hCeq hC (isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)),
      IsHermitian.negInertia_diagonal, Finset.card_filter, Fin.sum_univ_two]; norm_num
  have hDneg : hD.negInertia = 1 := by
    have hDeq : D = diagonal (fun i : Fin 2 ↦ ((![2, -1] i : ℝ) : 𝕜)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D, D₀]
    rw [negInertia_congr_eq hDeq hD (isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)),
      IsHermitian.negInertia_diagonal, Finset.card_filter, Fin.sum_univ_two]; norm_num
  have hinv : D⁻¹ ≤ C⁻¹ := by
    rw [Matrix.le_iff]
    have hCinv : C⁻¹ = (diagonal ![1, -(2 : ℝ)⁻¹]).map (algebraMap ℝ 𝕜) := by
      rw [← IsUnit.pinv_eq_inv hCu, show C = diagonal (fun i : Fin 2 ↦ ((![1, -2] i : ℝ) : 𝕜)) by
        ext i j; fin_cases i <;> fin_cases j <;> simp [C, C₀], pinv_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hDinv : D⁻¹ = (diagonal ![(2 : ℝ)⁻¹, -1]).map (algebraMap ℝ 𝕜) := by
      rw [← IsUnit.pinv_eq_inv hDu, show D = diagonal (fun i : Fin 2 ↦ ((![2, -1] i : ℝ) : 𝕜)) by
        ext i j; fin_cases i <;> fin_cases j <;> simp [D, D₀], pinv_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hsub : (diagonal ![1, -(2 : ℝ)⁻¹] - diagonal ![(2 : ℝ)⁻¹, -1] : Matrix (Fin 2) (Fin 2) ℝ) =
        diagonal (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    have heq : C⁻¹ - D⁻¹ = diagonal (fun _ : Fin 2 ↦ ((2 : ℝ)⁻¹ : 𝕜)) := by
      rw [hCinv, hDinv, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_sub, hsub]
      ext i j; fin_cases i <;> fin_cases j <;> simp [RCLike.algebraMap_eq_ofReal]
    rw [heq, posSemidef_diagonal_iff]; intro _; positivity
  have hpinv : D.pinv ≤ C.pinv := by rwa [IsUnit.pinv_eq_inv hCu, IsUnit.pinv_eq_inv hDu]
  exact ⟨C, D, hC, hD, hC_npsd, hD_npsd, hCD, hCu, hDu, hCneg, hDneg, hpinv,
    (hD.inv_le_inv_iff_det_convex_combo_ne_zero hDu hCD).mpr hinv,
    (hD.disjoint_spectrum_iff_inv_le_inv hDu hCD).mpr hinv⟩

/-- Sharpness witness (`diag(-1, 1) ≤ diag(1, 1)`): kernels match (`ker C = ker D = ⊥`), yet
negative inertia drops (`1 ≠ 0`), rank drops at `t = 1/2`, and `D.pinv ≤ C.pinv` fails. -/
theorem exists_fin_two_ker_eq_not_pinv_le_pinv {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (C D : Matrix (Fin 2) (Fin 2) 𝕜) (hC : C.IsHermitian) (hD : D.IsHermitian),
      C ≤ D ∧ LinearMap.ker C.mulVecLin = LinearMap.ker D.mulVecLin ∧
      hC.negInertia ≠ hD.negInertia ∧
      (∃ t ∈ Set.Icc (0 : ℝ) 1, (((1 - t) • C + t • D)).rank ≠ C.rank) ∧
      ¬ (D.pinv ≤ C.pinv) := by
  let C₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-1, 1]
  let D₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let C : Matrix (Fin 2) (Fin 2) 𝕜 := C₀.map (algebraMap ℝ 𝕜)
  let D : Matrix (Fin 2) (Fin 2) 𝕜 := 1
  have hC : C.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [C, C₀]
  have hD : D.IsHermitian := isHermitian_one
  have hCD : C ≤ D := by
    have hsub : D₀ - C₀ = diagonal ![2, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [C₀, D₀]; norm_num
    rw [Matrix.le_iff, show D - C = (D₀ - C₀).map (algebraMap ℝ 𝕜) by
      ext i j; fin_cases i <;> fin_cases j <;> simp [C, C₀, D, D₀], hsub,
      show (diagonal (![2, 0] : Fin 2 → ℝ)).map (algebraMap ℝ 𝕜) =
        diagonal (fun i : Fin 2 ↦ ((![2, 0] i : ℝ) : 𝕜)) by
          ext i j; fin_cases i <;> fin_cases j <;> simp [RCLike.algebraMap_eq_ofReal]]
    exact posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp
  have hCu : IsUnit C := by
    dsimp only [C]; rw [isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      isUnit_iff_ne_zero, det_diagonal, Fin.prod_univ_two]; simp
  have hker : LinearMap.ker C.mulVecLin = LinearMap.ker D.mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr (mulVec_injective_of_isUnit hCu),
      LinearMap.ker_eq_bot.mpr (mulVec_injective_of_isUnit isUnit_one)]
  have hCneg : hC.negInertia = 1 := by
    have hCeq : C = diagonal (fun i : Fin 2 ↦ ((![-1, 1] i : ℝ) : 𝕜)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [C, C₀]
    rw [negInertia_congr_eq hCeq hC (isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)),
      IsHermitian.negInertia_diagonal, Finset.card_filter, Fin.sum_univ_two]; norm_num
  have hDneg : hD.negInertia = 0 := by
    have hDeq : D = diagonal (fun _ : Fin 2 ↦ ((1 : ℝ) : 𝕜)) := by
      ext i j; by_cases hij : i = j <;> simp [D, hij]
    rw [negInertia_congr_eq hDeq hD
        (isHermitian_diagonal_of_self_adjoint (fun _ : Fin 2 ↦ ((1 : ℝ) : 𝕜)) (by ext i; simp)),
      IsHermitian.negInertia_diagonal, Finset.card_filter, Fin.sum_univ_two]; norm_num
  have hrank_drop : ∃ t ∈ Set.Icc (0 : ℝ) 1, (((1 - t) • C + t • D)).rank ≠ C.rank := by
    refine ⟨(2 : ℝ)⁻¹, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hmidR : (1 - (2 : ℝ)⁻¹) • C₀ + (2 : ℝ)⁻¹ • D₀ = diagonal ![0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [C₀, D₀]; norm_num
    have hmid : (1 - (2 : ℝ)⁻¹) • C + (2 : ℝ)⁻¹ • D =
        diagonal (fun i ↦ ((![0, 1] i : ℝ) : 𝕜)) := by
      have hmap : ((1 - (2 : ℝ)⁻¹) • C₀ + (2 : ℝ)⁻¹ • D₀).map (algebraMap ℝ 𝕜) =
          (1 - (2 : ℝ)⁻¹) • C + (2 : ℝ)⁻¹ • D := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [C, C₀, D, D₀, RCLike.real_smul_eq_coe_mul]
      rw [← hmap, hmidR]; ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hmid, rank_diagonal, rank_of_isUnit C hCu, Fintype.card_fin]
    have h1 : Fintype.card {i : Fin 2 // ((![0, 1] i : ℝ) : 𝕜) ≠ 0} = 1 := by
      rw [Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_two]; simp
    omega
  have hnot : ¬ (D.pinv ≤ C.pinv) := fun h ↦ by
    have heq := ((hC.pinv_le_pinv_iff_ker_eq_and_negInertia_eq hD hCD).mp h).2; omega
  exact ⟨C, D, hC, hD, hCD, hker, by omega, hrank_drop, hnot⟩

/-- Sharpness witness (`diag(0, 1) ≤ diag(1, 1)`): negative inertias match (`0 = 0`), yet
`ker C ≠ ker D`, rank jumps, and `D.pinv ≤ C.pinv` fails. -/
theorem exists_fin_two_negInertia_eq_not_pinv_le_pinv {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (C D : Matrix (Fin 2) (Fin 2) 𝕜) (hC : C.IsHermitian) (hD : D.IsHermitian),
      C.PosSemidef ∧ D.PosSemidef ∧ C ≤ D ∧ hC.negInertia = hD.negInertia ∧
      LinearMap.ker C.mulVecLin ≠ LinearMap.ker D.mulVecLin ∧
      (∃ t ∈ Set.Icc (0 : ℝ) 1, (((1 - t) • C + t • D)).rank ≠ C.rank) ∧
      ¬ (D.pinv ≤ C.pinv) := by
  let C : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal (fun i ↦ ((![0, 1] i : ℝ) : 𝕜))
  let D : Matrix (Fin 2) (Fin 2) 𝕜 := 1
  have hC_psd : C.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp
  have hD_psd : D.PosSemidef := PosSemidef.one
  have hCD : C ≤ D := by
    rw [Matrix.le_iff, show D - C = diagonal (fun i ↦ ((![1, 0] i : ℝ) : 𝕜)) by
      ext i j; fin_cases i <;> fin_cases j <;> simp [C, D]]
    exact posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp
  have hneg : hC_psd.isHermitian.negInertia = hD_psd.isHermitian.negInertia := by
    rw [hC_psd.negInertia_eq_zero, hD_psd.negInertia_eq_zero]
  have hker_ne : LinearMap.ker C.mulVecLin ≠ LinearMap.ker D.mulVecLin := fun h ↦ by
    have hv : Pi.single (0 : Fin 2) (1 : 𝕜) ∈ LinearMap.ker C.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]; ext i; fin_cases i <;> simp [C]
    rw [h, LinearMap.mem_ker, mulVecLin_apply] at hv
    simpa [D] using congrFun hv 0
  have hrank_jump : ∃ t ∈ Set.Icc (0 : ℝ) 1, (((1 - t) • C + t • D)).rank ≠ C.rank := by
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    simp only [sub_self, zero_smul, one_smul, zero_add, D, rank_one, Fintype.card_fin]
    rw [rank_diagonal]
    have h1 : Fintype.card {i : Fin 2 // ((![0, 1] i : ℝ) : 𝕜) ≠ 0} = 1 := by
      rw [Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_two]; simp
    omega
  have hnot : ¬ (D.pinv ≤ C.pinv) := fun h ↦
    hker_ne ((hC_psd.pinv_le_pinv_iff_ker_eq hCD).mp h)
  exact ⟨C, D, hC_psd.isHermitian, hD_psd.isHermitian, hC_psd, hD_psd, hCD, hneg, hker_ne,
    hrank_jump, hnot⟩

end Witnesses

end Matrix
