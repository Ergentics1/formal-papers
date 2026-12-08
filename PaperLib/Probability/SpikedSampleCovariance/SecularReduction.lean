module

public import PaperLib.Analysis.Matrix.SkewHermitianSpectral
public import PaperLib.Probability.SpikedSampleCovariance.SilversteinEdge

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.SpectralMeasure.Basic

/-!
# Secular Reduction and Deterministic BBP Eigenvalue Tracking

This module develops the deterministic linear-algebraic and spectral-analytic core of the
generalized Baik–Silverstein / Bai–Yao (BBP) phase transition:

1. **Companion sample covariance and nonzero-spectrum identification**:
   `Matrix.companionSampleCovariance A Z = (n : ℝ)⁻¹ • (Zᵀ * A * Z)` has the exact same
   zero-padded decreasing eigenvalues as `Matrix.anisotropicSampleCovariance A Z`.
2. **Spiked spectral decomposition**:
   any positive-semidefinite matrix `A` with top `r` eigenvalues `α` splits orthogonally as
   `A = U₁ * diagonal α * U₁ᵀ + B` with `U₁ᵀ * U₁ = 1`, `B.PosSemidef`, `B * U₁ = 0`,
   `CFC.sqrt B * U₁ = 0`, `(A - B).rank ≤ r`, and `λ₀(B) = λᵣ(A)`.
3. **Congruence and exact Weinstein–Aronszajn eigenvalue threshold equivalence**:
   for real `z > λ₀(S₀)`, `λᵢ(S₀ + W * diagonal α * Wᵀ) > z` if and only if
   `λᵢ(Wᵀ * (z • 1 - S₀)⁻¹ * W - diagonal α⁻¹) > 0` (and likewise with `≥`),
   handling arbitrary spike multiplicities and critical spikes without complex contour integration.
4. **Real companion Stieltjes evaluation and deterministic BBP deduction**:
   evaluating `realCompanionNegStieltjes c H z = ∫ (z - s)⁻¹ dμ_companion` at `silversteinPsi`
   and deducing all three BBP eigenvalue limit clauses from bulk-edge upper/lower bounds and
   bilinear resolvent convergence on rational `z > generalizedMPBulkEdge c H`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

section CompanionAndGram

/-- Companion `n × n` sample covariance matrix `(n : ℝ)⁻¹ • (Zᵀ * A * Z)`. -/
noncomputable def companionSampleCovariance {p n : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) (Z : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((n : ℝ)⁻¹) • (Zᵀ * A * Z)

theorem companionSampleCovariance_def {p n : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) (Z : Matrix (Fin p) (Fin n) ℝ) :
    companionSampleCovariance A Z = ((n : ℝ)⁻¹) • (Zᵀ * A * Z) := by rfl

/-- When `A` is positive semidefinite, `companionSampleCovariance A Z` factors as `Yᵀ * Y`
with `Y = (Real.sqrt n)⁻¹ • (CFC.sqrt A * Z)`, hence is positive semidefinite. -/
theorem companionSampleCovariance_eq_transpose_mul_self {p n : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (Z : Matrix (Fin p) (Fin n) ℝ) :
    companionSampleCovariance A Z =
      (((Real.sqrt (n : ℝ))⁻¹ • (CFC.sqrt A * Z))ᵀ) *
        ((Real.sqrt (n : ℝ))⁻¹ • (CFC.sqrt A * Z)) := by
  have hsqrt_herm : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).1
  have hsqrt_T : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hsqrt_herm.eq
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  rw [companionSampleCovariance_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n), Matrix.transpose_mul, hsqrt_T]
  conv_lhs => rw [← hsq]
  simp only [Matrix.mul_assoc]

theorem posSemidef_companionSampleCovariance {p n : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (Z : Matrix (Fin p) (Fin n) ℝ) :
    (companionSampleCovariance A Z).PosSemidef := by
  rw [companionSampleCovariance_eq_transpose_mul_self hA Z]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self ((Real.sqrt (n : ℝ))⁻¹ • (CFC.sqrt A * Z))

theorem isHermitian_companionSampleCovariance {p n : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (Z : Matrix (Fin p) (Fin n) ℝ) :
    (companionSampleCovariance A Z).IsHermitian :=
  (posSemidef_companionSampleCovariance hA Z).isHermitian

/-- `anisotropicSampleCovariance A Z` factors as `Y * Yᵀ` for the same rectangular matrix
`Y = (Real.sqrt n)⁻¹ • (CFC.sqrt A * Z)`. -/
theorem anisotropicSampleCovariance_eq_self_mul_transpose {p n : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) (Z : Matrix (Fin p) (Fin n) ℝ) :
    anisotropicSampleCovariance A Z =
      ((Real.sqrt (n : ℝ))⁻¹ • (CFC.sqrt A * Z)) *
        (((Real.sqrt (n : ℝ))⁻¹ • (CFC.sqrt A * Z))ᵀ) := by
  have hsqrt_herm : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).1
  have hsqrt_T : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hsqrt_herm.eq
  have hsc : Z.sampleCovariance = ((n : ℝ)⁻¹) • (Z * Zᵀ) := by
    ext i j
    simp only [Matrix.sampleCovariance_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fintype.card_fin, smul_eq_mul, star_trivial, one_div]
  rw [anisotropicSampleCovariance_def, hsc, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv,
    Real.mul_self_sqrt (Nat.cast_nonneg n), Matrix.transpose_mul, hsqrt_T]
  simp only [Matrix.mul_assoc]

private theorem sort_roots_X_pow_mul {d : ℕ} {P : Polynomial ℝ}
    (hP_nonneg : ∀ x ∈ P.roots, 0 ≤ x) (hP_ne : P ≠ 0) :
    ((Polynomial.X ^ d * P).roots.sort (· ≥ ·)) =
      (P.roots.sort (· ≥ ·)) ++ List.replicate d (0 : ℝ) := by
  have hX_ne : (Polynomial.X : Polynomial ℝ) ^ d ≠ 0 := pow_ne_zero d Polynomial.X_ne_zero
  have hroots : (Polynomial.X ^ d * P).roots = P.roots + Multiset.replicate d (0 : ℝ) := by
    rw [Polynomial.roots_mul (mul_ne_zero hX_ne hP_ne), Polynomial.roots_X_pow, add_comm,
      Multiset.nsmul_singleton]
  rw [hroots]
  have hperm : ((P.roots + Multiset.replicate d (0 : ℝ)).sort (· ≥ ·)).Perm
      ((P.roots.sort (· ≥ ·)) ++ List.replicate d (0 : ℝ)) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← Multiset.coe_add, Multiset.sort_eq,
      Multiset.coe_replicate]
  have hsorted :
      ((P.roots.sort (· ≥ ·)) ++ List.replicate d (0 : ℝ)).Pairwise (· ≥ ·) := by
    rw [List.pairwise_append]
    refine ⟨Multiset.pairwise_sort P.roots (· ≥ ·),
      List.pairwise_replicate.mpr (Or.inr le_rfl), fun x hx y hy ↦ ?_⟩
    rw [List.mem_replicate] at hy
    rw [hy.2]
    exact hP_nonneg x ((Multiset.mem_sort _).mp hx)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
    (Multiset.pairwise_sort _ (· ≥ ·)) hsorted

/-- For any real rectangular matrix `Y : Matrix (Fin p) (Fin n) ℝ`, the positive-semidefinite
matrices `Y * Yᵀ` and `Yᵀ * Y` have identical zero-padded decreasing eigenvalues
`nthEigenvalue j` for every `j : ℕ`. -/
theorem nthEigenvalue_mul_transpose_eq_transpose_mul {p n : ℕ}
    (Y : Matrix (Fin p) (Fin n) ℝ) (j : ℕ) :
    (posSemidef_self_mul_conjTranspose Y).isHermitian.nthEigenvalue j =
      (posSemidef_conjTranspose_mul_self Y).isHermitian.nthEigenvalue j := by
  have hchar_comm : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (hab : b ≤ a),
      (M * Mᵀ).charpoly = Polynomial.X ^ (a - b) * (Mᵀ * M).charpoly := by
    intro a b M hab
    have h := Matrix.charpoly_mul_comm' M Mᵀ
    have h1 : Polynomial.X ^ b * (M * Mᵀ).charpoly =
        Polynomial.X ^ b * (Polynomial.X ^ (a - b) * (Mᵀ * M).charpoly) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hab]
      simpa [Fintype.card_fin] using h
    exact mul_left_cancel₀ (pow_ne_zero b Polynomial.X_ne_zero) h1
  have haux : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (hab : b ≤ a),
      (posSemidef_self_mul_conjTranspose M).isHermitian.nthEigenvalue j =
        (posSemidef_conjTranspose_mul_self M).isHermitian.nthEigenvalue j := by
    intro a b M hab
    let h1 := (posSemidef_self_mul_conjTranspose M).isHermitian
    let h2 := (posSemidef_conjTranspose_mul_self M).isHermitian
    have hM1 : M * Mᴴ = M * Mᵀ := by simp [Matrix.conjTranspose_eq_transpose_of_trivial]
    have hM2 : Mᴴ * M = Mᵀ * M := by simp [Matrix.conjTranspose_eq_transpose_of_trivial]
    have hroots2_nn : ∀ x ∈ (Mᴴ * M).charpoly.roots, 0 ≤ x := by
      intro x hx
      have hmem : x ∈ List.ofFn h2.eigenvalues₀ := by
        rw [← h2.sort_roots_charpoly_eq_eigenvalues₀]
        simpa [Multiset.mem_sort] using hx
      rcases List.mem_ofFn.mp hmem with ⟨idx, rfl⟩
      exact (posSemidef_conjTranspose_mul_self M).eigenvalues₀_nonneg idx
    have hlist : List.ofFn h1.eigenvalues₀ =
        List.ofFn h2.eigenvalues₀ ++ List.replicate (a - b) (0 : ℝ) := by
      rw [← h1.sort_roots_charpoly_eq_eigenvalues₀,
        ← h2.sort_roots_charpoly_eq_eigenvalues₀, hM1, hchar_comm M hab, ← hM2]
      simp only [RCLike.re_to_real, Multiset.map_id']
      exact sort_roots_X_pow_mul hroots2_nn (Matrix.charpoly_monic _).ne_zero
    by_cases hj2 : j < b
    · have hj1 : j < a := lt_of_lt_of_le hj2 hab
      rw [h1.nthEigenvalue_of_lt (by simpa using hj1), h2.nthEigenvalue_of_lt (by simpa using hj2)]
      have hget := congrArg (fun l : List ℝ ↦ l[j]?) hlist
      rw [List.getElem?_append_left (by simp [hj2])] at hget
      simpa [hj1, hj2] using hget
    · rw [h2.nthEigenvalue_of_le (by simpa using not_lt.mp hj2)]
      by_cases hj1 : j < a
      · rw [h1.nthEigenvalue_of_lt (by simpa using hj1)]
        have hget := congrArg (fun l : List ℝ ↦ l[j]?) hlist
        have hle : (List.ofFn h2.eigenvalues₀).length ≤ j := by simp [not_lt.mp hj2]
        rw [List.getElem?_append_right hle] at hget
        have hsub : j - (List.ofFn h2.eigenvalues₀).length < a - b := by
          simp only [List.length_ofFn, Fintype.card_fin]; omega
        rw [List.getElem?_replicate, ite_eq_left_iff.mpr (fun h ↦ absurd hsub h)] at hget
        simpa [hj1] using hget
      · rw [h1.nthEigenvalue_of_le (by simpa using not_lt.mp hj1)]
  rcases le_total n p with hnp | hpn
  · exact haux Y hnp
  · have h := haux Yᵀ hpn
    have h1 : Yᵀ * (Yᵀ)ᴴ = Yᴴ * Y := by simp [Matrix.conjTranspose_eq_transpose_of_trivial]
    have h2 : (Yᵀ)ᴴ * Yᵀ = Y * Yᴴ := by simp [Matrix.conjTranspose_eq_transpose_of_trivial]
    have he1 := IsHermitian.nthEigenvalue_eq_of_charpoly_eq
      (posSemidef_self_mul_conjTranspose Yᵀ).isHermitian
      (posSemidef_conjTranspose_mul_self Y).isHermitian (congrArg Matrix.charpoly h1) j
    have he2 := IsHermitian.nthEigenvalue_eq_of_charpoly_eq
      (posSemidef_conjTranspose_mul_self Yᵀ).isHermitian
      (posSemidef_self_mul_conjTranspose Y).isHermitian (congrArg Matrix.charpoly h2) j
    linarith

/-- For any positive-semidefinite `A`, `anisotropicSampleCovariance A Z` and
`companionSampleCovariance A Z` have identical zero-padded decreasing eigenvalues `nthEigenvalue j`
for every `j : ℕ`. -/
theorem nthEigenvalue_anisotropicSampleCovariance_eq_companion {p n : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    (Z : Matrix (Fin p) (Fin n) ℝ) (j : ℕ) :
    (isHermitian_anisotropicSampleCovariance A Z).nthEigenvalue j =
      (isHermitian_companionSampleCovariance hA Z).nthEigenvalue j := by
  let Y : Matrix (Fin p) (Fin n) ℝ := (Real.sqrt (n : ℝ))⁻¹ • (CFC.sqrt A * Z)
  have h1 : anisotropicSampleCovariance A Z = Y * Yᴴ := by
    rw [anisotropicSampleCovariance_eq_self_mul_transpose A Z]
    simp only [Y, Matrix.conjTranspose_eq_transpose_of_trivial]
  have h2 : companionSampleCovariance A Z = Yᴴ * Y := by
    rw [companionSampleCovariance_eq_transpose_mul_self hA Z]
    simp only [Y, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (IsHermitian.nthEigenvalue_eq_of_charpoly_eq _
      (posSemidef_self_mul_conjTranspose Y).isHermitian (congrArg Matrix.charpoly h1) j).trans <|
    (nthEigenvalue_mul_transpose_eq_transpose_mul Y j).trans
      (IsHermitian.nthEigenvalue_eq_of_charpoly_eq
        (posSemidef_conjTranspose_mul_self Y).isHermitian _ (congrArg Matrix.charpoly h2.symm) j)

end CompanionAndGram

section SpikedDecomposition

/-- Orthogonal spiked decomposition of a positive-semidefinite `p × p` matrix `A` whose top `r`
eigenvalues equal `α`: `A = U₁ * diagonal α * U₁ᵀ + B` with orthonormal `U₁`,
positive-semidefinite `B`, `B * U₁ = 0`, `CFC.sqrt B * U₁ = 0`, `(A - B).rank ≤ r`, and
`λ₀(B) = λᵣ(A)`. -/
theorem PosSemidef.exists_spiked_decomp {p r : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (hr : r < p) {α : Fin r → ℝ}
    (hsp : ∀ i : Fin r, hA.isHermitian.nthEigenvalue i.val = α i) :
    ∃ (U₁ : Matrix (Fin p) (Fin r) ℝ) (B : Matrix (Fin p) (Fin p) ℝ) (hB : B.PosSemidef),
      U₁ᵀ * U₁ = 1 ∧
      B * U₁ = 0 ∧
      CFC.sqrt B * U₁ = 0 ∧
      A = U₁ * Matrix.diagonal α * U₁ᵀ + B ∧
      hB.isHermitian.nthEigenvalue 0 = hA.isHermitian.nthEigenvalue r ∧
      (A - B).rank ≤ r := by
  let hH := hA.isHermitian
  let e : Fin (Fintype.card (Fin p)) ≃ Fin p :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
  let U : Matrix (Fin p) (Fin p) ℝ := (hH.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
  have hU_ortho : Uᵀ * U = 1 := by
    have hmem : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hmem
    exact hmem
  have hU_ortho' : U * Uᵀ = 1 := by
    have hmem : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hmem
    exact hmem
  have hspec : A = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    have hst := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hst
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, Function.comp_id] using hst
  let idx : Fin r → Fin p := fun i ↦ e ⟨i.val, by simpa using lt_trans i.isLt hr⟩
  have hidx_inj : Function.Injective idx := fun i j hij ↦ by
    have h1 := e.injective hij
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  let dB : Fin p → ℝ := fun a ↦
    if (e.symm a).val < r then 0 else hH.eigenvalues a
  let U₁ : Matrix (Fin p) (Fin r) ℝ := Matrix.of fun a i ↦ U a (idx i)
  let B : Matrix (Fin p) (Fin p) ℝ := U * Matrix.diagonal dB * Uᵀ
  have hdB_nn : ∀ a, 0 ≤ dB a := fun a ↦ by
    dsimp only [dB]; split_ifs
    · exact le_rfl
    · exact hA.eigenvalues_nonneg a
  have hB_psd : B.PosSemidef := by
    have hdiag : (Matrix.diagonal dB).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hdB_nn
    simpa [B, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hdiag.mul_mul_conjTranspose_same U
  have hU₁T_U : U₁ᵀ * U = Matrix.of fun i b ↦ if idx i = b then (1 : ℝ) else 0 := by
    ext i b
    have h1 := congrFun (congrFun hU_ortho (idx i)) b
    simpa [U₁, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h1
  have hU_T_U₁ : Uᵀ * U₁ = Matrix.of fun a i ↦ if a = idx i then (1 : ℝ) else 0 := by
    ext a i
    have h1 := congrFun (congrFun hU_ortho a) (idx i)
    simpa [U₁, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h1
  have hU₁_ortho : U₁ᵀ * U₁ = 1 := by
    ext i j
    have h1 := congrFun (congrFun hU_ortho (idx i)) (idx j)
    simpa [U₁, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      hidx_inj.eq_iff] using h1
  have hBU₁ : B * U₁ = 0 := by
    rw [show B * U₁ = U * (Matrix.diagonal dB * (Uᵀ * U₁)) by simp [B, Matrix.mul_assoc]]
    have hmid : Matrix.diagonal dB * (Uᵀ * U₁) = 0 := by
      ext a i
      rw [Matrix.diagonal_mul, hU_T_U₁, Matrix.of_apply, Matrix.zero_apply]
      by_cases ha : a = idx i
      · subst ha
        simp only [↓reduceIte, mul_one, dB, idx, Equiv.symm_apply_apply, i.isLt]
      · simp [ha]
    rw [hmid, Matrix.mul_zero]
  have hsqrtB : CFC.sqrt B = U * Matrix.diagonal (fun a ↦ Real.sqrt (dB a)) * Uᵀ := by
    have hS_psd : (U * Matrix.diagonal (fun a ↦ Real.sqrt (dB a)) * Uᵀ).PosSemidef := by
      have hd : (Matrix.diagonal (fun a ↦ Real.sqrt (dB a))).PosSemidef :=
        Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ Real.sqrt_nonneg _
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
        hd.mul_mul_conjTranspose_same U
    rw [CFC.sqrt_eq_iff B _ hB_psd.nonneg hS_psd.nonneg]
    calc (U * Matrix.diagonal (fun a ↦ Real.sqrt (dB a)) * Uᵀ) *
            (U * Matrix.diagonal (fun a ↦ Real.sqrt (dB a)) * Uᵀ)
        = U * (Matrix.diagonal (fun a ↦ Real.sqrt (dB a)) * (Uᵀ * U) *
            Matrix.diagonal (fun a ↦ Real.sqrt (dB a))) * Uᵀ := by simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal dB * Uᵀ := by
          rw [hU_ortho, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; ext a b
          simp only [Matrix.diagonal_apply]
          split_ifs <;> simp [Real.mul_self_sqrt (hdB_nn _)]
      _ = B := rfl
  have hsqrtBU₁ : CFC.sqrt B * U₁ = 0 := by
    rw [hsqrtB, show U * Matrix.diagonal (fun a ↦ Real.sqrt (dB a)) * Uᵀ * U₁ =
      U * (Matrix.diagonal (fun a ↦ Real.sqrt (dB a)) * (Uᵀ * U₁)) by simp [Matrix.mul_assoc]]
    have hmid : Matrix.diagonal (fun a ↦ Real.sqrt (dB a)) * (Uᵀ * U₁) = 0 := by
      ext a i
      rw [Matrix.diagonal_mul, hU_T_U₁, Matrix.of_apply, Matrix.zero_apply]
      by_cases ha : a = idx i
      · subst ha
        simp only [↓reduceIte, mul_one, dB, idx, Equiv.symm_apply_apply, i.isLt, Real.sqrt_zero]
      · simp [ha]
    rw [hmid, Matrix.mul_zero]
  have hdecomp : A = U₁ * Matrix.diagonal α * U₁ᵀ + B := by
    let dTop : Fin p → ℝ := fun a ↦ if (e.symm a).val < r then hH.eigenvalues a else 0
    have htop : U₁ * Matrix.diagonal α * U₁ᵀ = U * Matrix.diagonal dTop * Uᵀ := by
      ext a b
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply, U₁, Matrix.of_apply]
      rw [← Equiv.sum_comp e]
      have hsplit : ∀ k : Fin (Fintype.card (Fin p)),
          dTop (e k) = if k.val < r then hH.eigenvalues₀ k else 0 := fun k ↦ by
        simp only [dTop, Equiv.symm_apply_apply, e, hH.eigenvalues_apply_equivOfCardEq]
      have hsum_eq : ∑ i : Fin r, U a (idx i) * α i * U b (idx i) =
          ∑ k : Fin (Fintype.card (Fin p)), U a (e k) * dTop (e k) * U b (e k) := by
        symm
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun k : Fin (Fintype.card (Fin p)) ↦ k.val < r)]
        have hzero :
            ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card (Fin p)) ↦ ¬ k.val < r),
              U a (e k) * dTop (e k) * U b (e k) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            rw [hsplit k]
            simp [(Finset.mem_filter.mp hk).2]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun k hk ↦ (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin r))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun k₁ _ k₂ _ h ↦ Fin.ext (congrArg (fun x : Fin r ↦ x.val) h))
          (fun i _ ↦ ⟨⟨i.val, by simp only [Fintype.card_fin]; exact lt_trans i.isLt hr⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
          fun k hk ↦ ?_
        have hkr : k.val < r := (Finset.mem_filter.mp hk).2
        have hα : α ⟨k.val, hkr⟩ = hH.eigenvalues₀ k := by
          have hs := hsp ⟨k.val, hkr⟩
          rw [hH.nthEigenvalue_of_lt k.isLt] at hs
          simpa using hs.symm
        rw [hsplit k]
        simp only [hkr, ↓reduceIte, idx, hα]
      exact hsum_eq
    rw [hspec, htop,
      show U * Matrix.diagonal dTop * Uᵀ + U * Matrix.diagonal dB * Uᵀ =
        U * (Matrix.diagonal dTop + Matrix.diagonal dB) * Uᵀ by
          rw [Matrix.mul_add, Matrix.add_mul]]
    congr 2; ext a b
    simp only [Matrix.add_apply, Matrix.diagonal_apply, dTop, dB]
    split_ifs <;> ring
  have hB_top : hB_psd.isHermitian.nthEigenvalue 0 = hH.nthEigenvalue r := by
    have hch : B.charpoly = (Matrix.diagonal dB).charpoly := by
      dsimp only [B]
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU_ortho, Matrix.one_mul]
    have heq := IsHermitian.nthEigenvalue_eq_of_charpoly_eq hB_psd.isHermitian
      (Matrix.isHermitian_diagonal dB) hch 0
    rw [heq]
    have hdiag_psd : (Matrix.diagonal dB).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hdB_nn
    rw [← hdiag_psd.l2_opNorm_eq_nthEigenvalue_zero, Matrix.l2_opNorm_diagonal]
    have hr_card : r < Fintype.card (Fin p) := by simpa using hr
    rw [hH.nthEigenvalue_of_lt hr_card]
    have hnn : 0 ≤ hH.eigenvalues₀ ⟨r, hr_card⟩ := hA.eigenvalues₀_nonneg _
    rw [Pi.norm_def]
    apply le_antisymm
    · rw [← Real.coe_toNNReal _ hnn, NNReal.coe_le_coe, Finset.sup_le_iff]
      intro a _
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hnn]
      change ‖dB a‖ ≤ hH.eigenvalues₀ ⟨r, hr_card⟩
      rw [Real.norm_of_nonneg (hdB_nn a)]
      dsimp only [dB]
      split_ifs with hlt
      · exact hnn
      · rw [show hH.eigenvalues a = hH.eigenvalues₀ (e.symm a) by
          simpa [e] using hH.eigenvalues_apply_equivOfCardEq (e.symm a)]
        exact hH.eigenvalues₀_antitone (by exact Nat.le_of_not_lt hlt)
    · have hle :=
        Finset.le_sup (f := fun a : Fin p ↦ ‖dB a‖₊) (Finset.mem_univ (e ⟨r, hr_card⟩))
      have hval : dB (e ⟨r, hr_card⟩) = hH.eigenvalues₀ ⟨r, hr_card⟩ := by
        dsimp only [dB]
        simp only [Equiv.symm_apply_apply, lt_self_iff_false, ↓reduceIte, e,
          hH.eigenvalues_apply_equivOfCardEq]
      calc hH.eigenvalues₀ ⟨r, hr_card⟩ = ‖dB (e ⟨r, hr_card⟩)‖ := by
            rw [hval, Real.norm_of_nonneg hnn]
        _ ≤ _ := by exact_mod_cast hle
  have hrank : (A - B).rank ≤ r := by
    rw [show A - B = U₁ * (Matrix.diagonal α * U₁ᵀ) by rw [hdecomp]; simp [Matrix.mul_assoc]]
    exact (Matrix.rank_mul_le_left U₁ _).trans (by
      simpa [Fintype.card_fin] using Matrix.rank_le_width U₁)
  exact ⟨U₁, B, hB_psd, hU₁_ortho, hBU₁, hsqrtBU₁, hdecomp, hB_top, hrank⟩

end SpikedDecomposition

section CongruenceAndSecular

/-- Congruence of a real symmetric matrix `A` on the right by `B` preserves `IsHermitian`. -/
theorem IsHermitian.conjTranspose_mul_mul_same {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) (B : Matrix (Fin m) (Fin n) ℝ) :
    (Bᴴ * A * B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]

/-- Congruence of a real symmetric matrix `A` on the left by `B` preserves `IsHermitian`. -/
theorem IsHermitian.mul_mul_conjTranspose_same {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) (B : Matrix (Fin n) (Fin m) ℝ) :
    (B * A * Bᴴ).IsHermitian := by
  simpa [Matrix.conjTranspose_conjTranspose] using hA.conjTranspose_mul_mul_same Bᴴ

private theorem congruence_eigenvalue_sign_fwd {n : ℕ} {Y M : Matrix (Fin n) (Fin n) ℝ}
    (hY : Y.IsHermitian) (hM : IsUnit M) (j : Fin (Fintype.card (Fin n))) :
    ∃ w : EuclideanSpace ℝ (Fin n),
      w ≠ 0 ∧
      hY.eigenvalues₀ j * ‖w‖ ^ 2 ≤ ⟪Y.toEuclideanLin w, w⟫_ℝ ∧
      ⟪Y.toEuclideanLin w, w⟫_ℝ ≤ (hY.conjTranspose_mul_mul_same M).eigenvalues₀ j := by
  have hY_sym : Y.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hY
  have hMY_sym : (Mᴴ * Y * M).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (hY.conjTranspose_mul_mul_same M)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) :=
    finrank_euclideanSpace
  obtain ⟨W, hW_dim, hW_lb⟩ :=
    hY_sym.exists_submodule_forall_unit_eigenvalue_le_re_inner hfin j
  have hM_inj : Function.Injective M.toEuclideanLin := by
    intro x y hxy
    have hmul : M *ᵥ WithLp.ofLp x = M *ᵥ WithLp.ofLp y := congrArg WithLp.ofLp hxy
    have hinj : M⁻¹ *ᵥ (M *ᵥ WithLp.ofLp x) = M⁻¹ *ᵥ (M *ᵥ WithLp.ofLp y) :=
      congrArg (M⁻¹ *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det M).mp hM),
      Matrix.one_mulVec, Matrix.one_mulVec] at hinj
    exact WithLp.ofLp_injective 2 hinj
  let f : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofBijective M.toEuclideanLin
      ⟨hM_inj, LinearMap.injective_iff_surjective.mp hM_inj⟩
  let W' : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := W.map f.symm.toLinearMap
  have hW'_dim : Module.finrank ℝ W' = j.val + 1 := by
    have heq := (W.equivMapOfInjective f.symm.toLinearMap f.symm.injective).finrank_eq
    rw [← heq, hW_dim]
  obtain ⟨u, huW', hu_norm, hu_le⟩ :=
    hMY_sym.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank hfin j W' (by omega)
  rcases Submodule.mem_map.mp huW' with ⟨w, hwW, hfw⟩
  have hMu : M.toEuclideanLin u = w := by
    change f u = w; rw [← hfw]; exact f.apply_symm_apply w
  have hw_ne : w ≠ 0 := by
    intro h0
    have hu0 : u = 0 := f.injective (by
      change M.toEuclideanLin u = M.toEuclideanLin 0; rw [hMu, h0, map_zero])
    rw [hu0, norm_zero] at hu_norm; norm_num at hu_norm
  have hwnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hray : ⟪(Mᴴ * Y * M).toEuclideanLin u, u⟫_ℝ = ⟪Y.toEuclideanLin w, w⟫_ℝ := by
    rw [← hMu]
    have h1 : (Mᴴ * Y * M).toEuclideanLin u =
        Mᴴ.toEuclideanLin (Y.toEuclideanLin (M.toEuclideanLin u)) :=
      WithLp.ofLp_injective 2 (by
        change (Mᴴ * Y * M) *ᵥ WithLp.ofLp u = Mᴴ *ᵥ (Y *ᵥ (M *ᵥ WithLp.ofLp u))
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc])
    rw [h1, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, real_inner_comm]
    rw [LinearMap.adjoint_inner_right, real_inner_comm]
  have hunit : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwnorm_pos.ne']
  have hlb := hW_lb (‖w‖⁻¹ • w) (W.smul_mem _ hwW) hunit
  have hscaled : ⟪Y.toEuclideanLin (‖w‖⁻¹ • w), ‖w‖⁻¹ • w⟫_ℝ =
      ‖w‖⁻¹ ^ 2 * ⟪Y.toEuclideanLin w, w⟫_ℝ := by
    rw [map_smul, inner_smul_left, inner_smul_right]; simp [sq]; ring
  have hlb' : hY.eigenvalues₀ j * ‖w‖ ^ 2 ≤ ⟪Y.toEuclideanLin w, w⟫_ℝ := by
    have h1 : hY.eigenvalues₀ j ≤ ‖w‖⁻¹ ^ 2 * ⟪Y.toEuclideanLin w, w⟫_ℝ := by
      rw [← hscaled]; exact hlb
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖w‖)
    have hcancel :
        ‖w‖⁻¹ ^ 2 * ⟪Y.toEuclideanLin w, w⟫_ℝ * ‖w‖ ^ 2 =
          ⟪Y.toEuclideanLin w, w⟫_ℝ := by
      field_simp [hwnorm_pos.ne']
    rwa [hcancel] at h2
  refine ⟨w, hw_ne, hlb', ?_⟩
  rw [← hray]
  exact hu_le

private theorem congruence_cancel {n : ℕ} {X C : Matrix (Fin n) (Fin n) ℝ} (hC : IsUnit C) :
    IsUnit C⁻¹ ∧ (C⁻¹)ᴴ * (Cᴴ * X * C) * C⁻¹ = X := by
  have hCinv : IsUnit C⁻¹ := by
    rw [Matrix.isUnit_iff_isUnit_det] at hC ⊢
    rw [Matrix.det_nonsing_inv]
    exact hC.ringInverse
  have h1 : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det C).mp hC)
  have h2 : (C⁻¹)ᴴ * Cᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one]
  refine ⟨hCinv, ?_⟩
  calc (C⁻¹)ᴴ * (Cᴴ * X * C) * C⁻¹
      = ((C⁻¹)ᴴ * Cᴴ) * X * (C * C⁻¹) := by simp [Matrix.mul_assoc]
    _ = X := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

/-- Congruence invariance of positive eigenvalue counts: for any real symmetric matrix `X`
and any invertible `C`, the `j`-th largest eigenvalue of `Cᵀ * X * C` is strictly positive
iff the `j`-th largest eigenvalue of `X` is strictly positive. -/
theorem IsHermitian.eigenvalues₀_congruence_pos_iff {n : ℕ} {X C : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsHermitian) (hC : IsUnit C) (j : Fin (Fintype.card (Fin n))) :
    0 < (hX.conjTranspose_mul_mul_same C).eigenvalues₀ j ↔ 0 < hX.eigenvalues₀ j := by
  have hfwd : ∀ {Y M : Matrix (Fin n) (Fin n) ℝ} (hY : Y.IsHermitian) (hM : IsUnit M),
      0 < hY.eigenvalues₀ j → 0 < (hY.conjTranspose_mul_mul_same M).eigenvalues₀ j := by
    intro Y M hY hM hj_pos
    obtain ⟨w, hw_ne, hlb, hub⟩ := congruence_eigenvalue_sign_fwd hY hM j
    exact lt_of_lt_of_le (mul_pos hj_pos (sq_pos_of_pos (norm_pos_iff.mpr hw_ne))) (hlb.trans hub)
  refine ⟨fun h ↦ ?_, hfwd hX hC⟩
  obtain ⟨hCinv, hcancel⟩ := congruence_cancel (X := X) hC
  have hback := hfwd (hX.conjTranspose_mul_mul_same C) hCinv h
  have heq := congrFun (IsHermitian.eigenvalues₀_eq_of_charpoly_eq
    ((hX.conjTranspose_mul_mul_same C).conjTranspose_mul_mul_same C⁻¹) hX
    (congrArg Matrix.charpoly hcancel)) j
  linarith

/-- Congruence invariance of nonnegative eigenvalue counts. -/
theorem IsHermitian.eigenvalues₀_congruence_nonneg_iff {n : ℕ}
    {X C : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsHermitian) (hC : IsUnit C) (j : Fin (Fintype.card (Fin n))) :
    0 ≤ (hX.conjTranspose_mul_mul_same C).eigenvalues₀ j ↔ 0 ≤ hX.eigenvalues₀ j := by
  have hfwd : ∀ {Y M : Matrix (Fin n) (Fin n) ℝ} (hY : Y.IsHermitian) (hM : IsUnit M),
      0 ≤ hY.eigenvalues₀ j → 0 ≤ (hY.conjTranspose_mul_mul_same M).eigenvalues₀ j := by
    intro Y M hY hM hj_nn
    obtain ⟨w, _, hlb, hub⟩ := congruence_eigenvalue_sign_fwd hY hM j
    exact (mul_nonneg hj_nn (sq_nonneg ‖w‖)).trans (hlb.trans hub)
  refine ⟨fun h ↦ ?_, hfwd hX hC⟩
  obtain ⟨hCinv, hcancel⟩ := congruence_cancel (X := X) hC
  have hback := hfwd (hX.conjTranspose_mul_mul_same C) hCinv h
  have heq := congrFun (IsHermitian.eigenvalues₀_eq_of_charpoly_eq
    ((hX.conjTranspose_mul_mul_same C).conjTranspose_mul_mul_same C⁻¹) hX
    (congrArg Matrix.charpoly hcancel)) j
  linarith

/-- Positive definiteness of `z • 1 - S₀` when `S₀` is Hermitian and `λ₀(S₀) < z`. -/
theorem IsHermitian.posDef_smul_one_sub {n : ℕ} [Nonempty (Fin n)]
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.IsHermitian) {z : ℝ}
    (hz : hS₀.nthEigenvalue 0 < z) : (z • (1 : Matrix (Fin n) (Fin n) ℝ) - S₀).PosDef := by
  have hH : (z • (1 : Matrix (Fin n) (Fin n) ℝ) - S₀).IsHermitian :=
    (Matrix.isHermitian_one.smul (star_trivial z)).sub hS₀
  rw [hH.posDef_iff_eigenvalues_pos]
  intro i
  let v := hH.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.norm_eq_one i
  have hmul : (z • (1 : Matrix (Fin n) (Fin n) ℝ) - S₀).toEuclideanLin v =
      hH.eigenvalues i • v :=
    WithLp.ofLp_injective 2 (hH.mulVec_eigenvectorBasis i)
  have hinner : ⟪(z • (1 : Matrix (Fin n) (Fin n) ℝ) - S₀).toEuclideanLin v, v⟫_ℝ =
      hH.eigenvalues i := by
    rw [hmul, inner_smul_left, real_inner_self_eq_norm_sq, hv_norm]; simp
  rw [← hinner]
  have hS_le : ⟪S₀.toEuclideanLin v, v⟫_ℝ ≤ hS₀.nthEigenvalue 0 := by
    have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS₀
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) :=
      finrank_euclideanSpace
    have hspec_v := hsym.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hfin v
    have htop_eq : hS₀.nthEigenvalue 0 = hsym.eigenvalues hfin ⟨0, Fintype.card_pos⟩ := by
      rw [hS₀.nthEigenvalue_of_lt Fintype.card_pos]; rfl
    have hle_sum : ⟪S₀.toEuclideanLin v, v⟫_ℝ ≤
        hS₀.nthEigenvalue 0 *
          ∑ k : Fin (Fintype.card (Fin n)), ‖(hsym.eigenvectorBasis hfin).repr v k‖ ^ 2 := by
      have hre_eq :
          ⟪S₀.toEuclideanLin v, v⟫_ℝ = RCLike.re ⟪S₀.toEuclideanLin v, v⟫_ℝ := rfl
      rw [hre_eq, hspec_v, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [htop_eq]
      exact hsym.eigenvalues_antitone hfin (Fin.zero_le k)
    have hparseval : ∑ k : Fin (Fintype.card (Fin n)),
        ‖(hsym.eigenvectorBasis hfin).repr v k‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map, hv_norm, one_pow]
    rw [hparseval, mul_one] at hle_sum
    exact hle_sum
  have hsub : ⟪(z • (1 : Matrix (Fin n) (Fin n) ℝ) - S₀).toEuclideanLin v, v⟫_ℝ =
      z - ⟪S₀.toEuclideanLin v, v⟫_ℝ := by
    have h1 : (z • (1 : Matrix (Fin n) (Fin n) ℝ) - S₀).toEuclideanLin v =
        z • v - S₀.toEuclideanLin v := by
      apply WithLp.ofLp_injective 2
      change (z • (1 : Matrix (Fin n) (Fin n) ℝ) - S₀) *ᵥ WithLp.ofLp v =
        z • WithLp.ofLp v - S₀ *ᵥ WithLp.ofLp v
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h1, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hv_norm]
    simp
  linarith

private theorem spikedBlock_secular_factorization {n r : ℕ} [Nonempty (Fin n)]
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.IsHermitian)
    (W : Matrix (Fin n) (Fin r) ℝ) {α : Fin r → ℝ} (hα : ∀ j, 0 < α j)
    {z : ℝ} (hz : hS₀.nthEigenvalue 0 < z) :
    let S := S₀ + W * Matrix.diagonal α * Wᵀ
    let K := Wᵀ * (z • (1 : Matrix (Fin n) (Fin n) ℝ) - S₀)⁻¹ * W -
      Matrix.diagonal (fun j ↦ (α j)⁻¹)
    ∃ (Psqrt : Matrix (Fin n) (Fin n) ℝ) (Dinvsqrt : Matrix (Fin r) (Fin r) ℝ)
      (A : Matrix (Fin n) (Fin r) ℝ),
      IsUnit Psqrt ∧ IsUnit Dinvsqrt ∧
      S - z • 1 = Psqrtᴴ * (A * Aᴴ - 1) * Psqrt ∧
      K = Dinvsqrtᴴ * (Aᴴ * A - 1) * Dinvsqrt := by
  intro S K
  let P : Matrix (Fin n) (Fin n) ℝ := z • 1 - S₀
  have hP : P.PosDef := hS₀.posDef_smul_one_sub hz
  let Psqrt : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt P
  have hPsqrt_herm : Psqrt.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).1
  have hPsqrt_T : Psqrtᵀ = Psqrt := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hPsqrt_herm.eq
  have hPsqrt_sq : Psqrt * Psqrt = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hPsqrt_unit : IsUnit Psqrt := by
    have hdet : IsUnit (Psqrt * Psqrt).det := by
      rw [hPsqrt_sq]; exact (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
    rw [Matrix.det_mul] at hdet
    exact (Matrix.isUnit_iff_isUnit_det Psqrt).mpr (isUnit_of_mul_isUnit_left hdet)
  have hPsqrt_inv_sq : Psqrt⁻¹ * Psqrt⁻¹ = P⁻¹ := by
    rw [← Matrix.mul_inv_rev, hPsqrt_sq]
  have hPsqrt_inv_T : (Psqrt⁻¹)ᵀ = Psqrt⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hPsqrt_T]
  let Dsqrt : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun j ↦ Real.sqrt (α j))
  let Dinvsqrt : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun j ↦ (Real.sqrt (α j))⁻¹)
  have hDinvsqrt_unit : IsUnit Dinvsqrt := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ inv_ne_zero (Real.sqrt_pos.mpr (hα j)).ne'
  have hDinvsqrt_T : Dinvsqrtᵀ = Dinvsqrt := by simp [Dinvsqrt]
  let A : Matrix (Fin n) (Fin r) ℝ := Psqrt⁻¹ * W * Dsqrt
  refine ⟨Psqrt, Dinvsqrt, A, hPsqrt_unit, hDinvsqrt_unit, ?_, ?_⟩
  · have hAA : Psqrt * (A * Aᴴ) * Psqrt = W * Matrix.diagonal α * Wᵀ := by
      have hP1 : Psqrt * Psqrt⁻¹ = 1 :=
        Matrix.mul_nonsing_inv Psqrt ((Matrix.isUnit_iff_isUnit_det _).mp hPsqrt_unit)
      have hP2 : Psqrt⁻¹ * Psqrt = 1 :=
        Matrix.nonsing_inv_mul Psqrt ((Matrix.isUnit_iff_isUnit_det _).mp hPsqrt_unit)
      have hD2 : Dsqrt * Dsqrtᵀ = Matrix.diagonal α := by
        simp only [Dsqrt, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
        congr 1; funext j; exact Real.mul_self_sqrt (hα j).le
      calc Psqrt * (A * Aᴴ) * Psqrt
          = (Psqrt * Psqrt⁻¹) * W * (Dsqrt * Dsqrtᵀ) * Wᵀ * (Psqrt⁻¹ * Psqrt) := by
            simp only [A, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
              hPsqrt_inv_T, Matrix.mul_assoc]
        _ = W * Matrix.diagonal α * Wᵀ := by
            rw [hP1, hP2, hD2, Matrix.one_mul, Matrix.mul_one]
    have hPsqrt_H : Psqrtᴴ = Psqrt := hPsqrt_herm.eq
    rw [hPsqrt_H, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hAA, hPsqrt_sq]
    simp [S, P]; abel
  · have hD1 : Dinvsqrt * Dsqrt = 1 := by
      simp only [Dinvsqrt, Dsqrt, Matrix.diagonal_mul_diagonal]
      ext a b; simp only [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with h
      · exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hα a)).ne'
      · rfl
    have hD1' : Dsqrtᵀ * Dinvsqrt = 1 := by
      simp only [Dsqrt, Dinvsqrt, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      ext a b; simp only [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with h
      · exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hα a)).ne'
      · rfl
    have hDinv2 : Dinvsqrt * Dinvsqrt = Matrix.diagonal (fun j ↦ (α j)⁻¹) := by
      simp only [Dinvsqrt, Matrix.diagonal_mul_diagonal]
      congr 1; funext j
      rw [← mul_inv, Real.mul_self_sqrt (hα j).le]
    have hDh : Dinvsqrtᴴ = Dinvsqrt := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hDinvsqrt_T
    rw [hDh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hDinv2]
    dsimp only [K]
    congr 1; symm
    calc Dinvsqrt * (Aᴴ * A) * Dinvsqrt
        = (Dinvsqrt * Dsqrtᵀ) * Wᵀ * (Psqrt⁻¹ * Psqrt⁻¹) * W * (Dsqrt * Dinvsqrt) := by
          simp only [A, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
            hPsqrt_inv_T, Matrix.mul_assoc]
      _ = Wᵀ * P⁻¹ * W := by
          have hD2 : Dsqrt * Dinvsqrt = 1 := by simpa [Dsqrt] using hD1'
          have hD3 : Dinvsqrt * Dsqrtᵀ = 1 := by simpa [Dsqrt] using hD1
          rw [hD3, hD2, hPsqrt_inv_sq, Matrix.one_mul, Matrix.mul_one]

/-- **Exact Weinstein–Aronszajn eigenvalue threshold equivalence**: for real symmetric
`S₀ : Matrix (Fin n) (Fin n) ℝ`, `W : Matrix (Fin n) (Fin r) ℝ`, positive spikes
`α : Fin r → ℝ`, `S = S₀ + W * diagonal α * Wᵀ`, and real `z > λ₀(S₀)`, the `i`-th
largest eigenvalue of `S` exceeds `z` iff the `i`-th largest eigenvalue of the `r × r`
secular matrix `Wᵀ * (z • 1 - S₀)⁻¹ * W - diagonal (fun j ↦ (α j)⁻¹)` is strictly
positive (for any `i : Fin r`). -/
theorem spikedBlock_nthEigenvalue_gt_iff {n r : ℕ} [Nonempty (Fin n)]
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.IsHermitian)
    (W : Matrix (Fin n) (Fin r) ℝ) {α : Fin r → ℝ} (hα : ∀ j, 0 < α j)
    {z : ℝ} (hz : hS₀.nthEigenvalue 0 < z) (i : Fin r) (hi : i.val < n) :
    let S := S₀ + W * Matrix.diagonal α * Wᵀ
    let hS : S.IsHermitian := hS₀.add <| by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
        (Matrix.isHermitian_diagonal α).mul_mul_conjTranspose_same W
    let K := Wᵀ * (z • (1 : Matrix (Fin n) (Fin n) ℝ) - S₀)⁻¹ * W -
      Matrix.diagonal (fun j ↦ (α j)⁻¹)
    let hK : K.IsHermitian := by
      have hPinv : (z • (1 : Matrix (Fin n) (Fin n) ℝ) - S₀)⁻¹.IsHermitian :=
        (hS₀.posDef_smul_one_sub hz).inv.isHermitian
      have hW : (Wᵀ * (z • (1 : Matrix (Fin n) (Fin n) ℝ) - S₀)⁻¹ * W).IsHermitian := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
          hPinv.conjTranspose_mul_mul_same W
      exact hW.sub (Matrix.isHermitian_diagonal _)
    z < hS.nthEigenvalue i.val ↔ 0 < hK.nthEigenvalue i.val := by
  intro S hS K hK
  obtain ⟨Psqrt, Dinvsqrt, A, hPsqrt_unit, hDinvsqrt_unit, hSz, hKeq⟩ :=
    spikedBlock_secular_factorization hS₀ W hα hz
  have hi_n : i.val < Fintype.card (Fin n) := by simpa using hi
  have hi_r : i.val < Fintype.card (Fin r) := by simp
  have hAA_H : (A * Aᴴ - 1).IsHermitian :=
    (posSemidef_self_mul_conjTranspose A).isHermitian.sub Matrix.isHermitian_one
  have hAtA_H : (Aᴴ * A - 1).IsHermitian :=
    (posSemidef_conjTranspose_mul_self A).isHermitian.sub Matrix.isHermitian_one
  have h1 : z < hS.nthEigenvalue i.val ↔ 0 < hAA_H.eigenvalues₀ ⟨i.val, hi_n⟩ := by
    rw [hS.nthEigenvalue_of_lt hi_n, ← sub_pos,
      ← hS.eigenvalues₀_sub_smul_one z ⟨i.val, hi_n⟩,
      IsHermitian.eigenvalues₀_eq_of_charpoly_eq
        (hS.sub (Matrix.isHermitian_one.smul (star_trivial z)))
        (hAA_H.conjTranspose_mul_mul_same Psqrt) (congrArg Matrix.charpoly hSz),
      hAA_H.eigenvalues₀_congruence_pos_iff hPsqrt_unit ⟨i.val, hi_n⟩]
  have h2 : 0 < hK.nthEigenvalue i.val ↔ 0 < hAtA_H.eigenvalues₀ ⟨i.val, hi_r⟩ := by
    rw [hK.nthEigenvalue_of_lt hi_r,
      IsHermitian.eigenvalues₀_eq_of_charpoly_eq hK
        (hAtA_H.conjTranspose_mul_mul_same Dinvsqrt) (congrArg Matrix.charpoly hKeq),
      hAtA_H.eigenvalues₀_congruence_pos_iff hDinvsqrt_unit ⟨i.val, hi_r⟩]
  rw [h1, h2]
  have hshift1 : hAA_H.eigenvalues₀ ⟨i.val, hi_n⟩ =
      (posSemidef_self_mul_conjTranspose A).isHermitian.nthEigenvalue i.val - 1 := by
    have h := (posSemidef_self_mul_conjTranspose A).isHermitian.eigenvalues₀_sub_smul_one 1
      ⟨i.val, hi_n⟩
    rw [(posSemidef_self_mul_conjTranspose A).isHermitian.nthEigenvalue_of_lt hi_n]
    simpa only [RCLike.ofReal_real_eq_id, id_eq, one_smul] using h
  have hshift2 : hAtA_H.eigenvalues₀ ⟨i.val, hi_r⟩ =
      (posSemidef_conjTranspose_mul_self A).isHermitian.nthEigenvalue i.val - 1 := by
    have h := (posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues₀_sub_smul_one 1
      ⟨i.val, hi_r⟩
    rw [(posSemidef_conjTranspose_mul_self A).isHermitian.nthEigenvalue_of_lt hi_r]
    simpa only [RCLike.ofReal_real_eq_id, id_eq, one_smul] using h
  rw [hshift1, hshift2, nthEigenvalue_mul_transpose_eq_transpose_mul A i.val]

/-- Non-strict version of `spikedBlock_nthEigenvalue_gt_iff`:
`z ≤ hS.nthEigenvalue i.val ↔ 0 ≤ hK.nthEigenvalue i.val`. -/
theorem spikedBlock_nthEigenvalue_ge_iff {n r : ℕ} [Nonempty (Fin n)]
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.IsHermitian)
    (W : Matrix (Fin n) (Fin r) ℝ) {α : Fin r → ℝ} (hα : ∀ j, 0 < α j)
    {z : ℝ} (hz : hS₀.nthEigenvalue 0 < z) (i : Fin r) (hi : i.val < n) :
    let S := S₀ + W * Matrix.diagonal α * Wᵀ
    let hS : S.IsHermitian := hS₀.add <| by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
        (Matrix.isHermitian_diagonal α).mul_mul_conjTranspose_same W
    let K := Wᵀ * (z • (1 : Matrix (Fin n) (Fin n) ℝ) - S₀)⁻¹ * W -
      Matrix.diagonal (fun j ↦ (α j)⁻¹)
    let hK : K.IsHermitian := by
      have hPinv : (z • (1 : Matrix (Fin n) (Fin n) ℝ) - S₀)⁻¹.IsHermitian :=
        (hS₀.posDef_smul_one_sub hz).inv.isHermitian
      have hW : (Wᵀ * (z • (1 : Matrix (Fin n) (Fin n) ℝ) - S₀)⁻¹ * W).IsHermitian := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
          hPinv.conjTranspose_mul_mul_same W
      exact hW.sub (Matrix.isHermitian_diagonal _)
    z ≤ hS.nthEigenvalue i.val ↔ 0 ≤ hK.nthEigenvalue i.val := by
  intro S hS K hK
  obtain ⟨Psqrt, Dinvsqrt, A, hPsqrt_unit, hDinvsqrt_unit, hSz, hKeq⟩ :=
    spikedBlock_secular_factorization hS₀ W hα hz
  have hi_n : i.val < Fintype.card (Fin n) := by simpa using hi
  have hi_r : i.val < Fintype.card (Fin r) := by simp
  have hAA_H : (A * Aᴴ - 1).IsHermitian :=
    (posSemidef_self_mul_conjTranspose A).isHermitian.sub Matrix.isHermitian_one
  have hAtA_H : (Aᴴ * A - 1).IsHermitian :=
    (posSemidef_conjTranspose_mul_self A).isHermitian.sub Matrix.isHermitian_one
  have h1 : z ≤ hS.nthEigenvalue i.val ↔ 0 ≤ hAA_H.eigenvalues₀ ⟨i.val, hi_n⟩ := by
    rw [hS.nthEigenvalue_of_lt hi_n, ← sub_nonneg,
      ← hS.eigenvalues₀_sub_smul_one z ⟨i.val, hi_n⟩,
      IsHermitian.eigenvalues₀_eq_of_charpoly_eq
        (hS.sub (Matrix.isHermitian_one.smul (star_trivial z)))
        (hAA_H.conjTranspose_mul_mul_same Psqrt) (congrArg Matrix.charpoly hSz),
      hAA_H.eigenvalues₀_congruence_nonneg_iff hPsqrt_unit ⟨i.val, hi_n⟩]
  have h2 : 0 ≤ hK.nthEigenvalue i.val ↔ 0 ≤ hAtA_H.eigenvalues₀ ⟨i.val, hi_r⟩ := by
    rw [hK.nthEigenvalue_of_lt hi_r,
      IsHermitian.eigenvalues₀_eq_of_charpoly_eq hK
        (hAtA_H.conjTranspose_mul_mul_same Dinvsqrt) (congrArg Matrix.charpoly hKeq),
      hAtA_H.eigenvalues₀_congruence_nonneg_iff hDinvsqrt_unit ⟨i.val, hi_r⟩]
  rw [h1, h2]
  have hshift1 : hAA_H.eigenvalues₀ ⟨i.val, hi_n⟩ =
      (posSemidef_self_mul_conjTranspose A).isHermitian.nthEigenvalue i.val - 1 := by
    have h := (posSemidef_self_mul_conjTranspose A).isHermitian.eigenvalues₀_sub_smul_one 1
      ⟨i.val, hi_n⟩
    rw [(posSemidef_self_mul_conjTranspose A).isHermitian.nthEigenvalue_of_lt hi_n]
    simpa only [RCLike.ofReal_real_eq_id, id_eq, one_smul] using h
  have hshift2 : hAtA_H.eigenvalues₀ ⟨i.val, hi_r⟩ =
      (posSemidef_conjTranspose_mul_self A).isHermitian.nthEigenvalue i.val - 1 := by
    have h := (posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues₀_sub_smul_one 1
      ⟨i.val, hi_r⟩
    rw [(posSemidef_conjTranspose_mul_self A).isHermitian.nthEigenvalue_of_lt hi_r]
    simpa only [RCLike.ofReal_real_eq_id, id_eq, one_smul] using h
  rw [hshift1, hshift2, nthEigenvalue_mul_transpose_eq_transpose_mul A i.val]

/-- Rank-`r` interlacing upper bound: for `S = S₀ + W * diagonal α * Wᵀ` with `S₀` PSD,
`λᵣ(S) ≤ λ₀(S₀)`. -/
theorem spikedBlock_nthEigenvalue_r_le {n r : ℕ}
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    (W : Matrix (Fin n) (Fin r) ℝ) (α : Fin r → ℝ) :
    let S := S₀ + W * Matrix.diagonal α * Wᵀ
    let hS : S.IsHermitian := hS₀.isHermitian.add <| by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
        (Matrix.isHermitian_diagonal α).mul_mul_conjTranspose_same W
    hS.nthEigenvalue r ≤ hS₀.isHermitian.nthEigenvalue 0 := by
  intro S hS
  by_cases hr : r < n
  · have hr' : r < Fintype.card (Fin n) := by simpa using hr
    have h0' : 0 < Fintype.card (Fin n) := Nat.zero_lt_of_lt hr'
    rw [hS.nthEigenvalue_of_lt hr', hS₀.isHermitian.nthEigenvalue_of_lt h0']
    have hrank : (S - S₀).rank ≤ r := by
      rw [show S - S₀ = W * (Matrix.diagonal α * Wᵀ) by simp [S, Matrix.mul_assoc]]
      exact (Matrix.rank_mul_le_left W _).trans (by
        simpa [Fintype.card_fin] using Matrix.rank_le_width W)
    exact hS.eigenvalues₀_le_of_rank_sub_le hS₀.isHermitian hrank
      (i := ⟨0, h0'⟩) (k := ⟨r, hr'⟩) (by simp)
  · rw [hS.nthEigenvalue_of_le (by simpa using not_lt.mp hr)]
    exact hS₀.nthEigenvalue_nonneg 0

end CongruenceAndSecular

end Matrix

namespace ProbabilityTheory

section RealCompanionStieltjes

/-- Positive real negated companion Stieltjes transform `∫ (z - s)⁻¹ dμ_companion(s)` for real
`z > generalizedMPBulkEdge c H`. -/
noncomputable def realCompanionNegStieltjes (c : ℝ) (H : Measure ℝ) (z : ℝ) : ℝ :=
  ∫ s : ℝ, (z - s)⁻¹ ∂generalizedCompanionMPMeasure c H

theorem realCompanionNegStieltjes_def (c : ℝ) (H : Measure ℝ) (z : ℝ) :
    realCompanionNegStieltjes c H z =
      ∫ s : ℝ, (z - s)⁻¹ ∂generalizedCompanionMPMeasure c H := by
  rfl

private theorem upperSupportEdge_companion_le_bulkEdge {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {c : ℝ} (hc : 0 < c) :
    upperSupportEdge (generalizedCompanionMPMeasure c H) ≤ generalizedMPBulkEdge c H := by
  have hμ := isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hc hH
  have hμb := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hc.le hH
  rw [← upperSupportEdge_generalizedMarchenkoPasturMeasure_eq_generalizedMPBulkEdge hH hc]
  let u := upperSupportEdge (generalizedMarchenkoPasturMeasure c H)
  have hnull : (generalizedCompanionMPMeasure c H) (Ioi u) = 0 := by
    have h1 : (generalizedMarchenkoPasturMeasure c H) (Ioi u) = 0 := by
      refine measure_mono_null (s := Ioi u)
        (t := {x : ℝ | ¬ x ∈ Icc 0 u}) (fun x hx hmem ↦ ?_)
        (ae_iff.mp hμ.ae_mem_Icc_upperSupportEdge)
      exact not_lt_of_ge hmem.2 hx
    have h0_not : (0 : ℝ) ∉ Ioi u := not_lt_of_ge hμ.upperSupportEdge_nonneg
    have hc_inv : ENNReal.ofReal c⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc)).ne'
    rcases le_or_gt 1 c with hc1 | hc1
    · have heq := generalizedMarchenkoPasturMeasure_of_one_le hc1 hH
      have hm := congrArg (fun ν : Measure ℝ ↦ ν (Ioi u)) heq
      simp only [add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator_of_notMem h0_not,
        mul_zero, zero_add] at hm
      rw [h1] at hm
      exact (mul_eq_zero.mp hm.symm).resolve_left hc_inv
    · have heq := generalizedMarchenkoPasturMeasure_of_lt_one hc hc1 hH
      have hm := congrArg (fun ν : Measure ℝ ↦ ν (Ioi u)) heq
      simp only [add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator_of_notMem h0_not,
        mul_zero, add_zero] at hm
      rw [h1] at hm
      have hres : ((generalizedCompanionMPMeasure c H).restrict ({0}ᶜ)) (Ioi u) = 0 :=
        (mul_eq_zero.mp hm.symm).resolve_left hc_inv
      rw [Measure.restrict_apply measurableSet_Ioi] at hres
      have hinter : Ioi u ∩ ({0} : Set ℝ)ᶜ = Ioi u :=
        Set.inter_eq_left.mpr fun x hx h0 ↦ h0_not (Set.mem_singleton_iff.mp h0 ▸ hx)
      rwa [hinter] at hres
  rw [upperSupportEdge_def]
  exact csSup_le hμb.support_nonempty fun x hx ↦ by
    by_contra! hgt
    exact ((Measure.mem_support_iff_forall x).mp hx _ (isOpen_Ioi.mem_nhds hgt)).ne' hnull

/-- `realCompanionNegStieltjes c H` is strictly decreasing on `(generalizedMPBulkEdge c H, ∞)`. -/
theorem strictAntiOn_realCompanionNegStieltjes {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {c : ℝ} (hc : 0 < c) :
    StrictAntiOn (realCompanionNegStieltjes c H) (Ioi (generalizedMPBulkEdge c H)) := by
  have hμb := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hc.le hH
  have := hμb.isProbabilityMeasure
  have hub := upperSupportEdge_companion_le_bulkEdge hH hc
  intro z₁ hz₁ z₂ hz₂ hlt
  have hz₁' : upperSupportEdge (generalizedCompanionMPMeasure c H) < z₁ := hub.trans_lt hz₁
  have hz₂' : upperSupportEdge (generalizedCompanionMPMeasure c H) < z₂ := hub.trans_lt hz₂
  have hint1 : Integrable (fun s : ℝ ↦ (z₁ - s)⁻¹) (generalizedCompanionMPMeasure c H) :=
    hμb.integrable_of_continuousOn (ContinuousOn.inv₀
      (continuousOn_const.sub continuousOn_id) fun _ hs ↦ by linarith [hs.2])
  have hint2 : Integrable (fun s : ℝ ↦ (z₂ - s)⁻¹) (generalizedCompanionMPMeasure c H) :=
    hμb.integrable_of_continuousOn (ContinuousOn.inv₀
      (continuousOn_const.sub continuousOn_id) fun _ hs ↦ by linarith [hs.2])
  let δ : ℝ := (z₂ - z₁) / (z₂ * z₁)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) (mul_pos
    (hμb.upperSupportEdge_nonneg.trans_lt hz₂') (hμb.upperSupportEdge_nonneg.trans_lt hz₁'))
  have hdiff :
      δ ≤ ∫ s : ℝ, ((z₁ - s)⁻¹ - (z₂ - s)⁻¹) ∂generalizedCompanionMPMeasure c H := by
    calc δ = ∫ _ : ℝ, δ ∂generalizedCompanionMPMeasure c H := by simp
      _ ≤ ∫ s : ℝ, ((z₁ - s)⁻¹ - (z₂ - s)⁻¹) ∂generalizedCompanionMPMeasure c H :=
        integral_mono_ae (integrable_const δ) (hint1.sub hint2) <|
          hμb.ae_mem_Icc_upperSupportEdge.mono fun s ⟨hs0, hsu⟩ ↦ by
            have h1 : 0 < z₁ - s := by linarith
            have h2 : 0 < z₂ - s := by linarith
            dsimp only
            rw [inv_sub_inv h1.ne' h2.ne', show (z₂ - s) - (z₁ - s) = z₂ - z₁ by ring]
            exact div_le_div_of_nonneg_left (sub_pos.mpr hlt).le (mul_pos h1 h2)
              (by nlinarith)
  rw [realCompanionNegStieltjes_def, realCompanionNegStieltjes_def]
  rw [integral_sub hint1 hint2] at hdiff
  linarith

/-- For every supercritical `x > silversteinSpikeThreshold c H`, the real negated companion
Stieltjes transform evaluated at `silversteinPsi c H x` equals `x⁻¹`. -/
theorem realCompanionNegStieltjes_silversteinPsi {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {c : ℝ} (hc : 0 < c) {x : ℝ}
    (hx : silversteinSpikeThreshold c H < x) :
    realCompanionNegStieltjes c H (silversteinPsi c H x) = x⁻¹ := by
  let μ := generalizedMarchenkoPasturMeasure c H
  let μb := generalizedCompanionMPMeasure c H
  let y := silversteinPsi c H x
  have hμ := isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hc hH
  have hμb := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hc.le hH
  have := hμ.isProbabilityMeasure
  have := hμb.isProbabilityMeasure
  have hux := (upperSupportEdge_le_silversteinSpikeThreshold hH c).trans_lt hx
  have hx_pos : 0 < x := hH.upperSupportEdge_nonneg.trans_lt hux
  have huμ_y : upperSupportEdge μ < y :=
    upperSupportEdge_generalizedMarchenkoPasturMeasure_lt_silversteinPsi hH hc hx
  have hy_pos : 0 < y := hμ.upperSupportEdge_nonneg.trans_lt huμ_y
  have hub_y : upperSupportEdge μb < y :=
    (upperSupportEdge_companion_le_bulkEdge hH hc).trans_lt
      (generalizedMPBulkEdge_lt_silversteinPsi hH hc.le hx)
  have hself := silversteinPsi_generalizedMarchenkoPasturMeasure_self hH hc hx
  rw [silversteinPsi_def] at hself
  have hint_sub : Integrable (fun s : ℝ ↦ (y - s)⁻¹) μ :=
    hμ.integrable_of_continuousOn (ContinuousOn.inv₀
      (continuousOn_const.sub continuousOn_id) fun _ hs ↦ by linarith [hs.2])
  have hint_rel : ∫ s : ℝ, s / (y - s) ∂μ = y * (∫ s : ℝ, (y - s)⁻¹ ∂μ) - 1 := by
    have hcongr : (∫ s : ℝ, s / (y - s) ∂μ) = ∫ s : ℝ, (y * (y - s)⁻¹ - 1) ∂μ :=
      integral_congr_ae <| hμ.ae_mem_Icc_upperSupportEdge.mono fun s ⟨_, hsu⟩ ↦ by
        field_simp [sub_ne_zero.mpr (hsu.trans_lt huμ_y).ne']; ring
    rw [hcongr, integral_sub (hint_sub.const_mul y) (integrable_const 1), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  have hcomb : c * (∫ s : ℝ, (y - s)⁻¹ ∂μ) + (1 - c) / y = x⁻¹ := by
    rw [hint_rel] at hself
    have h1 : y * (1 + c * (y * ∫ s : ℝ, (y - s)⁻¹ ∂μ - 1)) = y ^ 2 / x := hself
    field_simp [hy_pos.ne', hx_pos.ne'] at h1 ⊢
    nlinarith
  have hvert : ∀ {ν : Measure ℝ} (hν : IsCompactNonnegProbMeasure ν),
      upperSupportEdge ν < y →
      Tendsto (fun n : ℕ ↦
          resolventTransform ν ((y : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 ((-(∫ s : ℝ, (y - s)⁻¹ ∂ν) : ℝ) : ℂ)) := by
    intro ν hν hνy
    have := hν.isProbabilityMeasure
    let δ : ℝ := (y - upperSupportEdge ν) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hνy)
    have hdom : Tendsto (fun n : ℕ ↦ ∫ s : ℝ,
        ((s : ℂ) - ((y : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I))⁻¹ ∂ν)
        atTop (𝓝 (∫ s : ℝ, ((s : ℂ) - (y : ℂ))⁻¹ ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ δ⁻¹)
        (fun n ↦ (hν.integrable_of_continuousOn (ContinuousOn.inv₀
          (Complex.continuous_ofReal.continuousOn.sub continuousOn_const) fun s _ h0 ↦ by
            have him := congrArg Complex.im h0
            simp only [Pi.sub_apply, Complex.sub_im, Complex.ofReal_im, Complex.ofReal_re,
              Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
              add_zero, zero_add, Complex.zero_im] at him
            have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
            linarith)).aestronglyMeasurable)
        (integrable_const _)
        (fun n ↦ hν.ae_mem_Icc_upperSupportEdge.mono fun s ⟨_, hsu⟩ ↦ by
          rw [norm_inv]
          refine inv_anti₀ hδ ?_
          have hre := Complex.abs_re_le_norm
            ((s : ℂ) - ((y : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I))
          simp only [Complex.sub_re, Complex.ofReal_re, Complex.add_re, Complex.mul_re,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
            Complex.ofReal_im] at hre
          rw [abs_of_neg (by linarith)] at hre
          dsimp only [δ]
          linarith)
        (hν.ae_mem_Icc_upperSupportEdge.mono fun s ⟨_, hsu⟩ ↦ by
          refine (tendsto_const_nhds.sub ?_).inv₀ (by
            rw [sub_ne_zero]; exact fun h ↦ by
              have := Complex.ofReal_injective h; linarith)
          have hstep : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using (tendsto_const_nhds (x := (y : ℂ))).add
            ((Complex.continuous_ofReal.continuousAt.tendsto.comp hstep).mul tendsto_const_nhds))
    have hval : (∫ s : ℝ, ((s : ℂ) - (y : ℂ))⁻¹ ∂ν) =
        ((-(∫ s : ℝ, (y - s)⁻¹ ∂ν) : ℝ) : ℂ) := by
      have hint_ν : Integrable (fun s : ℝ ↦ (y - s)⁻¹) ν :=
        hν.integrable_of_continuousOn (ContinuousOn.inv₀
          (continuousOn_const.sub continuousOn_id) fun _ hs ↦ by linarith [hs.2])
      have hneg_int : -(∫ s : ℝ, (y - s)⁻¹ ∂ν) = ∫ s : ℝ, -(y - s)⁻¹ ∂ν :=
        (integral_neg (fun s : ℝ ↦ (y - s)⁻¹)).symm
      have hcast : ((∫ s : ℝ, -(y - s)⁻¹ ∂ν : ℝ) : ℂ) =
          ∫ s : ℝ, ((-(y - s)⁻¹ : ℝ) : ℂ) ∂ν := by
        simpa [Complex.ofRealCLM_apply] using
          (Complex.ofRealCLM.integral_comp_comm hint_ν.neg).symm
      rw [hneg_int, hcast]
      refine integral_congr_ae (hν.ae_mem_Icc_upperSupportEdge.mono fun s ⟨_, _⟩ ↦ ?_)
      simp only [Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_sub]
      rw [← inv_neg, neg_sub]
    rw [hval] at hdom
    refine hdom.congr fun n ↦ ?_
    rw [resolventTransform_apply]
    exact integral_congr_ae (ae_of_all _ fun s ↦ by simp [resolvent, Ring.inverse_eq_inv'])
  have hz_lim : Tendsto
      (fun n : ℕ ↦ (y : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I)
      atTop (𝓝 (y : ℂ)) := by
    have hstep : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (tendsto_const_nhds (x := (y : ℂ))).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp hstep).mul tendsto_const_nhds)
  have hlim_eq := tendsto_nhds_unique (hvert hμb hub_y) <|
    (((hvert hμ huμ_y).const_mul (c : ℂ)).add
      (tendsto_const_nhds.div hz_lim (Complex.ofReal_ne_zero.mpr hy_pos.ne'))).congr fun n ↦
      (resolventTransform_generalizedCompanionMPMeasure_eq_add_div hc hH (by
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, add_zero, zero_add]
        exact inv_pos.mpr (by positivity))).symm
  have hre := congrArg Complex.re hlim_eq
  rw [show ((c : ℂ) - 1) / (y : ℂ) = (((c - 1) / y : ℝ) : ℂ) by push_cast; rfl] at hre
  simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im, mul_zero,
    sub_zero] at hre
  rw [realCompanionNegStieltjes_def]
  have hneg_div : (c - 1) / y = -((1 - c) / y) := by ring
  dsimp only [μ, μb, y] at hre hcomb ⊢
  linarith

/-- For any real `z > generalizedMPBulkEdge c H` and any positive subcritical/critical spike
`0 < α ≤ silversteinSpikeThreshold c H`, `realCompanionNegStieltjes c H z < α⁻¹`. -/
theorem realCompanionNegStieltjes_lt_inv_of_le_threshold {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {c : ℝ} (hc : 0 < c) {z α : ℝ}
    (hz : generalizedMPBulkEdge c H < z) (hα_pos : 0 < α)
    (hα_le : α ≤ silversteinSpikeThreshold c H) :
    realCompanionNegStieltjes c H z < α⁻¹ := by
  have hlt_inf : sInf (silversteinPsi c H '' Ioi (silversteinSpikeThreshold c H)) < z := by
    rwa [← generalizedMPBulkEdge_def]
  have hne : (silversteinPsi c H '' Ioi (silversteinSpikeThreshold c H)).Nonempty :=
    Set.Nonempty.image _ ⟨silversteinSpikeThreshold c H + 1, by simp⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, hpsi_lt⟩ := exists_lt_of_csInf_lt hne hlt_inf
  have h1 :
      realCompanionNegStieltjes c H z <
        realCompanionNegStieltjes c H (silversteinPsi c H x) :=
    strictAntiOn_realCompanionNegStieltjes hH hc
      (generalizedMPBulkEdge_lt_silversteinPsi hH hc.le hx) hz hpsi_lt
  rw [realCompanionNegStieltjes_silversteinPsi hH hc hx] at h1
  have hinv : x⁻¹ < α⁻¹ := inv_strictAnti₀ hα_pos (lt_of_le_of_lt hα_le hx)
  exact h1.trans hinv

end RealCompanionStieltjes

section DeterministicBBPDeduction

private theorem nthEigenvalue_diagonal_antitone_apply {r : ℕ} {d : Fin r → ℝ}
    (hd : Antitone d) (i : Fin r) : (Matrix.isHermitian_diagonal d).nthEigenvalue i.val = d i := by
  have hroots : (Matrix.diagonal d).charpoly.roots = Multiset.map d Finset.univ.val := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hsort : List.ofFn (Matrix.isHermitian_diagonal d).eigenvalues₀ = List.ofFn d := by
    rw [← (Matrix.isHermitian_diagonal d).sort_roots_charpoly_eq_eigenvalues₀, hroots]
    simp only [RCLike.re_to_real, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
      Function.comp_def, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hd.sortedGE_ofFn
  have hi' : i.val < Fintype.card (Fin r) := by simp
  rw [(Matrix.isHermitian_diagonal d).nthEigenvalue_of_lt hi']
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hsort
  simpa [hi', i.isLt, Fin.cast] using hget

/-- **Deterministic BBP Phase Transition Deduction**: along any fixed realization where:
1. the population decomposes eventually as `A k = U₁ k * diagonal α * (U₁ k)ᵀ + B k`,
2. `n k → ∞` and the unspiked bulk companion top eigenvalue has
   `limsup ≤ generalizedMPBulkEdge c H`,
3. the top non-spiked sample eigenvalue has `liminf ≥ generalizedMPBulkEdge c H`, and
4. for every rational `q > generalizedMPBulkEdge c H`, the `r × r` secular bilinear resolvent
   `W kᵀ * ((q : ℝ) • 1 - S₀ k)⁻¹ * W k` converges entrywise to
   `realCompanionNegStieltjes c H q • 1`,
all three BBP phase transition convergence limits hold. -/
theorem bbp_phaseTransition_of_deterministic_limits
    {p n : ℕ → ℕ} (hn_top : Tendsto n atTop atTop) {c : ℝ} (hc : 0 < c)
    {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    {r : ℕ} {α : Fin r → ℝ} (hα_anti : Antitone α) (hα_pos : ∀ i, 0 < α i)
    {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} (hA_psd : ∀ k, (A k).PosSemidef)
    {Z : ∀ k, Matrix (Fin (p k)) (Fin (n k)) ℝ}
    {U₁ : ∀ k, Matrix (Fin (p k)) (Fin r) ℝ}
    {B : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} (hB_psd : ∀ k, (B k).PosSemidef)
    (hdecomp : ∀ᶠ k in atTop, A k = U₁ k * Matrix.diagonal α * (U₁ k)ᵀ + B k)
    (hupper : ∀ q : ℚ, generalizedMPBulkEdge c H < (q : ℝ) →
      ∀ᶠ k in atTop,
        (Matrix.isHermitian_companionSampleCovariance (hB_psd k) (Z k)).nthEigenvalue 0 < q)
    (hlower : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k in atTop, generalizedMPBulkEdge c H - ε <
        (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k)).nthEigenvalue r)
    (hsec : ∀ q : ℚ, generalizedMPBulkEdge c H < (q : ℝ) →
      Tendsto (fun k ↦
        let Wk : Matrix (Fin (n k)) (Fin r) ℝ :=
          (Real.sqrt (n k : ℝ))⁻¹ • ((Z k)ᵀ * U₁ k)
        let S₀k := Matrix.companionSampleCovariance (B k) (Z k)
        Wkᵀ * ((q : ℝ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℝ) - S₀k)⁻¹ * Wk)
        atTop
        (𝓝 ((realCompanionNegStieltjes c H (q : ℝ)) • (1 : Matrix (Fin r) (Fin r) ℝ)))) :
    (∀ i : Fin r, silversteinSpikeThreshold c H < α i →
      Tendsto
        (fun k ↦ (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k)).nthEigenvalue i.val)
        atTop (𝓝 (silversteinPsi c H (α i)))) ∧
    (∀ i : Fin r, α i ≤ silversteinSpikeThreshold c H →
      Tendsto
        (fun k ↦ (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k)).nthEigenvalue i.val)
        atTop (𝓝 (generalizedMPBulkEdge c H))) ∧
    Tendsto
      (fun k ↦ (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k)).nthEigenvalue r)
      atTop (𝓝 (generalizedMPBulkEdge c H)) := by
  let b := generalizedMPBulkEdge c H
  have hcomp_split : ∀ k, A k = U₁ k * Matrix.diagonal α * (U₁ k)ᵀ + B k →
      Matrix.companionSampleCovariance (A k) (Z k) =
        Matrix.companionSampleCovariance (B k) (Z k) +
          ((Real.sqrt (n k : ℝ))⁻¹ • ((Z k)ᵀ * U₁ k)) * Matrix.diagonal α *
            (((Real.sqrt (n k : ℝ))⁻¹ • ((Z k)ᵀ * U₁ k))ᵀ) := by
    intro k hk
    rw [Matrix.companionSampleCovariance_def, hk, Matrix.mul_add, Matrix.add_mul, smul_add,
      add_comm, Matrix.companionSampleCovariance_def]
    congr 1
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _), Matrix.transpose_mul,
      Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  -- Part 3: top bulk eigenvalue `λ_r(S_k) → b`
  have hbulk : Tendsto
      (fun k ↦ (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k)).nthEigenvalue r)
      atTop (𝓝 b) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨q, hbq, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right b hε)
    have hev : ∀ᶠ k in atTop,
        b - ε < (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k)).nthEigenvalue r ∧
        (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k)).nthEigenvalue r < b + ε := by
      filter_upwards [hlower ε hε, hupper q hbq, hdecomp] with k hlo hhi hdk
      refine ⟨hlo, ?_⟩
      rw [Matrix.nthEigenvalue_anisotropicSampleCovariance_eq_companion (hA_psd k) (Z k) r]
      have hsp := hcomp_split k hdk
      let Wk := (Real.sqrt (n k : ℝ))⁻¹ • ((Z k)ᵀ * U₁ k)
      have hS_herm : (Matrix.companionSampleCovariance (B k) (Z k) +
          Wk * Matrix.diagonal α * Wkᵀ).IsHermitian :=
        (Matrix.isHermitian_companionSampleCovariance (hB_psd k) (Z k)).add (by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
            (Matrix.isHermitian_diagonal α).mul_mul_conjTranspose_same Wk)
      have hle := Matrix.spikedBlock_nthEigenvalue_r_le
        (Matrix.posSemidef_companionSampleCovariance (hB_psd k) (Z k)) Wk α
      have heq := Matrix.IsHermitian.nthEigenvalue_eq_of_charpoly_eq
        (Matrix.isHermitian_companionSampleCovariance (hA_psd k) (Z k)) hS_herm
        (congrArg Matrix.charpoly hsp) r
      linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    exact ⟨N, fun k hk ↦ by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(hN k hk).1], by linarith [(hN k hk).2]⟩⟩
  -- Helper: secular eigenvalue test at rational `q > b`
  have hsec_gt : ∀ (i : Fin r) (q : ℚ), b < (q : ℝ) →
      (α i)⁻¹ < realCompanionNegStieltjes c H (q : ℝ) →
      ∀ᶠ k in atTop, (q : ℝ) <
        (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k)).nthEigenvalue i.val := by
    intro i q hbq hgap
    let d : Fin r → ℝ := fun j ↦ realCompanionNegStieltjes c H (q : ℝ) - (α j)⁻¹
    have hd_anti : Antitone d := fun a b hab ↦
      sub_le_sub_left (inv_anti₀ (hα_pos b) (hα_anti hab)) _
    have hdiag_eq : realCompanionNegStieltjes c H (q : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) -
        Matrix.diagonal (fun j ↦ (α j)⁻¹) = Matrix.diagonal d := by
      ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.diagonal_apply, smul_eq_mul, d]
      split_ifs <;> ring
    have hK_tendsto : Tendsto (fun k ↦
        let Wk : Matrix (Fin (n k)) (Fin r) ℝ :=
          (Real.sqrt (n k : ℝ))⁻¹ • ((Z k)ᵀ * U₁ k)
        let S₀k := Matrix.companionSampleCovariance (B k) (Z k)
        Wkᵀ * ((q : ℝ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℝ) - S₀k)⁻¹ * Wk -
          Matrix.diagonal (fun j ↦ (α j)⁻¹))
        atTop (𝓝 (Matrix.diagonal d)) := by
      rw [← hdiag_eq]
      exact (hsec q hbq).sub tendsto_const_nhds
    have hnorm_lim : Tendsto (fun k ↦
        let Wk : Matrix (Fin (n k)) (Fin r) ℝ :=
          (Real.sqrt (n k : ℝ))⁻¹ • ((Z k)ᵀ * U₁ k)
        let S₀k := Matrix.companionSampleCovariance (B k) (Z k)
        ‖(Wkᵀ * ((q : ℝ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℝ) - S₀k)⁻¹ * Wk -
          Matrix.diagonal (fun j ↦ (α j)⁻¹)) - Matrix.diagonal d‖)
        atTop (𝓝 0) := by
      have hcont : Continuous
          (fun M : Matrix (Fin r) (Fin r) ℝ ↦ ‖M - Matrix.diagonal d‖) :=
        continuous_norm.comp (continuous_id.sub continuous_const)
      have hcomp := hcont.continuousAt.tendsto.comp hK_tendsto
      simpa only [Function.comp_def, sub_self, norm_zero] using hcomp
    have hδ : 0 < d i := sub_pos.mpr hgap
    filter_upwards [hdecomp, hupper q hbq, hn_top.eventually_gt_atTop i.val,
      hnorm_lim.eventually (gt_mem_nhds hδ)] with k hdk hq_hi hnk hnorm
    have hne : Nonempty (Fin (n k)) := ⟨⟨0, Nat.zero_lt_of_lt hnk⟩⟩
    rw [Matrix.nthEigenvalue_anisotropicSampleCovariance_eq_companion (hA_psd k) (Z k) i.val]
    let Wk : Matrix (Fin (n k)) (Fin r) ℝ := (Real.sqrt (n k : ℝ))⁻¹ • ((Z k)ᵀ * U₁ k)
    let S₀k := Matrix.companionSampleCovariance (B k) (Z k)
    have hS_herm : (S₀k + Wk * Matrix.diagonal α * Wkᵀ).IsHermitian :=
      (Matrix.isHermitian_companionSampleCovariance (hB_psd k) (Z k)).add (by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
          (Matrix.isHermitian_diagonal α).mul_mul_conjTranspose_same Wk)
    have heq := Matrix.IsHermitian.nthEigenvalue_eq_of_charpoly_eq
      (Matrix.isHermitian_companionSampleCovariance (hA_psd k) (Z k)) hS_herm
      (congrArg Matrix.charpoly (hcomp_split k hdk)) i.val
    rw [heq]
    refine (Matrix.spikedBlock_nthEigenvalue_gt_iff
      (Matrix.isHermitian_companionSampleCovariance (hB_psd k) (Z k)) Wk hα_pos hq_hi i hnk).mpr ?_
    have hweyl := Matrix.IsHermitian.abs_eigenvalues₀_sub_le_norm
      (A := Wkᵀ * ((q : ℝ) • 1 - S₀k)⁻¹ * Wk - Matrix.diagonal (fun j ↦ (α j)⁻¹))
      (B := Matrix.diagonal d)
      (by
        have hPinv :
            ((q : ℝ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℝ) - S₀k)⁻¹.IsHermitian :=
          ((Matrix.isHermitian_companionSampleCovariance (hB_psd k) (Z k)).posDef_smul_one_sub
            hq_hi).inv.isHermitian
        have hW :
            (Wkᵀ * ((q : ℝ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℝ) - S₀k)⁻¹ *
              Wk).IsHermitian := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
            hPinv.conjTranspose_mul_mul_same Wk
        exact hW.sub (Matrix.isHermitian_diagonal _))
      (Matrix.isHermitian_diagonal d) ⟨i.val, by simp⟩
    have hdi := nthEigenvalue_diagonal_antitone_apply hd_anti i
    rw [(Matrix.isHermitian_diagonal d).nthEigenvalue_of_lt (by simp)] at hdi
    rw [Matrix.IsHermitian.nthEigenvalue_of_lt _ (by simp)]
    linarith [(abs_lt.mp (hweyl.trans_lt hnorm)).1]
  have hsec_lt : ∀ (i : Fin r) (q : ℚ), b < (q : ℝ) →
      realCompanionNegStieltjes c H (q : ℝ) < (α i)⁻¹ →
      ∀ᶠ k in atTop,
        (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k)).nthEigenvalue i.val <
          (q : ℝ) := by
    intro i q hbq hgap
    let d : Fin r → ℝ := fun j ↦ realCompanionNegStieltjes c H (q : ℝ) - (α j)⁻¹
    have hd_anti : Antitone d := fun a b hab ↦
      sub_le_sub_left (inv_anti₀ (hα_pos b) (hα_anti hab)) _
    have hdiag_eq : realCompanionNegStieltjes c H (q : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) -
        Matrix.diagonal (fun j ↦ (α j)⁻¹) = Matrix.diagonal d := by
      ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.diagonal_apply, smul_eq_mul, d]
      split_ifs <;> ring
    have hK_tendsto : Tendsto (fun k ↦
        let Wk : Matrix (Fin (n k)) (Fin r) ℝ :=
          (Real.sqrt (n k : ℝ))⁻¹ • ((Z k)ᵀ * U₁ k)
        let S₀k := Matrix.companionSampleCovariance (B k) (Z k)
        Wkᵀ * ((q : ℝ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℝ) - S₀k)⁻¹ * Wk -
          Matrix.diagonal (fun j ↦ (α j)⁻¹))
        atTop (𝓝 (Matrix.diagonal d)) := by
      rw [← hdiag_eq]
      exact (hsec q hbq).sub tendsto_const_nhds
    have hnorm_lim : Tendsto (fun k ↦
        let Wk : Matrix (Fin (n k)) (Fin r) ℝ :=
          (Real.sqrt (n k : ℝ))⁻¹ • ((Z k)ᵀ * U₁ k)
        let S₀k := Matrix.companionSampleCovariance (B k) (Z k)
        ‖(Wkᵀ * ((q : ℝ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℝ) - S₀k)⁻¹ * Wk -
          Matrix.diagonal (fun j ↦ (α j)⁻¹)) - Matrix.diagonal d‖)
        atTop (𝓝 0) := by
      have hcont : Continuous
          (fun M : Matrix (Fin r) (Fin r) ℝ ↦ ‖M - Matrix.diagonal d‖) :=
        continuous_norm.comp (continuous_id.sub continuous_const)
      have hcomp := hcont.continuousAt.tendsto.comp hK_tendsto
      simpa only [Function.comp_def, sub_self, norm_zero] using hcomp
    have hδ : 0 < -d i := by dsimp only [d]; linarith
    filter_upwards [hdecomp, hupper q hbq, hn_top.eventually_gt_atTop i.val,
      hnorm_lim.eventually (gt_mem_nhds hδ)] with k hdk hq_hi hnk hnorm
    have hne : Nonempty (Fin (n k)) := ⟨⟨0, Nat.zero_lt_of_lt hnk⟩⟩
    rw [Matrix.nthEigenvalue_anisotropicSampleCovariance_eq_companion (hA_psd k) (Z k) i.val]
    let Wk : Matrix (Fin (n k)) (Fin r) ℝ := (Real.sqrt (n k : ℝ))⁻¹ • ((Z k)ᵀ * U₁ k)
    let S₀k := Matrix.companionSampleCovariance (B k) (Z k)
    have hS_herm : (S₀k + Wk * Matrix.diagonal α * Wkᵀ).IsHermitian :=
      (Matrix.isHermitian_companionSampleCovariance (hB_psd k) (Z k)).add (by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
          (Matrix.isHermitian_diagonal α).mul_mul_conjTranspose_same Wk)
    have heq := Matrix.IsHermitian.nthEigenvalue_eq_of_charpoly_eq
      (Matrix.isHermitian_companionSampleCovariance (hA_psd k) (Z k)) hS_herm
      (congrArg Matrix.charpoly (hcomp_split k hdk)) i.val
    rw [heq]
    by_contra! hge
    have hK_ge := (Matrix.spikedBlock_nthEigenvalue_ge_iff
      (Matrix.isHermitian_companionSampleCovariance (hB_psd k) (Z k)) Wk hα_pos hq_hi i hnk).mp hge
    have hweyl := Matrix.IsHermitian.abs_eigenvalues₀_sub_le_norm
      (A := Wkᵀ * ((q : ℝ) • 1 - S₀k)⁻¹ * Wk - Matrix.diagonal (fun j ↦ (α j)⁻¹))
      (B := Matrix.diagonal d)
      (by
        have hPinv :
            ((q : ℝ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℝ) - S₀k)⁻¹.IsHermitian :=
          ((Matrix.isHermitian_companionSampleCovariance (hB_psd k) (Z k)).posDef_smul_one_sub
            hq_hi).inv.isHermitian
        have hW :
            (Wkᵀ * ((q : ℝ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℝ) - S₀k)⁻¹ *
              Wk).IsHermitian := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
            hPinv.conjTranspose_mul_mul_same Wk
        exact hW.sub (Matrix.isHermitian_diagonal _))
      (Matrix.isHermitian_diagonal d) ⟨i.val, by simp⟩
    have hdi := nthEigenvalue_diagonal_antitone_apply hd_anti i
    rw [(Matrix.isHermitian_diagonal d).nthEigenvalue_of_lt (by simp)] at hdi
    rw [Matrix.IsHermitian.nthEigenvalue_of_lt _ (by simp)] at hK_ge
    linarith [(abs_lt.mp (hweyl.trans_lt hnorm)).2]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, hbulk⟩
  · -- Part 1: supercritical spike `α i > silversteinSpikeThreshold c H`
    let y := silversteinPsi c H (α i)
    have hby : b < y := generalizedMPBulkEdge_lt_silversteinPsi hH hc.le hi
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (max_lt hby (sub_lt_self y hε))
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (lt_add_of_pos_right y hε)
    have hbq₁ : b < (q₁ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq₁_lo
    have hbq₂ : b < (q₂ : ℝ) := hby.trans hq₂_lo
    have hgap₁ : (α i)⁻¹ < realCompanionNegStieltjes c H (q₁ : ℝ) := by
      rw [← realCompanionNegStieltjes_silversteinPsi hH hc hi]
      exact strictAntiOn_realCompanionNegStieltjes hH hc hbq₁ hby hq₁_hi
    have hgap₂ : realCompanionNegStieltjes c H (q₂ : ℝ) < (α i)⁻¹ := by
      rw [← realCompanionNegStieltjes_silversteinPsi hH hc hi]
      exact strictAntiOn_realCompanionNegStieltjes hH hc hby hbq₂ hq₂_lo
    have hev : ∀ᶠ k in atTop,
        (q₁ : ℝ) <
          (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k)).nthEigenvalue i.val ∧
        (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k)).nthEigenvalue i.val <
          (q₂ : ℝ) :=
      (hsec_gt i q₁ hbq₁ hgap₁).and (hsec_lt i q₂ hbq₂ hgap₂)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    exact ⟨N, fun k hk ↦ by
      rw [Real.dist_eq, abs_lt]
      have h1 := lt_of_le_of_lt (le_max_right _ _) hq₁_lo
      exact ⟨by linarith [(hN k hk).1], by linarith [(hN k hk).2]⟩⟩
  · -- Part 2: subcritical/critical spike `α i ≤ silversteinSpikeThreshold c H`
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨q, hbq, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right b hε)
    have hgap : realCompanionNegStieltjes c H (q : ℝ) < (α i)⁻¹ :=
      realCompanionNegStieltjes_lt_inv_of_le_threshold hH hc hbq (hα_pos i) hi
    have hev : ∀ᶠ k in atTop,
        b - ε <
          (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k)).nthEigenvalue i.val ∧
        (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k)).nthEigenvalue i.val <
          (q : ℝ) := by
      filter_upwards [hlower ε hε, hsec_lt i q hbq hgap] with k hlo hhi
      have hmono : (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k)).nthEigenvalue r ≤
          (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k)).nthEigenvalue i.val :=
        (Matrix.posSemidef_anisotropicSampleCovariance (A k) (Z k)).nthEigenvalue_antitone i.isLt.le
      exact ⟨lt_of_lt_of_le hlo hmono, hhi⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    exact ⟨N, fun k hk ↦ by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(hN k hk).1], by linarith [(hN k hk).2]⟩⟩

end DeterministicBBPDeduction

end ProbabilityTheory
