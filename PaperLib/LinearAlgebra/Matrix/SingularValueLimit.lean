module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.PluckerConvexHull
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan

/-!
# Archimedean Singular-Value Limits, Compound Norms, and Benoist's Limit Formula

This module develops the Archimedean Euclidean singular-value and eigenvalue-modulus API for
square matrices over `ℝ` and `ℂ`, culminating in Benoist's limit formula and the singular-value
gap criterion for proximality:

1. **Euclidean singular-value API**: identifies the leading singular value with the `ℓ²` operator
   norm (`Matrix.singularValues_zero_eq_l2OpNorm`), relates the product of singular values to
   `‖A.det‖` (`Matrix.prod_singularValues_eq_norm_det`), computes the singular values of inverses
   (`Matrix.singularValues_inv`, `Matrix.singularValues_last_inv_eq_l2OpNorm_inv`), and shows that
   real-to-complexification preserves all singular values
   (`Matrix.singularValues_map_real_complex`).
2. **Compound matrix unitarity and `ℓ²` operator norm**: extends
   `TauCeti.AlgebraicGeometry.KempfFlag.compoundMatrix` with power, conjugate-transpose, and
   unitary-group preservation laws, proving via SVD that `‖toEuclideanCLM (compoundMatrix k A)‖`
   equals the product of the top `k` singular values (`Matrix.l2OpNorm_compoundMatrix`).
3. **Sorted eigenvalue moduli, rotations, and proximality**: defines `Matrix.eigenModuli`,
   `Matrix.realEigenModuli`, and `Matrix.maxEigenModulus`, proves their invariance, power,
   inverse, diagonal, compound-matrix, and scaled-rotation formulas, and introduces
   `Matrix.IsComplexProximal`, `Matrix.IsComplexBiproximal`, `Matrix.IsRealProximal`, and
   `Matrix.IsRealBiproximal`.
4. **Archimedean Benoist limit theorem**: combines Gelfand's formula in the `ℓ²` operator norm
   (`Matrix.tendsto_l2OpNorm_pow_root`) with compound matrices to prove
   `((toEuclideanLin (g.1 ^ m)).singularValues i) ^ (m : ℝ)⁻¹ → eigenModuli g.1 i` over `ℂ` and
   `ℝ` (`Matrix.tendsto_singularValues_pow_root`, `Matrix.tendsto_singularValues_pow_root_real`),
   and deduces proximality from an exponential singular-value gap
   (`Matrix.isComplexProximal_of_exp_singularValue_gap`,
   `Matrix.isRealProximal_of_exp_singularValue_gap`), together with concrete witnesses on
   `GL (Fin 2) ℂ` and `GL (Fin 2) ℝ`.

## Main declarations

- `Matrix.singularValues_zero_eq_l2OpNorm`, `Matrix.prod_singularValues_eq_norm_det`,
  `Matrix.singularValues_inv`, `Matrix.singularValues_last_inv_eq_l2OpNorm_inv`,
  `Matrix.singularValues_map_real_complex`.
- `Matrix.compoundMatrix_pow`, `Matrix.pluckerCompoundMatrix_conjTranspose`,
  `Matrix.pluckerCompoundMatrix_mem_unitaryGroup`, `Matrix.l2OpNorm_compoundMatrix`,
  `Matrix.l2OpNorm_compoundMatrix_zero`.
- `Matrix.eigenModuli`, `Matrix.realEigenModuli`, `Matrix.maxEigenModulus`,
  `Matrix.eigenModuli_nonneg`, `Matrix.eigenModuli_antitone`, `Matrix.eigenModuli_conj`,
  `Matrix.eigenModuli_diagonal`, `Matrix.eigenModuli_pow`, `Matrix.eigenModuli_inv`,
  `Matrix.maxEigenModulus_compoundMatrix`, `Matrix.eigenModuli_compoundMatrix_zero`,
  `Matrix.eigenModuli_blockDiag_rotation`.
- `Matrix.IsComplexProximal`, `Matrix.IsComplexBiproximal`, `Matrix.IsRealProximal`,
  `Matrix.IsRealBiproximal`.
- `Matrix.tendsto_l2OpNorm_pow_root`, `Matrix.tendsto_singularValues_pow_root`,
  `Matrix.tendsto_singularValues_pow_root_real`,
  `Matrix.isComplexProximal_of_exp_singularValue_gap`,
  `Matrix.isRealProximal_of_exp_singularValue_gap`.
-/

public section

noncomputable section

open Filter Polynomial Topology
open scoped BigOperators Matrix NNReal
open TauCeti.AlgebraicGeometry.KempfFlag

namespace Matrix

/-! ### Section 1: Basic Euclidean Singular-Value API for Matrices -/

section BasicSingularValues

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The top singular value of a square matrix equals its Euclidean `ℓ²` operator norm
`‖Matrix.toEuclideanCLM A‖` (and hence `‖A‖` under `Matrix.Norms.L2Operator`). -/
theorem singularValues_zero_eq_l2OpNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝕜) :
    (toEuclideanLin A).singularValues 0 = ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) A‖ :=
  (LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero (toEuclideanLin A)).symm

/-- Every singular value of an invertible `n × n` matrix is strictly positive. -/
theorem singularValues_pos_of_mem_gl (g : GL (Fin n) 𝕜) (i : Fin n) :
    0 < (toEuclideanLin (g : Matrix (Fin n) (Fin n) 𝕜)).singularValues i := by
  obtain ⟨d, ⟨hd, hanti, U, V, hg⟩, -⟩ :=
    GeneralLinearGroup.existsUnique_pos_antitone_and_eq_unitary_mul_diagonal_mul_unitary g
  rw [singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    (g : Matrix (Fin n) (Fin n) 𝕜) d (fun j ↦ (hd j).le) hanti U V hg i]
  exact hd i

/-- The product of the `n` singular values of `A : Matrix (Fin n) (Fin n) 𝕜` equals `‖A.det‖`. -/
theorem prod_singularValues_eq_norm_det (A : Matrix (Fin n) (Fin n) 𝕜) :
    ∏ i : Fin n, (toEuclideanLin A).singularValues i = ‖A.det‖ := by
  have h1 := LinearMap.normDet_eq_prod_singularValues (toEuclideanLin A)
  rw [finrank_euclideanSpace, Fintype.card_fin, ← Fin.prod_univ_eq_prod_range] at h1
  rw [← h1, LinearMap.normDet_eq_norm_det, toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

private def revPermMatrix (𝕜 : Type*) [Semiring 𝕜] (n : ℕ) : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦ if i.rev = j then 1 else 0

private lemma revPermMatrix_mem_unitaryGroup (n : ℕ) :
    revPermMatrix 𝕜 n ∈ unitaryGroup (Fin n) 𝕜 := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, revPermMatrix, of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i.rev]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij, show j.rev ≠ i.rev from fun h ↦ hij (Fin.rev_injective h.symm)]
  · intro k _ hk; simp [hk.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma revPermMatrix_mul_diagonal_mul_revPermMatrix (d : Fin n → 𝕜) :
    revPermMatrix 𝕜 n * diagonal (fun j ↦ d j.rev) * revPermMatrix 𝕜 n = diagonal d := by
  ext i j
  simp only [Matrix.mul_apply, diagonal_apply, revPermMatrix, of_apply]
  rw [Finset.sum_eq_single j.rev]
  · rw [Finset.sum_eq_single j.rev]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, show i.rev ≠ j.rev from fun h ↦ hij (Fin.rev_injective h)]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk; simp [show k.rev ≠ j from fun h ↦ hk (by rw [← h, Fin.rev_rev])]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The singular values of `g⁻¹` for `g : GL (Fin n) 𝕜` are the reciprocals of the singular values
of `g` in reversed order. -/
theorem singularValues_inv (g : GL (Fin n) 𝕜) (i : Fin n) :
    (toEuclideanLin ((g⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)).singularValues i =
      ((toEuclideanLin (g : Matrix (Fin n) (Fin n) 𝕜)).singularValues i.rev)⁻¹ := by
  obtain ⟨U, V, hg⟩ := exists_unitary_mul_diagonal_mul_unitary (g : Matrix (Fin n) (Fin n) 𝕜)
  set σ : Fin n → ℝ := fun j ↦ (toEuclideanLin (g : Matrix (Fin n) (Fin n) 𝕜)).singularValues j
  have hσ_pos : ∀ j : Fin n, 0 < σ j := singularValues_pos_of_mem_gl g
  have hdiag : diagonal (fun j ↦ (σ j : 𝕜)) * diagonal (fun j ↦ (((σ j)⁻¹ : ℝ) : 𝕜)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext j; rw [← map_mul, mul_inv_cancel₀ (hσ_pos j).ne', map_one]
  have hmul : (g : Matrix (Fin n) (Fin n) 𝕜) *
      ((star V : Matrix (Fin n) (Fin n) 𝕜) * diagonal (fun j ↦ (((σ j)⁻¹ : ℝ) : 𝕜)) *
        (star U : Matrix (Fin n) (Fin n) 𝕜)) = 1 := by
    calc (g : Matrix (Fin n) (Fin n) 𝕜) *
          ((star V : Matrix (Fin n) (Fin n) 𝕜) * diagonal (fun j ↦ (((σ j)⁻¹ : ℝ) : 𝕜)) *
            (star U : Matrix (Fin n) (Fin n) 𝕜))
        = (U : Matrix (Fin n) (Fin n) 𝕜) * diagonal (fun j ↦ (σ j : 𝕜)) *
            ((V : Matrix (Fin n) (Fin n) 𝕜) * (star V : Matrix (Fin n) (Fin n) 𝕜)) *
            diagonal (fun j ↦ (((σ j)⁻¹ : ℝ) : 𝕜)) * (star U : Matrix (Fin n) (Fin n) 𝕜) := by
          rw [hg]; simp only [σ, Matrix.mul_assoc]
      _ = (U : Matrix (Fin n) (Fin n) 𝕜) *
            (diagonal (fun j ↦ (σ j : 𝕜)) * diagonal (fun j ↦ (((σ j)⁻¹ : ℝ) : 𝕜))) *
            (star U : Matrix (Fin n) (Fin n) 𝕜) := by
          rw [Unitary.mul_star_self_of_mem V.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hdiag, Matrix.mul_one, Unitary.mul_star_self_of_mem U.2]
  have hinv : ((g⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) =
      (star V : Matrix (Fin n) (Fin n) 𝕜) * diagonal (fun j ↦ (((σ j)⁻¹ : ℝ) : 𝕜)) *
        (star U : Matrix (Fin n) (Fin n) 𝕜) := by
    have hleft := congrArg (fun M ↦ ((g⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) * M) hmul
    simpa only [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mul, Matrix.mul_one] using hleft.symm
  let P : unitaryGroup (Fin n) 𝕜 := ⟨revPermMatrix 𝕜 n, revPermMatrix_mem_unitaryGroup n⟩
  have hinv' : ((g⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) =
      ((star V * P : unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) *
        diagonal (fun j ↦ (((σ j.rev)⁻¹ : ℝ) : 𝕜)) *
        ((P * star U : unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) := by
    rw [hinv, ← revPermMatrix_mul_diagonal_mul_revPermMatrix (fun j ↦ (((σ j)⁻¹ : ℝ) : 𝕜))]
    simp only [Submonoid.coe_mul, Unitary.coe_star, P, Matrix.mul_assoc]
  exact singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    ((g⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) (fun j ↦ (σ j.rev)⁻¹)
    (fun j ↦ inv_nonneg.mpr (hσ_pos j.rev).le)
    (fun a b hab ↦ inv_anti₀ (hσ_pos a.rev)
      ((toEuclideanLin (g : Matrix (Fin n) (Fin n) 𝕜)).singularValues_antitone
        (Fin.rev_le_rev.mpr hab)))
    (star V * P) (P * star U) hinv' i

/-- For `0 < n` and `g : GL (Fin n) 𝕜`, the reciprocal of the smallest singular value of `g` equals
the Euclidean `ℓ²` operator norm of `g⁻¹`. -/
theorem singularValues_last_inv_eq_l2OpNorm_inv (hn : 0 < n) (g : GL (Fin n) 𝕜) :
    ((toEuclideanLin (g : Matrix (Fin n) (Fin n) 𝕜)).singularValues (n - 1))⁻¹ =
      ‖toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) ((g⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)‖ := by
  have h := singularValues_inv g ⟨0, hn⟩
  have hrev : ((⟨0, hn⟩ : Fin n).rev : ℕ) = n - 1 := by simp [Fin.val_rev]
  change (toEuclideanLin ((g⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)).singularValues 0 =
    _ at h
  rw [hrev, singularValues_zero_eq_l2OpNorm] at h
  exact h.symm

private lemma map_ofReal_mem_unitaryGroup {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ unitaryGroup (Fin n) ℝ) :
    U.map Complex.ofReal ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff] at hU ⊢
  have hstar : star (U.map Complex.ofReal) = (star U).map Complex.ofReal := by
    ext i j; simp [star_apply]
  rw [hstar]
  change RingHom.mapMatrix Complex.ofRealHom U *
    RingHom.mapMatrix Complex.ofRealHom (star U) = 1
  rw [← map_mul, hU, map_one]

/-- Embedding a real `n × n` matrix into `Matrix (Fin n) (Fin n) ℂ` via `Complex.ofReal`
preserves all singular values. -/
theorem singularValues_map_real_complex (A : Matrix (Fin n) (Fin n) ℝ) :
    (toEuclideanLin (A.map Complex.ofReal)).singularValues =
      (toEuclideanLin A).singularValues := by
  obtain ⟨U, V, hA⟩ := exists_unitary_mul_diagonal_mul_unitary A
  let Uc : unitaryGroup (Fin n) ℂ := ⟨U.1.map Complex.ofReal, map_ofReal_mem_unitaryGroup U.2⟩
  let Vc : unitaryGroup (Fin n) ℂ := ⟨V.1.map Complex.ofReal, map_ofReal_mem_unitaryGroup V.2⟩
  have hAc : A.map Complex.ofReal = (Uc : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun j : Fin n ↦ (((toEuclideanLin A).singularValues j : ℝ) : ℂ)) * Vc := by
    have hmap := congrArg (RingHom.mapMatrix Complex.ofRealHom) hA
    simp only [map_mul, RingHom.mapMatrix_apply] at hmap
    change A.map Complex.ofRealHom = _
    rw [hmap]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  ext i
  by_cases hi : i < n
  · exact singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
      (A.map Complex.ofReal) (fun j : Fin n ↦ (toEuclideanLin A).singularValues j)
      (fun j ↦ (toEuclideanLin A).singularValues_nonneg j)
      (fun _ _ hab ↦ (toEuclideanLin A).singularValues_antitone hab) Uc Vc hAc ⟨i, hi⟩
  · push Not at hi
    rw [(toEuclideanLin (A.map Complex.ofReal)).singularValues_of_finrank_le
        (by simpa [finrank_euclideanSpace] using hi),
      (toEuclideanLin A).singularValues_of_finrank_le
        (by simpa [finrank_euclideanSpace] using hi)]

end BasicSingularValues

/-! ### Section 2: Compound Matrix Unitarity and `ℓ²` Operator Norm -/

section CompoundNorm

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- Compound matrices commute with matrix powers:
`compoundMatrix k (A ^ m) = (compoundMatrix k A) ^ m`. -/
@[simp]
theorem compoundMatrix_pow {R : Type*} [CommRing R] (k : ℕ) (A : Matrix (Fin n) (Fin n) R)
    (m : ℕ) :
    compoundMatrix k (A ^ m) = (compoundMatrix k A) ^ m := by
  induction m with
  | zero => simp [compoundMatrix_one]
  | succ m ih => rw [pow_succ, pow_succ, compoundMatrix_mul, ih]

/-- Compound matrices commute with conjugate transpose. -/
@[simp]
theorem pluckerCompoundMatrix_conjTranspose {R : Type*} [CommRing R] [StarRing R] (k : ℕ)
    (A : Matrix (Fin n) (Fin n) R) :
    (compoundMatrix k A)ᴴ = compoundMatrix k Aᴴ := by
  ext I J
  change star (A.submatrix J.emb I.emb).det = (Aᴴ.submatrix I.emb J.emb).det
  rw [← det_conjTranspose]; congr 1

/-- The `k`-th compound matrix of a unitary matrix is unitary. -/
theorem pluckerCompoundMatrix_mem_unitaryGroup (k : ℕ) {U : Matrix (Fin n) (Fin n) 𝕜}
    (hU : U ∈ unitaryGroup (Fin n) 𝕜) :
    compoundMatrix k U ∈ unitaryGroup (PluckerIdx n k) 𝕜 := by
  rw [mem_unitaryGroup_iff] at hU ⊢
  rw [star_eq_conjTranspose, pluckerCompoundMatrix_conjTranspose, ← star_eq_conjTranspose,
    ← compoundMatrix_mul, hU, compoundMatrix_one]

private lemma image_pluckerEmb {n k : ℕ} (I : PluckerIdx n k) :
    Finset.univ.image I.emb = I.1 := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  rw [← Set.mem_range, PluckerIdx.range_emb, Finset.mem_coe]

private lemma castLE_le_pluckerEmb {n k : ℕ} (hk : k ≤ n) (I : PluckerIdx n k) (r : Fin k) :
    Fin.castLE hk r ≤ I.emb r := by
  change (r : ℕ) ≤ (I.emb r : ℕ)
  suffices h : ∀ (m : ℕ) (hm : m < k), m ≤ (I.emb ⟨m, hm⟩ : ℕ) from h r.val r.isLt
  intro m
  induction m with
  | zero => intro _; exact Nat.zero_le _
  | succ m ih =>
    intro hm
    have hprev := ih (Nat.lt_of_succ_lt hm)
    have hlt : (I.emb ⟨m, Nat.lt_of_succ_lt hm⟩ : ℕ) < (I.emb ⟨m + 1, hm⟩ : ℕ) :=
      I.emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
    omega

private lemma prod_plucker_le_top {n k : ℕ} (hk : k ≤ n) {f : Fin n → ℝ}
    (hf_nonneg : ∀ i, 0 ≤ f i) (hf_anti : Antitone f) (I : PluckerIdx n k) :
    ∏ x ∈ I.1, f x ≤ ∏ j : Fin k, f (Fin.castLE hk j) := by
  rw [← image_pluckerEmb I, Finset.prod_image (fun _ _ _ _ h ↦ I.emb.injective h)]
  gcongr with r _
  · exact fun r _ ↦ hf_nonneg _
  · exact hf_anti (castLE_le_pluckerEmb hk I r)

private def topPluckerIdx {n k : ℕ} (hk : k ≤ n) : PluckerIdx n k :=
  ⟨Finset.univ.image (Fin.castLE hk), by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_fin]⟩

private lemma prod_topPluckerIdx {α : Type*} [CommMonoid α] {n k : ℕ} (hk : k ≤ n)
    (f : Fin n → α) :
    ∏ x ∈ (topPluckerIdx hk).1, f x = ∏ j : Fin k, f (Fin.castLE hk j) :=
  Finset.prod_image (fun _ _ _ _ h ↦ Fin.castLE_injective hk h)

/-- The Euclidean `ℓ²` operator norm of `compoundMatrix k A` equals the product of the top `k`
singular values of `A` (for every `k ≤ n`, including `k = 0`). -/
theorem l2OpNorm_compoundMatrix {k : ℕ} (hk : k ≤ n) (A : Matrix (Fin n) (Fin n) 𝕜) :
    ‖toEuclideanCLM (n := PluckerIdx n k) (𝕜 := 𝕜) (compoundMatrix k A)‖ =
      ∏ j : Fin k, (toEuclideanLin A).singularValues (Fin.castLE hk j) := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨U, V, hA⟩ := exists_unitary_mul_diagonal_mul_unitary A
  set σ : Fin n → ℝ := fun i ↦ (toEuclideanLin A).singularValues i
  let Uk : unitaryGroup (PluckerIdx n k) 𝕜 :=
    ⟨compoundMatrix k U, pluckerCompoundMatrix_mem_unitaryGroup k U.2⟩
  let Vk : unitaryGroup (PluckerIdx n k) 𝕜 :=
    ⟨compoundMatrix k V, pluckerCompoundMatrix_mem_unitaryGroup k V.2⟩
  have hcomp : compoundMatrix k A =
      (Uk : Matrix (PluckerIdx n k) (PluckerIdx n k) 𝕜) *
        diagonal (fun I : PluckerIdx n k ↦ ∏ x ∈ I.1, (σ x : 𝕜)) * Vk := by
    rw [hA, compoundMatrix_mul, compoundMatrix_mul, compoundMatrix_diagonal]
  rw [← singularValues_zero_eq_l2OpNorm, hcomp, singularValues_toEuclideanLin_mul_unitary,
    singularValues_toEuclideanLin_unitary_mul, singularValues_zero_eq_l2OpNorm,
    l2_opNorm_toEuclideanCLM, l2_opNorm_diagonal]
  have hnorm (I : PluckerIdx n k) : ‖∏ x ∈ I.1, (σ x : 𝕜)‖ = ∏ x ∈ I.1, σ x := by
    rw [norm_prod]
    exact Finset.prod_congr rfl fun x _ ↦
      RCLike.norm_of_nonneg ((toEuclideanLin A).singularValues_nonneg x)
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg
      (Finset.prod_nonneg fun j _ ↦ (toEuclideanLin A).singularValues_nonneg _)).mpr fun I ↦ ?_
    rw [hnorm]
    exact prod_plucker_le_top hk (fun x ↦ (toEuclideanLin A).singularValues_nonneg x)
      (fun _ _ hab ↦ (toEuclideanLin A).singularValues_antitone hab) I
  · rw [← prod_topPluckerIdx hk σ, ← hnorm (topPluckerIdx hk)]
    exact norm_le_pi_norm (fun I : PluckerIdx n k ↦ ∏ x ∈ I.1, (σ x : 𝕜)) (topPluckerIdx hk)

/-- In exterior degree `0`, `compoundMatrix 0 A` has Euclidean `ℓ²` operator norm `1`. -/
@[simp]
theorem l2OpNorm_compoundMatrix_zero (A : Matrix (Fin n) (Fin n) 𝕜) :
    ‖toEuclideanCLM (n := PluckerIdx n 0) (𝕜 := 𝕜) (compoundMatrix 0 A)‖ = 1 := by
  simpa using l2OpNorm_compoundMatrix (Nat.zero_le n) A

end CompoundNorm

/-! ### Section 3: Sorted Eigenvalue Moduli, Rotations, and Proximality -/

section EigenModuli

private lemma card_roots_charpoly_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    Multiset.card M.charpoly.roots = Fintype.card ι := by
  rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim]

private lemma coe_ofFn_eq_map_univ {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.ofFn f : Multiset α) = Finset.univ.val.map f := by
  rw [List.ofFn_eq_map, ← Multiset.map_coe]; rfl

private lemma roots_prod_X_sub_C_univ {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    (∏ i : ι, (X - C (f i))).roots = Finset.univ.val.map f := by
  have hprod : (∏ i : ι, (X - C (f i))) = ((Finset.univ.val.map f).map fun a ↦ X - C a).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  rw [hprod, roots_multiset_prod_X_sub_C]

/-- The `n` eigenvalue moduli of `A : Matrix (Fin n) (Fin n) ℂ`, sorted in nonincreasing order
with algebraic multiplicity from the roots of `A.charpoly`. -/
def eigenModuli {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : ℝ :=
  ((A.charpoly.roots.map (fun z : ℂ ↦ ‖z‖)).sort (· ≥ ·))[i.val]'(by
    rw [Multiset.length_sort, Multiset.card_map, card_roots_charpoly_complex, Fintype.card_fin]
    exact i.isLt)

/-- Definitional expansion of `Matrix.eigenModuli`. -/
lemma eigenModuli_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    eigenModuli A i =
      ((A.charpoly.roots.map (fun z : ℂ ↦ ‖z‖)).sort (· ≥ ·))[i.val]'(by
        rw [Multiset.length_sort, Multiset.card_map, card_roots_charpoly_complex, Fintype.card_fin]
        exact i.isLt) := by rfl

/-- The multiset of values of `Matrix.eigenModuli A` equals the multiset of moduli of the roots of
`A.charpoly`. -/
theorem multiset_map_eigenModuli {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Finset.univ.val.map (eigenModuli A) = A.charpoly.roots.map (fun z : ℂ ↦ ‖z‖) := by
  set l : List ℝ := (A.charpoly.roots.map (fun z : ℂ ↦ ‖z‖)).sort (· ≥ ·)
  have hlen : l.length = n := by
    rw [Multiset.length_sort, Multiset.card_map, card_roots_charpoly_complex, Fintype.card_fin]
  have hofFn : List.ofFn (eigenModuli A) = l :=
    List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp [eigenModuli_def, l]
  rw [← coe_ofFn_eq_map_univ, hofFn]
  exact Multiset.sort_eq _ _

/-- `Matrix.eigenModuli A` is nonincreasing. -/
theorem eigenModuli_antitone {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Antitone (eigenModuli A) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hpw := Multiset.pairwise_sort (A.charpoly.roots.map (fun z : ℂ ↦ ‖z‖)) (· ≥ ·)
    rw [List.pairwise_iff_getElem] at hpw
    exact hpw i.val j.val _ _ hlt

/-- Every sorted eigenvalue modulus is nonnegative. -/
theorem eigenModuli_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    0 ≤ eigenModuli A i := by
  have hmem : eigenModuli A i ∈ A.charpoly.roots.map (fun z : ℂ ↦ ‖z‖) := by
    rw [← multiset_map_eigenModuli]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  obtain ⟨z, -, hz⟩ := Multiset.mem_map.mp hmem
  exact hz ▸ norm_nonneg z

/-- Any antitone `f : Fin n → ℝ` with the same multiset as the eigenvalue moduli of `A` equals
`Matrix.eigenModuli A`. -/
theorem eigenModuli_eq_of_antitone_of_map_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (f : Fin n → ℝ) (hf : Antitone f)
    (hmap : Finset.univ.val.map f = A.charpoly.roots.map (fun z : ℂ ↦ ‖z‖)) :
    eigenModuli A = f := by
  have hperm : List.Perm (List.ofFn (eigenModuli A)) (List.ofFn f) := by
    rw [← Multiset.coe_eq_coe, coe_ofFn_eq_map_univ, coe_ofFn_eq_map_univ,
      multiset_map_eigenModuli, hmap]
  have hpw (g : Fin n → ℝ) (hg : Antitone g) : (List.ofFn g).Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j _ _ hij; simp only [List.getElem_ofFn]; exact hg (Fin.mk_le_mk.mpr hij.le)
  have heq : List.ofFn (eigenModuli A) = List.ofFn f :=
    hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
      (hpw _ (eigenModuli_antitone A)) (hpw _ hf)
  funext i; simpa using congrArg (fun l : List ℝ ↦ l[i.val]?) heq

/-- Matrices with the same characteristic polynomial have the same `Matrix.eigenModuli`. -/
theorem eigenModuli_eq_of_charpoly_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (h : A.charpoly = B.charpoly) :
    eigenModuli A = eigenModuli B := by
  funext i; simp only [eigenModuli_def, h]

/-- `Matrix.eigenModuli` is invariant under conjugation by `GL (Fin n) ℂ`. -/
theorem eigenModuli_conj {n : ℕ} (P : GL (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    eigenModuli ((P : Matrix (Fin n) (Fin n) ℂ) * A *
        ((P⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) = eigenModuli A := by
  rw [(Matrix.inv_eq_right_inv P.mul_inv).symm]
  exact eigenModuli_eq_of_charpoly_eq (charpoly_units_conj P A)

/-- For any diagonal complex matrix sorted by a permutation `e`, `eigenModuli` equals
`‖d (e ·)‖`. -/
theorem eigenModuli_diagonal_of_perm {n : ℕ} (d : Fin n → ℂ) (e : Equiv.Perm (Fin n))
    (hd : Antitone (fun i ↦ ‖d (e i)‖)) :
    eigenModuli (diagonal d) = fun i ↦ ‖d (e i)‖ := by
  refine eigenModuli_eq_of_antitone_of_map_eq (diagonal d) (fun i ↦ ‖d (e i)‖) hd ?_
  rw [charpoly_diagonal, roots_prod_X_sub_C_univ, Multiset.map_map]
  have he : Finset.univ.val.map e = (Finset.univ : Finset (Fin n)).val := by
    rw [← Finset.image_val_of_injOn (fun _ _ _ _ h ↦ e.injective h),
      Finset.image_univ_of_surjective e.surjective]
  conv_rhs => rw [← he, Multiset.map_map]
  rfl

/-- For a diagonal complex matrix with nonincreasing entry moduli, `eigenModuli` recovers the
diagonal moduli. -/
theorem eigenModuli_diagonal {n : ℕ} {d : Fin n → ℂ} (hd : Antitone (fun i ↦ ‖d i‖)) :
    eigenModuli (diagonal d) = fun i ↦ ‖d i‖ :=
  eigenModuli_diagonal_of_perm d (Equiv.refl _) hd

/-- Every eigenvalue modulus of an invertible complex matrix is strictly positive. -/
theorem eigenModuli_pos_of_mem_gl {n : ℕ} (g : GL (Fin n) ℂ) (i : Fin n) :
    0 < eigenModuli (g : Matrix (Fin n) (Fin n) ℂ) i := by
  have hmem : eigenModuli (g : Matrix (Fin n) (Fin n) ℂ) i ∈
      (g : Matrix (Fin n) (Fin n) ℂ).charpoly.roots.map (fun z : ℂ ↦ ‖z‖) := by
    rw [← multiset_map_eigenModuli]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  obtain ⟨z, hz_mem, hz_norm⟩ := Multiset.mem_map.mp hmem
  rw [← hz_norm, norm_pos_iff]
  rintro rfl
  exact ((isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
    (by rw [det_eq_prod_roots_charpoly]; exact Multiset.prod_eq_zero hz_mem)

/-- Eigenvalue moduli of a matrix power `A ^ m` equal the `m`-th powers of the eigenvalue moduli
of `A`. -/
@[simp]
theorem eigenModuli_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (i : Fin n) :
    eigenModuli (A ^ m) i = (eigenModuli A i) ^ m := by
  suffices hfun : eigenModuli (A ^ m) = fun j ↦ (eigenModuli A j) ^ m from congrFun hfun i
  refine eigenModuli_eq_of_antitone_of_map_eq (A ^ m) (fun j ↦ (eigenModuli A j) ^ m)
    (fun a b hab ↦ pow_le_pow_left₀ (eigenModuli_nonneg A b) (eigenModuli_antitone A hab) m) ?_
  have hcp : (A ^ m).charpoly = (A.charpoly.roots.map fun μ ↦ X - C (μ ^ m)).prod := by
    simpa only [map_pow, aeval_X, eval_pow, eval_X] using
      charpoly_aeval_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits A.charpoly) (X ^ m)
  have hroots : (A ^ m).charpoly.roots = A.charpoly.roots.map (· ^ m) := by
    rw [hcp]; simpa [Multiset.map_map, Function.comp_def] using
      roots_multiset_prod_X_sub_C (A.charpoly.roots.map (· ^ m))
  rw [hroots, Multiset.map_map]
  have hmap : A.charpoly.roots.map (fun z : ℂ ↦ ‖z ^ m‖) =
      (A.charpoly.roots.map (fun z : ℂ ↦ ‖z‖)).map (· ^ m) := by
    rw [Multiset.map_map]; exact Multiset.map_congr rfl fun z _ ↦ norm_pow z m
  change Finset.univ.val.map (fun j ↦ (eigenModuli A j) ^ m) =
    A.charpoly.roots.map (fun z : ℂ ↦ ‖z ^ m‖)
  rw [hmap, ← multiset_map_eigenModuli, Multiset.map_map]; rfl

/-- Eigenvalue moduli of `g⁻¹` for `g : GL (Fin n) ℂ` are the reciprocals of the eigenvalue moduli
of `g` in reversed order. -/
theorem eigenModuli_inv {n : ℕ} (g : GL (Fin n) ℂ) (i : Fin n) :
    eigenModuli ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i =
      (eigenModuli (g : Matrix (Fin n) (Fin n) ℂ) i.rev)⁻¹ := by
  suffices hfun : eigenModuli ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      fun j ↦ (eigenModuli (g : Matrix (Fin n) (Fin n) ℂ) j.rev)⁻¹ from congrFun hfun i
  set G : Matrix (Fin n) (Fin n) ℂ := g.val
  have hdet_ne : G.det ≠ 0 := ((isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
  refine eigenModuli_eq_of_antitone_of_map_eq _ _ (fun a b hab ↦
    inv_anti₀ (eigenModuli_pos_of_mem_gl g a.rev)
      (eigenModuli_antitone _ (Fin.rev_le_rev.mpr hab))) ?_
  have hcp : ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).charpoly =
      (G.charpoly.roots.map fun μ ↦ X - C μ⁻¹).prod := by
    rw [(Matrix.inv_eq_right_inv g.mul_inv).symm, charpoly_inv _ g.isUnit,
      charpolyRev_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _)]
    have hfactor : (G.charpoly.roots.map fun μ ↦ 1 - C μ * X).prod =
        (G.charpoly.roots.map fun μ ↦ (-C μ) * (X - C μ⁻¹)).prod := by
      congr 1; refine Multiset.map_congr rfl fun μ hμ ↦ ?_
      have hμ0 : μ ≠ 0 := fun h0 ↦ hdet_ne (by
        rw [det_eq_prod_roots_charpoly]; exact Multiset.prod_eq_zero (h0 ▸ hμ))
      rw [mul_sub, neg_mul, neg_mul, sub_neg_eq_add, ← C_mul, mul_inv_cancel₀ hμ0, map_one]; ring
    have hneg : (G.charpoly.roots.map fun μ ↦ (-C μ : ℂ[X])).prod =
        (-1 : ℂ[X]) ^ Fintype.card (Fin n) * C G.det := by
      have h1 : (G.charpoly.roots.map fun μ ↦ (-C μ : ℂ[X])).prod =
          (G.charpoly.roots.map fun μ ↦ (-1 : ℂ[X]) * C μ).prod :=
        congrArg Multiset.prod (Multiset.map_congr rfl fun μ _ ↦ by ring)
      rw [h1, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
        card_roots_charpoly_complex, det_eq_prod_roots_charpoly, map_multiset_prod]
    rw [hfactor, Multiset.prod_map_mul, hneg, ← mul_assoc, ← mul_assoc, Ring.inverse_eq_inv]
    have hcancel : (-1 : ℂ[X]) ^ Fintype.card (Fin n) * C G.det⁻¹ *
        (-1 : ℂ[X]) ^ Fintype.card (Fin n) * C G.det = 1 := by
      calc (-1 : ℂ[X]) ^ Fintype.card (Fin n) * C G.det⁻¹ *
            (-1 : ℂ[X]) ^ Fintype.card (Fin n) * C G.det
          = ((-1 : ℂ[X]) * (-1 : ℂ[X])) ^ Fintype.card (Fin n) * C (G.det⁻¹ * G.det) := by
            rw [mul_pow, map_mul]; ring
        _ = 1 := by rw [inv_mul_cancel₀ hdet_ne]; simp
    rw [hcancel, one_mul]
  have hroots : ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).charpoly.roots =
      G.charpoly.roots.map (·⁻¹) := by
    rw [hcp]; simpa [Multiset.map_map, Function.comp_def] using
      roots_multiset_prod_X_sub_C (G.charpoly.roots.map (·⁻¹))
  have hrev_map : Finset.univ.val.map Fin.rev = (Finset.univ : Finset (Fin n)).val := by
    rw [← Finset.image_val_of_injOn (fun _ _ _ _ h ↦ Fin.rev_injective h),
      Finset.image_univ_of_surjective Fin.rev_surjective]
  have h1 : Finset.univ.val.map (fun j : Fin n ↦ (eigenModuli G j.rev)⁻¹) =
      (Finset.univ.val.map (eigenModuli G)).map (·⁻¹) := by
    conv_rhs => rw [← hrev_map, Multiset.map_map, Multiset.map_map]
    rfl
  rw [hroots, Multiset.map_map, h1, multiset_map_eigenModuli, Multiset.map_map]
  exact Multiset.map_congr rfl fun z _ ↦ (norm_inv z).symm

/-- The sorted eigenvalue moduli of a real `n × n` matrix, defined via its complexification
`A.map Complex.ofReal`. -/
def realEigenModuli {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  eigenModuli (A.map Complex.ofReal)

/-- Definitional expansion of `Matrix.realEigenModuli`. -/
lemma realEigenModuli_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    realEigenModuli A = eigenModuli (A.map Complex.ofReal) := by rfl

/-- Every real eigenvalue modulus is nonnegative. -/
theorem realEigenModuli_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    0 ≤ realEigenModuli A i :=
  eigenModuli_nonneg _ i

/-- `Matrix.realEigenModuli A` is nonincreasing. -/
theorem realEigenModuli_antitone {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Antitone (realEigenModuli A) :=
  eigenModuli_antitone _

private def realToComplexGL {n : ℕ} (g : GL (Fin n) ℝ) : GL (Fin n) ℂ :=
  Units.map (RingHom.mapMatrix Complex.ofRealHom).toMonoidHom g

private lemma coe_realToComplexGL {n : ℕ} (g : GL (Fin n) ℝ) :
    (realToComplexGL g : Matrix (Fin n) (Fin n) ℂ) =
      (g : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal := rfl

/-- `Matrix.realEigenModuli` is invariant under conjugation by `GL (Fin n) ℝ`. -/
theorem realEigenModuli_conj {n : ℕ} (P : GL (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    realEigenModuli ((P : Matrix (Fin n) (Fin n) ℝ) * A *
        ((P⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) = realEigenModuli A := by
  have h : (((P : Matrix (Fin n) (Fin n) ℝ) * A *
      ((P⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)).map Complex.ofReal) =
      (realToComplexGL P : Matrix (Fin n) (Fin n) ℂ) * (A.map Complex.ofReal) *
        (((realToComplexGL P)⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
    have hinv : realToComplexGL P⁻¹ = (realToComplexGL P)⁻¹ := by simp [realToComplexGL]
    rw [← hinv]
    change RingHom.mapMatrix Complex.ofRealHom
      ((P : Matrix (Fin n) (Fin n) ℝ) * A *
        ((P⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) = _
    rw [map_mul, map_mul]; rfl
  rw [realEigenModuli_def, realEigenModuli_def, h, eigenModuli_conj]

/-- `Matrix.realEigenModuli` of a power `A ^ m` equals the `m`-th powers of `realEigenModuli A`. -/
@[simp]
theorem realEigenModuli_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (i : Fin n) :
    realEigenModuli (A ^ m) i = (realEigenModuli A i) ^ m := by
  have h : (A ^ m).map Complex.ofReal = (A.map Complex.ofReal) ^ m :=
    map_pow (RingHom.mapMatrix Complex.ofRealHom) A m
  rw [realEigenModuli_def, h, eigenModuli_pow, realEigenModuli_def]

/-- `Matrix.realEigenModuli` of `g⁻¹` equals the reversed reciprocals of `realEigenModuli g`. -/
theorem realEigenModuli_inv {n : ℕ} (g : GL (Fin n) ℝ) (i : Fin n) :
    realEigenModuli ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i =
      (realEigenModuli (g : Matrix (Fin n) (Fin n) ℝ) i.rev)⁻¹ := by
  have h : (((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal) =
      (((realToComplexGL g)⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← coe_realToComplexGL]; simp [realToComplexGL]
  rw [realEigenModuli_def, realEigenModuli_def, h, ← coe_realToComplexGL]
  exact eigenModuli_inv (realToComplexGL g) i

/-- Every eigenvalue modulus of an invertible real matrix is strictly positive. -/
theorem realEigenModuli_pos_of_mem_gl {n : ℕ} (g : GL (Fin n) ℝ) (i : Fin n) :
    0 < realEigenModuli (g : Matrix (Fin n) (Fin n) ℝ) i := by
  rw [realEigenModuli_def, ← coe_realToComplexGL]
  exact eigenModuli_pos_of_mem_gl (realToComplexGL g) i

/-- The maximum modulus among all eigenvalues (roots of `M.charpoly`) of a complex square matrix
`M`, or `0` when `ι` is empty. -/
def maxEigenModulus {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) : ℝ :=
  NNReal.toReal (M.charpoly.roots.toFinset.sup (fun z : ℂ ↦ ‖z‖₊))

/-- Definitional expansion of `Matrix.maxEigenModulus`. -/
lemma maxEigenModulus_def {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    maxEigenModulus M = NNReal.toReal (M.charpoly.roots.toFinset.sup (fun z : ℂ ↦ ‖z‖₊)) := by
  rfl

/-- `Matrix.maxEigenModulus` is always nonnegative. -/
theorem maxEigenModulus_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    0 ≤ maxEigenModulus M := by
  rw [maxEigenModulus_def]; exact NNReal.coe_nonneg _

/-- `Matrix.maxEigenModulus` is invariant under simultaneous row/column reindexing. -/
theorem maxEigenModulus_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (M : Matrix ι ι ℂ) :
    maxEigenModulus (reindex e e M) = maxEigenModulus M := by
  simp only [maxEigenModulus_def, charpoly_reindex]

/-- For `0 < n`, `Matrix.maxEigenModulus A` equals the leading sorted eigenvalue modulus
`Matrix.eigenModuli A ⟨0, hn⟩`. -/
theorem maxEigenModulus_eq_eigenModuli_zero {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    maxEigenModulus A = eigenModuli A ⟨0, hn⟩ := by
  refine le_antisymm ?_ ?_
  · rw [maxEigenModulus_def]
    have hle : A.charpoly.roots.toFinset.sup (fun z : ℂ ↦ ‖z‖₊) ≤
        ⟨eigenModuli A ⟨0, hn⟩, eigenModuli_nonneg A ⟨0, hn⟩⟩ := by
      refine Finset.sup_le fun z hz ↦ ?_
      rw [Multiset.mem_toFinset] at hz
      have hmem : ‖z‖ ∈ Finset.univ.val.map (eigenModuli A) := by
        rw [multiset_map_eigenModuli]; exact Multiset.mem_map_of_mem _ hz
      obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp hmem
      have h0j : (⟨0, hn⟩ : Fin n) ≤ j := Nat.zero_le j.val
      exact_mod_cast (hj ▸ eigenModuli_antitone A h0j)
    exact_mod_cast hle
  · have hmem : eigenModuli A ⟨0, hn⟩ ∈ A.charpoly.roots.map (fun z : ℂ ↦ ‖z‖) := by
      rw [← multiset_map_eigenModuli]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))
    obtain ⟨z, hz, hznorm⟩ := Multiset.mem_map.mp hmem
    rw [← hznorm, maxEigenModulus_def]
    exact_mod_cast Finset.le_sup (f := fun w : ℂ ↦ ‖w‖₊) (Multiset.mem_toFinset.mpr hz)

private lemma compoundMatrix_entry_eq_zero_of_isUpperTriangular {n k : ℕ}
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.IsUpperTriangular) {I J : PluckerIdx n k}
    (h : (∑ x ∈ J.1, (x : ℕ)) < ∑ x ∈ I.1, (x : ℕ) ∨
      ((∑ x ∈ J.1, (x : ℕ)) = ∑ x ∈ I.1, (x : ℕ) ∧ I ≠ J)) :
    compoundMatrix k T I J = 0 := by
  change (T.submatrix I.emb J.emb).det = 0
  rw [det_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  suffices hzero : ∏ r : Fin k, T (I.emb (σ r)) (J.emb r) = 0 by simp [hzero]
  by_contra hprod
  have hle : ∀ r : Fin k, (I.emb (σ r) : ℕ) ≤ (J.emb r : ℕ) := fun r ↦ by
    by_contra hlt; push Not at hlt
    exact hprod (Finset.prod_eq_zero (Finset.mem_univ r) (hT (Fin.lt_def.mpr hlt)))
  have hsumI : ∑ r : Fin k, (I.emb (σ r) : ℕ) = ∑ x ∈ I.1, (x : ℕ) := by
    rw [Equiv.sum_comp σ (fun r ↦ (I.emb r : ℕ)), ← image_pluckerEmb I,
      Finset.sum_image (fun _ _ _ _ heq ↦ I.emb.injective heq)]
  have hsumJ : ∑ r : Fin k, (J.emb r : ℕ) = ∑ x ∈ J.1, (x : ℕ) := by
    rw [← image_pluckerEmb J, Finset.sum_image (fun _ _ _ _ heq ↦ J.emb.injective heq)]
  have hsum_le : ∑ r : Fin k, (I.emb (σ r) : ℕ) ≤ ∑ r : Fin k, (J.emb r : ℕ) :=
    Finset.sum_le_sum fun r _ ↦ hle r
  rcases h with hlt | ⟨heq_sum, hIJ⟩
  · omega
  · have hall := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun r _ ↦ hle r)).mp (by omega)
    apply hIJ; apply Subtype.ext; rw [← image_pluckerEmb I, ← image_pluckerEmb J]
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨σ.symm q, by
        simpa [hq] using (Fin.ext (hall (σ.symm q) (Finset.mem_univ _))).symm⟩,
      fun ⟨r, hr⟩ ↦ ⟨σ r, (Fin.ext (hall r (Finset.mem_univ _))).trans hr⟩⟩

private lemma compoundMatrix_diag_of_isUpperTriangular {n k : ℕ}
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.IsUpperTriangular) (I : PluckerIdx n k) :
    compoundMatrix k T I I = ∏ x ∈ I.1, T x x := by
  change (T.submatrix I.emb I.emb).det = ∏ x ∈ I.1, T x x
  have hup : (T.submatrix I.emb I.emb).IsUpperTriangular :=
    fun _ _ hij ↦ hT (I.emb.strictMono hij)
  rw [det_of_isUpperTriangular hup, ← image_pluckerEmb I,
    Finset.prod_image (fun _ _ _ _ h ↦ I.emb.injective h)]
  rfl

/-- For an upper-triangular complex matrix `T`, the characteristic polynomial of
`compoundMatrix k T` factors as the product of `(X - C (∏ x ∈ I.1, T x x))` over all `k`-element
subsets `I`. -/
theorem charpoly_compoundMatrix_of_isUpperTriangular {n k : ℕ}
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.IsUpperTriangular) :
    (compoundMatrix k T).charpoly =
      ∏ I : PluckerIdx n k, (X - C (∏ x ∈ I.1, T x x)) := by
  let b : PluckerIdx n k → ℕ := fun I ↦ ∑ x ∈ I.1, (x : ℕ)
  have hBT : (compoundMatrix k T).BlockTriangular b := fun I J hIJ ↦
    compoundMatrix_entry_eq_zero_of_isUpperTriangular hT (Or.inl hIJ)
  rw [hBT.charpoly]
  have hblocks : ∀ a ∈ Finset.univ.image b,
      ((compoundMatrix k T).toSquareBlock b a).charpoly =
        ∏ I ∈ Finset.univ.filter (fun I : PluckerIdx n k ↦ b I = a),
          (X - C (∏ x ∈ I.1, T x x)) := fun a _ ↦ by
    have hdiag : (compoundMatrix k T).toSquareBlock b a =
        diagonal (fun u : {I : PluckerIdx n k // b I = a} ↦ ∏ x ∈ u.1.1, T x x) := by
      ext u v
      by_cases huv : u = v
      · subst huv; simp only [toSquareBlock_def, diagonal_apply_eq]
        exact compoundMatrix_diag_of_isUpperTriangular hT u.1
      · simp only [toSquareBlock_def, diagonal_apply_ne _ huv]
        exact compoundMatrix_entry_eq_zero_of_isUpperTriangular hT
          (Or.inr ⟨v.2.trans u.2.symm, fun h ↦ huv (Subtype.ext h)⟩)
    rw [hdiag, charpoly_diagonal]
    exact (Finset.prod_subtype (Finset.univ.filter (fun I : PluckerIdx n k ↦ b I = a))
      (fun I ↦ by simp) (fun I ↦ X - C (∏ x ∈ I.1, T x x))).symm
  rw [Finset.prod_congr rfl hblocks, ← Finset.prod_fiberwise_of_maps_to
    (fun I _ ↦ Finset.mem_image_of_mem b (Finset.mem_univ I))]

private lemma exists_perm_comp_eq_of_map_eq {n : ℕ} {f g : Fin n → ℝ}
    (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, f (σ i) = g i := by
  let σ₁ : Equiv.Perm (Fin n) := Tuple.sort f
  let σ₂ : Equiv.Perm (Fin n) := Tuple.sort g
  have hperm : List.Perm (List.ofFn (f ∘ σ₁)) (List.ofFn (g ∘ σ₂)) := by
    have hfg : List.Perm (List.ofFn f) (List.ofFn g) := by
      rw [← Multiset.coe_eq_coe, coe_ofFn_eq_map_univ, coe_ofFn_eq_map_univ, h]
    exact (σ₁.ofFn_comp_perm f).trans (hfg.trans (σ₂.ofFn_comp_perm g).symm)
  have hpw (u : Fin n → ℝ) : (List.ofFn (u ∘ Tuple.sort u)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j _ _ hij; simp only [List.getElem_ofFn]
    exact Tuple.monotone_sort u (Fin.mk_le_mk.mpr hij.le)
  have heq : List.ofFn (f ∘ σ₁) = List.ofFn (g ∘ σ₂) :=
    hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) (hpw f) (hpw g)
  refine ⟨σ₂.symm.trans σ₁, fun i ↦ ?_⟩
  have hget := congrArg (fun l : List ℝ ↦ l[(σ₂.symm i).val]?) heq
  simp only [List.getElem?_ofFn, (σ₂.symm i).isLt, ↓reduceDIte, Function.comp_apply,
    Option.some.injEq] at hget
  simpa [Equiv.trans_apply] using hget

/-- The maximum eigenvalue modulus of `compoundMatrix k A` equals the product of the top `k`
eigenvalue moduli of `A` (for every `k ≤ n`). -/
theorem maxEigenModulus_compoundMatrix {n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin n) (Fin n) ℂ) :
    maxEigenModulus (compoundMatrix k A) =
      ∏ j : Fin k, eigenModuli A (Fin.castLE hk j) := by
  obtain ⟨U, hU, hT⟩ := exists_mem_unitaryGroup_isUpperTriangular A
  set T : Matrix (Fin n) (Fin n) ℂ := star U * A * U
  have hUk : compoundMatrix k U ∈ unitaryGroup (PluckerIdx n k) ℂ :=
    pluckerCompoundMatrix_mem_unitaryGroup k hU
  have hcp : (compoundMatrix k A).charpoly =
      ∏ I : PluckerIdx n k, (X - C (∏ x ∈ I.1, T x x)) := by
    have hcompT : compoundMatrix k T =
        star (compoundMatrix k U) * compoundMatrix k A * compoundMatrix k U := by
      simp only [T, compoundMatrix_mul, star_eq_conjTranspose,
        pluckerCompoundMatrix_conjTranspose]
    have hconj : (compoundMatrix k T).charpoly = (compoundMatrix k A).charpoly := by
      rw [hcompT, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
        Unitary.mul_star_self_of_mem hUk, Matrix.one_mul]
    rw [← hconj, charpoly_compoundMatrix_of_isUpperTriangular hT]
  have hroots : (compoundMatrix k A).charpoly.roots =
      Finset.univ.val.map (fun I : PluckerIdx n k ↦ ∏ x ∈ I.1, T x x) := by
    rw [hcp]; exact roots_prod_X_sub_C_univ _
  obtain ⟨σ, hσ⟩ := exists_perm_comp_eq_of_map_eq (show
      Finset.univ.val.map (fun i : Fin n ↦ ‖T i i‖) = Finset.univ.val.map (eigenModuli A) by
    rw [multiset_map_eigenModuli,
      roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT, Multiset.map_map]
    rfl)
  refine le_antisymm ?_ ?_
  · rw [maxEigenModulus_def]
    exact_mod_cast (Finset.sup_le fun z hz ↦ by
      rw [Multiset.mem_toFinset, hroots] at hz
      obtain ⟨I, -, rfl⟩ := Multiset.mem_map.mp hz
      change ‖∏ x ∈ I.1, T x x‖ ≤ ∏ j : Fin k, eigenModuli A (Fin.castLE hk j)
      let I' : PluckerIdx n k := ⟨I.1.image σ.symm, by
        rw [Finset.card_image_of_injective _ σ.symm.injective, I.2]⟩
      have hprod_eq : ∏ x ∈ I.1, ‖T x x‖ = ∏ y ∈ I'.1, eigenModuli A y := by
        simp only [I']; rw [Finset.prod_image (fun _ _ _ _ h ↦ σ.symm.injective h)]
        exact Finset.prod_congr rfl fun x _ ↦ by rw [← hσ (σ.symm x), σ.apply_symm_apply]
      rw [norm_prod, hprod_eq]
      exact prod_plucker_le_top hk (eigenModuli_nonneg A) (eigenModuli_antitone A) I' :
      (compoundMatrix k A).charpoly.roots.toFinset.sup (fun z : ℂ ↦ ‖z‖₊) ≤
        ⟨∏ j : Fin k, eigenModuli A (Fin.castLE hk j),
          Finset.prod_nonneg fun j _ ↦ eigenModuli_nonneg A _⟩)
  · let I₀ : PluckerIdx n k := ⟨(topPluckerIdx hk).1.image σ, by
      rw [Finset.card_image_of_injective _ σ.injective, (topPluckerIdx hk).2]⟩
    have hmem : (∏ x ∈ I₀.1, T x x) ∈ (compoundMatrix k A).charpoly.roots.toFinset := by
      rw [Multiset.mem_toFinset, hroots]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ I₀)
    have hnorm : ‖∏ x ∈ I₀.1, T x x‖ = ∏ j : Fin k, eigenModuli A (Fin.castLE hk j) := by
      rw [norm_prod]; simp only [I₀]
      rw [Finset.prod_image (fun _ _ _ _ h ↦ σ.injective h),
        Finset.prod_congr rfl fun x _ ↦ hσ x, prod_topPluckerIdx hk]
    rw [← hnorm, maxEigenModulus_def]
    exact_mod_cast Finset.le_sup (f := fun z : ℂ ↦ ‖z‖₊) hmem

/-- Reindexing `compoundMatrix k A` onto `Fin (n.choose k)`, its leading sorted eigenvalue modulus
equals the product of the top `k` eigenvalue moduli of `A`. -/
theorem eigenModuli_compoundMatrix_zero {n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin n) (Fin n) ℂ)
    (e : PluckerIdx n k ≃ Fin (n.choose k)) :
    eigenModuli (reindex e e (compoundMatrix k A)) ⟨0, Nat.choose_pos hk⟩ =
      ∏ j : Fin k, eigenModuli A (Fin.castLE hk j) := by
  rw [← maxEigenModulus_eq_eigenModuli_zero (Nat.choose_pos hk), maxEigenModulus_reindex,
    maxEigenModulus_compoundMatrix hk A]

/-- The characteristic polynomial of the complexified scaled `2 × 2` rotation matrix factors with
roots `r * exp (θ * I)` and `r * exp (-θ * I)`. -/
theorem charpoly_map_scaled_rotation (r θ : ℝ) :
    ((r • Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]).map
        Complex.ofReal).charpoly =
      (X - C ((r : ℂ) * Complex.exp (θ * Complex.I))) *
        (X - C ((r : ℂ) * Complex.exp (-(θ * Complex.I)))) := by
  set M : Matrix (Fin 2) (Fin 2) ℂ :=
    (r • Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]).map Complex.ofReal
  rw [charpoly_fin_two]
  have htr : M.trace =
      (r : ℂ) * (Complex.exp (θ * Complex.I) + Complex.exp (-(θ * Complex.I))) := by
    have hcos : Complex.exp (θ * Complex.I) + Complex.exp (-(θ * Complex.I)) =
        2 * (Real.cos θ : ℂ) := by rw [Complex.ofReal_cos, Complex.cos, neg_mul]; ring
    rw [hcos]
    simp only [M, trace, diag, Fin.sum_univ_two, map_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Complex.ofReal_mul]
    ring
  have hdet : M.det = ((r : ℂ) * Complex.exp (θ * Complex.I)) *
      ((r : ℂ) * Complex.exp (-(θ * Complex.I))) := by
    have hexp : Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have htrig : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    rw [det_fin_two]
    simp only [M, map_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg]
    calc (r : ℂ) * (Real.cos θ : ℂ) * ((r : ℂ) * (Real.cos θ : ℂ)) -
          (r : ℂ) * -(Real.sin θ : ℂ) * ((r : ℂ) * (Real.sin θ : ℂ))
        = (r : ℂ) ^ 2 * ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) := by ring
      _ = (r : ℂ) ^ 2 * (Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I))) := by
          rw [htrig, hexp]
      _ = ((r : ℂ) * Complex.exp (θ * Complex.I)) *
          ((r : ℂ) * Complex.exp (-(θ * Complex.I))) := by ring
  rw [htr, hdet]; simp only [map_mul, map_add]; ring

/-- The multiset of eigenvalues of a scaled `2 × 2` real rotation matrix (mapped to `ℂ`) consists
of `r * exp (θ * I)` and `r * exp (-θ * I)`. -/
theorem roots_charpoly_map_scaled_rotation (r θ : ℝ) :
    ((r • Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]).map
        Complex.ofReal).charpoly.roots =
      {(r : ℂ) * Complex.exp (θ * Complex.I), (r : ℂ) * Complex.exp (-(θ * Complex.I))} := by
  rw [charpoly_map_scaled_rotation]
  have h : (X - C ((r : ℂ) * Complex.exp (θ * Complex.I))) *
      (X - C ((r : ℂ) * Complex.exp (-(θ * Complex.I)))) =
      (({(r : ℂ) * Complex.exp (θ * Complex.I),
        (r : ℂ) * Complex.exp (-(θ * Complex.I))} : Multiset ℂ).map fun a ↦ X - C a).prod := by
    simp [mul_comm]
  rw [h, roots_multiset_prod_X_sub_C]

/-- Both eigenvalue moduli of a scaled `2 × 2` real rotation matrix `r • R_θ` equal `|r|`. -/
theorem eigenModuli_blockDiag_rotation (r θ : ℝ) (i : Fin 2) :
    realEigenModuli (r • Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]) i =
      |r| := by
  suffices hfun : realEigenModuli
      (r • Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]) = fun _ ↦ |r| from
    congrFun hfun i
  rw [realEigenModuli_def]
  refine eigenModuli_eq_of_antitone_of_map_eq _ (fun _ ↦ |r|) antitone_const ?_
  rw [roots_charpoly_map_scaled_rotation]
  have hnorm1 : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = |r| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hnorm2 : ‖(r : ℂ) * Complex.exp (-(θ * Complex.I))‖ = |r| := by
    have hneg : -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hneg, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
  have huniv : (Finset.univ : Finset (Fin 2)).val = (0 : Fin 2) ::ₘ (1 : Fin 2) ::ₘ 0 := by decide
  rw [huniv]
  change Multiset.map (fun _ ↦ |r|) ((0 : Fin 2) ::ₘ (1 : Fin 2) ::ₘ 0) =
    Multiset.map (fun z : ℂ ↦ ‖z‖)
      (((r : ℂ) * Complex.exp (θ * Complex.I)) ::ₘ
        ((r : ℂ) * Complex.exp (-(θ * Complex.I))) ::ₘ 0)
  simp only [Multiset.map_cons, Multiset.map_zero, hnorm1, hnorm2]

/-! #### Proximality and Biproximality -/

/-- A matrix `g : GL (Fin n) ℂ` is `j`-proximal (`1 ≤ j < n`) if its `j`-th largest eigenvalue
modulus is strictly larger than its `(j + 1)`-st (in 0-indexed `eigenModuli`,
`eigenModuli g.1 ⟨j, hjn⟩ < eigenModuli g.1 ⟨j - 1, _⟩`). -/
def IsComplexProximal {n : ℕ} (j : ℕ) (g : GL (Fin n) ℂ) : Prop :=
  ∃ hj1 : 1 ≤ j, ∃ hjn : j < n,
    eigenModuli (g : Matrix (Fin n) (Fin n) ℂ) ⟨j, hjn⟩ <
      eigenModuli (g : Matrix (Fin n) (Fin n) ℂ) ⟨j - 1, by omega⟩

@[simp, grind =]
lemma isComplexProximal_iff {n : ℕ} (j : ℕ) (g : GL (Fin n) ℂ) :
    IsComplexProximal j g ↔
      ∃ hj1 : 1 ≤ j, ∃ hjn : j < n,
        eigenModuli (g : Matrix (Fin n) (Fin n) ℂ) ⟨j, hjn⟩ <
          eigenModuli (g : Matrix (Fin n) (Fin n) ℂ) ⟨j - 1, by omega⟩ := by rfl

/-- Complex `j`-proximality is invariant under conjugation in `GL (Fin n) ℂ`. -/
theorem isComplexProximal_conj {n : ℕ} (j : ℕ) (P g : GL (Fin n) ℂ) :
    IsComplexProximal j (P * g * P⁻¹) ↔ IsComplexProximal j g := by
  simp only [isComplexProximal_iff, Units.val_mul, eigenModuli_conj]

/-- A matrix `g : GL (Fin n) ℂ` is `j`-biproximal if both `g` and `g⁻¹` are `j`-proximal. -/
def IsComplexBiproximal {n : ℕ} (j : ℕ) (g : GL (Fin n) ℂ) : Prop :=
  IsComplexProximal j g ∧ IsComplexProximal j g⁻¹

@[simp, grind =]
lemma isComplexBiproximal_iff {n : ℕ} (j : ℕ) (g : GL (Fin n) ℂ) :
    IsComplexBiproximal j g ↔ IsComplexProximal j g ∧ IsComplexProximal j g⁻¹ := by rfl

/-- Complex `j`-biproximality is invariant under conjugation in `GL (Fin n) ℂ`. -/
theorem isComplexBiproximal_conj {n : ℕ} (j : ℕ) (P g : GL (Fin n) ℂ) :
    IsComplexBiproximal j (P * g * P⁻¹) ↔ IsComplexBiproximal j g := by
  have hinv : (P * g * P⁻¹)⁻¹ = P * g⁻¹ * P⁻¹ := by group
  rw [isComplexBiproximal_iff, isComplexBiproximal_iff, hinv,
    isComplexProximal_conj, isComplexProximal_conj]

/-- A real matrix `g : GL (Fin n) ℝ` is `j`-proximal (`1 ≤ j < n`) if its complexification has
strict spectral gap `realEigenModuli g.1 ⟨j, hjn⟩ < realEigenModuli g.1 ⟨j - 1, _⟩`. -/
def IsRealProximal {n : ℕ} (j : ℕ) (g : GL (Fin n) ℝ) : Prop :=
  ∃ hj1 : 1 ≤ j, ∃ hjn : j < n,
    realEigenModuli (g : Matrix (Fin n) (Fin n) ℝ) ⟨j, hjn⟩ <
      realEigenModuli (g : Matrix (Fin n) (Fin n) ℝ) ⟨j - 1, by omega⟩

@[simp, grind =]
lemma isRealProximal_iff {n : ℕ} (j : ℕ) (g : GL (Fin n) ℝ) :
    IsRealProximal j g ↔
      ∃ hj1 : 1 ≤ j, ∃ hjn : j < n,
        realEigenModuli (g : Matrix (Fin n) (Fin n) ℝ) ⟨j, hjn⟩ <
          realEigenModuli (g : Matrix (Fin n) (Fin n) ℝ) ⟨j - 1, by omega⟩ := by rfl

/-- `IsRealProximal j g` is equivalent to `IsComplexProximal j` of the complexified unit. -/
theorem isRealProximal_iff_isComplexProximal {n : ℕ} (j : ℕ) (g : GL (Fin n) ℝ) :
    IsRealProximal j g ↔
      IsComplexProximal j (Units.map (RingHom.mapMatrix Complex.ofRealHom).toMonoidHom g) := by
  rfl

/-- Real `j`-proximality is invariant under conjugation in `GL (Fin n) ℝ`. -/
theorem isRealProximal_conj {n : ℕ} (j : ℕ) (P g : GL (Fin n) ℝ) :
    IsRealProximal j (P * g * P⁻¹) ↔ IsRealProximal j g := by
  simp only [isRealProximal_iff, Units.val_mul, realEigenModuli_conj]

/-- A real matrix `g : GL (Fin n) ℝ` is `j`-biproximal if both `g` and `g⁻¹` are `j`-proximal. -/
def IsRealBiproximal {n : ℕ} (j : ℕ) (g : GL (Fin n) ℝ) : Prop :=
  IsRealProximal j g ∧ IsRealProximal j g⁻¹

@[simp, grind =]
lemma isRealBiproximal_iff {n : ℕ} (j : ℕ) (g : GL (Fin n) ℝ) :
    IsRealBiproximal j g ↔ IsRealProximal j g ∧ IsRealProximal j g⁻¹ := by rfl

/-- `IsRealBiproximal j g` is equivalent to `IsComplexBiproximal j` of the complexified unit. -/
theorem isRealBiproximal_iff_isComplexBiproximal {n : ℕ} (j : ℕ) (g : GL (Fin n) ℝ) :
    IsRealBiproximal j g ↔
      IsComplexBiproximal j (Units.map (RingHom.mapMatrix Complex.ofRealHom).toMonoidHom g) := by
  simp only [isRealBiproximal_iff, isComplexBiproximal_iff, isRealProximal_iff_isComplexProximal,
    map_inv]

/-- Real `j`-biproximality is invariant under conjugation in `GL (Fin n) ℝ`. -/
theorem isRealBiproximal_conj {n : ℕ} (j : ℕ) (P g : GL (Fin n) ℝ) :
    IsRealBiproximal j (P * g * P⁻¹) ↔ IsRealBiproximal j g := by
  have hinv : (P * g * P⁻¹)⁻¹ = P * g⁻¹ * P⁻¹ := by group
  rw [isRealBiproximal_iff, isRealBiproximal_iff, hinv, isRealProximal_conj, isRealProximal_conj]

end EigenModuli

/-! ### Section 4: Archimedean Benoist Limit Formula and Proximality Gap Criterion -/

section BenoistLimit

/-- Under `Matrix.Norms.L2Operator`, the Banach-algebra spectral radius of `M : Matrix ι ι ℂ`
equals `ENNReal.ofReal (Matrix.maxEigenModulus M)`. -/
theorem spectralRadius_eq_ofReal_maxEigenModulus {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    let _ := Matrix.instL2OpNormedRing (n := ι) (𝕜 := ℂ)
    let _ := Matrix.instL2OpNormedAlgebra (n := ι) (𝕜 := ℂ)
    spectralRadius ℂ M = ENNReal.ofReal (maxEigenModulus M) := by
  let _ := Matrix.instL2OpNormedRing (n := ι) (𝕜 := ℂ)
  let _ := Matrix.instL2OpNormedAlgebra (n := ι) (𝕜 := ℂ)
  rw [spectralRadius_eq_of_unital, maxEigenModulus_def, ENNReal.ofReal_coe_nnreal]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun z hz ↦ ENNReal.coe_le_coe.mpr (Finset.le_sup (f := fun w : ℂ ↦ ‖w‖₊)
      (Multiset.mem_toFinset.mpr ((mem_roots (charpoly_monic M).ne_zero).mpr
        (mem_spectrum_iff_isRoot_charpoly.mp hz))))
  · rw [ENNReal.coe_finset_sup]
    exact Finset.sup_le fun z hz ↦ le_iSup₂_of_le z (mem_spectrum_iff_isRoot_charpoly.mpr
      (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hz))) le_rfl

/-- **Gelfand's formula for complex matrices in the `ℓ²` operator norm**:
`‖toEuclideanCLM (M ^ m)‖ ^ (m : ℝ)⁻¹ → maxEigenModulus M` as `m → ∞`. -/
theorem tendsto_l2OpNorm_pow_root {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    Tendsto (fun m : ℕ ↦ ‖toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ m)‖ ^ ((m : ℝ)⁻¹))
      atTop (𝓝 (maxEigenModulus M)) := by
  open scoped Matrix.Norms.L2Operator in
  have : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.completeSpace ℂ (Matrix ι ι ℂ)
  have hrad : gelfandRadius M = maxEigenModulus M := by
    have h1 := spectrum.spectralRadius_eq_gelfandRadius M
    rw [spectralRadius_eq_ofReal_maxEigenModulus M] at h1
    exact ((ENNReal.ofReal_eq_ofReal_iff (maxEigenModulus_nonneg M) (gelfandRadius_nonneg M)).mp
      h1).symm
  simpa only [l2_opNorm_toEuclideanCLM, hrad] using tendsto_gelfandRadius M

/-- **Archimedean Benoist limit formula over `ℂ`**: for `g : GL (Fin n) ℂ` and `i : Fin n`,
the `m`-th root of the `i`-th singular value of `g ^ m` converges to the `i`-th eigenvalue
modulus of `g`. -/
theorem tendsto_singularValues_pow_root {n : ℕ} (g : GL (Fin n) ℂ) (i : Fin n) :
    Tendsto
      (fun m : ℕ ↦
        ((toEuclideanLin ((g : Matrix (Fin n) (Fin n) ℂ) ^ m)).singularValues i) ^ ((m : ℝ)⁻¹))
      atTop (𝓝 (eigenModuli (g : Matrix (Fin n) (Fin n) ℂ) i)) := by
  have hprod : ∀ (k : ℕ) (hk : k ≤ n),
      Tendsto
        (fun m : ℕ ↦
          (∏ j : Fin k, (toEuclideanLin ((g : Matrix (Fin n) (Fin n) ℂ) ^ m)).singularValues
            (Fin.castLE hk j)) ^ ((m : ℝ)⁻¹))
        atTop (𝓝 (∏ j : Fin k, eigenModuli (g : Matrix (Fin n) (Fin n) ℂ) (Fin.castLE hk j))) := by
    intro k hk
    have h := tendsto_l2OpNorm_pow_root (compoundMatrix k (g : Matrix (Fin n) (Fin n) ℂ))
    rw [maxEigenModulus_compoundMatrix hk] at h
    exact h.congr fun m ↦ by rw [← compoundMatrix_pow, l2OpNorm_compoundMatrix hk]
  have hk0 : (i : ℕ) ≤ n := i.isLt.le
  have hk1 : (i : ℕ) + 1 ≤ n := i.isLt
  have hden_ne : (∏ j : Fin (i : ℕ),
      eigenModuli (g : Matrix (Fin n) (Fin n) ℂ) (Fin.castLE hk0 j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ (eigenModuli_pos_of_mem_gl g _).ne'
  have hdiv := (hprod ((i : ℕ) + 1) hk1).div (hprod (i : ℕ) hk0) hden_ne
  have hlim : (∏ j : Fin ((i : ℕ) + 1),
        eigenModuli (g : Matrix (Fin n) (Fin n) ℂ) (Fin.castLE hk1 j)) /
      (∏ j : Fin (i : ℕ),
        eigenModuli (g : Matrix (Fin n) (Fin n) ℂ) (Fin.castLE hk0 j)) =
      eigenModuli (g : Matrix (Fin n) (Fin n) ℂ) i := by
    rw [Fin.prod_univ_castSucc]
    exact mul_div_cancel_left₀ _ hden_ne
  rw [hlim] at hdiv
  refine hdiv.congr fun m ↦ ?_
  dsimp only [Pi.div_apply]
  have hpos_m : ∀ j : Fin n,
      0 < (toEuclideanLin ((g : Matrix (Fin n) (Fin n) ℂ) ^ m)).singularValues j := fun j ↦ by
    simpa only [Units.val_pow_eq_pow_val] using singularValues_pos_of_mem_gl (g ^ m) j
  have hcast : ∀ j : Fin (i : ℕ),
      ((Fin.castLE hk1 j.castSucc : Fin n) : ℕ) = (Fin.castLE hk0 j : Fin n) := fun _ ↦ rfl
  have hlast : ((Fin.castLE hk1 (Fin.last (i : ℕ)) : Fin n) : ℕ) = i := rfl
  rw [Fin.prod_univ_castSucc]
  simp_rw [hcast, hlast]
  rw [Real.mul_rpow (Finset.prod_nonneg fun j _ ↦ (hpos_m _).le) (hpos_m i).le]
  exact mul_div_cancel_left₀ _
    (Real.rpow_pos_of_pos (Finset.prod_pos fun j _ ↦ hpos_m _) _).ne'

/-- **Archimedean Benoist limit formula over `ℝ`**: for `g : GL (Fin n) ℝ` and `i : Fin n`,
the `m`-th root of the `i`-th singular value of `g ^ m` converges to `realEigenModuli g.1 i`. -/
theorem tendsto_singularValues_pow_root_real {n : ℕ} (g : GL (Fin n) ℝ) (i : Fin n) :
    Tendsto
      (fun m : ℕ ↦
        ((toEuclideanLin ((g : Matrix (Fin n) (Fin n) ℝ) ^ m)).singularValues i) ^ ((m : ℝ)⁻¹))
      atTop (𝓝 (realEigenModuli (g : Matrix (Fin n) (Fin n) ℝ) i)) := by
  have h := tendsto_singularValues_pow_root (realToComplexGL g) i
  rw [coe_realToComplexGL, ← realEigenModuli_def] at h
  refine h.congr fun m ↦ ?_
  have hpow : ((g : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal) ^ m =
      ((g : Matrix (Fin n) (Fin n) ℝ) ^ m).map Complex.ofReal :=
    (map_pow (RingHom.mapMatrix Complex.ofRealHom) _ m).symm
  rw [hpow, singularValues_map_real_complex]

private lemma tendsto_const_mul_exp_pow_inv {c α : ℝ} (hc : 0 < c) :
    Tendsto (fun m : ℕ ↦ (c * Real.exp (α * (m : ℝ))) ^ ((m : ℝ)⁻¹))
      atTop (𝓝 (Real.exp α)) := by
  have hc_lim : Tendsto (fun m : ℕ ↦ c ^ ((m : ℝ)⁻¹)) atTop (𝓝 1) :=
    ((Real.continuous_const_rpow hc.ne').tendsto' 0 1 (Real.rpow_zero _)).comp
      tendsto_inv_atTop_nhds_zero_nat
  have hmul : Tendsto (fun m : ℕ ↦ c ^ ((m : ℝ)⁻¹) * Real.exp α) atTop (𝓝 (Real.exp α)) := by
    simpa only [one_mul] using hc_lim.mul_const (Real.exp α)
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [Real.mul_rpow hc.le (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), mul_one]

/-- Quantitative spectral-gap lower bound from an exponential singular-value gap along powers of
`g : GL (Fin n) ℂ`. -/
theorem exp_le_div_eigenModuli_of_exp_singularValue_gap {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n)
    (g : GL (Fin n) ℂ) {c α : ℝ} (hc : 0 < c)
    (hgap : ∀ᶠ m : ℕ in atTop,
      c * Real.exp (α * (m : ℝ)) ≤
        (toEuclideanLin ((g : Matrix (Fin n) (Fin n) ℂ) ^ m)).singularValues (j - 1) /
          (toEuclideanLin ((g : Matrix (Fin n) (Fin n) ℂ) ^ m)).singularValues j) :
    Real.exp α ≤
      eigenModuli (g : Matrix (Fin n) (Fin n) ℂ) ⟨j - 1, by omega⟩ /
        eigenModuli (g : Matrix (Fin n) (Fin n) ℂ) ⟨j, hjn⟩ := by
  have hdiv := (tendsto_singularValues_pow_root g ⟨j - 1, by omega⟩).div
    (tendsto_singularValues_pow_root g ⟨j, hjn⟩) (eigenModuli_pos_of_mem_gl g ⟨j, hjn⟩).ne'
  refine le_of_tendsto_of_tendsto (tendsto_const_mul_exp_pow_inv hc) hdiv ?_
  filter_upwards [hgap] with m hm
  set A : Matrix (Fin n) (Fin n) ℂ := (g : Matrix (Fin n) (Fin n) ℂ) ^ m
  calc (c * Real.exp (α * (m : ℝ))) ^ ((m : ℝ)⁻¹)
      ≤ ((toEuclideanLin A).singularValues (j - 1) /
          (toEuclideanLin A).singularValues j) ^ ((m : ℝ)⁻¹) :=
        Real.rpow_le_rpow (mul_nonneg hc.le (Real.exp_pos _).le) hm (by positivity)
    _ = ((toEuclideanLin A).singularValues (j - 1)) ^ ((m : ℝ)⁻¹) /
        ((toEuclideanLin A).singularValues j) ^ ((m : ℝ)⁻¹) :=
        Real.div_rpow ((toEuclideanLin A).singularValues_nonneg _)
          ((toEuclideanLin A).singularValues_nonneg _) _

/-- Exponential growth of `σ_{j-1}(g ^ m) / σ_j(g ^ m)` implies that `g : GL (Fin n) ℂ` is
`j`-proximal. -/
theorem isComplexProximal_of_exp_singularValue_gap {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n)
    (g : GL (Fin n) ℂ) {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hgap : ∀ᶠ m : ℕ in atTop,
      c * Real.exp (α * (m : ℝ)) ≤
        (toEuclideanLin ((g : Matrix (Fin n) (Fin n) ℂ) ^ m)).singularValues (j - 1) /
          (toEuclideanLin ((g : Matrix (Fin n) (Fin n) ℂ) ^ m)).singularValues j) :
    IsComplexProximal j g :=
  ⟨hj1, hjn, (one_lt_div (eigenModuli_pos_of_mem_gl g ⟨j, hjn⟩)).mp <|
    lt_of_lt_of_le (Real.one_lt_exp_iff.mpr hα)
      (exp_le_div_eigenModuli_of_exp_singularValue_gap hj1 hjn g hc hgap)⟩

/-- Exponential growth of `σ_{j-1}(g ^ m) / σ_j(g ^ m)` implies that `g : GL (Fin n) ℝ` is
`j`-proximal. -/
theorem isRealProximal_of_exp_singularValue_gap {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n)
    (g : GL (Fin n) ℝ) {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hgap : ∀ᶠ m : ℕ in atTop,
      c * Real.exp (α * (m : ℝ)) ≤
        (toEuclideanLin ((g : Matrix (Fin n) (Fin n) ℝ) ^ m)).singularValues (j - 1) /
          (toEuclideanLin ((g : Matrix (Fin n) (Fin n) ℝ) ^ m)).singularValues j) :
    IsRealProximal j g := by
  rw [isRealProximal_iff_isComplexProximal]
  refine isComplexProximal_of_exp_singularValue_gap hj1 hjn (realToComplexGL g) hc hα ?_
  filter_upwards [hgap] with m hm
  have hpow : (realToComplexGL g : Matrix (Fin n) (Fin n) ℂ) ^ m =
      ((g : Matrix (Fin n) (Fin n) ℝ) ^ m).map Complex.ofReal :=
    (map_pow (RingHom.mapMatrix Complex.ofRealHom) _ m).symm
  simpa only [hpow, singularValues_map_real_complex] using hm

end BenoistLimit

/-! ### Section 5: Concrete Witnesses on `GL (Fin 2) ℝ` and `GL (Fin 2) ℂ` -/

section Witnesses

private def diagTwoRealGL : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero (diagonal ![(2 : ℝ), 1]) (by simp)

private def rotQuarterTurnRealGL : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero
    ((1 : ℝ) • Matrix.of ![![Real.cos (Real.pi / 2), -Real.sin (Real.pi / 2)],
      ![Real.sin (Real.pi / 2), Real.cos (Real.pi / 2)]])
    (by simp [det_fin_two])

private lemma realEigenModuli_diagTwoRealGL :
    realEigenModuli (diagTwoRealGL : Matrix (Fin 2) (Fin 2) ℝ) = ![2, 1] := by
  have hmap : (diagTwoRealGL : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal =
      diagonal ![(2 : ℂ), 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagTwoRealGL]
  rw [realEigenModuli_def, hmap, eigenModuli_diagonal (by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all)]
  ext i; fin_cases i <;> simp

/-- Concrete positive witness on `GL (Fin 2) ℝ`: `diag(2, 1)` is `1`-proximal and
`1`-biproximal. -/
theorem exists_isRealBiproximal_fin_two :
    ∃ g : GL (Fin 2) ℝ, IsRealProximal 1 g ∧ IsRealBiproximal 1 g := by
  have hp : IsRealProximal 1 diagTwoRealGL :=
    ⟨le_rfl, by omega, by simp [realEigenModuli_diagTwoRealGL]⟩
  have hpinv : IsRealProximal 1 diagTwoRealGL⁻¹ :=
    ⟨le_rfl, by omega, by
      rw [realEigenModuli_inv, realEigenModuli_inv]
      norm_num [realEigenModuli_diagTwoRealGL, Fin.rev]⟩
  exact ⟨diagTwoRealGL, hp, hp, hpinv⟩

/-- Concrete negative witness on `GL (Fin 2) ℝ`: the quarter-turn rotation is neither `1`-proximal
nor `1`-biproximal. -/
theorem exists_not_isRealProximal_fin_two :
    ∃ g : GL (Fin 2) ℝ, ¬ IsRealProximal 1 g ∧ ¬ IsRealBiproximal 1 g := by
  have hnp : ¬ IsRealProximal 1 rotQuarterTurnRealGL := by
    rintro ⟨_, _, hlt⟩
    have h0 := eigenModuli_blockDiag_rotation 1 (Real.pi / 2) 0
    have h1 := eigenModuli_blockDiag_rotation 1 (Real.pi / 2) 1
    change realEigenModuli
      ((1 : ℝ) • Matrix.of ![![Real.cos (Real.pi / 2), -Real.sin (Real.pi / 2)],
        ![Real.sin (Real.pi / 2), Real.cos (Real.pi / 2)]]) 1 <
      realEigenModuli
      ((1 : ℝ) • Matrix.of ![![Real.cos (Real.pi / 2), -Real.sin (Real.pi / 2)],
        ![Real.sin (Real.pi / 2), Real.cos (Real.pi / 2)]]) 0 at hlt
    rw [h0, h1] at hlt
    exact lt_irrefl _ hlt
  exact ⟨rotQuarterTurnRealGL, hnp, fun hbi ↦ hnp hbi.1⟩

/-- Concrete positive and negative witnesses on `GL (Fin 2) ℂ` for complex `1`-proximality and
`1`-biproximality. -/
theorem exists_isComplexBiproximal_and_not_fin_two :
    (∃ g : GL (Fin 2) ℂ, IsComplexProximal 1 g ∧ IsComplexBiproximal 1 g) ∧
      (∃ g : GL (Fin 2) ℂ, ¬ IsComplexProximal 1 g ∧ ¬ IsComplexBiproximal 1 g) := by
  constructor
  · obtain ⟨g, hp, hbi⟩ := exists_isRealBiproximal_fin_two
    exact ⟨realToComplexGL g,
      (isRealProximal_iff_isComplexProximal 1 g).mp hp,
      (isRealBiproximal_iff_isComplexBiproximal 1 g).mp hbi⟩
  · obtain ⟨g, hnp, hnbi⟩ := exists_not_isRealProximal_fin_two
    exact ⟨realToComplexGL g,
      mt (isRealProximal_iff_isComplexProximal 1 g).mpr hnp,
      mt (isRealBiproximal_iff_isComplexBiproximal 1 g).mpr hnbi⟩

end Witnesses

end Matrix
