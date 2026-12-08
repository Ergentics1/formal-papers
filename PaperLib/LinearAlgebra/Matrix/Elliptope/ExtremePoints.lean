module

public import PaperLib.LinearAlgebra.Matrix.Elliptope.Basic
public import PaperLib.Optimization.Conic.SymmetricKronecker

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Extreme Points of the Elliptope and the Grone–Pierce–Watkins–Ycart Theorem

This module develops the extreme-point geometry and rank theory of the real `d`-dimensional
elliptope `Matrix.elliptope d` on top of `PaperLib.LinearAlgebra.Matrix.Elliptope.Basic`:

1. **Rank positivity and upper-triangular symmetric coordinates**:
   `Matrix.rank_pos_of_mem_elliptope` shows `1 ≤ R.rank` for `R ∈ elliptope d` with `1 ≤ d`.
   Using `Matrix.UpperTriIdx k` and `Matrix.card_upperTriIdx` (from
   `PaperLib.Optimization.Conic.SymmetricKronecker`), we build `Matrix.symmFromUpperTri`,
   `Matrix.upperTriFromMatrix`, and `Matrix.diagQuadLin`.
2. **Grone–Pierce–Watkins / Ycart perturbation criterion**:
   `Matrix.mem_elliptopeExtremePoints_iff_diag_mul_transpose_eq_zero` characterizes extreme points
   via symmetric perturbations `D` with `(A * D * Aᵀ) i i = 0`, while
   `Matrix.exists_mem_elliptope_rank_lt_openSegment_of_notMem_elliptopeExtremePoints` decomposes
   any non-extreme point onto an open segment of strictly lower-rank correlation matrices.
3. **Extreme-point rank characterization**:
   `Matrix.rank_mul_rank_add_one_div_two_le_of_mem_elliptopeExtremePoints` proves
   `R.rank * (R.rank + 1) / 2 ≤ d`, and `Matrix.exists_mem_elliptopeExtremePoints_rank_eq_of_le`
   constructs a rank-`k` extreme point for `1 ≤ k`, yielding the full iff
   `Matrix.exists_mem_elliptopeExtremePoints_rank_eq_iff`.
4. **Maximum extreme rank**: `Matrix.maxExtremeRank d` with specification, maximality, and bounds
   for `d ≤ 9`, `10 ≤ d`, and `d = 3, 9, 10, 12`.
5. **Finite-dimensional Minkowski and Carathéodory on the elliptope**:
   `Matrix.convexHull_elliptopeExtremePoints`,
   `Matrix.eq_elliptope_iff_elliptopeExtremePoints_subset`, and
   `Matrix.exists_finset_elliptopeExtremePoints_card_le_convexHull`.
6. **Nontrivial witnesses**: `Matrix.allOnes_mem_elliptopeExtremePoints_two` (contrasting with
   `one_notMem_elliptopeExtremePoints_two`) and evaluations of `maxExtremeRank`.

## Main declarations

* `Matrix.rank_pos_of_mem_elliptope`: `1 ≤ R.rank` for `1 ≤ d` and `R ∈ elliptope d`.
* `Matrix.symmFromUpperTri`, `Matrix.upperTriFromMatrix`, `Matrix.isSymm_symmFromUpperTri`,
  `Matrix.symmFromUpperTri_upperTriFromMatrix`, `Matrix.symmFromUpperTri_injective`,
  `Matrix.diagQuadLin`: upper-triangular symmetric coordinate linear maps and diagonal quadratic
  form map.
* `Matrix.mem_elliptopeExtremePoints_iff_diag_mul_transpose_eq_zero`,
  `Matrix.exists_mem_elliptope_rank_lt_openSegment_of_notMem_elliptopeExtremePoints`:
  Grone–Pierce–Watkins / Ycart perturbation criterion and rank-reducing open-segment decomposition.
* `Matrix.rank_mul_rank_add_one_div_two_le_of_mem_elliptopeExtremePoints`,
  `Matrix.exists_mem_elliptopeExtremePoints_rank_eq_of_le`,
  `Matrix.exists_mem_elliptopeExtremePoints_rank_eq_iff`: extreme-point rank characterization.
* `Matrix.maxExtremeRank`, `Matrix.maxExtremeRank_def`, `Matrix.maxExtremeRank_spec`,
  `Matrix.le_maxExtremeRank_of_le`, `Matrix.rank_le_maxExtremeRank_of_mem_elliptopeExtremePoints`,
  `Matrix.one_le_maxExtremeRank`, `Matrix.maxExtremeRank_le_three_of_le_nine`,
  `Matrix.four_le_maxExtremeRank_of_ten_le`, `Matrix.maxExtremeRank_twelve`: maximum extreme rank.
* `Matrix.convexHull_elliptopeExtremePoints`,
  `Matrix.eq_elliptope_iff_elliptopeExtremePoints_subset`,
  `Matrix.exists_finset_elliptopeExtremePoints_card_le_convexHull`: Minkowski, extreme-point
  reduction, and Carathéodory theorems on `elliptope d`.
* `Matrix.allOnes_mem_elliptopeExtremePoints_two`, `Matrix.maxExtremeRank_three`,
  `Matrix.maxExtremeRank_nine`, `Matrix.maxExtremeRank_ten`: witnesses and evaluations.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Rank positivity and upper-triangular symmetric coordinates -/

section UpperTriangularCoordinates

/-- Any correlation matrix in `elliptope d` for `1 ≤ d` has rank at least `1`. -/
theorem rank_pos_of_mem_elliptope {d : ℕ} (hd : 1 ≤ d) {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ elliptope d) : 1 ≤ R.rank := by
  by_contra hlt
  obtain ⟨A, _, hdec⟩ := exists_isRankDecomposition_of_mem_elliptope hR (by omega : R.rank = 0)
  have hzero : R = 0 := by
    rw [hdec.eq_mul_transpose]
    ext i j
    simp [Matrix.mul_apply]
  have hdiag := diag_eq_one_of_mem_elliptope hR ⟨0, hd⟩
  simp [hzero] at hdiag

/-- Construct a real symmetric `k × k` matrix from its upper-triangular entries. -/
def symmFromUpperTri (k : ℕ) : (UpperTriIdx k → ℝ) →ₗ[ℝ] Matrix (Fin k) (Fin k) ℝ where
  toFun v := of fun r s ↦ if h : r ≤ s then v ⟨(r, s), h⟩ else v ⟨(s, r), le_of_not_ge h⟩
  map_add' _ _ := by ext r s; by_cases h : r ≤ s <;> simp [h]
  map_smul' _ _ := by ext r s; by_cases h : r ≤ s <;> simp [h]

/-- Definitional equation for `Matrix.symmFromUpperTri`. -/
theorem symmFromUpperTri_def (k : ℕ) (v : UpperTriIdx k → ℝ) :
    symmFromUpperTri k v =
      of fun r s ↦ if h : r ≤ s then v ⟨(r, s), h⟩ else v ⟨(s, r), le_of_not_ge h⟩ :=
  rfl

@[simp, grind =]
theorem symmFromUpperTri_apply_of_le {k : ℕ} (v : UpperTriIdx k → ℝ) {r s : Fin k} (h : r ≤ s) :
    symmFromUpperTri k v r s = v ⟨(r, s), h⟩ := by
  simp [symmFromUpperTri, h]

@[simp, grind =]
theorem symmFromUpperTri_apply_of_gt {k : ℕ} (v : UpperTriIdx k → ℝ) {r s : Fin k} (h : s < r) :
    symmFromUpperTri k v r s = v ⟨(s, r), h.le⟩ := by
  simp [symmFromUpperTri, not_le.mpr h]

/-- Every matrix constructed by `symmFromUpperTri` is symmetric. -/
theorem isSymm_symmFromUpperTri {k : ℕ} (v : UpperTriIdx k → ℝ) :
    (symmFromUpperTri k v).IsSymm := by
  ext r s
  rw [transpose_apply]
  rcases lt_trichotomy r s with hlt | rfl | hgt
  · rw [symmFromUpperTri_apply_of_gt v hlt, symmFromUpperTri_apply_of_le v hlt.le]
  · rfl
  · rw [symmFromUpperTri_apply_of_le v hgt.le, symmFromUpperTri_apply_of_gt v hgt]

/-- Extract the upper-triangular entries of a real `k × k` matrix. -/
def upperTriFromMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℝ →ₗ[ℝ] (UpperTriIdx k → ℝ) where
  toFun M p := M p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional equation for `Matrix.upperTriFromMatrix`. -/
theorem upperTriFromMatrix_def (k : ℕ) (M : Matrix (Fin k) (Fin k) ℝ) (p : UpperTriIdx k) :
    upperTriFromMatrix k M p = M p.1.1 p.1.2 :=
  rfl

@[simp, grind =]
theorem upperTriFromMatrix_apply {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (p : UpperTriIdx k) :
    upperTriFromMatrix k M p = M p.1.1 p.1.2 :=
  rfl

@[simp, grind =]
theorem upperTriFromMatrix_symmFromUpperTri {k : ℕ} (v : UpperTriIdx k → ℝ) :
    upperTriFromMatrix k (symmFromUpperTri k v) = v := by
  ext ⟨⟨r, s⟩, h⟩
  simp [h]

/-- Every symmetric real matrix is reconstructed from its upper-triangular entries. -/
theorem symmFromUpperTri_upperTriFromMatrix {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsSymm) : symmFromUpperTri k (upperTriFromMatrix k M) = M := by
  ext r s
  rcases le_or_gt r s with hle | hgt
  · simp [hle]
  · rw [symmFromUpperTri_apply_of_gt _ hgt, upperTriFromMatrix_apply]
    exact hM.apply r s

/-- The linear map `symmFromUpperTri k` is injective. -/
theorem symmFromUpperTri_injective (k : ℕ) : Function.Injective (symmFromUpperTri k) :=
  Function.LeftInverse.injective (upperTriFromMatrix_symmFromUpperTri (k := k))

/-- Given `A : Matrix (Fin d) (Fin k) ℝ`, the linear map sending a `k × k` matrix `D` to the
diagonal vector `i ↦ (A * D * Aᵀ) i i`. -/
def diagQuadLin {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ →ₗ[ℝ] (Fin d → ℝ) where
  toFun D i := (A * D * Aᵀ) i i
  map_add' D₁ D₂ := by
    ext i
    simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c D := by
    ext i
    simp [Matrix.mul_smul, Matrix.smul_mul]

/-- Definitional equation for `Matrix.diagQuadLin`. -/
theorem diagQuadLin_def {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ)
    (D : Matrix (Fin k) (Fin k) ℝ) (i : Fin d) :
    diagQuadLin A D i = (A * D * Aᵀ) i i :=
  rfl

@[simp, grind =]
theorem diagQuadLin_apply {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ)
    (D : Matrix (Fin k) (Fin k) ℝ) (i : Fin d) :
    diagQuadLin A D i = (A * D * Aᵀ) i i :=
  rfl

end UpperTriangularCoordinates

/-! ### 2. Grone–Pierce–Watkins / Ycart perturbation criterion -/

section PerturbationCriterion

/-- If a positive semidefinite real matrix has all diagonal entries equal to `0`, then it is `0`. -/
private theorem eq_zero_of_posSemidef_of_diag_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (hdiag : ∀ i, M i i = 0) : M = 0 :=
  hM.trace_eq_zero_iff.mp (by simp [Matrix.trace, Matrix.diag, hdiag])

/-- For a full column-rank matrix `A` in a rank decomposition `R.IsRankDecomposition A`,
`A * D * Aᵀ = 0` holds if and only if `D = 0`. -/
private theorem mul_mul_transpose_eq_zero_iff_of_isRankDecomposition {d k : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ} {A : Matrix (Fin d) (Fin k) ℝ}
    (hdec : R.IsRankDecomposition A) {D : Matrix (Fin k) (Fin k) ℝ} :
    A * D * Aᵀ = 0 ↔ D = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  obtain ⟨r, hdet⟩ := exists_injective_submatrix_invertible_of_isRankDecomposition hdec
  let B : Matrix (Fin k) (Fin k) ℝ := A.submatrix r id
  have hsub : B * D * Bᵀ = 0 := by
    have h1 : B * D * Bᵀ = (A * D * Aᵀ).submatrix r r := by
      ext i j; simp only [B, Matrix.mul_apply, submatrix_apply, transpose_apply, id_eq,
        Finset.sum_mul]
    rw [h1, h]; ext i j; rfl
  have hBinv : B⁻¹ * B = 1 := nonsing_inv_mul B hdet
  have hBTinv : Bᵀ * (Bᵀ)⁻¹ = 1 := mul_nonsing_inv Bᵀ (by simpa [det_transpose] using hdet)
  calc D = (B⁻¹ * B) * D * (Bᵀ * (Bᵀ)⁻¹) := by rw [hBinv, hBTinv]; simp
    _ = B⁻¹ * (B * D * Bᵀ) * (Bᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hsub]; simp

/-- If `B` is symmetric with `0 ≤ B ≤ R` in the Loewner order (`B.PosSemidef` and
`(R - B).PosSemidef`) and `R.IsRankDecomposition A`, then `B` factors as `A * M * Aᵀ` for a
symmetric `k × k` matrix `M`. -/
private theorem exists_symm_factor_of_posSemidef_le {d k : ℕ}
    {R B : Matrix (Fin d) (Fin d) ℝ} {A : Matrix (Fin d) (Fin k) ℝ}
    (hdec : R.IsRankDecomposition A) (hB : B.PosSemidef) (hRB : (R - B).PosSemidef) :
    ∃ M : Matrix (Fin k) (Fin k) ℝ, M.IsSymm ∧ B = A * M * Aᵀ := by
  obtain ⟨r, hdet⟩ := exists_injective_submatrix_invertible_of_isRankDecomposition hdec
  let P : Matrix (Fin k) (Fin k) ℝ := A.submatrix r id
  have hPdet : IsUnit P.det := hdet
  have hPinv : P * P⁻¹ = 1 := mul_nonsing_inv P hPdet
  have hPinv_mul : P⁻¹ * P = 1 := nonsing_inv_mul P hPdet
  let L : Matrix (Fin d) (Fin k) ℝ := A * P⁻¹
  -- For every row `i`, let `v_i` express `A`'s `i`-th row as a linear combination of the `r`-rows.
  have hnull : ∀ x : Fin d → ℝ, Aᵀ *ᵥ x = 0 → B *ᵥ x = 0 := by
    intro x hx
    have hRx : R *ᵥ x = 0 := by
      rw [hdec.eq_mul_transpose, ← mulVec_mulVec, hx, mulVec_zero]
    exact hB.mulVec_eq_zero_of_posSemidef_sub hRB hRx
  -- Each vector `e_i - ∑_s L_{i,s} e_{r s}` lies in `ker (Aᵀ)`.
  have hAT_row : ∀ i : Fin d,
      Aᵀ *ᵥ (Pi.single i (1 : ℝ) - ∑ s : Fin k, L i s • Pi.single (r s) (1 : ℝ)) = 0 := by
    intro i
    ext t
    have hLP : L * P = A := by
      calc L * P = A * (P⁻¹ * P) := by simp [L, Matrix.mul_assoc]
        _ = A := by rw [hPinv_mul, Matrix.mul_one]
    have hLPit : (L * P) i t = A i t := congrFun₂ hLP i t
    simp only [mulVec_sub, mulVec_sum, mulVec_smul, mulVec_single_one, Pi.sub_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col_apply, transpose_apply, Pi.zero_apply]
    have hsum : ∑ s : Fin k, L i s * A (r s) t = A i t := by
      simpa [P, Matrix.mul_apply] using hLPit
    linarith
  have hB_eq_L : B = L * (B.submatrix r id) := by
    ext i j
    have hvec := hnull _ (hAT_row i)
    have hcomp := congrFun hvec j
    simp only [mulVec_sub, mulVec_sum, mulVec_smul, mulVec_single_one, Pi.sub_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col_apply, Pi.zero_apply] at hcomp
    have hBsymm : B.IsSymm := isHermitian_iff_isSymm.mp hB.isHermitian
    have hji : B j i = B i j := hBsymm.apply i j
    have hjs : ∀ s : Fin k, B j (r s) = B (r s) j := fun s ↦ hBsymm.apply (r s) j
    rw [Matrix.mul_apply]
    simp only [submatrix_apply, id_eq]
    simp_rw [hjs] at hcomp
    linarith
  let M : Matrix (Fin k) (Fin k) ℝ := P⁻¹ * B.submatrix r r * (P⁻¹)ᵀ
  have hBsub : B.submatrix r id = B.submatrix r r * Lᵀ := by
    have hBsymm : B.IsSymm := isHermitian_iff_isSymm.mp hB.isHermitian
    have hB_right : B = (B.submatrix id r) * Lᵀ := by
      calc B = Bᵀ := hBsymm.eq.symm
        _ = (L * B.submatrix r id)ᵀ := by rw [← hB_eq_L]
        _ = (B.submatrix r id)ᵀ * Lᵀ := by rw [transpose_mul]
        _ = (B.submatrix id r) * Lᵀ := by
          congr 1
          ext a b
          simpa [transpose_apply, submatrix_apply] using hBsymm.apply a (r b)
    ext s j
    have h1 := congrFun₂ hB_right (r s) j
    simpa [Matrix.mul_apply, submatrix_apply] using h1
  refine ⟨M, ?_, ?_⟩
  · have hBrr : (B.submatrix r r).IsSymm :=
      isHermitian_iff_isSymm.mp (hB.submatrix r).isHermitian
    simp only [IsSymm, M, transpose_mul, transpose_transpose, hBrr.eq, Matrix.mul_assoc]
  · calc B = L * B.submatrix r id := hB_eq_L
      _ = L * (B.submatrix r r * Lᵀ) := by rw [hBsub]
      _ = (A * P⁻¹) * B.submatrix r r * (A * P⁻¹)ᵀ := by simp [L, Matrix.mul_assoc]
      _ = A * M * Aᵀ := by simp [M, transpose_mul, Matrix.mul_assoc]

/-- For a symmetric `k × k` matrix `D` and scalars `c, t : ℝ`, if `c + t * λ_s ≥ 0` for all
eigenvalues `λ_s` of `D`, then `c • 1 + t • D` is positive semidefinite. -/
private theorem posSemidef_smul_one_add_smul_of_eigenvalues {k : ℕ} {D : Matrix (Fin k) (Fin k) ℝ}
    (hD : D.IsSymm) {c t : ℝ}
    (ht : ∀ s : Fin k, 0 ≤ c + t * (isHermitian_iff_isSymm.mpr hD).eigenvalues s) :
    (c • (1 : Matrix (Fin k) (Fin k) ℝ) + t • D).PosSemidef := by
  let hDh : D.IsHermitian := isHermitian_iff_isSymm.mpr hD
  let U := hDh.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ (Matrix (Fin k) (Fin k) ℝ) U
  have hspec : D = φ (diagonal hDh.eigenvalues) := by simpa [φ] using hDh.spectral_theorem
  have hone : (1 : Matrix (Fin k) (Fin k) ℝ) = φ (diagonal fun _ ↦ (1 : ℝ)) := by simp [φ]
  have hdiag : c • (1 : Matrix (Fin k) (Fin k) ℝ) + t • D =
      φ (diagonal fun s ↦ c + t * hDh.eigenvalues s) := by
    calc c • (1 : Matrix (Fin k) (Fin k) ℝ) + t • D
        = c • φ (diagonal fun _ ↦ (1 : ℝ)) + t • φ (diagonal hDh.eigenvalues) := by
            conv_lhs => rw [hone, hspec]
      _ = φ (c • (diagonal fun _ ↦ (1 : ℝ)) + t • diagonal hDh.eigenvalues) := by
            rw [← map_smul, ← map_smul, ← map_add]
      _ = φ (diagonal fun s ↦ c + t * hDh.eigenvalues s) := by
            congr 1; ext i j; by_cases hij : i = j <;> simp [diagonal, hij]
  rw [hdiag, Unitary.conjStarAlgAut_apply]
  have hpsd_diag : (diagonal fun s : Fin k ↦ c + t * hDh.eigenvalues s).PosSemidef :=
    posSemidef_diagonal_iff.mpr ht
  simpa [Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using
    hpsd_diag.mul_mul_conjTranspose_same (U : Matrix (Fin k) (Fin k) ℝ)

/-- If `D` is symmetric and `1 + t * λ_{s₀} = 0` for some eigenvalue `λ_{s₀}` of `D`, then
`(1 + t • D).rank < k`. -/
private theorem rank_one_add_smul_lt_of_eigenvalue_eq {k : ℕ} {D : Matrix (Fin k) (Fin k) ℝ}
    (hD : D.IsSymm) {t : ℝ} {s₀ : Fin k}
    (hzero : 1 + t * (isHermitian_iff_isSymm.mpr hD).eigenvalues s₀ = 0) :
    (1 + t • D).rank < k := by
  let hDh : D.IsHermitian := isHermitian_iff_isSymm.mpr hD
  let v : Fin k → ℝ := ⇑(hDh.eigenvectorBasis s₀)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hnorm := hDh.eigenvectorBasis.orthonormal.1 s₀
    have hzero_vec : hDh.eigenvectorBasis s₀ = 0 := by ext i; exact congrFun hv0 i
    rw [hzero_vec, norm_zero] at hnorm
    norm_num at hnorm
  have hmul : (1 + t • D) *ᵥ v = 0 := by
    rw [add_mulVec, one_mulVec, smul_mulVec, hDh.mulVec_eigenvectorBasis s₀]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination v i * hzero
  have hker_ne : LinearMap.ker (1 + t • D).mulVecLin ≠ ⊥ := fun hbot ↦ by
    have hmem : v ∈ LinearMap.ker (1 + t • D).mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]; exact hmul
    rw [hbot, Submodule.mem_bot] at hmem; exact hv_ne hmem
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (1 + t • D).mulVecLin) :=
    Nat.pos_of_ne_zero fun h0 ↦ hker_ne (Submodule.finrank_eq_zero.mp h0)
  have hrn := LinearMap.finrank_range_add_finrank_ker (1 + t • D).mulVecLin
  simp only [Module.finrank_pi, Fintype.card_fin] at hrn
  change (1 + t • D).rank + Module.finrank ℝ (LinearMap.ker (1 + t • D).mulVecLin) = k at hrn
  omega

/-- For a nonzero symmetric `D` with `(A * D * Aᵀ) i i = 0` for all `i`, where
`R.IsRankDecomposition A`, `D` must have both a strictly positive and a strictly negative
eigenvalue. -/
private theorem exists_eigenvalue_pos_and_neg_of_diag_mul_transpose_eq_zero {d k : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ} {A : Matrix (Fin d) (Fin k) ℝ}
    (hdec : R.IsRankDecomposition A) {D : Matrix (Fin k) (Fin k) ℝ}
    (hD : D.IsSymm) (hDne : D ≠ 0) (hdiag : ∀ i, (A * D * Aᵀ) i i = 0) :
    (∃ s : Fin k, 0 < (isHermitian_iff_isSymm.mpr hD).eigenvalues s) ∧
    (∃ s : Fin k, (isHermitian_iff_isSymm.mpr hD).eigenvalues s < 0) := by
  let hDh : D.IsHermitian := isHermitian_iff_isSymm.mpr hD
  constructor
  · by_contra hno
    push Not at hno
    have hnegD : (-D).PosSemidef := by
      have h := posSemidef_smul_one_add_smul_of_eigenvalues hD (c := 0) (t := -1) fun s ↦ by
        linarith [hno s]
      simpa using h
    have hADA : (A * (-D) * Aᵀ).PosSemidef := by
      simpa [Matrix.mul_assoc] using hnegD.mul_mul_conjTranspose_same A
    have hADA_zero : A * (-D) * Aᵀ = 0 := eq_zero_of_posSemidef_of_diag_eq_zero hADA fun i ↦ by
      simp [Matrix.mul_neg, Matrix.neg_mul, hdiag i]
    exact hDne (neg_eq_zero.mp ((mul_mul_transpose_eq_zero_iff_of_isRankDecomposition hdec).mp
      hADA_zero))
  · by_contra hno
    push Not at hno
    have hADA : (A * D * Aᵀ).PosSemidef := by
      simpa [Matrix.mul_assoc] using
        (hDh.posSemidef_iff_eigenvalues_nonneg.mpr hno).mul_mul_conjTranspose_same A
    exact hDne ((mul_mul_transpose_eq_zero_iff_of_isRankDecomposition hdec).mp
      (eq_zero_of_posSemidef_of_diag_eq_zero hADA hdiag))

/-- Given `R ∈ elliptope d` with rank decomposition `R.IsRankDecomposition A` and a nonzero
symmetric `D` with `(A * D * Aᵀ) i i = 0` for all `i`, there exist `R₁, R₂ ∈ elliptope d` with
strictly smaller rank such that `R ∈ openSegment ℝ R₁ R₂`. -/
private theorem exists_mem_elliptope_rank_lt_openSegment_of_diag_mul_transpose_eq_zero {d k : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ} {A : Matrix (Fin d) (Fin k) ℝ}
    (hR : R ∈ elliptope d) (hdec : R.IsRankDecomposition A)
    {D : Matrix (Fin k) (Fin k) ℝ} (hD : D.IsSymm) (hDne : D ≠ 0)
    (hdiag : ∀ i, (A * D * Aᵀ) i i = 0) :
    ∃ R₁ ∈ elliptope d, ∃ R₂ ∈ elliptope d,
      R₁.rank < R.rank ∧ R₂.rank < R.rank ∧ R ∈ openSegment ℝ R₁ R₂ := by
  let hDh : D.IsHermitian := isHermitian_iff_isSymm.mpr hD
  obtain ⟨⟨s_pos, hs_pos⟩, ⟨s_neg, hs_neg⟩⟩ :=
    exists_eigenvalue_pos_and_neg_of_diag_mul_transpose_eq_zero hdec hD hDne hdiag
  have hk_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨s_pos, Finset.mem_univ _⟩
  obtain ⟨s_max, _, hs_max⟩ := Finset.exists_max_image Finset.univ hDh.eigenvalues hk_ne
  obtain ⟨s_min, _, hs_min⟩ := Finset.exists_min_image Finset.univ hDh.eigenvalues hk_ne
  have hmax_pos : 0 < hDh.eigenvalues s_max :=
    lt_of_lt_of_le hs_pos (hs_max s_pos (Finset.mem_univ _))
  have hmin_neg : hDh.eigenvalues s_min < 0 :=
    lt_of_le_of_lt (hs_min s_neg (Finset.mem_univ _)) hs_neg
  let t₁ : ℝ := -(hDh.eigenvalues s_max)⁻¹
  let t₂ : ℝ := -(hDh.eigenvalues s_min)⁻¹
  have ht₁_neg : t₁ < 0 := neg_lt_zero.mpr (inv_pos.mpr hmax_pos)
  have ht₂_pos : 0 < t₂ := neg_pos.mpr (inv_lt_zero.mpr hmin_neg)
  have ht₁_nonneg : ∀ s : Fin k, 0 ≤ 1 + t₁ * hDh.eigenvalues s := fun s ↦ by
    have hmul : hDh.eigenvalues s * (hDh.eigenvalues s_max)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hmax_pos]; simpa using hs_max s (Finset.mem_univ _)
    dsimp only [t₁]; linarith
  have ht₂_nonneg : ∀ s : Fin k, 0 ≤ 1 + t₂ * hDh.eigenvalues s := fun s ↦ by
    have hpos : 0 < -hDh.eigenvalues s_min := neg_pos.mpr hmin_neg
    have hmul : (-hDh.eigenvalues s) * (-hDh.eigenvalues s_min)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hpos]; linarith [hs_min s (Finset.mem_univ _)]
    have heq : t₂ * hDh.eigenvalues s = -((-hDh.eigenvalues s) * (-hDh.eigenvalues s_min)⁻¹) := by
      dsimp only [t₂]; rw [inv_neg]; ring
    linarith
  have ht₁_zero : 1 + t₁ * hDh.eigenvalues s_max = 0 := by
    dsimp only [t₁]; rw [neg_mul, inv_mul_cancel₀ (ne_of_gt hmax_pos), add_neg_cancel]
  have ht₂_zero : 1 + t₂ * hDh.eigenvalues s_min = 0 := by
    dsimp only [t₂]; rw [neg_mul, inv_mul_cancel₀ (ne_of_lt hmin_neg), add_neg_cancel]
  have hmem : ∀ t : ℝ, (∀ s : Fin k, 0 ≤ 1 + t * hDh.eigenvalues s) →
      A * (1 + t • D) * Aᵀ ∈ elliptope d := fun t ht ↦ by
    refine ⟨?_, fun i ↦ ?_⟩
    · have hpsd := posSemidef_smul_one_add_smul_of_eigenvalues hD (c := 1) (t := t) ht
      rw [one_smul] at hpsd
      simpa [Matrix.mul_assoc] using hpsd.mul_mul_conjTranspose_same A
    · have hexp : A * (1 + t • D) * Aᵀ = R + t • (A * D * Aᵀ) := by
        rw [hdec.eq_mul_transpose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
          Matrix.mul_smul, Matrix.smul_mul]
      rw [hexp, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        diag_eq_one_of_mem_elliptope hR i, hdiag i, mul_zero, add_zero]
  have hrk_lt : ∀ t : ℝ, ∀ s₀ : Fin k, 1 + t * hDh.eigenvalues s₀ = 0 →
      (A * (1 + t • D) * Aᵀ).rank < R.rank := fun t s₀ h0 ↦ by
    rw [hdec.rank_left]
    exact ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)).trans_lt
      (rank_one_add_smul_lt_of_eigenvalue_eq hD h0)
  have hseg : R ∈ openSegment ℝ (A * (1 + t₁ • D) * Aᵀ) (A * (1 + t₂ • D) * Aᵀ) := by
    have hden : 0 < t₂ - t₁ := by linarith
    refine ⟨t₂ / (t₂ - t₁), (-t₁) / (t₂ - t₁),
      div_pos ht₂_pos hden, div_pos (neg_pos.mpr ht₁_neg) hden,
      by field_simp [ne_of_gt hden]; ring, ?_⟩
    have hexp : ∀ t : ℝ, A * (1 + t • D) * Aᵀ = R + t • (A * D * Aᵀ) := fun t ↦ by
      simp [hdec.eq_mul_transpose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hexp t₁, hexp t₂]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [ne_of_gt hden]
    ring
  exact ⟨_, hmem t₁ ht₁_nonneg, _, hmem t₂ ht₂_nonneg,
    hrk_lt t₁ s_max ht₁_zero, hrk_lt t₂ s_min ht₂_zero, hseg⟩

/-- **Grone–Pierce–Watkins / Ycart perturbation criterion**: a correlation matrix
`R ∈ elliptope d` with rank decomposition `R.IsRankDecomposition A` (`A : Matrix (Fin d) (Fin k) ℝ`)
is an extreme point of `elliptope d` if and only if the only symmetric `k × k` matrix `D` with
`(A * D * Aᵀ) i i = 0` for all `i` is `D = 0`. -/
theorem mem_elliptopeExtremePoints_iff_diag_mul_transpose_eq_zero {d k : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ} {A : Matrix (Fin d) (Fin k) ℝ}
    (hR : R ∈ elliptope d) (hdec : R.IsRankDecomposition A) :
    R ∈ elliptopeExtremePoints d ↔
      ∀ D : Matrix (Fin k) (Fin k) ℝ, D.IsSymm → (∀ i, (A * D * Aᵀ) i i = 0) → D = 0 := by
  constructor
  · intro hext D hD hdiag
    by_contra hDne
    obtain ⟨R₁, hR₁, R₂, hR₂, hrk₁, _, hseg⟩ :=
      exists_mem_elliptope_rank_lt_openSegment_of_diag_mul_transpose_eq_zero
        hR hdec hD hDne hdiag
    have hEq : R₁ = R := ((mem_extremePoints.mp hext).2 R₁ hR₁ R₂ hR₂ hseg).1
    rw [hEq] at hrk₁
    exact lt_irrefl _ hrk₁
  · intro hpert
    rw [mem_elliptopeExtremePoints_iff, mem_extremePoints]
    refine ⟨hR, fun R₁ hR₁ R₂ hR₂ hseg ↦ ?_⟩
    rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    have haR₁_psd : (a • R₁).PosSemidef := (posSemidef_of_mem_elliptope hR₁).smul ha.le
    have hR_sub_psd : (R - a • R₁).PosSemidef := by
      have heq : R - a • R₁ = b • R₂ := by
        rw [← hcomb]
        abel
      rw [heq]
      exact (posSemidef_of_mem_elliptope hR₂).smul hb.le
    obtain ⟨M, hMsymm, hM⟩ := exists_symm_factor_of_posSemidef_le hdec haR₁_psd hR_sub_psd
    let D : Matrix (Fin k) (Fin k) ℝ := a⁻¹ • M - 1
    have hDsymm : D.IsSymm := by
      simp [IsSymm, D, hMsymm.eq]
    have hADA : A * D * Aᵀ = R₁ - R := by
      have ha_ne : a ≠ 0 := ne_of_gt ha
      have hAM : A * (a⁻¹ • M) * Aᵀ = R₁ := by
        calc A * (a⁻¹ • M) * Aᵀ = a⁻¹ • (A * M * Aᵀ) := by
              simp [Matrix.mul_smul, Matrix.smul_mul]
          _ = a⁻¹ • (a • R₁) := by rw [← hM]
          _ = R₁ := by rw [smul_smul, inv_mul_cancel₀ ha_ne, one_smul]
      calc A * D * Aᵀ = A * (a⁻¹ • M) * Aᵀ - A * (1 : Matrix (Fin k) (Fin k) ℝ) * Aᵀ := by
            simp [D, Matrix.mul_sub, Matrix.sub_mul]
        _ = R₁ - R := by rw [hAM, Matrix.mul_one, ← hdec.eq_mul_transpose]
    have hdiag : ∀ i, (A * D * Aᵀ) i i = 0 := by
      intro i
      rw [hADA, Matrix.sub_apply, diag_eq_one_of_mem_elliptope hR₁ i,
        diag_eq_one_of_mem_elliptope hR i, sub_self]
    have hDzero : D = 0 := hpert D hDsymm hdiag
    have hR₁_eq : R₁ = R := by
      have : R₁ - R = 0 := by rw [← hADA, hDzero]; simp
      exact sub_eq_zero.mp this
    have hR₂_eq : R₂ = R := by
      rw [hR₁_eq] at hcomb
      have hb_ne : b ≠ 0 := ne_of_gt hb
      have h1 : b • R₂ = b • R := by
        have : a • R + b • R = R := by rw [← add_smul, hab, one_smul]
        calc b • R₂ = (a • R + b • R₂) - a • R := by abel
          _ = R - a • R := by rw [hcomb]
          _ = (a • R + b • R) - a • R := by rw [this]
          _ = b • R := by abel
      calc R₂ = b⁻¹ • (b • R₂) := by rw [smul_smul, inv_mul_cancel₀ hb_ne, one_smul]
        _ = b⁻¹ • (b • R) := by rw [h1]
        _ = R := by rw [smul_smul, inv_mul_cancel₀ hb_ne, one_smul]
    exact ⟨hR₁_eq, hR₂_eq⟩

/-- **Rank-reducing open-segment decomposition**: if `R ∈ elliptope d` is not an extreme point, then
`R` lies on the open line segment between two elements `R₁, R₂ ∈ elliptope d` of strictly smaller
rank. -/
theorem exists_mem_elliptope_rank_lt_openSegment_of_notMem_elliptopeExtremePoints {d : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ elliptope d)
    (hnot : R ∉ elliptopeExtremePoints d) :
    ∃ R₁ ∈ elliptope d, ∃ R₂ ∈ elliptope d,
      R₁.rank < R.rank ∧ R₂.rank < R.rank ∧ R ∈ openSegment ℝ R₁ R₂ := by
  obtain ⟨A, _, hdec⟩ := exists_isRankDecomposition_of_mem_elliptope hR rfl
  rw [mem_elliptopeExtremePoints_iff_diag_mul_transpose_eq_zero hR hdec] at hnot
  push Not at hnot
  obtain ⟨D, hDsymm, hdiag, hDne⟩ := hnot
  exact exists_mem_elliptope_rank_lt_openSegment_of_diag_mul_transpose_eq_zero
    hR hdec hDsymm hDne hdiag

end PerturbationCriterion

/-! ### 3. Ycart (1985) & Grone–Pierce–Watkins (1990) extreme-point rank characterization -/

section RankCharacterization

/-- **Necessary rank bound (Ycart 1985, Grone–Pierce–Watkins 1990)**: every extreme point `R` of
`elliptope d` satisfies `R.rank * (R.rank + 1) / 2 ≤ d`. -/
theorem rank_mul_rank_add_one_div_two_le_of_mem_elliptopeExtremePoints {d : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ elliptopeExtremePoints d) :
    R.rank * (R.rank + 1) / 2 ≤ d := by
  have hRmem : R ∈ elliptope d := elliptopeExtremePoints_subset d hR
  obtain ⟨A, _, hdec⟩ := exists_isRankDecomposition_of_mem_elliptope hRmem rfl
  let Φ : (UpperTriIdx R.rank → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    (diagQuadLin A).comp (symmFromUpperTri R.rank)
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hzero : ∀ i, (A * symmFromUpperTri R.rank v * Aᵀ) i i = 0 := fun i ↦ by
      simpa [Φ, LinearMap.mem_ker] using congrFun hv i
    have hsymm_zero : symmFromUpperTri R.rank v = 0 :=
      (mem_elliptopeExtremePoints_iff_diag_mul_transpose_eq_zero hRmem hdec).mp hR
        _ (isSymm_symmFromUpperTri v) hzero
    exact symmFromUpperTri_injective R.rank (by simpa using hsymm_zero)
  have hle : Module.finrank ℝ (UpperTriIdx R.rank → ℝ) ≤ Module.finrank ℝ (Fin d → ℝ) :=
    LinearMap.finrank_le_finrank_of_injective hΦ_inj
  simpa [card_upperTriIdx] using hle

/-- The unit vector in `ℝ^k` associated to an upper-triangular index `p = (r, s)`:
standard basis vector `e_r` when `r = s`, and `(e_r + e_s) / √2` when `r < s`. -/
private noncomputable def upperTriUnitRow {k : ℕ} (p : UpperTriIdx k) : Fin k → ℝ :=
  if p.1.1 = p.1.2 then
    Pi.single (M := fun _ : Fin k ↦ ℝ) p.1.1 1
  else
    (1 / Real.sqrt 2) •
      (Pi.single (M := fun _ : Fin k ↦ ℝ) p.1.1 1 + Pi.single (M := fun _ : Fin k ↦ ℝ) p.1.2 1)

private theorem sum_sq_upperTriUnitRow {k : ℕ} (p : UpperTriIdx k) :
    ∑ t : Fin k, (upperTriUnitRow p t) ^ 2 = 1 := by
  by_cases heq : p.1.1 = p.1.2
  · simp [upperTriUnitRow, heq, Pi.single_apply]
  · let e₁ : Fin k → ℝ := Pi.single (M := fun _ : Fin k ↦ ℝ) p.1.1 1
    let e₂ : Fin k → ℝ := Pi.single (M := fun _ : Fin k ↦ ℝ) p.1.2 1
    simp only [upperTriUnitRow, heq, ↓reduceIte, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    change ∑ t : Fin k, (1 / Real.sqrt 2 * (e₁ t + e₂ t)) ^ 2 = 1
    have hsum : ∑ t : Fin k, (1 / Real.sqrt 2 * (e₁ t + e₂ t)) ^ 2 =
        (1 / 2 : ℝ) * ∑ t : Fin k, (e₁ t + e₂ t) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [mul_pow, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    have hexp : ∑ t : Fin k, (e₁ t + e₂ t) ^ 2 = 2 := by
      have hterm : ∀ t : Fin k, (e₁ t + e₂ t) ^ 2 = (e₁ t) ^ 2 + (e₂ t) ^ 2 := fun t ↦ by
        by_cases h1 : t = p.1.1
        · subst h1; simp [e₁, e₂, heq]
        · simp [e₁, e₂, Pi.single_apply, h1]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      simp [e₁, e₂, Pi.single_apply]
      norm_num
    rw [hsum, hexp]
    norm_num

private theorem quadForm_upperTriUnitRow_diag {k : ℕ} (D : Matrix (Fin k) (Fin k) ℝ)
    (r : Fin k) :
    (∑ a : Fin k, ∑ b : Fin k,
      upperTriUnitRow ⟨(r, r), le_rfl⟩ a * D a b * upperTriUnitRow ⟨(r, r), le_rfl⟩ b) =
      D r r := by
  simp [upperTriUnitRow, Pi.single_apply]

private theorem quadForm_upperTriUnitRow_offDiag {k : ℕ} {D : Matrix (Fin k) (Fin k) ℝ}
    (hD : D.IsSymm) {r s : Fin k} (hrs : r < s) :
    (∑ a : Fin k, ∑ b : Fin k,
      upperTriUnitRow ⟨(r, s), hrs.le⟩ a * D a b * upperTriUnitRow ⟨(r, s), hrs.le⟩ b) =
      (D r r + 2 * D r s + D s s) / 2 := by
  have hne : r ≠ s := ne_of_lt hrs
  let er : Fin k → ℝ := Pi.single (M := fun _ : Fin k ↦ ℝ) r 1
  let es : Fin k → ℝ := Pi.single (M := fun _ : Fin k ↦ ℝ) s 1
  simp only [upperTriUnitRow, hne, ↓reduceIte, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  change (∑ a : Fin k, ∑ b : Fin k,
      1 / Real.sqrt 2 * (er a + es a) * D a b * (1 / Real.sqrt 2 * (er b + es b))) = _
  have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hfactor :
      (∑ a : Fin k, ∑ b : Fin k,
        1 / Real.sqrt 2 * (er a + es a) * D a b * (1 / Real.sqrt 2 * (er b + es b))) =
      (1 / 2 : ℝ) * ∑ a : Fin k, ∑ b : Fin k, (er a + es a) * D a b * (er b + es b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    linear_combination ((er a + es a) * D a b * (er b + es b)) * hsq
  have hinner :
      (∑ a : Fin k, ∑ b : Fin k, (er a + es a) * D a b * (er b + es b)) =
        D r r + D r s + D s r + D s s := by
    simp only [er, es, add_mul, mul_add, Finset.sum_add_distrib, Pi.single_apply, ite_mul,
      one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    ring
  rw [hfactor, hinner, hD.apply r s]
  ring

/-- **Explicit extreme-point construction (Ycart 1985, Grone–Pierce–Watkins 1990)**: whenever
`1 ≤ k` and `k * (k + 1) / 2 ≤ d`, there exists an extreme point `R ∈ elliptopeExtremePoints d`
of exact rank `k`. -/
theorem exists_mem_elliptopeExtremePoints_rank_eq_of_le {d k : ℕ} (hk : 1 ≤ k)
    (hle : k * (k + 1) / 2 ≤ d) :
    ∃ R ∈ elliptopeExtremePoints d, R.rank = k := by
  classical
  let m : ℕ := k * (k + 1) / 2
  have hcard : Fintype.card (UpperTriIdx k) = m := card_upperTriIdx k
  let e : Fin m ≃ UpperTriIdx k := (Fintype.equivFinOfCardEq hcard).symm
  let e0 : Fin k → ℝ := Pi.single (M := fun _ : Fin k ↦ ℝ) ⟨0, hk⟩ 1
  let A : Matrix (Fin d) (Fin k) ℝ := of fun i t ↦
    if hi : (i : ℕ) < m then
      upperTriUnitRow (e ⟨i, hi⟩) t
    else
      e0 t
  have hA_unit : A ∈ unitRowMatrices d k := by
    intro i
    by_cases hi : (i : ℕ) < m
    · simpa [A, hi] using sum_sq_upperTriUnitRow (e ⟨i, hi⟩)
    · simp [A, hi, e0, Pi.single_apply]
  have hA_row_eq : ∀ p : UpperTriIdx k, ∃ i : Fin d, A i = upperTriUnitRow p := by
    intro p
    let j : Fin m := e.symm p
    refine ⟨Fin.castLE hle j, ?_⟩
    ext t
    have hlt : ((Fin.castLE hle j : Fin d) : ℕ) < m := j.isLt
    simp only [A, of_apply, hlt, ↓reduceDIte]
    have hfin : (⟨((Fin.castLE hle j : Fin d) : ℕ), hlt⟩ : Fin m) = j := Fin.ext rfl
    rw [hfin]
    simp [j]
  have hA_rank : A.rank = k := by
    have hle_k : A.rank ≤ k := by simpa using A.rank_le_card_width
    have hge_k : k ≤ A.rank := by
      -- For each `r : Fin k`, the standard basis row `e_r` appears in `A`.
      have hsub : ∀ r : Fin k, ∃ i : Fin d, A i = Pi.single (M := fun _ : Fin k ↦ ℝ) r 1 := by
        intro r
        obtain ⟨i, hi⟩ := hA_row_eq ⟨(r, r), le_rfl⟩
        exact ⟨i, by simpa [upperTriUnitRow] using hi⟩
      choose f hf using hsub
      have hsub_eq : A.submatrix f id = (1 : Matrix (Fin k) (Fin k) ℝ) := by
        ext r s
        simp only [submatrix_apply, id_eq]
        rw [Matrix.one_apply]
        have := congrFun (hf r) s
        simpa [Pi.single_apply, eq_comm] using this
      have h1 : (A.submatrix f id).rank = k := by
        rw [hsub_eq, rank_one, Fintype.card_fin]
      have h2 : (A.submatrix f id).rank ≤ A.rank := by
        have hr : A.submatrix f id =
            (of fun (r : Fin k) (i : Fin d) ↦ if i = f r then (1 : ℝ) else 0) * A := by
          ext r s
          simp [Matrix.mul_apply, submatrix_apply]
        rw [hr]
        exact rank_mul_le_right _ _
      omega
    exact le_antisymm hle_k hge_k
  let R : Matrix (Fin d) (Fin d) ℝ := A * Aᵀ
  have hR_mem : R ∈ elliptope d := mul_transpose_self_mem_elliptope hA_unit
  have hdec : R.IsRankDecomposition A := ⟨rfl, hA_rank⟩
  refine ⟨R, ?_, hdec.rank_left⟩
  rw [mem_elliptopeExtremePoints_iff_diag_mul_transpose_eq_zero hR_mem hdec]
  intro D hDsymm hdiag
  have hquad : ∀ p : UpperTriIdx k,
      ∑ a : Fin k, ∑ b : Fin k, upperTriUnitRow p a * D a b * upperTriUnitRow p b = 0 := by
    intro p
    obtain ⟨i, hi⟩ := hA_row_eq p
    have hdi := hdiag i
    simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul] at hdi
    rw [Finset.sum_comm] at hdi
    simpa [hi, mul_assoc] using hdi
  have hDdiag : ∀ r : Fin k, D r r = 0 := by
    intro r
    have := hquad ⟨(r, r), le_rfl⟩
    rwa [quadForm_upperTriUnitRow_diag] at this
  ext r s
  rw [Matrix.zero_apply]
  rcases lt_trichotomy r s with hlt | rfl | hgt
  · have := hquad ⟨(r, s), hlt.le⟩
    rw [quadForm_upperTriUnitRow_offDiag hDsymm hlt, hDdiag r, hDdiag s] at this
    linarith
  · exact hDdiag r
  · have hsym : D r s = D s r := hDsymm.apply s r
    have := hquad ⟨(s, r), hgt.le⟩
    rw [quadForm_upperTriUnitRow_offDiag hDsymm hgt, hDdiag s, hDdiag r] at this
    linarith

/-- **Ycart (1985) and Grone–Pierce–Watkins (1990) extreme-point rank theorem**: for `1 ≤ k`,
`elliptope d` admits an extreme point of rank `k` if and only if `k * (k + 1) / 2 ≤ d`. -/
theorem exists_mem_elliptopeExtremePoints_rank_eq_iff {d k : ℕ} (hk : 1 ≤ k) :
    (∃ R ∈ elliptopeExtremePoints d, R.rank = k) ↔ k * (k + 1) / 2 ≤ d := by
  refine ⟨?_, exists_mem_elliptopeExtremePoints_rank_eq_of_le hk⟩
  rintro ⟨R, hR, rfl⟩
  exact rank_mul_rank_add_one_div_two_le_of_mem_elliptopeExtremePoints hR

end RankCharacterization

/-! ### 4. Maximum extreme rank -/

section MaxExtremeRank

/-- The maximum possible rank of an extreme point of `elliptope d`, defined as the largest `k ≤ d`
with `k * (k + 1) / 2 ≤ d`. -/
def maxExtremeRank (d : ℕ) : ℕ :=
  Nat.findGreatest (fun k ↦ k * (k + 1) / 2 ≤ d) d

/-- Definitional equation for `Matrix.maxExtremeRank`. -/
theorem maxExtremeRank_def (d : ℕ) :
    maxExtremeRank d = Nat.findGreatest (fun k ↦ k * (k + 1) / 2 ≤ d) d :=
  rfl

/-- `maxExtremeRank d` satisfies the triangular bound `k * (k + 1) / 2 ≤ d`. -/
theorem maxExtremeRank_spec (d : ℕ) :
    maxExtremeRank d * (maxExtremeRank d + 1) / 2 ≤ d :=
  Nat.findGreatest_spec (P := fun k ↦ k * (k + 1) / 2 ≤ d) (m := 0) (Nat.zero_le d)
    (by simp)

/-- Any `k : ℕ` satisfying `k * (k + 1) / 2 ≤ d` is at most `maxExtremeRank d`. -/
theorem le_maxExtremeRank_of_le {d k : ℕ} (h : k * (k + 1) / 2 ≤ d) :
    k ≤ maxExtremeRank d := by
  have hkd : k ≤ d := by
    have hk2 : 2 * k ≤ k * (k + 1) := by
      cases k with
      | zero => simp
      | succ n => nlinarith
    omega
  exact Nat.le_findGreatest hkd h

/-- Every extreme point `R ∈ elliptopeExtremePoints d` has rank at most `maxExtremeRank d`. -/
theorem rank_le_maxExtremeRank_of_mem_elliptopeExtremePoints {d : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ elliptopeExtremePoints d) :
    R.rank ≤ maxExtremeRank d :=
  le_maxExtremeRank_of_le (rank_mul_rank_add_one_div_two_le_of_mem_elliptopeExtremePoints hR)

/-- For `1 ≤ d`, `1 ≤ maxExtremeRank d`. -/
theorem one_le_maxExtremeRank {d : ℕ} (hd : 1 ≤ d) : 1 ≤ maxExtremeRank d :=
  le_maxExtremeRank_of_le (by simpa using hd)

/-- Private helper: if `(m + 1) * (m + 2) / 2 > d`, then `maxExtremeRank d ≤ m`. -/
private theorem maxExtremeRank_le_of_lt {d m : ℕ} (h : d < (m + 1) * (m + 2) / 2) :
    maxExtremeRank d ≤ m := by
  by_contra hgt
  have hge : m + 1 ≤ maxExtremeRank d := by omega
  have hspec := maxExtremeRank_spec d
  have hmul : (m + 1) * (m + 2) ≤ maxExtremeRank d * (maxExtremeRank d + 1) := by nlinarith
  have hdiv : (m + 1) * (m + 2) / 2 ≤ maxExtremeRank d * (maxExtremeRank d + 1) / 2 :=
    Nat.div_le_div_right hmul
  omega

/-- For `d ≤ 9`, every extreme point of `elliptope d` has rank at most `3`. -/
theorem maxExtremeRank_le_three_of_le_nine {d : ℕ} (hd : d ≤ 9) : maxExtremeRank d ≤ 3 :=
  maxExtremeRank_le_of_lt (by omega)

/-- For `10 ≤ d`, `4 ≤ maxExtremeRank d`. -/
theorem four_le_maxExtremeRank_of_ten_le {d : ℕ} (hd : 10 ≤ d) : 4 ≤ maxExtremeRank d :=
  le_maxExtremeRank_of_le (by omega)

/-- In dimension `12`, the maximum extreme-point rank is `4`. -/
theorem maxExtremeRank_twelve : maxExtremeRank 12 = 4 :=
  le_antisymm (maxExtremeRank_le_of_lt (by norm_num))
    (four_le_maxExtremeRank_of_ten_le (by norm_num))

end MaxExtremeRank

/-! ### 5. Finite-dimensional Minkowski / Krein–Milman and Carathéodory on the elliptope -/

section MinkowskiAndCaratheodory

/-- **Finite-dimensional Minkowski / Krein–Milman theorem on the elliptope**: `elliptope d` equals
the convex hull (without closure) of its extreme points. -/
theorem convexHull_elliptopeExtremePoints (d : ℕ) :
    convexHull ℝ (elliptopeExtremePoints d) = elliptope d := by
  apply Set.Subset.antisymm
  · exact convexHull_min (elliptopeExtremePoints_subset d) (convex_elliptope d)
  · intro R hR
    suffices h : ∀ n : ℕ, ∀ M ∈ elliptope d, M.rank = n →
        M ∈ convexHull ℝ (elliptopeExtremePoints d) from h R.rank R hR rfl
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro M hM hrk
      by_cases hext : M ∈ elliptopeExtremePoints d
      · exact subset_convexHull ℝ _ hext
      · obtain ⟨M₁, hM₁, M₂, hM₂, hrk₁, hrk₂, hseg⟩ :=
          exists_mem_elliptope_rank_lt_openSegment_of_notMem_elliptopeExtremePoints hM hext
        rw [hrk] at hrk₁ hrk₂
        exact (convex_convexHull ℝ _).segment_subset
          (ih M₁.rank hrk₁ M₁ hM₁ rfl) (ih M₂.rank hrk₂ M₂ hM₂ rfl)
          (openSegment_subset_segment ℝ M₁ M₂ hseg)

/-- **Extreme-point reduction**: a convex subset `S ⊆ elliptope d` equals `elliptope d` if and only
if it contains every extreme point of `elliptope d`. -/
theorem eq_elliptope_iff_elliptopeExtremePoints_subset {d : ℕ}
    {S : Set (Matrix (Fin d) (Fin d) ℝ)} (hS_conv : Convex ℝ S) (hS_sub : S ⊆ elliptope d) :
    S = elliptope d ↔ elliptopeExtremePoints d ⊆ S := by
  refine ⟨fun h ↦ h ▸ elliptopeExtremePoints_subset d, fun hsub ↦ Set.Subset.antisymm hS_sub ?_⟩
  rw [← convexHull_elliptopeExtremePoints d]
  exact convexHull_min hsub hS_conv

/-- **Carathéodory's theorem on the elliptope**: since real `d × d` symmetric matrices form a vector
space of dimension `d * (d + 1) / 2`, every `R ∈ elliptope d` lies in the convex hull of at most
`d * (d + 1) / 2 + 1` extreme points of `elliptope d`. -/
theorem exists_finset_elliptopeExtremePoints_card_le_convexHull {d : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ elliptope d) :
    ∃ S : Finset (Matrix (Fin d) (Fin d) ℝ),
      (↑S : Set (Matrix (Fin d) (Fin d) ℝ)) ⊆ elliptopeExtremePoints d ∧
      S.card ≤ d * (d + 1) / 2 + 1 ∧
      R ∈ convexHull ℝ (↑S : Set (Matrix (Fin d) (Fin d) ℝ)) := by
  have hR_ch : R ∈ convexHull ℝ (elliptopeExtremePoints d) := by
    rwa [convexHull_elliptopeExtremePoints d]
  rw [convexHull_eq_union] at hR_ch
  simp only [Set.mem_iUnion, exists_prop] at hR_ch
  obtain ⟨S, hS_sub, hS_aff, hS_mem⟩ := hR_ch
  have hS_ne : Nonempty S :=
    ((convexHull_nonempty_iff (𝕜 := ℝ)).mp ⟨R, hS_mem⟩).to_subtype
  let f : S → (UpperTriIdx d → ℝ) := fun x ↦ upperTriFromMatrix d x.1
  have hf_aff : AffineIndependent ℝ f := by
    refine AffineIndependent.of_comp (symmFromUpperTri d).toAffineMap ?_
    have hcomp : (symmFromUpperTri d).toAffineMap ∘ f = ((↑) : S → Matrix (Fin d) (Fin d) ℝ) := by
      ext x : 1
      exact symmFromUpperTri_upperTriFromMatrix
        (isSymm_of_mem_elliptope (elliptopeExtremePoints_subset d (hS_sub x.2)))
    rwa [hcomp]
  have hfinrank_le : Module.finrank ℝ (vectorSpan ℝ (Set.range f)) ≤ d * (d + 1) / 2 :=
    (Submodule.finrank_le _).trans_eq ((Module.finrank_pi ℝ).trans (card_upperTriIdx d))
  refine ⟨S, hS_sub, ?_, hS_mem⟩
  rw [← Fintype.card_coe, ← hf_aff.finrank_vectorSpan_add_one]
  exact Nat.add_le_add_right hfinrank_le 1

end MinkowskiAndCaratheodory

/-! ### 6. Nontrivial witnesses and concrete evaluations -/

section Witnesses

/-- Positive witness contrasting with `one_notMem_elliptopeExtremePoints_two`: the rank-one
all-ones `2 × 2` matrix is an extreme point of `elliptope 2`. -/
theorem allOnes_mem_elliptopeExtremePoints_two :
    (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) ∈ elliptopeExtremePoints 2 := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := of fun _ _ ↦ 1
  have hR_eq : (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) = A * Aᵀ := by
    ext i j; simp [A, Matrix.mul_apply]
  have hA_unit : A ∈ unitRowMatrices 2 1 := fun i ↦ by simp [A]
  have hR_mem : (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) ∈ elliptope 2 :=
    hR_eq ▸ mul_transpose_self_mem_elliptope hA_unit
  have hA_rank : A.rank = 1 := by
    have hle : A.rank ≤ 1 := by simpa using A.rank_le_card_width
    have hpos : 1 ≤ (A * Aᵀ).rank :=
      rank_pos_of_mem_elliptope (by norm_num) (mul_transpose_self_mem_elliptope hA_unit)
    have hrk_eq : (A * Aᵀ).rank = A.rank := by simp
    omega
  rw [mem_elliptopeExtremePoints_iff_diag_mul_transpose_eq_zero hR_mem ⟨hR_eq, hA_rank⟩]
  intro D _ hdiag
  ext i j
  fin_cases i; fin_cases j
  simpa [A, Matrix.mul_apply] using hdiag 0

/-- In dimension `3`, the maximum extreme-point rank is `2`. -/
theorem maxExtremeRank_three : maxExtremeRank 3 = 2 :=
  le_antisymm (maxExtremeRank_le_of_lt (by norm_num)) (le_maxExtremeRank_of_le (by norm_num))

/-- In dimension `9`, the maximum extreme-point rank is `3`. -/
theorem maxExtremeRank_nine : maxExtremeRank 9 = 3 :=
  le_antisymm (maxExtremeRank_le_three_of_le_nine (le_refl 9))
    (le_maxExtremeRank_of_le (by norm_num))

/-- In dimension `10`, the maximum extreme-point rank is `4`. -/
theorem maxExtremeRank_ten : maxExtremeRank 10 = 4 :=
  le_antisymm (maxExtremeRank_le_of_lt (by norm_num))
    (four_le_maxExtremeRank_of_ten_le (le_refl 10))

end Witnesses

end Matrix
