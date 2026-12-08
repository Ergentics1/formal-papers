module

public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan

import TauCeti.Analysis.Matrix.SingularValues

/-!
# Matrix Trace Norms, Positive-Semidefinite Trace Rigidity, and the Day–So Theorem

Theory of the matrix trace (nuclear) norm, zero-diagonal vanishing for positive-semidefinite
matrices, variational trace rigidity, and the Day–So singular-value triangle equality theorem over
`RCLike` scalar fields (`ℝ` and `ℂ`), extending `Mathlib.Analysis.Matrix.PosDef`,
`TauCeti.Analysis.InnerProductSpace.KyFan`, and `TauCeti.Analysis.Matrix.SingularValues`.

## Main declarations

* **Zero-diagonal positive-semidefinite vanishing**:
  `Matrix.PosSemidef.apply_eq_zero_of_diag_eq_zero`,
  `Matrix.PosSemidef.apply_eq_zero_of_diag_eq_zero_left`, and
  `Matrix.PosSemidef.apply_eq_zero_of_diag_eq_zero_right` over commutative star-ordered rings with
  proper star.
* **Matrix trace norm (`Matrix.kyFanTraceNorm`)**: nuclear Ky Fan singular-value sum for rectangular
  matrices `Matrix ι κ 𝕜`, with API `Matrix.traceNorm_def`, `Matrix.traceNorm_eq_nuclear`,
  `Matrix.traceNorm_eq_sum_singularValues`, `Matrix.traceNorm_eq_sum_singularValues_fin`,
  `Matrix.kyFanTraceNorm_zero`, `Matrix.kyFanTraceNorm_neg`, `Matrix.kyFanTraceNorm_smul`,
  `Matrix.kyFanTraceNorm_nonneg`, `Matrix.kyFanTraceNorm_eq_zero_iff`,
  `Matrix.traceNorm_pos_iff_ne_zero`, `Matrix.traceNorm_isEmpty`,
  `Matrix.traceNorm_isEmpty_right`, `Matrix.kyFanTraceNorm_conjTranspose`,
  `Matrix.traceNorm_unitary_mul`, `Matrix.traceNorm_mul_unitary`,
  `Matrix.traceNorm_submatrix_equiv`, `Matrix.traceNorm_reindex`, `Matrix.traceNorm_diagonal`,
  `Matrix.traceNorm_one`, `Matrix.kyFanTraceNorm_add_le`, `Matrix.sum_singularValues_add_le`,
  `Matrix.IsHermitian.kyFanTraceNorm_eq_sum_abs_eigenvalues`,
  `Matrix.IsHermitian.traceNorm_eq_sum_abs_eigenvalues₀`,
  `Matrix.PosSemidef.traceNorm_eq_re_trace`, and `Matrix.PosSemidef.traceNorm_eq_trace_real`.
* **Variational trace inequality and positive-semidefinite equality characterization**:
  `Matrix.norm_trace_le_traceNorm`, `Matrix.re_trace_le_traceNorm`, `Matrix.trace_le_traceNorm`,
  `Matrix.re_trace_unitary_mul_le_traceNorm`, `Matrix.trace_orthogonal_mul_le_traceNorm`,
  `Matrix.posSemidef_iff_re_trace_eq_traceNorm`, and `Matrix.posSemidef_iff_trace_eq_traceNorm`.
* **Polar unitary positivization and Day–So singular-value triangle equality theorem**:
  `Matrix.exists_unitary_mul_posSemidef`, `Matrix.exists_orthogonal_mul_posSemidef`,
  `Matrix.IsHermitian.exists_isHermitian_unitary_mul_posSemidef`,
  `Matrix.IsSymm.exists_isSymm_orthogonal_mul_posSemidef`,
  `Matrix.traceNorm_add_eq_iff_exists_unitary_posSemidef`,
  `Matrix.sum_singularValues_add_eq_iff_exists_unitary_posSemidef`,
  `Matrix.traceNorm_add_eq_iff_exists_orthogonal_posSemidef`,
  `Matrix.sum_singularValues_add_eq_iff_exists_orthogonal_posSemidef`,
  `Matrix.IsHermitian.exists_isHermitian_unitary_posSemidef_of_traceNorm_add_eq`, and
  `Matrix.IsSymm.exists_isSymm_orthogonal_posSemidef_of_traceNorm_add_eq`.
* **Concrete `2 × 2` benchmarks and separation witnesses**:
  `Matrix.traceNorm_one_fin_two`, `Matrix.traceNorm_add_eq_indefinite_fin_two`, and
  `Matrix.traceNorm_add_lt_fin_two`.
-/

public section

open scoped ComplexOrder

namespace Matrix

/-! ### 1. Zero-diagonal row and column vanishing for positive-semidefinite matrices -/

section ZeroDiag

variable {ι R : Type*} [CommRing R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [IsProperStar R]

/-- If the `i`-th diagonal entry of a positive-semidefinite matrix over a commutative star-ordered
ring with proper star vanishes, then every entry in row `i` and column `i` vanishes. -/
theorem PosSemidef.apply_eq_zero_of_diag_eq_zero {A : Matrix ι ι R} (hA : A.PosSemidef) {i : ι}
    (hii : A i i = 0) (j : ι) : A i j = 0 ∧ A j i = 0 := by
  let B : Matrix (Fin 2) (Fin 2) R := A.submatrix ![i, j] ![i, j]
  have hB : B.PosSemidef := hA.submatrix ![i, j]
  let x : Fin 2 → R := ![1, 0]
  have hx : star x ⬝ᵥ B *ᵥ x = 0 := by
    simp [B, x, Fin.sum_univ_two, dotProduct, mulVec, hii]
  have hBx : B *ᵥ x = 0 := hB.dotProduct_mulVec_zero_iff.mp hx
  have hji : A j i = 0 := by
    simpa [B, x, Fin.sum_univ_two, mulVec, dotProduct] using congrFun hBx 1
  refine ⟨?_, hji⟩
  rw [← hA.isHermitian.apply i j, hji, star_zero]

/-- If `A i i = 0` for a positive-semidefinite matrix `A`, then row `i` vanishes (`A i j = 0`). -/
theorem PosSemidef.apply_eq_zero_of_diag_eq_zero_left {A : Matrix ι ι R} (hA : A.PosSemidef)
    {i : ι} (hii : A i i = 0) (j : ι) : A i j = 0 :=
  (hA.apply_eq_zero_of_diag_eq_zero hii j).1

/-- If `A i i = 0` for a positive-semidefinite matrix `A`, then column `i` vanishes (`A j i = 0`).
-/
theorem PosSemidef.apply_eq_zero_of_diag_eq_zero_right {A : Matrix ι ι R} (hA : A.PosSemidef)
    {i : ι} (hii : A i i = 0) (j : ι) : A j i = 0 :=
  (hA.apply_eq_zero_of_diag_eq_zero hii j).2

end ZeroDiag

/-! ### 2. Matrix trace norm (`kyFanTraceNorm`) and spectral formulas -/

section TraceNormBasic

variable {ι κ ι' κ' 𝕜 : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [RCLike 𝕜]

/-- The **trace norm** (or **nuclear norm**) `‖A‖₁ = ∑ᵢ σᵢ(A)` of a rectangular matrix
`A : Matrix ι κ 𝕜`, defined as the Ky Fan `(Fintype.card κ)`-sum of the associated Euclidean linear
map `toEuclideanLin A`. -/
noncomputable def kyFanTraceNorm (A : Matrix ι κ 𝕜) : ℝ :=
  let := Classical.decEq κ
  (toEuclideanLin A).kyFanSum (Fintype.card κ)

theorem traceNorm_def [DecidableEq κ] (A : Matrix ι κ 𝕜) :
    A.kyFanTraceNorm = (toEuclideanLin A).kyFanSum (Fintype.card κ) := by
  unfold kyFanTraceNorm
  congr 1

/-- The matrix trace norm equals the `TauCeti` nuclear unitarily invariant seminorm of
`toEuclideanLin A`. -/
theorem traceNorm_eq_nuclear [DecidableEq κ] (A : Matrix ι κ 𝕜) :
    A.kyFanTraceNorm = TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜
      (EuclideanSpace 𝕜 κ) (EuclideanSpace 𝕜 ι) (toEuclideanLin A) := by
  rw [traceNorm_def, LinearMap.kyFanSum_eq_nuclear]
  exact (LinearMap.finrank_range_le (toEuclideanLin A)).trans_eq finrank_euclideanSpace

/-- The trace norm of `A : Matrix ι κ 𝕜` is the sum of its first `Fintype.card κ` singular values;
in particular, for `A : Matrix ι ι 𝕜`, `A.kyFanTraceNorm = ∑ i : Fin (Fintype.card ι), σᵢ(A)`. -/
theorem traceNorm_eq_sum_singularValues [DecidableEq κ] (A : Matrix ι κ 𝕜) :
    A.kyFanTraceNorm = ∑ i : Fin (Fintype.card κ), (toEuclideanLin A).singularValues i := by
  rw [traceNorm_def, LinearMap.kyFanSum_def, ← Fin.sum_univ_eq_sum_range]

/-- For an `n × n` matrix indexed by `Fin n`, the trace norm is the sum of its `n` singular
values. -/
@[simp low]
theorem traceNorm_eq_sum_singularValues_fin {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) :
    A.kyFanTraceNorm = ∑ i : Fin n, (toEuclideanLin A).singularValues i := by
  rw [traceNorm_def, Fintype.card_fin, LinearMap.kyFanSum_def, ← Fin.sum_univ_eq_sum_range]

@[simp, grind =]
theorem kyFanTraceNorm_zero : (0 : Matrix ι κ 𝕜).kyFanTraceNorm = 0 := by
  classical
  simp [traceNorm_def]

@[simp, grind =]
theorem kyFanTraceNorm_neg (A : Matrix ι κ 𝕜) : (-A).kyFanTraceNorm = A.kyFanTraceNorm := by
  classical
  simp [traceNorm_def]

/-- Absolute homogeneity of the matrix trace norm:
`(c • A).kyFanTraceNorm = ‖c‖ * A.kyFanTraceNorm`. -/
@[simp, grind =]
theorem kyFanTraceNorm_smul (c : 𝕜) (A : Matrix ι κ 𝕜) :
    (c • A).kyFanTraceNorm = ‖c‖ * A.kyFanTraceNorm := by
  classical
  simp [traceNorm_def]

/-- Nonnegativity of the matrix trace norm. -/
theorem kyFanTraceNorm_nonneg (A : Matrix ι κ 𝕜) : 0 ≤ A.kyFanTraceNorm := by
  classical
  rw [traceNorm_def]
  exact (toEuclideanLin A).kyFanSum_nonneg _

/-- The trace norm of a matrix vanishes if and only if the matrix is zero. -/
@[simp, grind =]
theorem kyFanTraceNorm_eq_zero_iff {A : Matrix ι κ 𝕜} : A.kyFanTraceNorm = 0 ↔ A = 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ kyFanTraceNorm_zero⟩
  rw [traceNorm_eq_sum_singularValues] at h
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i : Fin (Fintype.card κ) ↦ fun _ ↦ (toEuclideanLin A).singularValues_nonneg i)).mp h
  apply toEuclideanLin.injective
  rw [map_zero]
  let b := (toEuclideanLin A).rightSingularBasis
  refine b.toBasis.ext fun j ↦ ?_
  have hj : ‖(toEuclideanLin A) (b j)‖ = 0 := by
    rw [LinearMap.norm_apply_rightSingularBasis]
    have hcard : Module.finrank 𝕜 (EuclideanSpace 𝕜 κ) = Fintype.card κ := finrank_euclideanSpace
    exact h0 ⟨j.1, hcard ▸ j.2⟩ (Finset.mem_univ _)
  simpa using norm_eq_zero.mp hj

/-- Positivity of the matrix trace norm on nonzero matrices. -/
theorem traceNorm_pos_iff_ne_zero {A : Matrix ι κ 𝕜} : 0 < A.kyFanTraceNorm ↔ A ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right A.kyFanTraceNorm_nonneg, ne_comm, Ne,
    kyFanTraceNorm_eq_zero_iff]

@[simp, grind =]
theorem traceNorm_isEmpty [IsEmpty ι] (A : Matrix ι κ 𝕜) : A.kyFanTraceNorm = 0 := by
  rw [Subsingleton.elim A 0, kyFanTraceNorm_zero]

@[simp, grind =]
theorem traceNorm_isEmpty_right [IsEmpty κ] (A : Matrix ι κ 𝕜) : A.kyFanTraceNorm = 0 := by
  rw [Subsingleton.elim A 0, kyFanTraceNorm_zero]

/-- Conjugate transposition preserves the trace norm of any rectangular matrix. -/
@[simp, grind =]
theorem kyFanTraceNorm_conjTranspose (A : Matrix ι κ 𝕜) : Aᴴ.kyFanTraceNorm = A.kyFanTraceNorm := by
  classical
  have hrk_κ : Module.finrank 𝕜 (LinearMap.range (toEuclideanLin A)) ≤ Fintype.card κ :=
    (LinearMap.finrank_range_le _).trans_eq finrank_euclideanSpace
  have hrk_ι : Module.finrank 𝕜 (LinearMap.range (toEuclideanLin A)) ≤ Fintype.card ι :=
    (Submodule.finrank_le _).trans_eq finrank_euclideanSpace
  rw [traceNorm_def, traceNorm_def, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.kyFanSum_adjoint, ← (toEuclideanLin A).kyFanSum_min_finrank_range (Fintype.card ι),
    ← (toEuclideanLin A).kyFanSum_min_finrank_range (Fintype.card κ),
    min_eq_right hrk_ι, min_eq_right hrk_κ]

/-- Left multiplication by a unitary matrix preserves the trace norm. -/
@[simp, grind =]
theorem traceNorm_unitary_mul [DecidableEq ι] (U : unitaryGroup ι 𝕜) (A : Matrix ι κ 𝕜) :
    ((U : Matrix ι ι 𝕜) * A).kyFanTraceNorm = A.kyFanTraceNorm := by
  classical
  rw [traceNorm_def, traceNorm_def, LinearMap.kyFanSum_def, LinearMap.kyFanSum_def,
    singularValues_toEuclideanLin_unitary_mul]

/-- Right multiplication by a unitary matrix preserves the trace norm. -/
@[simp, grind =]
theorem traceNorm_mul_unitary [DecidableEq κ] (A : Matrix ι κ 𝕜) (U : unitaryGroup κ 𝕜) :
    (A * (U : Matrix κ κ 𝕜)).kyFanTraceNorm = A.kyFanTraceNorm := by
  rw [traceNorm_def, traceNorm_def, LinearMap.kyFanSum_def, LinearMap.kyFanSum_def,
    singularValues_toEuclideanLin_mul_unitary]

/-- Reindexing rows and columns along equivalences via `submatrix` preserves the trace norm. -/
@[simp, grind =]
theorem traceNorm_submatrix_equiv (e₁ : ι' ≃ ι) (e₂ : κ' ≃ κ) (A : Matrix ι κ 𝕜) :
    (A.submatrix e₁ e₂).kyFanTraceNorm = A.kyFanTraceNorm := by
  classical
  let U : EuclideanSpace 𝕜 ι ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 ι' :=
    LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 e₁.symm
  let V : EuclideanSpace 𝕜 κ' ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 κ :=
    LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 e₂
  have hcomp : toEuclideanLin (A.submatrix e₁ e₂) =
      ((U : EuclideanSpace 𝕜 ι →ₗ[𝕜] EuclideanSpace 𝕜 ι') ∘ₗ toEuclideanLin A) ∘ₗ
        (V : EuclideanSpace 𝕜 κ' →ₗ[𝕜] EuclideanSpace 𝕜 κ) := by
    ext x i'
    simp only [toLpLin_apply, LinearMap.coe_comp, Function.comp_apply, submatrix_apply, mulVec,
      dotProduct, U, V]
    change ∑ j' : κ', A (e₁ i') (e₂ j') * x j' = ∑ j : κ, A (e₁ i') j * x (e₂.symm j)
    simpa using Equiv.sum_comp e₂ fun j ↦ A (e₁ i') j * x (e₂.symm j)
  rw [traceNorm_def, traceNorm_def, hcomp, Fintype.card_congr e₂,
    LinearMap.kyFanSum_comp_linearIsometryEquiv, LinearMap.kyFanSum_linearIsometryEquiv_comp]

/-- Reindexing a matrix along row and column equivalences preserves its trace norm. -/
@[grind =]
theorem traceNorm_reindex (e₁ : ι ≃ ι') (e₂ : κ ≃ κ') (A : Matrix ι κ 𝕜) :
    (reindex e₁ e₂ A).kyFanTraceNorm = A.kyFanTraceNorm :=
  traceNorm_submatrix_equiv e₁.symm e₂.symm A

/-- **Triangle inequality** for the matrix trace norm. -/
theorem kyFanTraceNorm_add_le (A B : Matrix ι κ 𝕜) :
    (A + B).kyFanTraceNorm ≤ A.kyFanTraceNorm + B.kyFanTraceNorm := by
  classical
  rw [traceNorm_def, traceNorm_def, traceNorm_def, map_add]
  exact LinearMap.kyFanSum_add_le _ _ _

/-- **Singular-value sum triangle inequality** for `n × n` matrices. -/
theorem sum_singularValues_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) 𝕜) :
    ∑ i : Fin n, (toEuclideanLin (A + B)).singularValues i ≤
      ∑ i : Fin n, (toEuclideanLin A).singularValues i +
        ∑ i : Fin n, (toEuclideanLin B).singularValues i := by
  simpa only [← traceNorm_eq_sum_singularValues_fin] using kyFanTraceNorm_add_le A B

/-- The trace norm of a diagonal matrix is the sum of the norms of its diagonal entries. -/
@[simp, grind =]
theorem traceNorm_diagonal [DecidableEq ι] (d : ι → 𝕜) :
    (diagonal d).kyFanTraceNorm = ∑ i : ι, ‖d i‖ := by
  let e₀ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let f : Fin (Fintype.card ι) → OrderDual ℝ := fun k ↦ OrderDual.toDual ‖d (e₀.symm k)‖
  let σ : Equiv.Perm (Fin (Fintype.card ι)) := Tuple.sort f
  let π : Fin (Fintype.card ι) ≃ ι := σ.trans e₀.symm
  have hπ : Antitone fun k : Fin (Fintype.card ι) ↦ ‖d (π k)‖ :=
    Tuple.monotone_sort f
  rw [traceNorm_eq_sum_singularValues]
  have hdiag (k : Fin (Fintype.card ι)) :
      (toEuclideanLin (diagonal d)).singularValues k = ‖d (π k)‖ := by
    rw [toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun ι 𝕜) d π hπ k
  simp_rw [hdiag]
  exact Equiv.sum_comp π fun i ↦ ‖d i‖

/-- The trace norm of the `ι × ι` identity matrix equals `Fintype.card ι`. -/
@[simp, grind =]
theorem traceNorm_one [DecidableEq ι] :
    (1 : Matrix ι ι 𝕜).kyFanTraceNorm = Fintype.card ι := by
  rw [← diagonal_one, traceNorm_diagonal]
  simp

/-- For a Hermitian matrix `A`, the trace norm equals the sum of the absolute values of its
eigenvalues `∑ i, |hA.eigenvalues i|`. -/
theorem IsHermitian.kyFanTraceNorm_eq_sum_abs_eigenvalues [DecidableEq ι] {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) : A.kyFanTraceNorm = ∑ i : ι, |hA.eigenvalues i| := by
  conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star]
  rw [traceNorm_mul_unitary, traceNorm_unitary_mul, traceNorm_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- For a Hermitian matrix `A`, the trace norm equals the sum of the absolute values of its sorted
eigenvalues `∑ i : Fin (Fintype.card ι), |hA.eigenvalues₀ i|`. -/
theorem IsHermitian.traceNorm_eq_sum_abs_eigenvalues₀ [DecidableEq ι] {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) :
    A.kyFanTraceNorm = ∑ i : Fin (Fintype.card ι), |hA.eigenvalues₀ i| := by
  rw [hA.kyFanTraceNorm_eq_sum_abs_eigenvalues]
  exact Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm
    fun i ↦ |hA.eigenvalues₀ i|

/-- For a positive-semidefinite matrix `A` over `𝕜` (`ℝ` or `ℂ` with `ComplexOrder`), the trace
norm equals the real part of its trace: `A.kyFanTraceNorm = RCLike.re A.trace`. -/
theorem PosSemidef.traceNorm_eq_re_trace {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) :
    A.kyFanTraceNorm = RCLike.re A.trace := by
  classical
  rw [hA.isHermitian.kyFanTraceNorm_eq_sum_abs_eigenvalues, hA.isHermitian.trace_eq_sum_eigenvalues,
    map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.ofReal_re, abs_of_nonneg (hA.eigenvalues_nonneg i)]

/-- For a real positive-semidefinite matrix `A`, the trace norm equals its trace. -/
theorem PosSemidef.traceNorm_eq_trace_real {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    A.kyFanTraceNorm = A.trace :=
  hA.traceNorm_eq_re_trace

end TraceNormBasic

/-! ### 3. Variational trace inequality and positive-semidefinite equality characterization -/

section VariationalTrace

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

/-- Row-norm identity for a unitary matrix over `𝕜`: the squared norms along every row sum to `1`.
-/
private theorem sum_norm_sq_row_of_mem_unitaryGroup [DecidableEq ι] {Q : Matrix ι ι 𝕜}
    (hQ : Q ∈ unitaryGroup ι 𝕜) (i : ι) : ∑ j : ι, ‖Q i j‖ ^ 2 = 1 := by
  have hii : (Q * Qᴴ) i i = 1 := by
    rw [← star_eq_conjTranspose, Unitary.mul_star_self_of_mem hQ, one_apply_eq]
  have hre := congrArg RCLike.re hii
  rw [RCLike.one_re, Matrix.mul_apply, map_sum] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [conjTranspose_apply, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- If row `i` of a unitary matrix `Q` satisfies `RCLike.re (Q i i) = 1`, then `Q i i = 1` and
`Q i j = 0` for every `j ≠ i`. -/
private theorem apply_eq_of_mem_unitaryGroup_of_re_diag_eq_one [DecidableEq ι] {Q : Matrix ι ι 𝕜}
    (hQ : Q ∈ unitaryGroup ι 𝕜) {i : ι} (hre : RCLike.re (Q i i) = 1) :
    Q i i = 1 ∧ ∀ j, j ≠ i → Q i j = 0 := by
  have hrow := sum_norm_sq_row_of_mem_unitaryGroup hQ i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), RCLike.norm_sq_eq_def, hre] at hrow
  have hrest_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i, ‖Q i j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have him_sq_nonneg : 0 ≤ RCLike.im (Q i i) * RCLike.im (Q i i) := mul_self_nonneg _
  have him0 : RCLike.im (Q i i) = 0 :=
    mul_self_eq_zero.mp (by linarith)
  have hrest0 : ∑ j ∈ Finset.univ.erase i, ‖Q i j‖ ^ 2 = 0 := by linarith
  refine ⟨RCLike.ext (by simp [hre]) (by simp [him0]), fun j hj ↦ ?_⟩
  have hsq0 : ‖Q i j‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg ‖Q i k‖)).mp hrest0 j
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- Conjugating a nonnegative real diagonal matrix by `M` produces a positive-semidefinite matrix.
-/
private theorem posSemidef_mul_diagonal_ofReal_conjTranspose [DecidableEq ι] (M : Matrix ι ι 𝕜)
    (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (M * diagonal (fun i ↦ (d i : 𝕜)) * Mᴴ).PosSemidef := by
  have hD : (diagonal fun i ↦ (d i : 𝕜)).PosSemidef :=
    PosSemidef.diagonal fun i ↦ RCLike.ofReal_nonneg.mpr (hd i)
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (by
      rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        hD.isHermitian.eq, Matrix.mul_assoc])
    fun x ↦ ?_
  simpa only [star_mulVec, dotProduct_mulVec, vecMul_vecMul, conjTranspose_conjTranspose] using
    hD.dotProduct_mulVec_nonneg (Mᴴ *ᵥ x)

/-- `Fin n` core of `norm_trace_le_traceNorm`. -/
private theorem norm_trace_le_traceNorm_fin {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) :
    ‖A.trace‖ ≤ A.kyFanTraceNorm := by
  obtain ⟨U, V, hA⟩ := exists_unitary_mul_diagonal_mul_unitary A
  let Q : unitaryGroup (Fin n) 𝕜 := V * U
  have hcycle : A.trace = ∑ i : Fin n,
      ((toEuclideanLin A).singularValues i : 𝕜) * (Q : Matrix (Fin n) (Fin n) 𝕜) i i := by
    have htr : A.trace =
        (diagonal (fun i : Fin n ↦ ((toEuclideanLin A).singularValues i : 𝕜)) *
          (Q : Matrix (Fin n) (Fin n) 𝕜)).trace := by
      conv_lhs => rw [hA]
      rw [Matrix.mul_assoc, trace_mul_comm (U : Matrix (Fin n) (Fin n) 𝕜), Matrix.mul_assoc]
      rfl
    rw [htr, trace]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [diagonal_mul]
  rw [hcycle, traceNorm_eq_sum_singularValues_fin]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hrow := sum_norm_sq_row_of_mem_unitaryGroup Q.2 i
  have hsq : ‖(Q : Matrix (Fin n) (Fin n) 𝕜) i i‖ ^ 2 ≤ 1 := by
    rw [← hrow]
    exact Finset.single_le_sum
      (f := fun j : Fin n ↦ ‖(Q : Matrix (Fin n) (Fin n) 𝕜) i j‖ ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hnorm : ‖(Q : Matrix (Fin n) (Fin n) 𝕜) i i‖ ≤ 1 := by
    nlinarith [norm_nonneg ((Q : Matrix (Fin n) (Fin n) 𝕜) i i)]
  rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg ((toEuclideanLin A).singularValues_nonneg i)]
  exact mul_le_of_le_one_right ((toEuclideanLin A).singularValues_nonneg i) hnorm

/-- The norm of the trace of any square matrix is bounded above by its trace norm:
`‖A.trace‖ ≤ A.kyFanTraceNorm`. -/
theorem norm_trace_le_traceNorm (A : Matrix ι ι 𝕜) : ‖A.trace‖ ≤ A.kyFanTraceNorm := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have htr : (A.submatrix e.symm e.symm).trace = A.trace := by
    simp only [trace, diag_apply, submatrix_apply]
    exact Equiv.sum_comp e.symm fun i ↦ A i i
  rw [← htr, ← traceNorm_submatrix_equiv e.symm e.symm A]
  exact norm_trace_le_traceNorm_fin (A.submatrix e.symm e.symm)

/-- **Variational trace inequality**: `RCLike.re A.trace ≤ A.kyFanTraceNorm` for every square
matrix `A`. -/
theorem re_trace_le_traceNorm (A : Matrix ι ι 𝕜) : RCLike.re A.trace ≤ A.kyFanTraceNorm :=
  (RCLike.re_le_norm A.trace).trans (norm_trace_le_traceNorm A)

/-- Real specialization of the variational trace inequality: `A.trace ≤ A.kyFanTraceNorm`. -/
theorem trace_le_traceNorm (A : Matrix ι ι ℝ) : A.trace ≤ A.kyFanTraceNorm :=
  re_trace_le_traceNorm A

/-- For any unitary matrix `P ∈ unitaryGroup ι 𝕜`, `RCLike.re (P * A).trace ≤ A.kyFanTraceNorm`. -/
theorem re_trace_unitary_mul_le_traceNorm [DecidableEq ι] (A : Matrix ι ι 𝕜) {P : Matrix ι ι 𝕜}
    (hP : P ∈ unitaryGroup ι 𝕜) : RCLike.re (P * A).trace ≤ A.kyFanTraceNorm := by
  calc RCLike.re (P * A).trace ≤ (P * A).kyFanTraceNorm := re_trace_le_traceNorm (P * A)
    _ = A.kyFanTraceNorm := traceNorm_unitary_mul ⟨P, hP⟩ A

/-- For any real orthogonal matrix `P ∈ orthogonalGroup ι ℝ`, `(P * A).trace ≤ A.kyFanTraceNorm`. -/
theorem trace_orthogonal_mul_le_traceNorm [DecidableEq ι] (A : Matrix ι ι ℝ) {P : Matrix ι ι ℝ}
    (hP : P ∈ orthogonalGroup ι ℝ) : (P * A).trace ≤ A.kyFanTraceNorm :=
  re_trace_unitary_mul_le_traceNorm A hP

/-- `Fin n` core of `posSemidef_iff_re_trace_eq_traceNorm`: if
`RCLike.re A.trace = A.kyFanTraceNorm`, then `A` is positive semidefinite. -/
private theorem posSemidef_of_re_trace_eq_traceNorm_fin {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}
    (h : RCLike.re A.trace = A.kyFanTraceNorm) : A.PosSemidef := by
  obtain ⟨U, V, hA⟩ := exists_unitary_mul_diagonal_mul_unitary A
  let σ : Fin n → ℝ := fun i ↦ (toEuclideanLin A).singularValues i
  let D : Matrix (Fin n) (Fin n) 𝕜 := diagonal fun i ↦ (σ i : 𝕜)
  let Q : unitaryGroup (Fin n) 𝕜 := V * U
  have htr :
      RCLike.re A.trace = ∑ i : Fin n, σ i * RCLike.re ((Q : Matrix (Fin n) (Fin n) 𝕜) i i) := by
    have hcycle : A.trace = (D * (Q : Matrix (Fin n) (Fin n) 𝕜)).trace := by
      rw [hA, Matrix.mul_assoc, trace_mul_comm (U : Matrix (Fin n) (Fin n) 𝕜), Matrix.mul_assoc]
      rfl
    rw [hcycle, trace, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [D, diagonal_mul]
  have hsum : ∑ i : Fin n, σ i * (1 - RCLike.re ((Q : Matrix (Fin n) (Fin n) 𝕜) i i)) = 0 := by
    have htn : A.kyFanTraceNorm = ∑ i : Fin n, σ i := traceNorm_eq_sum_singularValues_fin A
    have hsub : ∑ i : Fin n, σ i * (1 - RCLike.re ((Q : Matrix (Fin n) (Fin n) 𝕜) i i)) =
        (∑ i : Fin n, σ i) -
          ∑ i : Fin n, σ i * RCLike.re ((Q : Matrix (Fin n) (Fin n) 𝕜) i i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsub, ← htn, ← htr, h, sub_self]
  have hle_one (i : Fin n) : RCLike.re ((Q : Matrix (Fin n) (Fin n) 𝕜) i i) ≤ 1 := by
    have hrow := sum_norm_sq_row_of_mem_unitaryGroup Q.2 i
    have hsq : ‖(Q : Matrix (Fin n) (Fin n) 𝕜) i i‖ ^ 2 ≤ 1 := by
      rw [← hrow]
      exact Finset.single_le_sum
        (f := fun j : Fin n ↦ ‖(Q : Matrix (Fin n) (Fin n) 𝕜) i j‖ ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hnorm : ‖(Q : Matrix (Fin n) (Fin n) 𝕜) i i‖ ≤ 1 := by
      nlinarith [norm_nonneg ((Q : Matrix (Fin n) (Fin n) 𝕜) i i)]
    exact (RCLike.re_le_norm _).trans hnorm
  have hterm0 : ∀ i : Fin n,
      σ i * (1 - RCLike.re ((Q : Matrix (Fin n) (Fin n) 𝕜) i i)) = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k : Fin n ↦ fun _ ↦
      mul_nonneg ((toEuclideanLin A).singularValues_nonneg k) (sub_nonneg.mpr (hle_one k)))).mp
      hsum i (Finset.mem_univ i)
  have hDQ : D * (Q : Matrix (Fin n) (Fin n) 𝕜) = D := by
    ext i j
    rw [diagonal_mul]
    rcases eq_or_ne (σ i) 0 with hσ | hσ
    · simp [D, diagonal_apply, hσ]
    · have h1 : 1 - RCLike.re ((Q : Matrix (Fin n) (Fin n) 𝕜) i i) = 0 :=
        (mul_eq_zero.mp (hterm0 i)).resolve_left hσ
      obtain ⟨hqii, hqij⟩ := apply_eq_of_mem_unitaryGroup_of_re_diag_eq_one Q.2
        (sub_eq_zero.mp h1).symm
      rcases eq_or_ne j i with rfl | hij
      · simp [D, hqii]
      · simp [D, hij.symm, hqij j hij]
  have hDV : D * (V : Matrix (Fin n) (Fin n) 𝕜) = D * (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
    calc D * (V : Matrix (Fin n) (Fin n) 𝕜)
        = D * (V : Matrix (Fin n) (Fin n) 𝕜) *
            ((U : Matrix (Fin n) (Fin n) 𝕜) * star (U : Matrix (Fin n) (Fin n) 𝕜)) := by
          rw [Unitary.mul_star_self_of_mem U.2, Matrix.mul_one]
      _ = (D * (Q : Matrix (Fin n) (Fin n) 𝕜)) * (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
          simp only [Q, Submonoid.coe_mul, star_eq_conjTranspose, Matrix.mul_assoc]
      _ = D * (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by rw [hDQ]
  have hA_psd_form : A = (U : Matrix (Fin n) (Fin n) 𝕜) * D *
      (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
    calc A = (U : Matrix (Fin n) (Fin n) 𝕜) * (D * (V : Matrix (Fin n) (Fin n) 𝕜)) := by
          rw [hA, Matrix.mul_assoc]
      _ = (U : Matrix (Fin n) (Fin n) 𝕜) * D * (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
          rw [hDV, Matrix.mul_assoc]
  rw [hA_psd_form]
  exact posSemidef_mul_diagonal_ofReal_conjTranspose (U : Matrix (Fin n) (Fin n) 𝕜) σ
    fun i ↦ (toEuclideanLin A).singularValues_nonneg i

/-- **Positive-semidefinite trace equality characterization**: a square matrix `A : Matrix ι ι 𝕜`
(`𝕜` satisfying `RCLike 𝕜`, e.g. `ℂ` with `ComplexOrder` or `ℝ`) is positive semidefinite if and
only if `RCLike.re A.trace = A.kyFanTraceNorm`. -/
theorem posSemidef_iff_re_trace_eq_traceNorm {A : Matrix ι ι 𝕜} :
    A.PosSemidef ↔ RCLike.re A.trace = A.kyFanTraceNorm := by
  refine ⟨fun hA ↦ hA.traceNorm_eq_re_trace.symm, fun h ↦ ?_⟩
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  rw [← posSemidef_submatrix_equiv e.symm]
  refine posSemidef_of_re_trace_eq_traceNorm_fin ?_
  have htr : (A.submatrix e.symm e.symm).trace = A.trace := by
    simp only [trace, diag_apply, submatrix_apply]
    exact Equiv.sum_comp e.symm fun i ↦ A i i
  rw [htr, traceNorm_submatrix_equiv, h]

/-- **Real positive-semidefinite trace equality characterization**: a real square matrix
`A : Matrix ι ι ℝ` is positive semidefinite if and only if `A.trace = A.kyFanTraceNorm`. -/
theorem posSemidef_iff_trace_eq_traceNorm {A : Matrix ι ι ℝ} :
    A.PosSemidef ↔ A.trace = A.kyFanTraceNorm :=
  posSemidef_iff_re_trace_eq_traceNorm

end VariationalTrace

/-! ### 4. Polar unitary positivization and the Day–So singular-value equality theorem -/

section DaySo

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- `Fin n` core of `exists_unitary_mul_posSemidef`. -/
private theorem exists_unitary_mul_posSemidef_fin {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) :
    ∃ P : unitaryGroup (Fin n) 𝕜, ((P : Matrix (Fin n) (Fin n) 𝕜) * A).PosSemidef := by
  obtain ⟨U, V, hA⟩ := exists_unitary_mul_diagonal_mul_unitary A
  refine ⟨star (U * V), ?_⟩
  have heq :
      ((star (U * V) : unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) * A =
        (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ *
          diagonal (fun i : Fin n ↦ ((toEuclideanLin A).singularValues i : 𝕜)) *
          (V : Matrix (Fin n) (Fin n) 𝕜)ᴴᴴ := by
    calc ((star (U * V) : unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) * A
        = star (V : Matrix (Fin n) (Fin n) 𝕜) *
            (star (U : Matrix (Fin n) (Fin n) 𝕜) * (U : Matrix (Fin n) (Fin n) 𝕜)) *
            diagonal (fun i : Fin n ↦ ((toEuclideanLin A).singularValues i : 𝕜)) *
            (V : Matrix (Fin n) (Fin n) 𝕜) := by
          conv_lhs => rw [hA]
          simp only [star_mul, Submonoid.coe_mul, Unitary.coe_star, Matrix.mul_assoc]
      _ = (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ *
            diagonal (fun i : Fin n ↦ ((toEuclideanLin A).singularValues i : 𝕜)) *
            (V : Matrix (Fin n) (Fin n) 𝕜)ᴴᴴ := by
          rw [Unitary.star_mul_self_of_mem U.2, Matrix.mul_one, star_eq_conjTranspose,
            conjTranspose_conjTranspose]
  rw [heq]
  exact posSemidef_mul_diagonal_ofReal_conjTranspose (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ
    (fun i ↦ (toEuclideanLin A).singularValues i)
    (fun i ↦ (toEuclideanLin A).singularValues_nonneg i)

/-- **Left polar positivization**: for every square matrix `A : Matrix ι ι 𝕜`, there exists a
unitary matrix `P ∈ unitaryGroup ι 𝕜` such that `P * A` is positive semidefinite. -/
theorem exists_unitary_mul_posSemidef (A : Matrix ι ι 𝕜) :
    ∃ P ∈ unitaryGroup ι 𝕜, (P * A).PosSemidef := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨P₀, hP₀A⟩ := exists_unitary_mul_posSemidef_fin (A.submatrix e.symm e.symm)
  let P : Matrix ι ι 𝕜 :=
    (P₀ : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) 𝕜).submatrix e e
  have hP_mem : P ∈ unitaryGroup ι 𝕜 := submatrix_equiv_mem_unitary.mpr P₀.2
  refine ⟨P, hP_mem, ?_⟩
  have hmul : P * A =
      ((P₀ : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) 𝕜) *
        A.submatrix e.symm e.symm).submatrix e e := by
    have hAe : (A.submatrix e.symm e.symm).submatrix e e = A := by simp
    dsimp only [P]
    conv_lhs => rw [← hAe]
    rw [submatrix_mul_equiv]
  rw [hmul]
  exact hP₀A.submatrix e

/-- **Real orthogonal left polar positivization**: for every real square matrix `A`, there exists
an orthogonal matrix `P ∈ orthogonalGroup ι ℝ` such that `P * A` is positive semidefinite. -/
theorem exists_orthogonal_mul_posSemidef (A : Matrix ι ι ℝ) :
    ∃ P ∈ orthogonalGroup ι ℝ, (P * A).PosSemidef :=
  exists_unitary_mul_posSemidef A

/-- **Hermitian polar involution**: for every Hermitian matrix `C : Matrix ι ι 𝕜`, there exists a
simultaneously Hermitian and unitary matrix `P ∈ unitaryGroup ι 𝕜` such that `P * C` is positive
semidefinite. -/
theorem IsHermitian.exists_isHermitian_unitary_mul_posSemidef {C : Matrix ι ι 𝕜}
    (hC : C.IsHermitian) :
    ∃ P ∈ unitaryGroup ι 𝕜, P.IsHermitian ∧ (P * C).PosSemidef := by
  let U := hC.eigenvectorUnitary
  let s : ι → 𝕜 := fun i ↦ if 0 ≤ hC.eigenvalues i then 1 else -1
  have hs_self : ∀ i, star (s i) = s i := by
    intro i
    dsimp only [s]
    split_ifs <;> simp
  have hs_sq : ∀ i, s i * s i = 1 := by
    intro i
    dsimp only [s]
    split_ifs <;> simp
  have hS_unitary : diagonal s ∈ unitaryGroup ι 𝕜 := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose]
    have hstar : star s = s := funext hs_self
    rw [hstar, diagonal_mul_diagonal]
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [hs_sq i]
    · simp [hij]
  let S : unitaryGroup ι 𝕜 := ⟨diagonal s, hS_unitary⟩
  let P_u : unitaryGroup ι 𝕜 := U * S * star U
  refine ⟨(P_u : Matrix ι ι 𝕜), P_u.2, ?_, ?_⟩
  · have hSHerm : (diagonal s).IsHermitian := by
      rw [IsHermitian, diagonal_conjTranspose]
      congr 1
      exact funext hs_self
    have hPexp : (P_u : Matrix ι ι 𝕜) =
        (U : Matrix ι ι 𝕜) * diagonal s * (U : Matrix ι ι 𝕜)ᴴ := by
      simp [P_u, S, star_eq_conjTranspose]
    rw [hPexp, IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hSHerm.eq, Matrix.mul_assoc]
  · have hPC : (P_u : Matrix ι ι 𝕜) * C =
        (U : Matrix ι ι 𝕜) * diagonal (fun i ↦ ((|hC.eigenvalues i| : ℝ) : 𝕜)) *
          (U : Matrix ι ι 𝕜)ᴴ := by
      have hCspec := hC.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hCspec
      conv_lhs => rw [hCspec]
      have hmid : diagonal s * diagonal (RCLike.ofReal ∘ hC.eigenvalues) =
          diagonal (fun i ↦ ((|hC.eigenvalues i| : ℝ) : 𝕜)) := by
        rw [diagonal_mul_diagonal]
        congr 1
        ext i
        dsimp only [s, Function.comp_apply]
        split_ifs with hi
        · rw [one_mul, abs_of_nonneg hi]
        · push Not at hi
          rw [neg_one_mul, abs_of_neg hi, RCLike.ofReal_neg]
      calc (P_u : Matrix ι ι 𝕜) *
              ((U : Matrix ι ι 𝕜) * diagonal (RCLike.ofReal ∘ hC.eigenvalues) *
                star (U : Matrix ι ι 𝕜))
          = (U : Matrix ι ι 𝕜) * diagonal s *
              (star (U : Matrix ι ι 𝕜) * (U : Matrix ι ι 𝕜)) *
              diagonal (RCLike.ofReal ∘ hC.eigenvalues) * star (U : Matrix ι ι 𝕜) := by
            simp only [P_u, S, Submonoid.coe_mul, Unitary.coe_star, Matrix.mul_assoc]
        _ = (U : Matrix ι ι 𝕜) *
              (diagonal s * diagonal (RCLike.ofReal ∘ hC.eigenvalues)) *
              (U : Matrix ι ι 𝕜)ᴴ := by
            rw [Unitary.star_mul_self_of_mem U.2, Matrix.mul_one, star_eq_conjTranspose]
            simp only [Matrix.mul_assoc]
        _ = (U : Matrix ι ι 𝕜) * diagonal (fun i ↦ ((|hC.eigenvalues i| : ℝ) : 𝕜)) *
              (U : Matrix ι ι 𝕜)ᴴ := by
            rw [hmid]
    rw [hPC]
    exact posSemidef_mul_diagonal_ofReal_conjTranspose (U : Matrix ι ι 𝕜)
      (fun i ↦ |hC.eigenvalues i|) (fun i ↦ abs_nonneg _)

/-- **Real symmetric orthogonal polar involution**: for every real symmetric matrix `C`, there
exists a simultaneously symmetric and orthogonal matrix `P ∈ orthogonalGroup ι ℝ` such that `P * C`
is positive semidefinite. -/
theorem IsSymm.exists_isSymm_orthogonal_mul_posSemidef {C : Matrix ι ι ℝ} (hC : C.IsSymm) :
    ∃ P ∈ orthogonalGroup ι ℝ, P.IsSymm ∧ (P * C).PosSemidef := by
  obtain ⟨P, hP, hPHerm, hPC⟩ :=
    (isHermitian_iff_isSymm.mpr hC).exists_isHermitian_unitary_mul_posSemidef
  exact ⟨P, hP, hPHerm.isSymm, hPC⟩

/-- Core trace-sandwich step for Day–So: if `P ∈ unitaryGroup ι 𝕜` makes `P * (A + B)` positive
semidefinite and `(A + B).kyFanTraceNorm = A.kyFanTraceNorm + B.kyFanTraceNorm`, then both `P * A`
and `P * B` are positive semidefinite. -/
private theorem posSemidef_mul_of_posSemidef_mul_add_of_traceNorm_add_eq {A B P : Matrix ι ι 𝕜}
    (hP : P ∈ unitaryGroup ι 𝕜) (hPAB : (P * (A + B)).PosSemidef)
    (heq : (A + B).kyFanTraceNorm = A.kyFanTraceNorm + B.kyFanTraceNorm) :
    (P * A).PosSemidef ∧ (P * B).PosSemidef := by
  let Pu : unitaryGroup ι 𝕜 := ⟨P, hP⟩
  have hsum : RCLike.re (P * A).trace + RCLike.re (P * B).trace =
      (P * A).kyFanTraceNorm + (P * B).kyFanTraceNorm := by
    calc RCLike.re (P * A).trace + RCLike.re (P * B).trace
        = RCLike.re (P * (A + B)).trace := by
          rw [mul_add, trace_add, map_add]
      _ = (P * (A + B)).kyFanTraceNorm := hPAB.traceNorm_eq_re_trace.symm
      _ = (A + B).kyFanTraceNorm := traceNorm_unitary_mul Pu (A + B)
      _ = A.kyFanTraceNorm + B.kyFanTraceNorm := heq
      _ = (P * A).kyFanTraceNorm + (P * B).kyFanTraceNorm := by
          rw [← traceNorm_unitary_mul Pu A, ← traceNorm_unitary_mul Pu B]
  have hleA : RCLike.re (P * A).trace ≤ (P * A).kyFanTraceNorm := re_trace_le_traceNorm (P * A)
  have hleB : RCLike.re (P * B).trace ≤ (P * B).kyFanTraceNorm := re_trace_le_traceNorm (P * B)
  exact ⟨posSemidef_iff_re_trace_eq_traceNorm.mpr (by linarith),
    posSemidef_iff_re_trace_eq_traceNorm.mpr (by linarith)⟩

/-- **Day–So singular-value triangle equality theorem** (unitary form over `RCLike 𝕜`, covering both
`ℂ` and `ℝ`): `(A + B).kyFanTraceNorm = A.kyFanTraceNorm + B.kyFanTraceNorm` holds if and only if
there exists a unitary matrix `P ∈ unitaryGroup ι 𝕜` such that both `P * A` and `P * B` are
positive semidefinite. -/
theorem traceNorm_add_eq_iff_exists_unitary_posSemidef (A B : Matrix ι ι 𝕜) :
    (A + B).kyFanTraceNorm = A.kyFanTraceNorm + B.kyFanTraceNorm ↔
      ∃ P ∈ unitaryGroup ι 𝕜, (P * A).PosSemidef ∧ (P * B).PosSemidef := by
  constructor
  · intro heq
    obtain ⟨P, hP, hPAB⟩ := exists_unitary_mul_posSemidef (A + B)
    exact ⟨P, hP, posSemidef_mul_of_posSemidef_mul_add_of_traceNorm_add_eq hP hPAB heq⟩
  · rintro ⟨P, hP, hPA, hPB⟩
    let Pu : unitaryGroup ι 𝕜 := ⟨P, hP⟩
    have hPAB : (P * (A + B)).PosSemidef := by
      rw [mul_add]
      exact hPA.add hPB
    calc (A + B).kyFanTraceNorm
        = (P * (A + B)).kyFanTraceNorm := (traceNorm_unitary_mul Pu (A + B)).symm
      _ = RCLike.re (P * (A + B)).trace := hPAB.traceNorm_eq_re_trace
      _ = RCLike.re (P * A).trace + RCLike.re (P * B).trace := by
          rw [mul_add, trace_add, map_add]
      _ = (P * A).kyFanTraceNorm + (P * B).kyFanTraceNorm := by
          rw [← hPA.traceNorm_eq_re_trace, ← hPB.traceNorm_eq_re_trace]
      _ = A.kyFanTraceNorm + B.kyFanTraceNorm := by
          rw [traceNorm_unitary_mul Pu A, traceNorm_unitary_mul Pu B]

/-- **Day–So singular-value triangle equality theorem** in `Fin n` singular-value sum form over
`RCLike 𝕜`. -/
theorem sum_singularValues_add_eq_iff_exists_unitary_posSemidef {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) 𝕜) :
    ∑ i : Fin n, (toEuclideanLin (A + B)).singularValues i =
      ∑ i : Fin n, (toEuclideanLin A).singularValues i +
        ∑ i : Fin n, (toEuclideanLin B).singularValues i ↔
      ∃ P ∈ unitaryGroup (Fin n) 𝕜, (P * A).PosSemidef ∧ (P * B).PosSemidef := by
  simpa only [← traceNorm_eq_sum_singularValues_fin] using
    traceNorm_add_eq_iff_exists_unitary_posSemidef A B

/-- **Day–So singular-value triangle equality theorem** (real orthogonal form): for real `ι × ι`
matrices `A, B`, `(A + B).kyFanTraceNorm = A.kyFanTraceNorm + B.kyFanTraceNorm` holds if and only if
there exists a real orthogonal matrix `P ∈ orthogonalGroup ι ℝ` such that both `P * A` and `P * B`
are positive semidefinite. -/
theorem traceNorm_add_eq_iff_exists_orthogonal_posSemidef (A B : Matrix ι ι ℝ) :
    (A + B).kyFanTraceNorm = A.kyFanTraceNorm + B.kyFanTraceNorm ↔
      ∃ P ∈ orthogonalGroup ι ℝ, (P * A).PosSemidef ∧ (P * B).PosSemidef :=
  traceNorm_add_eq_iff_exists_unitary_posSemidef A B

/-- **Day–So singular-value triangle equality theorem** in `Fin n` singular-value sum form over `ℝ`
with real orthogonal multiplier `P ∈ orthogonalGroup (Fin n) ℝ`. -/
theorem sum_singularValues_add_eq_iff_exists_orthogonal_posSemidef {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i : Fin n, (toEuclideanLin (A + B)).singularValues i =
      ∑ i : Fin n, (toEuclideanLin A).singularValues i +
        ∑ i : Fin n, (toEuclideanLin B).singularValues i ↔
      ∃ P ∈ orthogonalGroup (Fin n) ℝ, (P * A).PosSemidef ∧ (P * B).PosSemidef :=
  sum_singularValues_add_eq_iff_exists_unitary_posSemidef A B

/-- **Hermitian-unitary refinement of the Day–So theorem**: when `A + B` is Hermitian and
`(A + B).kyFanTraceNorm = A.kyFanTraceNorm + B.kyFanTraceNorm`, there exists a simultaneously
Hermitian and unitary matrix `P ∈ unitaryGroup ι 𝕜` such that `P * (A + B)`, `P * A`, and `P * B`
are all positive semidefinite. -/
theorem IsHermitian.exists_isHermitian_unitary_posSemidef_of_traceNorm_add_eq {A B : Matrix ι ι 𝕜}
    (hAB : (A + B).IsHermitian)
    (heq : (A + B).kyFanTraceNorm = A.kyFanTraceNorm + B.kyFanTraceNorm) :
    ∃ P ∈ unitaryGroup ι 𝕜, P.IsHermitian ∧ (P * (A + B)).PosSemidef ∧
      (P * A).PosSemidef ∧ (P * B).PosSemidef := by
  obtain ⟨P, hP, hPHerm, hPAB⟩ := hAB.exists_isHermitian_unitary_mul_posSemidef
  obtain ⟨hPA, hPB⟩ := posSemidef_mul_of_posSemidef_mul_add_of_traceNorm_add_eq hP hPAB heq
  exact ⟨P, hP, hPHerm, hPAB, hPA, hPB⟩

/-- **Symmetric-orthogonal refinement of the Day–So theorem**: when `A + B` is real symmetric and
`(A + B).kyFanTraceNorm = A.kyFanTraceNorm + B.kyFanTraceNorm`, there exists a simultaneously
symmetric and orthogonal matrix `P ∈ orthogonalGroup ι ℝ` such that `P * (A + B)`, `P * A`, and
`P * B` are all positive semidefinite. -/
theorem IsSymm.exists_isSymm_orthogonal_posSemidef_of_traceNorm_add_eq {A B : Matrix ι ι ℝ}
    (hAB : (A + B).IsSymm) (heq : (A + B).kyFanTraceNorm = A.kyFanTraceNorm + B.kyFanTraceNorm) :
    ∃ P ∈ orthogonalGroup ι ℝ, P.IsSymm ∧ (P * (A + B)).PosSemidef ∧
      (P * A).PosSemidef ∧ (P * B).PosSemidef := by
  obtain ⟨P, hP, hPHerm, hPAB, hPA, hPB⟩ :=
    (isHermitian_iff_isSymm.mpr hAB).exists_isHermitian_unitary_posSemidef_of_traceNorm_add_eq heq
  exact ⟨P, hP, hPHerm.isSymm, hPAB, hPA, hPB⟩

end DaySo

/-! ### 5. Concrete `2 × 2` benchmarks and strict-inequality separation witnesses -/

section Witnesses

/-- Benchmark check: the trace norm of the `2 × 2` real identity matrix is `2`. -/
theorem traceNorm_one_fin_two : (1 : Matrix (Fin 2) (Fin 2) ℝ).kyFanTraceNorm = 2 := by
  simp

/-- Indefinite equality witness on `2 × 2` real matrices: `diagonal ![1, -2]` and
`diagonal ![3, -1]` are neither positive semidefinite nor negative semidefinite, yet achieve
trace-norm additivity `(A + B).kyFanTraceNorm = A.kyFanTraceNorm + B.kyFanTraceNorm = 7`. -/
theorem traceNorm_add_eq_indefinite_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -2]
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, -1]
    ¬ A.PosSemidef ∧ ¬ B.PosSemidef ∧
      (A + B).kyFanTraceNorm = A.kyFanTraceNorm + B.kyFanTraceNorm ∧
      (A + B).kyFanTraceNorm = 7 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [posSemidef_diagonal_iff]
    intro h
    have h1 := h 1
    norm_num at h1
  · rw [posSemidef_diagonal_iff]
    intro h
    have h1 := h 1
    norm_num at h1
  · rw [diagonal_add, traceNorm_diagonal, traceNorm_diagonal, traceNorm_diagonal]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · rw [diagonal_add, traceNorm_diagonal]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num

/-- Strict triangle-inequality witness on `2 × 2` real matrices: for `A = diagonal ![1, 0]` and
`B = diagonal ![-1, 1]`, `(A + B).kyFanTraceNorm = 1 < 3 = A.kyFanTraceNorm + B.kyFanTraceNorm`. -/
theorem traceNorm_add_lt_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-1, 1]
    (A + B).kyFanTraceNorm < A.kyFanTraceNorm + B.kyFanTraceNorm := by
  dsimp only
  rw [diagonal_add, traceNorm_diagonal, traceNorm_diagonal, traceNorm_diagonal]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

end Witnesses

end Matrix
