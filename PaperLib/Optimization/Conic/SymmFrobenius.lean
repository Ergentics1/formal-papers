module

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Frobenius Symmetric Matrix Hilbert Space and Positive Semidefinite Trace Orthogonality

This module constructs the finite-dimensional real Hilbert space `Matrix.SymmFrobenius n` of
symmetric `n × n` real matrices $\mathbb{S}^n = \{X \in \mathbb{R}^{n \times n} : X^\top = X\}$
equipped with the Frobenius inner product $\langle X, Y \rangle_F = \mathrm{tr}(X Y)$ and Frobenius
norm $\lVert X \rVert_F = \sqrt{\mathrm{tr}(X^2)}$, together with product orthogonality and
Fejér's trace characterization of positive semidefinite matrices (re-exporting
`Matrix.PosSemidef.trace_mul_nonneg` and `Matrix.PosSemidef.trace_mul_eq_zero_iff` from
`CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace`).

## Main declarations

- `Matrix.SymmFrobenius`, `Matrix.SymmFrobenius.toMatrix`, `Matrix.SymmFrobenius.ofIsSymm`,
  `Matrix.SymmFrobenius.outerSelf`, `Matrix.SymmFrobenius.symmSingle`.
- `Matrix.SymmFrobenius.inner_eq_trace_mul`, `Matrix.SymmFrobenius.inner_eq_sum`,
  `Matrix.SymmFrobenius.norm_sq_eq_trace_sq`, `Matrix.SymmFrobenius.norm_sq_eq_sum_sq`.
- `Matrix.IsSymm.mul_eq_zero_comm`, `Matrix.PosSemidef.mul_eq_zero_comm`,
  `Matrix.IsSymm.posSemidef_iff_forall_trace_mul_nonneg`.
-/

@[expose] public section

namespace Matrix

/-! ### Frobenius symmetric matrix space -/

/-- The real vector space of symmetric `n × n` matrices $\mathbb{S}^n = \{X \in \mathbb{R}^{n \times
n} : X^\top = X\}$, equipped (when `[Fintype n]`) with the Frobenius inner product
`inner ℝ X Y = (X.toMatrix * Y.toMatrix).trace` and Frobenius norm
`‖X‖ = √(X.toMatrix * X.toMatrix).trace`. -/
structure SymmFrobenius (n : Type*) where
  /-- Underlying element of the self-adjoint (`ℝ`-symmetric) matrix submodule. -/
  toSubmodule : selfAdjoint.submodule ℝ (Matrix n n ℝ)

namespace SymmFrobenius

section Algebraic
variable {n : Type*}

/-- `Matrix.SymmFrobenius.toSubmodule` is injective. -/
theorem toSubmodule_injective : Function.Injective (toSubmodule (n := n)) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h

/-- Zero symmetric matrix in `Matrix.SymmFrobenius n`. -/
instance instZero : Zero (SymmFrobenius n) := ⟨⟨0⟩⟩

/-- Entrywise addition on `Matrix.SymmFrobenius n`. -/
instance instAdd : Add (SymmFrobenius n) := ⟨fun X Y ↦ ⟨X.toSubmodule + Y.toSubmodule⟩⟩

/-- Entrywise negation on `Matrix.SymmFrobenius n`. -/
instance instNeg : Neg (SymmFrobenius n) := ⟨fun X ↦ ⟨-X.toSubmodule⟩⟩

/-- Entrywise subtraction on `Matrix.SymmFrobenius n`. -/
instance instSub : Sub (SymmFrobenius n) := ⟨fun X Y ↦ ⟨X.toSubmodule - Y.toSubmodule⟩⟩

/-- Natural-number scalar multiplication on `Matrix.SymmFrobenius n`. -/
instance instSMulNat : SMul ℕ (SymmFrobenius n) := ⟨fun k X ↦ ⟨k • X.toSubmodule⟩⟩

/-- Integer scalar multiplication on `Matrix.SymmFrobenius n`. -/
instance instSMulInt : SMul ℤ (SymmFrobenius n) := ⟨fun k X ↦ ⟨k • X.toSubmodule⟩⟩

/-- Real scalar multiplication on `Matrix.SymmFrobenius n`. -/
instance instSMulReal : SMul ℝ (SymmFrobenius n) := ⟨fun r X ↦ ⟨r • X.toSubmodule⟩⟩

/-- Additive commutative group structure on `Matrix.SymmFrobenius n`. -/
instance instAddCommGroup : AddCommGroup (SymmFrobenius n) :=
  Function.Injective.addCommGroup toSubmodule toSubmodule_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real module structure on `Matrix.SymmFrobenius n`. -/
instance instModuleReal : Module ℝ (SymmFrobenius n) :=
  Function.Injective.module ℝ ⟨⟨toSubmodule, rfl⟩, fun _ _ ↦ rfl⟩ toSubmodule_injective
    fun _ _ ↦ rfl

/-- Canonical injective `ℝ`-linear embedding of `Matrix.SymmFrobenius n` into `Matrix n n ℝ`. -/
def toMatrix : SymmFrobenius n →ₗ[ℝ] Matrix n n ℝ where
  toFun X := (X.toSubmodule : Matrix n n ℝ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional formula for `Matrix.SymmFrobenius.toMatrix` as the subtype coercion from
`toSubmodule`. -/
lemma toMatrix_def (X : SymmFrobenius n) : X.toMatrix = (X.toSubmodule : Matrix n n ℝ) := rfl

/-- `Matrix.SymmFrobenius.toMatrix` is injective. -/
theorem toMatrix_injective : Function.Injective (toMatrix (n := n)) :=
  fun _ _ h ↦ toSubmodule_injective (Subtype.ext h)

/-- Two elements of `Matrix.SymmFrobenius n` are equal iff their matrix entries agree. -/
@[ext] theorem ext {X Y : SymmFrobenius n} (h : ∀ i j, X.toMatrix i j = Y.toMatrix i j) :
    X = Y :=
  toMatrix_injective (Matrix.ext h)

/-- Two elements of `Matrix.SymmFrobenius n` are equal iff their underlying matrices are equal. -/
@[simp, grind =] lemma toMatrix_inj {X Y : SymmFrobenius n} :
    X.toMatrix = Y.toMatrix ↔ X = Y :=
  toMatrix_injective.eq_iff

/-- The underlying matrix of `X : Matrix.SymmFrobenius n` vanishes iff `X = 0`. -/
@[simp, grind =] lemma toMatrix_eq_zero_iff {X : SymmFrobenius n} :
    X.toMatrix = 0 ↔ X = 0 :=
  map_eq_zero_iff toMatrix toMatrix_injective

/-- When the index type `n` is empty, `Matrix.SymmFrobenius n` is a subsingleton. -/
instance instSubsingleton [IsEmpty n] : Subsingleton (SymmFrobenius n) :=
  ⟨fun _ _ ↦ ext fun i ↦ isEmptyElim i⟩

/-- For finite `n`, `Matrix.SymmFrobenius n` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensional [Finite n] : FiniteDimensional ℝ (SymmFrobenius n) :=
  FiniteDimensional.of_injective toMatrix toMatrix_injective

/-- Every `X : Matrix.SymmFrobenius n` has Hermitian underlying matrix
(`X.toMatrixᴴ = X.toMatrix`). -/
theorem isHermitian_toMatrix (X : SymmFrobenius n) : X.toMatrix.IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr X.toSubmodule.prop

/-- Every `X : Matrix.SymmFrobenius n` has symmetric underlying matrix
(`X.toMatrixᵀ = X.toMatrix`). -/
theorem isSymm_toMatrix (X : SymmFrobenius n) : X.toMatrix.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp X.isHermitian_toMatrix

/-- The transpose of `X.toMatrix` equals `X.toMatrix`. -/
@[simp, grind =] lemma transpose_toMatrix (X : SymmFrobenius n) : X.toMatrixᵀ = X.toMatrix :=
  X.isSymm_toMatrix

/-- The conjugate transpose of `X.toMatrix` equals `X.toMatrix`. -/
lemma conjTranspose_toMatrix (X : SymmFrobenius n) : X.toMatrixᴴ = X.toMatrix :=
  X.isHermitian_toMatrix

/-- Symmetry of entries `X.toMatrix i j = X.toMatrix j i`. -/
theorem toMatrix_apply_comm (X : SymmFrobenius n) (i j : n) :
    X.toMatrix i j = X.toMatrix j i := by
  conv_lhs => rw [← X.transpose_toMatrix]
  rfl

/-- Bundles a symmetric `n × n` real matrix `(A : Matrix n n ℝ)` (`hA : A.IsSymm`) as an element of
`Matrix.SymmFrobenius n`. -/
def ofIsSymm (A : Matrix n n ℝ) (hA : A.IsSymm) : SymmFrobenius n :=
  ⟨⟨A, Matrix.isHermitian_iff_isSelfAdjoint.mp (Matrix.isHermitian_iff_isSymm.mpr hA)⟩⟩

/-- Definitional formula for `Matrix.SymmFrobenius.ofIsSymm`. -/
lemma ofIsSymm_def (A : Matrix n n ℝ) (hA : A.IsSymm) :
    ofIsSymm A hA =
      ⟨⟨A, Matrix.isHermitian_iff_isSelfAdjoint.mp (Matrix.isHermitian_iff_isSymm.mpr hA)⟩⟩ :=
  rfl

/-- Unbundling `Matrix.SymmFrobenius.ofIsSymm A hA` via `toMatrix` recovers `A`. -/
@[simp, grind =] lemma toMatrix_ofIsSymm (A : Matrix n n ℝ) (hA : A.IsSymm) :
    (ofIsSymm A hA).toMatrix = A := rfl

/-- Rebundling `X.toMatrix` via `Matrix.SymmFrobenius.ofIsSymm` recovers `X`. -/
@[simp, grind =] lemma ofIsSymm_toMatrix (X : SymmFrobenius n) :
    ofIsSymm X.toMatrix X.isSymm_toMatrix = X :=
  toMatrix_injective rfl

/-- Bundling the zero matrix via `Matrix.SymmFrobenius.ofIsSymm` yields `0`. -/
@[simp] lemma ofIsSymm_zero : ofIsSymm (0 : Matrix n n ℝ) Matrix.isSymm_zero = 0 := rfl

/-- `Matrix.SymmFrobenius.ofIsSymm` preserves matrix addition. -/
lemma ofIsSymm_add {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    ofIsSymm (A + B) (hA.add hB) = ofIsSymm A hA + ofIsSymm B hB := rfl

/-- `Matrix.SymmFrobenius.ofIsSymm` preserves matrix negation. -/
lemma ofIsSymm_neg {A : Matrix n n ℝ} (hA : A.IsSymm) :
    ofIsSymm (-A) hA.neg = -ofIsSymm A hA := rfl

/-- `Matrix.SymmFrobenius.ofIsSymm` preserves matrix subtraction. -/
lemma ofIsSymm_sub {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    ofIsSymm (A - B) (hA.sub hB) = ofIsSymm A hA - ofIsSymm B hB := rfl

/-- `Matrix.SymmFrobenius.ofIsSymm` preserves real scalar multiplication. -/
lemma ofIsSymm_smul (r : ℝ) {A : Matrix n n ℝ} (hA : A.IsSymm) :
    ofIsSymm (r • A) (hA.smul r) = r • ofIsSymm A hA := rfl

/-- Rank-one symmetric outer product `v vᵀ ∈ Matrix.SymmFrobenius n` of `v : EuclideanSpace ℝ n`,
with `(outerSelf v).toMatrix i j = v.ofLp i * v.ofLp j`. -/
def outerSelf (v : EuclideanSpace ℝ n) : SymmFrobenius n :=
  ofIsSymm (Matrix.vecMulVec v.ofLp v.ofLp) <| by
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

/-- Definitional matrix formula for `Matrix.SymmFrobenius.outerSelf v`. -/
lemma outerSelf_def (v : EuclideanSpace ℝ n) :
    (outerSelf v).toMatrix = Matrix.vecMulVec v.ofLp v.ofLp := rfl

/-- Underlying matrix of `Matrix.SymmFrobenius.outerSelf v` as `Matrix.vecMulVec v.ofLp v.ofLp`. -/
theorem toMatrix_outerSelf (v : EuclideanSpace ℝ n) :
    (outerSelf v).toMatrix = Matrix.vecMulVec v.ofLp v.ofLp := rfl

/-- Entry `(i, j)` of `Matrix.SymmFrobenius.outerSelf v` equals `v.ofLp i * v.ofLp j`. -/
@[simp, grind =] lemma toMatrix_outerSelf_apply (v : EuclideanSpace ℝ n) (i j : n) :
    (outerSelf v).toMatrix i j = v.ofLp i * v.ofLp j := rfl

/-- The rank-one outer product of `0` is `0`. -/
@[simp] lemma outerSelf_zero : outerSelf (0 : EuclideanSpace ℝ n) = 0 := by
  ext i j; simp

/-- Negating `v` leaves `Matrix.SymmFrobenius.outerSelf v` unchanged. -/
@[simp] lemma outerSelf_neg (v : EuclideanSpace ℝ n) : outerSelf (-v) = outerSelf v := by
  ext i j; simp

/-- Scaling `v` by `r : ℝ` scales `Matrix.SymmFrobenius.outerSelf v` by `r ^ 2`. -/
theorem outerSelf_smul (r : ℝ) (v : EuclideanSpace ℝ n) :
    outerSelf (r • v) = (r ^ 2) • outerSelf v := by
  ext i j
  simp only [toMatrix_outerSelf_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, map_smul,
    Matrix.smul_apply]
  ring

/-- `Matrix.SymmFrobenius.outerSelf v` vanishes if and only if `v = 0`. -/
@[simp] theorem outerSelf_eq_zero_iff {v : EuclideanSpace ℝ n} :
    outerSelf v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun hv ↦ by simp [hv]⟩
  ext i
  have hi : (outerSelf v).toMatrix i i = 0 := by rw [h, map_zero]; rfl
  simpa only [toMatrix_outerSelf_apply, mul_self_eq_zero, WithLp.ofLp_zero, Pi.zero_apply] using hi

/-- Symmetric matrix unit in `Matrix.SymmFrobenius n` equal to the diagonal unit $E_{i i}$ when
`i = j` and to the symmetrized off-diagonal unit $E_{i j} + E_{j i}$ when `i ≠ j`. -/
noncomputable def symmSingle (i j : n) : SymmFrobenius n := by
  classical
  exact ofIsSymm
    (Matrix.of fun k l ↦ if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then (1 : ℝ) else 0)
    (by
      ext k l
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      exact ite_congr (propext ⟨fun h ↦ by tauto, fun h ↦ by tauto⟩) (fun _ ↦ rfl) (fun _ ↦ rfl))

/-- Symmetry `symmSingle i j = symmSingle j i` in the index pair. -/
theorem symmSingle_comm (i j : n) : symmSingle i j = symmSingle j i := by
  classical
  ext k l
  simp only [symmSingle, toMatrix_ofIsSymm, Matrix.of_apply]
  exact ite_congr (propext ⟨fun h ↦ by tauto, fun h ↦ by tauto⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Entry `(k, l)` of `(symmSingle i j).toMatrix` is `1` when `(k, l) ∈ {(i, j), (j, i)}` and `0`
otherwise. -/
lemma toMatrix_symmSingle_apply [DecidableEq n] (i j k l : n) :
    (symmSingle i j).toMatrix k l = if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then 1 else 0 := by
  simp only [symmSingle, toMatrix_ofIsSymm, Matrix.of_apply]
  congr 1

/-- Entry `(i, j)` of `(symmSingle i j).toMatrix` equals `1`. -/
@[simp, grind =] lemma toMatrix_symmSingle_apply_left (i j : n) :
    (symmSingle i j).toMatrix i j = 1 := by
  classical
  simp [toMatrix_symmSingle_apply]

/-- Entry `(j, i)` of `(symmSingle i j).toMatrix` equals `1`. -/
@[simp, grind =] lemma toMatrix_symmSingle_apply_right (i j : n) :
    (symmSingle i j).toMatrix j i = 1 := by
  classical
  simp [toMatrix_symmSingle_apply]

/-- Entry `(k, l)` of `(symmSingle i j).toMatrix` vanishes whenever `(k, l)` differs from both
`(i, j)` and `(j, i)`. -/
lemma toMatrix_symmSingle_apply_of_ne {i j k l : n}
    (h₁ : k ≠ i ∨ l ≠ j) (h₂ : k ≠ j ∨ l ≠ i) :
    (symmSingle i j).toMatrix k l = 0 := by
  classical
  rw [toMatrix_symmSingle_apply, ite_eq_right_iff]
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact False.elim (h₁.elim (fun h ↦ h rfl) (fun h ↦ h rfl))
  · exact False.elim (h₂.elim (fun h ↦ h rfl) (fun h ↦ h rfl))

/-- On the diagonal, `(symmSingle i i).toMatrix` is the standard matrix unit
`Matrix.single i i 1`. -/
theorem toMatrix_symmSingle_self [DecidableEq n] (i : n) :
    (symmSingle i i).toMatrix = Matrix.single i i 1 := by
  ext k l
  rw [toMatrix_symmSingle_apply, Matrix.single_apply]
  exact ite_congr (propext ⟨fun h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩,
    fun ⟨hk, hl⟩ ↦ .inl ⟨hk.symm, hl.symm⟩⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Off the diagonal (`i ≠ j`), `(symmSingle i j).toMatrix` is
`Matrix.single i j 1 + Matrix.single j i 1`. -/
theorem toMatrix_symmSingle_of_ne [DecidableEq n] {i j : n} (hij : i ≠ j) :
    (symmSingle i j).toMatrix = Matrix.single i j 1 + Matrix.single j i 1 := by
  ext k l
  rw [toMatrix_symmSingle_apply, Matrix.add_apply, Matrix.single_apply, Matrix.single_apply]
  by_cases h₁ : k = i ∧ l = j
  · rcases h₁ with ⟨rfl, rfl⟩
    simp [hij]
  · by_cases h₂ : k = j ∧ l = i
    · rcases h₂ with ⟨rfl, rfl⟩
      simp [hij, hij.symm]
    · have h₁' : ¬ (i = k ∧ j = l) := fun ⟨hk, hl⟩ ↦ h₁ ⟨hk.symm, hl.symm⟩
      have h₂' : ¬ (j = k ∧ i = l) := fun ⟨hk, hl⟩ ↦ h₂ ⟨hk.symm, hl.symm⟩
      simp [h₁, h₂, h₁', h₂']

/-- Every symmetric matrix unit `symmSingle i j` is nonzero. -/
theorem symmSingle_ne_zero (i j : n) : symmSingle i j ≠ 0 := fun h ↦ by
  have h1 : (symmSingle i j).toMatrix i j = 0 := by rw [h, map_zero]; rfl
  rw [toMatrix_symmSingle_apply_left] at h1
  exact one_ne_zero h1

/-- When `n` is nonempty, `Matrix.SymmFrobenius n` is nontrivial. -/
instance instNontrivial [Nonempty n] : Nontrivial (SymmFrobenius n) :=
  let ⟨i⟩ := ‹Nonempty n›
  ⟨⟨symmSingle i i, 0, symmSingle_ne_zero i i⟩⟩

/-- Every rank-one symmetric outer product `outerSelf v` is positive semidefinite. -/
theorem posSemidef_toMatrix_outerSelf (v : EuclideanSpace ℝ n) :
    (outerSelf v).toMatrix.PosSemidef := by
  simpa only [toMatrix_outerSelf, star_trivial] using Matrix.posSemidef_vecMulVec_self_star v.ofLp

/-- Every diagonal symmetric unit `symmSingle i i` is positive semidefinite. -/
theorem posSemidef_toMatrix_symmSingle_self (i : n) :
    (symmSingle i i).toMatrix.PosSemidef := by
  classical
  have h : (symmSingle i i).toMatrix =
      Matrix.vecMulVec (Pi.single i (1 : ℝ)) (star (Pi.single i (1 : ℝ))) := by
    ext k l
    rw [toMatrix_symmSingle_self, Matrix.single_apply, Matrix.vecMulVec_apply, star_trivial,
      Pi.single_apply, Pi.single_apply]
    by_cases hk : k = i
    · subst hk
      by_cases hl : l = k
      · subst hl; simp
      · have hl' : k ≠ l := Ne.symm hl
        simp [hl, hl']
    · have hk' : i ≠ k := Ne.symm hk
      simp [hk, hk']
  rw [h]
  exact Matrix.posSemidef_vecMulVec_self_star (Pi.single i (1 : ℝ))

end Algebraic

section Frobenius
variable {n : Type*} [Fintype n]

/-- Product of two symmetric real matrices vanishes iff the reversed product vanishes. -/
theorem toMatrix_mul_eq_zero_comm (X S : SymmFrobenius n) :
    X.toMatrix * S.toMatrix = 0 ↔ S.toMatrix * X.toMatrix = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc S.toMatrix * X.toMatrix
      _ = S.toMatrixᵀ * X.toMatrixᵀ := by rw [S.transpose_toMatrix, X.transpose_toMatrix]
      _ = (X.toMatrix * S.toMatrix)ᵀ := (Matrix.transpose_mul X.toMatrix S.toMatrix).symm
      _ = 0 := by rw [h, Matrix.transpose_zero]
  · calc X.toMatrix * S.toMatrix
      _ = X.toMatrixᵀ * S.toMatrixᵀ := by rw [X.transpose_toMatrix, S.transpose_toMatrix]
      _ = (S.toMatrix * X.toMatrix)ᵀ := (Matrix.transpose_mul S.toMatrix X.toMatrix).symm
      _ = 0 := by rw [h, Matrix.transpose_zero]

open scoped Matrix.Norms.Frobenius in
/-- Normed additive commutative group structure on `Matrix.SymmFrobenius n` induced by the
Frobenius norm on `Matrix n n ℝ`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (SymmFrobenius n) :=
  NormedAddCommGroup.induced (SymmFrobenius n) (Matrix n n ℝ) toMatrix toMatrix_injective

open scoped Matrix.Norms.Frobenius in
/-- Real inner product space structure on `Matrix.SymmFrobenius n` with the Frobenius inner
product `inner ℝ X Y = (X.toMatrix * Y.toMatrix).trace`. -/
noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (SymmFrobenius n) where
  norm_smul_le r X := norm_smul_le r X.toMatrix
  inner X Y := inner ℝ X.toMatrix Y.toMatrix
  norm_sq_eq_re_inner X := InnerProductSpace.norm_sq_eq_re_inner X.toMatrix
  conj_inner_symm X Y := InnerProductSpace.conj_inner_symm X.toMatrix Y.toMatrix
  add_left X Y Z := InnerProductSpace.add_left X.toMatrix Y.toMatrix Z.toMatrix
  smul_left X Y r := Matrix.frobenius_inner_smul_left r X.toMatrix Y.toMatrix

open scoped Matrix.Norms.Frobenius in
/-- The Frobenius inner product on `Matrix.SymmFrobenius n` equals the trace `(X * Y).trace`. -/
theorem inner_eq_trace_mul (X Y : SymmFrobenius n) :
    inner ℝ X Y = (X.toMatrix * Y.toMatrix).trace := by
  change inner ℝ X.toMatrix Y.toMatrix = (X.toMatrix * Y.toMatrix).trace
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, X.conjTranspose_toMatrix]

open scoped Matrix.Norms.Frobenius in
/-- The Frobenius inner product on `Matrix.SymmFrobenius n` equals `∑ i, ∑ j, X i j * Y i j`. -/
theorem inner_eq_sum (X Y : SymmFrobenius n) :
    inner ℝ X Y = ∑ i, ∑ j, X.toMatrix i j * Y.toMatrix i j :=
  Matrix.frobenius_real_inner_eq_sum_mul X.toMatrix Y.toMatrix

/-- Squared Frobenius norm on `Matrix.SymmFrobenius n` as `(X.toMatrix * X.toMatrix).trace`. -/
theorem norm_sq_eq_trace_sq (X : SymmFrobenius n) :
    ‖X‖ ^ 2 = (X.toMatrix * X.toMatrix).trace := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_trace_mul]

/-- Squared Frobenius norm on `Matrix.SymmFrobenius n` as the sum of squared entries. -/
theorem norm_sq_eq_sum_sq (X : SymmFrobenius n) :
    ‖X‖ ^ 2 = ∑ i, ∑ j, X.toMatrix i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum]
  simp only [sq]

/-- Frobenius norm on `Matrix.SymmFrobenius n` as `√(X.toMatrix * X.toMatrix).trace`. -/
theorem norm_eq_sqrt_trace_sq (X : SymmFrobenius n) :
    ‖X‖ = √(X.toMatrix * X.toMatrix).trace := by
  rw [← X.norm_sq_eq_trace_sq, Real.sqrt_sq (norm_nonneg X)]

/-- Frobenius norm on `Matrix.SymmFrobenius n` as `√(∑ i, ∑ j, X.toMatrix i j ^ 2)`. -/
theorem norm_eq_sqrt_sum_sq (X : SymmFrobenius n) :
    ‖X‖ = √(∑ i, ∑ j, X.toMatrix i j ^ 2) := by
  rw [← X.norm_sq_eq_sum_sq, Real.sqrt_sq (norm_nonneg X)]

/-- Continuity of `Matrix.SymmFrobenius.toMatrix : SymmFrobenius n → Matrix n n ℝ`. -/
theorem continuous_toMatrix : Continuous (toMatrix (n := n)) :=
  LinearMap.continuous_of_finiteDimensional toMatrix

/-- Continuity of each matrix coordinate `X ↦ X.toMatrix i j` on `Matrix.SymmFrobenius n`. -/
theorem continuous_toMatrix_apply (i j : n) :
    Continuous fun X : SymmFrobenius n ↦ X.toMatrix i j :=
  ((continuous_apply j).comp (continuous_apply i)).comp continuous_toMatrix

/-- Frobenius inner product of a rank-one outer product `outerSelf v` against `X` equals the
quadratic form `v ⬝ᵥ (X *ᵥ v)`. -/
@[simp] theorem inner_outerSelf_left (v : EuclideanSpace ℝ n) (X : SymmFrobenius n) :
    inner ℝ (outerSelf v) X = v.ofLp ⬝ᵥ (X.toMatrix *ᵥ v.ofLp) := by
  rw [inner_eq_sum]
  simp only [toMatrix_outerSelf_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Right-paired Frobenius inner product of `X` against a rank-one outer product `outerSelf v`
equals the quadratic form `v ⬝ᵥ (X *ᵥ v)`. -/
@[simp] theorem inner_outerSelf_right (X : SymmFrobenius n) (v : EuclideanSpace ℝ n) :
    inner ℝ X (outerSelf v) = v.ofLp ⬝ᵥ (X.toMatrix *ᵥ v.ofLp) := by
  rw [real_inner_comm, inner_outerSelf_left]

/-- Euclidean inner-product form of `inner ℝ (outerSelf v) X` without `DecidableEq n`. -/
theorem inner_outerSelf_eq_inner_toLp (v : EuclideanSpace ℝ n) (X : SymmFrobenius n) :
    inner ℝ (outerSelf v) X = inner ℝ v (WithLp.toLp 2 (X.toMatrix *ᵥ v.ofLp)) := by
  rw [inner_outerSelf_left, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Euclidean operator form of `inner ℝ (outerSelf v) X` via `Matrix.toEuclideanLin`. -/
theorem inner_outerSelf_eq_toEuclideanLin [DecidableEq n] (v : EuclideanSpace ℝ n)
    (X : SymmFrobenius n) :
    inner ℝ (outerSelf v) X = inner ℝ v (Matrix.toEuclideanLin X.toMatrix v) :=
  inner_outerSelf_eq_inner_toLp v X

/-- Frobenius norm of `outerSelf v` equals `‖v‖ ^ 2`. -/
@[simp] theorem norm_outerSelf (v : EuclideanSpace ℝ n) :
    ‖outerSelf v‖ = ‖v‖ ^ 2 := by
  have hsq : ‖outerSelf v‖ ^ 2 = (‖v‖ ^ 2) ^ 2 := by
    rw [norm_sq_eq_sum_sq, EuclideanSpace.norm_sq_eq]
    simp only [toMatrix_outerSelf_apply, Real.norm_eq_abs, sq_abs]
    calc ∑ i : n, ∑ j : n, (v.ofLp i * v.ofLp j) ^ 2
      _ = ∑ i : n, ∑ j : n, v.ofLp i ^ 2 * v.ofLp j ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ i : n, v.ofLp i ^ 2) * (∑ j : n, v.ofLp j ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = (∑ i : n, v.ofLp i ^ 2) ^ 2 := (sq _).symm
  exact (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp hsq

/-- Pairing a diagonal symmetric unit `symmSingle i i` with `X` extracts `X.toMatrix i i`. -/
@[simp] theorem inner_symmSingle_self_left (i : n) (X : SymmFrobenius n) :
    inner ℝ (symmSingle i i) X = X.toMatrix i i := by
  classical
  rw [inner_eq_trace_mul, toMatrix_symmSingle_self, Matrix.trace_single_mul, one_smul]

/-- Right-paired diagonal symmetric unit identity `inner ℝ X (symmSingle i i) = X.toMatrix i i`. -/
@[simp] theorem inner_symmSingle_self_right (X : SymmFrobenius n) (i : n) :
    inner ℝ X (symmSingle i i) = X.toMatrix i i := by
  rw [real_inner_comm, inner_symmSingle_self_left]

/-- Pairing an off-diagonal symmetric unit `symmSingle i j` (`i ≠ j`) with `X` extracts
`2 * X.toMatrix i j`. -/
theorem inner_symmSingle_left_of_ne {i j : n} (hij : i ≠ j) (X : SymmFrobenius n) :
    inner ℝ (symmSingle i j) X = 2 * X.toMatrix i j := by
  classical
  rw [inner_eq_trace_mul, toMatrix_symmSingle_of_ne hij, Matrix.add_mul, Matrix.trace_add,
    Matrix.trace_single_mul, Matrix.trace_single_mul, one_smul, one_smul,
    X.toMatrix_apply_comm j i, two_mul]

/-- Right-paired off-diagonal symmetric unit identity
`inner ℝ X (symmSingle i j) = 2 * X.toMatrix i j` for `i ≠ j`. -/
theorem inner_symmSingle_right_of_ne {i j : n} (hij : i ≠ j) (X : SymmFrobenius n) :
    inner ℝ X (symmSingle i j) = 2 * X.toMatrix i j := by
  rw [real_inner_comm, inner_symmSingle_left_of_ne hij]

/-- Characterization of `X.toMatrix.PosSemidef` via Euclidean inner products on `EuclideanSpace ℝ n`
(holding vacuously when `IsEmpty n`). -/
theorem posSemidef_toMatrix_iff {X : SymmFrobenius n} :
    X.toMatrix.PosSemidef ↔
      ∀ v : EuclideanSpace ℝ n, 0 ≤ inner ℝ v (WithLp.toLp 2 (X.toMatrix *ᵥ v.ofLp)) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, h⟩ v ↦ ?_, fun h ↦ ⟨X.isHermitian_toMatrix, fun x ↦ ?_⟩⟩
  · rw [← inner_outerSelf_eq_inner_toLp, inner_outerSelf_left]
    simpa only [star_trivial] using h v.ofLp
  · have hv := h (WithLp.toLp 2 x)
    rw [← inner_outerSelf_eq_inner_toLp, inner_outerSelf_left, WithLp.ofLp_toLp] at hv
    simpa only [star_trivial] using hv

/-- Characterization of `X.toMatrix.PosDef` via strict Euclidean quadratic-form positivity on
nonzero `v : EuclideanSpace ℝ n` (holding vacuously when `IsEmpty n`). -/
theorem posDef_toMatrix_iff {X : SymmFrobenius n} :
    X.toMatrix.PosDef ↔
      ∀ v : EuclideanSpace ℝ n, v ≠ 0 → 0 < inner ℝ v (WithLp.toLp 2 (X.toMatrix *ᵥ v.ofLp)) := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, h⟩ v hv ↦ ?_, fun h ↦ ⟨X.isHermitian_toMatrix, fun x hx ↦ ?_⟩⟩
  · rw [← inner_outerSelf_eq_inner_toLp, inner_outerSelf_left]
    have hv' : v.ofLp ≠ 0 := fun h0 ↦ hv ((WithLp.ofLp_eq_zero 2).mp h0)
    simpa only [star_trivial] using h hv'
  · have hx' : (WithLp.toLp 2 x : EuclideanSpace ℝ n) ≠ 0 :=
      fun h0 ↦ hx (congrArg WithLp.ofLp h0)
    have hv := h (WithLp.toLp 2 x) hx'
    rw [← inner_outerSelf_eq_inner_toLp, inner_outerSelf_left, WithLp.ofLp_toLp] at hv
    simpa only [star_trivial] using hv

end Frobenius

end SymmFrobenius

/-! ### Trace and product orthogonality for positive semidefinite real matrices -/

section MatrixTraceOrthogonality
variable {n : Type*} [Fintype n]

/-- Two symmetric matrices have zero product in one order iff they have zero product in the
opposite order. -/
theorem IsSymm.mul_eq_zero_comm {X S : Matrix n n ℝ} (hX : X.IsSymm) (hS : S.IsSymm) :
    X * S = 0 ↔ S * X = 0 :=
  (SymmFrobenius.ofIsSymm X hX).toMatrix_mul_eq_zero_comm (SymmFrobenius.ofIsSymm S hS)

/-- For real positive semidefinite matrices `X` and `S`, `X * S = 0` iff `S * X = 0`. -/
theorem PosSemidef.mul_eq_zero_comm {X S : Matrix n n ℝ}
    (hX : X.PosSemidef) (hS : S.PosSemidef) :
    X * S = 0 ↔ S * X = 0 :=
  (Matrix.isHermitian_iff_isSymm.mp hX.isHermitian).mul_eq_zero_comm
    (Matrix.isHermitian_iff_isSymm.mp hS.isHermitian)

/-- **Fejér's trace theorem** on `Matrix n n ℝ`: a symmetric matrix `A` is positive semidefinite if
and only if `0 ≤ (A * B).trace` for every positive semidefinite matrix `B`. -/
theorem IsSymm.posSemidef_iff_forall_trace_mul_nonneg {A : Matrix n n ℝ} (hA : A.IsSymm) :
    A.PosSemidef ↔ ∀ B : Matrix n n ℝ, B.PosSemidef → 0 ≤ (A * B).trace := by
  refine ⟨fun hAp B hB ↦ hAp.trace_mul_nonneg hB, fun h ↦ ?_⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hA)
    fun x ↦ ?_
  have hB : (Matrix.vecMulVec x x).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star x
  have htr : (A * Matrix.vecMulVec x x).trace = star x ⬝ᵥ (A *ᵥ x) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      star_trivial, dotProduct, Matrix.mulVec]
    calc ∑ i : n, ∑ j : n, A i j * (x j * x i)
      _ = ∑ i : n, ∑ j : n, x i * (A i j * x j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : n, x i * ∑ j : n, A i j * x j :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  rw [← htr]
  exact h _ hB

end MatrixTraceOrthogonality

end Matrix
