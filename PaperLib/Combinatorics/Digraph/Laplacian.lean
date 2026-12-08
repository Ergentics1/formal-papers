module

public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.Digraph.RootedForest
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Basis

import Mathlib.Tactic.NormNum

/-!
# Directed Graph In-Degree, Laplacian, and Signless Laplacian Matrices

This module develops the in-degree matrix `Digraph.inDegMatrix`, the directed Laplacian matrix
`Digraph.lapMatrix` (`L(D) = D_{\mathrm{in}}(D) - A(D)`), and the directed signless Laplacian
matrix `Digraph.signlessLapMatrix` (`Q(D) = D_{\mathrm{in}}(D) + A(D)`) of a finite directed graph
`Digraph V`, together with column-sum / left-nullity identities, arc-deletion and principal
submatrix calculus along `Digraph.deleteArc`, isomorphism reindexing invariance, and concrete
finite witnesses on `directedCycleTwo` and `inStar 2`.

## Main declarations

- **In-degree matrix**: `Digraph.inDegMatrix`, `Digraph.inDegMatrix_def`,
  `Digraph.inDegMatrix_apply`, `Digraph.inDegMatrix_apply_eq`, `Digraph.inDegMatrix_apply_ne`,
  `Digraph.inDegMatrix_bot`, `Digraph.inDegMatrix_transpose`, `Digraph.isSymm_inDegMatrix`,
  `Digraph.sum_inDegMatrix_col`, `Digraph.inDegMatrix_mulVec_apply`,
  `Digraph.vecMul_inDegMatrix_apply`.
- **Directed Laplacian matrix**: `Digraph.lapMatrix`, `Digraph.lapMatrix_def`,
  `Digraph.lapMatrix_apply_eq`, `Digraph.IsLoopless.lapMatrix_apply_eq`,
  `Digraph.lapMatrix_apply_ne`, `Digraph.lapMatrix_bot`, `Digraph.sum_lapMatrix_col`,
  `Digraph.vecMul_one_lapMatrix`, `Digraph.vecMul_lapMatrix_apply`,
  `Digraph.lapMatrix_mulVec_apply`, `Digraph.lapMatrix_mulVec_one_apply`.
- **Directed signless Laplacian matrix**: `Digraph.signlessLapMatrix`,
  `Digraph.signlessLapMatrix_def`, `Digraph.signlessLapMatrix_apply_eq`,
  `Digraph.IsLoopless.signlessLapMatrix_apply_eq`, `Digraph.signlessLapMatrix_apply_ne`,
  `Digraph.signlessLapMatrix_bot`, `Digraph.signlessLapMatrix_nonneg`,
  `Digraph.vecMul_one_signlessLapMatrix`.
- **Arc deletion and principal submatrices**: `Digraph.arcCount_deleteArc_of_adj`,
  `Digraph.inDegree_deleteArc_of_adj`, `Digraph.adjMatrix_deleteArc_apply`,
  `Digraph.adjMatrix_deleteArc`, `Digraph.inDegMatrix_deleteArc`, `Digraph.lapMatrix_deleteArc`,
  `Digraph.signlessLapMatrix_deleteArc`, `Digraph.adjMatrix_deleteArc_submatrix_same`,
  `Digraph.inDegMatrix_deleteArc_submatrix_same`, `Digraph.lapMatrix_deleteArc_submatrix_same`,
  `Digraph.signlessLapMatrix_deleteArc_submatrix_same`.
- **Reindexing invariance**: `Digraph.adjMatrix_reindex`, `Digraph.inDegMatrix_reindex`,
  `Digraph.lapMatrix_reindex`, `Digraph.signlessLapMatrix_reindex`.
- **Concrete witnesses**: `Digraph.lapMatrix_directedCycleTwo`,
  `Digraph.signlessLapMatrix_directedCycleTwo`, `Digraph.deleteArc_directedCycleTwo_witness`,
  `Digraph.inStar_two_lapMatrix_witness`.
-/

public section

open Finset Matrix
open PaperLib.Digraph (adjMatrix adjMatrix_apply)

namespace Digraph

/-! ### In-Degree Matrix -/

section InDegMatrix

variable {V : Type*}

/-- The diagonal in-degree matrix of a finite digraph `D` over `R`, whose `(v, v)` entry is
`(D.inDegree v : R)`. -/
noncomputable def inDegMatrix (D : Digraph V) (R : Type*) [Zero R] [NatCast R] [Fintype V]
    [DecidableEq V] : Matrix V V R :=
  Matrix.diagonal fun v ↦ (D.inDegree v : R)

/-- Definitional expansion of `Digraph.inDegMatrix`. -/
theorem inDegMatrix_def (D : Digraph V) (R : Type*) [Zero R] [NatCast R] [Fintype V]
    [DecidableEq V] :
    D.inDegMatrix R = Matrix.diagonal fun v ↦ (D.inDegree v : R) := by
  rfl

/-- Entrywise expansion of `Digraph.inDegMatrix`. -/
theorem inDegMatrix_apply (D : Digraph V) (R : Type*) [Zero R] [NatCast R] [Fintype V]
    [DecidableEq V] (u v : V) :
    D.inDegMatrix R u v = if u = v then (D.inDegree u : R) else 0 := by
  rfl

/-- The diagonal `(v, v)` entry of `D.inDegMatrix R` equals `(D.inDegree v : R)`. -/
@[simp, grind =]
theorem inDegMatrix_apply_eq (D : Digraph V) (R : Type*) [Zero R] [NatCast R] [Fintype V]
    [DecidableEq V] (v : V) :
    D.inDegMatrix R v v = D.inDegree v :=
  Matrix.diagonal_apply_eq (fun u ↦ (D.inDegree u : R)) v

/-- Any off-diagonal `(u, v)` entry (`u ≠ v`) of `D.inDegMatrix R` is `0`. -/
@[simp, grind =]
theorem inDegMatrix_apply_ne (D : Digraph V) (R : Type*) [Zero R] [NatCast R] [Fintype V]
    [DecidableEq V] {u v : V} (h : u ≠ v) :
    D.inDegMatrix R u v = 0 :=
  Matrix.diagonal_apply_ne (fun w ↦ (D.inDegree w : R)) h

/-- The in-degree matrix of the empty digraph `⊥` is `0`. -/
@[simp]
theorem inDegMatrix_bot (R : Type*) [AddMonoidWithOne R] [Fintype V] [DecidableEq V] :
    (⊥ : Digraph V).inDegMatrix R = 0 := by
  ext u v
  by_cases h : u = v <;> simp [h]

/-- The in-degree matrix `D.inDegMatrix R` equals its transpose. -/
@[simp]
theorem inDegMatrix_transpose (D : Digraph V) (R : Type*) [Zero R] [NatCast R] [Fintype V]
    [DecidableEq V] :
    (D.inDegMatrix R)ᵀ = D.inDegMatrix R :=
  Matrix.diagonal_transpose fun v ↦ (D.inDegree v : R)

/-- The in-degree matrix `D.inDegMatrix R` is symmetric. -/
theorem isSymm_inDegMatrix (D : Digraph V) (R : Type*) [Zero R] [NatCast R] [Fintype V]
    [DecidableEq V] :
    (D.inDegMatrix R).IsSymm :=
  D.inDegMatrix_transpose R

/-- Each column sum of `D.inDegMatrix R` equals `(D.inDegree v : R)`. -/
theorem sum_inDegMatrix_col (D : Digraph V) (R : Type*) [AddCommMonoid R] [NatCast R] [Fintype V]
    [DecidableEq V] (v : V) :
    ∑ u : V, D.inDegMatrix R u v = (D.inDegree v : R) := by
  rw [inDegMatrix_def]
  simp [Matrix.diagonal_apply]

/-- Right action of `D.inDegMatrix R` on a column vector `x : V → R`. -/
theorem inDegMatrix_mulVec_apply (D : Digraph V) {R : Type*} [NonAssocSemiring R] [Fintype V]
    [DecidableEq V] (v : V) (x : V → R) :
    (D.inDegMatrix R *ᵥ x) v = (D.inDegree v : R) * x v := by
  rw [inDegMatrix_def, Matrix.mulVec_diagonal]

/-- Left action of `D.inDegMatrix R` on a row vector `x : V → R`. -/
theorem vecMul_inDegMatrix_apply (D : Digraph V) {R : Type*} [NonAssocSemiring R] [Fintype V]
    [DecidableEq V] (v : V) (x : V → R) :
    (x ᵥ* D.inDegMatrix R) v = x v * (D.inDegree v : R) := by
  rw [inDegMatrix_def, Matrix.vecMul_diagonal]

end InDegMatrix

/-! ### Directed Laplacian Matrix -/

section LapMatrix

variable {V : Type*}

/-- The directed Laplacian matrix `L(D) = D_{\mathrm{in}}(D) - A(D)` of a finite digraph `D`
over `R`, defined as the difference of its in-degree matrix and adjacency matrix. -/
noncomputable def lapMatrix (D : Digraph V) (R : Type*) [AddGroupWithOne R] [Fintype V]
    [DecidableEq V] : Matrix V V R :=
  D.inDegMatrix R - adjMatrix D R

/-- Definitional expansion of `Digraph.lapMatrix`. -/
theorem lapMatrix_def (D : Digraph V) (R : Type*) [AddGroupWithOne R] [Fintype V]
    [DecidableEq V] :
    D.lapMatrix R = D.inDegMatrix R - adjMatrix D R := by
  rfl

/-- The diagonal `(v, v)` entry of `D.lapMatrix R` equals
`(D.inDegree v : R) - adjMatrix D R v v`. -/
@[simp, grind =]
theorem lapMatrix_apply_eq (D : Digraph V) (R : Type*) [AddGroupWithOne R] [Fintype V]
    [DecidableEq V] (v : V) :
    D.lapMatrix R v v = (D.inDegree v : R) - adjMatrix D R v v := by
  simp [lapMatrix_def]

/-- For a loopless digraph `D`, the diagonal `(v, v)` entry of `D.lapMatrix R` equals
`(D.inDegree v : R)`. -/
theorem IsLoopless.lapMatrix_apply_eq {D : Digraph V} (h : D.IsLoopless) (R : Type*)
    [AddGroupWithOne R] [Fintype V] [DecidableEq V] (v : V) :
    D.lapMatrix R v v = D.inDegree v := by
  rw [Digraph.lapMatrix_apply_eq, adjMatrix_apply_of_not_adj (h v), sub_zero]

/-- Any off-diagonal `(u, v)` entry (`u ≠ v`) of `D.lapMatrix R` equals `-D.adjMatrix R u v`. -/
@[simp, grind =]
theorem lapMatrix_apply_ne (D : Digraph V) (R : Type*) [AddGroupWithOne R] [Fintype V]
    [DecidableEq V] {u v : V} (h : u ≠ v) :
    D.lapMatrix R u v = -adjMatrix D R u v := by
  simp [lapMatrix_def, h]

/-- The directed Laplacian matrix of the empty digraph `⊥` is `0`. -/
@[simp]
theorem lapMatrix_bot (R : Type*) [AddGroupWithOne R] [Fintype V] [DecidableEq V] :
    (⊥ : Digraph V).lapMatrix R = 0 := by
  simp [lapMatrix_def]

/-- Every column sum of `D.lapMatrix R` is `0`. -/
theorem sum_lapMatrix_col (D : Digraph V) (R : Type*) [AddCommGroupWithOne R] [Fintype V]
    [DecidableEq V] (v : V) :
    ∑ u : V, D.lapMatrix R u v = 0 := by
  simp_rw [lapMatrix_def, Matrix.sub_apply, Finset.sum_sub_distrib, D.sum_inDegMatrix_col R v,
    D.sum_adjMatrix_col R v, sub_self]

/-- The all-ones row vector `1 : V → R` lies in the left kernel of `D.lapMatrix R`:
`(1 : V → R) ᵥ* D.lapMatrix R = 0`. -/
theorem vecMul_one_lapMatrix (D : Digraph V) (R : Type*) [NonAssocRing R] [Fintype V]
    [DecidableEq V] :
    (1 : V → R) ᵥ* D.lapMatrix R = 0 := by
  ext v
  simp [Matrix.vecMul_apply_eq_sum, D.sum_lapMatrix_col R v]

/-- Left action of `D.lapMatrix R` on a row vector `x : V → R`. -/
theorem vecMul_lapMatrix_apply (D : Digraph V) {R : Type*} [NonAssocRing R] [Fintype V]
    [DecidableEq V] (v : V) (x : V → R) :
    (x ᵥ* D.lapMatrix R) v = x v * (D.inDegree v : R) - ∑ u : V, x u * adjMatrix D R u v := by
  rw [lapMatrix_def]
  simp only [Matrix.vecMul_apply_eq_sum, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [← Matrix.vecMul_apply_eq_sum (M := D.inDegMatrix R), D.vecMul_inDegMatrix_apply]

/-- Right action of `D.lapMatrix R` on a column vector `x : V → R`. -/
theorem lapMatrix_mulVec_apply (D : Digraph V) {R : Type*} [NonAssocRing R] [Fintype V]
    [DecidableEq V] (u : V) (x : V → R) :
    (D.lapMatrix R *ᵥ x) u = (D.inDegree u : R) * x u - ∑ v : V, adjMatrix D R u v * x v := by
  rw [lapMatrix_def, Matrix.sub_mulVec, Pi.sub_apply, D.inDegMatrix_mulVec_apply]
  rfl

/-- Right multiplication of the all-ones column vector `1 : V → R` by `D.lapMatrix R` evaluates
at vertex `u` to `(D.inDegree u : R) - (D.outDegree u : R)`. -/
theorem lapMatrix_mulVec_one_apply (D : Digraph V) (R : Type*) [NonAssocRing R] [Fintype V]
    [DecidableEq V] (u : V) :
    (D.lapMatrix R *ᵥ (1 : V → R)) u = (D.inDegree u : R) - (D.outDegree u : R) := by
  rw [D.lapMatrix_mulVec_apply u (1 : V → R)]
  simp [D.sum_adjMatrix_row R u]

end LapMatrix

/-! ### Directed Signless Laplacian Matrix -/

section SignlessLapMatrix

variable {V : Type*}

/-- The directed signless Laplacian matrix `Q(D) = D_{\mathrm{in}}(D) + A(D)` of a finite digraph
`D` over `R`, defined as the sum of its in-degree matrix and adjacency matrix. -/
noncomputable def signlessLapMatrix (D : Digraph V) (R : Type*) [AddMonoidWithOne R] [Fintype V]
    [DecidableEq V] : Matrix V V R :=
  D.inDegMatrix R + adjMatrix D R

/-- Definitional expansion of `Digraph.signlessLapMatrix`. -/
theorem signlessLapMatrix_def (D : Digraph V) (R : Type*) [AddMonoidWithOne R] [Fintype V]
    [DecidableEq V] :
    D.signlessLapMatrix R = D.inDegMatrix R + adjMatrix D R := by
  rfl

/-- The diagonal `(v, v)` entry of `D.signlessLapMatrix R` equals
`(D.inDegree v : R) + adjMatrix D R v v`. -/
@[simp, grind =]
theorem signlessLapMatrix_apply_eq (D : Digraph V) (R : Type*) [AddMonoidWithOne R] [Fintype V]
    [DecidableEq V] (v : V) :
    D.signlessLapMatrix R v v = (D.inDegree v : R) + adjMatrix D R v v := by
  simp [signlessLapMatrix_def]

/-- For a loopless digraph `D`, the diagonal `(v, v)` entry of `D.signlessLapMatrix R` equals
`(D.inDegree v : R)`. -/
theorem IsLoopless.signlessLapMatrix_apply_eq {D : Digraph V} (h : D.IsLoopless) (R : Type*)
    [AddMonoidWithOne R] [Fintype V] [DecidableEq V] (v : V) :
    D.signlessLapMatrix R v v = D.inDegree v := by
  rw [Digraph.signlessLapMatrix_apply_eq, adjMatrix_apply_of_not_adj (h v), add_zero]

/-- Any off-diagonal `(u, v)` entry (`u ≠ v`) of `D.signlessLapMatrix R` equals
`adjMatrix D R u v`. -/
@[simp, grind =]
theorem signlessLapMatrix_apply_ne (D : Digraph V) (R : Type*) [AddMonoidWithOne R] [Fintype V]
    [DecidableEq V] {u v : V} (h : u ≠ v) :
    D.signlessLapMatrix R u v = adjMatrix D R u v := by
  simp [signlessLapMatrix_def, h]

/-- The directed signless Laplacian matrix of the empty digraph `⊥` is `0`. -/
@[simp]
theorem signlessLapMatrix_bot (R : Type*) [AddMonoidWithOne R] [Fintype V] [DecidableEq V] :
    (⊥ : Digraph V).signlessLapMatrix R = 0 := by
  simp [signlessLapMatrix_def]

/-- Every entry of the real directed signless Laplacian matrix `D.signlessLapMatrix ℝ` is
nonnegative. -/
theorem signlessLapMatrix_nonneg (D : Digraph V) [Fintype V] [DecidableEq V] (u v : V) :
    0 ≤ D.signlessLapMatrix ℝ u v := by
  classical
  rw [signlessLapMatrix_def, Matrix.add_apply]
  have h1 : 0 ≤ D.inDegMatrix ℝ u v := by
    by_cases h : u = v
    · subst h; simp
    · simp [h]
  have h2 : 0 ≤ adjMatrix D ℝ u v := by
    rw [adjMatrix_apply]
    split_ifs <;> norm_num
  exact add_nonneg h1 h2

/-- Left multiplication of the all-ones row vector `1 : V → R` by `D.signlessLapMatrix R` yields
twice the vertex in-degrees. -/
theorem vecMul_one_signlessLapMatrix (D : Digraph V) (R : Type*) [NonAssocSemiring R] [Fintype V]
    [DecidableEq V] :
    (1 : V → R) ᵥ* D.signlessLapMatrix R = fun v ↦ 2 * (D.inDegree v : R) := by
  ext v
  simp only [signlessLapMatrix_def, Matrix.vecMul_apply_eq_sum, Matrix.add_apply, Pi.one_apply,
    one_mul, Finset.sum_add_distrib, D.sum_inDegMatrix_col R v, D.sum_adjMatrix_col R v, two_mul]

end SignlessLapMatrix

/-! ### Arc Deletion and Principal Submatrices -/

section DeleteArc

variable {V : Type*}

/-- Deleting an existing arc `(u, v)` reduces `D.arcCount` by `1`. -/
theorem arcCount_deleteArc_of_adj [Fintype V] {D : Digraph V} {u v : V} (huv : D.Adj u v) :
    (D.deleteArc u v).arcCount + 1 = D.arcCount :=
  arcCount_deleteArc_add_one huv

/-- Deleting an existing arc `(u, v)` decreases the in-degree of `v` by `1` and preserves all
other vertex in-degrees. -/
theorem inDegree_deleteArc_of_adj [Fintype V] [DecidableEq V] {D : Digraph V} {u v : V}
    (huv : D.Adj u v) (w : V) :
    (D.deleteArc u v).inDegree w = if w = v then D.inDegree v - 1 else D.inDegree w := by
  by_cases hw : w = v
  · subst hw
    simp [Nat.eq_sub_of_add_eq (inDegree_deleteArc_self_add_one huv)]
  · simp [hw, inDegree_deleteArc_of_ne hw]

/-- Entrywise adjacency matrix of `D.deleteArc u v`. -/
theorem adjMatrix_deleteArc_apply (D : Digraph V) (R : Type*) [Zero R] [One R] [DecidableEq V]
    (u v x y : V) :
    adjMatrix (D.deleteArc u v) R x y = if x = u ∧ y = v then 0 else adjMatrix D R x y := by
  classical
  simp only [adjMatrix_apply, deleteArc_adj]
  by_cases h : x = u ∧ y = v <;> simp [h]

/-- Deleting an existing arc `(u, v)` subtracts the single-entry matrix `Matrix.single u v 1`
from `adjMatrix D R`. -/
theorem adjMatrix_deleteArc {D : Digraph V} (R : Type*) [AddMonoidWithOne R] [DecidableEq V]
    {u v : V} (huv : D.Adj u v) :
    adjMatrix D R = adjMatrix (D.deleteArc u v) R + Matrix.single u v (1 : R) := by
  ext x y
  rw [Matrix.add_apply, adjMatrix_deleteArc_apply]
  by_cases h : x = u ∧ y = v
  · rcases h with ⟨rfl, rfl⟩
    simp [adjMatrix_apply_of_adj huv]
  · have h' : ¬ (u = x ∧ v = y) := fun ⟨hx, hy⟩ ↦ h ⟨hx.symm, hy.symm⟩
    simp [h, h']

/-- Deleting an existing arc `(u, v)` subtracts `Matrix.single v v 1` from `D.inDegMatrix R`. -/
theorem inDegMatrix_deleteArc [Fintype V] [DecidableEq V] {D : Digraph V} (R : Type*)
    [AddMonoidWithOne R] {u v : V} (huv : D.Adj u v) :
    D.inDegMatrix R = (D.deleteArc u v).inDegMatrix R + Matrix.single v v (1 : R) := by
  ext x y
  rw [Matrix.add_apply]
  by_cases hxy : x = y
  · subst hxy
    by_cases hxv : x = v
    · subst hxv
      simp only [inDegMatrix_apply_eq, Matrix.single_apply_same]
      rw [← Nat.cast_one, ← Nat.cast_add]
      exact congrArg Nat.cast (inDegree_deleteArc_self_add_one huv).symm
    · simp [inDegMatrix_apply_eq, inDegree_deleteArc_of_ne hxv, Ne.symm hxv]
  · have hne : ¬ (v = x ∧ v = y) := fun ⟨hx, hy⟩ ↦ hxy (hx.symm.trans hy)
    simp [inDegMatrix_apply_ne, hxy, hne]

/-- Rank-one decomposition of `D.lapMatrix R` along an existing arc `(u, v)`. -/
theorem lapMatrix_deleteArc [Fintype V] [DecidableEq V] {D : Digraph V} (R : Type*)
    [AddCommGroupWithOne R] {u v : V} (huv : D.Adj u v) :
    D.lapMatrix R =
      (D.deleteArc u v).lapMatrix R +
        (Matrix.single v v (1 : R) - Matrix.single u v (1 : R)) := by
  rw [lapMatrix_def, lapMatrix_def, inDegMatrix_deleteArc R huv, adjMatrix_deleteArc R huv]
  abel

/-- Rank-one decomposition of `D.signlessLapMatrix R` along an existing arc `(u, v)`. -/
theorem signlessLapMatrix_deleteArc [Fintype V] [DecidableEq V] {D : Digraph V} (R : Type*)
    [AddCommMonoidWithOne R] {u v : V} (huv : D.Adj u v) :
    D.signlessLapMatrix R =
      (D.deleteArc u v).signlessLapMatrix R +
        (Matrix.single v v (1 : R) + Matrix.single u v (1 : R)) := by
  rw [signlessLapMatrix_def, signlessLapMatrix_def, inDegMatrix_deleteArc R huv,
    adjMatrix_deleteArc R huv]
  abel

/-- Deleting row `v` and column `v` from `(D.deleteArc u v).adjMatrix R` gives the same principal
submatrix as deleting row `v` and column `v` from `adjMatrix D R`. -/
theorem adjMatrix_deleteArc_submatrix_same (D : Digraph V) (R : Type*) [Zero R] [One R]
    (u v : V) :
    (adjMatrix (D.deleteArc u v) R).submatrix (@Subtype.val V (· ≠ v)) (@Subtype.val V (· ≠ v)) =
      (adjMatrix D R).submatrix (@Subtype.val V (· ≠ v)) (@Subtype.val V (· ≠ v)) := by
  classical
  ext x y
  simp only [Matrix.submatrix_apply, adjMatrix_apply, deleteArc_adj]
  have hy : y.1 ≠ v := y.2
  simp [hy]

/-- Deleting row `v` and column `v` from `(D.deleteArc u v).inDegMatrix R` gives the same
principal submatrix as deleting row `v` and column `v` from `D.inDegMatrix R`. -/
theorem inDegMatrix_deleteArc_submatrix_same [Fintype V] [DecidableEq V] (D : Digraph V)
    (R : Type*) [Zero R] [NatCast R] (u v : V) :
    ((D.deleteArc u v).inDegMatrix R).submatrix
        (@Subtype.val V (· ≠ v)) (@Subtype.val V (· ≠ v)) =
      (D.inDegMatrix R).submatrix (@Subtype.val V (· ≠ v)) (@Subtype.val V (· ≠ v)) := by
  ext x y
  simp only [Matrix.submatrix_apply]
  by_cases hxy : x = y
  · subst hxy
    simp [inDegMatrix_apply_eq, inDegree_deleteArc_of_ne x.2]
  · have hval : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    simp [inDegMatrix_apply_ne, hval]

/-- Deleting row `v` and column `v` from `(D.deleteArc u v).lapMatrix R` gives the same principal
submatrix as deleting row `v` and column `v` from `D.lapMatrix R`. -/
theorem lapMatrix_deleteArc_submatrix_same [Fintype V] [DecidableEq V] (D : Digraph V) (R : Type*)
    [AddGroupWithOne R] (u v : V) :
    ((D.deleteArc u v).lapMatrix R).submatrix (@Subtype.val V (· ≠ v)) (@Subtype.val V (· ≠ v)) =
      (D.lapMatrix R).submatrix (@Subtype.val V (· ≠ v)) (@Subtype.val V (· ≠ v)) := by
  ext x y
  simp only [Matrix.submatrix_apply, lapMatrix_def, Matrix.sub_apply]
  have h1 := congrFun (congrFun (D.inDegMatrix_deleteArc_submatrix_same R u v) x) y
  have h2 := congrFun (congrFun (D.adjMatrix_deleteArc_submatrix_same R u v) x) y
  simp only [Matrix.submatrix_apply] at h1 h2
  rw [h1, h2]

/-- Deleting row `v` and column `v` from `(D.deleteArc u v).signlessLapMatrix R` gives the same
principal submatrix as deleting row `v` and column `v` from `D.signlessLapMatrix R`. -/
theorem signlessLapMatrix_deleteArc_submatrix_same [Fintype V] [DecidableEq V] (D : Digraph V)
    (R : Type*) [AddMonoidWithOne R] (u v : V) :
    ((D.deleteArc u v).signlessLapMatrix R).submatrix
        (@Subtype.val V (· ≠ v)) (@Subtype.val V (· ≠ v)) =
      (D.signlessLapMatrix R).submatrix (@Subtype.val V (· ≠ v)) (@Subtype.val V (· ≠ v)) := by
  ext x y
  simp only [Matrix.submatrix_apply, signlessLapMatrix_def, Matrix.add_apply]
  have h1 := congrFun (congrFun (D.inDegMatrix_deleteArc_submatrix_same R u v) x) y
  have h2 := congrFun (congrFun (D.adjMatrix_deleteArc_submatrix_same R u v) x) y
  simp only [Matrix.submatrix_apply] at h1 h2
  rw [h1, h2]

end DeleteArc

/-! ### Reindexing Invariance -/

section Reindex

variable {V W : Type*}

/-- A digraph isomorphism `φ : D.Iso E` conjugates `D.adjMatrix R` to `E.adjMatrix R`. -/
theorem adjMatrix_reindex {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (R : Type*)
    [Zero R] [One R] :
    (adjMatrix D R).reindex φ.toEquiv φ.toEquiv = adjMatrix E R := by
  classical
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, adjMatrix_apply]
  let u' : V := φ.toEquiv.symm u
  let v' : V := φ.toEquiv.symm v
  have hu' : φ u' = u := φ.toEquiv.apply_symm_apply u
  have hv' : φ v' = v := φ.toEquiv.apply_symm_apply v
  have hrel : D.Adj u' v' ↔ E.Adj u v := by
    simpa only [hu', hv'] using (φ.map_rel_iff (a := u') (b := v')).symm
  change (if D.Adj u' v' then (1 : R) else 0) = if E.Adj u v then 1 else 0
  simp only [hrel]

/-- A digraph isomorphism `φ : D.Iso E` conjugates `D.inDegMatrix R` to `E.inDegMatrix R`. -/
theorem inDegMatrix_reindex [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (R : Type*) [Zero R] [NatCast R] :
    (D.inDegMatrix R).reindex φ.toEquiv φ.toEquiv = E.inDegMatrix R := by
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  let u' : V := φ.toEquiv.symm u
  let v' : V := φ.toEquiv.symm v
  have hu' : φ u' = u := φ.toEquiv.apply_symm_apply u
  have hv' : φ v' = v := φ.toEquiv.apply_symm_apply v
  change D.inDegMatrix R u' v' = E.inDegMatrix R u v
  by_cases huv : u = v
  · subst huv
    have hdeg : D.inDegree u' = E.inDegree u := by
      rw [← hu', φ.inDegree_eq u']
    rw [show v' = u' from rfl, inDegMatrix_apply_eq, inDegMatrix_apply_eq, hdeg]
  · have huv' : u' ≠ v' := fun h ↦ huv (by rw [← hu', ← hv', h])
    rw [inDegMatrix_apply_ne D R huv', inDegMatrix_apply_ne E R huv]

/-- A digraph isomorphism `φ : D.Iso E` conjugates `D.lapMatrix R` to `E.lapMatrix R`. -/
theorem lapMatrix_reindex [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (R : Type*) [AddGroupWithOne R] :
    (D.lapMatrix R).reindex φ.toEquiv φ.toEquiv = E.lapMatrix R := by
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, lapMatrix_def, Matrix.sub_apply]
  have h1 := congrFun (congrFun (inDegMatrix_reindex φ R) u) v
  have h2 := congrFun (congrFun (adjMatrix_reindex φ R) u) v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply] at h1 h2
  rw [h1, h2]

/-- A digraph isomorphism `φ : D.Iso E` conjugates `D.signlessLapMatrix R` to
`E.signlessLapMatrix R`. -/
theorem signlessLapMatrix_reindex [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (R : Type*) [AddMonoidWithOne R] :
    (D.signlessLapMatrix R).reindex φ.toEquiv φ.toEquiv = E.signlessLapMatrix R := by
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, signlessLapMatrix_def,
    Matrix.add_apply]
  have h1 := congrFun (congrFun (inDegMatrix_reindex φ R) u) v
  have h2 := congrFun (congrFun (adjMatrix_reindex φ R) u) v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply] at h1 h2
  rw [h1, h2]

end Reindex

/-! ### Concrete Witnesses -/

section Witnesses

/-- Explicit integral Laplacian matrix of `directedCycleTwo` on `Fin 2`. -/
theorem lapMatrix_directedCycleTwo :
    directedCycleTwo.lapMatrix ℤ = Matrix.of fun u v : Fin 2 ↦ if u = v then 1 else -1 := by
  ext u v
  have hin : directedCycleTwo.inDegree u = 1 := isRegularOfDegree_directedCycleTwo.inDegree_eq u
  by_cases huv : u = v
  · subst huv
    simp [lapMatrix_apply_eq, hin, directedCycleTwo_adj]
  · simp [lapMatrix_apply_ne, huv, directedCycleTwo_adj]

/-- Explicit integral signless Laplacian matrix of `directedCycleTwo` on `Fin 2`. -/
theorem signlessLapMatrix_directedCycleTwo :
    directedCycleTwo.signlessLapMatrix ℤ = Matrix.of fun _ _ : Fin 2 ↦ 1 := by
  ext u v
  have hin : directedCycleTwo.inDegree u = 1 := isRegularOfDegree_directedCycleTwo.inDegree_eq u
  by_cases huv : u = v
  · subst huv
    simp [signlessLapMatrix_apply_eq, hin, directedCycleTwo_adj]
  · simp [signlessLapMatrix_apply_ne, huv, directedCycleTwo_adj]

/-- Concrete arc-deletion witness on `directedCycleTwo`: deleting `(0, 1)` leaves one arc, drops
the in-degree of `1` to `0`, and changes the directed Laplacian entries accordingly. -/
theorem deleteArc_directedCycleTwo_witness :
    (directedCycleTwo.deleteArc 0 1).arcCount = 1 ∧
      (directedCycleTwo.deleteArc 0 1).inDegree 0 = 1 ∧
      (directedCycleTwo.deleteArc 0 1).inDegree 1 = 0 ∧
      (directedCycleTwo.deleteArc 0 1).lapMatrix ℤ 0 0 = 1 ∧
      (directedCycleTwo.deleteArc 0 1).lapMatrix ℤ 1 1 = 0 ∧
      (directedCycleTwo.deleteArc 0 1).lapMatrix ℤ 1 0 = -1 ∧
      (directedCycleTwo.deleteArc 0 1).lapMatrix ℤ 0 1 = 0 := by
  have hadj01 : directedCycleTwo.Adj 0 1 := by decide
  have harc2 : directedCycleTwo.arcCount = 2 := by
    simpa [Fintype.card_fin] using isRegularOfDegree_directedCycleTwo.arcCount_eq
  have harc1 : (directedCycleTwo.deleteArc 0 1).arcCount = 1 := by
    have := arcCount_deleteArc_of_adj hadj01
    omega
  have hin0 : (directedCycleTwo.deleteArc 0 1).inDegree 0 = 1 := by
    rw [inDegree_deleteArc_of_adj hadj01 0]
    simp [isRegularOfDegree_directedCycleTwo.inDegree_eq 0]
  have hin1 : (directedCycleTwo.deleteArc 0 1).inDegree 1 = 0 := by
    rw [inDegree_deleteArc_of_adj hadj01 1]
    simp [isRegularOfDegree_directedCycleTwo.inDegree_eq 1]
  have hloop : (directedCycleTwo.deleteArc 0 1).IsLoopless := by
    intro v hv
    exact (deleteArc_adj _ _ _ _ _).mp hv |>.1 rfl
  refine ⟨harc1, hin0, hin1, ?_, ?_, ?_, ?_⟩
  · rw [hloop.lapMatrix_apply_eq ℤ 0, hin0]; norm_num
  · rw [hloop.lapMatrix_apply_eq ℤ 1, hin1]; norm_num
  · simp [lapMatrix_apply_ne, adjMatrix_deleteArc_apply, adjMatrix_apply, directedCycleTwo_adj]
  · simp [lapMatrix_apply_ne, adjMatrix_deleteArc_apply]

/-- Concrete asymmetric 3-vertex loopless witness on `inStar 2`: `lapMatrix ℤ` is non-symmetric,
annihilates `1` on the left (`1 ᵥ* L = 0`) while not on the right (`L *ᵥ 1 ≠ 0`), and deleting
`(1, 0)` drops `arcCount` from `2` to `1` and `inDegree 0` from `2` to `1`. -/
theorem inStar_two_lapMatrix_witness :
    (inStar 2).inDegree 0 = 2 ∧
      (inStar 2).inDegree 1 = 0 ∧
      (inStar 2).inDegree 2 = 0 ∧
      (inStar 2).lapMatrix ℤ ≠ ((inStar 2).lapMatrix ℤ)ᵀ ∧
      (1 : Fin 3 → ℤ) ᵥ* (inStar 2).lapMatrix ℤ = 0 ∧
      (inStar 2).lapMatrix ℤ *ᵥ (1 : Fin 3 → ℤ) ≠ 0 ∧
      ((inStar 2).deleteArc 1 0).arcCount = 1 ∧
      ((inStar 2).deleteArc 1 0).inDegree 0 = 1 := by
  have hne0 : ∀ u : Fin 3, u ≠ 0 ↔ u = 1 ∨ u = 2 := by decide
  have hset0 : (inStar 2).inNeighborSet 0 = ({1, 2} : Set (Fin 3)) := by
    ext u
    simp only [mem_inNeighborSet_iff, inStar_adj, and_true, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    exact hne0 u
  have hin0 : (inStar 2).inDegree 0 = 2 := by
    rw [inDegree_def, hset0, Set.ncard_pair (by decide)]
  have hin1 : (inStar 2).inDegree 1 = 0 := by
    rw [inDegree_eq_zero_iff]
    intro u hu
    exact (by decide : (1 : Fin 3) ≠ 0) ((inStar_adj 2 u 1).mp hu).2
  have hin2 : (inStar 2).inDegree 2 = 0 := by
    rw [inDegree_eq_zero_iff]
    intro u hu
    exact (by decide : (2 : Fin 3) ≠ 0) ((inStar_adj 2 u 2).mp hu).2
  have hadj10 : (inStar 2).Adj 1 0 := (inStar_adj 2 1 0).mpr ⟨by decide, rfl⟩
  have hnot01 : ¬ (inStar 2).Adj 0 1 := fun h ↦ ((inStar_adj 2 0 1).mp h).1 rfl
  have hne : (inStar 2).lapMatrix ℤ ≠ ((inStar 2).lapMatrix ℤ)ᵀ := by
    intro h
    have hpt := congrFun (congrFun h 1) 0
    have h10 : (inStar 2).lapMatrix ℤ 1 0 = -1 := by
      rw [lapMatrix_apply_ne _ _ (by decide), adjMatrix_apply_of_adj hadj10]
    have h01 : ((inStar 2).lapMatrix ℤ)ᵀ 1 0 = 0 := by
      rw [Matrix.transpose_apply, lapMatrix_apply_ne _ _ (by decide),
        adjMatrix_apply_of_not_adj hnot01, neg_zero]
    rw [h10, h01] at hpt
    norm_num at hpt
  have hout1 : (inStar 2).outDegree 1 = 1 := by
    have hset1 : (inStar 2).outNeighborSet 1 = ({0} : Set (Fin 3)) := by
      ext w
      simp only [mem_outNeighborSet_iff, inStar_adj, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by decide, h⟩⟩
    rw [outDegree_def, hset1, Set.ncard_singleton]
  have hmul : (inStar 2).lapMatrix ℤ *ᵥ (1 : Fin 3 → ℤ) ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    rw [lapMatrix_mulVec_one_apply, hin1, hout1] at h1
    norm_num at h1
  have harc2 : (inStar 2).arcCount = 2 := by
    have hrev : (inStar 2).arcCount = (outStar 2).arcCount := by
      rw [← reverse_outStar 2, arcCount_reverse]
    rw [hrev, arcCount_outStar]
  have harc1 : ((inStar 2).deleteArc 1 0).arcCount = 1 := by
    have := arcCount_deleteArc_of_adj hadj10
    omega
  have hin0' : ((inStar 2).deleteArc 1 0).inDegree 0 = 1 := by
    rw [inDegree_deleteArc_of_adj hadj10 0]
    simp [hin0]
  exact ⟨hin0, hin1, hin2, hne, vecMul_one_lapMatrix (inStar 2) ℤ, hmul, harc1, hin0'⟩

end Witnesses

end Digraph
