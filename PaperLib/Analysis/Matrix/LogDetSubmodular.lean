/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.PrincipalSubmatrix.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.Minor
public import TauCeti.Order.Lattice.Submodular

import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Koteljanskii's Principal Minor Inequality and Submodularity of Log-Determinants

For positive-semidefinite matrices $A \in M_{\iota \times \iota}(\mathbb{K})$ (`[RCLike 𝕜]`),
this module bridges the block determinant inequalities of
`TauCeti.Analysis.Matrix.PosSemidef.Determinant` to `Finset`-indexed principal minors
`Matrix.principalMinor`, proving the Finset Koteljanskii inequality
$$
  \det(A[S \cup T]) \det(A[S \cap T]) \le \det(A[S]) \det(A[T])
$$
and the disjoint Hadamard–Fischer specialization $\det(A[S \cup T]) \le \det(A[S]) \det(A[T])$.

Passing to logarithms via `Matrix.logPrincipalMinor A S = Real.log |A.principalMinor S|`, we
establish submodularity (`TauCeti.IsSubmodular`) and diminishing marginal returns for
positive-definite matrices, restricted submodularity on every positive-definite principal subblock
$A[U]$ (covering singular graph Laplacians $L$ on proper vertex subsets $U$), global extended-real
submodularity of `Matrix.elogPrincipalMinor : Finset ι → WithBot ℝ` in $[-\infty, \infty)$ for all
positive-semidefinite matrices (including singular graph Laplacians), diagonal-scaled
log-abs-minor identities and submodularity for $K = -(L \cdot \mathrm{diag}(d^{-1}))$, the exact
bordered Schur complement marginal gain formula for `logPrincipalMinor (insert j S) -`
`logPrincipalMinor S`, and concrete witnesses for strict diminishing returns, singular PSD
extended-real submodularity, and genuine (positive-minor) failure of Koteljanskii and log-det
submodularity on symmetric indefinite matrices.

## Main declarations

- **Finset Koteljanskii and Hadamard–Fischer inequalities (`PrincipalMinorInequalities`)**:
  `Matrix.PosSemidef.principalMinor_union_mul_inter_le`,
  `Matrix.PosSemidef.re_principalMinor_union_mul_inter_le`,
  `Matrix.PosSemidef.principalMinor_union_mul_inter_le_real`,
  `Matrix.PosSemidef.principalMinor_disjoint_union_le`,
  `Matrix.PosSemidef.re_principalMinor_disjoint_union_le`,
  `Matrix.PosSemidef.principalMinor_disjoint_union_le_real`
  (building on `Matrix.PosSemidef.principalMinor_nonneg` from
  `PaperLib.LinearAlgebra.Matrix.PrincipalSubmatrix.Basic`).
- **Log-principal-minor submodularity (`LogPrincipalMinor`)**:
  `Matrix.logPrincipalMinor`, `Matrix.logPrincipalMinor_def`, `Matrix.logPrincipalMinor_empty`,
  `Matrix.logPrincipalMinor_transpose`, `Matrix.logPrincipalMinor_submatrix`,
  `Matrix.PosDef.logPrincipalMinor_eq_log`,
  `Matrix.PosDef.isSubmodular_logPrincipalMinor`,
  `Matrix.PosDef.isSubmodular_log_principalMinor`,
  `Matrix.PosDef.logPrincipalMinor_insert_sub_le`,
  `Matrix.principalMinor_pos_of_subset`, `Matrix.logPrincipalMinor_eq_log_of_subset`,
  `Matrix.isSubmodular_logPrincipalMinor_subblock`,
  `Matrix.logPrincipalMinor_union_add_inter_le_of_subset`,
  `Matrix.logPrincipalMinor_insert_sub_le_of_subset`,
  `Matrix.elogPrincipalMinor`, `Matrix.elogPrincipalMinor_def`,
  `Matrix.elogPrincipalMinor_eq_bot_iff`, `Matrix.elogPrincipalMinor_eq_coe_of_ne_zero`,
  `Matrix.elogPrincipalMinor_empty`, `Matrix.elogPrincipalMinor_transpose`,
  `Matrix.elogPrincipalMinor_submatrix`, `Matrix.PosDef.elogPrincipalMinor_eq_coe`,
  `Matrix.PosDef.elogPrincipalMinor_eq_log`, `Matrix.PosSemidef.isSubmodular_elogPrincipalMinor`
  (building on `Matrix.PosDef.principalMinor_pos`).
- **Diagonal-scaled log-abs-minor submodularity (`DiagonalScaling`)**:
  `Matrix.principalMinor_mul_diagonal`, `Matrix.principalMinor_neg_mul_diagonal`,
  `Matrix.abs_principalMinor_neg_mul_diagonal_inv_pos`,
  `Matrix.logPrincipalMinor_neg_mul_diagonal_inv_eq`,
  `Matrix.isSubmodular_logPrincipalMinor_neg_mul_diagonal_inv_subblock`,
  `Matrix.logPrincipalMinor_neg_mul_diagonal_inv_union_add_inter_le`.
- **Bordered Schur complement marginal gain (`BorderedSchur`)**:
  `Matrix.principalMinor_insert_eq_mul_schur`,
  `Matrix.logPrincipalMinor_insert_sub_eq_log_abs_schur`,
  `Matrix.PosDef.schur_pivot_pos`,
  `Matrix.PosDef.logPrincipalMinor_insert_sub_eq_log_schur`.
- **Non-vacuity and sharpness witnesses (`Witnesses`)**:
  `Matrix.logDetSubmodWitnessMatrix`, `Matrix.logDetSubmodWitnessMatrix_def`,
  `Matrix.logDetSubmodWitnessMatrix_apply`, `Matrix.posDef_logDetSubmodWitnessMatrix`,
  `Matrix.logDetSubmodWitnessMatrix_strict_diminishing_returns`,
  `Matrix.singularLaplacianWitnessMatrix`, `Matrix.singularLaplacianWitnessMatrix_def`,
  `Matrix.singularLaplacianWitnessMatrix_apply`,
  `Matrix.posSemidef_singularLaplacianWitnessMatrix`,
  `Matrix.det_singularLaplacianWitnessMatrix`,
  `Matrix.posDef_singularLaplacianWitnessMatrix_singleton`,
  `Matrix.isSubmodular_elogPrincipalMinor_singularLaplacianWitness`,
  `Matrix.indefiniteSubmodCounterexampleMatrix`,
  `Matrix.indefiniteSubmodCounterexampleMatrix_def`,
  `Matrix.indefiniteSubmodCounterexampleMatrix_apply`,
  `Matrix.isHermitian_indefiniteSubmodCounterexampleMatrix`,
  `Matrix.not_posSemidef_indefiniteSubmodCounterexampleMatrix`,
  `Matrix.not_koteljanskii_indefiniteSubmodCounterexample`,
  `Matrix.not_isSubmodular_elogPrincipalMinor_indefiniteSubmodCounterexample`,
  `Matrix.not_isSubmodular_logPrincipalMinor_indefiniteSubmodCounterexample`,
  `Matrix.not_isSubmodular_log_principalMinor_indefiniteSubmodCounterexample`.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Finset Koteljanskii and Hadamard–Fischer Principal Minor Inequalities -/

section PrincipalMinorInequalities

open scoped ComplexOrder

variable {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι]

private noncomputable def unionEquivSumInterSdiff {S T : Finset ι} :
    (↥(S ∩ T) ⊕ (↥(S \ T) ⊕ ↥(T \ S))) ≃ ↥(S ∪ T) where
  toFun
    | .inl x => ⟨x.1, Finset.mem_union_left T (Finset.mem_inter.mp x.2).1⟩
    | .inr (.inl y) => ⟨y.1, Finset.mem_union_left T (Finset.mem_sdiff.mp y.2).1⟩
    | .inr (.inr z) => ⟨z.1, Finset.mem_union_right S (Finset.mem_sdiff.mp z.2).1⟩
  invFun x :=
    if hxS : x.1 ∈ S then
      if hxT : x.1 ∈ T then .inl ⟨x.1, Finset.mem_inter.mpr ⟨hxS, hxT⟩⟩
      else .inr (.inl ⟨x.1, Finset.mem_sdiff.mpr ⟨hxS, hxT⟩⟩)
    else
      .inr (.inr ⟨x.1, Finset.mem_sdiff.mpr
        ⟨(Finset.mem_union.mp x.2).resolve_left hxS, hxS⟩⟩)
  left_inv x := by
    rcases x with x | y | z
    · simp [(Finset.mem_inter.mp x.2).1, (Finset.mem_inter.mp x.2).2]
    · simp [(Finset.mem_sdiff.mp y.2).1, (Finset.mem_sdiff.mp y.2).2]
    · simp [(Finset.mem_sdiff.mp z.2).2]
  right_inv x := by
    by_cases hxS : x.1 ∈ S
    · by_cases hxT : x.1 ∈ T <;> simp [hxS, hxT]
    · simp [hxS]

private noncomputable def leftEquivSumInterSdiff (S T : Finset ι) :
    (↥(S ∩ T) ⊕ ↥(S \ T)) ≃ ↥S where
  toFun
    | .inl x => ⟨x.1, (Finset.mem_inter.mp x.2).1⟩
    | .inr y => ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩
  invFun x :=
    if hxT : x.1 ∈ T then .inl ⟨x.1, Finset.mem_inter.mpr ⟨x.2, hxT⟩⟩
    else .inr ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hxT⟩⟩
  left_inv x := by
    rcases x with x | y
    · simp [(Finset.mem_inter.mp x.2).2]
    · simp [(Finset.mem_sdiff.mp y.2).2]
  right_inv x := by
    by_cases hxT : x.1 ∈ T <;> simp [hxT]

private noncomputable def rightEquivSumInterSdiff (S T : Finset ι) :
    (↥(S ∩ T) ⊕ ↥(T \ S)) ≃ ↥T where
  toFun
    | .inl x => ⟨x.1, (Finset.mem_inter.mp x.2).2⟩
    | .inr z => ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩
  invFun x :=
    if hxS : x.1 ∈ S then .inl ⟨x.1, Finset.mem_inter.mpr ⟨hxS, x.2⟩⟩
    else .inr ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hxS⟩⟩
  left_inv x := by
    rcases x with x | z
    · simp [(Finset.mem_inter.mp x.2).1]
    · simp [(Finset.mem_sdiff.mp z.2).2]
  right_inv x := by
    by_cases hxS : x.1 ∈ S <;> simp [hxS]

/-- **Finset Koteljanskii inequality**: for a positive-semidefinite matrix `A` over `𝕜`
(`[RCLike 𝕜]`) and arbitrary finite index subsets `S, T : Finset ι`,
`A.principalMinor (S ∪ T) * A.principalMinor (S ∩ T) ≤ A.principalMinor S * A.principalMinor T`. -/
theorem PosSemidef.principalMinor_union_mul_inter_le {A : Matrix ι ι 𝕜} (hA : A.PosSemidef)
    (S T : Finset ι) :
    A.principalMinor (S ∪ T) * A.principalMinor (S ∩ T) ≤
      A.principalMinor S * A.principalMinor T := by
  let eU := unionEquivSumInterSdiff (S := S) (T := T)
  let eS := leftEquivSumInterSdiff S T
  let eT := rightEquivSumInterSdiff S T
  let A₀ : Matrix ↥(S ∩ T) ↥(S ∩ T) 𝕜 := A.submatrix Subtype.val Subtype.val
  let B₀ : Matrix ↥(S ∩ T) ↥(S \ T) 𝕜 := A.submatrix Subtype.val Subtype.val
  let C₀ : Matrix ↥(S ∩ T) ↥(T \ S) 𝕜 := A.submatrix Subtype.val Subtype.val
  let D₀ : Matrix ↥(S \ T) ↥(S \ T) 𝕜 := A.submatrix Subtype.val Subtype.val
  let E₀ : Matrix ↥(S \ T) ↥(T \ S) 𝕜 := A.submatrix Subtype.val Subtype.val
  let F₀ : Matrix ↥(T \ S) ↥(T \ S) 𝕜 := A.submatrix Subtype.val Subtype.val
  have hherm : ∀ i j : ι, star (A j i) = A i j := fun i j ↦ hA.isHermitian.apply i j
  have hU_eq :
      (A.submatrix (Subtype.val : ↥(S ∪ T) → ι) Subtype.val).submatrix eU eU =
        fromBlocks A₀ (fromCols B₀ C₀) (fromCols B₀ C₀)ᴴ (fromBlocks D₀ E₀ E₀ᴴ F₀) := by
    ext (x | y | z) (x' | y' | z') <;>
      simp [A₀, B₀, C₀, D₀, E₀, F₀, eU, unionEquivSumInterSdiff, conjTranspose_apply, hherm]
  have hS_eq :
      (A.submatrix (Subtype.val : ↥S → ι) Subtype.val).submatrix eS eS =
        fromBlocks A₀ B₀ B₀ᴴ D₀ := by
    ext (x | y) (x' | y') <;>
      simp [A₀, B₀, D₀, eS, leftEquivSumInterSdiff, conjTranspose_apply, hherm]
  have hT_eq :
      (A.submatrix (Subtype.val : ↥T → ι) Subtype.val).submatrix eT eT =
        fromBlocks A₀ C₀ C₀ᴴ F₀ := by
    ext (x | z) (x' | z') <;>
      simp [A₀, C₀, F₀, eT, rightEquivSumInterSdiff, conjTranspose_apply, hherm]
  have hpsd : (fromBlocks A₀ (fromCols B₀ C₀) (fromCols B₀ C₀)ᴴ
      (fromBlocks D₀ E₀ E₀ᴴ F₀)).PosSemidef := by
    rw [← hU_eq, submatrix_submatrix]
    exact hA.submatrix (Subtype.val ∘ eU)
  have hkot := hpsd.det_mul_det_fromBlocks_le
  rw [← hU_eq, ← hS_eq, ← hT_eq, det_submatrix_equiv_self, det_submatrix_equiv_self,
    det_submatrix_equiv_self] at hkot
  rw [principalMinor_def, principalMinor_def, principalMinor_def, principalMinor_def, mul_comm]
  exact hkot

/-- Real-part formulation of the **Finset Koteljanskii inequality** for `[RCLike 𝕜]`. -/
theorem PosSemidef.re_principalMinor_union_mul_inter_le {A : Matrix ι ι 𝕜} (hA : A.PosSemidef)
    (S T : Finset ι) :
    RCLike.re (A.principalMinor (S ∪ T)) * RCLike.re (A.principalMinor (S ∩ T)) ≤
      RCLike.re (A.principalMinor S) * RCLike.re (A.principalMinor T) := by
  have h := RCLike.re_le_re (hA.principalMinor_union_mul_inter_le S T)
  have hreal (U : Finset ι) : ((RCLike.re (A.principalMinor U) : ℝ) : 𝕜) = A.principalMinor U := by
    rw [principalMinor_def]
    exact (hA.submatrix (Subtype.val : U → ι)).isHermitian.ofReal_re_det
  conv_lhs at h =>
    rw [← hreal (S ∪ T), ← hreal (S ∩ T), ← RCLike.ofReal_mul, RCLike.ofReal_re]
  conv_rhs at h =>
    rw [← hreal S, ← hreal T, ← RCLike.ofReal_mul, RCLike.ofReal_re]
  exact h

/-- **Finset Hadamard–Fischer inequality** for disjoint finite subsets `S` and `T`:
`A.principalMinor (S ∪ T) ≤ A.principalMinor S * A.principalMinor T`. -/
theorem PosSemidef.principalMinor_disjoint_union_le {A : Matrix ι ι 𝕜} (hA : A.PosSemidef)
    {S T : Finset ι} (hST : Disjoint S T) :
    A.principalMinor (S ∪ T) ≤ A.principalMinor S * A.principalMinor T := by
  have h := hA.principalMinor_union_mul_inter_le S T
  rw [Finset.disjoint_iff_inter_eq_empty.mp hST, principalMinor_empty, mul_one] at h
  exact h

/-- Real-part formulation of the **Finset Hadamard–Fischer inequality** for disjoint subsets. -/
theorem PosSemidef.re_principalMinor_disjoint_union_le {A : Matrix ι ι 𝕜} (hA : A.PosSemidef)
    {S T : Finset ι} (hST : Disjoint S T) :
    RCLike.re (A.principalMinor (S ∪ T)) ≤
      RCLike.re (A.principalMinor S) * RCLike.re (A.principalMinor T) := by
  have h := hA.re_principalMinor_union_mul_inter_le S T
  rw [Finset.disjoint_iff_inter_eq_empty.mp hST, principalMinor_empty, RCLike.one_re, mul_one] at h
  exact h

end PrincipalMinorInequalities

section RealPrincipalMinorInequalities

variable {ι : Type*} [DecidableEq ι]

/-- Real specialization of the **Finset Koteljanskii inequality** (usable without `ComplexOrder`
in scope). -/
theorem PosSemidef.principalMinor_union_mul_inter_le_real {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (S T : Finset ι) :
    A.principalMinor (S ∪ T) * A.principalMinor (S ∩ T) ≤
      A.principalMinor S * A.principalMinor T :=
  hA.principalMinor_union_mul_inter_le S T

/-- Real specialization of the **Finset Hadamard–Fischer inequality** for disjoint subsets
(usable without `ComplexOrder` in scope). -/
theorem PosSemidef.principalMinor_disjoint_union_le_real {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {S T : Finset ι} (hST : Disjoint S T) :
    A.principalMinor (S ∪ T) ≤ A.principalMinor S * A.principalMinor T :=
  hA.principalMinor_disjoint_union_le hST

end RealPrincipalMinorInequalities

/-! ### 2. Submodularity of `logPrincipalMinor` on `PosDef` Matrices and Subblocks -/

section LogPrincipalMinor

variable {ι : Type*} [DecidableEq ι]

/-- The logarithmic absolute principal minor `S ↦ Real.log |A.principalMinor S|`. Taking the
absolute value accommodates both positive-definite matrices (`det > 0`) and signed/negated
Laplacian kernels `K = -(L * diagonal d⁻¹)` where `(-1) ^ #S` appears. -/
noncomputable def logPrincipalMinor (A : Matrix ι ι ℝ) (S : Finset ι) : ℝ :=
  Real.log |A.principalMinor S|

/-- Definitional expansion of `Matrix.logPrincipalMinor`. -/
theorem logPrincipalMinor_def (A : Matrix ι ι ℝ) (S : Finset ι) :
    A.logPrincipalMinor S = Real.log |A.principalMinor S| := rfl

/-- The empty logarithmic principal minor vanishes (`Real.log |1| = 0`). -/
@[simp, grind =]
theorem logPrincipalMinor_empty (A : Matrix ι ι ℝ) : A.logPrincipalMinor ∅ = 0 := by
  rw [logPrincipalMinor_def, principalMinor_empty, abs_one, Real.log_one]

/-- Transposition preserves `Matrix.logPrincipalMinor`. -/
@[simp]
theorem logPrincipalMinor_transpose (A : Matrix ι ι ℝ) (S : Finset ι) :
    Aᵀ.logPrincipalMinor S = A.logPrincipalMinor S := by
  rw [logPrincipalMinor_def, logPrincipalMinor_def, principalMinor_transpose]

/-- Restricting along an embedding `e : ι ↪ κ` maps `logPrincipalMinor` to `S.map e`. -/
theorem logPrincipalMinor_submatrix {κ : Type*} [DecidableEq κ] (A : Matrix κ κ ℝ) (e : ι ↪ κ)
    (S : Finset ι) : (A.submatrix e e).logPrincipalMinor S = A.logPrincipalMinor (S.map e) := by
  rw [logPrincipalMinor_def, logPrincipalMinor_def, principalMinor_submatrix]

/-- For a positive-definite real matrix `A`,
`A.logPrincipalMinor S = Real.log (A.principalMinor S)`. -/
theorem PosDef.logPrincipalMinor_eq_log {A : Matrix ι ι ℝ} (hA : A.PosDef) (S : Finset ι) :
    A.logPrincipalMinor S = Real.log (A.principalMinor S) := by
  rw [logPrincipalMinor_def, abs_of_pos (hA.principalMinor_pos S)]

/-- **Submodularity of log-principal minors**: for any positive-definite real matrix `A`,
`A.logPrincipalMinor` satisfies `TauCeti.IsSubmodular`. -/
theorem PosDef.isSubmodular_logPrincipalMinor {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    TauCeti.IsSubmodular A.logPrincipalMinor := by
  rw [TauCeti.isSubmodular_def]
  intro S T
  have hpos (U : Finset ι) : 0 < A.principalMinor U := hA.principalMinor_pos U
  rw [hA.logPrincipalMinor_eq_log, hA.logPrincipalMinor_eq_log,
    hA.logPrincipalMinor_eq_log, hA.logPrincipalMinor_eq_log,
    ← Real.log_mul (hpos _).ne' (hpos _).ne',
    ← Real.log_mul (hpos _).ne' (hpos _).ne']
  exact Real.log_le_log (mul_pos (hpos _) (hpos _))
    (hA.posSemidef.principalMinor_union_mul_inter_le_real S T)

/-- **Submodularity of `S ↦ Real.log (A.principalMinor S)`** for any positive-definite real
matrix `A`. -/
theorem PosDef.isSubmodular_log_principalMinor {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    TauCeti.IsSubmodular (fun S : Finset ι ↦ Real.log (A.principalMinor S)) := by
  rw [TauCeti.isSubmodular_def]
  intro S T
  simpa only [← hA.logPrincipalMinor_eq_log] using hA.isSubmodular_logPrincipalMinor.apply S T

/-- **Diminishing marginal returns** for `logPrincipalMinor` on a positive-definite real matrix `A`:
if `X ⊆ Y` and `j ∉ Y`, then adding `j` to `Y` increases `logPrincipalMinor` by at most adding `j`
to `X`. -/
theorem PosDef.logPrincipalMinor_insert_sub_le {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {X Y : Finset ι} {j : ι} (hXY : X ⊆ Y) (hj : j ∉ Y) :
    A.logPrincipalMinor (insert j Y) - A.logPrincipalMinor Y ≤
      A.logPrincipalMinor (insert j X) - A.logPrincipalMinor X := by
  have hsub := hA.isSubmodular_logPrincipalMinor.apply (insert j X) Y
  have hunion : insert j X ∪ Y = insert j Y := by
    rw [Finset.insert_union, Finset.union_eq_right.mpr hXY]
  have hinter : insert j X ∩ Y = X := by
    rw [Finset.insert_inter_of_notMem hj, Finset.inter_eq_left.mpr hXY]
  rw [hunion, hinter] at hsub
  linarith

/-- On any subset `S ⊆ U` of a positive-definite principal block `A[U]`,
`0 < A.principalMinor S`. -/
theorem principalMinor_pos_of_subset {A : Matrix ι ι ℝ} {U : Finset ι}
    (hU : (A.submatrix (Subtype.val : U → ι) Subtype.val).PosDef) {S : Finset ι} (hSU : S ⊆ U) :
    0 < A.principalMinor S := by
  let S' : Finset U := S.subtype (· ∈ U)
  have hmap : S'.map ⟨Subtype.val, Subtype.val_injective⟩ = S :=
    Finset.subtype_map_of_mem (fun _ hx ↦ hSU hx)
  rw [← hmap, ← principalMinor_submatrix]
  exact hU.principalMinor_pos S'

/-- On any subset `S ⊆ U` of a positive-definite principal block `A[U]`,
`A.logPrincipalMinor S = Real.log (A.principalMinor S)`. -/
theorem logPrincipalMinor_eq_log_of_subset {A : Matrix ι ι ℝ} {U : Finset ι}
    (hU : (A.submatrix (Subtype.val : U → ι) Subtype.val).PosDef) {S : Finset ι} (hSU : S ⊆ U) :
    A.logPrincipalMinor S = Real.log (A.principalMinor S) := by
  rw [logPrincipalMinor_def, abs_of_pos (principalMinor_pos_of_subset hU hSU)]

/-- **Restricted-subset submodularity** on `Finset U`: if the principal submatrix `A[U]` is
positive definite (such as a grounded subblock of a singular graph Laplacian), then
`S ↦ A.logPrincipalMinor (S.map ⟨Subtype.val, Subtype.val_injective⟩)` is `TauCeti.IsSubmodular`
on `Finset U`. -/
theorem isSubmodular_logPrincipalMinor_subblock {A : Matrix ι ι ℝ} {U : Finset ι}
    (hU : (A.submatrix (Subtype.val : U → ι) Subtype.val).PosDef) :
    TauCeti.IsSubmodular
      (fun S : Finset U ↦ A.logPrincipalMinor (S.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
  have heq : (fun S : Finset U ↦
      A.logPrincipalMinor (S.map ⟨Subtype.val, Subtype.val_injective⟩)) =
      (A.submatrix (Subtype.val : U → ι) Subtype.val).logPrincipalMinor := by
    funext S
    exact (logPrincipalMinor_submatrix A ⟨Subtype.val, Subtype.val_injective⟩ S).symm
  rw [heq]
  exact hU.isSubmodular_logPrincipalMinor

/-- **Restricted-subset submodular inequality**: if `A[U]` is positive definite and `X, Y ⊆ U`,
then `A.logPrincipalMinor (X ∪ Y) + A.logPrincipalMinor (X ∩ Y) ≤
A.logPrincipalMinor X + A.logPrincipalMinor Y`. -/
theorem logPrincipalMinor_union_add_inter_le_of_subset {A : Matrix ι ι ℝ} {U : Finset ι}
    (hU : (A.submatrix (Subtype.val : U → ι) Subtype.val).PosDef) {X Y : Finset ι}
    (hX : X ⊆ U) (hY : Y ⊆ U) :
    A.logPrincipalMinor (X ∪ Y) + A.logPrincipalMinor (X ∩ Y) ≤
      A.logPrincipalMinor X + A.logPrincipalMinor Y := by
  let e : U ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let X' : Finset U := X.subtype (· ∈ U)
  let Y' : Finset U := Y.subtype (· ∈ U)
  have hXmap : X'.map e = X := Finset.subtype_map_of_mem (fun _ hx ↦ hX hx)
  have hYmap : Y'.map e = Y := Finset.subtype_map_of_mem (fun _ hx ↦ hY hx)
  have hUmap : (X' ∪ Y').map e = X ∪ Y := by rw [Finset.map_union, hXmap, hYmap]
  have hImap : (X' ∩ Y').map e = X ∩ Y := by rw [Finset.map_inter, hXmap, hYmap]
  have hsub := (isSubmodular_logPrincipalMinor_subblock hU).apply X' Y'
  change A.logPrincipalMinor ((X' ∪ Y').map e) + A.logPrincipalMinor ((X' ∩ Y').map e) ≤
      A.logPrincipalMinor (X'.map e) + A.logPrincipalMinor (Y'.map e) at hsub
  rwa [hUmap, hImap, hXmap, hYmap] at hsub

/-- **Restricted-subset diminishing marginal returns**: if `A[U]` is positive definite,
`X ⊆ Y ⊆ U`, and `j ∈ U \ Y`, then adding `j` to `Y` gains at most adding `j` to `X`. -/
theorem logPrincipalMinor_insert_sub_le_of_subset {A : Matrix ι ι ℝ} {U : Finset ι}
    (hU : (A.submatrix (Subtype.val : U → ι) Subtype.val).PosDef) {X Y : Finset ι} {j : ι}
    (hXY : X ⊆ Y) (hYU : Y ⊆ U) (hjU : j ∈ U) (hjY : j ∉ Y) :
    A.logPrincipalMinor (insert j Y) - A.logPrincipalMinor Y ≤
      A.logPrincipalMinor (insert j X) - A.logPrincipalMinor X := by
  have hsub := logPrincipalMinor_union_add_inter_le_of_subset hU
    (Finset.insert_subset_iff.mpr ⟨hjU, hXY.trans hYU⟩) hYU
  have hunion : insert j X ∪ Y = insert j Y := by
    rw [Finset.insert_union, Finset.union_eq_right.mpr hXY]
  have hinter : insert j X ∩ Y = X := by
    rw [Finset.insert_inter_of_notMem hjY, Finset.inter_eq_left.mpr hXY]
  rw [hunion, hinter] at hsub
  linarith

/-- The extended-real logarithmic absolute principal minor in $[-\infty, \infty)$ (`WithBot ℝ`),
mapping singular principal blocks (`A.principalMinor S = 0`) to `⊥` ($-\infty$) and nonsingular
blocks to `↑(Real.log |A.principalMinor S|)`. Unlike the real-valued totalization
`Matrix.logPrincipalMinor` (which maps `0` to `Real.log 0 = 0`), `Matrix.elogPrincipalMinor` is
globally submodular on every positive-semidefinite matrix, including singular graph Laplacians. -/
noncomputable def elogPrincipalMinor (A : Matrix ι ι ℝ) (S : Finset ι) : WithBot ℝ :=
  if A.principalMinor S = 0 then ⊥ else (Real.log |A.principalMinor S| : WithBot ℝ)

/-- Definitional expansion of `Matrix.elogPrincipalMinor`. -/
theorem elogPrincipalMinor_def (A : Matrix ι ι ℝ) (S : Finset ι) :
    A.elogPrincipalMinor S =
      if A.principalMinor S = 0 then ⊥ else (Real.log |A.principalMinor S| : WithBot ℝ) := rfl

/-- `A.elogPrincipalMinor S = ⊥` if and only if the principal minor `A.principalMinor S` vanishes.
-/
theorem elogPrincipalMinor_eq_bot_iff (A : Matrix ι ι ℝ) (S : Finset ι) :
    A.elogPrincipalMinor S = ⊥ ↔ A.principalMinor S = 0 := by
  by_cases hS : A.principalMinor S = 0 <;> simp [elogPrincipalMinor_def, hS]

/-- When `A.principalMinor S ≠ 0`, `A.elogPrincipalMinor S` coincides with the coercion of
`A.logPrincipalMinor S`. -/
theorem elogPrincipalMinor_eq_coe_of_ne_zero {A : Matrix ι ι ℝ} {S : Finset ι}
    (hS : A.principalMinor S ≠ 0) :
    A.elogPrincipalMinor S = (A.logPrincipalMinor S : WithBot ℝ) := by
  simp [elogPrincipalMinor_def, logPrincipalMinor_def, hS]

/-- The empty extended-real logarithmic principal minor vanishes (`↑(Real.log |1|) = 0`). -/
@[simp, grind =]
theorem elogPrincipalMinor_empty (A : Matrix ι ι ℝ) : A.elogPrincipalMinor ∅ = 0 := by
  rw [elogPrincipalMinor_def, principalMinor_empty]
  simp [Real.log_one]

/-- Transposition preserves `Matrix.elogPrincipalMinor`. -/
@[simp]
theorem elogPrincipalMinor_transpose (A : Matrix ι ι ℝ) (S : Finset ι) :
    Aᵀ.elogPrincipalMinor S = A.elogPrincipalMinor S := by
  rw [elogPrincipalMinor_def, elogPrincipalMinor_def, principalMinor_transpose]

/-- Restricting along an embedding `e : ι ↪ κ` maps `elogPrincipalMinor` to `S.map e`. -/
theorem elogPrincipalMinor_submatrix {κ : Type*} [DecidableEq κ] (A : Matrix κ κ ℝ) (e : ι ↪ κ)
    (S : Finset ι) :
    (A.submatrix e e).elogPrincipalMinor S = A.elogPrincipalMinor (S.map e) := by
  rw [elogPrincipalMinor_def, elogPrincipalMinor_def, principalMinor_submatrix]

/-- For a positive-definite real matrix `A`, `A.elogPrincipalMinor S` equals the coercion of
`A.logPrincipalMinor S`. -/
theorem PosDef.elogPrincipalMinor_eq_coe {A : Matrix ι ι ℝ} (hA : A.PosDef) (S : Finset ι) :
    A.elogPrincipalMinor S = (A.logPrincipalMinor S : WithBot ℝ) :=
  elogPrincipalMinor_eq_coe_of_ne_zero (hA.principalMinor_pos S).ne'

/-- For a positive-definite real matrix `A`, `A.elogPrincipalMinor S` equals
`↑(Real.log (A.principalMinor S))`. -/
theorem PosDef.elogPrincipalMinor_eq_log {A : Matrix ι ι ℝ} (hA : A.PosDef) (S : Finset ι) :
    A.elogPrincipalMinor S = (Real.log (A.principalMinor S) : WithBot ℝ) := by
  rw [hA.elogPrincipalMinor_eq_coe, hA.logPrincipalMinor_eq_log]

/-- **Global extended-real log-det submodularity for all positive-semidefinite matrices**: for
every positive-semidefinite real matrix `A` (possibly singular, such as a graph Laplacian),
`A.elogPrincipalMinor : Finset ι → WithBot ℝ` satisfies `TauCeti.IsSubmodular` on the entire
Boolean lattice `Finset ι`. -/
theorem PosSemidef.isSubmodular_elogPrincipalMinor {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    TauCeti.IsSubmodular A.elogPrincipalMinor := by
  rw [TauCeti.isSubmodular_def]
  intro S T
  by_cases hU : A.principalMinor (S ∪ T) = 0
  · change A.elogPrincipalMinor (S ∪ T) + A.elogPrincipalMinor (S ∩ T) ≤
      A.elogPrincipalMinor S + A.elogPrincipalMinor T
    rw [(elogPrincipalMinor_eq_bot_iff A (S ∪ T)).mpr hU, WithBot.bot_add]
    exact bot_le
  · by_cases hI : A.principalMinor (S ∩ T) = 0
    · change A.elogPrincipalMinor (S ∪ T) + A.elogPrincipalMinor (S ∩ T) ≤
        A.elogPrincipalMinor S + A.elogPrincipalMinor T
      rw [(elogPrincipalMinor_eq_bot_iff A (S ∩ T)).mpr hI, WithBot.add_bot]
      exact bot_le
    · have hnonneg (U : Finset ι) : 0 ≤ A.principalMinor U := hA.principalMinor_nonneg U
      have hUpos : 0 < A.principalMinor (S ∪ T) := lt_of_le_of_ne (hnonneg _) (Ne.symm hU)
      have hIpos : 0 < A.principalMinor (S ∩ T) := lt_of_le_of_ne (hnonneg _) (Ne.symm hI)
      have hkot := hA.principalMinor_union_mul_inter_le_real S T
      have hprod_pos : 0 < A.principalMinor S * A.principalMinor T :=
        lt_of_lt_of_le (mul_pos hUpos hIpos) hkot
      have hSne : A.principalMinor S ≠ 0 := fun h0 ↦ by simp [h0] at hprod_pos
      have hTne : A.principalMinor T ≠ 0 := fun h0 ↦ by simp [h0] at hprod_pos
      have hSpos : 0 < A.principalMinor S := lt_of_le_of_ne (hnonneg _) (Ne.symm hSne)
      have hTpos : 0 < A.principalMinor T := lt_of_le_of_ne (hnonneg _) (Ne.symm hTne)
      change A.elogPrincipalMinor (S ∪ T) + A.elogPrincipalMinor (S ∩ T) ≤
        A.elogPrincipalMinor S + A.elogPrincipalMinor T
      rw [elogPrincipalMinor_eq_coe_of_ne_zero hU, elogPrincipalMinor_eq_coe_of_ne_zero hI,
        elogPrincipalMinor_eq_coe_of_ne_zero hSne, elogPrincipalMinor_eq_coe_of_ne_zero hTne,
        ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe,
        logPrincipalMinor_def, logPrincipalMinor_def, logPrincipalMinor_def, logPrincipalMinor_def,
        abs_of_pos hUpos, abs_of_pos hIpos, abs_of_pos hSpos, abs_of_pos hTpos,
        ← Real.log_mul hU hI, ← Real.log_mul hSne hTne]
      exact Real.log_le_log (mul_pos hUpos hIpos) hkot

end LogPrincipalMinor

/-! ### 3. Diagonal-Scaled Log-Abs-Minor Identity and Submodularity -/

section DiagonalScaling

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Right-multiplying `A` by `diagonal d` multiplies its principal minor on `S` by
`∏ i ∈ S, d i`. -/
theorem principalMinor_mul_diagonal {R : Type*} [CommRing R] (A : Matrix ι ι R) (d : ι → R)
    (S : Finset ι) :
    (A * diagonal d).principalMinor S = A.principalMinor S * ∏ i ∈ S, d i := by
  rw [← principalMinor_transpose, transpose_mul, diagonal_transpose]
  have hmat : diagonal d * Aᵀ = of fun i j ↦ d i * Aᵀ i j := by
    ext i j
    simp [diagonal_mul]
  rw [hmat, principalMinor_mul_column, principalMinor_transpose, mul_comm]

/-- Right-multiplying `-A` by `diagonal d` multiplies the principal minor on `S` by
`(-1) ^ S.card * ∏ i ∈ S, d i`. -/
theorem principalMinor_neg_mul_diagonal {R : Type*} [CommRing R] (A : Matrix ι ι R) (d : ι → R)
    (S : Finset ι) :
    ((-A) * diagonal d).principalMinor S = (-1) ^ S.card * A.principalMinor S * ∏ i ∈ S, d i := by
  rw [Matrix.neg_mul, ← neg_one_smul R (A * diagonal d), principalMinor_smul,
    principalMinor_mul_diagonal]
  ring

/-- For `K = -(L * diagonal (fun i ↦ (d i)⁻¹))` with `L[U]` positive definite and `0 < d i` on
`U`, every principal minor of `K` on `S ⊆ U` has strictly positive absolute value. -/
theorem abs_principalMinor_neg_mul_diagonal_inv_pos {L : Matrix ι ι ℝ} {U : Finset ι}
    (hU : (L.submatrix (Subtype.val : U → ι) Subtype.val).PosDef)
    {d : ι → ℝ} (hd : ∀ i ∈ U, 0 < d i) {S : Finset ι} (hSU : S ⊆ U) :
    0 < |(-(L * diagonal (fun i ↦ (d i)⁻¹))).principalMinor S| := by
  rw [← Matrix.neg_mul, principalMinor_neg_mul_diagonal, abs_mul, abs_mul,
    show |(-1 : ℝ) ^ S.card| = 1 by rw [abs_pow, abs_neg, abs_one, one_pow], one_mul]
  refine mul_pos (abs_pos.mpr (principalMinor_pos_of_subset hU hSU).ne') ?_
  rw [abs_of_pos (Finset.prod_pos fun i hi ↦ inv_pos.mpr (hd i (hSU hi)))]
  exact Finset.prod_pos fun i hi ↦ inv_pos.mpr (hd i (hSU hi))

/-- **Diagonal-scaled log-abs-minor identity**: for `K = -(L * diagonal (fun i ↦ (d i)⁻¹))`
with `L[U]` positive definite and `0 < d i` on `U`, for every `S ⊆ U`,
`K.logPrincipalMinor S = L.logPrincipalMinor S - ∑ i ∈ S, Real.log (d i)`. -/
theorem logPrincipalMinor_neg_mul_diagonal_inv_eq {L : Matrix ι ι ℝ} {U : Finset ι}
    (hU : (L.submatrix (Subtype.val : U → ι) Subtype.val).PosDef)
    {d : ι → ℝ} (hd : ∀ i ∈ U, 0 < d i) {S : Finset ι} (hSU : S ⊆ U) :
    (-(L * diagonal (fun i ↦ (d i)⁻¹))).logPrincipalMinor S =
      L.logPrincipalMinor S - ∑ i ∈ S, Real.log (d i) := by
  have hLpos : 0 < L.principalMinor S := principalMinor_pos_of_subset hU hSU
  have hdpos : ∀ i ∈ S, 0 < d i := fun i hi ↦ hd i (hSU hi)
  have hprod_pos : 0 < ∏ i ∈ S, (d i)⁻¹ :=
    Finset.prod_pos fun i hi ↦ inv_pos.mpr (hdpos i hi)
  rw [logPrincipalMinor_def, ← Matrix.neg_mul, principalMinor_neg_mul_diagonal,
    abs_mul, abs_mul,
    show |(-1 : ℝ) ^ S.card| = 1 by rw [abs_pow, abs_neg, abs_one, one_pow], one_mul,
    abs_of_pos hLpos, abs_of_pos hprod_pos,
    Real.log_mul hLpos.ne' hprod_pos.ne',
    Real.log_prod fun i hi ↦ (inv_pos.mpr (hdpos i hi)).ne']
  simp_rw [Real.log_inv]
  rw [← logPrincipalMinor_eq_log_of_subset hU hSU, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- **Diagonal-scaled log-abs-minor submodularity** on `Finset U`: for
`K = -(L * diagonal (fun i ↦ (d i)⁻¹))` with `L[U]` positive definite and `0 < d i` on `U`,
`S ↦ K.logPrincipalMinor (S.map ⟨Subtype.val, Subtype.val_injective⟩)` is `TauCeti.IsSubmodular`
on `Finset U`. -/
theorem isSubmodular_logPrincipalMinor_neg_mul_diagonal_inv_subblock
    {L : Matrix ι ι ℝ} {U : Finset ι}
    (hU : (L.submatrix (Subtype.val : U → ι) Subtype.val).PosDef)
    {d : ι → ℝ} (hd : ∀ i ∈ U, 0 < d i) :
    TauCeti.IsSubmodular (fun S : Finset U ↦
      (-(L * diagonal (fun i ↦ (d i)⁻¹))).logPrincipalMinor
        (S.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
  let e : U ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  have heq : (fun S : Finset U ↦
      (-(L * diagonal (fun i ↦ (d i)⁻¹))).logPrincipalMinor (S.map e)) =
      fun S : Finset U ↦ L.logPrincipalMinor (S.map e) + ∑ i ∈ S, -Real.log (d i.1) := by
    funext S
    have hSU : S.map e ⊆ U := fun x hx ↦ by
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
      exact y.2
    rw [logPrincipalMinor_neg_mul_diagonal_inv_eq hU hd hSU, Finset.sum_map,
      Finset.sum_neg_distrib, sub_eq_add_neg]
    rfl
  rw [heq]
  exact (isSubmodular_logPrincipalMinor_subblock hU).add
    (TauCeti.isSubmodular_finsetSum (fun i : U ↦ -Real.log (d i.1)))

/-- **Restricted-subset submodular inequality for diagonal-scaled log-abs-minors**: for
`K = -(L * diagonal (fun i ↦ (d i)⁻¹))` with `L[U]` positive definite, `0 < d i` on `U`, and
`X, Y ⊆ U`, `K.logPrincipalMinor (X ∪ Y) + K.logPrincipalMinor (X ∩ Y) ≤
K.logPrincipalMinor X + K.logPrincipalMinor Y`. -/
theorem logPrincipalMinor_neg_mul_diagonal_inv_union_add_inter_le
    {L : Matrix ι ι ℝ} {U : Finset ι}
    (hU : (L.submatrix (Subtype.val : U → ι) Subtype.val).PosDef)
    {d : ι → ℝ} (hd : ∀ i ∈ U, 0 < d i) {X Y : Finset ι} (hX : X ⊆ U) (hY : Y ⊆ U) :
    (-(L * diagonal (fun i ↦ (d i)⁻¹))).logPrincipalMinor (X ∪ Y) +
        (-(L * diagonal (fun i ↦ (d i)⁻¹))).logPrincipalMinor (X ∩ Y) ≤
      (-(L * diagonal (fun i ↦ (d i)⁻¹))).logPrincipalMinor X +
        (-(L * diagonal (fun i ↦ (d i)⁻¹))).logPrincipalMinor Y := by
  let e : U ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let X' : Finset U := X.subtype (· ∈ U)
  let Y' : Finset U := Y.subtype (· ∈ U)
  have hXmap : X'.map e = X := Finset.subtype_map_of_mem (fun _ hx ↦ hX hx)
  have hYmap : Y'.map e = Y := Finset.subtype_map_of_mem (fun _ hx ↦ hY hx)
  have hUmap : (X' ∪ Y').map e = X ∪ Y := by rw [Finset.map_union, hXmap, hYmap]
  have hImap : (X' ∩ Y').map e = X ∩ Y := by rw [Finset.map_inter, hXmap, hYmap]
  have hsub := (isSubmodular_logPrincipalMinor_neg_mul_diagonal_inv_subblock hU hd).apply X' Y'
  change (-(L * diagonal (fun i ↦ (d i)⁻¹))).logPrincipalMinor ((X' ∪ Y').map e) +
        (-(L * diagonal (fun i ↦ (d i)⁻¹))).logPrincipalMinor ((X' ∩ Y').map e) ≤
      (-(L * diagonal (fun i ↦ (d i)⁻¹))).logPrincipalMinor (X'.map e) +
        (-(L * diagonal (fun i ↦ (d i)⁻¹))).logPrincipalMinor (Y'.map e) at hsub
  rwa [hUmap, hImap, hXmap, hYmap] at hsub

end DiagonalScaling

/-! ### 4. Bordered Schur Complement Marginal Gain Identity -/

section BorderedSchur

variable {ι : Type*} [DecidableEq ι]

private noncomputable def insertEquivSumUnit {S : Finset ι} {j : ι} (hj : j ∉ S) :
    (↥S ⊕ Unit) ≃ ↥(insert j S) where
  toFun
    | .inl s => ⟨s.1, Finset.mem_insert_of_mem s.2⟩
    | .inr () => ⟨j, Finset.mem_insert_self j S⟩
  invFun x :=
    if hx : x.1 = j then .inr ()
    else .inl ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
  left_inv x := by
    rcases x with s | u
    · have hsj : s.1 ≠ j := fun h ↦ hj (h ▸ s.2)
      simp [hsj]
    · simp
  right_inv x := by
    by_cases hx : x.1 = j
    · simp [hx, Subtype.ext_iff]
    · simp [hx]

/-- **Bordered Schur complement principal minor identity**: for any matrix `K : Matrix ι ι R`
over a commutative ring `R`, `S : Finset ι`, and `j ∉ S` such that `K[S]` is a unit,
`K.principalMinor (insert j S)` equals `K.principalMinor S` times the scalar Schur complement
`K j j - (fun s : S ↦ K j s) ⬝ᵥ ((K.submatrix Subtype.val Subtype.val)⁻¹ *ᵥ (fun s : S ↦ K s j))`.
-/
theorem principalMinor_insert_eq_mul_schur {R : Type*} [CommRing R] (K : Matrix ι ι R)
    {S : Finset ι} {j : ι} (hj : j ∉ S)
    (hUnit : IsUnit (K.submatrix (Subtype.val : ↥S → ι) (Subtype.val : ↥S → ι))) :
    K.principalMinor (insert j S) =
      K.principalMinor S *
        (K j j - (fun s : S ↦ K j s) ⬝ᵥ
          ((K.submatrix (Subtype.val : ↥S → ι) (Subtype.val : ↥S → ι))⁻¹ *ᵥ
            (fun s : S ↦ K s j))) := by
  let e := insertEquivSumUnit hj
  let A : Matrix ↥S ↥S R := K.submatrix Subtype.val Subtype.val
  let B : Matrix ↥S Unit R := K.submatrix Subtype.val (fun _ ↦ j)
  let C : Matrix Unit ↥S R := K.submatrix (fun _ ↦ j) Subtype.val
  let D : Matrix Unit Unit R := K.submatrix (fun _ ↦ j) (fun _ ↦ j)
  have hblk :
      (K.submatrix (Subtype.val : ↥(insert j S) → ι) Subtype.val).submatrix e e =
        fromBlocks A B C D := by
    ext x y
    rcases x with s | u <;> rcases y with t | v <;> simp [A, B, C, D, e, insertEquivSumUnit]
  cases hUnit.nonempty_invertible
  rw [principalMinor_def, ← det_submatrix_equiv_self e, hblk, det_fromBlocks₁₁,
    invOf_eq_nonsing_inv, ← principalMinor_def]
  congr 1
  rw [det_unique]
  simp only [Matrix.sub_apply, D, submatrix_apply, Matrix.mul_apply, dotProduct, mulVec,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  simp [A, B, C, mul_assoc]

/-- **Bordered Schur complement log-marginal gain identity**: when `K[S]` is invertible and its
scalar Schur pivot `d` at `j ∉ S` is nonzero,
`K.logPrincipalMinor (insert j S) - K.logPrincipalMinor S = Real.log |d|`. -/
theorem logPrincipalMinor_insert_sub_eq_log_abs_schur (K : Matrix ι ι ℝ) {S : Finset ι} {j : ι}
    (hj : j ∉ S)
    (hUnit : IsUnit (K.submatrix (Subtype.val : ↥S → ι) (Subtype.val : ↥S → ι)))
    (hpiv : K j j - (fun s : S ↦ K j s) ⬝ᵥ
      ((K.submatrix (Subtype.val : ↥S → ι) (Subtype.val : ↥S → ι))⁻¹ *ᵥ
        (fun s : S ↦ K s j)) ≠ 0) :
    K.logPrincipalMinor (insert j S) - K.logPrincipalMinor S =
      Real.log |K j j - (fun s : S ↦ K j s) ⬝ᵥ
        ((K.submatrix (Subtype.val : ↥S → ι) (Subtype.val : ↥S → ι))⁻¹ *ᵥ
          (fun s : S ↦ K s j))| := by
  have hS_ne : K.principalMinor S ≠ 0 := by
    rw [principalMinor_def]
    exact ((isUnit_iff_isUnit_det _).mp hUnit).ne_zero
  rw [logPrincipalMinor_def, logPrincipalMinor_def,
    principalMinor_insert_eq_mul_schur K hj hUnit, abs_mul,
    Real.log_mul (abs_ne_zero.mpr hS_ne) (abs_ne_zero.mpr hpiv)]
  ring

/-- For a positive-definite real matrix `K`, the scalar Schur pivot at any `j ∉ S` is strictly
positive. -/
theorem PosDef.schur_pivot_pos {K : Matrix ι ι ℝ} (hK : K.PosDef) {S : Finset ι} {j : ι}
    (hj : j ∉ S) :
    0 < K j j - (fun s : S ↦ K j s) ⬝ᵥ
      ((K.submatrix (Subtype.val : ↥S → ι) (Subtype.val : ↥S → ι))⁻¹ *ᵥ
        (fun s : S ↦ K s j)) := by
  have hUnit : IsUnit (K.submatrix (Subtype.val : ↥S → ι) (Subtype.val : ↥S → ι)) :=
    (hK.submatrix Subtype.val_injective).isUnit
  have hid := principalMinor_insert_eq_mul_schur K hj hUnit
  have hins : 0 < K.principalMinor (insert j S) := hK.principalMinor_pos (insert j S)
  have hS : 0 < K.principalMinor S := hK.principalMinor_pos S
  rw [hid] at hins
  exact (mul_pos_iff_of_pos_left hS).mp hins

/-- **Positive-definite Schur complement log-marginal gain identity**: for `K.PosDef` and
`j ∉ S`, `K.logPrincipalMinor (insert j S) - K.logPrincipalMinor S` equals `Real.log` of the
scalar Schur complement at `j`. -/
theorem PosDef.logPrincipalMinor_insert_sub_eq_log_schur {K : Matrix ι ι ℝ} (hK : K.PosDef)
    {S : Finset ι} {j : ι} (hj : j ∉ S) :
    K.logPrincipalMinor (insert j S) - K.logPrincipalMinor S =
      Real.log (K j j - (fun s : S ↦ K j s) ⬝ᵥ
        ((K.submatrix (Subtype.val : ↥S → ι) (Subtype.val : ↥S → ι))⁻¹ *ᵥ
          (fun s : S ↦ K s j))) := by
  have hUnit : IsUnit (K.submatrix (Subtype.val : ↥S → ι) (Subtype.val : ↥S → ι)) :=
    (hK.submatrix Subtype.val_injective).isUnit
  have hpiv := hK.schur_pivot_pos hj
  rw [logPrincipalMinor_insert_sub_eq_log_abs_schur K hj hUnit hpiv.ne', abs_of_pos hpiv]

end BorderedSchur

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive-definite `3 × 3` witness matrix
$\begin{pmatrix} 2 & 0 & 1 \\ 0 & 2 & 1 \\ 1 & 1 & 2 \end{pmatrix}$ exhibiting strict diminishing
marginal returns for `logPrincipalMinor`. -/
def logDetSubmodWitnessMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![2, 0, 1], ![0, 2, 1], ![1, 1, 2]]

/-- Definitional expansion of `Matrix.logDetSubmodWitnessMatrix`. -/
theorem logDetSubmodWitnessMatrix_def :
    logDetSubmodWitnessMatrix = Matrix.of ![![2, 0, 1], ![0, 2, 1], ![1, 1, 2]] := rfl

/-- Entrywise evaluation of `Matrix.logDetSubmodWitnessMatrix`. -/
@[simp, grind =]
theorem logDetSubmodWitnessMatrix_apply (i j : Fin 3) :
    logDetSubmodWitnessMatrix i j = ![![2, 0, 1], ![0, 2, 1], ![1, 1, 2]] i j := rfl

/-- `Matrix.logDetSubmodWitnessMatrix` is strictly positive definite. -/
theorem posDef_logDetSubmodWitnessMatrix : logDetSubmodWitnessMatrix.PosDef := by
  have hherm : logDetSubmodWitnessMatrix.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hherm, fun x hx ↦ ?_⟩
  have hquad : star x ⬝ᵥ (logDetSubmodWitnessMatrix *ᵥ x) =
      (x 0 + x 2) ^ 2 + (x 1 + x 2) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_three, logDetSubmodWitnessMatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, star_trivial]
    ring
  rw [hquad]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
    by_contra h0; push Not at h0
    exact hx (funext fun i ↦ by fin_cases i <;> simp [h0])
  rcases hne with hx0 | hx1 | hx2
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_pos_of_ne_zero hx0))
      (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos
      (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
      (sq_pos_of_ne_zero hx1)
  · by_cases hx0 : x 0 = 0
    · have h02 : x 0 + x 2 ≠ 0 := by simpa [hx0] using hx2
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h02) (sq_nonneg _)) (sq_nonneg _))
        (sq_nonneg _)
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_pos_of_ne_zero hx0))
        (sq_nonneg _)

/-- **Strict diminishing-returns witness**: for `A = logDetSubmodWitnessMatrix`,
`A.logPrincipalMinor (insert 2 {0, 1}) - A.logPrincipalMinor {0, 1} = 0 < Real.log (3 / 2) =
A.logPrincipalMinor (insert 2 {0}) - A.logPrincipalMinor {0}`. -/
theorem logDetSubmodWitnessMatrix_strict_diminishing_returns :
    let A := logDetSubmodWitnessMatrix
    A.PosDef ∧
      A.logPrincipalMinor (insert 2 ({0, 1} : Finset (Fin 3))) -
          A.logPrincipalMinor ({0, 1} : Finset (Fin 3)) <
        A.logPrincipalMinor (insert 2 ({0} : Finset (Fin 3))) -
          A.logPrincipalMinor ({0} : Finset (Fin 3)) := by
  dsimp only
  let A := logDetSubmodWitnessMatrix
  have h0 : A.principalMinor ({0} : Finset (Fin 3)) = 2 := by
    let e : Fin 1 ≃ ↥({0} : Finset (Fin 3)) :=
      { toFun := fun _ ↦ ⟨0, by decide⟩
        invFun := fun _ ↦ 0
        left_inv := fun i ↦ by fin_cases i; rfl
        right_inv := fun ⟨x, hx⟩ ↦ by simp only [Finset.mem_singleton] at hx; subst hx; rfl }
    rw [principalMinor_def, ← det_submatrix_equiv_self e, det_unique]
    simp [A, e]
  have h01 : A.principalMinor ({0, 1} : Finset (Fin 3)) = 4 := by
    let e : Fin 2 ≃ ↥({0, 1} : Finset (Fin 3)) :=
      { toFun := ![⟨0, by decide⟩, ⟨1, by decide⟩]
        invFun := fun x ↦ if x.1 = 0 then 0 else 1
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun ⟨x, hx⟩ ↦ by
          fin_cases x <;> simp at hx ⊢ }
    rw [principalMinor_def, ← det_submatrix_equiv_self e, det_fin_two]
    simp [A, e]
    norm_num
  have h02 : A.principalMinor (insert 2 ({0} : Finset (Fin 3))) = 3 := by
    let e : Fin 2 ≃ ↥(insert 2 ({0} : Finset (Fin 3))) :=
      { toFun := ![⟨0, by decide⟩, ⟨2, by decide⟩]
        invFun := fun x ↦ if x.1 = 0 then 0 else 1
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun ⟨x, hx⟩ ↦ by
          fin_cases x <;> simp at hx ⊢ }
    rw [principalMinor_def, ← det_submatrix_equiv_self e, det_fin_two]
    simp [A, e]
    norm_num
  have h012 : A.principalMinor (insert 2 ({0, 1} : Finset (Fin 3))) = 4 := by
    have huniv : insert (2 : Fin 3) ({0, 1} : Finset (Fin 3)) = Finset.univ := by decide
    let e : Fin 3 ≃ ↥(Finset.univ : Finset (Fin 3)) :=
      { toFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
        invFun := fun x ↦ x.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [huniv, principalMinor_def, ← det_submatrix_equiv_self e]
    have hsub : (A.submatrix (Subtype.val : ↥(Finset.univ : Finset (Fin 3)) → Fin 3)
        Subtype.val).submatrix e e = A := by
      ext i j; rfl
    rw [hsub]
    dsimp only [A]
    rw [logDetSubmodWitnessMatrix_def, det_fin_three]
    norm_num
  have hpd := posDef_logDetSubmodWitnessMatrix
  refine ⟨hpd, ?_⟩
  rw [hpd.logPrincipalMinor_eq_log, hpd.logPrincipalMinor_eq_log,
    hpd.logPrincipalMinor_eq_log, hpd.logPrincipalMinor_eq_log,
    h0, h01, h02, h012, sub_self, sub_pos]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Singular $2 \times 2$ positive-semidefinite graph Laplacian matrix
$\begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}$, witnessing that a singular PSD matrix still
has a positive-definite proper subblock (`{0}`) and satisfies global extended-real log-det
submodularity in $[-\infty, \infty)$ (`WithBot ℝ`) via `PosSemidef.isSubmodular_elogPrincipalMinor`
with `elogPrincipalMinor Finset.univ = ⊥`. -/
def singularLaplacianWitnessMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, -1], ![-1, 1]]

/-- Definitional expansion of `Matrix.singularLaplacianWitnessMatrix`. -/
theorem singularLaplacianWitnessMatrix_def :
    singularLaplacianWitnessMatrix = Matrix.of ![![1, -1], ![-1, 1]] := rfl

/-- Entrywise evaluation of `Matrix.singularLaplacianWitnessMatrix`. -/
@[simp, grind =]
theorem singularLaplacianWitnessMatrix_apply (i j : Fin 2) :
    singularLaplacianWitnessMatrix i j = ![![1, -1], ![-1, 1]] i j := rfl

/-- `Matrix.singularLaplacianWitnessMatrix` is positive semidefinite. -/
theorem posSemidef_singularLaplacianWitnessMatrix :
    singularLaplacianWitnessMatrix.PosSemidef := by
  have hherm : singularLaplacianWitnessMatrix.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  have hquad : star x ⬝ᵥ (singularLaplacianWitnessMatrix *ᵥ x) = (x 0 - x 1) ^ 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, singularLaplacianWitnessMatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
    ring
  rw [hquad]
  positivity

/-- `Matrix.singularLaplacianWitnessMatrix` is singular (`det = 0`). -/
@[simp]
theorem det_singularLaplacianWitnessMatrix : singularLaplacianWitnessMatrix.det = 0 := by
  rw [singularLaplacianWitnessMatrix_def, det_fin_two]
  norm_num

/-- The `{0}`-subblock of `Matrix.singularLaplacianWitnessMatrix` is strictly positive definite. -/
theorem posDef_singularLaplacianWitnessMatrix_singleton :
    (singularLaplacianWitnessMatrix.submatrix
      (Subtype.val : ({0} : Finset (Fin 2)) → Fin 2) Subtype.val).PosDef := by
  let e : Fin 1 ≃ ↥({0} : Finset (Fin 2)) :=
    { toFun := fun _ ↦ ⟨0, by decide⟩
      invFun := fun _ ↦ 0
      left_inv := fun i ↦ by fin_cases i; rfl
      right_inv := fun ⟨x, hx⟩ ↦ by simp only [Finset.mem_singleton] at hx; subst hx; rfl }
  have hsub : (singularLaplacianWitnessMatrix.submatrix
      (Subtype.val : ({0} : Finset (Fin 2)) → Fin 2) Subtype.val).submatrix e e =
      diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    ext i j
    fin_cases i; fin_cases j
    simp [e]
  have hdiag : (diagonal (fun _ : Fin 1 ↦ (1 : ℝ))).PosDef :=
    posDef_diagonal_iff.mpr fun _ ↦ by norm_num
  have hres := hdiag.submatrix e.symm.injective
  rwa [← hsub, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] at hres

/-- **Singular PSD extended-real submodularity witness**: `singularLaplacianWitnessMatrix` has
globally submodular `elogPrincipalMinor` in `WithBot ℝ`, even though its full minor vanishes
(`elogPrincipalMinor Finset.univ = ⊥`). -/
theorem isSubmodular_elogPrincipalMinor_singularLaplacianWitness :
    TauCeti.IsSubmodular singularLaplacianWitnessMatrix.elogPrincipalMinor ∧
      singularLaplacianWitnessMatrix.elogPrincipalMinor Finset.univ = ⊥ := by
  refine ⟨posSemidef_singularLaplacianWitnessMatrix.isSubmodular_elogPrincipalMinor, ?_⟩
  rw [elogPrincipalMinor_eq_bot_iff]
  let e : Fin 2 ≃ ↥(Finset.univ : Finset (Fin 2)) :=
    { toFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
      invFun := fun x ↦ x.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [principalMinor_def, ← det_submatrix_equiv_self e]
  have hsub : (singularLaplacianWitnessMatrix.submatrix
      (Subtype.val : ↥(Finset.univ : Finset (Fin 2)) → Fin 2) Subtype.val).submatrix e e =
      singularLaplacianWitnessMatrix := by
    ext i j; rfl
  rw [hsub]
  exact det_singularLaplacianWitnessMatrix

/-- Symmetric indefinite $3 \times 3$ sharpness counterexample
$\begin{pmatrix} -1 & 0 & 1 \\ 0 & -1 & 0 \\ 1 & 0 & 1 \end{pmatrix}$. At $S = \{0, 1\}$ and
$T = \{2\}$, all four evaluated principal minors are strictly positive
($\det(A[\emptyset]) = 1$, $\det(A[\{0, 1\}]) = 1$, $\det(A[\{2\}]) = 1$,
$\det(A[\{0, 1, 2\}]) = 2$), yet Koteljanskii's inequality and both real-valued and extended-real
log-det submodularity fail (`2 * 1 > 1 * 1` and `Real.log 2 + 0 > 0 + 0`), with no `Real.log 0`
junk values involved. -/
def indefiniteSubmodCounterexampleMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-1, 0, 1], ![0, -1, 0], ![1, 0, 1]]

/-- Definitional expansion of `Matrix.indefiniteSubmodCounterexampleMatrix`. -/
theorem indefiniteSubmodCounterexampleMatrix_def :
    indefiniteSubmodCounterexampleMatrix = Matrix.of ![![-1, 0, 1], ![0, -1, 0], ![1, 0, 1]] := rfl

/-- Entrywise evaluation of `Matrix.indefiniteSubmodCounterexampleMatrix`. -/
@[simp, grind =]
theorem indefiniteSubmodCounterexampleMatrix_apply (i j : Fin 3) :
    indefiniteSubmodCounterexampleMatrix i j = ![![-1, 0, 1], ![0, -1, 0], ![1, 0, 1]] i j := rfl

/-- `Matrix.indefiniteSubmodCounterexampleMatrix` is symmetric (`IsHermitian`). -/
theorem isHermitian_indefiniteSubmodCounterexampleMatrix :
    indefiniteSubmodCounterexampleMatrix.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `Matrix.indefiniteSubmodCounterexampleMatrix` is indefinite (not positive semidefinite). -/
theorem not_posSemidef_indefiniteSubmodCounterexampleMatrix :
    ¬ indefiniteSubmodCounterexampleMatrix.PosSemidef := by
  intro hpsd
  have h0 : 0 ≤ indefiniteSubmodCounterexampleMatrix 0 0 := hpsd.diag_nonneg
  norm_num at h0

private lemma indefiniteSubmodCounterexample_minors :
    indefiniteSubmodCounterexampleMatrix.principalMinor ({0, 1} : Finset (Fin 3)) = 1 ∧
      indefiniteSubmodCounterexampleMatrix.principalMinor ({2} : Finset (Fin 3)) = 1 ∧
      indefiniteSubmodCounterexampleMatrix.principalMinor (({0, 1} : Finset (Fin 3)) ∪ {2}) =
        2 := by
  have h01 : indefiniteSubmodCounterexampleMatrix.principalMinor ({0, 1} : Finset (Fin 3)) = 1 := by
    let e : Fin 2 ≃ ↥({0, 1} : Finset (Fin 3)) :=
      { toFun := ![⟨0, by decide⟩, ⟨1, by decide⟩]
        invFun := fun x ↦ if x.1 = 0 then 0 else 1
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun ⟨x, hx⟩ ↦ by fin_cases x <;> simp at hx ⊢ }
    rw [principalMinor_def, ← det_submatrix_equiv_self e, det_fin_two]
    simp [e]
  have h2 : indefiniteSubmodCounterexampleMatrix.principalMinor ({2} : Finset (Fin 3)) = 1 := by
    let e : Fin 1 ≃ ↥({2} : Finset (Fin 3)) :=
      { toFun := fun _ ↦ ⟨2, by decide⟩
        invFun := fun _ ↦ 0
        left_inv := fun i ↦ by fin_cases i; rfl
        right_inv := fun ⟨x, hx⟩ ↦ by simp only [Finset.mem_singleton] at hx; subst hx; rfl }
    rw [principalMinor_def, ← det_submatrix_equiv_self e, det_unique]
    simp [e]
  have hu :
      indefiniteSubmodCounterexampleMatrix.principalMinor
        (({0, 1} : Finset (Fin 3)) ∪ {2}) = 2 := by
    have huniv : ({0, 1} : Finset (Fin 3)) ∪ {2} = Finset.univ := by decide
    let e : Fin 3 ≃ ↥(Finset.univ : Finset (Fin 3)) :=
      { toFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
        invFun := fun x ↦ x.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [huniv, principalMinor_def, ← det_submatrix_equiv_self e]
    have hsub : (indefiniteSubmodCounterexampleMatrix.submatrix
        (Subtype.val : ↥(Finset.univ : Finset (Fin 3)) → Fin 3) Subtype.val).submatrix e e =
        indefiniteSubmodCounterexampleMatrix := by
      ext i j; rfl
    rw [hsub, indefiniteSubmodCounterexampleMatrix_def, det_fin_three]
    norm_num
  exact ⟨h01, h2, hu⟩

/-- **Sharpness of Koteljanskii's inequality**: for the symmetric indefinite matrix
`indefiniteSubmodCounterexampleMatrix` at `S = {0, 1}`, `T = {2}`, all four principal minors are
strictly positive (`1, 1, 1, 2`), yet
`det(A[S]) * det(A[T]) = 1 < 2 = det(A[S ∪ T]) * det(A[S ∩ T])`. -/
theorem not_koteljanskii_indefiniteSubmodCounterexample :
    indefiniteSubmodCounterexampleMatrix.principalMinor ({0, 1} : Finset (Fin 3)) *
        indefiniteSubmodCounterexampleMatrix.principalMinor ({2} : Finset (Fin 3)) <
      indefiniteSubmodCounterexampleMatrix.principalMinor (({0, 1} : Finset (Fin 3)) ∪ {2}) *
        indefiniteSubmodCounterexampleMatrix.principalMinor (({0, 1} : Finset (Fin 3)) ∩ {2}) := by
  obtain ⟨h01, h2, hu⟩ := indefiniteSubmodCounterexample_minors
  have hinter : ({0, 1} : Finset (Fin 3)) ∩ {2} = ∅ := by decide
  rw [h01, h2, hu, hinter, principalMinor_empty]
  norm_num

/-- **Sharpness counterexample for extended-real log-det submodularity**: even in
$[-\infty, \infty)$ (`WithBot ℝ`), `indefiniteSubmodCounterexampleMatrix.elogPrincipalMinor` is
NOT submodular, because at `S = {0, 1}`, `T = {2}` all four principal minors are strictly positive
(`1, 1, 1, 2`) and `Real.log 2 + 0 > 0 + 0`. -/
theorem not_isSubmodular_elogPrincipalMinor_indefiniteSubmodCounterexample :
    ¬ TauCeti.IsSubmodular indefiniteSubmodCounterexampleMatrix.elogPrincipalMinor := by
  intro hsub
  have hineq := hsub.apply ({0, 1} : Finset (Fin 3)) ({2} : Finset (Fin 3))
  obtain ⟨h01, h2, hu⟩ := indefiniteSubmodCounterexample_minors
  have hinter : ({0, 1} : Finset (Fin 3)) ∩ {2} = ∅ := by decide
  change indefiniteSubmodCounterexampleMatrix.elogPrincipalMinor ({0, 1} ∪ {2}) +
      indefiniteSubmodCounterexampleMatrix.elogPrincipalMinor ({0, 1} ∩ {2}) ≤
      indefiniteSubmodCounterexampleMatrix.elogPrincipalMinor {0, 1} +
      indefiniteSubmodCounterexampleMatrix.elogPrincipalMinor {2} at hineq
  rw [hinter, elogPrincipalMinor_empty,
    elogPrincipalMinor_eq_coe_of_ne_zero (by rw [hu]; norm_num),
    elogPrincipalMinor_eq_coe_of_ne_zero (by rw [h01]; norm_num),
    elogPrincipalMinor_eq_coe_of_ne_zero (by rw [h2]; norm_num),
    logPrincipalMinor_def, hu, logPrincipalMinor_def, h01, logPrincipalMinor_def, h2,
    abs_of_pos (by norm_num), abs_one, Real.log_one] at hineq
  change (Real.log 2 : WithBot ℝ) + (0 : ℝ) ≤ (0 : ℝ) + (0 : ℝ) at hineq
  rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at hineq
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-- **Sharpness counterexample for real-valued `logPrincipalMinor`**:
`indefiniteSubmodCounterexampleMatrix.logPrincipalMinor` is NOT submodular on `Finset (Fin 3)`,
using only strictly positive principal minors (`1, 1, 1, 2`) with no `Real.log 0` junk values. -/
theorem not_isSubmodular_logPrincipalMinor_indefiniteSubmodCounterexample :
    ¬ TauCeti.IsSubmodular indefiniteSubmodCounterexampleMatrix.logPrincipalMinor := by
  intro hsub
  have hineq := hsub.apply ({0, 1} : Finset (Fin 3)) ({2} : Finset (Fin 3))
  obtain ⟨h01, h2, hu⟩ := indefiniteSubmodCounterexample_minors
  have hinter : ({0, 1} : Finset (Fin 3)) ∩ {2} = ∅ := by decide
  change indefiniteSubmodCounterexampleMatrix.logPrincipalMinor ({0, 1} ∪ {2}) +
      indefiniteSubmodCounterexampleMatrix.logPrincipalMinor ({0, 1} ∩ {2}) ≤
      indefiniteSubmodCounterexampleMatrix.logPrincipalMinor {0, 1} +
      indefiniteSubmodCounterexampleMatrix.logPrincipalMinor {2} at hineq
  rw [hinter, logPrincipalMinor_empty, logPrincipalMinor_def, hu, logPrincipalMinor_def, h01,
    logPrincipalMinor_def, h2, abs_of_pos (by norm_num), abs_one, Real.log_one] at hineq
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-- Same positive-minor sharpness counterexample for `S ↦ Real.log (A.principalMinor S)`. -/
theorem not_isSubmodular_log_principalMinor_indefiniteSubmodCounterexample :
    ¬ TauCeti.IsSubmodular
      (fun S : Finset (Fin 3) ↦
        Real.log (indefiniteSubmodCounterexampleMatrix.principalMinor S)) := by
  intro hsub
  have hineq := hsub.apply ({0, 1} : Finset (Fin 3)) ({2} : Finset (Fin 3))
  obtain ⟨h01, h2, hu⟩ := indefiniteSubmodCounterexample_minors
  have hinter : ({0, 1} : Finset (Fin 3)) ∩ {2} = ∅ := by decide
  change Real.log (indefiniteSubmodCounterexampleMatrix.principalMinor ({0, 1} ∪ {2})) +
      Real.log (indefiniteSubmodCounterexampleMatrix.principalMinor ({0, 1} ∩ {2})) ≤
      Real.log (indefiniteSubmodCounterexampleMatrix.principalMinor {0, 1}) +
      Real.log (indefiniteSubmodCounterexampleMatrix.principalMinor {2}) at hineq
  rw [hinter, principalMinor_empty, hu, h01, h2, Real.log_one] at hineq
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

end Witnesses

end Matrix
