module

public import PaperLib.Combinatorics.Domination.Product
public import PaperLib.Combinatorics.SimpleGraph.MinimumRank
public import PaperLib.FieldTheory.Minpoly.Charpoly
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Minimum Number of Distinct Eigenvalues of Simple Graphs

This module develops the theory of the minimum number of distinct eigenvalues `q(G)`
(`SimpleGraph.minDistinctEigenvalues`) of a finite simple graph over `ℝ`, built directly on
`SimpleGraph.symmPattern`, `Matrix.mulVecLin`, `spectrum`, `Matrix.charpoly`, and
`SimpleGraph.sigmaGraph`.

## Main declarations

- **Matrix and operator spectrum bridges (`namespace Matrix`)**:
  `Matrix.spectrum_mulVecLin_eq`, `Matrix.spectrum_real_mulVecLin_eq`,
  `Matrix.mem_spectrum_real_mulVecLin_iff_isRoot_charpoly`,
  `Matrix.mem_spectrum_iff_mem_roots_charpoly`, `Matrix.spectrum_eq_coe_toFinset_roots_charpoly`,
  `Matrix.ncard_spectrum_eq_card_toFinset_roots_charpoly`, `Matrix.finite_spectrum_mulVecLin`,
  `Matrix.ncard_spectrum_real_mulVecLin_le_card`, `Matrix.IsSymm.splits_charpoly_real`,
  `Matrix.IsSymm.card_roots_charpoly_eq_card`, `Matrix.IsSymm.spectrum_complex_map_ofReal`,
  `Matrix.spectrum_mulVecLin_reindex`, `Matrix.spectrum_mulVecLin_fromBlocks_zero`,
  `Matrix.isSymm_blockDiagonal'_iff`, `Matrix.roots_charpoly_blockDiagonal'`,
  `Matrix.spectrum_mulVecLin_blockDiagonal'`.
- **Disjoint-sum and `sigmaGraph` pattern decompositions (`namespace SimpleGraph`)**:
  `SimpleGraph.fromBlocks_zero_mem_symmPattern_sum_iff`,
  `SimpleGraph.eq_fromBlocks_zero_of_mem_symmPattern_sum`,
  `SimpleGraph.toBlocks_mem_symmPattern_of_mem_symmPattern_sum`,
  `SimpleGraph.blockDiagonal'_mem_symmPattern_sigmaGraph_iff`,
  `SimpleGraph.blockDiag'_mem_symmPattern_of_mem_symmPattern_sigmaGraph`,
  `SimpleGraph.eq_blockDiagonal'_blockDiag'_of_mem_symmPattern_sigmaGraph`.
- **Minimum number of distinct eigenvalues (`namespace SimpleGraph`)**:
  `SimpleGraph.minDistinctEigenvalues`, `SimpleGraph.minDistinctEigenvalues_def`,
  `SimpleGraph.minDistinctEigenvalues_eq_sInf_spectrum`,
  `SimpleGraph.minDistinctEigenvalues_eq_sInf_card_toFinset_roots`,
  `SimpleGraph.minDistinctEigenvalues_le_of_mem_symmPattern_mulVecLin`,
  `SimpleGraph.minDistinctEigenvalues_le_of_mem_symmPattern`,
  `SimpleGraph.minDistinctEigenvalues_le_of_spectrum_mulVecLin_subset`,
  `SimpleGraph.minDistinctEigenvalues_le_of_spectrum_subset`,
  `SimpleGraph.le_minDistinctEigenvalues_iff`,
  `SimpleGraph.exists_mem_symmPattern_ncard_spectrum_mulVecLin_eq`,
  `SimpleGraph.exists_mem_symmPattern_ncard_spectrum_eq`,
  `SimpleGraph.Iso.minDistinctEigenvalues_eq`, `SimpleGraph.minDistinctEigenvalues_le_card`,
  `SimpleGraph.minDistinctEigenvalues_isEmpty`, `SimpleGraph.one_le_minDistinctEigenvalues`,
  `SimpleGraph.minDistinctEigenvalues_eq_zero_iff`, `SimpleGraph.minDistinctEigenvalues_bot`,
  `SimpleGraph.minDistinctEigenvalues_eq_one_iff_eq_bot`, `SimpleGraph.minDistinctEigenvalues_top`,
  `SimpleGraph.minDistinctEigenvalues_eq_card_of_minRank_eq_card_sub_one`,
  `SimpleGraph.minDistinctEigenvalues_pathGraph`,
  `SimpleGraph.IsTree.minDistinctEigenvalues_eq_card_of_degree_le_two`,
  `SimpleGraph.minDistinctEigenvalues_le_sum_left`,
  `SimpleGraph.minDistinctEigenvalues_le_sum_right`,
  `SimpleGraph.minDistinctEigenvalues_sum_le_of_spectrum_mulVecLin_subset`,
  `SimpleGraph.minDistinctEigenvalues_le_sigmaGraph`,
  `SimpleGraph.minDistinctEigenvalues_sigmaGraph_le_of_exists_spectrum_mulVecLin_subset`, and
  low-order / coalescence witnesses on `Fin 1`, `Fin 2`, `Fin 3`, and `Fin 4`.
-/

public section

open Polynomial

/-! ### 1. Matrix, Operator, Real Symmetric, and Block-Diagonal Spectra -/

namespace Matrix

/-- Over any commutative ring `R`, the `R`-spectrum of the left-multiplication endomorphism
`A.mulVecLin` coincides with the matrix `R`-spectrum `spectrum R A`. -/
theorem spectrum_mulVecLin_eq {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (A : Matrix V V R) :
    spectrum R A.mulVecLin = spectrum R A := by
  have hlin : Matrix.toLinAlgEquiv' (n := V) (R := R) A = A.mulVecLin := by
    ext v i
    rfl
  rw [← hlin]
  exact AlgEquiv.spectrum_eq (Matrix.toLinAlgEquiv' (n := V) (R := R)) A

/-- The `ℝ`-spectrum of `A.mulVecLin` coincides with the matrix `ℝ`-spectrum `spectrum ℝ A`. -/
theorem spectrum_real_mulVecLin_eq {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) :
    spectrum ℝ A.mulVecLin = spectrum ℝ A :=
  spectrum_mulVecLin_eq A

/-- A real scalar `μ` belongs to `spectrum ℝ A.mulVecLin` if and only if `μ` is a root of the
characteristic polynomial `A.charpoly`. -/
theorem mem_spectrum_real_mulVecLin_iff_isRoot_charpoly {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (μ : ℝ) :
    μ ∈ spectrum ℝ A.mulVecLin ↔ A.charpoly.IsRoot μ := by
  rw [spectrum_real_mulVecLin_eq, Matrix.mem_spectrum_iff_isRoot_charpoly]

/-- Over a field `K`, a scalar `μ` belongs to `spectrum K A` if and only if `μ` lies in the root
multiset `A.charpoly.roots`. -/
theorem mem_spectrum_iff_mem_roots_charpoly {V K : Type*} [Fintype V] [DecidableEq V] [Field K]
    (A : Matrix V V K) (μ : K) :
    μ ∈ spectrum K A ↔ μ ∈ A.charpoly.roots := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.mem_roots A.charpoly_monic.ne_zero]

/-- Over a field `K`, the spectrum of `A` equals the underlying set of distinct roots of
`A.charpoly`. -/
theorem spectrum_eq_coe_toFinset_roots_charpoly {V K : Type*} [Fintype V] [DecidableEq V]
    [Field K] [DecidableEq K] (A : Matrix V V K) :
    spectrum K A = (A.charpoly.roots.toFinset : Set K) := by
  ext μ
  simp [mem_spectrum_iff_mem_roots_charpoly]

/-- Over a field `K`, the cardinality `(spectrum K A).ncard` equals the number of distinct roots
`A.charpoly.roots.toFinset.card` of `A.charpoly`. -/
theorem ncard_spectrum_eq_card_toFinset_roots_charpoly {V K : Type*} [Fintype V] [DecidableEq V]
    [Field K] [DecidableEq K] (A : Matrix V V K) :
    (spectrum K A).ncard = A.charpoly.roots.toFinset.card := by
  rw [spectrum_eq_coe_toFinset_roots_charpoly, Set.ncard_coe_finset]

/-- Over a field `K`, the spectrum of `A.mulVecLin` is finite without requiring decidable equality
on the index type `V`. -/
theorem finite_spectrum_mulVecLin {V K : Type*} [Fintype V] [Field K] (A : Matrix V V K) :
    (spectrum K A.mulVecLin).Finite := by
  classical
  rw [spectrum_mulVecLin_eq, spectrum_eq_coe_toFinset_roots_charpoly]
  exact Finset.finite_toSet _

/-- Every real `V × V` matrix `A` has at most `Fintype.card V` distinct real eigenvalues. -/
theorem ncard_spectrum_real_mulVecLin_le_card {V : Type*} [Fintype V] (A : Matrix V V ℝ) :
    (spectrum ℝ A.mulVecLin).ncard ≤ Fintype.card V := by
  classical
  rw [spectrum_real_mulVecLin_eq, ncard_spectrum_eq_card_toFinset_roots_charpoly]
  exact (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' A.charpoly).trans_eq (Matrix.charpoly_natDegree_eq_dim A))

private lemma isHermitian_of_isSymm_real {V : Type*} {A : Matrix V V ℝ} (hA : A.IsSymm) :
    A.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hA.eq

/-- The characteristic polynomial of any real symmetric matrix splits completely over `ℝ`. -/
theorem IsSymm.splits_charpoly_real {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsSymm) :
    A.charpoly.Splits :=
  (isHermitian_of_isSymm_real hA).splits_charpoly

/-- Counting algebraic multiplicity, a real symmetric `V × V` matrix has `Fintype.card V` real
roots in `A.charpoly.roots`. -/
theorem IsSymm.card_roots_charpoly_eq_card {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) :
    A.charpoly.roots.card = Fintype.card V := by
  rw [Polynomial.splits_iff_card_roots.mp hA.splits_charpoly_real,
    Matrix.charpoly_natDegree_eq_dim]

/-- Every complex eigenvalue of a real symmetric matrix is real: the `ℂ`-spectrum of
`A.map Complex.ofReal` is the image of `spectrum ℝ A` under `Complex.ofReal`. -/
theorem IsSymm.spectrum_complex_map_ofReal {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) :
    spectrum ℂ (A.map Complex.ofReal) = Complex.ofReal '' spectrum ℝ A := by
  have hHerm : A.IsHermitian := isHermitian_of_isSymm_real hA
  have hmap : A.map Complex.ofReal = A.map Complex.ofRealHom := rfl
  have hchar : (A.map Complex.ofReal).charpoly =
      ∏ i : V, (X - C (Complex.ofReal (hHerm.eigenvalues i))) := by
    rw [hmap, Matrix.charpoly_map, hHerm.charpoly_eq]
    simp [Polynomial.map_prod]
  ext z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hchar, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff, hHerm.spectrum_real_eq_range_eigenvalues]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.mem_univ,
    true_and, sub_eq_zero, Set.mem_image, Set.mem_range, exists_exists_eq_and]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩⟩

/-- Reindexing a matrix along any bijection `e : V ≃ W` preserves `spectrum R A.mulVecLin`. -/
theorem spectrum_mulVecLin_reindex {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    (e : V ≃ W) (A : Matrix V V R) :
    spectrum R (A.reindex e e).mulVecLin = spectrum R A.mulVecLin := by
  classical
  rw [spectrum_mulVecLin_eq, spectrum_mulVecLin_eq, ← Matrix.coe_reindexAlgEquiv R R e]
  exact AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv R R e) A

/-- Over a field `K`, the operator spectrum of a `2 × 2` block-diagonal matrix
`Matrix.fromBlocks A 0 0 B` is the union of the operator spectra of `A` and `B`. -/
@[simp]
theorem spectrum_mulVecLin_fromBlocks_zero {V W K : Type*} [Fintype V] [Fintype W] [Field K]
    (A : Matrix V V K) (B : Matrix W W K) :
    spectrum K (Matrix.fromBlocks A 0 0 B).mulVecLin =
      spectrum K A.mulVecLin ∪ spectrum K B.mulVecLin := by
  classical
  ext μ
  simp [spectrum_mulVecLin_eq, Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def]

/-- An indexed block-diagonal matrix `Matrix.blockDiagonal' M` is symmetric if and only if each
diagonal block `M i` is symmetric. -/
@[grind =]
theorem isSymm_blockDiagonal'_iff {ι R : Type*} {W : ι → Type*} [DecidableEq ι] [Zero R]
    {M : ∀ i, Matrix (W i) (W i) R} :
    (Matrix.blockDiagonal' M).IsSymm ↔ ∀ i, (M i).IsSymm := by
  simp only [Matrix.IsSymm, Matrix.blockDiagonal'_transpose, Matrix.blockDiagonal'_inj, funext_iff]

/-- Over a field `K`, the root multiset of `(Matrix.blockDiagonal' M).charpoly` is the sum of the
root multisets of the diagonal blocks `(M i).charpoly`. -/
theorem roots_charpoly_blockDiagonal' {ι K : Type*} {W : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    [Field K] (M : ∀ i, Matrix (W i) (W i) K) :
    (Matrix.blockDiagonal' M).charpoly.roots = ∑ i : ι, (M i).charpoly.roots := by
  rw [charpoly_blockDiagonal', Polynomial.roots_prod]
  · rfl
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (M i).charpoly_monic.ne_zero

/-- Over a field `K`, the operator spectrum of `Matrix.blockDiagonal' M` is the indexed union of
the operator spectra of its blocks `M i`, without requiring decidable equality on the fibers
`W i`. -/
@[simp]
theorem spectrum_mulVecLin_blockDiagonal' {ι K : Type*} {W : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (W i)] [Field K]
    (M : ∀ i, Matrix (W i) (W i) K) :
    spectrum K (Matrix.blockDiagonal' M).mulVecLin = ⋃ i : ι, spectrum K (M i).mulVecLin := by
  let _ : ∀ i, DecidableEq (W i) := fun _ ↦ Classical.decEq _
  ext μ
  simp [spectrum_mulVecLin_eq, Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    Polynomial.eval_prod, Finset.prod_eq_zero_iff]

end Matrix

/-! ### 2. Pattern Decomposition on Disjoint Sums and Indexed Disjoint Unions -/

namespace SimpleGraph

section DisjointPattern

-- `@[simp]` omitted on `fromBlocks_zero_mem_symmPattern_sum_iff` because `mem_symmPattern_iff`
-- already unfolds pattern membership in `simpNF`.
/-- A `2 × 2` block-diagonal matrix `Matrix.fromBlocks A 0 0 B` belongs to `(G ⊕g H).symmPattern K`
if and only if `A ∈ G.symmPattern K` and `B ∈ H.symmPattern K`. -/
@[grind =]
theorem fromBlocks_zero_mem_symmPattern_sum_iff {V W K : Type*} [Zero K]
    {G : SimpleGraph V} {H : SimpleGraph W} {A : Matrix V V K} {B : Matrix W W K} :
    Matrix.fromBlocks A 0 0 B ∈ (G ⊕g H).symmPattern K ↔
      A ∈ G.symmPattern K ∧ B ∈ H.symmPattern K := by
  simp only [mem_symmPattern_iff]
  have hsymm : (Matrix.fromBlocks A 0 0 B).IsSymm ↔ A.IsSymm ∧ B.IsSymm := by
    simp [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_inj]
  rw [hsymm]
  refine ⟨fun ⟨⟨hAs, hBs⟩, hab⟩ ↦ ⟨⟨hAs, fun i j hij ↦ ?_⟩, ⟨hBs, fun i j hij ↦ ?_⟩⟩,
    fun ⟨⟨hAs, hA⟩, ⟨hBs, hB⟩⟩ ↦ ⟨⟨hAs, hBs⟩, ?_⟩⟩
  · simpa using hab (.inl i) (.inl j) (by simpa using hij)
  · simpa using hab (.inr i) (.inr j) (by simpa using hij)
  · rintro (i | i) (j | j) hij
    · exact hA i j (by simpa using hij)
    · simp
    · simp
    · exact hB i j (by simpa using hij)

/-- Every matrix `M` in `(G ⊕g H).symmPattern K` has vanishing off-diagonal blocks and equals
`Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂`. -/
theorem eq_fromBlocks_zero_of_mem_symmPattern_sum {V W K : Type*} [Zero K]
    {G : SimpleGraph V} {H : SimpleGraph W} {M : Matrix (V ⊕ W) (V ⊕ W) K}
    (hM : M ∈ (G ⊕g H).symmPattern K) :
    M = Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂ := by
  have hmem := (mem_symmPattern_iff _ _).mp hM
  have h12 : M.toBlocks₁₂ = 0 := by
    ext i j
    exact not_ne_iff.mp ((hmem.2 (.inl i) (.inr j) (by simp)).not.mpr (by simp))
  have h21 : M.toBlocks₂₁ = 0 := by
    ext i j
    exact not_ne_iff.mp ((hmem.2 (.inr i) (.inl j) (by simp)).not.mpr (by simp))
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M, h12, h21]

/-- If `M ∈ (G ⊕g H).symmPattern K`, then its diagonal blocks satisfy
`M.toBlocks₁₁ ∈ G.symmPattern K` and `M.toBlocks₂₂ ∈ H.symmPattern K`. -/
theorem toBlocks_mem_symmPattern_of_mem_symmPattern_sum {V W K : Type*} [Zero K]
    {G : SimpleGraph V} {H : SimpleGraph W} {M : Matrix (V ⊕ W) (V ⊕ W) K}
    (hM : M ∈ (G ⊕g H).symmPattern K) :
    M.toBlocks₁₁ ∈ G.symmPattern K ∧ M.toBlocks₂₂ ∈ H.symmPattern K := by
  rw [eq_fromBlocks_zero_of_mem_symmPattern_sum hM] at hM
  exact fromBlocks_zero_mem_symmPattern_sum_iff.mp hM

-- `@[simp]` omitted on `blockDiagonal'_mem_symmPattern_sigmaGraph_iff` because
-- `mem_symmPattern_iff` already unfolds pattern membership in `simpNF`.
/-- An indexed block-diagonal matrix `Matrix.blockDiagonal' M` belongs to
`(sigmaGraph G).symmPattern K` if and only if each block `M i` belongs to `(G i).symmPattern K`. -/
@[grind =]
theorem blockDiagonal'_mem_symmPattern_sigmaGraph_iff {ι K : Type*} {W : ι → Type*}
    [DecidableEq ι] [Zero K] {G : ∀ i, SimpleGraph (W i)} {M : ∀ i, Matrix (W i) (W i) K} :
    Matrix.blockDiagonal' M ∈ (sigmaGraph G).symmPattern K ↔ ∀ i, M i ∈ (G i).symmPattern K := by
  simp only [mem_symmPattern_iff, Matrix.isSymm_blockDiagonal'_iff]
  refine ⟨fun ⟨hsymm, hpat⟩ i ↦ ⟨hsymm i, fun u v huv ↦ ?_⟩, fun h ↦ ⟨fun i ↦ (h i).1, ?_⟩⟩
  · have hne : (⟨i, u⟩ : Σ k, W k) ≠ ⟨i, v⟩ :=
      fun heq ↦ huv (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
    simpa [Matrix.blockDiagonal'_apply_eq, sigmaGraph_adj_mk_mk] using hpat ⟨i, u⟩ ⟨i, v⟩ hne
  · rintro ⟨i, u⟩ ⟨j, v⟩ hne
    by_cases hij : i = j
    · subst hij
      have huv : u ≠ v := fun heq ↦ hne (congrArg (Sigma.mk i) heq)
      simpa [Matrix.blockDiagonal'_apply_eq, sigmaGraph_adj_mk_mk] using (h i).2 u v huv
    · have hnadj : ¬ (sigmaGraph G).Adj ⟨i, u⟩ ⟨j, v⟩ := sigmaGraph_adj_of_fst_ne G hij
      simp [Matrix.blockDiagonal'_apply_ne M u v hij, hnadj]

/-- Restricting any matrix `M ∈ (sigmaGraph G).symmPattern K` to its `i`-th diagonal block yields
`Matrix.blockDiag' M i ∈ (G i).symmPattern K`. -/
theorem blockDiag'_mem_symmPattern_of_mem_symmPattern_sigmaGraph {ι K : Type*} {W : ι → Type*}
    [Zero K] {G : ∀ i, SimpleGraph (W i)} {M : Matrix (Σ i, W i) (Σ i, W i) K}
    (hM : M ∈ (sigmaGraph G).symmPattern K) (i : ι) :
    Matrix.blockDiag' M i ∈ (G i).symmPattern K := by
  have hmem := (mem_symmPattern_iff _ _).mp hM
  rw [mem_symmPattern_iff]
  refine ⟨Matrix.IsSymm.ext fun u v ↦ hmem.1.apply ⟨i, u⟩ ⟨i, v⟩, fun u v huv ↦ ?_⟩
  have hne : (⟨i, u⟩ : Σ k, W k) ≠ ⟨i, v⟩ :=
    fun heq ↦ huv (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
  simpa [Matrix.blockDiag'_apply, sigmaGraph_adj_mk_mk] using hmem.2 ⟨i, u⟩ ⟨i, v⟩ hne

/-- Every matrix `M ∈ (sigmaGraph G).symmPattern K` is automatically block-diagonal:
`M = Matrix.blockDiagonal' (Matrix.blockDiag' M)`. -/
theorem eq_blockDiagonal'_blockDiag'_of_mem_symmPattern_sigmaGraph {ι K : Type*} {W : ι → Type*}
    [DecidableEq ι] [Zero K] {G : ∀ i, SimpleGraph (W i)} {M : Matrix (Σ i, W i) (Σ i, W i) K}
    (hM : M ∈ (sigmaGraph G).symmPattern K) :
    M = Matrix.blockDiagonal' (Matrix.blockDiag' M) := by
  have hmem := (mem_symmPattern_iff _ _).mp hM
  ext ⟨i, u⟩ ⟨j, v⟩
  by_cases hij : i = j
  · subst hij
    simp [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiag'_apply]
  · have hne : (⟨i, u⟩ : Σ k, W k) ≠ ⟨j, v⟩ := fun heq ↦ hij (congrArg Sigma.fst heq)
    have hnadj : ¬ (sigmaGraph G).Adj ⟨i, u⟩ ⟨j, v⟩ := sigmaGraph_adj_of_fst_ne G hij
    have hzero : M ⟨i, u⟩ ⟨j, v⟩ = 0 :=
      not_ne_iff.mp ((hmem.2 ⟨i, u⟩ ⟨j, v⟩ hne).not.mpr hnadj)
    rw [hzero, Matrix.blockDiagonal'_apply_ne _ u v hij]

end DisjointPattern

/-! ### 3. Minimum Number of Distinct Eigenvalues: Definition and Basic API -/

section MinDistinctEigenvalues

variable {V W : Type*}

/-- The **minimum number of distinct eigenvalues** `q(G)` of a finite simple graph `G` over `ℝ`:
the minimum cardinality `(spectrum ℝ A.mulVecLin).ncard` over all real symmetric realizations
`A ∈ G.symmPattern ℝ`. -/
@[expose]
noncomputable def minDistinctEigenvalues (G : SimpleGraph V) [Fintype V] : ℕ :=
  sInf { k : ℕ | ∃ A ∈ G.symmPattern ℝ, (spectrum ℝ A.mulVecLin).ncard = k }

/-- Definitional expansion of `SimpleGraph.minDistinctEigenvalues`. -/
theorem minDistinctEigenvalues_def (G : SimpleGraph V) [Fintype V] :
    G.minDistinctEigenvalues =
      sInf { k : ℕ | ∃ A ∈ G.symmPattern ℝ, (spectrum ℝ A.mulVecLin).ncard = k } :=
  rfl

/-- Formulation of `G.minDistinctEigenvalues` directly via the matrix spectrum `spectrum ℝ A`. -/
theorem minDistinctEigenvalues_eq_sInf_spectrum (G : SimpleGraph V) [Fintype V] [DecidableEq V] :
    G.minDistinctEigenvalues =
      sInf { k : ℕ | ∃ A ∈ G.symmPattern ℝ, (spectrum ℝ A).ncard = k } := by
  simp only [minDistinctEigenvalues_def, Matrix.spectrum_real_mulVecLin_eq]

/-- Formulation of `G.minDistinctEigenvalues` via the distinct-root count
`A.charpoly.roots.toFinset.card`. -/
theorem minDistinctEigenvalues_eq_sInf_card_toFinset_roots (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] :
    G.minDistinctEigenvalues =
      sInf { k : ℕ | ∃ A ∈ G.symmPattern ℝ, A.charpoly.roots.toFinset.card = k } := by
  simp only [minDistinctEigenvalues_eq_sInf_spectrum,
    Matrix.ncard_spectrum_eq_card_toFinset_roots_charpoly]

/-- Every realization `A ∈ G.symmPattern ℝ` upper-bounds `G.minDistinctEigenvalues` by
`(spectrum ℝ A.mulVecLin).ncard`. -/
theorem minDistinctEigenvalues_le_of_mem_symmPattern_mulVecLin {G : SimpleGraph V} [Fintype V]
    {A : Matrix V V ℝ} (hA : A ∈ G.symmPattern ℝ) :
    G.minDistinctEigenvalues ≤ (spectrum ℝ A.mulVecLin).ncard :=
  Nat.sInf_le ⟨A, hA, rfl⟩

/-- Every realization `A ∈ G.symmPattern ℝ` upper-bounds `G.minDistinctEigenvalues` by
`(spectrum ℝ A).ncard`. -/
theorem minDistinctEigenvalues_le_of_mem_symmPattern {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A ∈ G.symmPattern ℝ) :
    G.minDistinctEigenvalues ≤ (spectrum ℝ A).ncard := by
  rw [← Matrix.spectrum_real_mulVecLin_eq]
  exact minDistinctEigenvalues_le_of_mem_symmPattern_mulVecLin hA

/-- If `A ∈ G.symmPattern ℝ` has operator spectrum contained in a finite set `S`, then
`G.minDistinctEigenvalues ≤ S.card`. -/
theorem minDistinctEigenvalues_le_of_spectrum_mulVecLin_subset {G : SimpleGraph V} [Fintype V]
    {A : Matrix V V ℝ} (hA : A ∈ G.symmPattern ℝ) {S : Finset ℝ}
    (hS : spectrum ℝ A.mulVecLin ⊆ (S : Set ℝ)) :
    G.minDistinctEigenvalues ≤ S.card :=
  (minDistinctEigenvalues_le_of_mem_symmPattern_mulVecLin hA).trans
    ((Set.ncard_le_ncard hS S.finite_toSet).trans_eq (Set.ncard_coe_finset S))

/-- If `A ∈ G.symmPattern ℝ` has matrix spectrum contained in a finite set `S`, then
`G.minDistinctEigenvalues ≤ S.card`. -/
theorem minDistinctEigenvalues_le_of_spectrum_subset {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A ∈ G.symmPattern ℝ) {S : Finset ℝ}
    (hS : spectrum ℝ A ⊆ (S : Set ℝ)) :
    G.minDistinctEigenvalues ≤ S.card := by
  apply minDistinctEigenvalues_le_of_spectrum_mulVecLin_subset hA
  rwa [Matrix.spectrum_real_mulVecLin_eq]

/-- `k ≤ G.minDistinctEigenvalues` holds if and only if every matrix in `G.symmPattern ℝ` has at
least `k` distinct real eigenvalues. -/
theorem le_minDistinctEigenvalues_iff {G : SimpleGraph V} [Fintype V] {k : ℕ} :
    k ≤ G.minDistinctEigenvalues ↔
      ∀ A ∈ G.symmPattern ℝ, k ≤ (spectrum ℝ A.mulVecLin).ncard := by
  refine ⟨fun hk A hA ↦ hk.trans (minDistinctEigenvalues_le_of_mem_symmPattern_mulVecLin hA),
    fun hk ↦ ?_⟩
  obtain ⟨A₀, hA₀⟩ := G.nonempty_symmPattern ℝ
  exact le_csInf ⟨(spectrum ℝ A₀.mulVecLin).ncard, A₀, hA₀, rfl⟩
    fun n ⟨A, hA, hn⟩ ↦ hn ▸ hk A hA

/-- There exists a symmetric realization `A ∈ G.symmPattern ℝ` attaining
`(spectrum ℝ A.mulVecLin).ncard = G.minDistinctEigenvalues`. -/
theorem exists_mem_symmPattern_ncard_spectrum_mulVecLin_eq (G : SimpleGraph V) [Fintype V] :
    ∃ A ∈ G.symmPattern ℝ, (spectrum ℝ A.mulVecLin).ncard = G.minDistinctEigenvalues := by
  obtain ⟨A₀, hA₀⟩ := G.nonempty_symmPattern ℝ
  exact Nat.sInf_mem
    (s := { k : ℕ | ∃ A ∈ G.symmPattern ℝ, (spectrum ℝ A.mulVecLin).ncard = k })
    ⟨(spectrum ℝ A₀.mulVecLin).ncard, A₀, hA₀, rfl⟩

/-- There exists a symmetric realization `A ∈ G.symmPattern ℝ` attaining
`(spectrum ℝ A).ncard = G.minDistinctEigenvalues`. -/
theorem exists_mem_symmPattern_ncard_spectrum_eq (G : SimpleGraph V) [Fintype V] [DecidableEq V] :
    ∃ A ∈ G.symmPattern ℝ, (spectrum ℝ A).ncard = G.minDistinctEigenvalues := by
  simpa [Matrix.spectrum_real_mulVecLin_eq] using
    G.exists_mem_symmPattern_ncard_spectrum_mulVecLin_eq

/-- Graph isomorphisms preserve `minDistinctEigenvalues`. -/
theorem Iso.minDistinctEigenvalues_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] (e : G ≃g H) :
    G.minDistinctEigenvalues = H.minDistinctEigenvalues := by
  refine le_antisymm ?_ ?_
  · rw [le_minDistinctEigenvalues_iff]
    intro B hB
    have hB' : B.reindex e.symm e.symm ∈ G.symmPattern ℝ :=
      (reindex_mem_symmPattern_iff ℝ e.symm).mpr hB
    have hle := minDistinctEigenvalues_le_of_mem_symmPattern_mulVecLin hB'
    rwa [Matrix.spectrum_mulVecLin_reindex] at hle
  · rw [le_minDistinctEigenvalues_iff]
    intro A hA
    have hA' : A.reindex e e ∈ H.symmPattern ℝ :=
      (reindex_mem_symmPattern_iff ℝ e).mpr hA
    have hle := minDistinctEigenvalues_le_of_mem_symmPattern_mulVecLin hA'
    rwa [Matrix.spectrum_mulVecLin_reindex] at hle

/-- For every finite simple graph `G`, `G.minDistinctEigenvalues ≤ Fintype.card V`. -/
theorem minDistinctEigenvalues_le_card (G : SimpleGraph V) [Fintype V] :
    G.minDistinctEigenvalues ≤ Fintype.card V := by
  obtain ⟨A, hA⟩ := G.nonempty_symmPattern ℝ
  exact (minDistinctEigenvalues_le_of_mem_symmPattern_mulVecLin hA).trans
    (Matrix.ncard_spectrum_real_mulVecLin_le_card A)

/-- On an empty vertex type, every graph has `minDistinctEigenvalues = 0`. -/
@[simp]
theorem minDistinctEigenvalues_isEmpty [IsEmpty V] (G : SimpleGraph V) [Fintype V] :
    G.minDistinctEigenvalues = 0 :=
  Nat.eq_zero_of_le_zero (G.minDistinctEigenvalues_le_card.trans_eq Fintype.card_eq_zero)

/-- On any nonempty finite vertex set, every simple graph has at least `1` distinct eigenvalue. -/
theorem one_le_minDistinctEigenvalues (G : SimpleGraph V) [Fintype V] [Nonempty V] :
    1 ≤ G.minDistinctEigenvalues := by
  rw [le_minDistinctEigenvalues_iff]
  intro A hA
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hHerm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact ((mem_symmPattern_iff _ _).mp hA).1.eq
  have hmem : hHerm.eigenvalues v₀ ∈ spectrum ℝ A.mulVecLin := by
    rw [Matrix.spectrum_real_mulVecLin_eq]
    exact hHerm.eigenvalues_mem_spectrum_real v₀
  exact (Set.ncard_pos (Matrix.finite_spectrum_mulVecLin A)).mpr ⟨hHerm.eigenvalues v₀, hmem⟩

/-- `G.minDistinctEigenvalues = 0` holds if and only if the vertex type `V` is empty. -/
@[simp]
theorem minDistinctEigenvalues_eq_zero_iff (G : SimpleGraph V) [Fintype V] :
    G.minDistinctEigenvalues = 0 ↔ IsEmpty V := by
  rcases isEmpty_or_nonempty V with h | h
  · exact ⟨fun _ ↦ h, fun _ ↦ G.minDistinctEigenvalues_isEmpty⟩
  · refine ⟨fun h0 ↦ ?_, fun he ↦ (he.false h.some).elim⟩
    have h1 := G.one_le_minDistinctEigenvalues
    omega

end MinDistinctEigenvalues

/-! ### 4. Extremal Characterizations, Complete Graphs, and Path Graphs -/

section ExtremalAndPaths

/-- On any nonempty finite vertex set, the edgeless graph `⊥` has `minDistinctEigenvalues = 1`. -/
@[simp]
theorem minDistinctEigenvalues_bot {V : Type*} [Fintype V] [Nonempty V] :
    (⊥ : SimpleGraph V).minDistinctEigenvalues = 1 := by
  refine le_antisymm ?_ (one_le_minDistinctEigenvalues _)
  have hsub : spectrum ℝ (0 : Matrix V V ℝ).mulVecLin ⊆ ({0} : Finset ℝ) := by
    intro μ hμ
    rw [Finset.mem_coe, Finset.mem_singleton]
    by_contra hne
    refine spectrum.notMem_iff.mpr ?_ hμ
    have h0 : (0 : Matrix V V ℝ).mulVecLin = 0 := by ext; simp
    rw [h0, sub_zero]
    exact (IsUnit.mk0 μ hne).map (algebraMap ℝ (Module.End ℝ (V → ℝ)))
  simpa using minDistinctEigenvalues_le_of_spectrum_mulVecLin_subset
    (G := (⊥ : SimpleGraph V)) (zero_mem_symmPattern_bot ℝ) hsub

/-- On a nonempty finite vertex set, `G.minDistinctEigenvalues = 1` holds if and only if `G = ⊥`. -/
theorem minDistinctEigenvalues_eq_one_iff_eq_bot {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} :
    G.minDistinctEigenvalues = 1 ↔ G = ⊥ := by
  refine ⟨fun h1 ↦ ?_, fun hbot ↦ hbot ▸ minDistinctEigenvalues_bot⟩
  classical
  obtain ⟨A, hA, hncard⟩ := G.exists_mem_symmPattern_ncard_spectrum_eq
  rw [h1, Set.ncard_eq_one] at hncard
  obtain ⟨μ, hspec⟩ := hncard
  have hmem := (mem_symmPattern_iff _ _).mp hA
  have hHerm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hmem.1.eq
  have heig : hHerm.eigenvalues = fun _ ↦ μ := by
    ext k
    have hk : hHerm.eigenvalues k ∈ spectrum ℝ A := hHerm.eigenvalues_mem_spectrum_real k
    rwa [hspec, Set.mem_singleton_iff] at hk
  have hdiag : A = Matrix.diagonal (fun _ ↦ μ) := by
    have hst := hHerm.spectral_theorem
    have hcomp : (RCLike.ofReal ∘ hHerm.eigenvalues : V → ℝ) = fun _ ↦ μ := by ext k; simp [heig]
    rw [hcomp, ← Matrix.smul_one_eq_diagonal, map_smul, map_one,
      Matrix.smul_one_eq_diagonal] at hst
    exact hst
  ext i j
  simp only [bot_adj, iff_false]
  rcases eq_or_ne i j with rfl | hij
  · exact G.loopless.irrefl i
  · have hAij : A i j = 0 := by simp [hdiag, hij]
    exact fun hadj ↦ ((hmem.2 i j hij).mpr hadj) hAij

/-- On at least `2` vertices, the complete graph `⊤` has `minDistinctEigenvalues = 2`. -/
theorem minDistinctEigenvalues_top {V : Type*} [Fintype V] (hV : 2 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).minDistinctEigenvalues = 2 := by
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine le_antisymm ?_ ?_
  · classical
    let J : Matrix V V ℝ := Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)
    have hJ : J ∈ (⊤ : SimpleGraph V).symmPattern ℝ := by
      rw [mem_symmPattern_top_iff]
      refine ⟨Matrix.IsSymm.ext fun _ _ ↦ by simp [J, Matrix.vecMulVec_apply], fun i j _ ↦ ?_⟩
      simp [J, Matrix.vecMulVec_apply]
    have hsub : spectrum ℝ J ⊆ ({0, (Fintype.card V : ℝ)} : Finset ℝ) := by
      intro μ hμ
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
        Matrix.charpoly_vecMulVec] at hμ
      have hdot : ((fun _ : V ↦ (1 : ℝ)) ⬝ᵥ fun _ : V ↦ (1 : ℝ)) = (Fintype.card V : ℝ) := by
        simp [dotProduct]
      have hcard : Fintype.card V = (Fintype.card V - 1) + 1 := by omega
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_smul, smul_eq_mul, hdot] at hμ
      nth_rw 1 [hcard] at hμ
      have hfac : μ ^ (Fintype.card V - 1 + 1) - (Fintype.card V : ℝ) * μ ^ (Fintype.card V - 1) =
          μ ^ (Fintype.card V - 1) * (μ - (Fintype.card V : ℝ)) := by
        rw [pow_succ]
        ring
      rw [hfac, mul_eq_zero, pow_eq_zero_iff (by omega), sub_eq_zero] at hμ
      rcases hμ with rfl | rfl <;> simp
    exact (minDistinctEigenvalues_le_of_spectrum_subset hJ hsub).trans Finset.card_le_two
  · have h1 := one_le_minDistinctEigenvalues (⊤ : SimpleGraph V)
    have hne1 : (⊤ : SimpleGraph V).minDistinctEigenvalues ≠ 1 := by
      rw [ne_eq, minDistinctEigenvalues_eq_one_iff_eq_bot]
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨i, j, hij⟩ := exists_pair_ne V
      intro htop
      have hadj : (⊤ : SimpleGraph V).Adj i j := hij
      rw [htop] at hadj
      exact hadj
    omega

/-- Any finite simple graph `G` attaining maximum minimum rank `G.minRank ℝ = Fintype.card V - 1`
has `G.minDistinctEigenvalues = Fintype.card V` (every real symmetric realization has simple
spectrum). -/
theorem minDistinctEigenvalues_eq_card_of_minRank_eq_card_sub_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hmr : G.minRank ℝ = Fintype.card V - 1) :
    G.minDistinctEigenvalues = Fintype.card V := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp
  · refine le_antisymm G.minDistinctEigenvalues_le_card ?_
    rw [le_minDistinctEigenvalues_iff]
    intro A hA
    classical
    rw [Matrix.spectrum_real_mulVecLin_eq]
    have hHerm : A.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact ((mem_symmPattern_iff _ _).mp hA).1.eq
    have hinj : Function.Injective hHerm.eigenvalues := by
      intro i j hij
      by_contra hne
      let μ : ℝ := hHerm.eigenvalues i
      let B : Matrix V V ℝ := A - Matrix.diagonal (fun _ ↦ μ)
      have hB_ge : Fintype.card V - 1 ≤ B.rank :=
        hmr ▸ minRank_le (sub_diagonal_mem_symmPattern G ℝ hA (fun _ ↦ μ))
      let D : Matrix V V ℝ := Matrix.diagonal (fun k ↦ hHerm.eigenvalues k - μ)
      have hB_eq : B = Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hHerm.eigenvectorUnitary D := by
        have hst := hHerm.spectral_theorem
        have hcomp : (RCLike.ofReal ∘ hHerm.eigenvalues : V → ℝ) = hHerm.eigenvalues := by
          ext k; simp
        rw [hcomp] at hst
        have hμ : Matrix.diagonal (fun _ : V ↦ μ) =
            Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hHerm.eigenvectorUnitary
              (Matrix.diagonal (fun _ : V ↦ μ)) := by
          rw [← Matrix.smul_one_eq_diagonal, map_smul, map_one]
        change A - Matrix.diagonal (fun _ ↦ μ) = _
        conv_lhs => rw [hst, hμ]
        rw [← map_sub]
        congr 1
        ext k l
        by_cases hkl : k = l <;> simp [D, hkl]
      have hB_le_D : B.rank ≤ D.rank := by
        rw [hB_eq, Unitary.conjStarAlgAut_apply]
        exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
      have hD_rank :
          D.rank = Fintype.card V - Fintype.card { k : V // hHerm.eigenvalues k - μ = 0 } := by
        simp [D, Matrix.rank_diagonal]
      have hker_two : 2 ≤ Fintype.card { k : V // hHerm.eigenvalues k - μ = 0 } := by
        have _ : Nontrivial { k : V // hHerm.eigenvalues k - μ = 0 } :=
          ⟨⟨i, by simp [μ]⟩, ⟨j, by simp [μ, hij]⟩, fun h ↦ hne (congrArg Subtype.val h)⟩
        exact Fintype.one_lt_card
      have hker_le : Fintype.card { k : V // hHerm.eigenvalues k - μ = 0 } ≤ Fintype.card V :=
        Fintype.card_subtype_le _
      omega
    rw [hHerm.spectrum_real_eq_range_eigenvalues, Set.ncard_range_of_injective hinj,
      Nat.card_eq_fintype_card]

/-- The path graph `SimpleGraph.pathGraph n` on `n` vertices has `minDistinctEigenvalues = n`. -/
@[simp]
theorem minDistinctEigenvalues_pathGraph (n : ℕ) :
    (SimpleGraph.pathGraph n).minDistinctEigenvalues = n := by
  simpa using minDistinctEigenvalues_eq_card_of_minRank_eq_card_sub_one
    (G := SimpleGraph.pathGraph n) (by simp)

/-- Every finite tree of maximum degree at most `2` has `minDistinctEigenvalues` equal to
`Fintype.card V`. -/
theorem IsTree.minDistinctEigenvalues_eq_card_of_degree_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (hG : G.IsTree) (hdeg : ∀ x, G.degree x ≤ 2) :
    G.minDistinctEigenvalues = Fintype.card V :=
  minDistinctEigenvalues_eq_card_of_minRank_eq_card_sub_one
    (hG.minRank_eq_card_sub_one_of_degree_le_two hdeg ℝ)

end ExtremalAndPaths

/-! ### 5. Disjoint Sums and Indexed Disjoint Unions -/

section DisjointUnion

/-- The minimum number of distinct eigenvalues of the left summand `G` never exceeds that of the
binary disjoint sum `G ⊕g H`. -/
theorem minDistinctEigenvalues_le_sum_left {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.minDistinctEigenvalues ≤ (G ⊕g H).minDistinctEigenvalues := by
  rw [le_minDistinctEigenvalues_iff]
  intro M hM
  have hblocks := toBlocks_mem_symmPattern_of_mem_symmPattern_sum hM
  have hspec : spectrum ℝ M.toBlocks₁₁.mulVecLin ⊆ spectrum ℝ M.mulVecLin := by
    conv_rhs => rw [eq_fromBlocks_zero_of_mem_symmPattern_sum hM,
      Matrix.spectrum_mulVecLin_fromBlocks_zero]
    exact Set.subset_union_left
  exact (minDistinctEigenvalues_le_of_mem_symmPattern_mulVecLin hblocks.1).trans
    (Set.ncard_le_ncard hspec (Matrix.finite_spectrum_mulVecLin M))

/-- The minimum number of distinct eigenvalues of the right summand `H` never exceeds that of the
binary disjoint sum `G ⊕g H`. -/
theorem minDistinctEigenvalues_le_sum_right {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    H.minDistinctEigenvalues ≤ (G ⊕g H).minDistinctEigenvalues := by
  rw [le_minDistinctEigenvalues_iff]
  intro M hM
  have hblocks := toBlocks_mem_symmPattern_of_mem_symmPattern_sum hM
  have hspec : spectrum ℝ M.toBlocks₂₂.mulVecLin ⊆ spectrum ℝ M.mulVecLin := by
    conv_rhs => rw [eq_fromBlocks_zero_of_mem_symmPattern_sum hM,
      Matrix.spectrum_mulVecLin_fromBlocks_zero]
    exact Set.subset_union_right
  exact (minDistinctEigenvalues_le_of_mem_symmPattern_mulVecLin hblocks.2).trans
    (Set.ncard_le_ncard hspec (Matrix.finite_spectrum_mulVecLin M))

/-- If `G` and `H` admit symmetric realizations whose operator spectra both lie in a finite set
`S`, then `(G ⊕g H).minDistinctEigenvalues ≤ S.card`. -/
theorem minDistinctEigenvalues_sum_le_of_spectrum_mulVecLin_subset {V W : Type*}
    [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {A : Matrix V V ℝ} {B : Matrix W W ℝ} {S : Finset ℝ}
    (hA : A ∈ G.symmPattern ℝ) (hB : B ∈ H.symmPattern ℝ)
    (hAS : spectrum ℝ A.mulVecLin ⊆ (S : Set ℝ))
    (hBS : spectrum ℝ B.mulVecLin ⊆ (S : Set ℝ)) :
    (G ⊕g H).minDistinctEigenvalues ≤ S.card := by
  refine minDistinctEigenvalues_le_of_spectrum_mulVecLin_subset
    (fromBlocks_zero_mem_symmPattern_sum_iff.mpr ⟨hA, hB⟩) ?_
  rw [Matrix.spectrum_mulVecLin_fromBlocks_zero]
  exact Set.union_subset hAS hBS

/-- Every component `G i` of an indexed disjoint union `sigmaGraph G` satisfies
`(G i).minDistinctEigenvalues ≤ (sigmaGraph G).minDistinctEigenvalues`. -/
theorem minDistinctEigenvalues_le_sigmaGraph {ι : Type*} {W : ι → Type*}
    [Fintype ι] [∀ i, Fintype (W i)] (G : ∀ i : ι, SimpleGraph (W i)) (i : ι) :
    (G i).minDistinctEigenvalues ≤ (sigmaGraph G).minDistinctEigenvalues := by
  rw [le_minDistinctEigenvalues_iff]
  intro M hM
  classical
  have hMi : Matrix.blockDiag' M i ∈ (G i).symmPattern ℝ :=
    blockDiag'_mem_symmPattern_of_mem_symmPattern_sigmaGraph hM i
  have hsub : spectrum ℝ (Matrix.blockDiag' M i).mulVecLin ⊆ spectrum ℝ M.mulVecLin := by
    conv_rhs => rw [eq_blockDiagonal'_blockDiag'_of_mem_symmPattern_sigmaGraph hM,
      Matrix.spectrum_mulVecLin_blockDiagonal']
    exact Set.subset_iUnion (fun j ↦ spectrum ℝ (Matrix.blockDiag' M j).mulVecLin) i
  exact (minDistinctEigenvalues_le_of_mem_symmPattern_mulVecLin hMi).trans
    (Set.ncard_le_ncard hsub (Matrix.finite_spectrum_mulVecLin M))

/-- Common-spectrum union bound: if every component `G i` admits a symmetric realization whose
operator spectrum lies in a finite set `S ⊆ ℝ`, then
`(sigmaGraph G).minDistinctEigenvalues ≤ S.card`. -/
theorem minDistinctEigenvalues_sigmaGraph_le_of_exists_spectrum_mulVecLin_subset
    {ι : Type*} {W : ι → Type*} [Fintype ι] [∀ i, Fintype (W i)]
    {G : ∀ i : ι, SimpleGraph (W i)} {S : Finset ℝ}
    (hM : ∀ i, ∃ M ∈ (G i).symmPattern ℝ, spectrum ℝ M.mulVecLin ⊆ (S : Set ℝ)) :
    (sigmaGraph G).minDistinctEigenvalues ≤ S.card := by
  classical
  choose M hM_mem hM_sub using hM
  refine minDistinctEigenvalues_le_of_spectrum_mulVecLin_subset
    (blockDiagonal'_mem_symmPattern_sigmaGraph_iff.mpr hM_mem) ?_
  rw [Matrix.spectrum_mulVecLin_blockDiagonal']
  exact Set.iUnion_subset hM_sub

end DisjointUnion

/-! ### 6. Concrete Low-Order Witnesses and Spectral Coalescence -/

section Witnesses

/-- Exact value on the three-vertex edgeless graph:
`(⊥ : SimpleGraph (Fin 3)).minDistinctEigenvalues = 1`. -/
theorem minDistinctEigenvalues_bot_three :
    (⊥ : SimpleGraph (Fin 3)).minDistinctEigenvalues = 1 :=
  minDistinctEigenvalues_bot

/-- Exact value on the three-vertex complete graph:
`(⊤ : SimpleGraph (Fin 3)).minDistinctEigenvalues = 2`. -/
theorem minDistinctEigenvalues_top_three :
    (⊤ : SimpleGraph (Fin 3)).minDistinctEigenvalues = 2 :=
  minDistinctEigenvalues_top (by simp)

/-- Exact value on the three-vertex path graph:
`(SimpleGraph.pathGraph 3).minDistinctEigenvalues = 3`. -/
theorem minDistinctEigenvalues_pathGraph_three :
    (SimpleGraph.pathGraph 3).minDistinctEigenvalues = 3 :=
  minDistinctEigenvalues_pathGraph 3

/-- Exact value on the four-vertex edgeless graph:
`(⊥ : SimpleGraph (Fin 4)).minDistinctEigenvalues = 1`. -/
theorem minDistinctEigenvalues_bot_four :
    (⊥ : SimpleGraph (Fin 4)).minDistinctEigenvalues = 1 :=
  minDistinctEigenvalues_bot

/-- Exact value on the four-vertex complete graph:
`(⊤ : SimpleGraph (Fin 4)).minDistinctEigenvalues = 2`. -/
theorem minDistinctEigenvalues_top_four :
    (⊤ : SimpleGraph (Fin 4)).minDistinctEigenvalues = 2 :=
  minDistinctEigenvalues_top (by simp)

/-- Exact value on the four-vertex path graph:
`(SimpleGraph.pathGraph 4).minDistinctEigenvalues = 4`. -/
theorem minDistinctEigenvalues_pathGraph_four :
    (SimpleGraph.pathGraph 4).minDistinctEigenvalues = 4 :=
  minDistinctEigenvalues_pathGraph 4

/-- Strict separation between the edgeless graph and the complete graph on `Fin 4`. -/
theorem minDistinctEigenvalues_bot_lt_top_four :
    (⊥ : SimpleGraph (Fin 4)).minDistinctEigenvalues <
      (⊤ : SimpleGraph (Fin 4)).minDistinctEigenvalues := by
  rw [minDistinctEigenvalues_bot_four, minDistinctEigenvalues_top_four]
  decide

/-- Strict separation between the complete graph and the path graph on `Fin 4`. -/
theorem minDistinctEigenvalues_top_lt_pathGraph_four :
    (⊤ : SimpleGraph (Fin 4)).minDistinctEigenvalues <
      (SimpleGraph.pathGraph 4).minDistinctEigenvalues := by
  rw [minDistinctEigenvalues_top_four, minDistinctEigenvalues_pathGraph_four]
  decide

/-- Sharpness witness for `SimpleGraph.minDistinctEigenvalues_top`: on `Fin 1`, the hypothesis
`2 ≤ Fintype.card V` fails and `(⊤ : SimpleGraph (Fin 1)).minDistinctEigenvalues = 1 ≠ 2`. -/
theorem minDistinctEigenvalues_top_fin1_ne_two :
    (⊤ : SimpleGraph (Fin 1)).minDistinctEigenvalues ≠ 2 := by
  have htop : (⊤ : SimpleGraph (Fin 1)) = ⊥ := by
    ext i j
    simp [Subsingleton.elim i j]
  rw [htop, minDistinctEigenvalues_bot]
  decide

/-- Spectral coalescence witness on four vertices: the disjoint union `K₂ ⊕g K₂` has
`minDistinctEigenvalues = 2 < 4`. -/
theorem minDistinctEigenvalues_sum_top_fin2 :
    ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).minDistinctEigenvalues = 2 := by
  have hK2 : (⊤ : SimpleGraph (Fin 2)).minDistinctEigenvalues = 2 :=
    minDistinctEigenvalues_top (by simp)
  refine le_antisymm ?_ ?_
  · obtain ⟨A, hA, hncard⟩ :=
      (⊤ : SimpleGraph (Fin 2)).exists_mem_symmPattern_ncard_spectrum_mulVecLin_eq
    let S : Finset ℝ := (Matrix.finite_spectrum_mulVecLin A).toFinset
    have hS_sub : spectrum ℝ A.mulVecLin ⊆ (S : Set ℝ) := by simp [S]
    have hle := minDistinctEigenvalues_sum_le_of_spectrum_mulVecLin_subset hA hA hS_sub hS_sub
    have hScard : S.card = 2 := by
      rw [← Set.ncard_coe_finset S]
      simpa [S, hK2] using hncard
    exact hle.trans_eq hScard
  · exact hK2.symm.trans_le
      (minDistinctEigenvalues_le_sum_left (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)))

end Witnesses

end SimpleGraph

