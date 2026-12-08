module

public import Mathlib.Analysis.Matrix.PosDef

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Eigenvalue Interlacing, Rayleigh Quotients, and Subspace Courant-Fischer Bounds

For Hermitian matrices over `[RCLike 𝕜]`, this module develops ascending eigenvalues
`Matrix.IsHermitian.eigenvaluesInc`, general, tight, and single-step eigenvalue interlacing
(`Matrix.Interlaces`, `Matrix.TightlyInterlaces`, `Matrix.StepInterlaces`), Cauchy interlacing,
Poincare separation, the real Rayleigh quotient `Matrix.rayleighQuotient`, and subspace-restricted
Courant-Fischer min-max and max-min functionals with exact pullback along injective linear maps.

## Main declarations

- `IsHermitian.eigenvaluesInc`: nondecreasing eigenvalues with monotonicity, diagonal evaluation,
  reindexing/unitary congruence invariance, negation reversal, and PSD nonnegativity.
- `Interlaces`, `TightlyInterlaces`, `StepInterlaces`: ascending interlacing predicates with
  reflexivity, transitivity, chain induction, reindexing, Cauchy submatrix, and Poincare separation.
- `rayleighQuotient`: real Rayleigh quotient `(x ⬝ᵥ A *ᵥ x) / (x ⬝ᵥ x)` with scale invariance,
  Euclidean inner-product bridge, isometric pullback, and spectral bounds.
- `subspaceSupNonZero`, `subspaceInfNonZero`, `minMaxFunctional`, `maxMinFunctional`,
  `minMaxSubspaceFunctional`, `maxMinSubspaceFunctional`: variational functionals with negation
  duality, ascending Courant-Fischer identities, subspace monotonicity, injective-map pullback,
  and variational Rayleigh interlacing (`Interlaces.of_rayleighQuotient_bounds`).
- `exists_tightlyInterlaces_fin_two`, `exists_interlaces_and_not_tightlyInterlaces_fin_two`,
  `exists_not_interlaces_fin_two`, `exists_pointwiseEndpoint_and_not_tightlyInterlaces_fin_three`:
  explicit non-vacuity and separation witnesses.

## Source correspondence

- `\label{def:matrix-interlacing-asc-rayleigh}`: `IsHermitian.eigenvaluesInc`, `rayleighQuotient`.
- `\label{prop:matrix-interlacing-asc-rayleigh}`: `IsHermitian.eigenvaluesInc_mono`,
  `eigenvaluesInc_congr`, `eigenvaluesInc_diagonal`, `eigenvaluesInc_reindex`,
  `eigenvaluesInc_conjTranspose_mul_mul_of_unitary`, `eigenvaluesInc_neg`,
  `PosSemidef.eigenvaluesInc_nonneg`, `rayleighQuotient_smul`,
  `rayleighQuotient_eq_re_inner_div_sq_norm`, `rayleighQuotient_eq_inner_of_norm_eq_one`,
  `rayleighQuotient_le_of_le_smul`, `rayleighQuotient_conjTranspose_mul_mul`,
  `eigenvaluesInc_zero_le_rayleighQuotient`, `rayleighQuotient_le_eigenvaluesInc_last`,
  `bddBelow_rayleighQuotient`, `bddAbove_rayleighQuotient`.
- `\label{def:matrix-interlacing-predicates}`: `Interlaces`, `TightlyInterlaces`, `StepInterlaces`.
- `\label{thm:matrix-interlacing-cauchy-poincare}`: `Interlaces.refl`, `trans`,
  `interlaces_of_chain`, `Interlaces.reindex`, `submatrix`, `of_isometry`,
  `conjTranspose_mul_mul`, `TightlyInterlaces.interlaces`, `refl`, `StepInterlaces.interlaces`,
  `stepInterlaces_iff_card_succ_eq_and_interlaces`.
- `\label{def:matrix-interlacing-minmax-functionals}`: `subspaceSupNonZero`, `subspaceInfNonZero`,
  `minMaxFunctional`, `maxMinFunctional`, `minMaxSubspaceFunctional`, `maxMinSubspaceFunctional`.
- `\label{thm:matrix-interlacing-courant-fischer}`: `subspaceInfNonZero_neg`,
  `maxMinSubspaceFunctional_neg`, `minMaxSubspaceFunctional_neg`, `maxMinFunctional_neg`,
  `eigenvaluesInc_eq_maxMinFunctional`, `eigenvaluesInc_eq_minMaxFunctional`,
  `minMaxFunctional_le_minMaxSubspaceFunctional`, `maxMinSubspaceFunctional_le_maxMinFunctional`,
  `minMaxSubspaceFunctional_mono`, `maxMinSubspaceFunctional_mono`,
  `subspaceSupNonZero_map_of_injective`, `minMaxSubspaceFunctional_map_of_injective`,
  `maxMinSubspaceFunctional_map_of_injective`, `minMaxSubspaceFunctional_range`,
  `maxMinSubspaceFunctional_range`, `minMaxSubspaceFunctional_map_linearEquiv`,
  `maxMinSubspaceFunctional_map_linearEquiv`, `Interlaces.of_rayleighQuotient_bounds`.
- `\label{prop:matrix-interlacing-witnesses}`: `exists_tightlyInterlaces_fin_two`,
  `exists_interlaces_and_not_tightlyInterlaces_fin_two`, `exists_not_interlaces_fin_two`,
  `exists_pointwiseEndpoint_and_not_tightlyInterlaces_fin_three`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Matrix

/-! ### Ascending Eigenvalues of Hermitian Matrices -/

section EigenvaluesInc

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Nondecreasing enumeration of the eigenvalues of a Hermitian matrix, repeated by multiplicity,
obtained by reversing `Matrix.IsHermitian.eigenvalues₀`. -/
noncomputable def IsHermitian.eigenvaluesInc {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    Fin (Fintype.card n) → ℝ := fun i ↦ hA.eigenvalues₀ i.rev

theorem IsHermitian.eigenvaluesInc_def {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : Fin (Fintype.card n)) : hA.eigenvaluesInc i = hA.eigenvalues₀ i.rev := rfl

@[simp, grind =]
theorem IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀ {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : Fin (Fintype.card n)) : hA.eigenvaluesInc i.rev = hA.eigenvalues₀ i := by
  simp only [eigenvaluesInc_def, Fin.rev_rev]

/-- The ascending eigenvalue enumeration of a Hermitian matrix is monotone (nondecreasing). -/
theorem IsHermitian.eigenvaluesInc_mono {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    Monotone hA.eigenvaluesInc := fun _ _ hij ↦ hA.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- Ascending eigenvalues depend only on the matrix, not on the proof of Hermiticity. -/
theorem IsHermitian.eigenvaluesInc_congr {A B : Matrix n n 𝕜} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.eigenvaluesInc = hB.eigenvaluesInc := by
  subst h; rfl

/-- For a real diagonal matrix indexed by `Fin k` with monotone diagonal entries `d`, the
ascending eigenvalue enumeration recovers `d`. -/
theorem IsHermitian.eigenvaluesInc_diagonal {k : ℕ} {d : Fin k → ℝ} (hd : Monotone d)
    (hD : (diagonal fun i : Fin k ↦ (d i : 𝕜)).IsHermitian) (i : Fin (Fintype.card (Fin k))) :
    hD.eigenvaluesInc i = d (Fin.cast (Fintype.card_fin k) i) := by
  set D : Matrix (Fin k) (Fin k) 𝕜 := diagonal fun r ↦ (d r : 𝕜)
  set w := (EuclideanSpace.basisFun (Fin k) 𝕜).reindex
    ((finCongr (Fintype.card_fin k)).symm.trans Fin.revPerm)
  set μ : Fin (Fintype.card (Fin k)) → ℝ := fun r ↦ d (Fin.cast (Fintype.card_fin k) r.rev)
  have hw : ∀ r, D.toEuclideanLin (w r) = (μ r : 𝕜) • w r := fun r ↦ by
    have hs : w r = EuclideanSpace.single (Fin.cast (Fintype.card_fin k) r.rev) (1 : 𝕜) := by
      simp [w, EuclideanSpace.basisFun_apply]
    rw [hs, EuclideanSpace.single]; ext a
    simp only [toLpLin_apply, PiLp.ofLp_single, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul,
      D, diagonal_mulVec_single, mul_one, Pi.single_apply, μ]
    split_ifs <;> simp
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr hD) finrank_euclideanSpace w
    (fun _ _ hrs ↦ hd (by simpa only [Fin.le_def, Fin.val_cast] using Fin.rev_le_rev.mpr hrs)) hw
  simpa only [eigenvaluesInc_def, IsHermitian.eigenvalues₀, μ, Fin.rev_rev] using congrFun heq i.rev

/-- Negating a Hermitian matrix reverses and negates its ascending eigenvalue list. -/
theorem IsHermitian.eigenvaluesInc_neg {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (j : Fin (Fintype.card n)) : hA.neg.eigenvaluesInc j = -hA.eigenvaluesInc j.rev := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  set w := (hT.eigenvectorBasis finrank_euclideanSpace).reindex Fin.revPerm
  set μ : Fin (Fintype.card n) → ℝ := fun r ↦ -hA.eigenvalues₀ r.rev
  have hw : ∀ r, (-A).toEuclideanLin (w r) = (μ r : 𝕜) • w r := fun r ↦ by
    simp only [w, OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply,
      map_neg, LinearMap.neg_apply, hT.apply_eigenvectorBasis finrank_euclideanSpace r.rev,
      μ, IsHermitian.eigenvalues₀, neg_smul]
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr hA.neg) finrank_euclideanSpace w
    (fun _ _ hrs ↦ neg_le_neg (hA.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hrs))) hw
  simpa only [eigenvaluesInc_def, IsHermitian.eigenvalues₀, μ, Fin.rev_rev] using congrFun heq j.rev

/-- Every ascending eigenvalue of a positive semidefinite matrix is nonnegative. -/
theorem PosSemidef.eigenvaluesInc_nonneg {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    (i : Fin (Fintype.card n)) : 0 ≤ hA.isHermitian.eigenvaluesInc i := hA.eigenvalues₀_nonneg i.rev

end EigenvaluesInc

/-! ### Eigenvalue Interlacing Predicates, Cauchy Interlacing, and Poincare Separation -/

section Interlacing

variable {𝕜 l m n : Type*} [RCLike 𝕜] [Fintype l] [DecidableEq l]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private noncomputable def toEuclideanLinearIsometry {U : Matrix n m 𝕜} (hU : Uᴴ * U = 1) :
    EuclideanSpace 𝕜 m →ₗᵢ[𝕜] EuclideanSpace 𝕜 n :=
  LinearMap.isometryOfInner (toEuclideanLin U) fun x y ↦ by
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint]
    change ⟪x, (toEuclideanLin Uᴴ ∘ₗ toEuclideanLin U) y⟫_𝕜 = ⟪x, y⟫_𝕜
    rw [toEuclideanLin, toEuclideanLin, ← toLpLin_mul_same, hU, toLpLin_one, LinearMap.id_apply]

/-- Eigenvalue interlacing: `|m| ≤ |n|` and `λᵢ(A) ≤ λᵢ(B) ≤ λ_{i + (|n| - |m|)}(A)` for all
`i : Fin |m|`. -/
def Interlaces {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    (hB : B.IsHermitian) (hA : A.IsHermitian) : Prop :=
  ∃ hcard : Fintype.card m ≤ Fintype.card n, ∀ i : Fin (Fintype.card m),
    hA.eigenvaluesInc (Fin.castLE hcard i) ≤ hB.eigenvaluesInc i ∧
    hB.eigenvaluesInc i ≤ hA.eigenvaluesInc ⟨i.1 + (Fintype.card n - Fintype.card m), by omega⟩

/-- Tight eigenvalue interlacing (Haemers): `|m| ≤ |n|` and there exists a threshold `k ≤ |m|`
such that `λᵢ(B) = λᵢ(A)` for `i < k` and `λᵢ(B) = λ_{i + (|n| - |m|)}(A)` for `k ≤ i`. -/
def TightlyInterlaces {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    (hB : B.IsHermitian) (hA : A.IsHermitian) : Prop :=
  ∃ hcard : Fintype.card m ≤ Fintype.card n, ∃ k ≤ Fintype.card m,
    (∀ i : Fin (Fintype.card m), i.1 < k →
      hB.eigenvaluesInc i = hA.eigenvaluesInc (Fin.castLE hcard i)) ∧
    (∀ i : Fin (Fintype.card m), k ≤ i.1 →
      hB.eigenvaluesInc i =
        hA.eigenvaluesInc ⟨i.1 + (Fintype.card n - Fintype.card m), by omega⟩)

/-- Single-step (codimension-one) eigenvalue interlacing: `|m| + 1 = |n|` and
`λᵢ(A) ≤ λᵢ(B) ≤ λ_{i+1}(A)` for all `i : Fin |m|`. -/
def StepInterlaces {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    (hB : B.IsHermitian) (hA : A.IsHermitian) : Prop :=
  ∃ hcard : Fintype.card m + 1 = Fintype.card n, ∀ i : Fin (Fintype.card m),
    hA.eigenvaluesInc (Fin.cast hcard i.castSucc) ≤ hB.eigenvaluesInc i ∧
    hB.eigenvaluesInc i ≤ hA.eigenvaluesInc (Fin.cast hcard i.succ)

@[simp, grind =]
theorem interlaces_iff {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    (hB : B.IsHermitian) (hA : A.IsHermitian) :
    Interlaces hB hA ↔ ∃ hcard : Fintype.card m ≤ Fintype.card n, ∀ i : Fin (Fintype.card m),
      hA.eigenvaluesInc (Fin.castLE hcard i) ≤ hB.eigenvaluesInc i ∧
      hB.eigenvaluesInc i ≤ hA.eigenvaluesInc ⟨i.1 + (Fintype.card n - Fintype.card m), by omega⟩ :=
  Iff.rfl

theorem Interlaces.card_le {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    {hB : B.IsHermitian} {hA : A.IsHermitian} (h : Interlaces hB hA) :
    Fintype.card m ≤ Fintype.card n := h.1

theorem Interlaces.le_eigenvaluesInc {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    {hB : B.IsHermitian} {hA : A.IsHermitian} (h : Interlaces hB hA) (i : Fin (Fintype.card m)) :
    hA.eigenvaluesInc (Fin.castLE h.card_le i) ≤ hB.eigenvaluesInc i := (h.2 i).1

theorem Interlaces.eigenvaluesInc_le {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    {hB : B.IsHermitian} {hA : A.IsHermitian} (h : Interlaces hB hA) (i : Fin (Fintype.card m)) :
    hB.eigenvaluesInc i ≤
      hA.eigenvaluesInc ⟨i.1 + (Fintype.card n - Fintype.card m), by
        have := i.2; have := h.card_le; omega⟩ := (h.2 i).2

private lemma interlaces_of_eigenvalues₀ {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    {hB : B.IsHermitian} {hA : A.IsHermitian} (hcard : Fintype.card m ≤ Fintype.card n)
    (hlow : ∀ i : Fin (Fintype.card m), hA.eigenvalues₀ (Fin.cast (Nat.add_sub_of_le hcard)
      (i.addNat (Fintype.card n - Fintype.card m))) ≤ hB.eigenvalues₀ i)
    (hup : ∀ i : Fin (Fintype.card m), hB.eigenvalues₀ i ≤ hA.eigenvalues₀ (Fin.castLE hcard i)) :
    Interlaces hB hA := by
  refine ⟨hcard, fun i ↦ ⟨?_, ?_⟩⟩
  · rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvaluesInc_def]
    refine (le_of_eq (congrArg hA.eigenvalues₀ (Fin.ext ?_))).trans (hlow i.rev)
    simp only [Fin.val_rev, Fin.val_castLE, Fin.val_cast, Fin.val_addNat]; have := i.2; omega
  · rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvaluesInc_def]
    refine (hup i.rev).trans (le_of_eq (congrArg hA.eigenvalues₀ (Fin.ext ?_)))
    simp only [Fin.val_rev, Fin.val_castLE]; have := i.2; omega

/-- **Operator-isometry interlacing**: if a Hermitian matrix `B` is the compression of a Hermitian
matrix `A` along a linear isometry `ι`, then `B` interlaces `A`. -/
theorem Interlaces.of_isometry {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    (hB : B.IsHermitian) (hA : A.IsHermitian)
    (ι : EuclideanSpace 𝕜 m →ₗᵢ[𝕜] EuclideanSpace 𝕜 n)
    (hBA : ∀ x, ⟪B.toEuclideanLin x, x⟫_𝕜 = ⟪A.toEuclideanLin (ι x), ι x⟫_𝕜) :
    Interlaces hB hA := by
  have hcard : Fintype.card m ≤ Fintype.card n := by
    simpa only [finrank_euclideanSpace] using LinearMap.finrank_le_finrank_of_injective ι.injective
  exact interlaces_of_eigenvalues₀ hcard
    (LinearMap.IsSymmetric.eigenvalues_le_eigenvalues_of_isometry'
      (isSymmetric_toEuclideanLin_iff.mpr hA) (isSymmetric_toEuclideanLin_iff.mpr hB)
      finrank_euclideanSpace finrank_euclideanSpace ι hBA hcard)
    (LinearMap.IsSymmetric.eigenvalues_le_eigenvalues_of_isometry
      (isSymmetric_toEuclideanLin_iff.mpr hA) (isSymmetric_toEuclideanLin_iff.mpr hB)
      finrank_euclideanSpace finrank_euclideanSpace ι hBA hcard)

/-- **Cauchy interlacing theorem**: every principal submatrix `A.submatrix f f` of a Hermitian
matrix `A` interlaces `A`. -/
theorem Interlaces.submatrix {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : m ↪ n) :
    Interlaces (hA.submatrix f) hA :=
  interlaces_of_eigenvalues₀ (Fintype.card_le_of_embedding f)
    (hA.eigenvalues₀_le_eigenvalues₀_submatrix f) (hA.eigenvalues₀_submatrix_le f)

/-- **Poincare separation theorem**: for any isometric matrix `U : Matrix n m 𝕜` (`Uᴴ * U = 1`),
the compression `Uᴴ * A * U` interlaces the Hermitian matrix `A`. -/
theorem Interlaces.conjTranspose_mul_mul {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {U : Matrix n m 𝕜} (hU : Uᴴ * U = 1) :
    Interlaces (isHermitian_conjTranspose_mul_mul U hA) hA :=
  Interlaces.of_isometry (isHermitian_conjTranspose_mul_mul U hA) hA
    (toEuclideanLinearIsometry hU) fun x ↦ by
      change ⟪(Uᴴ * A * U).toEuclideanLin x, x⟫_𝕜 =
        ⟪A.toEuclideanLin (U.toEuclideanLin x), U.toEuclideanLin x⟫_𝕜
      rw [← inner_conj_symm, ← inner_toEuclideanLin_toEuclideanLin, inner_conj_symm]

/-- Reindexing a Hermitian matrix by an index equivalence preserves its ascending eigenvalues. -/
theorem IsHermitian.eigenvaluesInc_reindex {A : Matrix n n 𝕜} (hA : A.IsHermitian) (e : n ≃ m)
    (i : Fin (Fintype.card m)) :
    (hA.reindex e).eigenvaluesInc i =
      hA.eigenvaluesInc (Fin.cast (Fintype.card_congr e).symm i) := by
  have hsub := Interlaces.submatrix hA e.symm.toEmbedding
  have hcard : Fintype.card m = Fintype.card n := (Fintype.card_congr e).symm
  rw [IsHermitian.eigenvaluesInc_congr (by rw [Matrix.reindex_apply]; rfl)
    (hA.reindex e) (hA.submatrix e.symm.toEmbedding)]
  exact le_antisymm
    ((hsub.eigenvaluesInc_le i).trans (le_of_eq (congrArg hA.eigenvaluesInc
      (Fin.ext (by simp only [Fin.val_cast]; omega)))))
    ((le_of_eq (congrArg hA.eigenvaluesInc (Fin.ext rfl))).trans (hsub.le_eigenvaluesInc i))

/-- Unitary congruence `Uᴴ * A * U` (for any square `U` with `Uᴴ * U = 1`) preserves the ascending
eigenvalues of a Hermitian matrix `A`. -/
theorem IsHermitian.eigenvaluesInc_conjTranspose_mul_mul_of_unitary {A U : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hU : Uᴴ * U = 1) (i : Fin (Fintype.card n)) :
    (isHermitian_conjTranspose_mul_mul U hA).eigenvaluesInc i = hA.eigenvaluesInc i := by
  have hinter := Interlaces.conjTranspose_mul_mul hA hU
  exact le_antisymm
    ((hinter.eigenvaluesInc_le i).trans (le_of_eq (congrArg hA.eigenvaluesInc (Fin.ext (by simp)))))
    ((le_of_eq (congrArg hA.eigenvaluesInc (Fin.ext rfl))).trans (hinter.le_eigenvaluesInc i))

/-- Every Hermitian matrix interlaces itself. -/
theorem Interlaces.refl {A : Matrix n n 𝕜} (hA : A.IsHermitian) : Interlaces hA hA :=
  ⟨le_rfl, fun i ↦ ⟨le_rfl, le_of_eq (congrArg hA.eigenvaluesInc (Fin.ext (by simp)))⟩⟩

/-- Transitivity of eigenvalue interlacing. -/
theorem Interlaces.trans {C : Matrix l l 𝕜} {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    {hC : C.IsHermitian} {hB : B.IsHermitian} {hA : A.IsHermitian}
    (hCB : Interlaces hC hB) (hBA : Interlaces hB hA) : Interlaces hC hA := by
  refine ⟨hCB.card_le.trans hBA.card_le, fun i ↦
    ⟨(hBA.le_eigenvaluesInc _).trans (hCB.le_eigenvaluesInc i), ?_⟩⟩
  set j : Fin (Fintype.card m) :=
    ⟨i.1 + (Fintype.card m - Fintype.card l), by have := i.2; have := hCB.card_le; omega⟩
  exact (hCB.eigenvaluesInc_le i).trans ((hBA.eigenvaluesInc_le j).trans (le_of_eq
    (congrArg hA.eigenvaluesInc (Fin.ext (by
      have := hCB.card_le; have := hBA.card_le; simp only [j]; omega)))))

/-- Transitivity along a finite reduction chain of Hermitian matrices: if each successor interlaces
its predecessor, then the last matrix interlaces the first. -/
theorem interlaces_of_chain {k : ℕ} {α : Fin (k + 1) → Type*}
    [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    {M : ∀ j, Matrix (α j) (α j) 𝕜} (hM : ∀ j, (M j).IsHermitian)
    (hstep : ∀ j : Fin k, Interlaces (hM j.succ) (hM j.castSucc)) :
    Interlaces (hM (Fin.last k)) (hM 0) := by
  induction k with
  | zero => exact Interlaces.refl (hM 0)
  | succ k ih =>
    exact (hstep (Fin.last k)).trans (ih (fun j ↦ hM j.castSucc) (fun j ↦ hstep j.castSucc))

/-- Reindexing both matrices preserves eigenvalue interlacing. -/
theorem Interlaces.reindex {m' n' : Type*} [Fintype m'] [DecidableEq m']
    [Fintype n'] [DecidableEq n'] {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    {hB : B.IsHermitian} {hA : A.IsHermitian} (h : Interlaces hB hA)
    (eB : m ≃ m') (eA : n ≃ n') : Interlaces (hB.reindex eB) (hA.reindex eA) := by
  have hcm : Fintype.card m' = Fintype.card m := (Fintype.card_congr eB).symm
  have hcn : Fintype.card n' = Fintype.card n := (Fintype.card_congr eA).symm
  refine ⟨by have := h.card_le; omega, fun i ↦ ⟨?_, ?_⟩⟩
  · rw [hA.eigenvaluesInc_reindex eA, hB.eigenvaluesInc_reindex eB]
    exact (le_of_eq (congrArg hA.eigenvaluesInc (Fin.ext rfl))).trans
      (h.le_eigenvaluesInc (Fin.cast hcm i))
  · rw [hB.eigenvaluesInc_reindex eB, hA.eigenvaluesInc_reindex eA]
    exact (h.eigenvaluesInc_le (Fin.cast hcm i)).trans
      (le_of_eq (congrArg hA.eigenvaluesInc (Fin.ext (by simp only [Fin.val_cast]; omega))))

@[simp, grind =]
theorem tightlyInterlaces_iff {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    (hB : B.IsHermitian) (hA : A.IsHermitian) :
    TightlyInterlaces hB hA ↔ ∃ hcard : Fintype.card m ≤ Fintype.card n, ∃ k ≤ Fintype.card m,
      (∀ i : Fin (Fintype.card m), i.1 < k →
        hB.eigenvaluesInc i = hA.eigenvaluesInc (Fin.castLE hcard i)) ∧
      (∀ i : Fin (Fintype.card m), k ≤ i.1 →
        hB.eigenvaluesInc i =
          hA.eigenvaluesInc ⟨i.1 + (Fintype.card n - Fintype.card m), by omega⟩) :=
  Iff.rfl

theorem TightlyInterlaces.card_le {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    {hB : B.IsHermitian} {hA : A.IsHermitian} (h : TightlyInterlaces hB hA) :
    Fintype.card m ≤ Fintype.card n := h.1

/-- Tight eigenvalue interlacing implies eigenvalue interlacing. -/
theorem TightlyInterlaces.interlaces {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    {hB : B.IsHermitian} {hA : A.IsHermitian} (h : TightlyInterlaces hB hA) :
    Interlaces hB hA := by
  rcases h with ⟨hcard, k, _, hbot, htop⟩
  refine ⟨hcard, fun i ↦ ?_⟩
  have hmono : hA.eigenvaluesInc (Fin.castLE hcard i) ≤
      hA.eigenvaluesInc ⟨i.1 + (Fintype.card n - Fintype.card m), by
        have := i.2; omega⟩ :=
    hA.eigenvaluesInc_mono (by simp only [Fin.le_def, Fin.val_castLE]; omega)
  rcases lt_or_ge i.1 k with hik | hki
  · have hlow := hbot i hik
    exact ⟨hlow.symm.le, hlow.symm ▸ hmono⟩
  · have hhigh := htop i hki
    exact ⟨hhigh.symm ▸ hmono, hhigh.le⟩

/-- Every Hermitian matrix tightly interlaces itself. -/
theorem TightlyInterlaces.refl {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    TightlyInterlaces hA hA :=
  ⟨le_rfl, Fintype.card n, le_rfl, fun _ _ ↦ rfl, fun i hi ↦ absurd i.2 (not_lt.mpr hi)⟩

@[simp, grind =]
theorem stepInterlaces_iff {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    (hB : B.IsHermitian) (hA : A.IsHermitian) :
    StepInterlaces hB hA ↔ ∃ hcard : Fintype.card m + 1 = Fintype.card n,
      ∀ i : Fin (Fintype.card m),
        hA.eigenvaluesInc (Fin.cast hcard i.castSucc) ≤ hB.eigenvaluesInc i ∧
        hB.eigenvaluesInc i ≤ hA.eigenvaluesInc (Fin.cast hcard i.succ) := Iff.rfl

theorem StepInterlaces.card_succ_eq {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    {hB : B.IsHermitian} {hA : A.IsHermitian} (h : StepInterlaces hB hA) :
    Fintype.card m + 1 = Fintype.card n := h.1

/-- Single-step interlacing implies general eigenvalue interlacing. -/
theorem StepInterlaces.interlaces {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    {hB : B.IsHermitian} {hA : A.IsHermitian} (h : StepInterlaces hB hA) :
    Interlaces hB hA :=
  ⟨by have := h.card_succ_eq; omega, fun i ↦ ⟨(h.2 i).1, (h.2 i).2.trans (le_of_eq
    (congrArg hA.eigenvaluesInc
      (Fin.ext (by have := h.card_succ_eq; simp only [Fin.val_cast, Fin.val_succ]; omega))))⟩⟩

/-- Single-step interlacing is equivalent to codimension-one cardinality together with general
interlacing. -/
theorem stepInterlaces_iff_card_succ_eq_and_interlaces {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    (hB : B.IsHermitian) (hA : A.IsHermitian) :
    StepInterlaces hB hA ↔ Fintype.card m + 1 = Fintype.card n ∧ Interlaces hB hA :=
  ⟨fun h ↦ ⟨h.card_succ_eq, h.interlaces⟩, fun ⟨hcard, hinter⟩ ↦ ⟨hcard, fun i ↦
    ⟨hinter.le_eigenvaluesInc i, (hinter.eigenvaluesInc_le i).trans (le_of_eq
      (congrArg hA.eigenvaluesInc (Fin.ext (by simp only [Fin.val_cast, Fin.val_succ]; omega))))⟩⟩⟩

end Interlacing

/-! ### Real Matrix Rayleigh Quotient -/

section RayleighQuotient

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The Rayleigh quotient `(x ⬝ᵥ (A *ᵥ x)) / (x ⬝ᵥ x)` of a real square matrix `A` at `x : n → ℝ`.
By totalized real division, `rayleighQuotient A 0 = 0`. -/
noncomputable def rayleighQuotient (A : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  (dotProduct x (A *ᵥ x)) / (dotProduct x x)

theorem rayleighQuotient_def (A : Matrix n n ℝ) (x : n → ℝ) :
    rayleighQuotient A x = (x ⬝ᵥ A *ᵥ x) / (x ⬝ᵥ x) := rfl

@[simp, grind =]
theorem rayleighQuotient_zero (A : Matrix n n ℝ) : rayleighQuotient A 0 = 0 := by
  simp [rayleighQuotient_def]

/-- The real Rayleigh quotient is invariant under nonzero scalar multiplication. -/
theorem rayleighQuotient_smul (A : Matrix n n ℝ) {c : ℝ} (hc : c ≠ 0) (x : n → ℝ) :
    rayleighQuotient A (c • x) = rayleighQuotient A x := by
  rw [rayleighQuotient_def, rayleighQuotient_def, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← mul_assoc]
  exact mul_div_mul_left _ _ (mul_ne_zero hc hc)

@[simp, grind =]
theorem rayleighQuotient_neg_matrix (A : Matrix n n ℝ) (x : n → ℝ) :
    rayleighQuotient (-A) x = -rayleighQuotient A x := by
  simp only [rayleighQuotient_def, neg_mulVec, dotProduct_neg, neg_div]

private lemma dotProduct_self_pos_of_ne_zero {x : n → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)) fun h ↦
    hx (funext fun i ↦ mul_self_eq_zero.mp ?_)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (x j)).mp h.symm i
    (Finset.mem_univ i)

/-- Bridge from `Matrix.rayleighQuotient` to the inner product and squared norm on
`EuclideanSpace ℝ n`. -/
theorem rayleighQuotient_eq_re_inner_div_sq_norm [DecidableEq n] (A : Matrix n n ℝ)
    (x : EuclideanSpace ℝ n) :
    rayleighQuotient A x.ofLp = RCLike.re ⟪A.toEuclideanLin x, x⟫_ℝ / ‖x‖ ^ 2 := by
  have hnum : x.ofLp ⬝ᵥ A *ᵥ x.ofLp = RCLike.re ⟪A.toEuclideanLin x, x⟫_ℝ := by
    simp only [RCLike.re_to_real, PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply,
      conj_trivial, dotProduct]
  have hden : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self]
  rw [rayleighQuotient_def, hnum, hden]

/-- On unit vectors in `EuclideanSpace ℝ n`, `Matrix.rayleighQuotient` agrees with
`⟪A.toEuclideanLin x, x⟫_ℝ`. -/
theorem rayleighQuotient_eq_inner_of_norm_eq_one [DecidableEq n] (A : Matrix n n ℝ)
    {x : EuclideanSpace ℝ n} (hx : ‖x‖ = 1) :
    rayleighQuotient A x.ofLp = ⟪A.toEuclideanLin x, x⟫_ℝ := by
  rw [rayleighQuotient_eq_re_inner_div_sq_norm, hx, one_pow, div_one, RCLike.re_to_real]

theorem rayleighQuotient_le_iff {A : Matrix n n ℝ} {x : n → ℝ} (hx : x ≠ 0) {c : ℝ} :
    rayleighQuotient A x ≤ c ↔ x ⬝ᵥ A *ᵥ x ≤ c * (x ⬝ᵥ x) := by
  rw [rayleighQuotient_def, div_le_iff₀ (dotProduct_self_pos_of_ne_zero hx)]

theorem le_rayleighQuotient_iff {A : Matrix n n ℝ} {x : n → ℝ} (hx : x ≠ 0) {c : ℝ} :
    c ≤ rayleighQuotient A x ↔ c * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x := by
  rw [rayleighQuotient_def, le_div_iff₀ (dotProduct_self_pos_of_ne_zero hx)]

/-- If `x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ (c • x)` for a nonzero vector `x`, then `rayleighQuotient A x ≤ c`. -/
theorem rayleighQuotient_le_of_le_smul {A : Matrix n n ℝ} {x : n → ℝ} (hx : x ≠ 0) {c : ℝ}
    (h : x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ (c • x)) : rayleighQuotient A x ≤ c := by
  rw [rayleighQuotient_le_iff hx]; simpa only [dotProduct_smul, smul_eq_mul] using h

/-- Pulling a real matrix back by an isometric matrix `U` (`Uᵀ * U = 1`) pulls back its Rayleigh
quotient. -/
theorem rayleighQuotient_conjTranspose_mul_mul [DecidableEq m] (A : Matrix n n ℝ)
    {U : Matrix n m ℝ} (hU : Uᵀ * U = 1) (x : m → ℝ) :
    rayleighQuotient (Uᵀ * A * U) x = rayleighQuotient A (U *ᵥ x) := by
  have hnum : x ⬝ᵥ (Uᵀ * A * U) *ᵥ x = (U *ᵥ x) ⬝ᵥ A *ᵥ (U *ᵥ x) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hden : x ⬝ᵥ x = (U *ᵥ x) ⬝ᵥ (U *ᵥ x) := by
    calc x ⬝ᵥ x = x ⬝ᵥ (Uᵀ * U) *ᵥ x := by rw [hU, one_mulVec]
      _ = (U *ᵥ x) ⬝ᵥ (U *ᵥ x) := by rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [rayleighQuotient_def, rayleighQuotient_def, hnum, hden]

/-- Every Rayleigh quotient of a real symmetric matrix at a nonzero vector is at least its smallest
eigenvalue. -/
theorem IsHermitian.eigenvaluesInc_zero_le_rayleighQuotient [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {x : n → ℝ} (hx : x ≠ 0) :
    hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩ ≤ rayleighQuotient A x := by
  set xe : EuclideanSpace ℝ n := WithLp.toLp 2 x
  have hnorm : ‖xe‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦
    hx (by simpa only [xe, WithLp.toLp_eq_zero] using h)
  set u : EuclideanSpace ℝ n := ‖xe‖⁻¹ • xe
  have hu : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm]
  have hray : rayleighQuotient A x = ⟪A.toEuclideanLin u, u⟫_ℝ := by
    rw [← rayleighQuotient_eq_inner_of_norm_eq_one A hu]
    exact (rayleighQuotient_smul A (inv_ne_zero hnorm) x).symm
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  have hsum : ∑ i : Fin (Fintype.card n), ‖b.repr u i‖ ^ 2 = 1 := by
    have hsq := b.sum_sq_norm_inner_right u; simp_rw [← b.repr_apply_apply] at hsq
    rw [hsq, hu, one_pow]
  rw [hray, ← RCLike.re_to_real (x := ⟪A.toEuclideanLin u, u⟫_ℝ),
    hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace u, eigenvaluesInc_def]
  set lam := hA.eigenvalues₀ (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card n)).rev
  calc lam = ∑ i : Fin (Fintype.card n), lam * ‖b.repr u i‖ ^ 2 := by
        rw [← Finset.mul_sum, hsum, mul_one]
    _ ≤ ∑ i : Fin (Fintype.card n), hA.eigenvalues₀ i * ‖b.repr u i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (hA.eigenvalues₀_antitone (by rw [Fin.le_def, Fin.val_rev]; have := i.2; dsimp; omega))
          (sq_nonneg _)

/-- Every Rayleigh quotient of a real symmetric matrix at a nonzero vector is at most its largest
eigenvalue. -/
theorem IsHermitian.rayleighQuotient_le_eigenvaluesInc_last [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {x : n → ℝ} (hx : x ≠ 0) :
    rayleighQuotient A x ≤
      hA.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  have hneg := hA.neg.eigenvaluesInc_zero_le_rayleighQuotient hx
  rw [rayleighQuotient_neg_matrix, hA.eigenvaluesInc_neg, show
    (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card n)).rev =
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ from Fin.ext (by simp)] at hneg
  linarith

/-- The Rayleigh quotient of a real symmetric matrix is bounded below on nonzero vectors of any
subspace. -/
theorem IsHermitian.bddBelow_rayleighQuotient {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (B : Submodule ℝ (n → ℝ)) :
    BddBelow {r : ℝ | ∃ x ∈ B, x ≠ 0 ∧ rayleighQuotient A x = r} := by
  classical
  by_cases hne : Nonempty n
  · exact ⟨hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩,
      fun _ ⟨x, _, hx, hr⟩ ↦ hr ▸ hA.eigenvaluesInc_zero_le_rayleighQuotient hx⟩
  · exact ⟨0, fun _ ⟨x, _, hx, _⟩ ↦ by
      rw [not_nonempty_iff] at hne; exact (hx (Subsingleton.elim x 0)).elim⟩

/-- The Rayleigh quotient of a real symmetric matrix is bounded above on nonzero vectors of any
subspace. -/
theorem IsHermitian.bddAbove_rayleighQuotient {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (B : Submodule ℝ (n → ℝ)) :
    BddAbove {r : ℝ | ∃ x ∈ B, x ≠ 0 ∧ rayleighQuotient A x = r} := by
  obtain ⟨m, hm⟩ := hA.neg.bddBelow_rayleighQuotient B
  exact ⟨-m, fun _ ⟨x, hxB, hx0, hr⟩ ↦ by
    have := hm ⟨x, hxB, hx0, rayleighQuotient_neg_matrix A x⟩; linarith⟩

end RayleighQuotient

/-! ### Ascending Courant-Fischer and Subspace Min-Max / Max-Min Functionals -/

section MinMaxFunctionals

variable {m n : Type*}

/-- Supremum of `f : (n → ℝ) → ℝ` over nonzero vectors in a subspace `F`. -/
noncomputable def subspaceSupNonZero (f : (n → ℝ) → ℝ) (F : Submodule ℝ (n → ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ F, x ≠ 0 ∧ f x = r}

/-- Infimum of `f : (n → ℝ) → ℝ` over nonzero vectors in a subspace `F`. -/
noncomputable def subspaceInfNonZero (f : (n → ℝ) → ℝ) (F : Submodule ℝ (n → ℝ)) : ℝ :=
  sInf {r : ℝ | ∃ x ∈ F, x ≠ 0 ∧ f x = r}

/-- Global Courant-Fischer min-max functional over `k`-dimensional subspaces of `n → ℝ`. -/
noncomputable def minMaxFunctional (f : (n → ℝ) → ℝ) (k : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ F : Submodule ℝ (n → ℝ), Module.finrank ℝ F = k ∧ subspaceSupNonZero f F = r}

/-- Global Courant-Fischer max-min functional over `k`-dimensional subspaces of `n → ℝ`. -/
noncomputable def maxMinFunctional (f : (n → ℝ) → ℝ) (k : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ F : Submodule ℝ (n → ℝ), Module.finrank ℝ F = k ∧ subspaceInfNonZero f F = r}

/-- Subspace-restricted min-max functional over `k`-dimensional subspaces `F ≤ B`. -/
noncomputable def minMaxSubspaceFunctional (f : (n → ℝ) → ℝ) (B : Submodule ℝ (n → ℝ))
    (k : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ F : Submodule ℝ (n → ℝ),
    F ≤ B ∧ Module.finrank ℝ F = k ∧ subspaceSupNonZero f F = r}

/-- Subspace-restricted max-min functional over `k`-dimensional subspaces `F ≤ B`. -/
noncomputable def maxMinSubspaceFunctional (f : (n → ℝ) → ℝ) (B : Submodule ℝ (n → ℝ))
    (k : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ F : Submodule ℝ (n → ℝ),
    F ≤ B ∧ Module.finrank ℝ F = k ∧ subspaceInfNonZero f F = r}

theorem subspaceSupNonZero_def (f : (n → ℝ) → ℝ) (F : Submodule ℝ (n → ℝ)) :
    subspaceSupNonZero f F = sSup {r : ℝ | ∃ x ∈ F, x ≠ 0 ∧ f x = r} := rfl

theorem subspaceInfNonZero_def (f : (n → ℝ) → ℝ) (F : Submodule ℝ (n → ℝ)) :
    subspaceInfNonZero f F = sInf {r : ℝ | ∃ x ∈ F, x ≠ 0 ∧ f x = r} := rfl

theorem minMaxFunctional_def (f : (n → ℝ) → ℝ) (k : ℕ) :
    minMaxFunctional f k = sInf {r : ℝ | ∃ F : Submodule ℝ (n → ℝ),
      Module.finrank ℝ F = k ∧ subspaceSupNonZero f F = r} := rfl

theorem maxMinFunctional_def (f : (n → ℝ) → ℝ) (k : ℕ) :
    maxMinFunctional f k = sSup {r : ℝ | ∃ F : Submodule ℝ (n → ℝ),
      Module.finrank ℝ F = k ∧ subspaceInfNonZero f F = r} := rfl

theorem minMaxSubspaceFunctional_def (f : (n → ℝ) → ℝ) (B : Submodule ℝ (n → ℝ)) (k : ℕ) :
    minMaxSubspaceFunctional f B k = sInf {r : ℝ | ∃ F : Submodule ℝ (n → ℝ),
      F ≤ B ∧ Module.finrank ℝ F = k ∧ subspaceSupNonZero f F = r} := rfl

theorem maxMinSubspaceFunctional_def (f : (n → ℝ) → ℝ) (B : Submodule ℝ (n → ℝ)) (k : ℕ) :
    maxMinSubspaceFunctional f B k = sSup {r : ℝ | ∃ F : Submodule ℝ (n → ℝ),
      F ≤ B ∧ Module.finrank ℝ F = k ∧ subspaceInfNonZero f F = r} := rfl

@[simp, grind =]
theorem minMaxSubspaceFunctional_top (f : (n → ℝ) → ℝ) (k : ℕ) :
    minMaxSubspaceFunctional f ⊤ k = minMaxFunctional f k := by
  simp only [minMaxSubspaceFunctional_def, minMaxFunctional_def, le_top, true_and]

@[simp, grind =]
theorem maxMinSubspaceFunctional_top (f : (n → ℝ) → ℝ) (k : ℕ) :
    maxMinSubspaceFunctional f ⊤ k = maxMinFunctional f k := by
  simp only [maxMinSubspaceFunctional_def, maxMinFunctional_def, le_top, true_and]

private lemma sInf_neg_image (s : Set ℝ) : sInf ((fun r ↦ -r) '' s) = -sSup s := by
  rw [Real.sInf_def]; congr 1; congr 1; ext r; simp only [Set.mem_neg, Set.mem_image]
  exact ⟨fun ⟨a, ha, h⟩ ↦ (neg_inj.mp h) ▸ ha, fun hr ↦ ⟨r, hr, rfl⟩⟩

private lemma sSup_neg_image (s : Set ℝ) : sSup ((fun r ↦ -r) '' s) = -sInf s := by
  have h := sInf_neg_image ((fun r ↦ -r) '' s)
  have hinv : (fun r : ℝ ↦ -r) '' ((fun r : ℝ ↦ -r) '' s) = s := by
    ext r; simp only [Set.mem_image, exists_exists_and_eq_and, neg_neg, exists_eq_right]
  rw [hinv] at h; linarith

/-- Negation duality between `subspaceInfNonZero` and `subspaceSupNonZero`. -/
theorem subspaceInfNonZero_neg (f : (n → ℝ) → ℝ) (F : Submodule ℝ (n → ℝ)) :
    subspaceInfNonZero (fun x ↦ -f x) F = -subspaceSupNonZero f F := by
  rw [subspaceInfNonZero_def, subspaceSupNonZero_def, ← sInf_neg_image]
  congr 1; ext r; simp only [Set.mem_ofPred_eq, Set.mem_image]
  exact ⟨fun ⟨x, hxF, hx0, hr⟩ ↦ ⟨f x, ⟨x, hxF, hx0, rfl⟩, hr⟩,
    fun ⟨_, ⟨x, hxF, hx0, rfl⟩, hr⟩ ↦ ⟨x, hxF, hx0, hr⟩⟩

/-- Negation duality between `maxMinSubspaceFunctional` and `minMaxSubspaceFunctional`. -/
theorem maxMinSubspaceFunctional_neg (f : (n → ℝ) → ℝ) (B : Submodule ℝ (n → ℝ)) (k : ℕ) :
    maxMinSubspaceFunctional (fun x ↦ -f x) B k = -minMaxSubspaceFunctional f B k := by
  rw [maxMinSubspaceFunctional_def, minMaxSubspaceFunctional_def, ← sSup_neg_image]
  congr 1; ext r; simp only [Set.mem_ofPred_eq, Set.mem_image, subspaceInfNonZero_neg]
  exact ⟨fun ⟨F, hFB, hFk, hr⟩ ↦ ⟨subspaceSupNonZero f F, ⟨F, hFB, hFk, rfl⟩, hr⟩,
    fun ⟨_, ⟨F, hFB, hFk, rfl⟩, hr⟩ ↦ ⟨F, hFB, hFk, hr⟩⟩

/-- Negation duality between `minMaxSubspaceFunctional` and `maxMinSubspaceFunctional`. -/
theorem minMaxSubspaceFunctional_neg (f : (n → ℝ) → ℝ) (B : Submodule ℝ (n → ℝ)) (k : ℕ) :
    minMaxSubspaceFunctional (fun x ↦ -f x) B k = -maxMinSubspaceFunctional f B k := by
  have h := maxMinSubspaceFunctional_neg (fun x ↦ -f x) B k; simp only [neg_neg] at h; linarith

/-- Negation duality between `maxMinFunctional` and `minMaxFunctional`. -/
theorem maxMinFunctional_neg (f : (n → ℝ) → ℝ) (k : ℕ) :
    maxMinFunctional (fun x ↦ -f x) k = -minMaxFunctional f k := by
  simpa only [maxMinSubspaceFunctional_top, minMaxSubspaceFunctional_top] using
    maxMinSubspaceFunctional_neg f ⊤ k

private lemma exists_mem_ne_zero_of_one_le_finrank {F : Submodule ℝ (n → ℝ)}
    (hk : 1 ≤ Module.finrank ℝ F) : ∃ x ∈ F, x ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot fun h ↦ by rw [h, finrank_bot] at hk; omega

private lemma exists_submodule_le_finrank_eq (B : Submodule ℝ (n → ℝ)) {k : ℕ}
    (hk : k ≤ Module.finrank ℝ B) :
    ∃ F : Submodule ℝ (n → ℝ), F ≤ B ∧ Module.finrank ℝ F = k := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hk
  have hv' := hv.map' B.subtype (Submodule.ker_subtype _)
  exact ⟨Submodule.span ℝ (Set.range (B.subtype ∘ v)),
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (v j).2),
    by rw [finrank_span_eq_card hv', Fintype.card_fin]⟩

/-- **Ascending Courant-Fischer max-min theorem**: for a real symmetric matrix `A`, the `j`-th
ascending eigenvalue equals the max-min of its Rayleigh quotient over subspaces of dimension
`|n| - j`. -/
theorem IsHermitian.eigenvaluesInc_eq_maxMinFunctional [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (j : Fin (Fintype.card n)) :
    hA.eigenvaluesInc j = maxMinFunctional (rayleighQuotient A) (Fintype.card n - j.1) := by
  set e : EuclideanSpace ℝ n ≃ₗ[ℝ] (n → ℝ) := WithLp.linearEquiv 2 ℝ (n → ℝ)
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  have hdim : (j.rev : ℕ) + 1 = Fintype.card n - j.1 := by
    simp only [Fin.val_rev]; have := j.2; omega
  have hupper : ∀ F : Submodule ℝ (n → ℝ), Module.finrank ℝ F = Fintype.card n - j.1 →
      subspaceInfNonZero (rayleighQuotient A) F ≤ hA.eigenvaluesInc j := fun F hF ↦ by
    obtain ⟨u, huV, hu1, hule⟩ := hT.exists_unit_vector_re_inner_le_eigenvalue
      finrank_euclideanSpace j.rev (F.map e.symm.toLinearMap)
      (by rw [LinearEquiv.finrank_map_eq, hF, hdim])
    obtain ⟨x, hxF, hxu⟩ := Submodule.mem_map.mp huV
    have hxu' : x = u.ofLp := (e.apply_symm_apply x).symm.trans (congrArg e hxu)
    have hx0 : x ≠ 0 := fun h0 ↦ by
      have hu0 : u = 0 :=
        WithLp.ofLp_injective 2 (by simpa only [← hxu', WithLp.ofLp_zero] using h0)
      rw [hu0, norm_zero] at hu1; norm_num at hu1
    calc subspaceInfNonZero (rayleighQuotient A) F
        ≤ rayleighQuotient A x := csInf_le (hA.bddBelow_rayleighQuotient F) ⟨x, hxF, hx0, rfl⟩
      _ = ⟪A.toEuclideanLin u, u⟫_ℝ := by
          rw [hxu', rayleighQuotient_eq_inner_of_norm_eq_one A hu1]
      _ ≤ hA.eigenvaluesInc j := by
          simpa only [RCLike.re_to_real, eigenvaluesInc_def, IsHermitian.eigenvalues₀] using hule
  obtain ⟨V₀, hV₀dim, hV₀low⟩ :=
    hT.exists_submodule_forall_unit_eigenvalue_le_re_inner finrank_euclideanSpace j.rev
  set F₀ : Submodule ℝ (n → ℝ) := V₀.map e.toLinearMap
  have hF₀dim : Module.finrank ℝ F₀ = Fintype.card n - j.1 := by
    rw [LinearEquiv.finrank_map_eq, hV₀dim, hdim]
  obtain ⟨x₀, hx₀F, hx₀0⟩ :=
    exists_mem_ne_zero_of_one_le_finrank (by rw [hF₀dim]; have := j.2; omega)
  have hlow : hA.eigenvaluesInc j ≤ subspaceInfNonZero (rayleighQuotient A) F₀ := by
    refine le_csInf ⟨_, x₀, hx₀F, hx₀0, rfl⟩ fun _ ⟨x, hxF₀, hx0, hr⟩ ↦ ?_
    obtain ⟨v, hvV₀, rfl⟩ := Submodule.mem_map.mp hxF₀
    have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ hx0 (by simp [h])
    set u : EuclideanSpace ℝ n := ‖v‖⁻¹ • v
    have hu1 : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn]
    rw [← hr]; change hA.eigenvaluesInc j ≤ rayleighQuotient A v.ofLp
    rw [← rayleighQuotient_smul A (inv_ne_zero hvn) v.ofLp,
      show ‖v‖⁻¹ • v.ofLp = u.ofLp from rfl, rayleighQuotient_eq_inner_of_norm_eq_one A hu1]
    simpa only [RCLike.re_to_real, eigenvaluesInc_def, IsHermitian.eigenvalues₀] using
      hV₀low u (V₀.smul_mem _ hvV₀) hu1
  have hbddA : BddAbove {r : ℝ | ∃ F : Submodule ℝ (n → ℝ),
      Module.finrank ℝ F = Fintype.card n - j.1 ∧ subspaceInfNonZero (rayleighQuotient A) F = r} :=
    ⟨hA.eigenvaluesInc j, fun _ ⟨F, hF, hr⟩ ↦ hr ▸ hupper F hF⟩
  exact le_antisymm (hlow.trans (le_csSup hbddA ⟨F₀, hF₀dim, rfl⟩))
    (csSup_le ⟨_, F₀, hF₀dim, rfl⟩ fun _ ⟨F, hF, hr⟩ ↦ hr ▸ hupper F hF)

/-- **Ascending Courant-Fischer min-max theorem**: for a real symmetric matrix `A`, the `j`-th
ascending eigenvalue equals the min-max of its Rayleigh quotient over subspaces of dimension
`j + 1`. -/
theorem IsHermitian.eigenvaluesInc_eq_minMaxFunctional [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (j : Fin (Fintype.card n)) :
    hA.eigenvaluesInc j = minMaxFunctional (rayleighQuotient A) (j.1 + 1) := by
  have hneg := hA.neg.eigenvaluesInc_eq_maxMinFunctional j.rev
  have hdim : Fintype.card n - j.rev.1 = j.1 + 1 := by simp only [Fin.val_rev]; have := j.2; omega
  rw [hA.eigenvaluesInc_neg, Fin.rev_rev, hdim,
    show rayleighQuotient (-A) = fun x ↦ -rayleighQuotient A x from
      funext (rayleighQuotient_neg_matrix A), maxMinFunctional_neg] at hneg
  linarith

/-- Restricting the min-max functional to a subspace `B` can only increase it. -/
theorem minMaxFunctional_le_minMaxSubspaceFunctional {f : (n → ℝ) → ℝ}
    (B : Submodule ℝ (n → ℝ)) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Module.finrank ℝ B)
    (hlo : BddBelow {r : ℝ | ∃ x : n → ℝ, x ≠ 0 ∧ f x = r}) :
    minMaxFunctional f k ≤ minMaxSubspaceFunctional f B k := by
  obtain ⟨m, hm⟩ := hlo; obtain ⟨F₁, hFB₁, hFk₁⟩ := exists_submodule_le_finrank_eq B hk
  have hbdd : BddBelow {r : ℝ | ∃ F : Submodule ℝ (n → ℝ),
      Module.finrank ℝ F = k ∧ subspaceSupNonZero f F = r} := by
    refine ⟨min m 0, fun _ ⟨F, hFk, hr⟩ ↦ hr ▸ ?_⟩
    by_cases hb : BddAbove {r : ℝ | ∃ x ∈ F, x ≠ 0 ∧ f x = r}
    · obtain ⟨x, hxF, hx0⟩ := exists_mem_ne_zero_of_one_le_finrank (hFk ▸ hk1)
      exact (min_le_left m 0).trans ((hm ⟨x, hx0, rfl⟩).trans (le_csSup hb ⟨x, hxF, hx0, rfl⟩))
    · rw [subspaceSupNonZero_def, Real.sSup_of_not_bddAbove hb]; exact min_le_right m 0
  exact csInf_le_csInf hbdd ⟨_, F₁, hFB₁, hFk₁, rfl⟩ fun _ ⟨F, _, hFk, hr⟩ ↦ ⟨F, hFk, hr⟩

/-- Restricting the max-min functional to a subspace `B` can only decrease it. -/
theorem maxMinSubspaceFunctional_le_maxMinFunctional {f : (n → ℝ) → ℝ}
    (B : Submodule ℝ (n → ℝ)) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Module.finrank ℝ B)
    (hhi : BddAbove {r : ℝ | ∃ x : n → ℝ, x ≠ 0 ∧ f x = r}) :
    maxMinSubspaceFunctional f B k ≤ maxMinFunctional f k := by
  obtain ⟨M, hM⟩ := hhi
  have h := minMaxFunctional_le_minMaxSubspaceFunctional B hk1 hk
    ⟨-M, fun _ ⟨x, hx0, hr⟩ ↦ hr ▸ neg_le_neg (hM ⟨x, hx0, rfl⟩)⟩
  rw [← minMaxSubspaceFunctional_top, minMaxSubspaceFunctional_neg, minMaxSubspaceFunctional_neg,
    maxMinSubspaceFunctional_top] at h
  linarith

/-- Pointwise monotonicity of `minMaxSubspaceFunctional` on nonzero vectors of `B`. -/
theorem minMaxSubspaceFunctional_mono {f₁ f₂ : (n → ℝ) → ℝ}
    (B : Submodule ℝ (n → ℝ)) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Module.finrank ℝ B)
    (hle : ∀ x ∈ B, x ≠ 0 → f₁ x ≤ f₂ x)
    (hlo₁ : BddBelow {r : ℝ | ∃ x ∈ B, x ≠ 0 ∧ f₁ x = r})
    (hhi₂ : BddAbove {r : ℝ | ∃ x ∈ B, x ≠ 0 ∧ f₂ x = r}) :
    minMaxSubspaceFunctional f₁ B k ≤ minMaxSubspaceFunctional f₂ B k := by
  obtain ⟨m₁, hm₁⟩ := hlo₁; obtain ⟨M₂, hM₂⟩ := hhi₂
  obtain ⟨F₀, hF₀B, hF₀k⟩ := exists_submodule_le_finrank_eq B hk
  have hbdd₁ : BddBelow {r : ℝ | ∃ F : Submodule ℝ (n → ℝ),
      F ≤ B ∧ Module.finrank ℝ F = k ∧ subspaceSupNonZero f₁ F = r} := by
    refine ⟨m₁, fun _ ⟨F, hFB, hFk, hr⟩ ↦ hr ▸ ?_⟩
    obtain ⟨x, hxF, hx0⟩ := exists_mem_ne_zero_of_one_le_finrank (hFk ▸ hk1)
    have hbF : BddAbove {r : ℝ | ∃ y ∈ F, y ≠ 0 ∧ f₁ y = r} :=
      ⟨M₂, fun _ ⟨y, hyF, hy0, hry⟩ ↦
        hry ▸ (hle y (hFB hyF) hy0).trans (hM₂ ⟨y, hFB hyF, hy0, rfl⟩)⟩
    exact (hm₁ ⟨x, hFB hxF, hx0, rfl⟩).trans (le_csSup hbF ⟨x, hxF, hx0, rfl⟩)
  refine le_csInf ⟨_, F₀, hF₀B, hF₀k, rfl⟩ fun _ ⟨F, hFB, hFk, hr⟩ ↦ ?_
  obtain ⟨x₀, hx₀F, hx₀0⟩ := exists_mem_ne_zero_of_one_le_finrank (hFk ▸ hk1)
  have hbF₂ : BddAbove {r : ℝ | ∃ x ∈ F, x ≠ 0 ∧ f₂ x = r} :=
    ⟨M₂, fun _ ⟨x, hxF, hx0, hrx⟩ ↦ hrx ▸ hM₂ ⟨x, hFB hxF, hx0, rfl⟩⟩
  have hsup : subspaceSupNonZero f₁ F ≤ subspaceSupNonZero f₂ F :=
    csSup_le ⟨_, x₀, hx₀F, hx₀0, rfl⟩ fun _ ⟨x, hxF, hx0, hrx⟩ ↦
      hrx ▸ (hle x (hFB hxF) hx0).trans (le_csSup hbF₂ ⟨x, hxF, hx0, rfl⟩)
  exact hr ▸ (csInf_le hbdd₁ ⟨F, hFB, hFk, rfl⟩).trans hsup

/-- Pointwise monotonicity of `maxMinSubspaceFunctional` on nonzero vectors of `B`. -/
theorem maxMinSubspaceFunctional_mono {f₁ f₂ : (n → ℝ) → ℝ}
    (B : Submodule ℝ (n → ℝ)) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Module.finrank ℝ B)
    (hle : ∀ x ∈ B, x ≠ 0 → f₁ x ≤ f₂ x)
    (hlo₁ : BddBelow {r : ℝ | ∃ x ∈ B, x ≠ 0 ∧ f₁ x = r})
    (hhi₂ : BddAbove {r : ℝ | ∃ x ∈ B, x ≠ 0 ∧ f₂ x = r}) :
    maxMinSubspaceFunctional f₁ B k ≤ maxMinSubspaceFunctional f₂ B k := by
  obtain ⟨m₁, hm₁⟩ := hlo₁; obtain ⟨M₂, hM₂⟩ := hhi₂
  have h := minMaxSubspaceFunctional_mono B hk1 hk (fun x hx hx0 ↦ neg_le_neg (hle x hx hx0))
    ⟨-M₂, fun _ ⟨x, hx, hx0, hr⟩ ↦ hr ▸ neg_le_neg (hM₂ ⟨x, hx, hx0, rfl⟩)⟩
    ⟨-m₁, fun _ ⟨x, hx, hx0, hr⟩ ↦ hr ▸ neg_le_neg (hm₁ ⟨x, hx, hx0, rfl⟩)⟩
  rw [minMaxSubspaceFunctional_neg, minMaxSubspaceFunctional_neg] at h; linarith

/-- Pulling back `subspaceSupNonZero` across an injective linear map. -/
theorem subspaceSupNonZero_map_of_injective (f : (n → ℝ) → ℝ)
    {e : (m → ℝ) →ₗ[ℝ] (n → ℝ)} (he : Function.Injective e) (G : Submodule ℝ (m → ℝ)) :
    subspaceSupNonZero f (G.map e) = subspaceSupNonZero (f ∘ e) G := by
  rw [subspaceSupNonZero_def, subspaceSupNonZero_def]; congr 1; ext r
  simp only [Set.mem_ofPred_eq, Submodule.mem_map, Function.comp_apply]
  exact ⟨fun ⟨_, ⟨x, hxG, rfl⟩, hex0, hr⟩ ↦ ⟨x, hxG, fun hx0 ↦ hex0 (by simp [hx0]), hr⟩,
    fun ⟨x, hxG, hx0, hr⟩ ↦ ⟨e x, ⟨x, hxG, rfl⟩,
      fun hex0 ↦ hx0 (he (hex0.trans (map_zero e).symm)), hr⟩⟩

/-- Pulling back `minMaxSubspaceFunctional` across an injective linear map `e`. -/
theorem minMaxSubspaceFunctional_map_of_injective (f : (n → ℝ) → ℝ)
    {e : (m → ℝ) →ₗ[ℝ] (n → ℝ)} (he : Function.Injective e)
    (B : Submodule ℝ (m → ℝ)) (k : ℕ) :
    minMaxSubspaceFunctional f (B.map e) k = minMaxSubspaceFunctional (f ∘ e) B k := by
  rw [minMaxSubspaceFunctional_def, minMaxSubspaceFunctional_def]
  congr 1; ext r; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨F, hFB, hFk, hr⟩ ↦ ?_, fun ⟨G, hGB, hGk, hr⟩ ↦
    ⟨G.map e, Submodule.map_mono hGB,
      by rw [← (Submodule.equivMapOfInjective e he G).finrank_eq, hGk],
      by rw [subspaceSupNonZero_map_of_injective f he G, hr]⟩⟩
  set G : Submodule ℝ (m → ℝ) := F.comap e
  have hGe : G.map e = F := by
    rw [Submodule.map_comap_eq, inf_eq_right]; exact hFB.trans fun _ ⟨x, _, hx⟩ ↦ ⟨x, hx⟩
  have hGk : Module.finrank ℝ G = k := by
    have hdim := (Submodule.equivMapOfInjective e he G).finrank_eq
    rw [hGe, hFk] at hdim; exact hdim
  exact ⟨G, fun x hx ↦ by obtain ⟨b, hbB, hbe⟩ := hFB hx; exact he hbe ▸ hbB, hGk,
    by rw [← subspaceSupNonZero_map_of_injective f he G, hGe, hr]⟩

/-- Pulling back `maxMinSubspaceFunctional` across an injective linear map `e`. -/
theorem maxMinSubspaceFunctional_map_of_injective (f : (n → ℝ) → ℝ)
    {e : (m → ℝ) →ₗ[ℝ] (n → ℝ)} (he : Function.Injective e)
    (B : Submodule ℝ (m → ℝ)) (k : ℕ) :
    maxMinSubspaceFunctional f (B.map e) k = maxMinSubspaceFunctional (f ∘ e) B k := by
  have h := minMaxSubspaceFunctional_map_of_injective (fun y ↦ -f y) he B k
  rw [minMaxSubspaceFunctional_neg, show (fun y ↦ -f y) ∘ e = fun x ↦ -(f ∘ e) x from rfl,
    minMaxSubspaceFunctional_neg] at h
  linarith

/-- Pulling back `minMaxSubspaceFunctional` on `LinearMap.range e` to `minMaxFunctional (f ∘ e)`. -/
theorem minMaxSubspaceFunctional_range (f : (n → ℝ) → ℝ)
    {e : (m → ℝ) →ₗ[ℝ] (n → ℝ)} (he : Function.Injective e) (k : ℕ) :
    minMaxSubspaceFunctional f (LinearMap.range e) k = minMaxFunctional (f ∘ e) k := by
  rw [← Submodule.map_top, minMaxSubspaceFunctional_map_of_injective f he ⊤ k,
    minMaxSubspaceFunctional_top]

/-- Pulling back `maxMinSubspaceFunctional` on `LinearMap.range e` to `maxMinFunctional (f ∘ e)`. -/
theorem maxMinSubspaceFunctional_range (f : (n → ℝ) → ℝ)
    {e : (m → ℝ) →ₗ[ℝ] (n → ℝ)} (he : Function.Injective e) (k : ℕ) :
    maxMinSubspaceFunctional f (LinearMap.range e) k = maxMinFunctional (f ∘ e) k := by
  rw [← Submodule.map_top, maxMinSubspaceFunctional_map_of_injective f he ⊤ k,
    maxMinSubspaceFunctional_top]

/-- Transporting `minMaxSubspaceFunctional` across a linear equivalence. -/
theorem minMaxSubspaceFunctional_map_linearEquiv (f : (n → ℝ) → ℝ)
    (e : (m → ℝ) ≃ₗ[ℝ] (n → ℝ)) (B : Submodule ℝ (m → ℝ)) (k : ℕ) :
    minMaxSubspaceFunctional f (B.map e.toLinearMap) k = minMaxSubspaceFunctional (f ∘ e) B k :=
  minMaxSubspaceFunctional_map_of_injective f e.injective B k

/-- Transporting `maxMinSubspaceFunctional` across a linear equivalence. -/
theorem maxMinSubspaceFunctional_map_linearEquiv (f : (n → ℝ) → ℝ)
    (e : (m → ℝ) ≃ₗ[ℝ] (n → ℝ)) (B : Submodule ℝ (m → ℝ)) (k : ℕ) :
    maxMinSubspaceFunctional f (B.map e.toLinearMap) k = maxMinSubspaceFunctional (f ∘ e) B k :=
  maxMinSubspaceFunctional_map_of_injective f e.injective B k

private lemma eigenvaluesInc_le_of_rayleigh_le [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {B : Matrix m m ℝ} {A : Matrix n n ℝ}
    (hB : B.IsHermitian) (hA : A.IsHermitian) {e : (m → ℝ) →ₗ[ℝ] (n → ℝ)}
    (he : Function.Injective e)
    (hle : ∀ x : m → ℝ, x ≠ 0 → rayleighQuotient A (e x) ≤ rayleighQuotient B x)
    (j : Fin (Fintype.card m)) :
    hA.eigenvaluesInc (Fin.castLE (by
      simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective he) j) ≤
      hB.eigenvaluesInc j := by
  have hcard : Fintype.card m ≤ Fintype.card n := by
    simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective he
  obtain ⟨cA, hcA⟩ := hA.bddBelow_rayleighQuotient ⊤
  calc hA.eigenvaluesInc (Fin.castLE hcard j)
      = minMaxFunctional (rayleighQuotient A) (j.1 + 1) :=
        hA.eigenvaluesInc_eq_minMaxFunctional (Fin.castLE hcard j)
    _ ≤ minMaxSubspaceFunctional (rayleighQuotient A) (LinearMap.range e) (j.1 + 1) :=
        minMaxFunctional_le_minMaxSubspaceFunctional (LinearMap.range e) (Nat.succ_pos _)
          (by rw [LinearMap.finrank_range_of_inj he, Module.finrank_pi]; exact j.2)
          ⟨cA, fun _ ⟨x, hx0, hr⟩ ↦ hr ▸ hcA ⟨x, trivial, hx0, rfl⟩⟩
    _ = minMaxSubspaceFunctional (rayleighQuotient A ∘ e) ⊤ (j.1 + 1) := by
        rw [minMaxSubspaceFunctional_range (rayleighQuotient A) he, minMaxSubspaceFunctional_top]
    _ ≤ minMaxSubspaceFunctional (rayleighQuotient B) ⊤ (j.1 + 1) :=
        minMaxSubspaceFunctional_mono ⊤ (Nat.succ_pos _)
          (by simpa only [finrank_top, Module.finrank_pi] using Nat.succ_le_of_lt j.2)
          (fun x _ hx0 ↦ hle x hx0)
          ⟨cA, fun _ ⟨x, _, hx0, hr⟩ ↦
            hr ▸ hcA ⟨e x, trivial, fun h ↦ hx0 (he (h.trans (map_zero e).symm)), rfl⟩⟩
          (hB.bddAbove_rayleighQuotient ⊤)
    _ = hB.eigenvaluesInc j := by
        rw [minMaxSubspaceFunctional_top]; exact (hB.eigenvaluesInc_eq_minMaxFunctional j).symm

/-- **Variational Rayleigh interlacing**: if injective linear maps `e₁, e₂ : (m → ℝ) →ₗ[ℝ] (n → ℝ)`
sandwich the Rayleigh quotient of `B` via `R_A(e₁ x) ≤ R_B(x) ≤ R_A(e₂ x)` on nonzero vectors,
then `B` interlaces `A`. -/
theorem Interlaces.of_rayleighQuotient_bounds [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {B : Matrix m m ℝ} {A : Matrix n n ℝ}
    (hB : B.IsHermitian) (hA : A.IsHermitian)
    {e₁ e₂ : (m → ℝ) →ₗ[ℝ] (n → ℝ)} (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂)
    (hlow : ∀ x : m → ℝ, x ≠ 0 → rayleighQuotient A (e₁ x) ≤ rayleighQuotient B x)
    (hhigh : ∀ x : m → ℝ, x ≠ 0 → rayleighQuotient B x ≤ rayleighQuotient A (e₂ x)) :
    Interlaces hB hA := by
  have hcard : Fintype.card m ≤ Fintype.card n := by
    simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective he₁
  refine ⟨hcard, fun i ↦ ⟨eigenvaluesInc_le_of_rayleigh_le hB hA he₁ hlow i, ?_⟩⟩
  have hneg := eigenvaluesInc_le_of_rayleigh_le hB.neg hA.neg he₂ (fun x hx0 ↦ by
    rw [rayleighQuotient_neg_matrix, rayleighQuotient_neg_matrix]; exact neg_le_neg (hhigh x hx0))
    i.rev
  rw [hA.eigenvaluesInc_neg, hB.eigenvaluesInc_neg, Fin.rev_rev, neg_le_neg_iff] at hneg
  exact hneg.trans (le_of_eq (congrArg hA.eigenvaluesInc (Fin.ext (by
    simp only [Fin.val_rev, Fin.val_castLE]; have := i.2; omega))))

end MinMaxFunctionals

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

private lemma mono_zero_one : Monotone (![0, 1] : Fin 2 → ℝ) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all

private lemma mono_one (c : ℝ) : Monotone (![c] : Fin 1 → ℝ) := fun i j _ ↦ by
  fin_cases i; fin_cases j; exact le_rfl

/-- Non-vacuity witness on `Fin 2`: `diag ![0]` tightly and single-step interlaces
`diag ![0, 1]`. -/
theorem exists_tightlyInterlaces_fin_two :
    ∃ (B : Matrix (Fin 1) (Fin 1) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
      (hB : B.IsHermitian) (hA : A.IsHermitian),
      TightlyInterlaces hB hA ∧ StepInterlaces hB hA := by
  have hA : (diagonal (![0, 1] : Fin 2 → ℝ)).IsHermitian := isHermitian_diagonal _
  have hB : (diagonal (![0] : Fin 1 → ℝ)).IsHermitian := isHermitian_diagonal _
  have ht : TightlyInterlaces hB hA :=
    ⟨by simp, 1, by simp,
      fun i _ ↦ by
        rw [hB.eigenvaluesInc_diagonal (mono_one 0), hA.eigenvaluesInc_diagonal mono_zero_one]
        fin_cases i; rfl,
      fun i hi ↦ by have := i.2; simp only [Fintype.card_fin] at this; omega⟩
  exact ⟨_, _, hB, hA, ht, (stepInterlaces_iff_card_succ_eq_and_interlaces hB hA).mpr
    ⟨by simp, ht.interlaces⟩⟩

/-- Separation witness on `Fin 2`: `diag ![1 / 2]` single-step interlaces `diag ![0, 1]` without
tightly interlacing it. -/
theorem exists_interlaces_and_not_tightlyInterlaces_fin_two :
    ∃ (B : Matrix (Fin 1) (Fin 1) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
      (hB : B.IsHermitian) (hA : A.IsHermitian),
      StepInterlaces hB hA ∧ Interlaces hB hA ∧ ¬ TightlyInterlaces hB hA := by
  have hA : (diagonal (![0, 1] : Fin 2 → ℝ)).IsHermitian := isHermitian_diagonal _
  have hB : (diagonal (![1 / 2] : Fin 1 → ℝ)).IsHermitian := isHermitian_diagonal _
  have hs : StepInterlaces hB hA := ⟨by simp, fun i ↦ by
    rw [hA.eigenvaluesInc_diagonal mono_zero_one, hB.eigenvaluesInc_diagonal (mono_one (1 / 2)),
      hA.eigenvaluesInc_diagonal mono_zero_one]
    fin_cases i; exact ⟨by change (0 : ℝ) ≤ 1 / 2; norm_num, by change (1 / 2 : ℝ) ≤ 1; norm_num⟩⟩
  refine ⟨_, _, hB, hA, hs, hs.interlaces, fun ⟨_, k, _, hbot, htop⟩ ↦ ?_⟩
  rcases lt_or_ge 0 k with hk | hk
  · have h1 := hbot ⟨0, by simp⟩ hk
    rw [hB.eigenvaluesInc_diagonal (mono_one (1 / 2)),
      hA.eigenvaluesInc_diagonal mono_zero_one] at h1
    change (1 / 2 : ℝ) = 0 at h1; norm_num at h1
  · have h2 := htop ⟨0, by simp⟩ hk
    rw [hB.eigenvaluesInc_diagonal (mono_one (1 / 2)),
      hA.eigenvaluesInc_diagonal mono_zero_one] at h2
    change (1 / 2 : ℝ) = 1 at h2; norm_num at h2

/-- Non-tautology witness on `Fin 2`: `diag ![2]` does not interlace `diag ![0, 1]`. -/
theorem exists_not_interlaces_fin_two :
    ∃ (B : Matrix (Fin 1) (Fin 1) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
      (hB : B.IsHermitian) (hA : A.IsHermitian), ¬ Interlaces hB hA := by
  have hA : (diagonal (![0, 1] : Fin 2 → ℝ)).IsHermitian := isHermitian_diagonal _
  have hB : (diagonal (![2] : Fin 1 → ℝ)).IsHermitian := isHermitian_diagonal _
  refine ⟨_, _, hB, hA, fun h ↦ ?_⟩
  have hup := h.eigenvaluesInc_le ⟨0, by simp⟩
  rw [hB.eigenvaluesInc_diagonal (mono_one 2), hA.eigenvaluesInc_diagonal mono_zero_one] at hup
  change (2 : ℝ) ≤ 1 at hup; norm_num at hup

/-- Separation witness on `Fin 3`: `diag ![1, 1]` interlaces `diag ![0, 1, 2]` and hits an
interlacing endpoint at every index, yet does not tightly interlace `diag ![0, 1, 2]` because
no Haemers threshold `k ≤ 2` exists. -/
theorem exists_pointwiseEndpoint_and_not_tightlyInterlaces_fin_three :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
      (hB : B.IsHermitian) (hA : A.IsHermitian),
      Interlaces hB hA ∧
      (∀ i : Fin (Fintype.card (Fin 2)),
        hB.eigenvaluesInc i = hA.eigenvaluesInc (Fin.castLE (by simp) i) ∨
        hB.eigenvaluesInc i =
          hA.eigenvaluesInc ⟨i.1 + (Fintype.card (Fin 3) - Fintype.card (Fin 2)),
            by have := i.2; simp only [Fintype.card_fin] at this ⊢; omega⟩) ∧
      ¬ TightlyInterlaces hB hA := by
  have hmonoA : Monotone (![0, 1, 2] : Fin 3 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hmonoB : Monotone (![1, 1] : Fin 2 → ℝ) := fun i j _ ↦ by
    fin_cases i <;> fin_cases j <;> simp
  have hA : (diagonal (![0, 1, 2] : Fin 3 → ℝ)).IsHermitian := isHermitian_diagonal _
  have hB : (diagonal (![1, 1] : Fin 2 → ℝ)).IsHermitian := isHermitian_diagonal _
  have hpw : ∀ i : Fin (Fintype.card (Fin 2)),
      hB.eigenvaluesInc i = hA.eigenvaluesInc (Fin.castLE (by simp) i) ∨
      hB.eigenvaluesInc i =
        hA.eigenvaluesInc ⟨i.1 + (Fintype.card (Fin 3) - Fintype.card (Fin 2)),
          by have := i.2; simp only [Fintype.card_fin] at this ⊢; omega⟩ := fun i ↦ by
    rw [hB.eigenvaluesInc_diagonal hmonoB, hA.eigenvaluesInc_diagonal hmonoA,
      hA.eigenvaluesInc_diagonal hmonoA]
    fin_cases i
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hinter : Interlaces hB hA := ⟨by simp, fun i ↦ by
    have hmono := hA.eigenvaluesInc_mono
      (show (Fin.castLE (by simp) i : Fin (Fintype.card (Fin 3))) ≤
        ⟨i.1 + (Fintype.card (Fin 3) - Fintype.card (Fin 2)),
          by have := i.2; simp only [Fintype.card_fin] at this ⊢; omega⟩ by
        simp only [Fin.le_def, Fin.val_castLE]; omega)
    rcases hpw i with hlow | hhigh
    · exact ⟨hlow.symm.le, hlow ▸ hmono⟩
    · exact ⟨hhigh.symm ▸ hmono, hhigh.le⟩⟩
  refine ⟨_, _, hB, hA, hinter, hpw, fun ⟨_, k, _, hbot, htop⟩ ↦ ?_⟩
  rcases lt_or_ge 0 k with hk0 | hk0
  · have h0 := hbot ⟨0, by simp⟩ hk0
    rw [hB.eigenvaluesInc_diagonal hmonoB, hA.eigenvaluesInc_diagonal hmonoA] at h0
    change (1 : ℝ) = 0 at h0; norm_num at h0
  · have h1 := htop ⟨1, by simp⟩ (by omega)
    rw [hB.eigenvaluesInc_diagonal hmonoB, hA.eigenvaluesInc_diagonal hmonoA] at h1
    change (1 : ℝ) = 2 at h1; norm_num at h1

end Witnesses

end Matrix
