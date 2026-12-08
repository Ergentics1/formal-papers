module

public import PaperLib.LinearAlgebra.TensorProduct.Rank
public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import PaperLib.NumericalAnalysis.LinearAlgebra.MatrixCompletion.Coherence
public import Mathlib.Analysis.Convex.Function

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius

/-!
# Mode-$k$ Tensor Folding, Overlapped Tensor Trace Norm, and Thin SVD Leverage Scores

This module develops three reusable primitives in multilinear and numerical linear algebra inside
`namespace Matrix`:

1. **Mode-$k$ tensor folding and fiber partitions** (`Matrix.modeSplitEquiv`, `Matrix.modeFold`,
   `Matrix.modeUnfoldLinearEquiv`, `Matrix.modeFiber`): exact two-sided inverse to
   `Matrix.modeUnfold`, linear equivalence and real Frobenius inner-product/norm preservation, and
   disjoint mode-$k$ fiber partitions of multi-index arrays.
2. **Overlapped tensor trace (nuclear) norm** (`Matrix.tensorTraceNorm`): weighted sum
   `∑ k, α k * (modeUnfold k X).kyFanTraceNorm` of mode-$k$ matrix trace norms, proved to be a
   continuous, convex, coercive norm for `0 < d` and `∀ k, 0 < α k` (`frobeniusNorm_le_traceNorm`,
   `frobeniusNorm_le_tensorTraceNorm`), guaranteeing global minimizer existence on nonempty closed
   affine subspaces (`exists_min_tensorTraceNorm_on_affine`).
3. **Rectangular thin SVD and normalized leverage scores** (`Matrix.exists_thinSVD`,
   `Matrix.leftLeverageScore`, `Matrix.rightLeverageScore`, `Matrix.matrixElemLeverageScore`,
   `Matrix.tensorLeverageScore`): existence of rectangular thin singular value decompositions
   `A = U * diagonal σ * Vᴴ` with positive singular values, SVD-basis invariance of normalized
   row and column leverage scores `(card ι / rank A) * ‖P_{range A} e_i‖²` and
   `(card κ / rank A) * ‖P_{range Aᴴ} e_j‖²`, marginal sum identities, and mode-averaged tensor
   leverage scores summing to `∏ k, n k`.

## Main declarations

- `Matrix.modeSplitEquiv`, `Matrix.modeFold`, `Matrix.modeFold_def`, `Matrix.modeFold_apply`,
  `Matrix.modeFold_modeUnfold`, `Matrix.modeUnfold_modeFold`, `Matrix.modeUnfoldLinearEquiv`,
  `Matrix.frobeniusInner_modeFold`, `Matrix.frobeniusInner_modeUnfold`,
  `Matrix.sq_frobeniusNorm_modeFold`, `Matrix.sq_frobeniusNorm_modeUnfold`,
  `Matrix.frobeniusNorm_modeFold_eq`, `Matrix.modeFiber`, `Matrix.mem_modeFiber_iff`,
  `Matrix.card_modeFiber`, `Matrix.pairwiseDisjoint_modeFiber`, `Matrix.biUnion_modeFiber`,
  `Matrix.sum_modeFiber`, `Matrix.sum_modeFiber_eq_colSum`.
- `Matrix.frobeniusNorm_le_traceNorm`, `Matrix.frobeniusNorm_modeFold_le_traceNorm`,
  `Matrix.tensorTraceNorm`, `Matrix.tensorTraceNorm_def`, `Matrix.tensorTraceNorm_nonneg`,
  `Matrix.tensorTraceNorm_zero`, `Matrix.tensorTraceNorm_neg`, `Matrix.tensorTraceNorm_smul`,
  `Matrix.tensorTraceNorm_add_le`, `Matrix.tensorTraceNorm_eq_zero_iff`,
  `Matrix.convexOn_tensorTraceNorm`, `Matrix.frobeniusNorm_le_tensorTraceNorm`,
  `Matrix.tensorTraceNorm_le_sum_sqrt_mul_frobeniusNorm`, `Matrix.continuous_tensorTraceNorm`,
  `Matrix.exists_min_tensorTraceNorm_on_affine`.
- `Matrix.exists_thinSVD`, `Matrix.leftLeverageScore`, `Matrix.rightLeverageScore`,
  `Matrix.leftLeverageScore_eq_of_thinSVD`, `Matrix.rightLeverageScore_eq_of_thinSVD`,
  `Matrix.leftLeverageScore_nonneg`, `Matrix.rightLeverageScore_nonneg`,
  `Matrix.leftLeverageScore_le_card_div_rank`, `Matrix.rightLeverageScore_le_card_div_rank`,
  `Matrix.sum_leftLeverageScore`, `Matrix.sum_rightLeverageScore`,
  `Matrix.matrixElemLeverageScore`, `Matrix.sum_matrixElemLeverageScore`,
  `Matrix.tensorLeverageScore`, `Matrix.tensorLeverageScore_nonneg`,
  `Matrix.sum_tensorLeverageScore`.
- `Matrix.witnessOverlappedTraceNorm222`, `Matrix.not_tensorTraceNorm_eq_zero_iff_dim_zero`,
  `Matrix.exists_ne_zero_mode_unweighted_of_weight_zero`.
-/

@[expose] public section

namespace Matrix

open scoped InnerProductSpace Matrix

/-! ### 1. Mode-$k$ tensor folding, linear equivalence, and fiber partitions -/

section ModeFold

variable {d : ℕ} {n : Fin d → ℕ} {R : Type*}

/-- Canonical bijection splitting a `d`-mode multi-index `(j : Fin d) → Fin (n j)` into its `k`-th
coordinate `Fin (n k)` and complementary multi-index `(j : {j : Fin d // j ≠ k}) → Fin (n j)`. -/
def modeSplitEquiv (n : Fin d → ℕ) (k : Fin d) :
    ((j : Fin d) → Fin (n j)) ≃ Fin (n k) × ((j : {j : Fin d // j ≠ k}) → Fin (n j)) where
  toFun idx := (idx k, fun j ↦ idx j.1)
  invFun p j := if h : j = k then h ▸ p.1 else p.2 ⟨j, h⟩
  left_inv idx := by
    funext j
    dsimp only
    split_ifs with h
    · subst h; rfl
    · rfl
  right_inv p := by
    rcases p with ⟨i, rest⟩
    apply Prod.ext
    · simp
    · funext j
      simp [j.2]

/-- Definitional expansion of `Matrix.modeSplitEquiv`. -/
theorem modeSplitEquiv_def (n : Fin d → ℕ) (k : Fin d) :
    modeSplitEquiv n k =
      { toFun := fun idx ↦ (idx k, fun j ↦ idx j.1)
        invFun := fun p j ↦ if h : j = k then h ▸ p.1 else p.2 ⟨j, h⟩
        left_inv := (modeSplitEquiv n k).left_inv
        right_inv := (modeSplitEquiv n k).right_inv } := rfl

@[simp, grind =]
theorem modeSplitEquiv_apply_fst (n : Fin d → ℕ) (k : Fin d) (idx : (j : Fin d) → Fin (n j)) :
    (modeSplitEquiv n k idx).1 = idx k := rfl

@[simp, grind =]
theorem modeSplitEquiv_apply_snd (n : Fin d → ℕ) (k : Fin d) (idx : (j : Fin d) → Fin (n j))
    (j : {j : Fin d // j ≠ k}) :
    (modeSplitEquiv n k idx).2 j = idx j.1 := rfl

@[simp, grind =]
theorem modeSplitEquiv_symm_apply (n : Fin d → ℕ) (k : Fin d) (i : Fin (n k))
    (rest : (j : {j : Fin d // j ≠ k}) → Fin (n j)) (j : Fin d) :
    (modeSplitEquiv n k).symm (i, rest) j =
      if h : j = k then h ▸ i else rest ⟨j, h⟩ := rfl

/-- Mode-$k$ tensor folding (`Fold_k`): inverse operation to `Matrix.modeUnfold k`, assembling a
matrix `M : Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) R` into a `d`-way
coordinate tensor. -/
def modeFold (k : Fin d)
    (M : Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) R) :
    ((j : Fin d) → Fin (n j)) → R :=
  fun idx ↦ M (idx k) (fun j ↦ idx j.1)

/-- Definitional expansion of `Matrix.modeFold`. -/
theorem modeFold_def (k : Fin d)
    (M : Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) R) :
    modeFold k M = fun idx ↦ M (idx k) (fun j ↦ idx j.1) := rfl

/-- Entrywise evaluation of `Matrix.modeFold`. -/
@[simp, grind =]
theorem modeFold_apply (k : Fin d)
    (M : Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) R)
    (idx : (j : Fin d) → Fin (n j)) :
    modeFold k M idx = M (idx k) (fun j ↦ idx j.1) := rfl

/-- Folding a mode-$k$ unfolded tensor recovers the original tensor:
`modeFold k (modeUnfold k A) = A`. -/
@[simp, grind =]
theorem modeFold_modeUnfold (k : Fin d) (A : ((j : Fin d) → Fin (n j)) → R) :
    modeFold k (modeUnfold k A) = A := by
  ext idx
  simp only [modeFold_apply, modeUnfold_apply]
  have h : (modeSplitEquiv n k).symm (modeSplitEquiv n k idx) = idx :=
    (modeSplitEquiv n k).left_inv idx
  exact congrArg A h

/-- Unfolding a mode-$k$ folded matrix recovers the original matrix:
`modeUnfold k (modeFold k M) = M`. -/
@[simp, grind =]
theorem modeUnfold_modeFold (k : Fin d)
    (M : Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) R) :
    modeUnfold k (modeFold k M) = M := by
  ext i rest
  exact congrArg (fun p ↦ M p.1 p.2) ((modeSplitEquiv n k).right_inv (i, rest))

/-- Mode-$k$ unfolding as an `R`-linear equivalence with inverse `Matrix.modeFold k`. -/
def modeUnfoldLinearEquiv (R : Type*) [Semiring R] (k : Fin d) :
    (((j : Fin d) → Fin (n j)) → R) ≃ₗ[R]
      Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) R where
  toFun := modeUnfold k
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  invFun := modeFold k
  left_inv := modeFold_modeUnfold k
  right_inv := modeUnfold_modeFold k

/-- Definitional expansion of `Matrix.modeUnfoldLinearEquiv`. -/
theorem modeUnfoldLinearEquiv_def (R : Type*) [Semiring R] (k : Fin d) :
    modeUnfoldLinearEquiv (n := n) R k =
      { toFun := modeUnfold k
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp
        invFun := modeFold k
        left_inv := modeFold_modeUnfold k
        right_inv := modeUnfold_modeFold k } := rfl

@[simp, grind =]
theorem modeUnfoldLinearEquiv_apply (R : Type*) [Semiring R] (k : Fin d)
    (A : ((j : Fin d) → Fin (n j)) → R) :
    modeUnfoldLinearEquiv R k A = modeUnfold k A := rfl

@[simp, grind =]
theorem modeUnfoldLinearEquiv_symm_apply (R : Type*) [Semiring R] (k : Fin d)
    (M : Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) R) :
    (modeUnfoldLinearEquiv R k).symm M = modeFold k M := rfl

/-- `Matrix.modeFold` preserves zero. -/
@[simp, grind =]
theorem modeFold_zero [Zero R] (k : Fin d) :
    modeFold (n := n) k (0 : Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) R) =
      0 := rfl

/-- `Matrix.modeFold` preserves addition. -/
theorem modeFold_add [Add R] (k : Fin d)
    (M₁ M₂ : Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) R) :
    modeFold k (M₁ + M₂) = modeFold k M₁ + modeFold k M₂ := rfl

/-- `Matrix.modeFold` preserves scalar multiplication. -/
theorem modeFold_smul {S : Type*} [SMul S R] (k : Fin d) (c : S)
    (M : Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) R) :
    modeFold k (c • M) = c • modeFold k M := rfl

/-- Real Frobenius inner product of two mode-$k$ folded matrices equals the sum of entrywise
products of the matrices. -/
theorem frobeniusInner_modeFold (k : Fin d)
    (M₁ M₂ : Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) ℝ) :
    frobeniusInner (modeFold k M₁) (modeFold k M₂) =
      ∑ i : Fin (n k), ∑ rest : (j : {j : Fin d // j ≠ k}) → Fin (n j),
        M₁ i rest * M₂ i rest := by
  rw [frobeniusInner_def]
  refine (Fintype.sum_equiv (modeSplitEquiv n k) _
    (fun p ↦ M₁ p.1 p.2 * M₂ p.1 p.2) fun idx ↦ rfl).trans ?_
  exact Fintype.sum_prod_type _

/-- Real Frobenius inner product is preserved by `Matrix.modeUnfold k`. -/
theorem frobeniusInner_modeUnfold (k : Fin d) (A B : ((j : Fin d) → Fin (n j)) → ℝ) :
    ∑ i : Fin (n k), ∑ rest : (j : {j : Fin d // j ≠ k}) → Fin (n j),
        modeUnfold k A i rest * modeUnfold k B i rest =
      frobeniusInner A B := by
  simpa [modeFold_modeUnfold] using
    (frobeniusInner_modeFold k (modeUnfold k A) (modeUnfold k B)).symm

/-- Squared Frobenius norm of `Matrix.modeFold k M` equals the sum of squared matrix entries. -/
theorem sq_frobeniusNorm_modeFold (k : Fin d)
    (M : Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) ℝ) :
    frobeniusNorm (modeFold k M) ^ 2 =
      ∑ i : Fin (n k), ∑ rest : (j : {j : Fin d // j ≠ k}) → Fin (n j), M i rest ^ 2 := by
  rw [sq_frobeniusNorm, frobeniusInner_modeFold]
  simp_rw [sq]

/-- Squared Frobenius norm of a tensor equals the sum of squared entries of `Matrix.modeUnfold k A`.
-/
theorem sq_frobeniusNorm_modeUnfold (k : Fin d) (A : ((j : Fin d) → Fin (n j)) → ℝ) :
    ∑ i : Fin (n k), ∑ rest : (j : {j : Fin d // j ≠ k}) → Fin (n j),
        modeUnfold k A i rest ^ 2 =
      frobeniusNorm A ^ 2 := by
  simpa [modeFold_modeUnfold] using (sq_frobeniusNorm_modeFold k (modeUnfold k A)).symm

/-- Frobenius norm of `Matrix.modeFold k M` equals `√(∑ i, ∑ rest, M i rest ^ 2)`. -/
theorem frobeniusNorm_modeFold_eq (k : Fin d)
    (M : Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) ℝ) :
    frobeniusNorm (modeFold k M) =
      Real.sqrt (∑ i : Fin (n k),
        ∑ rest : (j : {j : Fin d // j ≠ k}) → Fin (n j), M i rest ^ 2) := by
  rw [frobeniusNorm_def, frobeniusInner_modeFold]
  simp_rw [sq]

/-- Mode-$k$ fiber of a `d`-way grid obtained by fixing all complementary coordinates
`c : (j : {j : Fin d // j ≠ k}) → Fin (n j)` and varying only coordinate `k`. -/
def modeFiber (k : Fin d) (c : (j : {j : Fin d // j ≠ k}) → Fin (n j)) :
    Finset ((j : Fin d) → Fin (n j)) :=
  Finset.univ.image (fun i : Fin (n k) ↦ (modeSplitEquiv n k).symm (i, c))

/-- Definitional expansion of `Matrix.modeFiber`. -/
theorem modeFiber_def (k : Fin d) (c : (j : {j : Fin d // j ≠ k}) → Fin (n j)) :
    modeFiber k c =
      Finset.univ.image (fun i : Fin (n k) ↦ (modeSplitEquiv n k).symm (i, c)) := rfl

/-- Membership in `Matrix.modeFiber k c`: `idx` lies in the fiber `c` if and only if its
complementary coordinates agree with `c`. -/
@[simp, grind =]
theorem mem_modeFiber_iff (k : Fin d) (c : (j : {j : Fin d // j ≠ k}) → Fin (n j))
    (idx : (j : Fin d) → Fin (n j)) :
    idx ∈ modeFiber k c ↔ (fun j : {j : Fin d // j ≠ k} ↦ idx j.1) = c := by
  simp only [modeFiber_def, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact congrArg Prod.snd ((modeSplitEquiv n k).right_inv (i, c))
  · intro hc
    refine ⟨idx k, ?_⟩
    have hp : (idx k, c) = modeSplitEquiv n k idx := Prod.ext rfl hc.symm
    rw [hp]
    exact (modeSplitEquiv n k).left_inv idx

private lemma modeSplitEquiv_symm_fst_injective (n : Fin d → ℕ) (k : Fin d)
    (c : (j : {j : Fin d // j ≠ k}) → Fin (n j)) :
    Function.Injective (fun i : Fin (n k) ↦ (modeSplitEquiv n k).symm (i, c)) := by
  intro i₁ i₂ h
  exact congrArg Prod.fst ((modeSplitEquiv n k).symm.injective h)

/-- Every mode-$k$ fiber has cardinality `n k`. -/
@[simp, grind =]
theorem card_modeFiber (k : Fin d) (c : (j : {j : Fin d // j ≠ k}) → Fin (n j)) :
    (modeFiber k c).card = n k := by
  rw [modeFiber_def, Finset.card_image_of_injective _ (modeSplitEquiv_symm_fst_injective n k c),
    Finset.card_fin]

/-- Distinct complementary coordinate tuples `c₁ ≠ c₂` produce disjoint mode-$k$ fibers. -/
theorem pairwiseDisjoint_modeFiber (k : Fin d) :
    Set.PairwiseDisjoint (Set.univ : Set ((j : {j : Fin d // j ≠ k}) → Fin (n j)))
      (modeFiber k) := by
  intro c₁ _ c₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro idx h₁ h₂
  rw [mem_modeFiber_iff] at h₁ h₂
  exact hne (h₁.symm.trans h₂)

/-- The family of all mode-$k$ fibers partitions the full multi-index grid `Finset.univ`. -/
theorem biUnion_modeFiber (k : Fin d) :
    (Finset.univ : Finset ((j : {j : Fin d // j ≠ k}) → Fin (n j))).biUnion (modeFiber k) =
      Finset.univ := by
  ext idx
  simp [mem_modeFiber_iff]

/-- Summing a function over `Matrix.modeFiber k c` sums along coordinate `k` with complementary
coordinates fixed to `c`. -/
theorem sum_modeFiber {M : Type*} [AddCommMonoid M] (k : Fin d)
    (c : (j : {j : Fin d // j ≠ k}) → Fin (n j))
    (f : ((j : Fin d) → Fin (n j)) → M) :
    ∑ idx ∈ modeFiber k c, f idx =
      ∑ i : Fin (n k), f ((modeSplitEquiv n k).symm (i, c)) :=
  Finset.sum_image (fun _ _ _ _ h ↦ modeSplitEquiv_symm_fst_injective n k c h)

/-- Summing a tensor `A` over `Matrix.modeFiber k c` equals the `c`-th column sum of
`Matrix.modeUnfold k A`. -/
theorem sum_modeFiber_eq_colSum {M : Type*} [AddCommMonoid M] (k : Fin d)
    (c : (j : {j : Fin d // j ≠ k}) → Fin (n j))
    (A : ((j : Fin d) → Fin (n j)) → M) :
    ∑ idx ∈ modeFiber k c, A idx = ∑ i : Fin (n k), modeUnfold k A i c :=
  sum_modeFiber k c A

end ModeFold

/-! ### 2. Overlapped tensor trace (nuclear) norm and affine minimization -/

section OverlappedTraceNorm

variable {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [RCLike 𝕜]

/-- The matrix Frobenius norm `√(∑ i, ∑ j, ‖M i j‖²)` is bounded above by the matrix trace norm
`M.kyFanTraceNorm`. -/
theorem frobeniusNorm_le_traceNorm (M : Matrix ι κ 𝕜) :
    Real.sqrt (∑ i : ι, ∑ j : κ, ‖M i j‖ ^ 2) ≤ M.kyFanTraceNorm := by
  classical
  let b := EuclideanSpace.basisFun κ 𝕜
  have hsq : ∑ i : ι, ∑ j : κ, ‖M i j‖ ^ 2 =
      ∑ s : Fin (Fintype.card κ), (toEuclideanLin M).singularValues s ^ 2 := by
    have h1 := TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b (toEuclideanLin M)
    have h2 := LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues (toEuclideanLin M)
    rw [finrank_euclideanSpace] at h2
    rw [← h2, h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbj : (toEuclideanLin M (b j)).ofLp i = M i j := by
      simp [b, toEuclideanLin, toLpLin_apply, EuclideanSpace.basisFun_apply]
    rw [hbj]
  rw [hsq, M.traceNorm_eq_sum_singularValues]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun s _ ↦
    (toEuclideanLin M).singularValues_nonneg s, ?_⟩
  exact Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (fun s _ ↦ (toEuclideanLin M).singularValues_nonneg s)

/-- Upper bound `M.kyFanTraceNorm ≤ √(card ι) * √(∑ i, ∑ j, ‖M i j‖²)`. -/
theorem traceNorm_le_sqrt_card_mul_frobeniusNorm (M : Matrix ι κ 𝕜) :
    M.kyFanTraceNorm ≤ Real.sqrt (Fintype.card ι) * Real.sqrt (∑ i : ι, ∑ j : κ, ‖M i j‖ ^ 2) := by
  classical
  let b := EuclideanSpace.basisFun κ 𝕜
  have hnucl := M.traceNorm_eq_nuclear
  have hbound :=
    TauCeti.UnitarilyInvariantSeminorm.nuclear_apply_le_sqrt_finrank_range_mul_frobenius_apply
      (toEuclideanLin M)
  have hrank : Module.finrank 𝕜 (LinearMap.range (toEuclideanLin M)) ≤ Fintype.card ι :=
    (Submodule.finrank_le _).trans_eq finrank_euclideanSpace
  rw [TauCeti.UnitarilyInvariantSeminorm.frobenius_apply b] at hbound
  have hfrob : (∑ j : κ, ‖toEuclideanLin M (b j)‖ ^ 2) = ∑ i : ι, ∑ j : κ, ‖M i j‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbj : (toEuclideanLin M (b j)).ofLp i = M i j := by
      simp [b, toEuclideanLin, toLpLin_apply, EuclideanSpace.basisFun_apply]
    rw [hbj]
  rw [hfrob] at hbound
  rw [hnucl]
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr hrank)) (Real.sqrt_nonneg _))

end OverlappedTraceNorm

section TensorTraceNorm

variable {d : ℕ} {n : Fin d → ℕ}

/-- For any real matrix `M`, the Frobenius norm of `Matrix.modeFold k M` is at most
`M.kyFanTraceNorm`. -/
theorem frobeniusNorm_modeFold_le_traceNorm (k : Fin d)
    (M : Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) ℝ) :
    frobeniusNorm (modeFold k M) ≤ M.kyFanTraceNorm := by
  rw [frobeniusNorm_modeFold_eq]
  simpa only [Real.norm_eq_abs, sq_abs] using frobeniusNorm_le_traceNorm M

/-- For any real coordinate tensor `X`, its Frobenius norm is at most
`(modeUnfold k X).kyFanTraceNorm`. -/
theorem frobeniusNorm_le_traceNorm_modeUnfold (k : Fin d)
    (X : ((j : Fin d) → Fin (n j)) → ℝ) :
    frobeniusNorm X ≤ (modeUnfold k X).kyFanTraceNorm := by
  simpa only [modeFold_modeUnfold] using frobeniusNorm_modeFold_le_traceNorm k (modeUnfold k X)

/-- Upper bound `(modeUnfold k X).kyFanTraceNorm ≤ √(n k) * frobeniusNorm X`. -/
theorem traceNorm_modeUnfold_le_sqrt_mul_frobeniusNorm (k : Fin d)
    (X : ((j : Fin d) → Fin (n j)) → ℝ) :
    (modeUnfold k X).kyFanTraceNorm ≤ Real.sqrt (n k) * frobeniusNorm X := by
  have h := traceNorm_le_sqrt_card_mul_frobeniusNorm (modeUnfold k X)
  rw [Fintype.card_fin] at h
  have hfrob : Real.sqrt (∑ i : Fin (n k),
      ∑ rest : (j : {j : Fin d // j ≠ k}) → Fin (n j), ‖modeUnfold k X i rest‖ ^ 2) =
      frobeniusNorm X := by
    simp_rw [Real.norm_eq_abs, sq_abs, sq_frobeniusNorm_modeUnfold]
    exact Real.sqrt_sq (frobeniusNorm_nonneg X)
  rwa [hfrob] at h

/-- The **overlapped tensor trace (nuclear) norm**
`‖X‖_* = ∑ k : Fin d, α k * (modeUnfold k X).kyFanTraceNorm` of a `d`-way coordinate tensor `X`
with mode weights `α : Fin d → ℝ`. -/
noncomputable def tensorTraceNorm {𝕜 : Type*} [RCLike 𝕜] (α : Fin d → ℝ)
    (X : ((j : Fin d) → Fin (n j)) → 𝕜) : ℝ :=
  ∑ k : Fin d, α k * (modeUnfold k X).kyFanTraceNorm

/-- Definitional expansion of `Matrix.tensorTraceNorm`. -/
theorem tensorTraceNorm_def {𝕜 : Type*} [RCLike 𝕜] (α : Fin d → ℝ)
    (X : ((j : Fin d) → Fin (n j)) → 𝕜) :
    tensorTraceNorm α X = ∑ k : Fin d, α k * (modeUnfold k X).kyFanTraceNorm := rfl

/-- Nonnegativity of `Matrix.tensorTraceNorm` when all mode weights are nonnegative. -/
theorem tensorTraceNorm_nonneg {𝕜 : Type*} [RCLike 𝕜] {α : Fin d → ℝ}
    (hα : ∀ k, 0 ≤ α k) (X : ((j : Fin d) → Fin (n j)) → 𝕜) :
    0 ≤ tensorTraceNorm α X :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hα k) (kyFanTraceNorm_nonneg _)

/-- The overlapped tensor trace norm of `0` is `0`. -/
@[simp, grind =]
theorem tensorTraceNorm_zero {𝕜 : Type*} [RCLike 𝕜] (α : Fin d → ℝ) :
    tensorTraceNorm α (0 : ((j : Fin d) → Fin (n j)) → 𝕜) = 0 := by
  have hunf : ∀ k : Fin d, modeUnfold k (0 : ((j : Fin d) → Fin (n j)) → 𝕜) = 0 := fun k ↦ by
    ext; simp
  simp [tensorTraceNorm_def, hunf]

/-- Negation invariance of `Matrix.tensorTraceNorm`. -/
@[simp, grind =]
theorem tensorTraceNorm_neg {𝕜 : Type*} [RCLike 𝕜] (α : Fin d → ℝ)
    (X : ((j : Fin d) → Fin (n j)) → 𝕜) :
    tensorTraceNorm α (-X) = tensorTraceNorm α X := by
  have hunf : ∀ k : Fin d, modeUnfold k (-X) = -modeUnfold k X := fun k ↦ by ext; simp
  simp [tensorTraceNorm_def, hunf]

/-- Absolute homogeneity `tensorTraceNorm α (c • X) = ‖c‖ * tensorTraceNorm α X`. -/
@[simp, grind =]
theorem tensorTraceNorm_smul {𝕜 : Type*} [RCLike 𝕜] (α : Fin d → ℝ) (c : 𝕜)
    (X : ((j : Fin d) → Fin (n j)) → 𝕜) :
    tensorTraceNorm α (c • X) = ‖c‖ * tensorTraceNorm α X := by
  have hunf : ∀ k : Fin d, modeUnfold k (c • X) = c • modeUnfold k X := fun k ↦ by ext; simp
  simp_rw [tensorTraceNorm_def, hunf, kyFanTraceNorm_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Subadditivity (triangle inequality) of `Matrix.tensorTraceNorm` for nonnegative mode weights.
-/
theorem tensorTraceNorm_add_le {𝕜 : Type*} [RCLike 𝕜] {α : Fin d → ℝ}
    (hα : ∀ k, 0 ≤ α k) (X Y : ((j : Fin d) → Fin (n j)) → 𝕜) :
    tensorTraceNorm α (X + Y) ≤ tensorTraceNorm α X + tensorTraceNorm α Y := by
  have hunf : ∀ k : Fin d, modeUnfold k (X + Y) = modeUnfold k X + modeUnfold k Y := fun k ↦ by
    ext; simp
  simp_rw [tensorTraceNorm_def, hunf, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (kyFanTraceNorm_add_le _ _) (hα k)

/-- Definiteness of `Matrix.tensorTraceNorm`: for positive tensor order `0 < d` and strictly
positive weights `∀ k, 0 < α k`, `tensorTraceNorm α X = 0 ↔ X = 0`. -/
theorem tensorTraceNorm_eq_zero_iff {𝕜 : Type*} [RCLike 𝕜] (hd : 0 < d) {α : Fin d → ℝ}
    (hα : ∀ k, 0 < α k) {X : ((j : Fin d) → Fin (n j)) → 𝕜} :
    tensorTraceNorm α X = 0 ↔ X = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ tensorTraceNorm_zero α⟩
  rw [tensorTraceNorm_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ ↦ mul_nonneg (hα k).le (kyFanTraceNorm_nonneg _))] at h
  let k₀ : Fin d := ⟨0, hd⟩
  have hk₀ := mul_eq_zero.mp (h k₀ (Finset.mem_univ k₀))
  have htr : (modeUnfold k₀ X).kyFanTraceNorm = 0 := hk₀.resolve_left (hα k₀).ne'
  have hunf0 : modeUnfold k₀ X = 0 := kyFanTraceNorm_eq_zero_iff.mp htr
  rw [← modeFold_modeUnfold k₀ X, hunf0, modeFold_zero]

/-- Convexity of `Matrix.tensorTraceNorm α` on the full tensor space when `∀ k, 0 ≤ α k`. -/
theorem convexOn_tensorTraceNorm {𝕜 : Type*} [RCLike 𝕜] {α : Fin d → ℝ} (hα : ∀ k, 0 ≤ α k) :
    ConvexOn ℝ (Set.univ : Set (((j : Fin d) → Fin (n j)) → 𝕜)) (tensorTraceNorm α) := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb _ ↦ ?_⟩
  have hsmul : ∀ (t : ℝ) (Z : ((j : Fin d) → Fin (n j)) → 𝕜),
      (t • Z : ((j : Fin d) → Fin (n j)) → 𝕜) = ((t : 𝕜) • Z) := fun t Z ↦ by
    ext idx
    simp only [Pi.smul_apply]
    exact Algebra.smul_def t (Z idx)
  rw [hsmul a X, hsmul b Y]
  refine (tensorTraceNorm_add_le hα _ _).trans ?_
  rw [tensorTraceNorm_smul, tensorTraceNorm_smul, RCLike.norm_of_nonneg ha,
    RCLike.norm_of_nonneg hb, smul_eq_mul, smul_eq_mul]

/-- Coercivity lower bound: `(∑ k, α k) * frobeniusNorm X ≤ tensorTraceNorm α X` when
`∀ k, 0 ≤ α k`. In particular, when `∑ k, α k = 1`, `frobeniusNorm X ≤ tensorTraceNorm α X`. -/
theorem frobeniusNorm_le_tensorTraceNorm {α : Fin d → ℝ} (hα : ∀ k, 0 ≤ α k)
    (X : ((j : Fin d) → Fin (n j)) → ℝ) :
    (∑ k : Fin d, α k) * frobeniusNorm X ≤ tensorTraceNorm α X := by
  rw [tensorTraceNorm_def, Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_left (frobeniusNorm_le_traceNorm_modeUnfold k X) (hα k)

/-- Global Frobenius upper bound:
`tensorTraceNorm α X ≤ (∑ k, α k * √(n k)) * frobeniusNorm X` when `∀ k, 0 ≤ α k`. -/
theorem tensorTraceNorm_le_sum_sqrt_mul_frobeniusNorm {α : Fin d → ℝ} (hα : ∀ k, 0 ≤ α k)
    (X : ((j : Fin d) → Fin (n j)) → ℝ) :
    tensorTraceNorm α X ≤ (∑ k : Fin d, α k * Real.sqrt (n k)) * frobeniusNorm X := by
  rw [tensorTraceNorm_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (traceNorm_modeUnfold_le_sqrt_mul_frobeniusNorm k X) (hα k)

/-- Continuity of `Matrix.frobeniusNorm` on `((j : Fin d) → Fin (n j)) → ℝ`. -/
@[fun_prop]
theorem continuous_frobeniusNorm :
    Continuous (frobeniusNorm : (((j : Fin d) → Fin (n j)) → ℝ) → ℝ) := by
  have heq : (frobeniusNorm : (((j : Fin d) → Fin (n j)) → ℝ) → ℝ) =
      fun X ↦ ‖tensorEuclideanEquiv X‖ := funext frobeniusNorm_eq_norm
  rw [heq]
  exact continuous_norm.comp
    (tensorEuclideanEquiv (Θ := fun j ↦ Fin (n j))).toContinuousLinearEquiv.continuous

/-- Continuity of `Matrix.tensorTraceNorm α` on real `d`-way coordinate tensors when
`∀ k, 0 ≤ α k`. -/
@[fun_prop]
theorem continuous_tensorTraceNorm {α : Fin d → ℝ} (hα : ∀ k, 0 ≤ α k) :
    Continuous (tensorTraceNorm (n := n) (𝕜 := ℝ) α) := by
  set C : ℝ := ∑ k : Fin d, α k * Real.sqrt (n k)
  rw [Metric.continuous_iff]
  intro X ε hε
  have hC1 : 0 < C + 1 := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hα k) (Real.sqrt_nonneg _)) zero_lt_one
  have hcont : Continuous (fun Y : ((j : Fin d) → Fin (n j)) → ℝ ↦ frobeniusNorm (Y - X)) :=
    continuous_frobeniusNorm.comp (continuous_id.sub continuous_const)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hcont X (ε / (C + 1)) (div_pos hε hC1)
  refine ⟨δ, hδ, fun {Y} hYX ↦ ?_⟩
  have hfrob : frobeniusNorm (Y - X) < ε / (C + 1) := by
    simpa [Real.dist_eq, sub_self, abs_of_nonneg (frobeniusNorm_nonneg _)] using hball Y hYX
  have h1 : tensorTraceNorm α Y - tensorTraceNorm α X ≤ tensorTraceNorm α (Y - X) := by
    have hadd := tensorTraceNorm_add_le hα X (Y - X)
    rw [add_sub_cancel] at hadd
    linarith
  have h2 : tensorTraceNorm α X - tensorTraceNorm α Y ≤ tensorTraceNorm α (Y - X) := by
    have hadd := tensorTraceNorm_add_le hα Y (X - Y)
    rw [add_sub_cancel, ← neg_sub Y X, tensorTraceNorm_neg] at hadd
    linarith
  have habs : |tensorTraceNorm α Y - tensorTraceNorm α X| ≤ tensorTraceNorm α (Y - X) :=
    abs_sub_le_iff.mpr ⟨h1, h2⟩
  rw [Real.dist_eq]
  calc |tensorTraceNorm α Y - tensorTraceNorm α X|
      ≤ tensorTraceNorm α (Y - X) := habs
    _ ≤ C * frobeniusNorm (Y - X) := tensorTraceNorm_le_sum_sqrt_mul_frobeniusNorm hα (Y - X)
    _ ≤ (C + 1) * frobeniusNorm (Y - X) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (frobeniusNorm_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hfrob hC1
    _ = ε := mul_div_cancel₀ ε hC1.ne'

/-- **Existence of global minimizers for affine-subspace-constrained tensor nuclear norm
minimization**: for positive order `0 < d`, strictly positive mode weights `∀ k, 0 < α k`, any
observation mask `Ω`, and any target tensor `T`, there exists `M*` matching `T` on `Ω` that
minimizes `Matrix.tensorTraceNorm α` over all tensors matching `T` on `Ω`. -/
theorem exists_min_tensorTraceNorm_on_affine (hd : 0 < d) {α : Fin d → ℝ} (hα : ∀ k, 0 < α k)
    (Ω : Finset ((j : Fin d) → Fin (n j))) (T : ((j : Fin d) → Fin (n j)) → ℝ) :
    ∃ M_star : ((j : Fin d) → Fin (n j)) → ℝ,
      (∀ ξ ∈ Ω, M_star ξ = T ξ) ∧
      ∀ M : ((j : Fin d) → Fin (n j)) → ℝ,
        (∀ ξ ∈ Ω, M ξ = T ξ) → tensorTraceNorm α M_star ≤ tensorTraceNorm α M := by
  let S : Set (((j : Fin d) → Fin (n j)) → ℝ) := {M | ∀ ξ ∈ Ω, M ξ = T ξ}
  let c : ℝ := ∑ k : Fin d, α k
  have hc_pos : 0 < c := by
    let k₀ : Fin d := ⟨0, hd⟩
    exact lt_of_lt_of_le (hα k₀) (Finset.single_le_sum (fun k _ ↦ (hα k).le) (Finset.mem_univ k₀))
  let R : ℝ := tensorTraceNorm α T / c
  let K : Set (((j : Fin d) → Fin (n j)) → ℝ) := S ∩ {M | frobeniusNorm M ≤ R}
  have hT_K : T ∈ K := by
    refine ⟨fun _ _ ↦ rfl, (le_div_iff₀ hc_pos).mpr ?_⟩
    rw [mul_comm]
    exact frobeniusNorm_le_tensorTraceNorm (fun k ↦ (hα k).le) T
  have hS_closed : IsClosed S := by
    have hS_eq : S = ⋂ ξ ∈ (Ω : Set ((j : Fin d) → Fin (n j))), {M | M ξ = T ξ} := by
      ext M; simp [S]
    rw [hS_eq]
    exact isClosed_biInter fun ξ _ ↦ isClosed_eq (continuous_apply ξ) continuous_const
  have hK_closed : IsClosed K :=
    hS_closed.inter (isClosed_le continuous_frobeniusNorm continuous_const)
  have hK_bdd : Bornology.IsBounded K := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max R 0, fun M hM ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg (le_max_right R 0)]
    intro ξ
    have hle : ‖M ξ‖ ≤ frobeniusNorm M := by
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, frobeniusNorm_def, frobeniusInner_def]
      refine Real.sqrt_le_sqrt ?_
      simpa only [sq] using
        Finset.single_le_sum (fun η _ ↦ mul_self_nonneg (M η)) (Finset.mem_univ ξ)
    exact hle.trans (hM.2.trans (le_max_left R 0))
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  obtain ⟨M_star, hM_star_K, hmin⟩ :=
    hK_compact.exists_isMinOn ⟨T, hT_K⟩
      (continuous_tensorTraceNorm (n := n) fun k ↦ (hα k).le).continuousOn
  have hmin' : ∀ M ∈ K, tensorTraceNorm α M_star ≤ tensorTraceNorm α M := hmin
  refine ⟨M_star, hM_star_K.1, fun M hMS ↦ ?_⟩
  by_cases hMK : M ∈ K
  · exact hmin' M hMK
  · have hR_lt : R < frobeniusNorm M := by
      by_contra hle
      exact hMK ⟨hMS, not_lt.mp hle⟩
    have hT_le : tensorTraceNorm α T ≤ tensorTraceNorm α M := by
      calc tensorTraceNorm α T = c * R := (mul_div_cancel₀ _ hc_pos.ne').symm
        _ ≤ c * frobeniusNorm M := mul_le_mul_of_nonneg_left hR_lt.le hc_pos.le
        _ ≤ tensorTraceNorm α M := frobeniusNorm_le_tensorTraceNorm (fun k ↦ (hα k).le) M
    exact (hmin' T hT_K).trans hT_le

end TensorTraceNorm

/-! ### 3. Rectangular thin SVD and SVD-invariant normalized leverage scores -/

private lemma ofLp_finset_sum {ι 𝕜 α : Type*} [RCLike 𝕜] (s : Finset α)
    (f : α → EuclideanSpace 𝕜 ι) (i : ι) :
    (∑ a ∈ s, f a).ofLp i = ∑ a ∈ s, (f a).ofLp i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma starProjection_congr {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {S₁ S₂ : Submodule 𝕜 E} [CompleteSpace S₁] [CompleteSpace S₂]
    (h : S₁ = S₂) : S₁.starProjection = S₂.starProjection := by
  subst h; rfl

section ThinSVDLeverage

variable {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [RCLike 𝕜]

/-- **Existence of rectangular thin singular value decomposition (thin SVD)**:
every matrix `A : Matrix ι κ 𝕜` of rank `r = A.rank` admits matrices `U : Matrix ι (Fin r) 𝕜`
and `V : Matrix κ (Fin r) 𝕜` with orthonormal columns (`U.IsUnitaryCols` and `V.IsUnitaryCols`)
and strictly positive singular values `σ : Fin r → ℝ` (`∀ s, 0 < σ s`) such that
`A = U * diagonal (fun s ↦ (σ s : 𝕜)) * Vᴴ`. -/
theorem exists_thinSVD (A : Matrix ι κ 𝕜) :
    ∃ (U : Matrix ι (Fin A.rank) 𝕜) (σ : Fin A.rank → ℝ) (V : Matrix κ (Fin A.rank) 𝕜),
      U.IsUnitaryCols ∧ V.IsUnitaryCols ∧ (∀ s : Fin A.rank, 0 < σ s) ∧
        A = U * diagonal (fun s ↦ (σ s : 𝕜)) * Vᴴ := by
  classical
  let T := A.toEuclideanLin
  let n := Module.finrank 𝕜 (EuclideanSpace 𝕜 κ)
  have hrank_le : A.rank ≤ n := by
    rw [← PaperLib.Matrix.finrank_range_toEuclideanLin_eq_rank A]
    exact LinearMap.finrank_range_le T
  let idx : Fin A.rank → Fin n := fun s ↦ ⟨s.1, lt_of_lt_of_le s.2 hrank_le⟩
  let v := T.rightSingularBasis
  let u := T.leftSingularVector
  let U : Matrix ι (Fin A.rank) 𝕜 := Matrix.of fun i s ↦ (u (idx s)).ofLp i
  let V : Matrix κ (Fin A.rank) 𝕜 := Matrix.of fun j s ↦ (v (idx s)).ofLp j
  let σ : Fin A.rank → ℝ := fun s ↦ T.singularValues s.1
  have hσ_ne : ∀ s : Fin A.rank, T.singularValues s.1 ≠ 0 := by
    intro s
    have hmem : s.1 ∈ T.singularValues.support := by
      rw [T.support_singularValues, Finset.mem_range,
        PaperLib.Matrix.finrank_range_toEuclideanLin_eq_rank A]
      exact s.2
    exact Finsupp.mem_support_iff.mp hmem
  have hσ_pos : ∀ s : Fin A.rank, 0 < σ s := fun s ↦
    lt_of_le_of_ne (T.singularValues_nonneg s.1) (hσ_ne s).symm
  have hU : U.IsUnitaryCols := by
    rw [isUnitaryCols_iff]
    ext a b
    have hinner : ⟪u (idx a), u (idx b)⟫_𝕜 = (1 : Matrix (Fin A.rank) (Fin A.rank) 𝕜) a b := by
      rw [T.inner_leftSingularVector (idx a) (idx b), Matrix.one_apply]
      have hab : (idx a = idx b) ↔ (a = b) := by simp [idx, Fin.ext_iff]
      have hne : T.singularValues (idx a).1 ≠ 0 := hσ_ne a
      simp [hab, hne]
    rw [← hinner, EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [U, conjTranspose_apply, mul_comm]
  have hV : V.IsUnitaryCols := by
    rw [isUnitaryCols_iff]
    ext a b
    have hinner : ⟪v (idx a), v (idx b)⟫_𝕜 = (1 : Matrix (Fin A.rank) (Fin A.rank) 𝕜) a b := by
      rw [orthonormal_iff_ite.mp v.orthonormal, Matrix.one_apply]
      have hab : (idx a = idx b) ↔ (a = b) := by simp [idx, Fin.ext_iff]
      simp [hab]
    rw [← hinner, EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [V, conjTranspose_apply, mul_comm]
  refine ⟨U, σ, V, hU, hV, hσ_pos, ?_⟩
  ext i j
  have hTj := T.apply_eq_sum_singularValues_smul (EuclideanSpace.single j (1 : 𝕜))
  have hAij : A i j = (T (EuclideanSpace.single j (1 : 𝕜))).ofLp i := by
    simp [T, toEuclideanLin, toLpLin_apply]
  rw [hAij, hTj, ofLp_finset_sum]
  have hterm :
      (∑ t : Fin n,
        (((T.singularValues t.1 : ℝ) : 𝕜) •
          ⟪v t, EuclideanSpace.single j (1 : 𝕜)⟫_𝕜 • u t).ofLp i) =
      ∑ t : Fin n, ((T.singularValues t.1 : ℝ) : 𝕜) *
        (⟪v t, EuclideanSpace.single j (1 : 𝕜)⟫_𝕜 * (u t).ofLp i) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [PiLp.smul_apply, Algebra.smul_def]
    rfl
  rw [hterm]
  have hzero : ∀ t ∈ (Finset.univ : Finset (Fin n)),
      ((T.singularValues t.1 : ℝ) : 𝕜) *
        (⟪v t, EuclideanSpace.single j (1 : 𝕜)⟫_𝕜 * (u t).ofLp i) ≠ 0 →
      t.1 < A.rank := by
    intro t _ hne
    by_contra hlt
    have hnotmem : t.1 ∉ T.singularValues.support := by
      rw [T.support_singularValues, Finset.mem_range,
        PaperLib.Matrix.finrank_range_toEuclideanLin_eq_rank A]
      exact hlt
    have hσ0 : T.singularValues t.1 = 0 := Finsupp.notMem_support_iff.mp hnotmem
    exact hne (by simp [hσ0])
  have hsum_sub :
      (∑ t : Fin n, ((T.singularValues t.1 : ℝ) : 𝕜) *
        (⟪v t, EuclideanSpace.single j (1 : 𝕜)⟫_𝕜 * (u t).ofLp i)) =
      ∑ s : Fin A.rank, ((T.singularValues s.1 : ℝ) : 𝕜) *
        (⟪v (idx s), EuclideanSpace.single j (1 : 𝕜)⟫_𝕜 * (u (idx s)).ofLp i) := by
    rw [← Finset.sum_filter_of_ne hzero]
    refine Finset.sum_bij (fun t ht ↦ ⟨t.1, (Finset.mem_filter.mp ht).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun s _ ↦ ⟨idx s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩, rfl⟩)
      (fun t _ ↦ rfl)
  rw [hsum_sub, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hv_inner : ⟪v (idx s), EuclideanSpace.single j (1 : 𝕜)⟫_𝕜 =
      star ((v (idx s)).ofLp j) := by
    rw [EuclideanSpace.inner_single_right, one_mul, RCLike.star_def]
  rw [hv_inner, Matrix.mul_apply, Finset.sum_eq_single s
    (fun s' _ hs' ↦ by simp [diagonal_apply_ne _ hs'])
    (fun hs ↦ False.elim (hs (Finset.mem_univ s)))]
  simp only [diagonal_apply_eq, conjTranspose_apply, U, V, σ, of_apply]
  ring

private lemma isUnit_diagonal_of_ne_zero {r : Type*} [Fintype r] [DecidableEq r]
    {d : r → 𝕜} (hd : ∀ s, d s ≠ 0) : IsUnit (diagonal d) := by
  rw [isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  exact fun s _ ↦ hd s

omit [Fintype ι] in
private lemma range_toEuclideanLin_eq_of_thinSVD [DecidableEq κ] {r : Type*} [Fintype r]
    [DecidableEq r] {A : Matrix ι κ 𝕜} {U : Matrix ι r 𝕜} {S : Matrix r r 𝕜} {V : Matrix κ r 𝕜}
    (hV : V.IsUnitaryCols) (hS : IsUnit S) (hA : A = U * S * Vᴴ) :
    LinearMap.range A.toEuclideanLin = LinearMap.range U.toEuclideanLin := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [hA, Matrix.mul_assoc]
    refine ⟨(S * Vᴴ).toEuclideanLin x, ?_⟩
    simp [toEuclideanLin, toLpLin_mul_same]
  · rintro _ ⟨y, rfl⟩
    rcases hS with ⟨Su, hSu⟩
    let Sinv : Matrix r r 𝕜 := ↑(Su⁻¹)
    have hU_eq : A * (V * Sinv) = U := by
      calc A * (V * Sinv)
          = (U * S * Vᴴ) * (V * Sinv) := by rw [hA]
        _ = U * S * ((Vᴴ * V) * Sinv) := by simp only [Matrix.mul_assoc]
        _ = U * (S * Sinv) := by
            rw [isUnitaryCols_iff.mp hV, Matrix.one_mul, Matrix.mul_assoc]
        _ = U := by simp [Sinv, ← hSu]
    refine ⟨(V * Sinv).toEuclideanLin y, ?_⟩
    rw [← hU_eq]
    simp [toEuclideanLin, toLpLin_mul_same]

private lemma rank_conjTranspose_eq (A : Matrix ι κ 𝕜) : Aᴴ.rank = A.rank := by
  classical
  obtain ⟨U, σ, V, hU, hV, hσ, hfact⟩ := exists_thinSVD A
  have hAh : Aᴴ = V * (diagonal fun s : Fin A.rank ↦ (σ s : 𝕜))ᴴ * Uᴴ := by
    have h0 := congrArg conjTranspose hfact
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc] at h0
    exact h0
  have hS : IsUnit (diagonal fun s : Fin A.rank ↦ (σ s : 𝕜)) :=
    isUnit_diagonal_of_ne_zero fun s ↦ by simpa using (hσ s).ne'
  have hrange := range_toEuclideanLin_eq_of_thinSVD hU hS.star hAh
  rw [← PaperLib.Matrix.finrank_range_toEuclideanLin_eq_rank Aᴴ, hrange,
    PaperLib.Matrix.finrank_range_toEuclideanLin_eq_rank V,
    hV.rank_eq_card, Fintype.card_fin]

variable [DecidableEq ι] [DecidableEq κ]

/-- Normalized **left leverage score** of row `i : ι` of `A : Matrix ι κ 𝕜`:
`l(i) = (card ι / rank A) * ‖P_{range A} e_i‖²` (totalized to `0` when `A.rank = 0`). -/
noncomputable def leftLeverageScore (A : Matrix ι κ 𝕜) (i : ι) : ℝ :=
  ((Fintype.card ι : ℝ) / (A.rank : ℝ)) *
    ‖(LinearMap.range A.toEuclideanLin).starProjection (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2

/-- Definitional expansion of `Matrix.leftLeverageScore`. -/
theorem leftLeverageScore_def (A : Matrix ι κ 𝕜) (i : ι) :
    leftLeverageScore A i = ((Fintype.card ι : ℝ) / (A.rank : ℝ)) *
      ‖(LinearMap.range A.toEuclideanLin).starProjection
        (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2 := rfl

/-- Normalized **right leverage score** of column `j : κ` of `A : Matrix ι κ 𝕜`:
`r(j) = (card κ / rank A) * ‖P_{range Aᴴ} e_j‖² = leftLeverageScore Aᴴ j`. -/
noncomputable def rightLeverageScore (A : Matrix ι κ 𝕜) (j : κ) : ℝ :=
  leftLeverageScore Aᴴ j

/-- Definitional expansion of `Matrix.rightLeverageScore`. -/
theorem rightLeverageScore_def (A : Matrix ι κ 𝕜) (j : κ) :
    rightLeverageScore A j = leftLeverageScore Aᴴ j := rfl

@[simp, grind =]
theorem leftLeverageScore_zero (i : ι) :
    leftLeverageScore (0 : Matrix ι κ 𝕜) i = 0 := by
  simp [leftLeverageScore_def]

@[simp, grind =]
theorem rightLeverageScore_zero (j : κ) :
    rightLeverageScore (0 : Matrix ι κ 𝕜) j = 0 := by
  simp [rightLeverageScore_def]

/-- Nonnegativity of `Matrix.leftLeverageScore`. -/
theorem leftLeverageScore_nonneg (A : Matrix ι κ 𝕜) (i : ι) :
    0 ≤ leftLeverageScore A i := by
  rw [leftLeverageScore_def]
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)

/-- Nonnegativity of `Matrix.rightLeverageScore`. -/
theorem rightLeverageScore_nonneg (A : Matrix ι κ 𝕜) (j : κ) :
    0 ≤ rightLeverageScore A j :=
  leftLeverageScore_nonneg Aᴴ j

/-- Upper bound `leftLeverageScore A i ≤ card ι / rank A`. -/
theorem leftLeverageScore_le_card_div_rank (A : Matrix ι κ 𝕜) (i : ι) :
    leftLeverageScore A i ≤ (Fintype.card ι : ℝ) / (A.rank : ℝ) := by
  rw [leftLeverageScore_def]
  have h1 : ‖(LinearMap.range A.toEuclideanLin).starProjection
      (EuclideanSpace.single i (1 : 𝕜))‖ ≤ 1 :=
    ((LinearMap.range A.toEuclideanLin).norm_starProjection_apply_le _).trans_eq
      (by rw [PiLp.norm_single, norm_one])
  have hsq : ‖(LinearMap.range A.toEuclideanLin).starProjection
      (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg ((LinearMap.range A.toEuclideanLin).starProjection
      (EuclideanSpace.single i (1 : 𝕜)))]
  calc ((Fintype.card ι : ℝ) / (A.rank : ℝ)) * _
      ≤ ((Fintype.card ι : ℝ) / (A.rank : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hsq (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    _ = (Fintype.card ι : ℝ) / (A.rank : ℝ) := mul_one _

/-- Upper bound `rightLeverageScore A j ≤ card κ / rank A`. -/
theorem rightLeverageScore_le_card_div_rank (A : Matrix ι κ 𝕜) (j : κ) :
    rightLeverageScore A j ≤ (Fintype.card κ : ℝ) / (A.rank : ℝ) := by
  simpa only [rightLeverageScore_def, rank_conjTranspose_eq] using
    leftLeverageScore_le_card_div_rank Aᴴ j

/-- **SVD-basis invariance of left leverage scores**: for any thin SVD factorization
`A = U * S * Vᴴ` with `U.IsUnitaryCols`, `V.IsUnitaryCols`, and invertible `S : Matrix r r 𝕜`,
`A.rank = Fintype.card r` and `leftLeverageScore A i = (card ι / card r) * U.leverageScore i`. -/
theorem leftLeverageScore_eq_of_thinSVD {r : Type*} [Fintype r] [DecidableEq r]
    {A : Matrix ι κ 𝕜} {U : Matrix ι r 𝕜} {S : Matrix r r 𝕜} {V : Matrix κ r 𝕜}
    (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols) (hS : IsUnit S) (hA : A = U * S * Vᴴ) (i : ι) :
    leftLeverageScore A i = ((Fintype.card ι : ℝ) / (Fintype.card r : ℝ)) * U.leverageScore i := by
  have hrange := range_toEuclideanLin_eq_of_thinSVD hV hS hA
  have hrank : A.rank = Fintype.card r := by
    rw [← PaperLib.Matrix.finrank_range_toEuclideanLin_eq_rank A, hrange,
      PaperLib.Matrix.finrank_range_toEuclideanLin_eq_rank U, hU.rank_eq_card]
  have hproj :
      (LinearMap.range A.toEuclideanLin).starProjection =
        (LinearMap.range U.toEuclideanLin).starProjection :=
    starProjection_congr hrange
  rw [leftLeverageScore_def, hrank, hproj,
    ← PaperLib.Matrix.leverageScore_eq_norm_sq_starProjection hU i]

/-- **SVD-basis invariance of right leverage scores**: for any thin SVD factorization
`A = U * S * Vᴴ` with `U.IsUnitaryCols`, `V.IsUnitaryCols`, and invertible `S : Matrix r r 𝕜`,
`rightLeverageScore A j = (card κ / card r) * V.leverageScore j`. -/
theorem rightLeverageScore_eq_of_thinSVD {r : Type*} [Fintype r] [DecidableEq r]
    {A : Matrix ι κ 𝕜} {U : Matrix ι r 𝕜} {S : Matrix r r 𝕜} {V : Matrix κ r 𝕜}
    (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols) (hS : IsUnit S) (hA : A = U * S * Vᴴ) (j : κ) :
    rightLeverageScore A j = ((Fintype.card κ : ℝ) / (Fintype.card r : ℝ)) * V.leverageScore j := by
  have hAh : Aᴴ = V * Sᴴ * Uᴴ := by
    have h0 := congrArg conjTranspose hA
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc] at h0
    exact h0
  exact leftLeverageScore_eq_of_thinSVD hV hU hS.star hAh j

/-- Over `ℝ`, the `i`-th row leverage score `U.leverageScore i` equals `‖Uᵀ *ᵥ Pi.single i 1‖²`.
-/
theorem leverageScore_real_eq_norm_sq_transpose_mulVec {r : Type*} [Fintype r]
    (U : Matrix ι r ℝ) (i : ι) :
    U.leverageScore i = ‖WithLp.toLp 2 (Uᵀ *ᵥ Pi.single i (1 : ℝ))‖ ^ 2 := by
  rw [leverageScore_def, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- **Row-sum identity for left leverage scores**: for any nonzero matrix `A : Matrix ι κ 𝕜`,
`∑ i, leftLeverageScore A i = Fintype.card ι`. -/
theorem sum_leftLeverageScore {A : Matrix ι κ 𝕜} (hA : A ≠ 0) :
    ∑ i : ι, leftLeverageScore A i = (Fintype.card ι : ℝ) := by
  obtain ⟨U, σ, V, hU, hV, hσ, hfact⟩ := exists_thinSVD A
  have hr : A.rank ≠ 0 := by
    intro hr0
    apply hA
    ext i j
    rw [hfact, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    exact False.elim (Nat.not_lt_zero s.1 (hr0 ▸ s.2))
  have hS : IsUnit (diagonal fun s : Fin A.rank ↦ (σ s : 𝕜)) :=
    isUnit_diagonal_of_ne_zero fun s ↦ by simpa using (hσ s).ne'
  simp_rw [leftLeverageScore_eq_of_thinSVD hU hV hS hfact, ← Finset.mul_sum,
    sum_leverageScore_eq_card (isUnitaryCols_iff.mp hU), Fintype.card_fin]
  field_simp [Nat.cast_ne_zero.mpr hr]

/-- **Column-sum identity for right leverage scores**: for any nonzero matrix `A : Matrix ι κ 𝕜`,
`∑ j, rightLeverageScore A j = Fintype.card κ`. -/
theorem sum_rightLeverageScore {A : Matrix ι κ 𝕜} (hA : A ≠ 0) :
    ∑ j : κ, rightLeverageScore A j = (Fintype.card κ : ℝ) :=
  sum_leftLeverageScore (mt conjTranspose_eq_zero.mp hA)

/-- Element-level leverage score `ℓ(i, j) = l(i) * r(j)` of entry `(i, j)` in `A : Matrix ι κ 𝕜`.
-/
noncomputable def matrixElemLeverageScore (A : Matrix ι κ 𝕜) (i : ι) (j : κ) : ℝ :=
  leftLeverageScore A i * rightLeverageScore A j

/-- Definitional expansion of `Matrix.matrixElemLeverageScore`. -/
theorem matrixElemLeverageScore_def (A : Matrix ι κ 𝕜) (i : ι) (j : κ) :
    matrixElemLeverageScore A i j = leftLeverageScore A i * rightLeverageScore A j := rfl

/-- Nonnegativity of `Matrix.matrixElemLeverageScore`. -/
theorem matrixElemLeverageScore_nonneg (A : Matrix ι κ 𝕜) (i : ι) (j : κ) :
    0 ≤ matrixElemLeverageScore A i j :=
  mul_nonneg (leftLeverageScore_nonneg A i) (rightLeverageScore_nonneg A j)

/-- Total sum of element-level leverage scores: for any nonzero matrix `A : Matrix ι κ 𝕜`,
`∑ i, ∑ j, matrixElemLeverageScore A i j = card ι * card κ`. -/
theorem sum_matrixElemLeverageScore {A : Matrix ι κ 𝕜} (hA : A ≠ 0) :
    ∑ i : ι, ∑ j : κ, matrixElemLeverageScore A i j =
      (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) := by
  simp_rw [matrixElemLeverageScore_def, ← Finset.mul_sum, sum_rightLeverageScore hA,
    ← Finset.sum_mul, sum_leftLeverageScore hA]

/-- Mode-averaged **tensor leverage score**
`L(idx) = ∑ k : Fin d, w k * modeFold k (matrixElemLeverageScore (X k)) idx` for mode matrices
`X : (k : Fin d) → Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) 𝕜` and weights
`w : Fin d → ℝ`. -/
noncomputable def tensorLeverageScore {d : ℕ} {n : Fin d → ℕ} (w : Fin d → ℝ)
    (X : (k : Fin d) → Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) 𝕜) :
    ((j : Fin d) → Fin (n j)) → ℝ :=
  fun idx ↦ ∑ k : Fin d, w k * modeFold k (fun i rest ↦ matrixElemLeverageScore (X k) i rest) idx

/-- Definitional expansion of `Matrix.tensorLeverageScore`. -/
theorem tensorLeverageScore_def {d : ℕ} {n : Fin d → ℕ} (w : Fin d → ℝ)
    (X : (k : Fin d) → Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) 𝕜) :
    tensorLeverageScore w X =
      fun idx ↦ ∑ k : Fin d,
        w k * modeFold k (fun i rest ↦ matrixElemLeverageScore (X k) i rest) idx := rfl

/-- Entrywise evaluation of `Matrix.tensorLeverageScore`. -/
@[simp, grind =]
theorem tensorLeverageScore_apply {d : ℕ} {n : Fin d → ℕ} (w : Fin d → ℝ)
    (X : (k : Fin d) → Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) 𝕜)
    (idx : (j : Fin d) → Fin (n j)) :
    tensorLeverageScore w X idx =
      ∑ k : Fin d, w k * modeFold k (fun i rest ↦ matrixElemLeverageScore (X k) i rest) idx := rfl

/-- Nonnegativity of `Matrix.tensorLeverageScore` when all mode weights are nonnegative. -/
theorem tensorLeverageScore_nonneg {d : ℕ} {n : Fin d → ℕ} {w : Fin d → ℝ} (hw : ∀ k, 0 ≤ w k)
    (X : (k : Fin d) → Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) 𝕜)
    (idx : (j : Fin d) → Fin (n j)) :
    0 ≤ tensorLeverageScore w X idx :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (matrixElemLeverageScore_nonneg _ _ _)

/-- **Total sum identity for mode-averaged tensor leverage scores**: when `∑ k, w k = 1` and
every mode matrix `X k` is nonzero, the sum of `tensorLeverageScore w X` over the full tensor
grid equals the total number of tensor entries `∏ j : Fin d, (n j : ℝ)`. -/
theorem sum_tensorLeverageScore {d : ℕ} {n : Fin d → ℕ} {w : Fin d → ℝ}
    (hw : ∑ k : Fin d, w k = 1)
    {X : (k : Fin d) → Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) 𝕜}
    (hX : ∀ k, X k ≠ 0) :
    ∑ idx : (j : Fin d) → Fin (n j), tensorLeverageScore w X idx =
      ∏ j : Fin d, (n j : ℝ) := by
  simp_rw [tensorLeverageScore_apply]
  rw [Finset.sum_comm]
  have hmode (k : Fin d) :
      (∑ idx : (j : Fin d) → Fin (n j),
        modeFold k (fun i rest ↦ matrixElemLeverageScore (X k) i rest) idx) =
      ∏ j : Fin d, (n j : ℝ) := by
    have hsplit :
        (∑ idx : (j : Fin d) → Fin (n j),
          modeFold k (fun i rest ↦ matrixElemLeverageScore (X k) i rest) idx) =
        ∑ i : Fin (n k), ∑ rest : (j : {j : Fin d // j ≠ k}) → Fin (n j),
          matrixElemLeverageScore (X k) i rest :=
      (Fintype.sum_equiv (modeSplitEquiv n k) _
        (fun p ↦ matrixElemLeverageScore (X k) p.1 p.2) fun _ ↦ rfl).trans
        (Fintype.sum_prod_type _)
    rw [hsplit, sum_matrixElemLeverageScore (hX k), Fintype.card_fin, Fintype.card_pi]
    simp_rw [Fintype.card_fin]
    push_cast
    rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin d ↦ (n j : ℝ)) (Finset.mem_univ k)]
    congr 1
    exact (Finset.prod_subtype (Finset.univ.erase k)
      (fun j ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ j)))
      (fun j ↦ (n j : ℝ))).symm
  have hsum_k (k : Fin d) :
      (∑ idx : (j : Fin d) → Fin (n j),
        w k * modeFold k (fun i rest ↦ matrixElemLeverageScore (X k) i rest) idx) =
      w k * ∏ j : Fin d, (n j : ℝ) := by
    rw [← Finset.mul_sum, hmode k]
  simp_rw [hsum_k, ← Finset.sum_mul, hw, one_mul]

end ThinSVDLeverage

/-! ### 4. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `2 × 2 × 2` (`d = 3`, `n = fun _ ↦ 2`) rank-1 witness demonstrating joint
non-vacuity of mode folding, overlapped tensor trace norm positivity, Frobenius coercivity,
thin SVD, and total tensor leverage score `8`. -/
theorem witnessOverlappedTraceNorm222 :
    let n : Fin 3 → ℕ := fun _ ↦ 2
    let α : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let T : ((j : Fin 3) → Fin (n j)) → ℝ := outerProd (fun _ _ ↦ (1 : ℝ))
    (∀ k : Fin 3, modeFold k (modeUnfold k T) = T) ∧
    frobeniusNorm T = Real.sqrt 8 ∧
    frobeniusNorm T ≤ tensorTraceNorm α T ∧
    (∑ idx : (j : Fin 3) → Fin (n j),
      tensorLeverageScore α (fun k ↦ modeUnfold k T) idx) = 8 := by
  intro n α T
  have hT_ne : ∀ k : Fin 3, modeUnfold k T ≠ 0 := by
    intro k h0
    have hT0 : T = 0 := by rw [← modeFold_modeUnfold k T, h0, modeFold_zero]
    have h1 := congr_fun hT0 (fun _ ↦ (0 : Fin 2))
    simp [T, outerProd_apply] at h1
  have hfrob : frobeniusNorm T = Real.sqrt 8 := by
    rw [frobeniusNorm_def, frobeniusInner_def]
    congr 1
    have hsum : (∑ idx : (j : Fin 3) → Fin (n j), T idx * T idx) =
        ∑ _idx : (j : Fin 3) → Fin (n j), (1 : ℝ) :=
      Finset.sum_congr rfl fun idx _ ↦ by simp [T, outerProd_apply]
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_pi]
    simp [n]
  refine ⟨fun k ↦ modeFold_modeUnfold k T, hfrob, ?_, ?_⟩
  · have hsum_α : ∑ k : Fin 3, α k = 1 := by simp [α]
    simpa [hsum_α] using
      frobeniusNorm_le_tensorTraceNorm (n := n) (α := α) (fun _ ↦ by norm_num) T
  · have hsum_α : ∑ k : Fin 3, α k = 1 := by simp [α]
    rw [sum_tensorLeverageScore (n := n) hsum_α hT_ne]
    simp [n]
    norm_num

/-- Sharpness counterexample for order `d = 0`: when `d = 0`, `tensorTraceNorm α X = 0` for the
nonzero scalar tensor `X = fun _ ↦ 1`, showing `0 < d` is necessary in
`Matrix.tensorTraceNorm_eq_zero_iff`. -/
theorem not_tensorTraceNorm_eq_zero_iff_dim_zero :
    let n : Fin 0 → ℕ := Fin.elim0
    let α : Fin 0 → ℝ := Fin.elim0
    let X : ((j : Fin 0) → Fin (n j)) → ℝ := fun _ ↦ 1
    X ≠ 0 ∧ tensorTraceNorm α X = 0 := by
  intro n α X
  refine ⟨fun h ↦ ?_, by simp [tensorTraceNorm_def]⟩
  have h0 := congr_fun h (fun j ↦ Fin.elim0 j)
  simp [X] at h0

/-- Sharpness counterexample for vanishing mode weight: on `2 × 2` matrices (`d = 2`), if
`α = ![1, 0]` (`α 1 = 0`), then there exists a nonzero tensor with
`α 1 * (modeUnfold 1 X).kyFanTraceNorm = 0 < (modeUnfold 1 X).kyFanTraceNorm`, showing strict
positivity `∀ k, 0 < α k` is required to control all mode unfoldings. -/
theorem exists_ne_zero_mode_unweighted_of_weight_zero :
    let n : Fin 2 → ℕ := fun _ ↦ 2
    let α : Fin 2 → ℝ := ![1, 0]
    let X : ((j : Fin 2) → Fin (n j)) → ℝ := outerProd (fun _ _ ↦ (1 : ℝ))
    X ≠ 0 ∧ α 1 * (modeUnfold 1 X).kyFanTraceNorm = 0 ∧ 0 < (modeUnfold 1 X).kyFanTraceNorm := by
  intro n α X
  have hX_ne : X ≠ 0 := fun h ↦ by
    have h0 := congr_fun h (fun _ ↦ (0 : Fin 2))
    simp [X, outerProd_apply] at h0
  have hunf_ne : modeUnfold 1 X ≠ 0 := fun h ↦
    hX_ne (by rw [← modeFold_modeUnfold 1 X, h, modeFold_zero])
  exact ⟨hX_ne, by simp [α], traceNorm_pos_iff_ne_zero.mpr hunf_ne⟩

end Witnesses

end Matrix
