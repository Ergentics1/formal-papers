module

public import PaperLib.Optimization.RobustControl.DiscreteLFTRealization
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Quadratic Stability, Kalman Reduction, and Constant-Contraction Series for Discrete LFTs

Quadratic stability (`DiscreteLFT.IsStable`), stability preservation under blockwise Kalman
reduction, and constant-contraction well-posedness and series expansions for discrete-time
multidimensional linear fractional transformations (`DiscreteLFT`), following Beck (1999) and
Ball–Groenewald–Malakorn (2005).

All declarations are proved under standard Lean axioms.
-/

public section

open scoped Matrix Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace RobustControl

universe u₁ u₂ u₃ u₄ u₅ u₆

/-! ### 1. Blockwise quadratic stability and invariances -/

section QuadraticStability

variable {ι : Type u₁} {S : ι → Type u₂} {U : Type u₃} {Y : Type u₄}

private lemma blockDiagonal'_isHermitian_of_forall [DecidableEq ι]
    {P : ∀ i, Matrix (S i) (S i) ℝ}
    (hP : ∀ i, (P i).IsHermitian) : (Matrix.blockDiagonal' P).IsHermitian := by
  change (Matrix.blockDiagonal' P)ᴴ = Matrix.blockDiagonal' P
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.blockDiagonal'_transpose]
  congr 1
  funext i
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hP i

private lemma star_eq_self_real {α : Type*} (x : α → ℝ) : star x = x := rfl

private lemma posDef_transpose_mul_mul_of_mul_eq_one
    {m n : Type*} [Fintype m] [Finite n] [DecidableEq n]
    {P : Matrix m m ℝ} (hP : P.PosDef)
    {A : Matrix m n ℝ} {B : Matrix n m ℝ} (hBA : B * A = 1) :
    (Aᵀ * P * A).PosDef := by
  have _ : Fintype n := Fintype.ofFinite n
  classical
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · change (Aᵀ * P * A)ᴴ = Aᵀ * P * A
    have hPt : Pᵀ = P := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hP.isHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hPt, Matrix.mul_assoc]
  · have hAx : A *ᵥ x ≠ 0 := fun hz ↦ hx <| by
      calc x = 1 *ᵥ x := (Matrix.one_mulVec x).symm
        _ = (B * A) *ᵥ x := by rw [hBA]
        _ = B *ᵥ (A *ᵥ x) := (Matrix.mulVec_mulVec x B A).symm
        _ = 0 := by rw [hz, Matrix.mulVec_zero]
    have hpos := hP.dotProduct_mulVec_pos hAx
    rw [star_eq_self_real, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simpa [star_eq_self_real] using hpos

private lemma opNorm_lt_one_of_posDef_one_sub_transpose_mul
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (h : (1 - Aᵀ * A).PosDef) : ‖A‖ < 1 := by
  by_cases hn : IsEmpty n
  · have : A = 0 := Matrix.ext fun i _ ↦ hn.elim i
    simp [this]
  · rw [not_isEmpty_iff] at hn
    let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
    have hne : (Metric.sphere (0 : EuclideanSpace ℝ n) 1).Nonempty :=
      ⟨EuclideanSpace.single (Classical.arbitrary n) 1, by simp⟩
    obtain ⟨x₀, hx₀S, hx₀max⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ n) 1).exists_isMaxOn
        hne T.continuous.norm.continuousOn
    have hx₀_norm : ‖x₀‖ = 1 := by simpa using hx₀S
    have hx₀_ne : x₀.ofLp ≠ 0 := fun hz ↦ by
      have : x₀ = 0 := by ext i; exact congrFun hz i
      simp [this] at hx₀_norm
    have hq : star x₀.ofLp ⬝ᵥ ((1 - Aᵀ * A) *ᵥ x₀.ofLp) = ‖x₀‖ ^ 2 - ‖T x₀‖ ^ 2 := by
      have h1 : x₀.ofLp ⬝ᵥ x₀.ofLp = ‖x₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq x₀]; simp [dotProduct, sq]
      have h2 : (A *ᵥ x₀.ofLp) ⬝ᵥ (A *ᵥ x₀.ofLp) = ‖T x₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq (T x₀)]; simp [T, dotProduct, sq]
      rw [star_eq_self_real, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, h1,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, h2]
    have hpos := h.dotProduct_mulVec_pos hx₀_ne
    rw [hq, hx₀_norm, one_pow, sub_pos] at hpos
    have hT_lt : ‖T x₀‖ < 1 := by nlinarith [norm_nonneg (T x₀)]
    have hbound : ‖T‖ ≤ ‖T x₀‖ :=
      ContinuousLinearMap.opNorm_le_bound T (norm_nonneg _) fun y ↦ by
        by_cases hy : y = 0
        · simp [hy]
        · have hyS : (‖y‖⁻¹ • y) ∈ Metric.sphere (0 : EuclideanSpace ℝ n) 1 := by
            simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
          have hle : ‖T (‖y‖⁻¹ • y)‖ ≤ ‖T x₀‖ := hx₀max hyS
          rw [map_smul, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y))] at hle
          exact ((inv_mul_le_iff₀ (norm_pos_iff.mpr hy)).mp hle).trans_eq (mul_comm _ _)
    exact hbound.trans_lt (by simpa [T, Matrix.l2_opNorm_toEuclideanCLM] using hT_lt)

private lemma blockDiagonal'_isIso_rels
    {S₁ : ι → Type*} {S₂ : ι → Type*}
    [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S₁ i)] [∀ i, DecidableEq (S₁ i)]
    [∀ i, Fintype (S₂ i)] [∀ i, DecidableEq (S₂ i)]
    {N₁ : DiscreteLFT ι S₁ U Y ℝ} {N₂ : DiscreteLFT ι S₂ U Y ℝ}
    (T : ∀ i, Matrix (S₂ i) (S₁ i) ℝ) (Tinv : ∀ i, Matrix (S₁ i) (S₂ i) ℝ)
    (hL : ∀ i, Tinv i * T i = 1) (hR : ∀ i, T i * Tinv i = 1)
    (hA : ∀ i j, T i * N₁.blockA i j = N₂.blockA i j * T j)
    (hB : ∀ j, T j * N₁.blockB j = N₂.blockB j)
    (hC : ∀ i, N₁.blockC i = N₂.blockC i * T i) :
    Matrix.blockDiagonal' Tinv * Matrix.blockDiagonal' T = 1 ∧
      Matrix.blockDiagonal' T * Matrix.blockDiagonal' Tinv = 1 ∧
      Matrix.blockDiagonal' T * N₁.A = N₂.A * Matrix.blockDiagonal' T ∧
      Matrix.blockDiagonal' T * N₁.B = N₂.B ∧
      N₁.C = N₂.C * Matrix.blockDiagonal' T := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.blockDiagonal'_mul]; simp only [hL]; exact Matrix.blockDiagonal'_one
  · rw [← Matrix.blockDiagonal'_mul]; simp only [hR]; exact Matrix.blockDiagonal'_one
  · ext ⟨i, a⟩ ⟨j, b⟩
    simpa [Matrix.mul_apply, Matrix.blockDiagonal'_apply, Fintype.sum_sigma,
      DiscreteLFT.blockA_apply] using congrFun (congrFun (hA i j) a) b
  · ext ⟨i, a⟩ u
    simpa [Matrix.mul_apply, Matrix.blockDiagonal'_apply, Fintype.sum_sigma,
      DiscreteLFT.blockB_apply] using congrFun (congrFun (hB i) a) u
  · ext y ⟨i, a⟩
    simpa [Matrix.mul_apply, Matrix.blockDiagonal'_apply, Fintype.sum_sigma,
      DiscreteLFT.blockC_apply] using congrFun (congrFun (hC i) y) a

/-- A discrete LFT realization `M` over `ℝ` is *blockwise quadratically stable* if there exists a
family of positive-definite block matrices `P i` such that
`blockDiagonal' P - M.Aᵀ * blockDiagonal' P * M.A` is positive definite. -/
def DiscreteLFT.IsStable [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S i)]
    (M : DiscreteLFT ι S U Y ℝ) : Prop :=
  ∃ P : ∀ i, Matrix (S i) (S i) ℝ,
    (∀ i, (P i).PosDef) ∧
      (Matrix.blockDiagonal' P - M.Aᵀ * Matrix.blockDiagonal' P * M.A).PosDef

theorem DiscreteLFT.isStable_def [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S i)]
    (M : DiscreteLFT ι S U Y ℝ) :
    M.IsStable =
      ∃ P : ∀ i, Matrix (S i) (S i) ℝ,
        (∀ i, (P i).PosDef) ∧
          (Matrix.blockDiagonal' P - M.Aᵀ * Matrix.blockDiagonal' P * M.A).PosDef := by
  rfl

@[simp]
lemma DiscreteLFT.isStable_iff [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S i)]
    (M : DiscreteLFT ι S U Y ℝ) :
    M.IsStable ↔
      ∃ P : ∀ i, Matrix (S i) (S i) ℝ,
        (∀ i, (P i).PosDef) ∧
          (Matrix.blockDiagonal' P - M.Aᵀ * Matrix.blockDiagonal' P * M.A).PosDef := by
  rfl

/-- Quadratic-form characterization of blockwise quadratic stability. -/
theorem DiscreteLFT.isStable_iff_forall_dotProduct_lt [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S i)]
    (M : DiscreteLFT ι S U Y ℝ) :
    M.IsStable ↔
      ∃ P : ∀ i, Matrix (S i) (S i) ℝ,
        (∀ i, (P i).PosDef) ∧
          ∀ x : (Σ i, S i) → ℝ, x ≠ 0 →
            (M.A *ᵥ x) ⬝ᵥ (Matrix.blockDiagonal' P *ᵥ (M.A *ᵥ x)) <
              x ⬝ᵥ (Matrix.blockDiagonal' P *ᵥ x) := by
  rw [DiscreteLFT.isStable_iff]
  refine exists_congr fun P ↦ and_congr_right fun hP ↦ ?_
  have hPherm : (Matrix.blockDiagonal' P).IsHermitian :=
    blockDiagonal'_isHermitian_of_forall fun i ↦ (hP i).isHermitian
  have hquad_herm :
      (Matrix.blockDiagonal' P - M.Aᵀ * Matrix.blockDiagonal' P * M.A).IsHermitian :=
    hPherm.sub (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_mul M.A hPherm)
  have hquad_eq : ∀ x : (Σ i, S i) → ℝ,
      star x ⬝ᵥ ((Matrix.blockDiagonal' P - M.Aᵀ * Matrix.blockDiagonal' P * M.A) *ᵥ x) =
        x ⬝ᵥ (Matrix.blockDiagonal' P *ᵥ x) -
          (M.A *ᵥ x) ⬝ᵥ (Matrix.blockDiagonal' P *ᵥ (M.A *ᵥ x)) := fun x ↦ by
    rw [star_eq_self_real, Matrix.sub_mulVec, dotProduct_sub, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x M.Aᵀ,
      Matrix.vecMul_transpose]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ x hx ↦ ?_, fun hlt ↦ ⟨hquad_herm, fun x hx ↦ ?_⟩⟩
  · have h0 := hpos hx; rwa [hquad_eq x, sub_pos] at h0
  · rw [hquad_eq x, sub_pos]; exact hlt x hx

private lemma isStable_of_isIso
    {S₁ : ι → Type*} {S₂ : ι → Type*}
    [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S₁ i)] [∀ i, DecidableEq (S₁ i)]
    [∀ i, Fintype (S₂ i)] [∀ i, DecidableEq (S₂ i)]
    {N₁ : DiscreteLFT ι S₁ U Y ℝ} {N₂ : DiscreteLFT ι S₂ U Y ℝ}
    (hiso : N₁.IsIso N₂) (hS : N₁.IsStable) : N₂.IsStable := by
  rcases (N₁.isIso_iff N₂).mp hiso with ⟨T, Tinv, hL, hR, hA, hB, hC, _⟩
  rcases hS with ⟨P, hP, hLMI⟩
  obtain ⟨hLR, hRL, hTA, _, _⟩ := blockDiagonal'_isIso_rels T Tinv hL hR hA hB hC
  let P₂ : ∀ i, Matrix (S₂ i) (S₂ i) ℝ := fun i ↦ (Tinv i)ᵀ * P i * Tinv i
  have hTinv_A : Matrix.blockDiagonal' Tinv * N₂.A = N₁.A * Matrix.blockDiagonal' Tinv := by
    rw [← Matrix.mul_one N₂.A, ← hRL, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc (Matrix.blockDiagonal' Tinv) N₂.A, ← hTA,
      ← Matrix.mul_assoc, hLR, Matrix.one_mul]
  have hAt : N₂.Aᵀ * (Matrix.blockDiagonal' Tinv)ᵀ = (Matrix.blockDiagonal' Tinv)ᵀ * N₁.Aᵀ := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hTinv_A
  have hP₂_blk : Matrix.blockDiagonal' P₂ =
      (Matrix.blockDiagonal' Tinv)ᵀ * Matrix.blockDiagonal' P * Matrix.blockDiagonal' Tinv := by
    rw [Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
  have heq :
      Matrix.blockDiagonal' P₂ - N₂.Aᵀ * Matrix.blockDiagonal' P₂ * N₂.A =
        (Matrix.blockDiagonal' Tinv)ᵀ *
          (Matrix.blockDiagonal' P - N₁.Aᵀ * Matrix.blockDiagonal' P * N₁.A) *
          Matrix.blockDiagonal' Tinv := by
    rw [hP₂_blk, Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc N₂.Aᵀ, hAt, Matrix.mul_assoc, hTinv_A]
  exact ⟨P₂, fun i ↦ posDef_transpose_mul_mul_of_mul_eq_one (hP i) (hR i),
    heq ▸ posDef_transpose_mul_mul_of_mul_eq_one hLMI hRL⟩

/-- Blockwise isomorphism preserves `IsStable`. -/
theorem DiscreteLFT.IsIso.isStable_iff
    {S₁ : ι → Type u₂} {S₂ : ι → Type u₆}
    [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S₁ i)] [∀ i, DecidableEq (S₁ i)]
    [∀ i, Fintype (S₂ i)] [∀ i, DecidableEq (S₂ i)]
    {M₁ : DiscreteLFT ι S₁ U Y ℝ} {M₂ : DiscreteLFT ι S₂ U Y ℝ}
    (h : M₁.IsIso M₂) : M₁.IsStable ↔ M₂.IsStable :=
  ⟨isStable_of_isIso h, isStable_of_isIso (DiscreteLFT.isIso_symm h)⟩

/-- Alias of `DiscreteLFT.IsIso.isStable_iff` in dot-notation on `IsStable`. -/
theorem DiscreteLFT.IsStable.isStable_iff_of_isIso
    {S₁ : ι → Type u₂} {S₂ : ι → Type u₆}
    [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S₁ i)] [∀ i, DecidableEq (S₁ i)]
    [∀ i, Fintype (S₂ i)] [∀ i, DecidableEq (S₂ i)]
    {M₁ : DiscreteLFT ι S₁ U Y ℝ} {M₂ : DiscreteLFT ι S₂ U Y ℝ}
    (_hS : M₁.IsStable) (hiso : M₁.IsIso M₂) : M₁.IsStable ↔ M₂.IsStable :=
  hiso.isStable_iff

/-- State-space reindexing preserves `IsStable`. -/
theorem DiscreteLFT.isStable_reindex_iff
    {S₁ : ι → Type u₂} {S₂ : ι → Type u₆}
    [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S₁ i)]
    [∀ i, Fintype (S₂ i)]
    (M : DiscreteLFT ι S₁ U Y ℝ) (e : ∀ i, S₁ i ≃ S₂ i) :
    (M.reindex e).IsStable ↔ M.IsStable := by
  classical
  exact (M.isIso_reindex e).isStable_iff.symm

/-- Right Kronecker lifting preserves `IsStable`. -/
theorem DiscreteLFT.IsStable.kronRight [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S i)]
    {M : DiscreteLFT ι S U Y ℝ} (hS : M.IsStable)
    (W : Type*) [Fintype W] [DecidableEq W] :
    (M.kronRight W).IsStable := by
  rcases hS with ⟨P, hP, hLMI⟩
  let e : (Σ i, S i × W) ≃ (Σ i, S i) × W :=
    { toFun := fun p ↦ (⟨p.1, p.2.1⟩, p.2.2)
      invFun := fun q ↦ ⟨q.1.1, (q.1.2, q.2)⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let PK : ∀ i, Matrix (S i × W) (S i × W) ℝ := fun i ↦ P i ⊗ₖ (1 : Matrix W W ℝ)
  have hPK_blk : Matrix.blockDiagonal' PK =
      (Matrix.blockDiagonal' P ⊗ₖ (1 : Matrix W W ℝ)).submatrix e e := by
    ext ⟨i, a, w₁⟩ ⟨j, b, w₂⟩
    by_cases hij : i = j
    · subst hij; simp [PK, e, Matrix.blockDiagonal'_apply_eq]
    · simp [PK, e, Matrix.blockDiagonal'_apply_ne _ _ _ hij]
  have hA_kron : (M.kronRight W).A = (M.A ⊗ₖ (1 : Matrix W W ℝ)).submatrix e e := by
    ext ⟨i, a, w₁⟩ ⟨j, b, w₂⟩; simp [DiscreteLFT.kronRight_A, e]
  have hprod :
      (M.A ⊗ₖ (1 : Matrix W W ℝ))ᵀ * (Matrix.blockDiagonal' P ⊗ₖ (1 : Matrix W W ℝ)) *
          (M.A ⊗ₖ (1 : Matrix W W ℝ)) =
        (M.Aᵀ * Matrix.blockDiagonal' P * M.A) ⊗ₖ (1 : Matrix W W ℝ) := by
    rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hsub :
      Matrix.blockDiagonal' PK -
          (M.kronRight W).Aᵀ * Matrix.blockDiagonal' PK * (M.kronRight W).A =
        ((Matrix.blockDiagonal' P - M.Aᵀ * Matrix.blockDiagonal' P * M.A) ⊗ₖ
          (1 : Matrix W W ℝ)).submatrix e e := by
    rw [hPK_blk, hA_kron, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, hprod]
    ext ⟨p, w₁⟩ ⟨q, w₂⟩; simp [Matrix.submatrix_apply, sub_mul]
  exact ⟨PK, fun i ↦ (hP i).kronecker Matrix.PosDef.one,
    hsub ▸ (hLMI.kronecker Matrix.PosDef.one).submatrix e.injective⟩

/-- Any discrete LFT realization with `‖M.A‖ < 1` is blockwise quadratically stable. -/
theorem DiscreteLFT.isStable_of_opNorm_lt_one [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (M : DiscreteLFT ι S U Y ℝ) (hA : ‖M.A‖ < 1) : M.IsStable := by
  refine ⟨fun _ ↦ 1, fun _ ↦ Matrix.PosDef.one, ?_⟩
  rw [show (fun _ : ι ↦ (1 : Matrix (S _) (S _) ℝ)) = 1 from rfl,
    Matrix.blockDiagonal'_one, Matrix.mul_one]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · change (1 - M.Aᵀ * M.A)ᴴ = 1 - M.Aᵀ * M.A
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose]
  · let xe : EuclideanSpace ℝ (Σ i, S i) := WithLp.toLp 2 x
    let ye : EuclideanSpace ℝ (Σ i, S i) := (EuclideanSpace.equiv (Σ i, S i) ℝ).symm (M.A *ᵥ x)
    have hxe_ne : xe ≠ 0 := fun h ↦ hx (funext fun p ↦ congrFun (congrArg WithLp.ofLp h) p)
    have hnorm_lt : ‖ye‖ < ‖xe‖ :=
      (M.A.l2_opNorm_mulVec xe).trans_lt
        (by simpa using mul_lt_mul_of_pos_right hA (norm_pos_iff.mpr hxe_ne))
    have hsq_lt : ‖ye‖ ^ 2 < ‖xe‖ ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg ye]) hnorm_lt
    have h1 : x ⬝ᵥ x = ‖xe‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq xe]; simp [xe, dotProduct, sq]
    have h2 : (M.A *ᵥ x) ⬝ᵥ (M.A *ᵥ x) = ‖ye‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq ye]; simp [ye, dotProduct, sq]
    rw [star_eq_self_real, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, h1, h2, sub_pos]
    exact hsq_lt

/-- Scaling `(A, B, C, D)` to `(c • A, B, c • C, D)` produces a stable realization whenever
`‖c • M.A‖ < 1`. -/
theorem DiscreteLFT.isStable_scaled_of_norm_lt_one [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (M : DiscreteLFT ι S U Y ℝ) (c : ℝ) (hc : ‖c • M.A‖ < 1) :
    ({ A := c • M.A, B := M.B, C := c • M.C, D := M.D } :
      DiscreteLFT ι S U Y ℝ).IsStable :=
  DiscreteLFT.isStable_of_opNorm_lt_one _ hc

/-- Scaling `(A, B, C, D)` to `(c • A, B, c • C, D)` for `0 ≤ c` with `c * ‖M.A‖ < 1` gives
stability. -/
theorem DiscreteLFT.isStable_scaled_of_nonneg_mul_lt_one [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (M : DiscreteLFT ι S U Y ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hc : c * ‖M.A‖ < 1) :
    ({ A := c • M.A, B := M.B, C := c • M.C, D := M.D } :
      DiscreteLFT ι S U Y ℝ).IsStable :=
  M.isStable_scaled_of_norm_lt_one c (by rwa [norm_smul, Real.norm_of_nonneg hc0])

end QuadraticStability

/-! ### 2. Preservation of stability under Kalman reduction -/

section KalmanStability

variable {ι : Type u₁} {S : ι → Type u₂} {U : Type u₃} {Y : Type u₄}

private lemma blockDiagonal'_mul_mul_blockDiagonal'_blockA
    [DecidableEq ι] [Fintype ι] [∀ i, Fintype (S i)]
    (D : ∀ i, Matrix (S i) (S i) ℝ) (X : Matrix (Σ i, S i) (Σ i, S i) ℝ)
    (E : ∀ i, Matrix (S i) (S i) ℝ) (i j : ι) :
    Matrix.of (fun a b ↦ (Matrix.blockDiagonal' D * X * Matrix.blockDiagonal' E) ⟨i, a⟩ ⟨j, b⟩) =
      D i * Matrix.of (fun a b ↦ X ⟨i, a⟩ ⟨j, b⟩) * E j := by
  classical
  ext a b
  simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sigma, Matrix.blockDiagonal'_apply]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceDIte]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · intro k _ hkj; exact Finset.sum_eq_zero fun d _ ↦ by simp [hkj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private lemma exists_sqrt_conj_lt_one_of_stable
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    {M : DiscreteLFT ι S U Y ℝ} (hS : M.IsStable) :
    ∃ C : ∀ i, Matrix (S i) (S i) ℝ,
      (∀ i, IsUnit (C i) ∧ (C i)ᵀ = C i) ∧
      IsUnit (Matrix.blockDiagonal' C) ∧
      (Matrix.blockDiagonal' C)ᵀ = Matrix.blockDiagonal' C ∧
      (Matrix.blockDiagonal' C)⁻¹ = Matrix.blockDiagonal' (fun i ↦ (C i)⁻¹) ∧
      ‖Matrix.blockDiagonal' C * M.A * (Matrix.blockDiagonal' C)⁻¹‖ < 1 := by
  rcases hS with ⟨P, hP, hLMI⟩
  let C : ∀ i, Matrix (S i) (S i) ℝ := fun i ↦ CFC.sqrt (P i)
  have hCsq : ∀ i, C i * C i = P i :=
    fun i ↦ CFC.sqrt_mul_sqrt_self (P i) (hP i).posSemidef.nonneg
  have hCT : ∀ i, (C i)ᵀ = C i := fun i ↦ by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (P i))).isHermitian.eq
  have hCdet : ∀ i, IsUnit (C i).det := fun i ↦ isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have hpos := (hP i).det_pos
    rw [← hCsq i, Matrix.det_mul, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  let Cblk := Matrix.blockDiagonal' C
  let Cinv := Matrix.blockDiagonal' (fun i ↦ (C i)⁻¹)
  have hCblkL : Cinv * Cblk = 1 := by
    rw [← Matrix.blockDiagonal'_mul]
    simp only [fun i ↦ Matrix.nonsing_inv_mul (C i) (hCdet i)]
    exact Matrix.blockDiagonal'_one
  have hCblkR : Cblk * Cinv = 1 := by
    rw [← Matrix.blockDiagonal'_mul]
    simp only [fun i ↦ Matrix.mul_nonsing_inv (C i) (hCdet i)]
    exact Matrix.blockDiagonal'_one
  have hCblk_inv : Cblk⁻¹ = Cinv := Matrix.inv_eq_right_inv hCblkR
  have hCblkT : Cblkᵀ = Cblk := by
    rw [Matrix.blockDiagonal'_transpose]; congr 1; funext i; exact hCT i
  have hCinvT : Cinvᵀ = Cinv := by
    rw [Matrix.blockDiagonal'_transpose]; congr 1; funext i
    rw [Matrix.transpose_nonsing_inv, hCT i]
  have hCsq_blk : Cblk * Cblk = Matrix.blockDiagonal' P := by
    rw [← Matrix.blockDiagonal'_mul]; congr 1; funext i; exact hCsq i
  have hLMI_conj : (1 - (Cblk * M.A * Cinv)ᵀ * (Cblk * M.A * Cinv)).PosDef := by
    have hone : (1 : Matrix (Σ i, S i) (Σ i, S i) ℝ) =
        Cinvᵀ * Matrix.blockDiagonal' P * Cinv := by
      calc (1 : Matrix (Σ i, S i) (Σ i, S i) ℝ)
          = Cinv * Cblk := hCblkL.symm
        _ = Cinv * ((Cblk * Cblk) * Cinv) := by
            rw [Matrix.mul_assoc Cblk Cblk Cinv, hCblkR, Matrix.mul_one]
        _ = Cinvᵀ * Matrix.blockDiagonal' P * Cinv := by
            rw [hCinvT, hCsq_blk, ← Matrix.mul_assoc]
    have hAt : (Cblk * M.A * Cinv)ᵀ * (Cblk * M.A * Cinv) =
        Cinvᵀ * (M.Aᵀ * Matrix.blockDiagonal' P * M.A) * Cinv := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hCblkT]
      simp only [Matrix.mul_assoc, ← hCsq_blk]
    have heq : 1 - (Cblk * M.A * Cinv)ᵀ * (Cblk * M.A * Cinv) =
        Cinvᵀ * (Matrix.blockDiagonal' P - M.Aᵀ * Matrix.blockDiagonal' P * M.A) * Cinv := by
      rw [hone, hAt, Matrix.mul_sub, Matrix.sub_mul]
    exact heq ▸ posDef_transpose_mul_mul_of_mul_eq_one hLMI hCblkR
  exact ⟨C, fun i ↦ ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (hCdet i), hCT i⟩,
    ⟨⟨Cblk, Cinv, hCblkR, hCblkL⟩, rfl⟩, hCblkT, hCblk_inv,
    hCblk_inv ▸ opNorm_lt_one_of_posDef_one_sub_transpose_mul hLMI_conj⟩

private lemma toLp_repr_symm_eq_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℕ} (b : OrthonormalBasis (Fin r) ℝ E) (z : Fin r → ℝ) :
    b.repr.symm (WithLp.toLp 2 z) = ∑ c : Fin r, z c • b c := by
  apply b.repr.injective
  simp only [LinearIsometryEquiv.apply_symm_apply, map_sum, map_smul, OrthonormalBasis.repr_self]
  ext d; simp [EuclideanSpace.single, Pi.single_apply]

private lemma reachWord_mem_reach [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)]
    [∀ i, DecidableEq (S i)] [Fintype U] (M : DiscreteLFT ι S U Y ℝ) (w : List ι) (j : ι)
    (u : U → ℝ) : M.reachWord w j *ᵥ u ∈ M.reachSubmodule j := by
  rw [DiscreteLFT.reachSubmodule_def]; exact Submodule.mem_iSup_of_mem w ⟨u, rfl⟩

private lemma map_blockA_reach_le [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)]
    [∀ i, DecidableEq (S i)] [Fintype U] (M : DiscreteLFT ι S U Y ℝ) (j k : ι) :
    Submodule.map (M.blockA j k).mulVecLin (M.reachSubmodule k) ≤ M.reachSubmodule j := by
  rw [DiscreteLFT.reachSubmodule_def, Submodule.map_iSup]
  refine iSup_le fun w ↦ ?_
  rw [← LinearMap.range_comp, ← Matrix.mulVecLin_mul, ← M.reachWord_append_singleton w k j,
    DiscreteLFT.reachSubmodule_def]
  exact le_iSup (fun v ↦ LinearMap.range (M.reachWord v j).mulVecLin) (w ++ [k])

private lemma map_blockA_unobs_le [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)]
    [∀ i, DecidableEq (S i)] (M : DiscreteLFT ι S U Y ℝ) (k i : ι) :
    Submodule.map (M.blockA k i).mulVecLin (M.unobsSubmodule i) ≤ M.unobsSubmodule k := by
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, M.mem_unobsSubmodule_iff] at hx
  rw [M.mem_unobsSubmodule_iff]
  intro w; change M.obsWord k w *ᵥ (M.blockA k i *ᵥ x) = 0
  rw [Matrix.mulVec_mulVec, ← M.obsWord_cons i k w]; exact hx (k :: w)

private lemma reachSub_induction [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)]
    [∀ i, DecidableEq (S i)] [Fintype U] (M : DiscreteLFT ι S U Y ℝ) (j : ι)
    {P : (S j → ℝ) → Prop} (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (c : ℝ) a, P a → P (c • a))
    (hgen : ∀ (w : List ι) (u : U → ℝ), P (M.reachWord w j *ᵥ u))
    {x : S j → ℝ} (hx : x ∈ M.reachSubmodule j) : P x :=
  (show M.reachSubmodule j ≤
      { carrier := { y | P y }, zero_mem' := h0, add_mem' := fun ha hb ↦ hadd _ _ ha hb,
        smul_mem' := fun c _ ha ↦ hsmul c _ ha } by
    rw [DiscreteLFT.reachSubmodule_def]; exact iSup_le fun w _ ⟨u, hu⟩ ↦ hu ▸ hgen w u) hx

private lemma exists_minimal_stable_of_opNorm_lt_one
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [Fintype U] (M : DiscreteLFT ι S U Y ℝ) (hnorm : ‖M.A‖ < 1) :
    ∃ (r : ι → ℕ) (M_red : DiscreteLFT ι (fun i ↦ Fin (r i)) U Y ℝ),
      M_red.IsReachable ∧ M_red.IsObservable ∧ M_red.IsMinimal ∧ M_red.IsStable ∧
        M_red.formalIO = M.formalIO ∧ ∀ i, r i ≤ Fintype.card (S i) := by
  classical
  let E : ι → Type u₂ := fun i ↦ EuclideanSpace ℝ (S i)
  let toFunE : ∀ i, E i →ₗ[ℝ] (S i → ℝ) := fun i ↦ (EuclideanSpace.equiv (S i) ℝ).toLinearMap
  let Rsub : ∀ i, Submodule ℝ (E i) := fun i ↦ (M.reachSubmodule i).comap (toFunE i)
  let Usub : ∀ i, Submodule ℝ (E i) := fun i ↦ (M.unobsSubmodule i).comap (toFunE i)
  let Ksub : ∀ i, Submodule ℝ (E i) := fun i ↦ Rsub i ⊓ Usub i
  let W : ∀ i, Submodule ℝ (E i) := fun i ↦ Rsub i ⊓ (Ksub i)ᗮ
  have hKproj : ∀ i, (Ksub i).HasOrthogonalProjection := fun i ↦
    let _ := (Ksub i).isComplete_of_finiteDimensional.completeSpace_coe
    Submodule.HasOrthogonalProjection.ofCompleteSpace (Ksub i)
  have hWproj : ∀ i, (W i).HasOrthogonalProjection := fun i ↦
    let _ := (W i).isComplete_of_finiteDimensional.completeSpace_coe
    Submodule.HasOrthogonalProjection.ofCompleteSpace (W i)
  let projW : ∀ i, E i →L[ℝ] W i := fun i ↦ let _ := hWproj i; (W i).orthogonalProjectionOnto
  let r : ι → ℕ := fun i ↦ Module.finrank ℝ (W i)
  let b : ∀ i, OrthonormalBasis (Fin (r i)) ℝ (W i) := fun i ↦ stdOrthonormalBasis ℝ (W i)
  let M_red : DiscreteLFT ι (fun i ↦ Fin (r i)) U Y ℝ :=
    { A := Matrix.of fun ⟨j, a⟩ ⟨i, c⟩ ↦
        ((b j).repr (projW j ((M.blockA j i).toEuclideanLin ((b i c : W i) : E i)))).ofLp a
      B := Matrix.of fun ⟨j, a⟩ u ↦
        ((b j).repr (projW j (WithLp.toLp 2 (M.blockB j *ᵥ Pi.single u 1)))).ofLp a
      C := Matrix.of fun y ⟨i, c⟩ ↦ (M.blockC i *ᵥ ((b i c : W i) : E i).ofLp) y
      D := M.D }
  have hA_mul : ∀ (j i : ι) (z : Fin (r i) → ℝ),
      M_red.blockA j i *ᵥ z = ((b j).repr (projW j ((M.blockA j i).toEuclideanLin
        (((b i).repr.symm (WithLp.toLp 2 z) : W i) : E i)))).ofLp := fun j i z ↦ by
    ext a; rw [toLp_repr_symm_eq_sum (b i) z]
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, WithLp.ofLp_sum,
      WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (z _),
      Matrix.mulVec, dotProduct, DiscreteLFT.blockA_apply, M_red, Matrix.of_apply]
  have hB_mul : ∀ (j : ι) (u : U → ℝ),
      M_red.blockB j *ᵥ u =
        ((b j).repr (projW j (WithLp.toLp 2 (M.blockB j *ᵥ u)))).ofLp := fun j u ↦ by
    ext a
    have hB : M.blockB j *ᵥ u = ∑ v : U, u v • (M.blockB j *ᵥ Pi.single v (1 : ℝ)) := by
      ext s; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hB, WithLp.toLp_sum, map_sum, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.toLp_smul, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      mul_comm (u _), Matrix.mulVec, dotProduct, DiscreteLFT.blockB_apply, M_red, Matrix.of_apply]
  have hC_mul : ∀ (i : ι) (z : Fin (r i) → ℝ),
      M_red.blockC i *ᵥ z =
        M.blockC i *ᵥ (((b i).repr.symm (WithLp.toLp 2 z) : W i) : E i).ofLp := fun i z ↦ by
    ext y
    let L : W i →ₗ[ℝ] (Y → ℝ) := (M.blockC i).mulVecLin.comp ((toFunE i).comp (W i).subtype)
    have hC : M.blockC i *ᵥ (((b i).repr.symm (WithLp.toLp 2 z) : W i) : E i).ofLp =
        ∑ c : Fin (r i), z c • (M.blockC i *ᵥ ((b i c : W i) : E i).ofLp) := by
      change L ((b i).repr.symm (WithLp.toLp 2 z)) = ∑ c : Fin (r i), z c • L (b i c)
      rw [toLp_repr_symm_eq_sum (b i) z, map_sum]
      exact Finset.sum_congr rfl fun c _ ↦ map_smul L (z c) (b i c)
    rw [hC, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, mul_comm (z _), Matrix.mulVec, dotProduct,
      DiscreteLFT.blockC_apply, M_red, Matrix.of_apply]
  have hR_proj : ∀ (i : ι) (x : E i), x ∈ Rsub i → x - (projW i x : E i) ∈ Ksub i := by
    intro i x hxR
    have _ := hKproj i; have _ := hWproj i
    obtain ⟨k, hkK, hwk⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := Ksub i) x
    have hstar : (W i).starProjection x = x - k :=
      Submodule.eq_starProjection_of_mem_orthogonal' ⟨(Rsub i).sub_mem hxR hkK.1, hwk⟩
        (fun z hzW ↦ inner_eq_zero_symm.mp (hzW.2 k hkK)) (sub_add_cancel x k).symm
    change x - (W i).starProjection x ∈ Ksub i
    rwa [hstar, sub_sub_cancel]
  have hA_R : ∀ (j i : ι) (x : E i), x ∈ Rsub i → (M.blockA j i).toEuclideanLin x ∈ Rsub j :=
    fun j i x hx ↦ map_blockA_reach_le M j i ⟨x.ofLp, hx, rfl⟩
  have hA_proj : ∀ (j i : ι) (x : E i), x ∈ Rsub i →
      projW j ((M.blockA j i).toEuclideanLin (projW i x : E i)) =
        projW j ((M.blockA j i).toEuclideanLin x) := fun j i x hxR ↦ by
    have _ := hWproj j
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    have hkR := hR_proj i x hxR
    have hkK : (M.blockA j i).toEuclideanLin ((projW i x : E i) - x) ∈ Ksub j := by
      rw [← neg_sub x (projW i x : E i), map_neg]
      exact (Ksub j).neg_mem ⟨hA_R j i _ hkR.1,
        map_blockA_unobs_le M j i ⟨_, hkR.2, rfl⟩⟩
    exact (W j).orthogonalProjectionOnto_eq_zero_iff.mpr
      (fun z hz ↦ inner_eq_zero_symm.mp (hz.2 _ hkK))
  have hC_proj : ∀ (i : ι) (x : E i), x ∈ Rsub i →
      M.blockC i *ᵥ (projW i x : E i).ofLp = M.blockC i *ᵥ x.ofLp := fun i x hxR ↦ by
    rw [← sub_eq_zero, ← Matrix.mulVec_sub]
    have hkU : (projW i x : E i).ofLp - x.ofLp ∈ M.unobsSubmodule i := by
      rw [← WithLp.ofLp_sub, ← neg_sub x (projW i x : E i), WithLp.ofLp_neg]
      exact (M.unobsSubmodule i).neg_mem (hR_proj i x hxR).2
    simpa [DiscreteLFT.obsWord_nil] using (M.mem_unobsSubmodule_iff i _).mp hkU []
  have hreach_word : ∀ (w : List ι) (j : ι) (u : U → ℝ),
      M_red.reachWord w j *ᵥ u =
        ((b j).repr (projW j (WithLp.toLp 2 (M.reachWord w j *ᵥ u)))).ofLp := fun w ↦ by
    induction w using List.reverseRecOn with
    | nil => intro j u; rw [M_red.reachWord_nil, hB_mul, M.reachWord_nil]
    | append_singleton w k ih =>
      intro j u
      rw [M_red.reachWord_append_singleton, ← Matrix.mulVec_mulVec, ih k u, hA_mul,
        WithLp.toLp_ofLp, LinearIsometryEquiv.symm_apply_apply,
        hA_proj j k _ (reachWord_mem_reach M w k u)]
      refine congrArg (fun v : E j ↦ ((b j).repr (projW j v)).ofLp) ?_
      ext a
      change (M.blockA j k *ᵥ (M.reachWord w k *ᵥ u)) a = (M.reachWord (w ++ [k]) j *ᵥ u) a
      rw [Matrix.mulVec_mulVec, M.reachWord_append_singleton]
  have hobs_word : ∀ (w : List ι) (i : ι) (x : E i), x ∈ Rsub i →
      M_red.obsWord i w *ᵥ ((b i).repr (projW i x)).ofLp = M.obsWord i w *ᵥ x.ofLp := fun w ↦ by
    induction w with
    | nil =>
      intro i x hxR
      rw [M_red.obsWord_nil, hC_mul, WithLp.toLp_ofLp, LinearIsometryEquiv.symm_apply_apply,
        hC_proj i x hxR, M.obsWord_nil]
    | cons k w ih =>
      intro i x hxR
      rw [M_red.obsWord_cons, ← Matrix.mulVec_mulVec, hA_mul, WithLp.toLp_ofLp,
        LinearIsometryEquiv.symm_apply_apply, hA_proj k i x hxR, ih k _ (hA_R k i x hxR),
        M.obsWord_cons]
      change M.obsWord k w *ᵥ (M.blockA k i *ᵥ x.ofLp) = (M.obsWord k w * M.blockA k i) *ᵥ x.ofLp
      rw [Matrix.mulVec_mulVec]
  have hred_reach : M_red.IsReachable := (DiscreteLFT.isReachable_iff _).mpr fun j ↦
    Submodule.eq_top_iff'.mpr fun z ↦ by
      have hpush : ∀ y ∈ M.reachSubmodule j,
          ((b j).repr (projW j (WithLp.toLp 2 y))).ofLp ∈ M_red.reachSubmodule j := fun y hy ↦
        reachSub_induction M j
          (P := fun v ↦ ((b j).repr (projW j (WithLp.toLp 2 v))).ofLp ∈ M_red.reachSubmodule j)
          (by simp [show WithLp.toLp 2 (0 : S j → ℝ) = 0 from rfl])
          (fun a b ha hb ↦ by
            have hs : WithLp.toLp 2 (a + b) = WithLp.toLp 2 a + WithLp.toLp 2 b := rfl
            rw [hs, map_add, map_add, WithLp.ofLp_add]; exact add_mem ha hb)
          (fun c a ha ↦ by
            have hs : WithLp.toLp 2 (c • a) = c • WithLp.toLp 2 a := rfl
            rw [hs, map_smul, map_smul, WithLp.ofLp_smul]; exact Submodule.smul_mem _ c ha)
          (fun w u ↦ by rw [← hreach_word w j u]; exact reachWord_mem_reach M_red w j u) hy
      let w₀ : W j := (b j).repr.symm (WithLp.toLp 2 z)
      have _ := hWproj j
      have hrec : ((b j).repr (projW j (WithLp.toLp 2 (w₀ : E j).ofLp))).ofLp = z := by
        rw [WithLp.toLp_ofLp, (W j).orthogonalProjectionOnto_mem_subspace_eq_self w₀]; simp [w₀]
      exact hrec ▸ hpush (w₀ : E j).ofLp w₀.2.1
  have hred_obs : M_red.IsObservable :=
    (M_red.isObservable_iff_forall_mulVec_eq_zero).mpr fun i z hz ↦ by
      let w₀ : W i := (b i).repr.symm (WithLp.toLp 2 z)
      have _ := hWproj i
      have hw₀U : (w₀ : E i) ∈ Usub i := (M.mem_unobsSubmodule_iff i _).mpr fun w ↦ by
        change M.obsWord i w *ᵥ (w₀ : E i).ofLp = 0
        rw [← hobs_word w i (w₀ : E i) w₀.2.1,
          (W i).orthogonalProjectionOnto_mem_subspace_eq_self w₀]
        simpa [w₀] using hz w
      have hsub0 : w₀ = 0 := Subtype.ext
        (Submodule.disjoint_def.mp (Ksub i).orthogonal_disjoint _ ⟨w₀.2.1, hw₀U⟩ w₀.2.2)
      have hzeq : WithLp.toLp 2 z = (b i).repr w₀ := by simp [w₀]
      rw [hsub0, map_zero] at hzeq
      ext a; exact congrFun (congrArg WithLp.ofLp hzeq) a
  have hred_IO : M_red.formalIO = M.formalIO := funext fun w ↦ match w with
    | [] => by simp [M_red]
    | i :: rest => by
      ext y u
      have hxR : WithLp.toLp 2 (M.blockB i *ᵥ Pi.single u 1) ∈ Rsub i := by
        change M.blockB i *ᵥ Pi.single u 1 ∈ M.reachSubmodule i
        rw [← M.reachWord_nil]
        exact reachWord_mem_reach M [] i (Pi.single u 1)
      have hu := congrFun (hobs_word rest i _ hxR) y
      change (M_red.formalIO (i :: rest)).col u y = (M.formalIO (i :: rest)).col u y
      rw [← Matrix.mulVec_single_one (M_red.formalIO (i :: rest)) u,
        ← Matrix.mulVec_single_one (M.formalIO (i :: rest)) u,
        M.formalIO_cons_eq_obsWord_mul_blockB, ← Matrix.mulVec_mulVec, ← hu,
        M_red.formalIO_cons_eq_obsWord_mul_blockB, ← Matrix.mulVec_mulVec, hB_mul,
        WithLp.ofLp_toLp]
  have hle : ∀ i, r i ≤ Fintype.card (S i) := fun i ↦ by
    have hfin := Submodule.finrank_le (W i); rwa [finrank_euclideanSpace] at hfin
  have hA_norm_le : ‖M_red.A‖ ≤ ‖M.A‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ)]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M.A) fun x ↦ ?_
    let x_blk : ∀ i, Fin (r i) → ℝ := fun i c ↦ x.ofLp ⟨i, c⟩
    let emb : EuclideanSpace ℝ (Σ i, S i) :=
      WithLp.toLp 2 fun ⟨i, a⟩ ↦ (((b i).repr.symm (WithLp.toLp 2 (x_blk i)) : W i) : E i).ofLp a
    let y : EuclideanSpace ℝ (Σ i, S i) := Matrix.toEuclideanCLM (𝕜 := ℝ) M.A emb
    let y_blk : ∀ j, E j := fun j ↦ WithLp.toLp 2 fun a ↦ y.ofLp ⟨j, a⟩
    have hy_eq : ∀ j, y_blk j = ∑ i : ι, (M.blockA j i).toEuclideanLin
        (((b i).repr.symm (WithLp.toLp 2 (x_blk i)) : W i) : E i) := fun j ↦ by
      ext a
      simp only [y_blk, y, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
        Fintype.sum_sigma, emb, WithLp.ofLp_sum, Finset.sum_apply, Matrix.toLpLin_apply,
        DiscreteLFT.blockA_apply]
    have hAx_eq : ∀ (j : ι) (a : Fin (r j)),
        (Matrix.toEuclideanCLM (𝕜 := ℝ) M_red.A x).ofLp ⟨j, a⟩ =
          ((b j).repr (projW j (y_blk j))).ofLp a := fun j a ↦ by
      have hLHS : (Matrix.toEuclideanCLM (𝕜 := ℝ) M_red.A x).ofLp ⟨j, a⟩ =
          ∑ i : ι, (M_red.blockA j i *ᵥ x_blk i) a := by
        simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fintype.sum_sigma,
          DiscreteLFT.blockA_apply, x_blk]
      rw [hLHS, hy_eq j, map_sum, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hA_mul j i (x_blk i)]
    have hnorm_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M_red.A x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M_red.A x‖ ^ 2 =
          ∑ j : ι, ‖projW j (y_blk j)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← (b j).repr.norm_map, EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [hAx_eq j a]
      have h2 : ‖y‖ ^ 2 = ∑ j : ι, ‖y_blk j‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
        exact Finset.sum_congr rfl fun j _ ↦ (EuclideanSpace.norm_sq_eq (y_blk j)).symm
      rw [h1, h2]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have _ := hWproj j
      exact sq_le_sq' (by linarith [norm_nonneg (projW j (y_blk j)), norm_nonneg (y_blk j)])
        ((W j).norm_orthogonalProjectionOnto_apply_le (y_blk j))
    have hemb_norm : ‖emb‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sigma,
        Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hiso : ‖(((b i).repr.symm (WithLp.toLp 2 (x_blk i)) : W i) : E i)‖ ^ 2 =
          ‖WithLp.toLp 2 (x_blk i)‖ ^ 2 := by
        change ‖(b i).repr.symm (WithLp.toLp 2 (x_blk i))‖ ^ 2 = _
        rw [(b i).repr.symm.norm_map]
      rw [← EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (x_blk i)), ← hiso,
        EuclideanSpace.norm_sq_eq (((b i).repr.symm (WithLp.toLp 2 (x_blk i)) : W i) : E i)]
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M_red.A x‖ ^ 2 ≤ (‖M.A‖ * ‖x‖) ^ 2 := by
      have hy_le : ‖y‖ ≤ ‖M.A‖ * ‖emb‖ := M.A.l2_opNorm_mulVec emb
      have hy_sq : ‖y‖ ^ 2 ≤ (‖M.A‖ * ‖emb‖) ^ 2 :=
        sq_le_sq'
          (by linarith [norm_nonneg y, mul_nonneg (norm_nonneg M.A) (norm_nonneg emb)]) hy_le
      calc
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M_red.A x‖ ^ 2 ≤ ‖y‖ ^ 2 := hnorm_sq
        _ ≤ (‖M.A‖ * ‖emb‖) ^ 2 := hy_sq
        _ = (‖M.A‖ * ‖x‖) ^ 2 := by rw [mul_pow, hemb_norm, ← mul_pow]
    exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg M.A) (norm_nonneg x))
  exact ⟨r, M_red, hred_reach, hred_obs,
    (M_red.isMinimal_iff_isReachable_and_isObservable).mpr ⟨hred_reach, hred_obs⟩,
    M_red.isStable_of_opNorm_lt_one (hA_norm_le.trans_lt hnorm), hred_IO, hle⟩

private lemma sqrt_conj_isIso
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (M : DiscreteLFT ι S U Y ℝ) (C : ∀ i, Matrix (S i) (S i) ℝ)
    (hCunit : ∀ i, IsUnit (C i))
    (hCblk_inv : (Matrix.blockDiagonal' C)⁻¹ = Matrix.blockDiagonal' (fun i ↦ (C i)⁻¹)) :
    M.IsIso
      { A := Matrix.blockDiagonal' C * M.A * (Matrix.blockDiagonal' C)⁻¹
        B := Matrix.blockDiagonal' C * M.B
        C := M.C * (Matrix.blockDiagonal' C)⁻¹
        D := M.D } := by
  let Cblk := Matrix.blockDiagonal' C
  let Cinv := Cblk⁻¹
  let M_tilde : DiscreteLFT ι S U Y ℝ :=
    { A := Cblk * M.A * Cinv, B := Cblk * M.B, C := M.C * Cinv, D := M.D }
  have hdet : ∀ i, IsUnit (C i).det := fun i ↦ (Matrix.isUnit_iff_isUnit_det (C i)).mp (hCunit i)
  have hL : ∀ i, (C i)⁻¹ * C i = 1 := fun i ↦ Matrix.nonsing_inv_mul (C i) (hdet i)
  have hR : ∀ i, C i * (C i)⁻¹ = 1 := fun i ↦ Matrix.mul_nonsing_inv (C i) (hdet i)
  rw [DiscreteLFT.isIso_iff]
  refine ⟨C, fun i ↦ (C i)⁻¹, hL, hR, fun i j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, rfl⟩
  · have hblkA : M_tilde.blockA i j = C i * M.blockA i j * (C j)⁻¹ := by
      rw [DiscreteLFT.blockA_def, DiscreteLFT.blockA_def]
      dsimp only [M_tilde, Cinv, Cblk]; rw [hCblk_inv]
      exact blockDiagonal'_mul_mul_blockDiagonal'_blockA C M.A (fun k ↦ (C k)⁻¹) i j
    rw [hblkA, Matrix.mul_assoc, Matrix.mul_assoc, hL j, Matrix.mul_one]
  · ext a u
    rw [Matrix.mul_apply, DiscreteLFT.blockB_apply]
    simp_rw [DiscreteLFT.blockB_apply]
    change ∑ b, C j a b * M.B ⟨j, b⟩ u = (Cblk * M.B) ⟨j, a⟩ u
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single j]
    · simp [Cblk, Matrix.blockDiagonal'_apply]
    · intro k _ hkj
      exact Finset.sum_eq_zero fun b _ ↦ by
        simp [Cblk, Matrix.blockDiagonal'_apply_ne _ _ _ hkj.symm]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · have hCblkL : Cinv * Cblk = 1 := by
      dsimp only [Cinv, Cblk]; rw [hCblk_inv, ← Matrix.blockDiagonal'_mul]
      simp only [hL]; exact Matrix.blockDiagonal'_one
    have hMC : M.C = M_tilde.C * Cblk := by
      dsimp only [M_tilde]; rw [Matrix.mul_assoc, hCblkL, Matrix.mul_one]
    ext y a
    rw [DiscreteLFT.blockC_apply, Matrix.mul_apply]
    simp_rw [DiscreteLFT.blockC_apply]
    change M.C y ⟨i, a⟩ = ∑ b, M_tilde.C y ⟨i, b⟩ * C i b a
    conv_lhs => rw [hMC]
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp [Cblk, Matrix.blockDiagonal'_apply]
    · intro k _ hki
      exact Finset.sum_eq_zero fun b _ ↦ by simp [Cblk, Matrix.blockDiagonal'_apply_ne _ _ _ hki]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- **Stability preservation under Kalman reduction**: every blockwise quadratically stable
discrete LFT realization admits a reachable, observable, and minimal realization on `Fin (r i)`
with `r i ≤ Fintype.card (S i)`, identical formal IO map, and preserved blockwise quadratic
stability. -/
theorem DiscreteLFT.IsStable.exists_minimal_stable_realization
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [Fintype U]
    (M : DiscreteLFT ι S U Y ℝ) (hS : M.IsStable) :
    ∃ (r : ι → ℕ) (M_red : DiscreteLFT ι (fun i ↦ Fin (r i)) U Y ℝ),
      M_red.IsReachable ∧ M_red.IsObservable ∧ M_red.IsMinimal ∧ M_red.IsStable ∧
        M_red.formalIO = M.formalIO ∧ ∀ i, r i ≤ Fintype.card (S i) := by
  obtain ⟨C, hCprop, _, _, hCblk_inv, hnorm⟩ := exists_sqrt_conj_lt_one_of_stable hS
  let M_tilde : DiscreteLFT ι S U Y ℝ :=
    { A := Matrix.blockDiagonal' C * M.A * (Matrix.blockDiagonal' C)⁻¹
      B := Matrix.blockDiagonal' C * M.B
      C := M.C * (Matrix.blockDiagonal' C)⁻¹
      D := M.D }
  have hiso : M.IsIso M_tilde := sqrt_conj_isIso M C (fun i ↦ (hCprop i).1) hCblk_inv
  obtain ⟨r, M_red, hR, hO, hmin, hS_red, hIO, hle⟩ :=
    exists_minimal_stable_of_opNorm_lt_one M_tilde hnorm
  exact ⟨r, M_red, hR, hO, hmin, hS_red, hIO.trans hiso.formalIO_eq.symm, hle⟩

/-- **Uniqueness of quadratic stability across minimal realizations**: if `M₁` is stable and
`M₂` is minimal with `M₁.formalIO = M₂.formalIO`, then `M₂` is also stable. -/
theorem DiscreteLFT.IsStable.isStable_of_isMinimal_of_formalIO_eq
    {S₁ : ι → Type u₂} {S₂ : ι → Type u₆}
    [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S₁ i)] [∀ i, DecidableEq (S₁ i)]
    [∀ i, Fintype (S₂ i)] [∀ i, DecidableEq (S₂ i)] [Finite U]
    {M₁ : DiscreteLFT ι S₁ U Y ℝ} {M₂ : DiscreteLFT ι S₂ U Y ℝ}
    (hS₁ : M₁.IsStable) (hmin₂ : M₂.IsMinimal) (hIO : M₁.formalIO = M₂.formalIO) :
    M₂.IsStable := by
  have _ : Fintype U := Fintype.ofFinite U
  obtain ⟨r, M_red, _, _, hmin_red, hS_red, hIO_red, _⟩ :=
    DiscreteLFT.IsStable.exists_minimal_stable_realization M₁ hS₁
  exact ((DiscreteLFT.isIso_of_isMinimal_of_formalIO_eq hmin_red hmin₂
    (hIO_red.trans hIO)).isStable_iff).mp hS_red

end KalmanStability

/-! ### 3. Constant contraction well-posedness and series expansions -/

section ConstantContractions

variable {ι : Type u₁} {S : ι → Type u₂} {U : Type u₃} {Y : Type u₄}

private lemma conj_pow_eq_ring {R : Type*} [Ring R] {c cinv x : R}
    (hLR : cinv * c = 1) (hRL : c * cinv = 1) (k : ℕ) :
    (c * x * cinv) ^ k = c * x ^ k * cinv := by
  induction k with
  | zero => simpa using hRL.symm
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc
      c * x ^ k * cinv * (c * x * cinv)
        = c * (x ^ k * ((cinv * c) * x)) * cinv := by simp only [mul_assoc]
      _ = c * (x ^ k * x) * cinv := by rw [hLR, one_mul]

private lemma isUnit_of_conj_isUnit_ring {R : Type*} [Ring R] {c cinv x : R}
    (hLR : cinv * c = 1) (_hRL : c * cinv = 1) (hu : IsUnit (c * x * cinv)) : IsUnit x := by
  rcases hu with ⟨v, hv⟩
  refine ⟨⟨x, cinv * ↑(v⁻¹) * c, ?_, ?_⟩, rfl⟩
  · calc x * (cinv * ↑(v⁻¹) * c)
      = (cinv * c) * x * (cinv * ↑(v⁻¹) * c) := by rw [hLR, one_mul]
    _ = cinv * ((c * x * cinv) * ↑(v⁻¹)) * c := by simp only [mul_assoc]
    _ = cinv * 1 * c := by rw [← hv, v.mul_inv]
    _ = 1 := by rw [mul_one, hLR]
  · calc (cinv * ↑(v⁻¹) * c) * x
      = (cinv * ↑(v⁻¹) * c) * x * (cinv * c) := by rw [hLR, mul_one]
    _ = cinv * (↑(v⁻¹) * (c * x * cinv)) * c := by simp only [mul_assoc]
    _ = cinv * 1 * c := by rw [← hv, v.inv_mul]
    _ = 1 := by rw [mul_one, hLR]

private lemma ring_inverse_conj_eq {R : Type*} [Ring R] {c cinv x : R}
    (hLR : cinv * c = 1) (hRL : c * cinv = 1) (hu : IsUnit (c * x * cinv)) :
    Ring.inverse x = cinv * Ring.inverse (c * x * cinv) * c := by
  have hx := isUnit_of_conj_isUnit_ring hLR hRL hu
  let y : R := cinv * Ring.inverse (c * x * cinv) * c
  have hxy : x * y = 1 := by
    calc x * (cinv * Ring.inverse (c * x * cinv) * c)
        = (cinv * c) * x * (cinv * Ring.inverse (c * x * cinv) * c) := by rw [hLR, one_mul]
      _ = cinv * ((c * x * cinv) * Ring.inverse (c * x * cinv)) * c := by simp only [mul_assoc]
      _ = cinv * 1 * c := by rw [Ring.mul_inverse_cancel _ hu]
      _ = 1 := by rw [mul_one, hLR]
  calc Ring.inverse x
      = Ring.inverse x * (x * y) := by rw [hxy, mul_one]
    _ = (Ring.inverse x * x) * y := (mul_assoc _ _ _).symm
    _ = y := by rw [Ring.inverse_mul_cancel x hx, one_mul]

/-- Blockwise scalar perturbation matrix `blockDiagonal' (fun i ↦ p i • 1)`. -/
def deltaConst (S : ι → Type u₂) [DecidableEq ι] [∀ i, DecidableEq (S i)] (p : ι → ℝ) :
    Matrix (Σ i, S i) (Σ i, S i) ℝ :=
  Matrix.blockDiagonal' (fun i ↦ p i • (1 : Matrix (S i) (S i) ℝ))

theorem deltaConst_def (S : ι → Type u₂) [DecidableEq ι] [∀ i, DecidableEq (S i)] (p : ι → ℝ) :
    deltaConst S p = Matrix.blockDiagonal' (fun i ↦ p i • (1 : Matrix (S i) (S i) ℝ)) := by rfl

@[simp]
lemma deltaConst_apply_eq [DecidableEq ι] [∀ i, DecidableEq (S i)] (p : ι → ℝ) (i : ι)
    (a b : S i) : deltaConst S p ⟨i, a⟩ ⟨i, b⟩ = if a = b then p i else 0 := by
  simp [deltaConst_def, Matrix.one_apply]

@[simp]
lemma deltaConst_apply_ne [DecidableEq ι] [∀ i, DecidableEq (S i)] (p : ι → ℝ) {i j : ι}
    (h : i ≠ j) (a : S i) (b : S j) : deltaConst S p ⟨i, a⟩ ⟨j, b⟩ = 0 := by
  simp [deltaConst_def, Matrix.blockDiagonal'_apply_ne _ _ _ h]

/-- `deltaConst S p` as a global diagonal matrix on `Σ i, S i`. -/
theorem deltaConst_eq_diagonal [DecidableEq ι] [∀ i, DecidableEq (S i)] (p : ι → ℝ) :
    deltaConst S p = Matrix.diagonal (fun q : Σ i, S i ↦ p q.1) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : i = j
  · subst h; simp [Matrix.diagonal_apply]
  · simp [h]

/-- Decomposition of `deltaConst S p` into canonical block projection matrices. -/
theorem deltaConst_eq_sum_blockProjMat [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)]
    [∀ i, DecidableEq (S i)] (p : ι → ℝ) :
    deltaConst S p = ∑ i : ι, p i • blockProjMat (S := S) (R := ℝ) i := by
  ext ⟨j, a⟩ ⟨k, b⟩
  rw [deltaConst_def, Matrix.sum_apply]
  by_cases hjk : j = k
  · subst hjk
    rw [Matrix.blockDiagonal'_apply_eq, Finset.sum_eq_single j]
    · simp [Matrix.one_apply]
    · intro i _ hij; simp [hij.symm]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hjk]
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
    have hne : (⟨j, a⟩ : Σ m, S m) ≠ ⟨k, b⟩ := fun h ↦ hjk (congrArg Sigma.fst h)
    simp [hne]

/-- Operator-norm bound on `deltaConst S p`. -/
theorem norm_deltaConst_le [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)]
    [∀ i, DecidableEq (S i)] {p : ι → ℝ} {B : ℝ} (hB : 0 ≤ B) (hp : ∀ i, |p i| ≤ B) :
    ‖deltaConst S p‖ ≤ B := by
  rw [deltaConst_eq_diagonal, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hB).mpr fun q ↦ by simpa using hp q.1

/-- Closed-loop constant-perturbation evaluation `D + C * Δ_p * (1 - A * Δ_p)⁻¹ * B`. -/
noncomputable def DiscreteLFT.evalConst [DecidableEq ι] [∀ i, DecidableEq (S i)]
    [Fintype ι] [∀ i, Fintype (S i)] (M : DiscreteLFT ι S U Y ℝ) (p : ι → ℝ) : Matrix Y U ℝ :=
  M.D + M.C * deltaConst S p * (1 - M.A * deltaConst S p)⁻¹ * M.B

theorem DiscreteLFT.evalConst_def [DecidableEq ι] [∀ i, DecidableEq (S i)]
    [Fintype ι] [∀ i, Fintype (S i)] (M : DiscreteLFT ι S U Y ℝ) (p : ι → ℝ) :
    M.evalConst p = M.D + M.C * deltaConst S p * (1 - M.A * deltaConst S p)⁻¹ * M.B := by rfl

/-- Blockwise isomorphism preserves `evalConst` unconditionally over `ℝ`. -/
theorem DiscreteLFT.evalConst_eq_of_isIso
    {S₁ : ι → Type u₂} {S₂ : ι → Type u₆}
    [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S₁ i)] [∀ i, DecidableEq (S₁ i)]
    [∀ i, Fintype (S₂ i)] [∀ i, DecidableEq (S₂ i)]
    {M₁ : DiscreteLFT ι S₁ U Y ℝ} {M₂ : DiscreteLFT ι S₂ U Y ℝ}
    (h : M₁.IsIso M₂) (p : ι → ℝ) : M₁.evalConst p = M₂.evalConst p := by
  rcases (M₁.isIso_iff M₂).mp h with ⟨T, Tinv, hL, hR, hA, hB, hC, hD⟩
  obtain ⟨hLR, hRL, hT_A, hT_B, hC_T⟩ := blockDiagonal'_isIso_rels T Tinv hL hR hA hB hC
  let Tblk := Matrix.blockDiagonal' T
  let Tinvblk := Matrix.blockDiagonal' Tinv
  have hT_Δ : Tblk * deltaConst S₁ p = deltaConst S₂ p * Tblk := by
    rw [deltaConst_def, deltaConst_def, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    congr 1; funext i; simp
  let X₁ := 1 - M₁.A * deltaConst S₁ p
  let X₂ := 1 - M₂.A * deltaConst S₂ p
  have hTX : Tblk * X₁ = X₂ * Tblk := by
    dsimp only [X₁, X₂]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_assoc,
      hT_A, Matrix.mul_assoc, hT_Δ, ← Matrix.mul_assoc]
  have hX₂ : X₂ = Tblk * X₁ * Tinvblk := by
    rw [← Matrix.mul_one X₂, ← hRL, ← Matrix.mul_assoc, hTX, Matrix.mul_assoc]
  have hinv : X₂⁻¹ = Tblk * X₁⁻¹ * Tinvblk := by
    by_cases hu : IsUnit X₁
    · refine Matrix.inv_eq_right_inv ?_
      calc X₂ * (Tblk * X₁⁻¹ * Tinvblk)
          = Tblk * (X₁ * ((Tinvblk * Tblk) * X₁⁻¹)) * Tinvblk := by
              rw [hX₂]; simp only [Matrix.mul_assoc]
        _ = Tblk * (X₁ * X₁⁻¹) * Tinvblk := by rw [hLR, Matrix.one_mul]
        _ = 1 := by
              rw [Matrix.mul_nonsing_inv X₁ ((Matrix.isUnit_iff_isUnit_det X₁).mp hu),
                Matrix.mul_one, hRL]
    · have hu₂ : ¬ IsUnit X₂ := fun ⟨v, hv⟩ ↦ hu <| by
        have hX₁ : X₁ = Tinvblk * X₂ * Tblk := by
          rw [← Matrix.one_mul X₁, ← hLR, Matrix.mul_assoc Tinvblk Tblk X₁, hTX, Matrix.mul_assoc]
        let vinv : Matrix (Σ i, S₂ i) (Σ i, S₂ i) ℝ := ↑(v⁻¹)
        refine ⟨⟨X₁, Tinvblk * vinv * Tblk, ?_, ?_⟩, rfl⟩
        · calc X₁ * (Tinvblk * vinv * Tblk)
              = Tinvblk * ((X₂ * (Tblk * Tinvblk)) * vinv) * Tblk := by
                  rw [hX₁]; simp only [Matrix.mul_assoc]
            _ = Tinvblk * (↑v * ↑(v⁻¹)) * Tblk := by
                  rw [hRL, Matrix.mul_one, ← hv]
            _ = 1 := by rw [v.mul_inv, Matrix.mul_one, hLR]
        · calc (Tinvblk * vinv * Tblk) * X₁
              = Tinvblk * (vinv * ((Tblk * Tinvblk) * X₂)) * Tblk := by
                  rw [hX₁]; simp only [Matrix.mul_assoc]
            _ = Tinvblk * (↑(v⁻¹) * ↑v) * Tblk := by
                  rw [hRL, Matrix.one_mul, ← hv]
            _ = 1 := by rw [v.inv_mul, Matrix.mul_one, hLR]
      rw [Matrix.nonsing_inv_eq_ringInverse, Matrix.nonsing_inv_eq_ringInverse,
        Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu₂, Matrix.mul_zero, Matrix.zero_mul]
  rw [DiscreteLFT.evalConst_def, DiscreteLFT.evalConst_def, hD]
  congr 1
  change M₁.C * deltaConst S₁ p * X₁⁻¹ * M₁.B = M₂.C * deltaConst S₂ p * X₂⁻¹ * M₂.B
  rw [hC_T, hinv, ← hT_B]
  calc
    (M₂.C * Tblk) * deltaConst S₁ p * X₁⁻¹ * M₁.B
      = M₂.C * (deltaConst S₂ p * Tblk) * X₁⁻¹ * M₁.B := by rw [Matrix.mul_assoc M₂.C, hT_Δ]
    _ = M₂.C * deltaConst S₂ p * (Tblk * X₁⁻¹ * (Tinvblk * Tblk)) * M₁.B := by
          rw [hLR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = M₂.C * deltaConst S₂ p * (Tblk * X₁⁻¹ * Tinvblk) * (Tblk * M₁.B) := by
          simp only [Matrix.mul_assoc]

/-- Reindexing preserves `evalConst`. -/
theorem DiscreteLFT.evalConst_reindex
    {S₁ : ι → Type u₂} {S₂ : ι → Type u₆}
    [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S₁ i)] [∀ i, DecidableEq (S₁ i)]
    [∀ i, Fintype (S₂ i)] [∀ i, DecidableEq (S₂ i)]
    (M : DiscreteLFT ι S₁ U Y ℝ) (e : ∀ i, S₁ i ≃ S₂ i) (p : ι → ℝ) :
    (M.reindex e).evalConst p = M.evalConst p :=
  (DiscreteLFT.evalConst_eq_of_isIso (M.isIso_reindex e) p).symm

/-- Quadratic stability yields a blockwise invertible symmetric conjugation `C` such that
`‖blockDiagonal' C * M.A * (blockDiagonal' C)⁻¹‖ < 1`. -/
theorem DiscreteLFT.IsStable.opNorm_conj_lt_one
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    {M : DiscreteLFT ι S U Y ℝ} (hS : M.IsStable) :
    ∃ C : ∀ i, Matrix (S i) (S i) ℝ,
      (∀ i, IsUnit (C i) ∧ (C i)ᵀ = C i) ∧
      IsUnit (Matrix.blockDiagonal' C) ∧
      (Matrix.blockDiagonal' C)ᵀ = Matrix.blockDiagonal' C ∧
      (Matrix.blockDiagonal' C)⁻¹ = Matrix.blockDiagonal' (fun i ↦ (C i)⁻¹) ∧
      ‖Matrix.blockDiagonal' C * M.A * (Matrix.blockDiagonal' C)⁻¹‖ < 1 :=
  exists_sqrt_conj_lt_one_of_stable hS

private lemma blockDiagonal'_inv_mul_rels
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (C : ∀ i, Matrix (S i) (S i) ℝ) (hC : ∀ i, IsUnit (C i))
    (hinv : (Matrix.blockDiagonal' C)⁻¹ = Matrix.blockDiagonal' (fun i ↦ (C i)⁻¹)) :
    (Matrix.blockDiagonal' C)⁻¹ * Matrix.blockDiagonal' C = 1 ∧
      Matrix.blockDiagonal' C * (Matrix.blockDiagonal' C)⁻¹ = 1 := by
  have hdet : ∀ i, IsUnit (C i).det := fun i ↦ (Matrix.isUnit_iff_isUnit_det (C i)).mp (hC i)
  refine ⟨?_, ?_⟩
  · rw [hinv, ← Matrix.blockDiagonal'_mul]
    simp only [fun i ↦ Matrix.nonsing_inv_mul (C i) (hdet i)]; exact Matrix.blockDiagonal'_one
  · rw [hinv, ← Matrix.blockDiagonal'_mul]
    simp only [fun i ↦ Matrix.mul_nonsing_inv (C i) (hdet i)]; exact Matrix.blockDiagonal'_one

private lemma stable_conj_mul_deltaConst_lt_one
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    {M : DiscreteLFT ι S U Y ℝ} (hS : M.IsStable) {p : ι → ℝ} (hp : ∀ i, |p i| ≤ 1) :
    ∃ C : ∀ i, Matrix (S i) (S i) ℝ,
      (∀ i, IsUnit (C i)) ∧ IsUnit (Matrix.blockDiagonal' C) ∧
      (Matrix.blockDiagonal' C)⁻¹ = Matrix.blockDiagonal' (fun i ↦ (C i)⁻¹) ∧
      Matrix.blockDiagonal' C * deltaConst S p * (Matrix.blockDiagonal' C)⁻¹ = deltaConst S p ∧
      ‖Matrix.blockDiagonal' C * (M.A * deltaConst S p) * (Matrix.blockDiagonal' C)⁻¹‖ < 1 := by
  obtain ⟨C, hC, hCunit, _, hCinv, hAnorm⟩ := hS.opNorm_conj_lt_one
  let Cblk := Matrix.blockDiagonal' C
  let Cinv := Cblk⁻¹
  obtain ⟨hLR, _⟩ := blockDiagonal'_inv_mul_rels C (fun i ↦ (hC i).1) hCinv
  have hCΔ : Cblk * deltaConst S p * Cinv = deltaConst S p := by
    dsimp only [Cinv, Cblk]
    rw [hCinv, deltaConst_def, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    congr 1; funext i
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_nonsing_inv (C i) ((Matrix.isUnit_iff_isUnit_det _).mp (hC i).1)]
  have heq : Cblk * (M.A * deltaConst S p) * Cinv = (Cblk * M.A * Cinv) * deltaConst S p := by
    calc
      Cblk * (M.A * deltaConst S p) * Cinv
        = Cblk * M.A * ((Cinv * Cblk) * deltaConst S p * Cinv) := by
            rw [hLR, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = (Cblk * M.A * Cinv) * (Cblk * deltaConst S p * Cinv) := by simp only [Matrix.mul_assoc]
      _ = (Cblk * M.A * Cinv) * deltaConst S p := by rw [hCΔ]
  have hlt : ‖Cblk * (M.A * deltaConst S p) * Cinv‖ < 1 := by
    rw [heq]
    have h1 := mul_le_mul_of_nonneg_left (norm_deltaConst_le (S := S) zero_le_one hp)
      (norm_nonneg (Cblk * M.A * Cinv))
    rw [mul_one] at h1
    exact (Matrix.l2_opNorm_mul _ _).trans_lt (h1.trans_lt hAnorm)
  exact ⟨C, fun i ↦ (hC i).1, hCunit, hCinv, hCΔ, hlt⟩

/-- Constant contraction well-posedness: if `M` is quadratically stable and `∀ i, |p i| ≤ 1`,
then `1 - M.A * deltaConst S p` is invertible. -/
theorem DiscreteLFT.IsStable.isUnit_one_sub_A_mul_deltaConst
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    {M : DiscreteLFT ι S U Y ℝ} (hS : M.IsStable) {p : ι → ℝ} (hp : ∀ i, |p i| ≤ 1) :
    IsUnit (1 - M.A * deltaConst S p) := by
  obtain ⟨C, hC, _, hCinv, _, hlt⟩ := stable_conj_mul_deltaConst_lt_one hS hp
  obtain ⟨hLR, hRL⟩ := blockDiagonal'_inv_mul_rels C hC hCinv
  have hconj : IsUnit (Matrix.blockDiagonal' C * (1 - M.A * deltaConst S p) *
      (Matrix.blockDiagonal' C)⁻¹) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hRL]
    exact isUnit_one_sub_of_norm_lt_one hlt
  exact isUnit_of_conj_isUnit_ring hLR hRL hconj

private lemma deltaConst_mul_pow_eq_sum_wordAFull
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (M : DiscreteLFT ι S U Y ℝ) (p : ι → ℝ) (k : ℕ) :
    deltaConst S p * (M.A * deltaConst S p) ^ k =
      ∑ v : Fin (k + 1) → ι, (∏ r : Fin (k + 1), p (v r)) • M.wordAFull (List.ofFn v) := by
  induction k with
  | zero =>
    rw [pow_zero, Matrix.mul_one, deltaConst_eq_sum_blockProjMat]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
      (Equiv.sum_comp (Equiv.funUnique (Fin 1) ι).symm
        (fun v : Fin 1 → ι ↦ (∏ r : Fin 1, p (v r)) • M.wordAFull (List.ofFn v)))
    simp [List.ofFn_succ]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mul_assoc, ← Matrix.mul_assoc (deltaConst S p) M.A,
      Matrix.mul_assoc (deltaConst S p * M.A), ih,
      deltaConst_eq_sum_blockProjMat, Matrix.sum_mul, Matrix.sum_mul]
    simp_rw [Matrix.mul_sum]
    rw [← (Fin.snocEquiv (fun _ : Fin (k + 2) ↦ ι)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    have hne : List.ofFn v ≠ [] := by simp
    let sn : Fin (k + 2) → ι := Fin.snoc (α := fun _ ↦ ι) v j
    have hofFn : List.ofFn sn = List.ofFn v ++ [j] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      simp [sn, Fin.snoc_castSucc, Fin.snoc_last]
    have hprod : ∏ r : Fin (k + 2), p (sn r) = p j * ∏ r : Fin (k + 1), p (v r) := by
      rw [Fin.prod_univ_castSucc, mul_comm]
      simp [sn, Fin.snoc_last, Fin.snoc_castSucc]
    have hsn : Fin.snocEquiv (fun _ : Fin (k + 2) ↦ ι) (j, v) = sn := rfl
    rw [hsn, hofFn, hprod, M.wordAFull_append_singleton hne j]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    rw [mul_comm (∏ r, p (v r)) (p j)]

/-- Exact homogeneous degree-`k` identity for `M.C * Δ_p * (M.A * Δ_p)^k * M.B`. -/
theorem DiscreteLFT.C_mul_deltaConst_mul_pow_mul_B
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (M : DiscreteLFT ι S U Y ℝ) (p : ι → ℝ) (k : ℕ) :
    M.C * deltaConst S p * (M.A * deltaConst S p) ^ k * M.B =
      ∑ v : Fin (k + 1) → ι, (∏ r : Fin (k + 1), p (v r)) • M.formalIO (List.ofFn v) := by
  rw [Matrix.mul_assoc M.C, deltaConst_mul_pow_eq_sum_wordAFull, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, List.ofFn_succ, M.formalIO_def]

/-- Homogeneous degree-series convergence to `M.C * Δ_p * (1 - M.A * Δ_p)⁻¹ * M.B` across the
closed unit polydisc `∀ i, |p i| ≤ 1`. -/
theorem DiscreteLFT.IsStable.hasSum_evalConst_degree
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [Fintype U] [DecidableEq U] [Fintype Y]
    {M : DiscreteLFT ι S U Y ℝ} (hS : M.IsStable) {p : ι → ℝ} (hp : ∀ i, |p i| ≤ 1) :
    HasSum
        (fun k : ℕ ↦ ∑ v : Fin (k + 1) → ι,
          (∏ r : Fin (k + 1), p (v r)) • M.formalIO (List.ofFn v))
        (M.C * deltaConst S p * (1 - M.A * deltaConst S p)⁻¹ * M.B) ∧
      Summable
        (fun k : ℕ ↦ ‖∑ v : Fin (k + 1) → ι,
          (∏ r : Fin (k + 1), p (v r)) • M.formalIO (List.ofFn v)‖) := by
  obtain ⟨C, hC, _, hCinv, _, hlt⟩ := stable_conj_mul_deltaConst_lt_one hS hp
  obtain ⟨hLR, hRL⟩ := blockDiagonal'_inv_mul_rels C hC hCinv
  let Cblk := Matrix.blockDiagonal' C
  let Cinv := Cblk⁻¹
  let X := M.A * deltaConst S p
  let Yc := Cblk * X * Cinv
  have h1Yc : 1 - Yc = Cblk * (1 - X) * Cinv := by
    dsimp only [Yc]; rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hRL]
  have hinv_eq : (1 - Yc)⁻¹ = Cblk * (1 - X)⁻¹ * Cinv := by
    refine Matrix.inv_eq_right_inv ?_
    calc (1 - Yc) * (Cblk * (1 - X)⁻¹ * Cinv)
        = Cblk * ((1 - X) * ((Cinv * Cblk) * (1 - X)⁻¹)) * Cinv := by
            rw [h1Yc]; simp only [Matrix.mul_assoc]
      _ = Cblk * ((1 - X) * (1 - X)⁻¹) * Cinv := by rw [hLR, Matrix.one_mul]
      _ = 1 := by
            rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
              (hS.isUnit_one_sub_A_mul_deltaConst hp)), Matrix.mul_one, hRL]
  let L := M.C * deltaConst S p * Cinv
  let R := Cblk * M.B
  let φ : Matrix (Σ i, S i) (Σ i, S i) ℝ →L[ℝ] Matrix Y U ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun Z ↦ L * Z * R
        map_add' := fun Z₁ Z₂ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c Z ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
  have hgeom : HasSum (fun k : ℕ ↦ Yc ^ k) (1 - Yc)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse]; exact hasSum_geom_series_inverse Yc hlt
  have hterm : ∀ k : ℕ, φ (Yc ^ k) =
      ∑ v : Fin (k + 1) → ι, (∏ r : Fin (k + 1), p (v r)) • M.formalIO (List.ofFn v) := fun k ↦ by
    rw [← M.C_mul_deltaConst_mul_pow_mul_B p k]
    change L * Yc ^ k * R = M.C * deltaConst S p * X ^ k * M.B
    rw [conj_pow_eq_ring hLR hRL k]
    dsimp only [L, R]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Cinv Cblk (X ^ k * _), hLR, Matrix.one_mul,
      ← Matrix.mul_assoc Cinv Cblk M.B, hLR, Matrix.one_mul]
  have hlim : φ (1 - Yc)⁻¹ = M.C * deltaConst S p * (1 - X)⁻¹ * M.B := by
    change L * (1 - Yc)⁻¹ * R = _
    rw [hinv_eq]; dsimp only [L, R]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Cinv Cblk ((1 - X)⁻¹ * _), hLR, Matrix.one_mul,
      ← Matrix.mul_assoc Cinv Cblk M.B, hLR, Matrix.one_mul]
  refine ⟨by simpa only [hterm, hlim] using φ.hasSum hgeom, ?_⟩
  have hpow_norm : ∀ k : ℕ, ‖Yc ^ k‖ ≤ ‖Yc‖ ^ k := fun k ↦ by
    induction k with
    | zero => simp [Matrix.l2_opNorm_one_le]
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul ih le_rfl (norm_nonneg _) (pow_nonneg (norm_nonneg _) k))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg Yc) hlt).mul_left (‖L‖ * ‖R‖))
  rw [← hterm k]
  change ‖L * Yc ^ k * R‖ ≤ (‖L‖ * ‖R‖) * ‖Yc‖ ^ k
  calc
    ‖L * Yc ^ k * R‖ ≤ (‖L‖ * ‖Yc ^ k‖) * ‖R‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg R)
        |>.trans' (Matrix.l2_opNorm_mul _ _) |> fun h ↦ h
    _ ≤ (‖L‖ * ‖Yc‖ ^ k) * ‖R‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hpow_norm k) (norm_nonneg L)) (norm_nonneg R)
    _ = (‖L‖ * ‖R‖) * ‖Yc‖ ^ k := by ring

private lemma blockProjMat_norm_le_one
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (k : ι) :
    ‖blockProjMat (S := S) (R := ℝ) k‖ ≤ 1 := by
  have hdiag : blockProjMat (S := S) (R := ℝ) k =
      Matrix.diagonal (fun p : Σ i, S i ↦ if p.1 = k then (1 : ℝ) else 0) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hik : i = k <;> by_cases hij : (⟨i, a⟩ : Σ m, S m) = ⟨j, b⟩ <;>
      simp [blockProjMat_apply, hik, hij]
  rw [hdiag, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun p ↦ by
    by_cases h : p.1 = k <;> simp [h]

/-- On a sufficiently small polydisc `|p i| < ρ`, the unordered noncommutative word series
over `List ι` converges unconditionally to `M.C * Δ_p * (1 - M.A * Δ_p)⁻¹ * M.B`. -/
theorem DiscreteLFT.IsStable.exists_radius_hasSum_evalConst_words
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [Finite U] [Finite Y]
    {M : DiscreteLFT ι S U Y ℝ} (hS : M.IsStable) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ p : ι → ℝ, (∀ i, |p i| < ρ) →
      Summable (fun w : List ι ↦ if w = [] then 0 else (w.map p).prod • M.formalIO w) ∧
      HasSum (fun w : List ι ↦ if w = [] then 0 else (w.map p).prod • M.formalIO w)
        (M.C * deltaConst S p * (1 - M.A * deltaConst S p)⁻¹ * M.B) := by
  have _ : Fintype U := Fintype.ofFinite U
  have _ : Fintype Y := Fintype.ofFinite Y
  classical
  obtain ⟨C, hC, _, _, hCinv, hnorm⟩ := hS.opNorm_conj_lt_one
  let M_tilde : DiscreteLFT ι S U Y ℝ :=
    { A := Matrix.blockDiagonal' C * M.A * (Matrix.blockDiagonal' C)⁻¹
      B := Matrix.blockDiagonal' C * M.B
      C := M.C * (Matrix.blockDiagonal' C)⁻¹, D := M.D }
  have hIO : M.formalIO = M_tilde.formalIO :=
    (sqrt_conj_isIso M C (fun i ↦ (hC i).1) hCinv).formalIO_eq
  have hword_norm :
      ∀ (i : ι) (rest : List ι), ‖M_tilde.wordAFull (i :: rest)‖ ≤ 1 := fun i rest ↦ by
    have hfold : ∀ (l : List ι) (acc : Matrix (Σ k, S k) (Σ k, S k) ℝ), ‖acc‖ ≤ 1 →
        ‖l.foldl (fun a k ↦ blockProjMat k * M_tilde.A * a) acc‖ ≤ 1 := fun l ↦ by
      induction l with
      | nil => intro acc hacc; exact hacc
      | cons k l ih =>
        intro acc hacc
        refine ih _ ?_
        calc
          ‖blockProjMat k * M_tilde.A * acc‖
            ≤ ‖blockProjMat k * M_tilde.A‖ * ‖acc‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ (‖blockProjMat k‖ * ‖M_tilde.A‖) * ‖acc‖ :=
              mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg acc)
          _ ≤ (1 * 1) * 1 :=
              mul_le_mul (mul_le_mul (blockProjMat_norm_le_one k) hnorm.le (norm_nonneg _)
                zero_le_one) hacc (norm_nonneg _) (by positivity)
          _ = 1 := by norm_num
    rw [M_tilde.wordAFull_def]; exact hfold rest (blockProjMat i) (blockProjMat_norm_le_one i)
  let K : ℝ := ‖M_tilde.C‖ * ‖M_tilde.B‖
  have hK0 : 0 ≤ K := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hformal_le : ∀ w : List ι, w ≠ [] → ‖M.formalIO w‖ ≤ K := fun w hw ↦ by
    obtain ⟨i, rest, rfl⟩ := List.exists_cons_of_ne_nil hw
    rw [hIO, M_tilde.formalIO_def]
    calc
      ‖M_tilde.C * M_tilde.wordAFull (i :: rest) * M_tilde.B‖
        ≤ (‖M_tilde.C‖ * ‖M_tilde.wordAFull (i :: rest)‖) * ‖M_tilde.B‖ :=
          (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ (‖M_tilde.C‖ * 1) * ‖M_tilde.B‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hword_norm i rest) (norm_nonneg _)) (norm_nonneg _)
      _ = K := by ring
  let ρ : ℝ := min 1 ((2 * ((Fintype.card ι : ℝ) + 1))⁻¹)
  have hρ_pos : 0 < ρ := lt_min one_pos (inv_pos.mpr (by positivity))
  have hcard_mul_ρ : (Fintype.card ι : ℝ) * ρ ≤ 1 / 2 := by
    have hne : (Fintype.card ι : ℝ) + 1 ≠ 0 := by positivity
    calc (Fintype.card ι : ℝ) * ρ
        ≤ (Fintype.card ι : ℝ) * (2 * ((Fintype.card ι : ℝ) + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
      _ ≤ ((Fintype.card ι : ℝ) + 1) * (2 * ((Fintype.card ι : ℝ) + 1))⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp [hne]
  refine ⟨ρ, hρ_pos, fun p hp ↦ ?_⟩
  have hp1 : ∀ i, |p i| ≤ 1 := fun i ↦ (hp i).le.trans (min_le_left _ _)
  let f : List ι → Matrix Y U ℝ := fun w ↦ if w = [] then 0 else (w.map p).prod • M.formalIO w
  let e : (Σ n : ℕ, Fin n → ι) ≃ List ι := List.equivSigmaTuple.symm
  have hf_norm_le : ∀ (n : ℕ) (v : Fin n → ι), ‖f (List.ofFn v)‖ ≤ ρ ^ n * K := fun n v ↦ by
    cases n with
    | zero => simp [f, hK0]
    | succ k =>
      have hne : List.ofFn v ≠ [] := by simp
      have hprod_le : |((List.ofFn v).map p).prod| ≤ ρ ^ (k + 1) := by
        rw [List.map_ofFn, List.prod_ofFn, Finset.abs_prod]
        exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
          (fun r _ ↦ (hp (v r)).le)).trans_eq (by simp)
      have hfw : f (List.ofFn v) = ((List.ofFn v).map p).prod • M.formalIO (List.ofFn v) := by
        simp [f]
      rw [hfw, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hprod_le (hformal_le _ hne) (norm_nonneg _) (pow_nonneg hρ_pos.le _)
  have hs_norm_sigma : Summable (fun q : Σ n : ℕ, Fin n → ι ↦ ‖f (e q)‖) := by
    rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun n ↦ (hasSum_fintype _).summable, ?_⟩
    refine Summable.of_nonneg_of_le (fun n ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_right K)
    rw [tsum_fintype]
    calc ∑ v : Fin n → ι, ‖f (List.ofFn v)‖
        ≤ ∑ _ : Fin n → ι, ρ ^ n * K := Finset.sum_le_sum fun v _ ↦ hf_norm_le n v
      _ = ((Fintype.card ι : ℝ) * ρ) ^ n * K := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_pow, mul_assoc]
      _ ≤ (1 / 2 : ℝ) ^ n * K := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hρ_pos.le) hcard_mul_ρ n) hK0
  have hs_sigma : Summable (fun q : Σ n : ℕ, Fin n → ι ↦ f (e q)) :=
    Summable.of_norm hs_norm_sigma
  refine ⟨(Equiv.summable_iff e).mp hs_sigma, ?_⟩
  let g : ℕ → Matrix Y U ℝ := fun n ↦ ∑ v : Fin n → ι, f (e ⟨n, v⟩)
  have hg_succ : ∀ k : ℕ,
      g (k + 1) =
        ∑ v : Fin (k + 1) → ι, (∏ r : Fin (k + 1), p (v r)) • M.formalIO (List.ofFn v) :=
    fun k ↦ Finset.sum_congr rfl fun v _ ↦ by
      simp [e, f, List.map_ofFn, List.prod_ofFn, Fin.prod_univ_succ]
  have hg0 : g 0 = 0 := by simp [g, e, f]
  have hg_sum : HasSum g (M.C * deltaConst S p * (1 - M.A * deltaConst S p)⁻¹ * M.B) := by
    have hdeg' : HasSum (fun k : ℕ ↦ g (k + 1))
        (M.C * deltaConst S p * (1 - M.A * deltaConst S p)⁻¹ * M.B) := by
      simpa only [hg_succ] using (hS.hasSum_evalConst_degree hp1).1
    simpa [hg0] using hdeg'.zero_add
  exact (Equiv.hasSum_iff e).mp
    (HasSum.sigma_of_hasSum hg_sum (fun n ↦ hasSum_fintype _) hs_sigma)

end ConstantContractions

end RobustControl
