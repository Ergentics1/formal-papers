module

public import PaperLib.Analysis.Matrix.Fischer
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power

import PaperLib.Analysis.Matrix.LiebConcavity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Data.Fin.Tuple.Basic
import TauCeti.Analysis.Matrix.Kronecker

/-!
# Hayashi's Pinching Inequality, Kronecker Tensor Powers, and the Golden–Thompson Inequality

For finite matrices over an `RCLike` scalar field `𝕜` ($\mathbb{R}$ or $\mathbb{C}$), with real
specializations on `Matrix n n ℝ`, this module develops under standard Lean axioms:
1. **Block pinching and Hayashi's inequality**: $\mathcal{P}_f(X) = X \odot P_f$
   (`Matrix.blockPinch`) preserves diagonal entries, trace, Hermiticity, positive
   semidefiniteness, and positive definiteness, commutes with fiberwise-constant diagonal
   matrices, satisfies $\mathrm{tr}(\mathcal{P}_f(X) D) = \mathrm{tr}(X D)$, and obeys
   $|\kappa|^{-1} X \le \mathcal{P}_f(X)$ for $X \ge 0$.
2. **Iterated Kronecker tensor powers**: `PaperLib.Analysis.Matrix.kroneckerPow`, specializing
   `Matrix.kroneckerPower`, with its `Fin.consEquiv` Kronecker peel, positivity preservation, and
   logarithmic trace-exponential multiplicativity.
3. **The Golden–Thompson inequality**: $\mathrm{Re}\,\mathrm{tr}(e^{A + B}) \le
   \mathrm{Re}\,\mathrm{tr}(e^A e^B)$ for Hermitian $A, B \in M_{n \times n}(\mathbb{K})$, with
   $2 \times 2$ commuting equality, Loewner failure, and non-Hermitian counterexamples.

## Main declarations

- `Matrix.blockPinch`, `Matrix.blockPinch_def`, `Matrix.blockPinch_apply`,
  `Matrix.posSemidef_blockPinch`, `Matrix.posDef_blockPinch`,
  `Matrix.commute_blockPinch_diagonal`, `Matrix.trace_blockPinch_mul_diagonal`,
  `Matrix.le_card_smul_blockPinch`, `Matrix.smul_le_blockPinch`,
  `Matrix.smul_le_blockPinch_complex`.
- `PaperLib.Analysis.Matrix.kroneckerPow`, `Matrix.kroneckerPow_def`,
  `PaperLib.Analysis.Matrix.kroneckerPow_apply`,
  `Matrix.kroneckerPow_succ_eq_reindex_kronecker`, `Matrix.PosDef.kroneckerPow`,
  `Matrix.re_trace_exp_add_cfc_log_kroneckerPow`.
- `Matrix.im_trace_exp_mul_exp_eq_zero`, `Matrix.re_trace_exp_mul_exp_nonneg`,
  `Matrix.re_trace_exp_add_le_re_trace_exp_mul_exp`,
  `Matrix.trace_exp_add_le_trace_exp_mul_exp_real`,
  `Matrix.IsSymm.trace_exp_add_le_trace_exp_mul_exp`,
  `Matrix.golden_thompson_commuting_eq_fin_two`, `Matrix.not_exp_add_le_exp_mul_exp_fin_two`,
  `Matrix.not_golden_thompson_of_not_isHermitian_fin_two`.

## Source correspondence

- `\label{def:gt-block-pinch}`: `Matrix.blockPinch`, `Matrix.blockPinch_def`,
  `Matrix.blockPinch_apply`, `Matrix.blockPinch_diag`, `Matrix.blockPinch_zero`,
  `Matrix.blockPinch_add`, `Matrix.blockPinch_smul`, `Matrix.conjTranspose_blockPinch`,
  `Matrix.trace_blockPinch`, `Matrix.commute_blockPinch_diagonal`,
  `Matrix.commute_blockPinch_diagonal_comp`, `Matrix.trace_blockPinch_mul_diagonal`,
  `Matrix.trace_diagonal_mul_blockPinch`.
- `\label{lem:gt-hayashi-pinch}`: `Matrix.isHermitian_blockPinch`,
  `Matrix.posSemidef_blockPinch`, `Matrix.posDef_blockPinch`, `Matrix.le_card_smul_blockPinch`,
  `Matrix.smul_le_blockPinch`, `Matrix.smul_le_blockPinch_complex`.
- `\label{def:gt-kronecker-pow}`: `PaperLib.Analysis.Matrix.kroneckerPow`,
  `Matrix.kroneckerPow_eq_kroneckerPower`, `Matrix.kroneckerPow_def`,
  `PaperLib.Analysis.Matrix.kroneckerPow_apply`, `Matrix.kroneckerPow_one_mat`,
  `PaperLib.Analysis.Matrix.kroneckerPow_mul`, `Matrix.kroneckerPow_conjTranspose`,
  `Matrix.kroneckerPow_diagonal`, `Matrix.trace_kroneckerPower`,
  `PaperLib.Analysis.Matrix.trace_kroneckerPow`,
  `Matrix.kroneckerPow_succ_eq_reindex_kronecker`.
- `\label{prop:gt-kronecker-pow-log}`: `Matrix.IsHermitian.kroneckerPow`,
  `Matrix.PosDef.kroneckerPow`, `Matrix.PosDef.kroneckerPower`,
  `Matrix.trace_exp_add_cfc_log_kroneckerPow`, `Matrix.re_trace_exp_add_cfc_log_kroneckerPow`,
  `Matrix.re_trace_exp_add_cfc_log_kroneckerPower`.
- `\label{thm:gt-golden-thompson}`: `Matrix.im_trace_exp_mul_exp_eq_zero`,
  `Matrix.ofReal_re_trace_exp_mul_exp`, `Matrix.re_trace_exp_mul_exp_nonneg`,
  `Matrix.re_trace_exp_add_le_re_trace_exp_mul_exp`,
  `Matrix.trace_exp_add_le_trace_exp_mul_exp_real`,
  `Matrix.IsSymm.trace_exp_add_le_trace_exp_mul_exp`,
  `Matrix.trace_exp_add_eq_trace_exp_mul_exp_of_commute`.
- `\label{prop:gt-witnesses}`: `Matrix.golden_thompson_commuting_eq_fin_two`,
  `Matrix.not_exp_add_le_exp_mul_exp_fin_two`,
  `Matrix.not_golden_thompson_of_not_isHermitian_fin_two`.
-/

public section

open NormedSpace
open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Matrix

noncomputable section

/-! ### Block Pinching Operator and Hayashi's Pinching Inequality -/

section BlockPinch

/-- The block-pinching operator $\mathcal{P}_f(X) = X \odot P_f$ for $f : n \to \kappa$. -/
def blockPinch {𝕜 n κ : Type*} [MulZeroOneClass 𝕜] [DecidableEq κ] (f : n → κ)
    (X : Matrix n n 𝕜) : Matrix n n 𝕜 := X ⊙ blockIndicatorMatrix 𝕜 f

/-- Definitional expansion of `Matrix.blockPinch` as a Hadamard product. -/
theorem blockPinch_def {𝕜 n κ : Type*} [MulZeroOneClass 𝕜] [DecidableEq κ] (f : n → κ)
    (X : Matrix n n 𝕜) : blockPinch f X = X ⊙ blockIndicatorMatrix 𝕜 f := by rfl

/-- Entrywise evaluation of `Matrix.blockPinch`. -/
@[simp, grind =] theorem blockPinch_apply {𝕜 n κ : Type*} [MulZeroOneClass 𝕜] [DecidableEq κ]
    (f : n → κ) (X : Matrix n n 𝕜) (i j : n) :
    blockPinch f X i j = if f i = f j then X i j else 0 := by simp [blockPinch_def]

/-- `Matrix.blockPinch` preserves every diagonal entry. -/
theorem blockPinch_diag {𝕜 n κ : Type*} [MulZeroOneClass 𝕜] [DecidableEq κ] (f : n → κ)
    (X : Matrix n n 𝕜) (i : n) : blockPinch f X i i = X i i := by simp

/-- `Matrix.blockPinch` maps zero to zero. -/
@[simp] theorem blockPinch_zero {𝕜 n κ : Type*} [MulZeroOneClass 𝕜] [DecidableEq κ] (f : n → κ) :
    blockPinch f (0 : Matrix n n 𝕜) = 0 := by ext i j; simp

/-- `Matrix.blockPinch` is additive. -/
theorem blockPinch_add {𝕜 n κ : Type*} [Semiring 𝕜] [DecidableEq κ] (f : n → κ)
    (X Y : Matrix n n 𝕜) : blockPinch f (X + Y) = blockPinch f X + blockPinch f Y := by
  ext i j; simp [ite_add_zero]

/-- `Matrix.blockPinch` commutes with scalar multiplication. -/
theorem blockPinch_smul {S 𝕜 n κ : Type*} [MulZeroOneClass 𝕜] [SMulZeroClass S 𝕜] [DecidableEq κ]
    (f : n → κ) (c : S) (X : Matrix n n 𝕜) : blockPinch f (c • X) = c • blockPinch f X := by
  ext i j; by_cases h : f i = f j <;> simp [h]

/-- `Matrix.blockPinch` commutes with conjugate transposition. -/
@[simp] theorem conjTranspose_blockPinch {𝕜 n κ : Type*} [Semiring 𝕜] [StarRing 𝕜] [DecidableEq κ]
    (f : n → κ) (X : Matrix n n 𝕜) : (blockPinch f X)ᴴ = blockPinch f Xᴴ := by
  ext i j; simp only [conjTranspose_apply, blockPinch_apply]; split_ifs <;> simp_all [eq_comm]

/-- `Matrix.blockPinch` preserves trace. -/
@[simp] theorem trace_blockPinch {R n κ : Type*} [Semiring R] [Fintype n] [DecidableEq κ]
    (f : n → κ) (X : Matrix n n R) : (blockPinch f X).trace = X.trace := by
  simp [Matrix.trace, Matrix.diag]

/-- If $d : n \to R$ is constant on fibers of $f$, `blockPinch f X` commutes with `diagonal d`. -/
theorem commute_blockPinch_diagonal {R n κ : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    [DecidableEq κ] (f : n → κ) (X : Matrix n n R) {d : n → R}
    (hd : ∀ i j, f i = f j → d i = d j) : Commute (blockPinch f X) (diagonal d) := by
  rw [Commute, SemiconjBy]; ext i j; rw [mul_diagonal, diagonal_mul, blockPinch_apply]
  by_cases h : f i = f j <;> simp [h, hd i j, mul_comm]

/-- `blockPinch f X` commutes with `diagonal (g ∘ f)`. -/
theorem commute_blockPinch_diagonal_comp {R n κ : Type*} [CommSemiring R] [Fintype n]
    [DecidableEq n] [DecidableEq κ] (f : n → κ) (X : Matrix n n R) (g : κ → R) :
    Commute (blockPinch f X) (diagonal (g ∘ f)) :=
  commute_blockPinch_diagonal f X fun _ _ h ↦ congrArg g h

/-- Right multiplication by `diagonal d` leaves the trace of `blockPinch f X` unchanged. -/
theorem trace_blockPinch_mul_diagonal {R n κ : Type*} [Semiring R] [Fintype n] [DecidableEq n]
    [DecidableEq κ] (f : n → κ) (X : Matrix n n R) (d : n → R) :
    (blockPinch f X * diagonal d).trace = (X * diagonal d).trace := by
  simp [Matrix.trace, Matrix.diag]

/-- Left multiplication by `diagonal d` leaves the trace of `blockPinch f X` unchanged. -/
theorem trace_diagonal_mul_blockPinch {R n κ : Type*} [Semiring R] [Fintype n] [DecidableEq n]
    [DecidableEq κ] (f : n → κ) (d : n → R) (X : Matrix n n R) :
    (diagonal d * blockPinch f X).trace = (diagonal d * X).trace := by
  simp [Matrix.trace, Matrix.diag]

/-- `Matrix.blockPinch` preserves Hermiticity. -/
theorem isHermitian_blockPinch {𝕜 n κ : Type*} [Semiring 𝕜] [StarRing 𝕜] [DecidableEq κ]
    (f : n → κ) {X : Matrix n n 𝕜} (hX : X.IsHermitian) : (blockPinch f X).IsHermitian := by
  rw [IsHermitian, conjTranspose_blockPinch, hX.eq]

private lemma dotProduct_star_blockPinch_mulVec {R n κ : Type*} [Semiring R] [StarRing R]
    [Fintype n] [DecidableEq κ] (f : n → κ) (X : Matrix n n R) (s : Finset κ)
    (hs : ∀ i : n, f i ∈ s) (v : n → R) :
    star v ⬝ᵥ (blockPinch f X *ᵥ v) = ∑ k ∈ s, star (fun i ↦ if f i = k then v i else 0) ⬝ᵥ
      (X *ᵥ fun i ↦ if f i = k then v i else 0) := by
  simp only [dotProduct, mulVec, blockPinch_apply, Pi.star_apply, Finset.mul_sum]
  symm; rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single (f i)]
  · by_cases h : f i = f j
    · simp [h]
    · simp [h, Ne.symm h]
  · intro k _ hk; simp [Ne.symm hk]
  · intro hfi; exact absurd (hs i) hfi

/-- `Matrix.blockPinch` preserves positive semidefiniteness. -/
theorem posSemidef_blockPinch {𝕜 n κ : Type*} [RCLike 𝕜] [Finite n] [DecidableEq κ]
    (f : n → κ) {X : Matrix n n 𝕜} (hX : X.PosSemidef) : (blockPinch f X).PosSemidef := by
  let f' : n → Set.range f := Set.rangeFactorization f
  have heq : blockPinch f X = X ⊙ blockIndicatorMatrix 𝕜 f' := by
    ext i j; simp [f', Subtype.ext_iff]
  exact heq ▸ hX.hadamard (posSemidef_blockIndicatorMatrix 𝕜 f')

/-- `Matrix.blockPinch` preserves positive definiteness. -/
theorem posDef_blockPinch {𝕜 n κ : Type*} [RCLike 𝕜] [Finite n] [DecidableEq κ]
    (f : n → κ) {X : Matrix n n 𝕜} (hX : X.PosDef) : (blockPinch f X).PosDef := by
  let _ : Fintype n := Fintype.ofFinite n
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_blockPinch f hX.isHermitian, fun v hv ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  rw [dotProduct_star_blockPinch_mulVec f X (Finset.univ.image f)
    (fun i ↦ Finset.mem_image_of_mem f (Finset.mem_univ i)) v]
  refine Finset.sum_pos' (fun k _ ↦ hX.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨f i₀, Finset.mem_image_of_mem f (Finset.mem_univ i₀),
      hX.dotProduct_mulVec_pos fun h0 ↦ hi₀ (by simpa using congrFun h0 i₀)⟩

private lemma dotProduct_star_mulVec_eq_sum_norm_sq {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {X S : Matrix n n 𝕜} (hSH : Sᴴ = S) (hSS : S * S = X) (w : n → 𝕜) :
    star w ⬝ᵥ (X *ᵥ w) = ((∑ i : n, ‖(S *ᵥ w) i‖ ^ 2 : ℝ) : 𝕜) := by
  calc star w ⬝ᵥ (X *ᵥ w) = star w ⬝ᵥ (Sᴴ *ᵥ (S *ᵥ w)) := by rw [hSH, mulVec_mulVec, hSS]
    _ = (star w ᵥ* Sᴴ) ⬝ᵥ (S *ᵥ w) := dotProduct_mulVec (star w) Sᴴ (S *ᵥ w)
    _ = star (S *ᵥ w) ⬝ᵥ (S *ᵥ w) := by rw [← star_mulVec]
    _ = ((∑ i : n, ‖(S *ᵥ w) i‖ ^ 2 : ℝ) : 𝕜) := by
      rw [RCLike.ofReal_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow]

/-- **Hayashi's pinching inequality** (cleared-denominator form):
$X \le |\kappa|\,\mathcal{P}_f(X)$. -/
theorem le_card_smul_blockPinch {𝕜 n κ : Type*} [RCLike 𝕜] [Finite n] [Fintype κ] [DecidableEq κ]
    (f : n → κ) {X : Matrix n n 𝕜} (hX : X.PosSemidef) :
    X ≤ (Fintype.card κ : ℝ) • blockPinch f X := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  let S : Matrix n n 𝕜 := CFC.sqrt X
  have hSH : Sᴴ = S := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.eq
  have hSS : S * S = X := CFC.sqrt_mul_sqrt_self X hX.nonneg
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, star_trivial,
      (isHermitian_blockPinch f hX.isHermitian).eq, hX.isHermitian.eq], fun v ↦ ?_⟩
  let vk : κ → n → 𝕜 := fun k i ↦ if f i = k then v i else 0
  have hv_sum : ∑ k : κ, vk k = v := by
    ext i; simp [vk, Finset.sum_apply, Finset.sum_ite_eq, Finset.mem_univ]
  have hcoord (i : n) :
      ‖(S *ᵥ v) i‖ ^ 2 ≤ (Fintype.card κ : ℝ) * ∑ k : κ, ‖(S *ᵥ vk k) i‖ ^ 2 := by
    have hS_sum : (S *ᵥ v) i = ∑ k : κ, (S *ᵥ vk k) i := by
      rw [← hv_sum, mulVec_sum, Finset.sum_apply]
    rw [hS_sum]
    calc ‖∑ k : κ, (S *ᵥ vk k) i‖ ^ 2 ≤ (∑ k : κ, 1 * ‖(S *ᵥ vk k) i‖) ^ 2 := by
          simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (∑ _ : κ, (1 : ℝ) ^ 2) * ∑ k : κ, ‖(S *ᵥ vk k) i‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (Fintype.card κ : ℝ) * ∑ k : κ, ‖(S *ᵥ vk k) i‖ ^ 2 := by simp
  have hsum_le : ∑ i : n, ‖(S *ᵥ v) i‖ ^ 2 ≤
      (Fintype.card κ : ℝ) * ∑ k : κ, ∑ i : n, ‖(S *ᵥ vk k) i‖ ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq (by rw [← Finset.mul_sum, Finset.sum_comm])
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, RCLike.real_smul_eq_coe_mul,
    dotProduct_star_blockPinch_mulVec f X Finset.univ (fun _ ↦ Finset.mem_univ _) v,
    dotProduct_star_mulVec_eq_sum_norm_sq hSH hSS v]
  have hpinch_eq : (∑ k : κ, star (vk k) ⬝ᵥ (X *ᵥ vk k)) =
      ((∑ k : κ, ∑ i : n, ‖(S *ᵥ vk k) i‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.ofReal_sum]
    exact Finset.sum_congr rfl fun k _ ↦ dotProduct_star_mulVec_eq_sum_norm_sq hSH hSS (vk k)
  change 0 ≤ ↑(Fintype.card κ : ℝ) * (∑ k : κ, star (vk k) ⬝ᵥ (X *ᵥ vk k)) -
    ((∑ i : n, ‖(S *ᵥ v) i‖ ^ 2 : ℝ) : 𝕜)
  rw [hpinch_eq, ← RCLike.ofReal_mul, ← RCLike.ofReal_sub, RCLike.ofReal_nonneg]; linarith

/-- **Hayashi's pinching inequality**: $|\kappa|^{-1} X \le \mathcal{P}_f(X)$ for $X \ge 0$. -/
theorem smul_le_blockPinch {𝕜 n κ : Type*} [RCLike 𝕜] [Finite n] [Fintype κ] [DecidableEq κ]
    (f : n → κ) {X : Matrix n n 𝕜} (hX : X.PosSemidef) :
    (Fintype.card κ : ℝ)⁻¹ • X ≤ blockPinch f X := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have : IsEmpty n := Function.isEmpty f; exact le_of_eq (Subsingleton.elim _ _)
  · have hpos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
    have hle := Matrix.le_iff.mp (le_card_smul_blockPinch f hX)
    rw [Matrix.le_iff, show blockPinch f X - (Fintype.card κ : ℝ)⁻¹ • X =
      (Fintype.card κ : ℝ)⁻¹ • ((Fintype.card κ : ℝ) • blockPinch f X - X) by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]]
    exact hle.smul (inv_nonneg.mpr hpos.le)

/-- Complex specialization of **Hayashi's pinching inequality**. -/
theorem smul_le_blockPinch_complex {n κ : Type*} [Finite n] [Fintype κ] [DecidableEq κ]
    (f : n → κ) {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    (Fintype.card κ : ℝ)⁻¹ • X ≤ blockPinch f X := smul_le_blockPinch f hX

end BlockPinch

end

end Matrix

/-! ### Iterated Kronecker Tensor Power -/

namespace PaperLib.Analysis.Matrix

noncomputable section

/-- The $N$-fold Kronecker tensor power $A^{\otimes N}$ on `Fin N → n`. -/
def kroneckerPow {R n : Type*} [CommMonoid R] (A : Matrix n n R) (N : ℕ) :
    Matrix (Fin N → n) (Fin N → n) R := A.kroneckerPower (Fin N)

/-- Entrywise evaluation of `PaperLib.Analysis.Matrix.kroneckerPow`. -/
@[simp, grind =] theorem kroneckerPow_apply {R n : Type*} [CommMonoid R] (A : Matrix n n R)
    (N : ℕ) (α β : Fin N → n) : kroneckerPow A N α β = ∏ r : Fin N, A (α r) (β r) :=
  Matrix.kroneckerPower_apply (Fin N) A α β

/-- `PaperLib.Analysis.Matrix.kroneckerPow` is multiplicative:
$(A B)^{\otimes N} = A^{\otimes N} B^{\otimes N}$. -/
theorem kroneckerPow_mul {R n : Type*} [CommSemiring R] [Fintype n] (A B : Matrix n n R) (N : ℕ) :
    kroneckerPow (A * B) N = kroneckerPow A N * kroneckerPow B N :=
  Matrix.kroneckerPower_mul A B

/-- The trace of `PaperLib.Analysis.Matrix.kroneckerPow A N` equals `A.trace ^ N`. -/
@[simp] theorem trace_kroneckerPow {R n : Type*} [CommSemiring R] [Fintype n] (A : Matrix n n R)
    (N : ℕ) : (kroneckerPow A N).trace = A.trace ^ N := by
  calc (kroneckerPow A N).trace = ∑ α : Fin N → n, ∏ r : Fin N, A (α r) (α r) := by
        simp [Matrix.trace, Matrix.diag]
    _ = ∏ _ : Fin N, ∑ i : n, A i i := (Fintype.prod_sum fun (_ : Fin N) (i : n) ↦ A i i).symm
    _ = A.trace ^ N := by simp [Matrix.trace, Matrix.diag]

end

end PaperLib.Analysis.Matrix

namespace Matrix

open PaperLib.Analysis.Matrix

noncomputable section

section KroneckerPow

/-- `PaperLib.Analysis.Matrix.kroneckerPow A N` coincides with `A.kroneckerPower (Fin N)`. -/
theorem kroneckerPow_eq_kroneckerPower {R n : Type*} [CommMonoid R] (A : Matrix n n R) (N : ℕ) :
    kroneckerPow A N = A.kroneckerPower (Fin N) := by rfl

/-- Entrywise `Matrix.of` expansion of `PaperLib.Analysis.Matrix.kroneckerPow`. -/
theorem kroneckerPow_def {R n : Type*} [CommMonoid R] (A : Matrix n n R) (N : ℕ) :
    kroneckerPow A N = Matrix.of fun α β ↦ ∏ r : Fin N, A (α r) (β r) := by ext α β; simp

/-- The $N$-fold Kronecker tensor power of the identity matrix is the identity matrix. -/
@[simp] theorem kroneckerPow_one_mat {R n : Type*} [CommMonoidWithZero R] [DecidableEq n]
    (N : ℕ) : kroneckerPow (1 : Matrix n n R) N = 1 := by
  rw [kroneckerPow_eq_kroneckerPower, kroneckerPower_one]

/-- `Matrix.kroneckerPower` commutes with conjugate transposition. -/
private theorem conjTranspose_kroneckerPower {R m n κ : Type*} [CommSemiring R] [StarRing R]
    [Fintype κ] (A : Matrix m n R) : (A.kroneckerPower κ)ᴴ = Aᴴ.kroneckerPower κ := by
  ext α β; simp [kroneckerPower_apply]

/-- `PaperLib.Analysis.Matrix.kroneckerPow` commutes with conjugate transposition. -/
@[simp] theorem kroneckerPow_conjTranspose {R n : Type*} [CommSemiring R] [StarRing R]
    (A : Matrix n n R) (N : ℕ) : (kroneckerPow A N)ᴴ = kroneckerPow Aᴴ N := by
  rw [kroneckerPow_eq_kroneckerPower, kroneckerPow_eq_kroneckerPower,
    conjTranspose_kroneckerPower]

/-- The $N$-fold Kronecker tensor power of a diagonal matrix is diagonal with product entries. -/
@[simp] theorem kroneckerPow_diagonal {R n : Type*} [CommMonoidWithZero R] [DecidableEq n]
    (d : n → R) (N : ℕ) :
    kroneckerPow (diagonal d) N = diagonal fun α : Fin N → n ↦ ∏ r : Fin N, d (α r) := by
  rw [kroneckerPow_eq_kroneckerPower, kroneckerPower_diagonal]

/-- The trace of `A.kroneckerPower κ` equals `A.trace ^ Fintype.card κ`. -/
theorem trace_kroneckerPower {R n κ : Type*} [CommSemiring R] [Fintype n] [Fintype κ]
    [DecidableEq κ] (A : Matrix n n R) :
    (A.kroneckerPower κ).trace = A.trace ^ Fintype.card κ := by
  calc (A.kroneckerPower κ).trace = ∑ α : κ → n, ∏ r : κ, A (α r) (α r) := by
        simp [Matrix.trace, Matrix.diag]
    _ = ∏ _ : κ, ∑ i : n, A i i := (Fintype.prod_sum fun (_ : κ) (i : n) ↦ A i i).symm
    _ = A.trace ^ Fintype.card κ := by simp [Matrix.trace, Matrix.diag]

/-- Inductive Kronecker peel along `Fin.consEquiv`. -/
theorem kroneckerPow_succ_eq_reindex_kronecker {R n : Type*} [CommMonoid R] (A : Matrix n n R)
    (N : ℕ) : kroneckerPow A (N + 1) = Matrix.reindex (Fin.consEquiv fun _ : Fin (N + 1) ↦ n)
      (Fin.consEquiv fun _ : Fin (N + 1) ↦ n) (A ⊗ₖ kroneckerPow A N) := by
  ext α β; simp only [kroneckerPow_apply, reindex_apply, submatrix_apply, kroneckerMap_apply]
  have hα : (Fin.consEquiv fun _ : Fin (N + 1) ↦ n).symm α = (α 0, Fin.tail α) := rfl
  have hβ : (Fin.consEquiv fun _ : Fin (N + 1) ↦ n).symm β = (β 0, Fin.tail β) := rfl
  rw [hα, hβ, Fin.prod_univ_succ]; rfl

/-- `PaperLib.Analysis.Matrix.kroneckerPow` preserves Hermiticity. -/
theorem IsHermitian.kroneckerPow {R n : Type*} [CommSemiring R] [StarRing R] {A : Matrix n n R}
    (hA : A.IsHermitian) (N : ℕ) : (kroneckerPow A N).IsHermitian := by
  rw [IsHermitian, kroneckerPow_conjTranspose, hA.eq]

/-- `PaperLib.Analysis.Matrix.kroneckerPow` preserves positive definiteness. -/
theorem PosDef.kroneckerPow {𝕜 n : Type*} [RCLike 𝕜] [Finite n] {A : Matrix n n 𝕜}
    (hA : A.PosDef) (N : ℕ) : (kroneckerPow A N).PosDef := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  induction N with
  | zero =>
    have h0 : PaperLib.Analysis.Matrix.kroneckerPow A 0 =
        (1 : Matrix (Fin 0 → n) (Fin 0 → n) 𝕜) := by
      ext α β; rw [Subsingleton.elim α β, one_apply_eq, kroneckerPow_apply]; simp
    rw [h0]; exact PosDef.one
  | succ N ih =>
    rw [kroneckerPow_succ_eq_reindex_kronecker, reindex_apply]
    exact (hA.kronecker ih).submatrix (Fin.consEquiv fun _ : Fin (N + 1) ↦ n).symm.injective

/-- `Matrix.kroneckerPower` preserves positive definiteness for any finite exponent type `κ`. -/
theorem PosDef.kroneckerPower {𝕜 n κ : Type*} [RCLike 𝕜] [Finite n] [Fintype κ]
    {A : Matrix n n 𝕜} (hA : A.PosDef) : (A.kroneckerPower κ).PosDef := by
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let E : (κ → n) ≃ (Fin (Fintype.card κ) → n) := Equiv.piCongrLeft' (fun _ ↦ n) e
  have hsub : A.kroneckerPower κ =
      (PaperLib.Analysis.Matrix.kroneckerPow A (Fintype.card κ)).submatrix E E := by
    ext α β; rw [submatrix_apply, kroneckerPower_apply, kroneckerPow_apply]
    exact (e.symm.prod_comp fun k ↦ A (α k) (β k)).symm
  rw [hsub]; exact (hA.kroneckerPow (Fintype.card κ)).submatrix E.injective

private lemma trace_reindex_self {R m m' : Type*} [AddCommMonoid R] [Fintype m] [Fintype m']
    (e : m ≃ m') (M : Matrix m m R) : (Matrix.reindex e e M).trace = M.trace :=
  e.symm.sum_comp fun i ↦ M i i

private lemma isHermitian_cfc_real {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (f : ℝ → ℝ) (A : Matrix m m 𝕜) : (cfc f A).IsHermitian := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix m m 𝕜) := Matrix.l2OpNormedAlgebraReal
  exact isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.cfc

private lemma exp_reindex_self {𝕜 m m' : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype m'] [DecidableEq m'] (e : m ≃ m') (X : Matrix m m 𝕜) :
    exp (Matrix.reindex e e X) = Matrix.reindex e e (exp X) := by
  open scoped Matrix.Norms.Operator in
  let φ : Matrix m m 𝕜 ≃ₐ[ℚ] Matrix m' m' 𝕜 := Matrix.reindexAlgEquiv ℚ 𝕜 e
  have hcont : Continuous φ :=
    continuous_matrix fun i j ↦ (continuous_apply (e.symm j)).comp (continuous_apply (e.symm i))
  exact (NormedSpace.map_exp φ hcont X).symm

private lemma cfc_log_reindex_self {𝕜 m m' : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype m'] [DecidableEq m'] (e : m ≃ m') {P : Matrix m m 𝕜} (hP : P.PosDef) :
    cfc Real.log (Matrix.reindex e e P) = Matrix.reindex e e (cfc Real.log P) := by
  have hH : (Matrix.reindex e e (cfc Real.log P)).IsHermitian := by
    ext i j
    simpa [reindex_apply] using (isHermitian_cfc_real Real.log P).apply (e.symm i) (e.symm j)
  rw [← (by rw [exp_reindex_self, hP.exp_cfc_log] :
    exp (Matrix.reindex e e (cfc Real.log P)) = Matrix.reindex e e P), hH.cfc_log_exp]

private lemma cfc_log_one_mat {𝕜 p : Type*} [RCLike 𝕜] [Fintype p] [DecidableEq p] :
    cfc Real.log (1 : Matrix p p 𝕜) = 0 := by
  simpa only [NormedSpace.exp_zero] using
    (isHermitian_zero : (0 : Matrix p p 𝕜).IsHermitian).cfc_log_exp

private lemma exp_kronecker_one_of_isHermitian {𝕜 m p : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] [Fintype p] [DecidableEq p] {X : Matrix m m 𝕜} (hX : X.IsHermitian) :
    exp (X ⊗ₖ (1 : Matrix p p 𝕜)) = exp X ⊗ₖ (1 : Matrix p p 𝕜) := by
  have hlog := hX.posDef_exp.cfc_log_kronecker (PosDef.one : (1 : Matrix p p 𝕜).PosDef)
  rw [hX.cfc_log_exp, cfc_log_one_mat, kronecker_zero, add_zero] at hlog
  rw [← hlog, (hX.posDef_exp.kronecker PosDef.one).exp_cfc_log]

private lemma exp_one_kronecker_of_isHermitian {𝕜 m p : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] [Fintype p] [DecidableEq p] {Y : Matrix p p 𝕜} (hY : Y.IsHermitian) :
    exp ((1 : Matrix m m 𝕜) ⊗ₖ Y) = (1 : Matrix m m 𝕜) ⊗ₖ exp Y := by
  have hlog := (PosDef.one : (1 : Matrix m m 𝕜).PosDef).cfc_log_kronecker hY.posDef_exp
  rw [hY.cfc_log_exp, cfc_log_one_mat, zero_kronecker, zero_add] at hlog
  rw [← hlog, (PosDef.one.kronecker hY.posDef_exp).exp_cfc_log]

/-- Multiplicativity of the trace exponential of sums of Kronecker-power logarithms. -/
theorem trace_exp_add_cfc_log_kroneckerPow {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) (N : ℕ) :
    (exp (cfc Real.log (kroneckerPow A N) + cfc Real.log (kroneckerPow B N))).trace =
      ((exp (cfc Real.log A + cfc Real.log B)).trace) ^ N := by
  induction N with
  | zero =>
    have h0 (M : Matrix n n 𝕜) : kroneckerPow M 0 = 1 := by
      ext α β; rw [Subsingleton.elim α β, one_apply_eq, kroneckerPow_apply]; simp
    rw [h0 A, h0 B, cfc_log_one_mat, add_zero, NormedSpace.exp_zero, pow_zero]
    simp [Matrix.trace]
  | succ N ih =>
    let e := Fin.consEquiv fun _ : Fin (N + 1) ↦ n
    let X : Matrix n n 𝕜 := cfc Real.log A + cfc Real.log B
    let Y : Matrix (Fin N → n) (Fin N → n) 𝕜 :=
      cfc Real.log (kroneckerPow A N) + cfc Real.log (kroneckerPow B N)
    have hXH : X.IsHermitian := (isHermitian_cfc_real _ A).add (isHermitian_cfc_real _ B)
    have hYH : Y.IsHermitian :=
      (isHermitian_cfc_real _ (kroneckerPow A N)).add (isHermitian_cfc_real _ (kroneckerPow B N))
    have hadd (U V : Matrix (n × (Fin N → n)) (n × (Fin N → n)) 𝕜) :
        Matrix.reindex e e U + Matrix.reindex e e V = Matrix.reindex e e (U + V) := by ext; simp
    have hsum : cfc Real.log (kroneckerPow A (N + 1)) + cfc Real.log (kroneckerPow B (N + 1)) =
        Matrix.reindex e e ((X ⊗ₖ 1) + (1 ⊗ₖ Y)) := by
      rw [kroneckerPow_succ_eq_reindex_kronecker A N, kroneckerPow_succ_eq_reindex_kronecker B N,
        cfc_log_reindex_self e (hA.kronecker (hA.kroneckerPow N)),
        cfc_log_reindex_self e (hB.kronecker (hB.kroneckerPow N)), hadd,
        hA.cfc_log_kronecker (hA.kroneckerPow N), hB.cfc_log_kronecker (hB.kroneckerPow N)]
      congr 1; simp only [X, Y, add_kronecker, kronecker_add]; abel
    have hcomm :
        Commute (X ⊗ₖ (1 : Matrix (Fin N → n) (Fin N → n) 𝕜)) ((1 : Matrix n n 𝕜) ⊗ₖ Y) := by
      rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul,
        mul_one, one_mul, mul_one, one_mul]
    rw [hsum, exp_reindex_self, Matrix.exp_add_of_commute _ _ hcomm,
      exp_kronecker_one_of_isHermitian hXH, exp_one_kronecker_of_isHermitian hYH,
      ← mul_kronecker_mul, mul_one, one_mul, trace_reindex_self, trace_kronecker, ih, pow_succ']

/-- Real-part trace-exponential tensor-power identity for `Matrix.kroneckerPow`. -/
theorem re_trace_exp_add_cfc_log_kroneckerPow {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) (N : ℕ) :
    RCLike.re (exp (cfc Real.log (kroneckerPow A N) + cfc Real.log (kroneckerPow B N))).trace =
      (RCLike.re (exp (cfc Real.log A + cfc Real.log B)).trace) ^ N := by
  have hXH : (cfc Real.log A + cfc Real.log B).IsHermitian :=
    (isHermitian_cfc_real _ A).add (isHermitian_cfc_real _ B)
  have hreal : ((RCLike.re (exp (cfc Real.log A + cfc Real.log B)).trace : ℝ) : 𝕜) =
      (exp (cfc Real.log A + cfc Real.log B)).trace := by
    refine RCLike.conj_eq_iff_re.mp ?_
    rw [← RCLike.star_def, ← trace_conjTranspose, hXH.posDef_exp.isHermitian.eq]
  conv_lhs =>
    rw [trace_exp_add_cfc_log_kroneckerPow hA hB N, ← hreal,
      ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- Real-part trace-exponential tensor-power identity for `Matrix.kroneckerPower`. -/
theorem re_trace_exp_add_cfc_log_kroneckerPower {𝕜 n κ : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] [Fintype κ] [DecidableEq κ] {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) : RCLike.re
      (exp (cfc Real.log (A.kroneckerPower κ) + cfc Real.log (B.kroneckerPower κ))).trace =
      (RCLike.re (exp (cfc Real.log A + cfc Real.log B)).trace) ^ Fintype.card κ := by
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let E : (Fin (Fintype.card κ) → n) ≃ (κ → n) := (Equiv.piCongrLeft' (fun _ ↦ n) e).symm
  have hE (M : Matrix n n 𝕜) :
      M.kroneckerPower κ = Matrix.reindex E E (kroneckerPow M (Fintype.card κ)) := by
    ext α β; rw [kroneckerPower_apply, reindex_apply, submatrix_apply, kroneckerPow_apply]
    exact (e.symm.prod_comp fun k ↦ M (α k) (β k)).symm
  have hadd (U V : Matrix (Fin (Fintype.card κ) → n) (Fin (Fintype.card κ) → n) 𝕜) :
      Matrix.reindex E E U + Matrix.reindex E E V = Matrix.reindex E E (U + V) := by ext; simp
  rw [hE A, hE B, cfc_log_reindex_self E (hA.kroneckerPow _),
    cfc_log_reindex_self E (hB.kroneckerPow _), hadd, exp_reindex_self, trace_reindex_self]
  exact re_trace_exp_add_cfc_log_kroneckerPow hA hB (Fintype.card κ)

end KroneckerPow

/-! ### The Golden–Thompson Inequality -/

section GoldenThompson

private lemma exp_ofReal {𝕜 : Type*} [RCLike 𝕜] (r : ℝ) : exp (r : 𝕜) = (Real.exp r : 𝕜) := by
  rw [Real.exp_eq_exp_ℝ, ← RCLike.algebraMap_eq_ofReal, NormedSpace.algebraMap_exp_comm r]

private lemma exp_pi_apply {𝕜 m : Type*} [RCLike 𝕜] [Finite m] (v : m → 𝕜) (i : m) :
    exp v i = exp (v i) := by
  let _ : Fintype m := Fintype.ofFinite m
  exact NormedSpace.map_exp (Pi.evalAlgHom ℚ (fun _ : m ↦ 𝕜) i) (continuous_apply i) v

private lemma exp_real_smul_one {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] (r : ℝ) :
    exp (r • (1 : Matrix m m 𝕜)) = Real.exp r • (1 : Matrix m m 𝕜) := by
  have hd (s : ℝ) : s • (1 : Matrix m m 𝕜) = diagonal fun _ : m ↦ (s : 𝕜) := by
    ext i j; by_cases h : i = j <;> simp [h, RCLike.real_smul_eq_coe_mul]
  rw [hd r, hd (Real.exp r), Matrix.exp_diagonal]
  congr 1; ext i; rw [exp_pi_apply, exp_ofReal]

private lemma cfc_log_smul_posDef {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    {P : Matrix m m 𝕜} (hP : P.PosDef) {c : ℝ} (hc : 0 < c) :
    cfc Real.log (c • P) = Real.log c • (1 : Matrix m m 𝕜) + cfc Real.log P := by
  let L : Matrix m m 𝕜 := cfc Real.log P
  have hH : (Real.log c • (1 : Matrix m m 𝕜) + L).IsHermitian :=
    (by rw [IsHermitian, conjTranspose_smul, star_trivial, conjTranspose_one] :
      (Real.log c • (1 : Matrix m m 𝕜)).IsHermitian).add (isHermitian_cfc_real Real.log P)
  have hexp : exp (Real.log c • (1 : Matrix m m 𝕜) + L) = c • P := by
    rw [Matrix.exp_add_of_commute _ _ ((Commute.one_left L).smul_left (Real.log c)),
      exp_real_smul_one, Real.exp_log hc, hP.exp_cfc_log, smul_mul_assoc, one_mul]
  rw [← hexp, hH.cfc_log_exp]

private def wordTypeProfile {n : Type*} [DecidableEq n] {N : ℕ} (α : Fin N → n) (i : n) :
    Fin (N + 1) :=
  ⟨(Finset.univ.filter fun r : Fin N ↦ α r = i).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N))⟩

private lemma sum_eq_of_wordTypeProfile_eq {n : Type*} [DecidableEq n] {N : ℕ}
    (μ : n → ℝ) {α β : Fin N → n} (h : wordTypeProfile α = wordTypeProfile β) :
    ∑ r : Fin N, μ (α r) = ∑ r : Fin N, μ (β r) := by
  let s : Finset n := Finset.univ.image α ∪ Finset.univ.image β
  have hfib (γ : Fin N → n) (hγ : ∀ r : Fin N, γ r ∈ s) :
      ∑ r : Fin N, μ (γ r) = ∑ i ∈ s, ((wordTypeProfile γ i : ℕ) : ℝ) * μ i := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := s) fun r _ ↦ hγ r]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc ∑ r ∈ Finset.univ.filter (fun r ↦ γ r = i), μ (γ r)
        = ∑ _r ∈ Finset.univ.filter (fun r ↦ γ r = i), μ i :=
          Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
      _ = ((wordTypeProfile γ i : ℕ) : ℝ) * μ i := by simp [wordTypeProfile]
  rw [hfib α fun r ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
    hfib β fun r ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), h]

private lemma trace_exp_mul_exp_eq_sandwich {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A B : Matrix n n 𝕜) :
    (exp A * exp B).trace = (exp ((1 / 2 : ℝ) • B) * exp A * exp ((1 / 2 : ℝ) • B)).trace := by
  have hhalf : exp B = exp ((1 / 2 : ℝ) • B) * exp ((1 / 2 : ℝ) • B) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]; norm_num
  rw [hhalf, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm (exp A * exp ((1 / 2 : ℝ) • B)) (exp ((1 / 2 : ℝ) • B)),
    Matrix.mul_assoc]

/-- For Hermitian $A, B \in M_{n \times n}(\mathbb{K})$,
$\mathrm{Im}\,\mathrm{tr}(e^A e^B) = 0$. -/
theorem im_trace_exp_mul_exp_eq_zero {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    RCLike.im (exp A * exp B).trace = 0 := by
  have hBH : ((1 / 2 : ℝ) • B).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, star_trivial, hB.eq]
  let S : Matrix n n 𝕜 := exp ((1 / 2 : ℝ) • B)
  have hsandH : (S * exp A * S).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hBH.posDef_exp.isHermitian.eq,
      hA.posDef_exp.isHermitian.eq, ← Matrix.mul_assoc]
  rw [trace_exp_mul_exp_eq_sandwich A B]; refine RCLike.conj_eq_iff_im.mp ?_
  rw [← RCLike.star_def, ← trace_conjTranspose, hsandH.eq]

/-- For Hermitian $A, B \in M_{n \times n}(\mathbb{K})$,
$((\mathrm{Re}\,\mathrm{tr}(e^A e^B) : \mathbb{R}) : \mathbb{K}) = \mathrm{tr}(e^A e^B)$. -/
theorem ofReal_re_trace_exp_mul_exp {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((RCLike.re (exp A * exp B).trace : ℝ) : 𝕜) = (exp A * exp B).trace :=
  RCLike.conj_eq_iff_re.mp (RCLike.conj_eq_iff_im.mpr (im_trace_exp_mul_exp_eq_zero hA hB))

/-- For Hermitian $A, B \in M_{n \times n}(\mathbb{K})$,
$0 \le \mathrm{Re}\,\mathrm{tr}(e^A e^B)$. -/
theorem re_trace_exp_mul_exp_nonneg {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    0 ≤ RCLike.re (exp A * exp B).trace := by
  have hBH : ((1 / 2 : ℝ) • B).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, star_trivial, hB.eq]
  let S : Matrix n n 𝕜 := exp ((1 / 2 : ℝ) • B)
  have hsand : S * exp A * S = Sᴴ * exp A * S := by rw [hBH.posDef_exp.isHermitian.eq]
  have hPSD : (S * exp A * S).PosSemidef :=
    hsand ▸ hA.posDef_exp.posSemidef.conjTranspose_mul_mul_same S
  rw [trace_exp_mul_exp_eq_sandwich A B, Matrix.trace]; simp only [diag_apply, map_sum]
  exact Finset.sum_nonneg fun i _ ↦ (RCLike.nonneg_iff.mp (hPSD.diag_nonneg)).1

private lemma re_trace_exp_add_diagonal_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (μ : n → ℝ) :
    RCLike.re (exp (A + diagonal fun i ↦ (μ i : 𝕜))).trace ≤
      RCLike.re (exp A * exp (diagonal fun i ↦ (μ i : 𝕜))).trace := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [Matrix.trace]
  let _ : Nonempty n := hn
  let D : Matrix n n 𝕜 := diagonal fun i ↦ (μ i : 𝕜)
  have hD : D.IsHermitian := by ext i j; by_cases h : i = j <;> simp [D, h, Ne.symm]
  let P : Matrix n n 𝕜 := exp A
  let Q : Matrix n n 𝕜 := exp D
  have hP : P.PosDef := hA.posDef_exp
  have hQ : Q.PosDef := hD.posDef_exp
  have hQ_diag : Q = diagonal fun i ↦ (Real.exp (μ i) : 𝕜) := by
    rw [show Q = exp (diagonal fun i ↦ (μ i : 𝕜)) from rfl, Matrix.exp_diagonal]
    congr 1; ext i; rw [exp_pi_apply, exp_ofReal]
  let x : ℝ := RCLike.re (exp (A + D)).trace
  let y : ℝ := RCLike.re (P * Q).trace
  have hx_pos : 0 < x := by
    have hPD : (exp (A + D)).PosDef := (hA.add hD).posDef_exp
    have hdiag_pos (i : n) : 0 < RCLike.re (exp (A + D) i i) := by
      let v : n → 𝕜 := Pi.single i (1 : 𝕜)
      have hv : v ≠ 0 := fun h ↦ (one_ne_zero : (1 : 𝕜) ≠ 0) (by simpa [v] using congrFun h i)
      have hp := (posDef_iff_dotProduct_mulVec.mp hPD).2 hv
      have hval : star v ⬝ᵥ (exp (A + D) *ᵥ v) = exp (A + D) i i := by simp [v, mulVec_single]
      rw [hval] at hp; exact (RCLike.pos_iff.mp hp).1
    rw [show x = ∑ i : n, RCLike.re (exp (A + D) i i) by simp [x, Matrix.trace, Matrix.diag]]
    exact Finset.sum_pos (fun i _ ↦ hdiag_pos i) Finset.univ_nonempty
  have hy_nonneg : 0 ≤ y := re_trace_exp_mul_exp_nonneg hA hD
  have hpow_bound (N : ℕ) : x ^ N ≤ ((N + 1 : ℝ) ^ Fintype.card n) * y ^ N := by
    let PN : Matrix (Fin N → n) (Fin N → n) 𝕜 := kroneckerPow P N
    let QN : Matrix (Fin N → n) (Fin N → n) 𝕜 := kroneckerPow Q N
    have hPN : PN.PosDef := hP.kroneckerPow N
    have hQN : QN.PosDef := hQ.kroneckerPow N
    let f : (Fin N → n) → (n → Fin (N + 1)) := wordTypeProfile
    let BN : Matrix (Fin N → n) (Fin N → n) 𝕜 := blockPinch f PN
    have hBN : BN.PosDef := posDef_blockPinch f hPN
    let M : ℝ := (N + 1 : ℝ) ^ Fintype.card n
    have hM_pos : 0 < M := by positivity
    have hpinch : M⁻¹ • PN ≤ BN := by simpa [M] using smul_le_blockPinch f hPN.posSemidef
    have hlog_le : cfc Real.log (M⁻¹ • PN) ≤ cfc Real.log BN :=
      cfc_log_le_cfc_log_of_le (hPN.smul (inv_pos.mpr hM_pos)) hpinch
    have hQN_diag : QN = diagonal fun α : Fin N → n ↦ ∏ r : Fin N, (Real.exp (μ (α r)) : 𝕜) := by
      simp [QN, hQ_diag]
    let dN : (Fin N → n) → 𝕜 := fun α ↦ ((∑ r : Fin N, μ (α r) : ℝ) : 𝕜)
    have hdN_H : (diagonal dN).IsHermitian := by
      ext α β; by_cases h : α = β <;> simp [dN, h, Ne.symm]
    have hexp_dN : exp (diagonal dN) = QN := by
      rw [Matrix.exp_diagonal, hQN_diag]; congr 1; ext α
      rw [exp_pi_apply, show dN α = ((∑ r : Fin N, μ (α r) : ℝ) : 𝕜) from rfl, exp_ofReal,
        Real.exp_sum, RCLike.ofReal_prod]
    have hlog_QN : cfc Real.log QN = diagonal dN := by rw [← hexp_dN, hdN_H.cfc_log_exp]
    have hcomm_BN : Commute BN (cfc Real.log QN) := by
      rw [hlog_QN]
      exact commute_blockPinch_diagonal f PN fun α β hαβ ↦
        congrArg RCLike.ofReal (sum_eq_of_wordTypeProfile_eq μ hαβ)
    have hcomm_log : Commute (cfc Real.log BN) (cfc Real.log QN) := by
      open scoped Matrix.Norms.L2Operator in
      let _ : NormedAlgebra ℝ (Matrix (Fin N → n) (Fin N → n) 𝕜) := Matrix.l2OpNormedAlgebraReal
      exact Commute.cfc_real hcomm_BN Real.log
    have htr_le := re_trace_exp_le_of_le
      ((isHermitian_cfc_real _ _).add (isHermitian_cfc_real _ _))
      (add_le_add_left hlog_le (cfc Real.log QN))
    have hLHS_eq :
        RCLike.re (exp (cfc Real.log (M⁻¹ • PN) + cfc Real.log QN)).trace = M⁻¹ * x ^ N := by
      let S : Matrix (Fin N → n) (Fin N → n) 𝕜 := cfc Real.log PN + cfc Real.log QN
      rw [cfc_log_smul_posDef hPN (inv_pos.mpr hM_pos), add_assoc,
        Matrix.exp_add_of_commute _ _ ((Commute.one_left S).smul_left (Real.log M⁻¹)),
        exp_real_smul_one, Real.exp_log (inv_pos.mpr hM_pos), smul_mul_assoc, one_mul,
        trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.mul_re, RCLike.ofReal_re,
        RCLike.ofReal_im, zero_mul, sub_zero]
      congr 1
      have hpow := re_trace_exp_add_cfc_log_kroneckerPow hP hQ N
      rwa [hA.cfc_log_exp, hD.cfc_log_exp] at hpow
    have hRHS_eq : RCLike.re (exp (cfc Real.log BN + cfc Real.log QN)).trace = y ^ N := by
      rw [Matrix.exp_add_of_commute _ _ hcomm_log, hBN.exp_cfc_log, hQN.exp_cfc_log, hQN_diag,
        trace_blockPinch_mul_diagonal, ← hQN_diag, ← kroneckerPow_mul, trace_kroneckerPow,
        ← ofReal_re_trace_exp_mul_exp hA hD, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    rw [hLHS_eq, hRHS_eq] at htr_le; exact (inv_mul_le_iff₀ hM_pos).mp htr_le
  have hy_pos : 0 < y := by
    rcases eq_or_lt_of_le hy_nonneg with hy0 | hy_pos
    · have h1 := hpow_bound 1; simp [← hy0] at h1; linarith
    · exact hy_pos
  have hlog_le : Real.log x ≤ Real.log y := by
    by_contra hlt; push Not at hlt
    set δ : ℝ := Real.log x - Real.log y
    have hδ : 0 < δ := sub_pos.mpr hlt
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * (Fintype.card n : ℝ) / δ + 2)
    have hm2 : 2 ≤ m := by
      have : (2 : ℝ) < m := by linarith [show 0 ≤ 2 * (Fintype.card n : ℝ) / δ by positivity]
      exact_mod_cast this.le
    have hm4 : 4 ≤ m ^ 2 := by nlinarith
    let N : ℕ := m ^ 2 - 1
    have hN_cast : (N : ℝ) + 1 = (m : ℝ) ^ 2 := by
      exact_mod_cast (Nat.sub_add_cancel (by omega) : N + 1 = m ^ 2)
    have hlogN := Real.log_le_log (pow_pos hx_pos N) (hpow_bound N)
    rw [Real.log_pow, Real.log_mul (by positivity) (pow_pos hy_pos N).ne',
      Real.log_pow, Real.log_pow, hN_cast, Real.log_pow] at hlogN
    have hlog_m : Real.log (m : ℝ) ≤ (m : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have hN_eq : (N : ℝ) = ((m : ℝ) - 1) * ((m : ℝ) + 1) := by linarith
    have hdiv : (N : ℝ) * δ ≤ (Fintype.card n : ℝ) * (2 * ((m : ℝ) - 1)) := by
      have : (N : ℝ) * δ ≤ (Fintype.card n : ℝ) * (2 * Real.log (m : ℝ)) := by
        simp only [Nat.cast_ofNat] at hlogN; linarith
      exact this.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
      linarith
    rw [hN_eq] at hdiv
    have hstep : (m : ℝ) + 1 ≤ 2 * (Fintype.card n : ℝ) / δ :=
      (le_div_iff₀ hδ).mpr (by nlinarith)
    linarith
  exact (Real.log_le_log_iff hx_pos hy_pos).mp hlog_le

/-- **The Golden–Thompson inequality**: for Hermitian $A, B \in M_{n \times n}(\mathbb{K})$,
$\mathrm{Re}\,\mathrm{tr}(e^{A + B}) \le \mathrm{Re}\,\mathrm{tr}(e^A e^B)$. -/
theorem re_trace_exp_add_le_re_trace_exp_mul_exp {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    RCLike.re (exp (A + B)).trace ≤ RCLike.re (exp A * exp B).trace := by
  let u : (Matrix n n 𝕜)ˣ := Unitary.toUnits hB.eigenvectorUnitary
  let U : Matrix n n 𝕜 := hB.eigenvectorUnitary
  have hu : (u : Matrix n n 𝕜) = U := rfl
  have hu_inv : (↑u⁻¹ : Matrix n n 𝕜) = Uᴴ := rfl
  have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hU_star_mul : Uᴴ * U = 1 := Unitary.coe_star_mul_self hB.eigenvectorUnitary
  let D : Matrix n n 𝕜 := diagonal fun i ↦ (hB.eigenvalues i : 𝕜)
  have hUBU : Uᴴ * B * U = D := by
    have hspec : B = U * D * Uᴴ := by
      simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
        using hB.spectral_theorem
    rw [hspec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU_star_mul, one_mul,
      Matrix.mul_assoc, hU_star_mul, mul_one]
  let A' : Matrix n n 𝕜 := Uᴴ * A * U
  have hA' : A'.IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hA.eq, ← Matrix.mul_assoc]
  have hexp_conj (X : Matrix n n 𝕜) : exp (Uᴴ * X * U) = Uᴴ * exp X * U := by
    simpa [hu, hu_inv] using Matrix.exp_units_conj' u X
  have htr_conj (X : Matrix n n 𝕜) : (Uᴴ * X * U).trace = X.trace := by
    rw [Matrix.trace_mul_comm (Uᴴ * X) U, ← Matrix.mul_assoc, hU_mul, one_mul]
  have hLHS : (exp (A' + D)).trace = (exp (A + B)).trace := by
    rw [show A' + D = Uᴴ * (A + B) * U by rw [mul_add, add_mul, hUBU], hexp_conj, htr_conj]
  have hRHS : (exp A' * exp D).trace = (exp A * exp B).trace := by
    rw [← hUBU, hexp_conj A, hexp_conj B, Matrix.mul_assoc (Uᴴ * exp A) U (Uᴴ * exp B * U),
      ← Matrix.mul_assoc U (Uᴴ * exp B) U, ← Matrix.mul_assoc U Uᴴ (exp B), hU_mul, one_mul,
      ← Matrix.mul_assoc (Uᴴ * exp A) (exp B) U, Matrix.mul_assoc Uᴴ (exp A) (exp B),
      htr_conj (exp A * exp B)]
  rw [← hLHS, ← hRHS]; exact re_trace_exp_add_diagonal_le hA' hB.eigenvalues

private lemma isHermitian_of_isSymm_real {n : Type*} {A : Matrix n n ℝ} (hA : A.IsSymm) :
    A.IsHermitian := by rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]

/-- Real specialization of the **Golden–Thompson inequality** (`IsHermitian` form). -/
theorem trace_exp_add_le_trace_exp_mul_exp_real {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (exp (A + B)).trace ≤ (exp A * exp B).trace :=
  re_trace_exp_add_le_re_trace_exp_mul_exp hA hB

/-- Real specialization of the **Golden–Thompson inequality** (`IsSymm` form). -/
theorem IsSymm.trace_exp_add_le_trace_exp_mul_exp {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    (NormedSpace.exp (A + B)).trace ≤ (NormedSpace.exp A * NormedSpace.exp B).trace :=
  re_trace_exp_add_le_re_trace_exp_mul_exp (isHermitian_of_isSymm_real hA)
    (isHermitian_of_isSymm_real hB)

/-- When $A$ and $B$ commute, equality holds: $\mathrm{tr}(e^{A + B}) = \mathrm{tr}(e^A e^B)$. -/
theorem trace_exp_add_eq_trace_exp_mul_exp_of_commute {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A B : Matrix n n 𝕜} (hAB : Commute A B) :
    (exp (A + B)).trace = (exp A * exp B).trace := by
  rw [Matrix.exp_add_of_commute _ _ hAB]

end GoldenThompson

/-! ### Sharpness Witnesses and $2 \times 2$ Counterexamples -/

section Witnesses

/-- Commuting $2 \times 2$ real symmetric witness where Golden–Thompson holds with equality. -/
theorem golden_thompson_commuting_eq_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]
    A.IsSymm ∧ B.IsSymm ∧ Commute A B ∧
      (exp (A + B)).trace = 2 * Real.exp 1 ∧ (exp A * exp B).trace = 2 * Real.exp 1 := by
  refine ⟨isSymm_diagonal _, isSymm_diagonal _, commute_diagonal _ _, ?_, ?_⟩
  · have hsum : (diagonal ![1, 0] + diagonal ![0, 1] : Matrix (Fin 2) (Fin 2) ℝ) =
        diagonal ![1, 1] := by ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hsum, Matrix.exp_diagonal]
    simp [Matrix.trace, Fin.sum_univ_two, Real.exp_eq_exp_ℝ, two_mul]
  · rw [Matrix.exp_diagonal, Matrix.exp_diagonal, diagonal_mul_diagonal]
    simp [Matrix.trace, Fin.sum_univ_two, Real.exp_eq_exp_ℝ, two_mul]

/-- Failure of the Loewner matrix inequality $e^{A + B} \le e^A e^B$ on
$M_{2 \times 2}(\mathbb{R})$ for noncommuting real symmetric projections. -/
theorem not_exp_add_le_exp_mul_exp_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsSymm ∧ B.IsSymm ∧ (exp (A + B)).trace ≤ (exp A * exp B).trace ∧
      ¬ (exp A * exp B).IsSymm ∧ ¬ (exp (A + B) ≤ exp A * exp B) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]]
  have hA : A.IsSymm := isSymm_diagonal _
  have hB : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [B]
  let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![1, 1]]
  let Uinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![-(1 / 2), 1 / 2]]
  let u : (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
    { val := U, inv := Uinv
      val_inv := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [U, Uinv, Fin.sum_univ_two]
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [U, Uinv, Fin.sum_univ_two] }
  have hB_conj : B = U * A * Uinv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, U, Uinv, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two]
  have hexpA : exp A = diagonal ![Real.exp 1, 1] := by
    rw [Matrix.exp_diagonal]; congr 1; ext i; fin_cases i <;> simp [Real.exp_eq_exp_ℝ]
  have hexpB : exp B = U * diagonal ![Real.exp 1, 1] * Uinv := by
    have hconj := Matrix.exp_units_conj u A
    change exp (U * A * Uinv) = U * exp A * Uinv at hconj
    rw [hB_conj, hconj, hexpA]
  have hnotSymm : ¬ (exp A * exp B).IsSymm := by
    intro hsymm; have h01 := congrFun (congrFun hsymm.eq 0) 1
    rw [transpose_apply, hexpA, hexpB] at h01
    simp only [U, Uinv, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, diagonal_apply,
      cons_val_zero, cons_val_one, cons_val_fin_one, of_apply, ↓reduceIte, one_ne_zero,
      zero_ne_one] at h01
    nlinarith [Real.one_lt_exp_iff.mpr (zero_lt_one : (0 : ℝ) < 1)]
  refine ⟨A, B, hA, hB, hA.trace_exp_add_le_trace_exp_mul_exp hB, hnotSymm, fun hle ↦ hnotSymm ?_⟩
  have hsubSymm : (exp A * exp B - exp (A + B)).IsSymm :=
    (Matrix.le_iff.mp hle).isHermitian.isSymm
  simpa using hsubSymm.add (hA.add hB).exp

private lemma exp_eq_one_add_of_sq_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M ^ 2 = 0) : exp M = 1 + M := by
  simp_rw [NormedSpace.exp_eq_tsum_rat]; rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro k hk; have hk2 : 2 ≤ k := by simp at hk; omega
    simp [pow_eq_zero_of_le hk2 hM]

/-- Failure of the Golden–Thompson inequality without Hermiticity for nilpotent $2 \times 2$
real matrices $A, B$ with $\mathrm{tr}(e^A e^B) = 18 < e^4 + e^{-4} = \mathrm{tr}(e^{A + B})$. -/
theorem not_golden_thompson_of_not_isHermitian_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      ¬ A.IsHermitian ∧ ¬ B.IsHermitian ∧ (exp A * exp B).trace < (exp (A + B)).trace := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 4], ![-1, -2]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -4], ![1, -2]]
  have hnotA : ¬ A.IsHermitian := fun h ↦ by
    have h01 := congrFun (congrFun h.eq 0) 1; norm_num [A] at h01
  have hnotB : ¬ B.IsHermitian := fun h ↦ by
    have h01 := congrFun (congrFun h.eq 0) 1; norm_num [B] at h01
  have hA2 : A ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hB2 : B ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [B, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hAB : A + B = diagonal ![(4 : ℝ), -4] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, B]
  have htr_prod : (exp A * exp B).trace = 18 := by
    rw [exp_eq_one_add_of_sq_eq_zero hA2, exp_eq_one_add_of_sq_eq_zero hB2]
    norm_num [A, B, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  have htr_sum : (exp (A + B)).trace = Real.exp 4 + Real.exp (-4) := by
    rw [hAB, Matrix.exp_diagonal]; simp [Matrix.trace, Fin.sum_univ_two, Real.exp_eq_exp_ℝ]
  have he4 : 20 < Real.exp 4 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
  refine ⟨A, B, hnotA, hnotB, ?_⟩
  rw [htr_prod, htr_sum]; linarith [Real.exp_pos (-4)]

end Witnesses

end

end Matrix
