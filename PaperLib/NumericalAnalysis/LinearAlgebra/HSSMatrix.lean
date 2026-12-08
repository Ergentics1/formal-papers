module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.Analysis.Matrix.HadamardProduct
import PaperLib.LinearAlgebra.Matrix.Kronecker
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Hierarchically Semiseparable and Block-Quasiseparable Matrices

Domain-agnostic algebraic, rank, complexity, and inversion theory for sequential block
$(\alpha, \beta)$-HSS (hierarchically semiseparable / block-quasiseparable) matrices on an
ordered block partition `grp : I → Fin m`, together with Hadamard outer-product diagonal scaling
and the Fiedler–Markham complementary off-diagonal rank invariance theorem:

1. **Hadamard rank submultiplicativity and diagonal scaling**: `(A ⊙ B).rank ≤ A.rank * B.rank`,
   `C ⊙ vecMulVec u v = diagonal u * C * diagonal v`, pointwise-scaled `mulVec`, and spectral
   bounds `‖diagonal u * C * diagonal v‖ ≤ ‖u‖ * ‖v‖ * ‖C‖`.
2. **Complementary off-diagonal rank invariance under inversion**: `R`-linear kernel equivalence
   `Matrix.kerSubmatrixInvEquiv` and off-diagonal block rank preservation under inversion.
3. **Block $(\alpha, \beta)$-HSS generators, equivalence, inverse, fast matvec, and closure**:
   `Matrix.subdiagTrans`, `Matrix.supdiagTrans`, `Matrix.HSSGen`, `Matrix.IsHSSBlockRankLe`,
   `Matrix.isHSSBlockRankLe_iff_exists_hssGen`, `Matrix.IsHSSBlockRankLe.inv`,
   `Matrix.HSSGen.exists_inv`, `Matrix.HSSGen.fastMulVec` ($O((\alpha + \beta + 1) N)$ flops), and
   constructive closure operations.
4. **Rational `Fin 4` witnesses**: invertible `(1, 1)`-HSS witness `Matrix.hssFin4WitnessGen`
   with exact cut rank `1` vs `Matrix.hssFin4Counterexample` of subdiagonal cut rank `2`.

## Main declarations

- `Matrix.rank_hadamard_le`, `Matrix.hadamard_vecMulVec_eq_diagonal_mul_diagonal`,
  `Matrix.diagonal_mul_diagonal_mulVec`, `Matrix.l2_opNorm_diagonal_mul_diagonal_le`,
  `Matrix.kerSubmatrixInvEquiv`, `Matrix.rank_submatrix_inv_inr_inl`,
  `Matrix.rank_submatrix_inv_compl`.
- `Matrix.subdiagTrans`, `Matrix.supdiagTrans`, `Matrix.HSSGen`, `Matrix.HSSGen.toMatrix`,
  `Matrix.IsHSSBlockRankLe`, `Matrix.isHSSBlockRankLe_iff_exists_hssGen`,
  `Matrix.IsHSSBlockRankLe.inv`, `Matrix.HSSGen.exists_inv`.
- `Matrix.HSSGen.fastMulVec`, `Matrix.HSSGen.fastMulVec_eq_mulVec`, `Matrix.HSSGen.fastMulVecFlops`,
  `Matrix.HSSGen.fastMulVecFlops_le`, `Matrix.HSSGen.diagScale`, `Matrix.HSSGen.add`,
  `Matrix.HSSGen.castRank`, `Matrix.HSSGen.finSum`, `Matrix.HSSGen.hadamardSumOuter`,
  `Matrix.exists_hssFin4_invertible_witness`, `Matrix.not_exists_hssGen_hssFin4Counterexample`.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace Matrix

/-! ### 1. Hadamard Rank Submultiplicativity and Diagonal-Scaling Calculus -/

section HadamardRankAndScaling

/-- **Hadamard rank submultiplicativity**: `(A ⊙ B).rank ≤ A.rank * B.rank` over any field. -/
theorem rank_hadamard_le {K m n : Type*} [Field K] [Fintype n] (A B : Matrix m n K) :
    (A ⊙ B).rank ≤ A.rank * B.rank := by
  rw [hadamard_eq_submatrix_kronecker]
  exact (rank_submatrix_le (A ⊗ₖ B) (fun i ↦ (i, i)) (fun j ↦ (j, j))).trans_eq
    (PaperLib.LinearAlgebra.Matrix.rank_kronecker A B)

/-- Modulating `C` by `vecMulVec u v` cannot increase rank: `(C ⊙ vecMulVec u v).rank ≤ C.rank`. -/
theorem rank_hadamard_vecMulVec_le {K m n : Type*} [Field K] [Fintype n]
    (C : Matrix m n K) (u : m → K) (v : n → K) : (C ⊙ vecMulVec u v).rank ≤ C.rank :=
  (rank_hadamard_le C (vecMulVec u v)).trans
    ((Nat.mul_le_mul_left C.rank (rank_vecMulVec_le u v)).trans (Nat.mul_one C.rank).le)

/-- Over a commutative semiring, `C ⊙ vecMulVec u v = diagonal u * C * diagonal v`. -/
theorem hadamard_vecMulVec_eq_diagonal_mul_diagonal {R m n : Type*} [CommSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (C : Matrix m n R) (u : m → R) (v : n → R) :
    C ⊙ vecMulVec u v = diagonal u * C * diagonal v := by
  ext i j; simp [hadamard_apply, vecMulVec_apply, diagonal_mul, mul_diagonal, mul_left_comm,
    mul_comm]

/-- Star-vector variant `C ⊙ vecMulVec u (star v) = diagonal u * C * diagonal (star v)`. -/
theorem hadamard_vecMulVec_star_eq_diagonal_mul_diagonal {R m n : Type*} [CommSemiring R] [Star R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (C : Matrix m n R) (u : m → R)
    (v : n → R) : C ⊙ vecMulVec u (star v) = diagonal u * C * diagonal (star v) :=
  hadamard_vecMulVec_eq_diagonal_mul_diagonal C u (star v)

/-- Star-semiring variant `C ⊙ vecMulVec u (star v) = diagonal u * C * (diagonal v)ᴴ`. -/
theorem hadamard_vecMulVec_star_eq_diagonal_mul_conjTranspose {R m n : Type*} [CommSemiring R]
    [StarRing R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (C : Matrix m n R)
    (u : m → R) (v : n → R) : C ⊙ vecMulVec u (star v) = diagonal u * C * (diagonal v)ᴴ := by
  rw [hadamard_vecMulVec_star_eq_diagonal_mul_diagonal, diagonal_conjTranspose]

/-- Matrix-vector multiplication `(C ⊙ vecMulVec u v) *ᵥ y = u * (C *ᵥ (v * y))`. -/
theorem hadamard_vecMulVec_mulVec {R m n : Type*} [CommSemiring R] [Fintype n]
    (C : Matrix m n R) (u : m → R) (v y : n → R) :
    (C ⊙ vecMulVec u v) *ᵥ y = u * (C *ᵥ (v * y)) := by
  ext i; simp only [mulVec, dotProduct, hadamard_apply, vecMulVec_apply, Pi.mul_apply,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Matrix-vector multiplication `(diagonal u * C * diagonal v) *ᵥ y = u * (C *ᵥ (v * y))`. -/
theorem diagonal_mul_diagonal_mulVec {R m n : Type*} [CommSemiring R] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (C : Matrix m n R) (u : m → R) (v y : n → R) :
    (diagonal u * C * diagonal v) *ᵥ y = u * (C *ᵥ (v * y)) := by
  rw [← hadamard_vecMulVec_eq_diagonal_mul_diagonal, hadamard_vecMulVec_mulVec]

section L2OpNorm
open scoped Matrix.Norms.L2Operator

/-- Euclidean spectral-norm bound `‖diagonal u * C * diagonal v‖ ≤ ‖u‖ * ‖v‖ * ‖C‖`. -/
theorem l2_opNorm_diagonal_mul_diagonal_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (C : Matrix m n 𝕜) (u : m → 𝕜) (v : n → 𝕜) :
    ‖diagonal u * C * diagonal v‖ ≤ ‖u‖ * ‖v‖ * ‖C‖ := by
  calc ‖diagonal u * C * diagonal v‖
      ≤ ‖diagonal u * C‖ * ‖(diagonal v : Matrix n n 𝕜)‖ := l2_opNorm_mul _ _
    _ ≤ (‖(diagonal u : Matrix m m 𝕜)‖ * ‖C‖) * ‖(diagonal v : Matrix n n 𝕜)‖ :=
        mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ = ‖u‖ * ‖v‖ * ‖C‖ := by rw [l2_opNorm_diagonal, l2_opNorm_diagonal]; ring

/-- Euclidean spectral-norm bound `‖C ⊙ vecMulVec u v‖ ≤ ‖u‖ * ‖v‖ * ‖C‖`. -/
theorem l2_opNorm_hadamard_vecMulVec_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (C : Matrix m n 𝕜) (u : m → 𝕜) (v : n → 𝕜) :
    ‖C ⊙ vecMulVec u v‖ ≤ ‖u‖ * ‖v‖ * ‖C‖ := by
  classical
  rw [hadamard_vecMulVec_eq_diagonal_mul_diagonal]; exact l2_opNorm_diagonal_mul_diagonal_le C u v

end L2OpNorm
end HadamardRankAndScaling

/-! ### 2. Complementary Off-Diagonal Block Rank Invariance Under Inversion -/

section OffDiagBlockRankInv

section CommRing
variable {R α β : Type*} [CommRing R] [Fintype α] [Fintype β]

private lemma mulVec_sumElim_zero_inl (M : Matrix (α ⊕ β) (α ⊕ β) R) (v : α → R) :
    (fun i ↦ (M *ᵥ Sum.elim v 0) (Sum.inl i)) = (M.submatrix Sum.inl Sum.inl) *ᵥ v := by
  ext i; simp [mulVec, dotProduct, Fintype.sum_sum_type]

private lemma mulVec_sumElim_zero_inr (M : Matrix (α ⊕ β) (α ⊕ β) R) (v : α → R) :
    (fun j ↦ (M *ᵥ Sum.elim v 0) (Sum.inr j)) = (M.submatrix Sum.inr Sum.inl) *ᵥ v := by
  ext j; simp [mulVec, dotProduct, Fintype.sum_sum_type]

private lemma mulVec_eq_sumElim_zero_of_ker {M : Matrix (α ⊕ β) (α ⊕ β) R} {v : α → R}
    (hv : (M.submatrix Sum.inr Sum.inl) *ᵥ v = 0) :
    M *ᵥ Sum.elim v 0 = Sum.elim ((M.submatrix Sum.inl Sum.inl) *ᵥ v) 0 := by
  ext (i | j)
  · exact congr_fun (mulVec_sumElim_zero_inl M v) i
  · simpa [hv] using congr_fun (mulVec_sumElim_zero_inr M v) j

variable [DecidableEq α] [DecidableEq β]

/-- **Block kernel isomorphism under inversion** via `B.submatrix Sum.inl Sum.inl` and
`(B⁻¹).submatrix Sum.inl Sum.inl`. -/
noncomputable def kerSubmatrixInvEquiv {B : Matrix (α ⊕ β) (α ⊕ β) R} (hB : IsUnit B) :
    LinearMap.ker (B.submatrix Sum.inr Sum.inl).mulVecLin ≃ₗ[R]
      LinearMap.ker ((B⁻¹).submatrix Sum.inr Sum.inl).mulVecLin where
  toFun v := ⟨(B.submatrix Sum.inl Sum.inl) *ᵥ v.1, by
    have hid : B⁻¹ *ᵥ (B *ᵥ Sum.elim v.1 0) = Sum.elim v.1 0 := by
      rw [mulVec_mulVec, nonsing_inv_mul B ((isUnit_iff_isUnit_det B).mp hB), one_mulVec]
    rw [mulVec_eq_sumElim_zero_of_ker (LinearMap.mem_ker.mp v.2)] at hid
    rw [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_sumElim_zero_inr, hid]; rfl⟩
  invFun w := ⟨((B⁻¹).submatrix Sum.inl Sum.inl) *ᵥ w.1, by
    have hid : B *ᵥ (B⁻¹ *ᵥ Sum.elim w.1 0) = Sum.elim w.1 0 := by
      rw [mulVec_mulVec, mul_nonsing_inv B ((isUnit_iff_isUnit_det B).mp hB), one_mulVec]
    rw [mulVec_eq_sumElim_zero_of_ker (LinearMap.mem_ker.mp w.2)] at hid
    rw [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_sumElim_zero_inr, hid]; rfl⟩
  map_add' u v := Subtype.ext (mulVec_add _ u.1 v.1)
  map_smul' c v := Subtype.ext (mulVec_smul _ c v.1)
  left_inv v := Subtype.ext <| by
    have hid : B⁻¹ *ᵥ (B *ᵥ Sum.elim v.1 0) = Sum.elim v.1 0 := by
      rw [mulVec_mulVec, nonsing_inv_mul B ((isUnit_iff_isUnit_det B).mp hB), one_mulVec]
    rw [mulVec_eq_sumElim_zero_of_ker (LinearMap.mem_ker.mp v.2)] at hid
    simpa [← mulVec_sumElim_zero_inl] using funext fun i ↦ congr_fun hid (Sum.inl i)
  right_inv w := Subtype.ext <| by
    have hid : B *ᵥ (B⁻¹ *ᵥ Sum.elim w.1 0) = Sum.elim w.1 0 := by
      rw [mulVec_mulVec, mul_nonsing_inv B ((isUnit_iff_isUnit_det B).mp hB), one_mulVec]
    rw [mulVec_eq_sumElim_zero_of_ker (LinearMap.mem_ker.mp w.2)] at hid
    simpa [← mulVec_sumElim_zero_inl] using funext fun i ↦ congr_fun hid (Sum.inl i)

@[simp, grind =] theorem coe_kerSubmatrixInvEquiv_apply {B : Matrix (α ⊕ β) (α ⊕ β) R}
    (hB : IsUnit B) (v : LinearMap.ker (B.submatrix Sum.inr Sum.inl).mulVecLin) :
    (kerSubmatrixInvEquiv hB v : α → R) = (B.submatrix Sum.inl Sum.inl) *ᵥ v.1 := rfl

@[simp, grind =] theorem coe_kerSubmatrixInvEquiv_symm_apply {B : Matrix (α ⊕ β) (α ⊕ β) R}
    (hB : IsUnit B) (w : LinearMap.ker ((B⁻¹).submatrix Sum.inr Sum.inl).mulVecLin) :
    ((kerSubmatrixInvEquiv hB).symm w : α → R) = ((B⁻¹).submatrix Sum.inl Sum.inl) *ᵥ w.1 := rfl

end CommRing

section Field
variable {K α β I : Type*} [Field K]

/-- **Fiedler–Markham off-diagonal rank invariance (`(2, 1)`-block).** -/
theorem rank_submatrix_inv_inr_inl [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {B : Matrix (α ⊕ β) (α ⊕ β) K} (hB : IsUnit B) :
    ((B⁻¹).submatrix Sum.inr Sum.inl).rank = (B.submatrix Sum.inr Sum.inl).rank := by
  have hker := (kerSubmatrixInvEquiv hB).finrank_eq
  have h1 := (B.submatrix Sum.inr Sum.inl).mulVecLin.finrank_range_add_finrank_ker
  have h2 := ((B⁻¹).submatrix Sum.inr Sum.inl).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank] at h1 h2; omega

/-- **Fiedler–Markham off-diagonal rank invariance (`(1, 2)`-block).** -/
theorem rank_submatrix_inv_inl_inr [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {B : Matrix (α ⊕ β) (α ⊕ β) K} (hB : IsUnit B) :
    ((B⁻¹).submatrix Sum.inl Sum.inr).rank = (B.submatrix Sum.inl Sum.inr).rank := by
  have hBt : IsUnit Bᵀ := by rwa [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
  have h := rank_submatrix_inv_inr_inl hBt
  rwa [← transpose_nonsing_inv, ← transpose_submatrix, ← transpose_submatrix,
    rank_transpose, rank_transpose] at h

/-- **Complementary subset off-diagonal rank invariance (`¬ p × p`).** -/
theorem rank_submatrix_inv_compl [Fintype I] [DecidableEq I]
    {A : Matrix I I K} (hA : IsUnit A) (p : I → Prop) [DecidablePred p] :
    ((A⁻¹).submatrix (Subtype.val : {i // ¬ p i} → I) (Subtype.val : {j // p j} → I)).rank =
      (A.submatrix (Subtype.val : {i // ¬ p i} → I) (Subtype.val : {j // p j} → I)).rank := by
  let e := Equiv.sumCompl p
  have h := rank_submatrix_inv_inr_inl ((isUnit_submatrix_equiv e e).mpr hA)
  simpa only [e, inv_submatrix_equiv, submatrix_submatrix, Function.comp_def,
    Equiv.sumCompl_apply_inr, Equiv.sumCompl_apply_inl] using h

/-- **Complementary subset off-diagonal rank invariance (`p × ¬ p`).** -/
theorem rank_submatrix_inv_compl_symm [Fintype I] [DecidableEq I]
    {A : Matrix I I K} (hA : IsUnit A) (p : I → Prop) [DecidablePred p] :
    ((A⁻¹).submatrix (Subtype.val : {i // p i} → I) (Subtype.val : {j // ¬ p j} → I)).rank =
      (A.submatrix (Subtype.val : {i // p i} → I) (Subtype.val : {j // ¬ p j} → I)).rank := by
  let e := Equiv.sumCompl p
  have h := rank_submatrix_inv_inl_inr ((isUnit_submatrix_equiv e e).mpr hA)
  simpa only [e, inv_submatrix_equiv, submatrix_submatrix, Function.comp_def,
    Equiv.sumCompl_apply_inr, Equiv.sumCompl_apply_inl] using h

end Field
end OffDiagBlockRankInv

/-! ### 3. Block `(α, β)`-HSS Generators, Equivalence, Inverse, Fast Matvec & Closure -/

section TransitionProducts

/-- Auxiliary `d`-step subdiagonal transition product starting above `t`. -/
def subdiagTransAux {M : Type*} [MulOneClass M] {m : ℕ} (W : Fin m → M) (t : ℕ) : ℕ → M
  | 0 => 1
  | d + 1 => if h : t + 1 + d < m then W ⟨t + 1 + d, h⟩ * subdiagTransAux W t d else 1

/-- Auxiliary `d`-step superdiagonal transition product starting above `s`. -/
def supdiagTransAux {M : Type*} [MulOneClass M] {m : ℕ} (B : Fin m → M) (s : ℕ) : ℕ → M
  | 0 => 1
  | d + 1 => if h : s + 1 + d < m then supdiagTransAux B s d * B ⟨s + 1 + d, h⟩ else 1

section Semiring
variable {R : Type*} [Semiring R] {m α β : ℕ}

/-- Ordered subdiagonal transition product `W_{s-1} * ⋯ * W_{t+1}`, `1` for `s.val ≤ t.val + 1`. -/
def subdiagTrans (W : Fin m → Matrix (Fin α) (Fin α) R) (t s : Fin m) : Matrix (Fin α) (Fin α) R :=
  subdiagTransAux W t.val (s.val - (t.val + 1))

/-- Ordered superdiagonal transition `B_{s+1} * ⋯ * B_{t-1}` (`1` if `t.val ≤ s.val + 1`). -/
def supdiagTrans (B : Fin m → Matrix (Fin β) (Fin β) R) (s t : Fin m) : Matrix (Fin β) (Fin β) R :=
  supdiagTransAux B s.val (t.val - (s.val + 1))

@[simp, grind =] theorem subdiagTrans_of_le (W : Fin m → Matrix (Fin α) (Fin α) R) {t s : Fin m}
    (h : s.val ≤ t.val + 1) : subdiagTrans W t s = 1 := by
  simp [subdiagTrans, Nat.sub_eq_zero_of_le h, subdiagTransAux]

/-- Top-step recurrence `subdiagTrans W t s = W s' * subdiagTrans W t s'` (`t < s'`, `s = s'+1`). -/
theorem subdiagTrans_step_right (W : Fin m → Matrix (Fin α) (Fin α) R) {t s' s : Fin m}
    (hts' : t < s') (hs : s.val = s'.val + 1) :
    subdiagTrans W t s = W s' * subdiagTrans W t s' := by
  have hts_val : t.val < s'.val := hts'
  have hd : s.val - (t.val + 1) = (s'.val - (t.val + 1)) + 1 := by omega
  have hlt : t.val + 1 + (s'.val - (t.val + 1)) < m := by omega
  have hfin : (⟨t.val + 1 + (s'.val - (t.val + 1)), hlt⟩ : Fin m) = s' := by ext; dsimp; omega
  simp only [subdiagTrans, hd, subdiagTransAux, hlt, ↓reduceDIte, hfin]

/-- Semigroup splitting `subdiagTrans W t s = subdiagTrans W k s * W k * subdiagTrans W t k`. -/
theorem subdiagTrans_split (W : Fin m → Matrix (Fin α) (Fin α) R) {t k s : Fin m}
    (htk : t < k) (hks : k < s) :
    subdiagTrans W t s = subdiagTrans W k s * W k * subdiagTrans W t k := by
  have htk_val : t.val < k.val := htk; have hks_val : k.val < s.val := hks
  obtain ⟨c, hc⟩ : ∃ c : ℕ, s.val = k.val + 1 + c := ⟨s.val - (k.val + 1), by omega⟩
  induction c generalizing s with
  | zero =>
    rw [subdiagTrans_of_le W (t := k) (s := s) (by omega), Matrix.one_mul,
      subdiagTrans_step_right W htk (by omega)]
  | succ c ih =>
    let s' : Fin m := ⟨k.val + 1 + c, by omega⟩
    have hks' : k < s' := by change k.val < k.val + 1 + c; omega
    have hs_eq : s.val = s'.val + 1 := by dsimp [s']; omega
    rw [subdiagTrans_step_right W (lt_trans htk hks') hs_eq, ih hks' hks' rfl,
      subdiagTrans_step_right W hks' hs_eq]; simp only [Matrix.mul_assoc]

/-- Bottom-step recurrence `subdiagTrans W t s = subdiagTrans W t' s * W t'` for `t' = t+1 < s`. -/
theorem subdiagTrans_step_left (W : Fin m → Matrix (Fin α) (Fin α) R) {t t' s : Fin m}
    (ht' : t'.val = t.val + 1) (ht's : t' < s) :
    subdiagTrans W t s = subdiagTrans W t' s * W t' := by
  rw [subdiagTrans_split W (show t < t' by change t.val < t'.val; omega) ht's,
    subdiagTrans_of_le W (t := t) (s := t') (by omega), Matrix.mul_one]

@[simp, grind =] theorem supdiagTrans_of_le (B : Fin m → Matrix (Fin β) (Fin β) R) {s t : Fin m}
    (h : t.val ≤ s.val + 1) : supdiagTrans B s t = 1 := by
  simp [supdiagTrans, Nat.sub_eq_zero_of_le h, supdiagTransAux]

/-- Right-step recurrence `supdiagTrans B s t = supdiagTrans B s t' * B t'` (`s < t'`, `t=t'+1`). -/
theorem supdiagTrans_step_right (B : Fin m → Matrix (Fin β) (Fin β) R) {s t' t : Fin m}
    (hst' : s < t') (ht : t.val = t'.val + 1) :
    supdiagTrans B s t = supdiagTrans B s t' * B t' := by
  have hst_val : s.val < t'.val := hst'
  have hd : t.val - (s.val + 1) = (t'.val - (s.val + 1)) + 1 := by omega
  have hlt : s.val + 1 + (t'.val - (s.val + 1)) < m := by omega
  have hfin : (⟨s.val + 1 + (t'.val - (s.val + 1)), hlt⟩ : Fin m) = t' := by ext; dsimp; omega
  simp only [supdiagTrans, hd, supdiagTransAux, hlt, ↓reduceDIte, hfin]

/-- Semigroup splitting `supdiagTrans B s t = supdiagTrans B s k * B k * supdiagTrans B k t`. -/
theorem supdiagTrans_split (B : Fin m → Matrix (Fin β) (Fin β) R) {s k t : Fin m}
    (hsk : s < k) (hkt : k < t) :
    supdiagTrans B s t = supdiagTrans B s k * B k * supdiagTrans B k t := by
  have hsk_val : s.val < k.val := hsk; have hkt_val : k.val < t.val := hkt
  obtain ⟨c, hc⟩ : ∃ c : ℕ, t.val = k.val + 1 + c := ⟨t.val - (k.val + 1), by omega⟩
  induction c generalizing t with
  | zero =>
    rw [supdiagTrans_of_le B (s := k) (t := t) (by omega), Matrix.mul_one,
      supdiagTrans_step_right B hsk (by omega)]
  | succ c ih =>
    let t' : Fin m := ⟨k.val + 1 + c, by omega⟩
    have hkt' : k < t' := by change k.val < k.val + 1 + c; omega
    have ht_eq : t.val = t'.val + 1 := by dsimp [t']; omega
    rw [supdiagTrans_step_right B (lt_trans hsk hkt') ht_eq, ih hkt' hkt' rfl,
      supdiagTrans_step_right B hkt' ht_eq, Matrix.mul_assoc]

/-- Left-step recurrence `supdiagTrans B s t = B s' * supdiagTrans B s' t` for `s' = s + 1 < t`. -/
theorem supdiagTrans_step_left (B : Fin m → Matrix (Fin β) (Fin β) R) {s s' t : Fin m}
    (hs' : s'.val = s.val + 1) (hs't : s' < t) :
    supdiagTrans B s t = B s' * supdiagTrans B s' t := by
  rw [supdiagTrans_split B (show s < s' by change s.val < s'.val; omega) hs't,
    supdiagTrans_of_le B (s := s) (t := s') (by omega), Matrix.one_mul]

end Semiring

section CommSemiring
variable {R : Type*} [CommSemiring R] {m α β : ℕ}

private lemma transpose_supdiagTransAux (B : Fin m → Matrix (Fin β) (Fin β) R) (s d : ℕ) :
    (supdiagTransAux B s d)ᵀ = subdiagTransAux (fun r ↦ (B r)ᵀ) s d := by
  induction d with
  | zero => simp [supdiagTransAux, subdiagTransAux]
  | succ d ih =>
    simp only [supdiagTransAux, subdiagTransAux]; split_ifs with h <;> simp [transpose_mul, ih]

/-- Over a commutative semiring, `(supdiagTrans B s t)ᵀ = subdiagTrans (fun r ↦ (B r)ᵀ) s t`. -/
@[simp, grind =] theorem transpose_supdiagTrans (B : Fin m → Matrix (Fin β) (Fin β) R)
    (s t : Fin m) : (supdiagTrans B s t)ᵀ = subdiagTrans (fun r ↦ (B r)ᵀ) s t :=
  transpose_supdiagTransAux B s.val (t.val - (s.val + 1))

/-- Over a commutative semiring, `(subdiagTrans W t s)ᵀ = supdiagTrans (fun r ↦ (W r)ᵀ) t s`. -/
@[simp, grind =] theorem transpose_subdiagTrans (W : Fin m → Matrix (Fin α) (Fin α) R)
    (t s : Fin m) : (subdiagTrans W t s)ᵀ = supdiagTrans (fun r ↦ (W r)ᵀ) t s := by
  rw [← transpose_transpose (supdiagTrans (fun r ↦ (W r)ᵀ) t s), transpose_supdiagTrans]
  simp only [transpose_transpose]

end CommSemiring
end TransitionProducts

/-- Sequential block `(α, β)`-HSS (quasiseparable) generator over `R` on `grp : I → Fin m`. -/
@[ext] structure HSSGen (R : Type*) {I : Type*} {m : ℕ} (grp : I → Fin m) (α β : ℕ) where
  /-- Diagonal block $D_s$ on fiber `{i // grp i = s}`. -/
  diagBlock : ∀ s : Fin m, Matrix {i // grp i = s} {j // grp j = s} R
  /-- Subdiagonal column generator $U_s$ on fiber `{i // grp i = s}`. -/
  subColGen : ∀ s : Fin m, Matrix {i // grp i = s} (Fin α) R
  /-- Subdiagonal transition matrix $W_s$ at block `s`. -/
  subTransGen : Fin m → Matrix (Fin α) (Fin α) R
  /-- Subdiagonal row generator $V_s$ on fiber `{j // grp j = s}`. -/
  subRowGen : ∀ s : Fin m, Matrix (Fin α) {j // grp j = s} R
  /-- Superdiagonal column generator $P_s$ on fiber `{i // grp i = s}`. -/
  supColGen : ∀ s : Fin m, Matrix {i // grp i = s} (Fin β) R
  /-- Superdiagonal transition matrix $B_s$ at block `s`. -/
  supTransGen : Fin m → Matrix (Fin β) (Fin β) R
  /-- Superdiagonal row generator $Q_s$ on fiber `{j // grp j = s}`. -/
  supRowGen : ∀ s : Fin m, Matrix (Fin β) {j // grp j = s} R

namespace HSSGen

section AssemblyAndTranspose

section Semiring
variable {R I : Type*} [Semiring R] {m : ℕ} {grp : I → Fin m} {α β : ℕ}

/-- Dense matrix `G.toMatrix : Matrix I I R` assembled from a block `(α, β)`-HSS generator `G`. -/
def toMatrix (G : HSSGen R grp α β) : Matrix I I R :=
  Matrix.of fun i j ↦
    if h : grp i = grp j then G.diagBlock (grp i) ⟨i, rfl⟩ ⟨j, h.symm⟩
    else if grp j < grp i then
      (G.subColGen (grp i) * subdiagTrans G.subTransGen (grp j) (grp i) *
        G.subRowGen (grp j)) ⟨i, rfl⟩ ⟨j, rfl⟩
    else
      (G.supColGen (grp i) * supdiagTrans G.supTransGen (grp i) (grp j) *
        G.supRowGen (grp j)) ⟨i, rfl⟩ ⟨j, rfl⟩

/-- Definitional expansion of `HSSGen.toMatrix`. -/
theorem toMatrix_def (G : HSSGen R grp α β) :
    G.toMatrix = Matrix.of fun i j ↦
      if h : grp i = grp j then G.diagBlock (grp i) ⟨i, rfl⟩ ⟨j, h.symm⟩
      else if grp j < grp i then
        (G.subColGen (grp i) * subdiagTrans G.subTransGen (grp j) (grp i) *
          G.subRowGen (grp j)) ⟨i, rfl⟩ ⟨j, rfl⟩
      else
        (G.supColGen (grp i) * supdiagTrans G.supTransGen (grp i) (grp j) *
          G.supRowGen (grp j)) ⟨i, rfl⟩ ⟨j, rfl⟩ := rfl

/-- Diagonal-fiber entry formula for `G.toMatrix` when `grp i = grp j`. -/
theorem toMatrix_apply_eq (G : HSSGen R grp α β) {i j : I} (h : grp i = grp j) :
    G.toMatrix i j = G.diagBlock (grp i) ⟨i, rfl⟩ ⟨j, h.symm⟩ := by simp [toMatrix, h]

/-- Diagonal-fiber entry formula for `G.toMatrix` on a common fiber `s`. -/
theorem toMatrix_apply_of_grp_eq (G : HSSGen R grp α β) {i j : I} {s : Fin m}
    (hi : grp i = s) (hj : grp j = s) :
    G.toMatrix i j = G.diagBlock s ⟨i, hi⟩ ⟨j, hj⟩ := by subst hi; simp [toMatrix, hj]

/-- Strict-subdiagonal entry formula for `G.toMatrix` when `grp j < grp i`. -/
theorem toMatrix_apply_of_lt (G : HSSGen R grp α β) {i j : I} (h : grp j < grp i) :
    G.toMatrix i j = (G.subColGen (grp i) * subdiagTrans G.subTransGen (grp j) (grp i) *
      G.subRowGen (grp j)) ⟨i, rfl⟩ ⟨j, rfl⟩ := by simp [toMatrix, h.ne', h]

/-- Strict-superdiagonal entry formula for `G.toMatrix` when `grp i < grp j`. -/
theorem toMatrix_apply_of_gt (G : HSSGen R grp α β) {i j : I} (h : grp i < grp j) :
    G.toMatrix i j = (G.supColGen (grp i) * supdiagTrans G.supTransGen (grp i) (grp j) *
      G.supRowGen (grp j)) ⟨i, rfl⟩ ⟨j, rfl⟩ := by simp [toMatrix, h.ne, not_lt_of_gt h]

end Semiring

/-- Transposed generator `G.transpose : HSSGen R grp β α`. -/
def transpose {R I : Type*} {m : ℕ} {grp : I → Fin m} {α β : ℕ}
    (G : HSSGen R grp α β) : HSSGen R grp β α where
  diagBlock s := (G.diagBlock s)ᵀ
  subColGen s := (G.supRowGen s)ᵀ; subTransGen s := (G.supTransGen s)ᵀ
  subRowGen s := (G.supColGen s)ᵀ; supColGen s := (G.subRowGen s)ᵀ
  supTransGen s := (G.subTransGen s)ᵀ; supRowGen s := (G.subColGen s)ᵀ

/-- Definitional expansion of `HSSGen.transpose`. -/
theorem transpose_def {R I : Type*} {m : ℕ} {grp : I → Fin m} {α β : ℕ} (G : HSSGen R grp α β) :
    G.transpose = HSSGen.mk (fun s ↦ (G.diagBlock s)ᵀ) (fun s ↦ (G.supRowGen s)ᵀ)
      (fun s ↦ (G.supTransGen s)ᵀ) (fun s ↦ (G.supColGen s)ᵀ) (fun s ↦ (G.subRowGen s)ᵀ)
      (fun s ↦ (G.subTransGen s)ᵀ) (fun s ↦ (G.subColGen s)ᵀ) := rfl

/-- Double transposition of a block HSS generator is the identity. -/
@[simp, grind =] theorem transpose_transpose {R I : Type*} {m : ℕ} {grp : I → Fin m} {α β : ℕ}
    (G : HSSGen R grp α β) : G.transpose.transpose = G := rfl

/-- Over a commutative semiring, `G.transpose.toMatrix = G.toMatrixᵀ`. -/
@[simp, grind =] theorem toMatrix_transpose {R I : Type*} [CommSemiring R] {m : ℕ}
    {grp : I → Fin m} {α β : ℕ} (G : HSSGen R grp α β) : G.transpose.toMatrix = G.toMatrixᵀ := by
  ext i j; rw [Matrix.transpose_apply]
  rcases lt_trichotomy (grp i) (grp j) with hij | hij | hij
  · rw [G.transpose.toMatrix_apply_of_gt hij, G.toMatrix_apply_of_lt hij]
    have hmul : (G.subRowGen (grp i))ᵀ *
        supdiagTrans (fun r ↦ (G.subTransGen r)ᵀ) (grp i) (grp j) * (G.subColGen (grp j))ᵀ =
        (G.subColGen (grp j) * subdiagTrans G.subTransGen (grp i) (grp j) *
          G.subRowGen (grp i))ᵀ := by
      rw [transpose_mul, transpose_mul, transpose_subdiagTrans, Matrix.mul_assoc]
    exact congr_fun (congr_fun hmul ⟨i, rfl⟩) ⟨j, rfl⟩
  · rw [G.transpose.toMatrix_apply_of_grp_eq rfl hij.symm,
      G.toMatrix_apply_of_grp_eq hij.symm rfl]; rfl
  · rw [G.transpose.toMatrix_apply_of_lt hij, G.toMatrix_apply_of_gt hij]
    have hmul : (G.supRowGen (grp i))ᵀ *
        subdiagTrans (fun r ↦ (G.supTransGen r)ᵀ) (grp j) (grp i) * (G.supColGen (grp j))ᵀ =
        (G.supColGen (grp j) * supdiagTrans G.supTransGen (grp j) (grp i) *
          G.supRowGen (grp i))ᵀ := by
      rw [transpose_mul, transpose_mul, transpose_supdiagTrans, Matrix.mul_assoc]
    exact congr_fun (congr_fun hmul ⟨i, rfl⟩) ⟨j, rfl⟩

end AssemblyAndTranspose

section StorageBounds
variable {R I : Type*} [Fintype I] {m : ℕ} {grp : I → Fin m} {α β : ℕ}

private lemma sum_card_fiber_eq (grp : I → Fin m) :
    ∑ s : Fin m, Fintype.card {i : I // grp i = s} = Fintype.card I := by
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv grp)]

/-- Total number of scalar entries stored across `G.diagBlock`. -/
def diagEntryCount (_G : HSSGen R grp α β) : ℕ :=
  ∑ s : Fin m, Fintype.card {i // grp i = s} * Fintype.card {i // grp i = s}

/-- Definitional expansion of `HSSGen.diagEntryCount`. -/
theorem diagEntryCount_def (G : HSSGen R grp α β) : G.diagEntryCount =
    ∑ s : Fin m, Fintype.card {i // grp i = s} * Fintype.card {i // grp i = s} := rfl

/-- Total number of scalar entries stored across the six off-diagonal generator families of `G`. -/
def offDiagParamCount (_G : HSSGen R grp α β) : ℕ :=
  ∑ s : Fin m, (Fintype.card {i // grp i = s} * α + α * α + α * Fintype.card {i // grp i = s} +
    Fintype.card {i // grp i = s} * β + β * β + β * Fintype.card {i // grp i = s})

/-- Definitional expansion of `HSSGen.offDiagParamCount`. -/
theorem offDiagParamCount_def (G : HSSGen R grp α β) : G.offDiagParamCount = ∑ s : Fin m,
    (Fintype.card {i // grp i = s} * α + α * α + α * Fintype.card {i // grp i = s} +
      Fintype.card {i // grp i = s} * β + β * β + β * Fintype.card {i // grp i = s}) := rfl

/-- Exact closed-form formula `G.offDiagParamCount = 2 * (α + β) * |I| + m * (α ^ 2 + β ^ 2)`. -/
theorem offDiagParamCount_eq (G : HSSGen R grp α β) :
    G.offDiagParamCount = 2 * (α + β) * Fintype.card I + m * (α ^ 2 + β ^ 2) := by
  have h : G.offDiagParamCount = ∑ s : Fin m,
      (2 * (α + β) * Fintype.card {i // grp i = s} + (α ^ 2 + β ^ 2)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, sum_card_fiber_eq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Linear $O((\alpha + \beta + 1) N)$ bound on `G.diagEntryCount` under bounded fiber sizes. -/
theorem diagEntryCount_le (G : HSSGen R grp α β) {c : ℕ}
    (hfib : ∀ s : Fin m, Fintype.card {i // grp i = s} ≤ c * (α + β + 1)) :
    G.diagEntryCount ≤ c * (α + β + 1) * Fintype.card I := by
  calc G.diagEntryCount ≤ ∑ s : Fin m, c * (α + β + 1) * Fintype.card {i // grp i = s} :=
        Finset.sum_le_sum fun s _ ↦ Nat.mul_le_mul_right _ (hfib s)
    _ = c * (α + β + 1) * Fintype.card I := by rw [← Finset.mul_sum, sum_card_fiber_eq]

/-- Linear $O((\alpha + \beta) N)$ bound on `G.offDiagParamCount` when `m * (α + β) ≤ C * N`. -/
theorem offDiagParamCount_le (G : HSSGen R grp α β) {C : ℕ}
    (hm : m * (α + β) ≤ C * Fintype.card I) :
    G.offDiagParamCount ≤ (2 + C) * (α + β) * Fintype.card I := by
  have hsq : α ^ 2 + β ^ 2 ≤ (α + β) * (α + β) := by nlinarith
  have hm' : m * (α ^ 2 + β ^ 2) ≤ C * (α + β) * Fintype.card I :=
    (Nat.mul_le_mul_left m hsq).trans <| by
      rw [← Nat.mul_assoc]; exact (Nat.mul_le_mul_right _ hm).trans_eq (by ring)
  rw [offDiagParamCount_eq]; nlinarith

/-- Combined linear $O((\alpha + \beta + 1) N)$ storage bound for `G`. -/
theorem diagEntryCount_add_offDiagParamCount_le (G : HSSGen R grp α β) {c C : ℕ}
    (hfib : ∀ s : Fin m, Fintype.card {i // grp i = s} ≤ c * (α + β + 1))
    (hm : m * (α + β) ≤ C * Fintype.card I) :
    G.diagEntryCount + G.offDiagParamCount ≤ (c + 2 + C) * (α + β + 1) * Fintype.card I := by
  have h1 := G.diagEntryCount_le hfib; have h2 := G.offDiagParamCount_le hm
  have h3 : (2 + C) * (α + β) * Fintype.card I ≤ (2 + C) * (α + β + 1) * Fintype.card I :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2 + C) (Nat.le_succ _))
  nlinarith

end StorageBounds
end HSSGen

section CutRankEquivalence
variable {K I : Type*} [Field K] [Fintype I] {m : ℕ}

/-- Block `(α, β)`-HSS off-diagonal cut-rank condition with respect to `grp : I → Fin m`. -/
def IsHSSBlockRankLe (grp : I → Fin m) (α β : ℕ) (A : Matrix I I K) : Prop :=
  ∀ k : Fin m,
    (A.submatrix (Subtype.val : {i // k < grp i} → I) (Subtype.val : {j // grp j ≤ k} → I)).rank ≤
      α ∧
    (A.submatrix (Subtype.val : {i // grp i ≤ k} → I) (Subtype.val : {j // k < grp j} → I)).rank ≤
      β

@[simp, grind =] theorem isHSSBlockRankLe_iff {grp : I → Fin m} {α β : ℕ} {A : Matrix I I K} :
    IsHSSBlockRankLe grp α β A ↔ ∀ k : Fin m,
      (A.submatrix (Subtype.val : {i // k < grp i} → I)
        (Subtype.val : {j // grp j ≤ k} → I)).rank ≤ α ∧
      (A.submatrix (Subtype.val : {i // grp i ≤ k} → I)
        (Subtype.val : {j // k < grp j} → I)).rank ≤ β := Iff.rfl

/-- Transposing `A` swaps the `(α, β)` cut-rank bounds to `(β, α)`. -/
theorem IsHSSBlockRankLe.transpose {grp : I → Fin m} {α β : ℕ} {A : Matrix I I K}
    (hA : IsHSSBlockRankLe grp α β A) : IsHSSBlockRankLe grp β α Aᵀ := fun k ↦
  ⟨by rw [← transpose_submatrix, rank_transpose]; exact (hA k).2,
   by rw [← transpose_submatrix, rank_transpose]; exact (hA k).1⟩

private lemma subdiag_cut_rank_le_of_hssGen {grp : I → Fin m} {α β : ℕ}
    (G : HSSGen K grp α β) (k : Fin m) :
    (G.toMatrix.submatrix (Subtype.val : {i // k < grp i} → I)
      (Subtype.val : {j // grp j ≤ k} → I)).rank ≤ α := by
  rw [rank_le_iff_exists_eq_mul]
  let L : Matrix {i // k < grp i} (Fin α) K := Matrix.of fun i a ↦
    (G.subColGen (grp i.1) * subdiagTrans G.subTransGen k (grp i.1)) ⟨i.1, rfl⟩ a
  let R : Matrix (Fin α) {j // grp j ≤ k} K := Matrix.of fun a j ↦
    if hjk : grp j.1 = k then G.subRowGen k a ⟨j.1, hjk⟩
    else (G.subTransGen k * subdiagTrans G.subTransGen (grp j.1) k *
      G.subRowGen (grp j.1)) a ⟨j.1, rfl⟩
  refine ⟨L, R, ?_⟩
  ext i j; rw [submatrix_apply, G.toMatrix_apply_of_lt (lt_of_le_of_lt j.2 i.2)]
  by_cases hjk : grp j.1 = k
  · have hmul : (L * R) i j = (G.subColGen (grp i.1) * subdiagTrans G.subTransGen k (grp i.1) *
        G.subRowGen k) ⟨i.1, rfl⟩ ⟨j.1, hjk⟩ := by
      simp only [Matrix.mul_apply, Matrix.of_apply, L, R, hjk, ↓reduceDIte]
    rw [hmul]; clear L R hmul; rcases j with ⟨jval, hjle⟩; dsimp at hjk ⊢; subst hjk; rfl
  · have hjlt : grp j.1 < k := lt_of_le_of_ne j.2 hjk
    have hmul : (L * R) i j = ((G.subColGen (grp i.1) * subdiagTrans G.subTransGen k (grp i.1)) *
        (G.subTransGen k * subdiagTrans G.subTransGen (grp j.1) k *
          G.subRowGen (grp j.1))) ⟨i.1, rfl⟩ ⟨j.1, rfl⟩ := by
      simp only [Matrix.mul_apply, Matrix.of_apply, L, R, hjk, ↓reduceDIte]
    rw [hmul, subdiagTrans_split G.subTransGen hjlt i.2]; simp only [Matrix.mul_assoc]

/-- Every block `(α, β)`-HSS generator assembles to a matrix satisfying `IsHSSBlockRankLe`. -/
theorem HSSGen.isHSSBlockRankLe_toMatrix {grp : I → Fin m} {α β : ℕ} (G : HSSGen K grp α β) :
    IsHSSBlockRankLe grp α β G.toMatrix := fun k ↦ by
  refine ⟨subdiag_cut_rank_le_of_hssGen G k, ?_⟩
  have htr := subdiag_cut_rank_le_of_hssGen G.transpose k
  rwa [G.toMatrix_transpose, ← transpose_submatrix, rank_transpose] at htr

private lemma exists_padded_factor_same_range {m₀ n₀ : Type*} [Fintype n₀]
    (H : Matrix m₀ n₀ K) {α : ℕ} (hr : H.rank ≤ α) :
    ∃ (L : Matrix m₀ (Fin α) K) (R : Matrix (Fin α) n₀ K),
      H = L * R ∧ LinearMap.range L.mulVecLin = LinearMap.range H.mulVecLin := by
  classical
  obtain ⟨L₀, R₀, hH₀⟩ := H.exists_eq_mul_fin_rank
  have hrange₀ := range_left_factor_eq (by simp) hH₀
  let e : Fin α ≃ Fin H.rank ⊕ Fin (α - H.rank) :=
    (finCongr (Nat.add_sub_of_le hr).symm).trans finSumFinEquiv.symm
  let L : Matrix m₀ (Fin α) K := (fromCols L₀ (0 : Matrix m₀ (Fin (α - H.rank)) K)).submatrix id e
  let R : Matrix (Fin α) n₀ K := (fromRows R₀ (0 : Matrix (Fin (α - H.rank)) n₀ K)).submatrix e id
  have hLR : H = L * R := by
    simpa only [L, R, submatrix_mul_equiv, fromCols_mul_fromRows, Matrix.zero_mul, add_zero,
      submatrix_id_id] using hH₀
  refine ⟨L, R, hLR, le_antisymm ?_ ?_⟩
  · rintro _ ⟨v, rfl⟩; rw [← hrange₀]; refine ⟨fun r ↦ v (e.symm (Sum.inl r)), ?_⟩
    ext i; simp only [mulVecLin_apply, mulVec, dotProduct, L, submatrix_apply, id_eq]
    rw [← e.symm.sum_comp, Fintype.sum_sum_type]; simp [fromCols_apply_inl, fromCols_apply_inr]
  · rw [hLR, mulVecLin_mul]; exact LinearMap.range_comp_le_range _ _

private lemma exists_subdiag_generators (grp : I → Fin m) (α : ℕ) (M : Matrix I I K)
    (hsub : ∀ k : Fin m,
      (M.submatrix (Subtype.val : {i // k < grp i} → I)
        (Subtype.val : {j // grp j ≤ k} → I)).rank ≤ α) :
    ∃ (U : ∀ s : Fin m, Matrix {i // grp i = s} (Fin α) K)
      (W : Fin m → Matrix (Fin α) (Fin α) K)
      (V : ∀ s : Fin m, Matrix (Fin α) {j // grp j = s} K),
      ∀ i j : I, grp j < grp i →
        (U (grp i) * subdiagTrans W (grp j) (grp i) * V (grp j)) ⟨i, rfl⟩ ⟨j, rfl⟩ = M i j := by
  classical
  let H : ∀ k : Fin m, Matrix {i // k < grp i} {j // grp j ≤ k} K :=
    fun k ↦ M.submatrix Subtype.val Subtype.val
  choose L R hLR hrange using fun k : Fin m ↦ exists_padded_factor_same_range (H k) (hsub k)
  have hnest : ∀ (k' k : Fin m) (hk'k : k' < k), k.val = k'.val + 1 →
      ∃ Wk : Matrix (Fin α) (Fin α) K,
        (L k').submatrix (fun i : {i // k < grp i} ↦ ⟨i.1, lt_trans hk'k i.2⟩) id =
          L k * Wk := fun k' k hk'k _ ↦ by
    have hcol : ∀ a : Fin α, (fun i : {i // k < grp i} ↦ L k' ⟨i.1, lt_trans hk'k i.2⟩ a) ∈
        LinearMap.range (L k).mulVecLin := fun a ↦ by
      obtain ⟨y, hy⟩ : (L k').mulVecLin (Pi.single a 1) ∈ LinearMap.range (H k').mulVecLin := by
        rw [← hrange k']; exact ⟨Pi.single a 1, rfl⟩
      rw [hrange k]; refine ⟨fun j ↦ if hj : grp j.1 ≤ k' then y ⟨j.1, hj⟩ else 0, ?_⟩; ext i
      have hyi := congr_fun hy ⟨i.1, lt_trans hk'k i.2⟩
      have hLa : (L k').mulVecLin (Pi.single a 1) ⟨i.1, lt_trans hk'k i.2⟩ =
          L k' ⟨i.1, lt_trans hk'k i.2⟩ a := by simp [mulVec, dotProduct, Pi.single_apply]
      rw [hLa] at hyi; rw [← hyi]
      simp only [mulVecLin_apply, mulVec, dotProduct, H, submatrix_apply]; symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun j : {j // grp j ≤ k} ↦
          grp j.1 ≤ k')) (fun j _ hj ↦ by simp at hj; simp [hj])]
      exact Finset.sum_bij (fun (j : {j // grp j ≤ k'}) _ ↦ (⟨j.1, le_trans j.2 hk'k.le⟩ :
          {j // grp j ≤ k})) (fun j _ ↦ by simp [j.2])
        (fun j₁ _ j₂ _ h ↦ by cases j₁; cases j₂; cases h; rfl)
        (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
        (fun j _ ↦ by simp [j.2])
    choose w hw using hcol
    refine ⟨Matrix.of fun b a ↦ w a b, ?_⟩
    ext i a; simpa [Matrix.mul_apply, mulVec, dotProduct] using (congr_fun (hw a) i).symm
  let U : ∀ s : Fin m, Matrix {i // grp i = s} (Fin α) K := fun s ↦
    if hs : 0 < s.val then
      let s' : Fin m := ⟨s.val - 1, by omega⟩
      (L s').submatrix
        (fun i ↦ ⟨i.1, by change s'.val < (grp i.1).val; rw [i.2]; dsimp [s']; omega⟩) id
    else 0
  let V : ∀ t : Fin m, Matrix (Fin α) {j // grp j = t} K := fun t ↦
    (R t).submatrix id (fun j ↦ ⟨j.1, j.2.le⟩)
  let W : Fin m → Matrix (Fin α) (Fin α) K := fun k ↦
    if hk : 0 < k.val then Classical.choose (hnest ⟨k.val - 1, by omega⟩ k
      (by change k.val - 1 < k.val; omega) (by dsimp; omega)) else 0
  have hW_spec : ∀ (k' k : Fin m) (hk'k : k' < k) (_ : k.val = k'.val + 1),
      (L k').submatrix (fun i : {i // k < grp i} ↦ ⟨i.1, lt_trans hk'k i.2⟩) id =
        L k * W k := fun k' k hk'k hkk' ↦ by
    have hk0 : 0 < k.val := by omega
    have hklt : k.val - 1 < m := Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt
    obtain rfl : k' = ⟨k.val - 1, hklt⟩ := by ext; dsimp; omega
    simp only [W, hk0, ↓reduceDIte]
    exact Classical.choose_spec (hnest ⟨k.val - 1, hklt⟩ k hk'k (by dsimp; omega))
  have hchain : ∀ (t k s : Fin m) (htk : t ≤ k) (_ : s.val = k.val + 1),
      (L t).submatrix (fun i : {i // k < grp i} ↦ ⟨i.1, lt_of_le_of_lt htk i.2⟩) id =
        L k * subdiagTrans W t s := fun t k s htk hsk ↦ by
    obtain ⟨d, hd⟩ : ∃ d : ℕ, k.val = t.val + d :=
      ⟨k.val - t.val, by have := Fin.le_iff_val_le_val.mp htk; omega⟩
    induction d generalizing k s with
    | zero =>
      obtain rfl : k = t := by ext; omega
      rw [subdiagTrans_of_le W (by omega), Matrix.mul_one]; rfl
    | succ d ih =>
      let k' : Fin m := ⟨t.val + d, by omega⟩
      have htk' : t ≤ k' := by change t.val ≤ t.val + d; omega
      have hk'k : k' < k := by change t.val + d < k.val; omega
      have hsub_ih := congr_arg (fun X : Matrix {i // k' < grp i} (Fin α) K ↦
        X.submatrix (fun i : {i // k < grp i} ↦ ⟨i.1, lt_trans hk'k i.2⟩) id)
        (ih k' k htk' (by dsimp [k']; omega) rfl)
      simp only [submatrix_submatrix, Function.comp_def, id_eq] at hsub_ih
      have hmul_sub : ((L k' * subdiagTrans W t k).submatrix
          (fun i : {i // k < grp i} ↦ ⟨i.1, lt_trans hk'k i.2⟩) id) =
        ((L k').submatrix (fun i : {i // k < grp i} ↦ ⟨i.1, lt_trans hk'k i.2⟩) id) *
          subdiagTrans W t k := by ext i a; simp [Matrix.mul_apply]
      exact hsub_ih.trans <| by
        rw [hmul_sub, hW_spec k' k hk'k (by dsimp [k']; omega), Matrix.mul_assoc,
          ← subdiagTrans_step_right W (lt_of_le_of_lt htk' hk'k) hsk]
  refine ⟨U, W, V, fun i j hji ↦ ?_⟩
  have hji_val : (grp j).val < (grp i).val := hji
  let k : Fin m := ⟨(grp i).val - 1, by omega⟩
  have htk : grp j ≤ k := by change (grp j).val ≤ (grp i).val - 1; omega
  have hkg : k < grp i := by change (grp i).val - 1 < (grp i).val; omega
  have hUi : U (grp i) ⟨i, rfl⟩ = L k ⟨i, hkg⟩ := by
    simp only [U, Nat.zero_lt_of_lt hji_val, ↓reduceDIte]; rfl
  have hLrow : (U (grp i) * subdiagTrans W (grp j) (grp i)) ⟨i, rfl⟩ = L (grp j) ⟨i, hji⟩ := by
    ext a; simpa [Matrix.mul_apply, hUi] using
      (congr_fun (congr_fun (hchain (grp j) k (grp i) htk (by dsimp [k]; omega)) ⟨i, hkg⟩) a).symm
  calc (U (grp i) * subdiagTrans W (grp j) (grp i) * V (grp j)) ⟨i, rfl⟩ ⟨j, rfl⟩
      = ∑ a : Fin α, L (grp j) ⟨i, hji⟩ a * R (grp j) a ⟨j, le_rfl⟩ := by
          simp only [Matrix.mul_apply, V, submatrix_apply, id_eq]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [← congr_fun hLrow a, Matrix.mul_apply]
    _ = M i j := by rw [← Matrix.mul_apply, ← hLR (grp j)]; rfl

/-- Any matrix satisfying `IsHSSBlockRankLe grp α β A` admits a block `(α, β)`-HSS generator. -/
theorem IsHSSBlockRankLe.exists_hssGen {grp : I → Fin m} {α β : ℕ} {A : Matrix I I K}
    (hA : IsHSSBlockRankLe grp α β A) : ∃ G : HSSGen K grp α β, G.toMatrix = A := by
  obtain ⟨U, W, V, hsub⟩ := exists_subdiag_generators grp α A fun k ↦ (hA k).1
  obtain ⟨U', W', V', hsup'⟩ := exists_subdiag_generators grp β Aᵀ fun k ↦ (hA.transpose k).1
  refine ⟨HSSGen.mk (fun s ↦ A.submatrix Subtype.val Subtype.val) U W V
    (fun s ↦ (V' s)ᵀ) (fun s ↦ (W' s)ᵀ) (fun s ↦ (U' s)ᵀ), ?_⟩
  ext i j
  rcases lt_trichotomy (grp i) (grp j) with hij | hij | hij
  · rw [HSSGen.toMatrix_apply_of_gt _ hij]
    have hmul : (V' (grp i))ᵀ * supdiagTrans (fun s ↦ (W' s)ᵀ) (grp i) (grp j) * (U' (grp j))ᵀ =
        (U' (grp j) * subdiagTrans W' (grp i) (grp j) * V' (grp i))ᵀ := by
      rw [transpose_mul, transpose_mul, transpose_subdiagTrans, Matrix.mul_assoc]
    exact (congr_fun (congr_fun hmul ⟨i, rfl⟩) ⟨j, rfl⟩).trans (hsup' j i hij)
  · rw [HSSGen.toMatrix_apply_eq _ hij]; rfl
  · rw [HSSGen.toMatrix_apply_of_lt _ hij]; exact hsub i j hij

/-- **Block `(α, β)`-HSS generator characterization theorem.** -/
theorem isHSSBlockRankLe_iff_exists_hssGen (grp : I → Fin m) (α β : ℕ) (A : Matrix I I K) :
    IsHSSBlockRankLe grp α β A ↔ ∃ G : HSSGen K grp α β, G.toMatrix = A :=
  ⟨IsHSSBlockRankLe.exists_hssGen, fun ⟨G, hG⟩ ↦ hG ▸ G.isHSSBlockRankLe_toMatrix⟩

end CutRankEquivalence

section InversePreservation
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I] {m : ℕ}

/-- At every cut `k`, the strict-subdiagonal cut block of `A⁻¹` has the same rank as `A`. -/
theorem rank_cut_submatrix_inv_subdiag (grp : I → Fin m) {A : Matrix I I K} (hA : IsUnit A)
    (k : Fin m) :
    ((A⁻¹).submatrix (Subtype.val : {i // k < grp i} → I)
      (Subtype.val : {j // grp j ≤ k} → I)).rank =
    (A.submatrix (Subtype.val : {i // k < grp i} → I)
      (Subtype.val : {j // grp j ≤ k} → I)).rank := by
  let egt : {i : I // k < grp i} ≃ {i : I // ¬ grp i ≤ k} :=
    Equiv.subtypeEquivRight fun _ ↦ not_le.symm
  have hsub (M : Matrix I I K) :
      M.submatrix (Subtype.val : {i // k < grp i} → I) (Subtype.val : {j // grp j ≤ k} → I) =
        (M.submatrix (Subtype.val : {i // ¬ grp i ≤ k} → I)
          (Subtype.val : {j // grp j ≤ k} → I)).reindex egt.symm (Equiv.refl _) := rfl
  rw [hsub (A⁻¹), hsub A, rank_reindex, rank_reindex]
  exact rank_submatrix_inv_compl hA (fun i ↦ grp i ≤ k)

/-- At every cut `k`, the strict-superdiagonal cut block of `A⁻¹` has the same rank as `A`. -/
theorem rank_cut_submatrix_inv_supdiag (grp : I → Fin m) {A : Matrix I I K} (hA : IsUnit A)
    (k : Fin m) :
    ((A⁻¹).submatrix (Subtype.val : {i // grp i ≤ k} → I)
      (Subtype.val : {j // k < grp j} → I)).rank =
    (A.submatrix (Subtype.val : {i // grp i ≤ k} → I)
      (Subtype.val : {j // k < grp j} → I)).rank := by
  let egt : {j : I // k < grp j} ≃ {j : I // ¬ grp j ≤ k} :=
    Equiv.subtypeEquivRight fun _ ↦ not_le.symm
  have hsub (M : Matrix I I K) :
      M.submatrix (Subtype.val : {i // grp i ≤ k} → I) (Subtype.val : {j // k < grp j} → I) =
        (M.submatrix (Subtype.val : {i // grp i ≤ k} → I)
          (Subtype.val : {j // ¬ grp j ≤ k} → I)).reindex (Equiv.refl _) egt.symm := rfl
  rw [hsub (A⁻¹), hsub A, rank_reindex, rank_reindex]
  exact rank_submatrix_inv_compl_symm hA (fun i ↦ grp i ≤ k)

/-- **Inverse preservation of block `(α, β)`-HSS cut ranks.** -/
theorem IsHSSBlockRankLe.inv {grp : I → Fin m} {α β : ℕ} {A : Matrix I I K}
    (hA : IsUnit A) (hHSS : IsHSSBlockRankLe grp α β A) : IsHSSBlockRankLe grp α β A⁻¹ := fun k ↦ by
  rw [rank_cut_submatrix_inv_subdiag grp hA k, rank_cut_submatrix_inv_supdiag grp hA k]
  exact hHSS k

/-- For invertible `A`, `IsHSSBlockRankLe grp α β A⁻¹ ↔ IsHSSBlockRankLe grp α β A`. -/
theorem isHSSBlockRankLe_inv_iff (grp : I → Fin m) (α β : ℕ) {A : Matrix I I K} (hA : IsUnit A) :
    IsHSSBlockRankLe grp α β A⁻¹ ↔ IsHSSBlockRankLe grp α β A := by
  refine ⟨fun h ↦ ?_, IsHSSBlockRankLe.inv hA⟩
  simpa [nonsing_inv_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA)] using
    h.inv (isUnit_nonsing_inv_iff.mpr hA)

/-- **Inverse generator theorem**: if `G.toMatrix` is invertible, `(G.toMatrix)⁻¹` admits an
`(α, β)`-HSS generator. -/
theorem HSSGen.exists_inv {grp : I → Fin m} {α β : ℕ} (G : HSSGen K grp α β)
    (hUnit : IsUnit G.toMatrix) : ∃ G_inv : HSSGen K grp α β, G_inv.toMatrix = G.toMatrix⁻¹ :=
  (G.isHSSBlockRankLe_toMatrix.inv hUnit).exists_hssGen

end InversePreservation

namespace HSSGen

/-! ### 3b. Two-Pass Fast Matrix-Vector Multiplication and Linear Complexity -/

section FastMulVec
variable {R I : Type*} [Semiring R] [Fintype I] {m : ℕ} {grp : I → Fin m} {α β : ℕ}

/-- Auxiliary `k`-step forward state vector recurrence for `HSSGen.forwardState`. -/
def forwardStateAux (G : HSSGen R grp α β) (x : I → R) : ℕ → Fin α → R
  | 0 => 0
  | k + 1 => if hk : k < m then
      G.subTransGen ⟨k, hk⟩ *ᵥ forwardStateAux G x k + G.subRowGen ⟨k, hk⟩ *ᵥ fun j ↦ x j.1
    else 0

/-- Auxiliary `d`-step backward state vector recurrence for `HSSGen.backwardState`. -/
def backwardStateAux (G : HSSGen R grp α β) (x : I → R) : ℕ → Fin β → R
  | 0 => 0
  | d + 1 => if h : m - 1 - d < m then
      G.supTransGen ⟨m - 1 - d, h⟩ *ᵥ backwardStateAux G x d +
        G.supRowGen ⟨m - 1 - d, h⟩ *ᵥ fun j ↦ x j.1
    else 0

/-- Forward subdiagonal state vector $f_s(x) \in R^\alpha$ at block `s : Fin m`. -/
def forwardState (G : HSSGen R grp α β) (x : I → R) (s : Fin m) : Fin α → R :=
  forwardStateAux G x s.val

/-- Backward superdiagonal state vector $b_s(x) \in R^\beta$ at block `s : Fin m`. -/
def backwardState (G : HSSGen R grp α β) (x : I → R) (s : Fin m) : Fin β → R :=
  backwardStateAux G x (m - 1 - s.val)

@[simp, grind =] theorem forwardState_zero (G : HSSGen R grp α β) (x : I → R) {s : Fin m}
    (hs : s.val = 0) : G.forwardState x s = 0 := by simp [forwardState, hs, forwardStateAux]

/-- Forward recurrence when `s.val = s'.val + 1`. -/
theorem forwardState_step (G : HSSGen R grp α β) (x : I → R) {s' s : Fin m}
    (hs : s.val = s'.val + 1) :
    G.forwardState x s =
      G.subTransGen s' *ᵥ G.forwardState x s' + G.subRowGen s' *ᵥ fun j ↦ x j.1 := by
  simp only [forwardState, hs, forwardStateAux, s'.isLt, ↓reduceDIte]

/-- Explicit expansion of `G.forwardState x s` over all preceding blocks `t < s`. -/
theorem forwardState_eq_sum (G : HSSGen R grp α β) (x : I → R) (s : Fin m) :
    G.forwardState x s = ∑ t ∈ Finset.univ.filter (· < s),
      (subdiagTrans G.subTransGen t s * G.subRowGen t) *ᵥ fun j ↦ x j.1 := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, s.val = k := ⟨s.val, rfl⟩
  induction k generalizing s with
  | zero =>
    rw [G.forwardState_zero x hk, show Finset.univ.filter (· < s) = ∅ by ext; simp [Fin.lt_def, hk],
      Finset.sum_empty]
  | succ k ih =>
    let s' : Fin m := ⟨k, by omega⟩
    have hs_eq : s.val = s'.val + 1 := hk
    have hfilt : Finset.univ.filter (· < s) = insert s' (Finset.univ.filter (· < s')) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.lt_def, Fin.ext_iff, hk]; dsimp [s']; omega
    rw [G.forwardState_step x hs_eq, ih s' rfl, hfilt, Finset.sum_insert (by simp),
      subdiagTrans_of_le G.subTransGen (by omega), Matrix.one_mul, add_comm]
    congr 1; rw [mulVec_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [subdiagTrans_step_right G.subTransGen (Finset.mem_filter.mp ht).2 hs_eq,
      Matrix.mul_assoc, mulVec_mulVec]

@[simp, grind =] theorem backwardState_last (G : HSSGen R grp α β) (x : I → R) {s : Fin m}
    (hs : s.val + 1 = m) : G.backwardState x s = 0 := by
  simp [backwardState, show m - 1 - s.val = 0 by omega, backwardStateAux]

/-- Backward recurrence when `s'.val = s.val + 1`. -/
theorem backwardState_step (G : HSSGen R grp α β) (x : I → R) {s s' : Fin m}
    (hs' : s'.val = s.val + 1) :
    G.backwardState x s =
      G.supTransGen s' *ᵥ G.backwardState x s' + G.supRowGen s' *ᵥ fun j ↦ x j.1 := by
  have h1 : m - 1 - s.val = (m - 1 - s'.val) + 1 := by omega
  have h2 : m - 1 - (m - 1 - s'.val) < m := by omega
  have hfin : (⟨m - 1 - (m - 1 - s'.val), h2⟩ : Fin m) = s' := by ext; dsimp; omega
  simp only [backwardState, h1, backwardStateAux, h2, ↓reduceDIte]; rw [hfin]

/-- Explicit expansion of `G.backwardState x s` over all succeeding blocks `s < t`. -/
theorem backwardState_eq_sum (G : HSSGen R grp α β) (x : I → R) (s : Fin m) :
    G.backwardState x s = ∑ t ∈ Finset.univ.filter (s < ·),
      (supdiagTrans G.supTransGen s t * G.supRowGen t) *ᵥ fun j ↦ x j.1 := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, m - 1 - s.val = d := ⟨m - 1 - s.val, rfl⟩
  induction d generalizing s with
  | zero =>
    have hempty : Finset.univ.filter (s < ·) = ∅ := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, Fin.lt_def]; have := t.isLt; omega
    rw [G.backwardState_last x (by omega), hempty, Finset.sum_empty]
  | succ d ih =>
    let s' : Fin m := ⟨s.val + 1, by omega⟩
    have hfilt : Finset.univ.filter (s < ·) = insert s' (Finset.univ.filter (s' < ·)) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.lt_def, Fin.ext_iff]; dsimp [s']; omega
    rw [G.backwardState_step x (s' := s') rfl, ih s' (by dsimp [s']; omega), hfilt,
      Finset.sum_insert (by simp), supdiagTrans_of_le G.supTransGen (by dsimp [s']; omega),
      Matrix.one_mul, add_comm]
    congr 1; rw [mulVec_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [supdiagTrans_step_left G.supTransGen (s' := s') rfl (Finset.mem_filter.mp ht).2,
      Matrix.mul_assoc, mulVec_mulVec]

/-- **Two-pass fast matrix-vector multiplication** for a block `(α, β)`-HSS generator `G`. -/
def fastMulVec (G : HSSGen R grp α β) (x : I → R) : I → R := fun i ↦
  (G.diagBlock (grp i) *ᵥ (fun j ↦ x j.1) + G.subColGen (grp i) *ᵥ G.forwardState x (grp i) +
    G.supColGen (grp i) *ᵥ G.backwardState x (grp i)) ⟨i, rfl⟩

/-- Definitional expansion of `HSSGen.fastMulVec`. -/
theorem fastMulVec_def (G : HSSGen R grp α β) (x : I → R) :
    G.fastMulVec x = fun i ↦ (G.diagBlock (grp i) *ᵥ (fun j ↦ x j.1) +
      G.subColGen (grp i) *ᵥ G.forwardState x (grp i) +
      G.supColGen (grp i) *ᵥ G.backwardState x (grp i)) ⟨i, rfl⟩ := rfl

@[simp, grind =] theorem fastMulVec_apply (G : HSSGen R grp α β) (x : I → R) (i : I) :
    G.fastMulVec x i = (G.diagBlock (grp i) *ᵥ (fun j ↦ x j.1) +
      G.subColGen (grp i) *ᵥ G.forwardState x (grp i) +
      G.supColGen (grp i) *ᵥ G.backwardState x (grp i)) ⟨i, rfl⟩ := rfl

/-- **Exact correctness of `fastMulVec`**: `G.fastMulVec x = G.toMatrix *ᵥ x`. -/
@[simp] theorem fastMulVec_eq_mulVec (G : HSSGen R grp α β) (x : I → R) :
    G.fastMulVec x = G.toMatrix *ᵥ x := by
  ext i; let s := grp i
  rw [fastMulVec_apply, G.forwardState_eq_sum x s, G.backwardState_eq_sum x s,
    mulVec_sum, mulVec_sum]
  simp only [Pi.add_apply, Finset.sum_apply, mulVec_mulVec, ← Matrix.mul_assoc]
  have hpart : (G.toMatrix *ᵥ x) i =
      ∑ t : Fin m, ∑ j : {j // grp j = t}, G.toMatrix i j.1 * x j.1 := by
    rw [mulVec, dotProduct, ← (Equiv.sigmaFiberEquiv grp).sum_comp, Fintype.sum_sigma]; rfl
  have huniv : (Finset.univ : Finset (Fin m)) =
      insert s (Finset.univ.filter (· < s) ∪ Finset.univ.filter (s < ·)) := by
    ext t; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
      true_and, true_iff]
    rcases lt_trichotomy t s with h | rfl | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr h)
  have hdisj : Disjoint (Finset.univ.filter (· < s)) (Finset.univ.filter (s < ·)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  conv_rhs => rw [hpart, huniv, Finset.sum_insert (by simp), Finset.sum_union hdisj, ← add_assoc]
  refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_
  · simp only [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [G.toMatrix_apply_of_grp_eq rfl j.2]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_; simp only [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ by
      subst hj; rw [G.toMatrix_apply_of_lt (Finset.mem_filter.mp ht).2]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_; simp only [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ by
      subst hj; rw [G.toMatrix_apply_of_gt (Finset.mem_filter.mp ht).2]

end FastMulVec

section FastMulVecFlops
variable {R I : Type*} [Fintype I] {m : ℕ} {grp : I → Fin m} {α β : ℕ}

/-- Exact scalar multiply-and-add operation count of the two-pass `fastMulVec` algorithm. -/
def fastMulVecFlops (_G : HSSGen R grp α β) : ℕ :=
  ∑ s : Fin m, (2 * (Fintype.card {i // grp i = s} * Fintype.card {i // grp i = s} +
      Fintype.card {i // grp i = s} * α + α * α + α * Fintype.card {i // grp i = s} +
      Fintype.card {i // grp i = s} * β + β * β + β * Fintype.card {i // grp i = s}) +
    α + β + 2 * Fintype.card {i // grp i = s})

/-- Definitional expansion of `HSSGen.fastMulVecFlops`. -/
theorem fastMulVecFlops_def (G : HSSGen R grp α β) :
    G.fastMulVecFlops = ∑ s : Fin m,
      (2 * (Fintype.card {i // grp i = s} * Fintype.card {i // grp i = s} +
          Fintype.card {i // grp i = s} * α + α * α + α * Fintype.card {i // grp i = s} +
          Fintype.card {i // grp i = s} * β + β * β + β * Fintype.card {i // grp i = s}) +
        α + β + 2 * Fintype.card {i // grp i = s}) := rfl

/-- Closed-form relation for `fastMulVecFlops`. -/
theorem fastMulVecFlops_eq (G : HSSGen R grp α β) :
    G.fastMulVecFlops =
      2 * G.diagEntryCount + 2 * G.offDiagParamCount + m * (α + β) + 2 * Fintype.card I := by
  have h : G.fastMulVecFlops = ∑ s : Fin m,
      (2 * (Fintype.card {i // grp i = s} * Fintype.card {i // grp i = s}) +
        2 * (Fintype.card {i // grp i = s} * α + α * α + α * Fintype.card {i // grp i = s} +
              Fintype.card {i // grp i = s} * β + β * β + β * Fintype.card {i // grp i = s}) +
        (α + β) + 2 * Fintype.card {i // grp i = s}) := Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, sum_card_fiber_eq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, diagEntryCount_def, offDiagParamCount_def]

/-- **Linear $O((\alpha + \beta + 1) N)$ arithmetic complexity of `fastMulVec`.** -/
theorem fastMulVecFlops_le (G : HSSGen R grp α β) {c C : ℕ}
    (hfib : ∀ s : Fin m, Fintype.card {i // grp i = s} ≤ c * (α + β + 1))
    (hm : m * (α + β) ≤ C * Fintype.card I) :
    G.fastMulVecFlops ≤ (2 * c + 3 * C + 6) * (α + β + 1) * Fintype.card I := by
  have hdiag := G.diagEntryCount_le hfib; have hoff := G.offDiagParamCount_le hm
  have hoff' : (2 + C) * (α + β) * Fintype.card I ≤ (2 + C) * (α + β + 1) * Fintype.card I :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2 + C) (Nat.le_succ _))
  have hm' : C * Fintype.card I ≤ C * (α + β + 1) * Fintype.card I := by nlinarith
  have hN : 2 * Fintype.card I ≤ 2 * (α + β + 1) * Fintype.card I := by nlinarith
  rw [fastMulVecFlops_eq]; nlinarith

end FastMulVecFlops

/-! ### 3c. Constructive Algebraic Closure Operations on `HSSGen` -/

section Closure
variable {I : Type*} {m : ℕ} {grp : I → Fin m}

/-- The zero block `(α, β)`-HSS generator. -/
def zero (R : Type*) [Zero R] (grp : I → Fin m) (α β : ℕ) : HSSGen R grp α β where
  diagBlock _ := 0; subColGen _ := 0; subTransGen _ := 0; subRowGen _ := 0
  supColGen _ := 0; supTransGen _ := 0; supRowGen _ := 0

/-- Definitional expansion of `HSSGen.zero`. -/
theorem zero_def (R : Type*) [Zero R] (grp : I → Fin m) (α β : ℕ) :
    zero R grp α β = HSSGen.mk (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := rfl

/-- The zero generator assembles to the zero matrix. -/
@[simp, grind =] theorem toMatrix_zero (R : Type*) [Semiring R] (grp : I → Fin m) (α β : ℕ) :
    (zero R grp α β).toMatrix = 0 := by ext i j; simp [toMatrix, zero]

/-- Additive inverse `-G` of a block `(α, β)`-HSS generator. -/
def neg {R : Type*} [Neg R] {α β : ℕ} (G : HSSGen R grp α β) : HSSGen R grp α β where
  diagBlock s := -G.diagBlock s; subColGen s := -G.subColGen s
  subTransGen := G.subTransGen; subRowGen := G.subRowGen
  supColGen s := -G.supColGen s; supTransGen := G.supTransGen; supRowGen := G.supRowGen

/-- Definitional expansion of `HSSGen.neg`. -/
theorem neg_def {R : Type*} [Neg R] {α β : ℕ} (G : HSSGen R grp α β) :
    G.neg = HSSGen.mk (fun s ↦ -G.diagBlock s) (fun s ↦ -G.subColGen s) G.subTransGen
      G.subRowGen (fun s ↦ -G.supColGen s) G.supTransGen G.supRowGen := rfl

/-- Over a ring, `G.neg` assembles to `-G.toMatrix`. -/
@[simp, grind =] theorem toMatrix_neg {R : Type*} [Ring R] {α β : ℕ} (G : HSSGen R grp α β) :
    G.neg.toMatrix = -G.toMatrix := by
  ext i j; simp only [toMatrix, neg, Matrix.of_apply, Matrix.neg_apply]; split_ifs <;> simp

/-- Left scalar multiple `c • G` of a block `(α, β)`-HSS generator. -/
def smul {R : Type*} [Semiring R] {α β : ℕ} (c : R) (G : HSSGen R grp α β) : HSSGen R grp α β where
  diagBlock s := c • G.diagBlock s; subColGen s := c • G.subColGen s
  subTransGen := G.subTransGen; subRowGen := G.subRowGen
  supColGen s := c • G.supColGen s; supTransGen := G.supTransGen; supRowGen := G.supRowGen

/-- Definitional expansion of `HSSGen.smul`. -/
theorem smul_def {R : Type*} [Semiring R] {α β : ℕ} (c : R) (G : HSSGen R grp α β) :
    G.smul c = HSSGen.mk (fun s ↦ c • G.diagBlock s) (fun s ↦ c • G.subColGen s) G.subTransGen
      G.subRowGen (fun s ↦ c • G.supColGen s) G.supTransGen G.supRowGen := rfl

/-- Over a semiring, `G.smul c` assembles to `c • G.toMatrix`. -/
@[simp, grind =] theorem toMatrix_smul {R : Type*} [Semiring R] {α β : ℕ} (c : R)
    (G : HSSGen R grp α β) : (G.smul c).toMatrix = c • G.toMatrix := by
  ext i j; simp only [toMatrix, smul, Matrix.of_apply, Matrix.smul_apply]; split_ifs <;> simp

/-- Two-sided diagonal / outer-product scaling of `G` by `u, v : I → R`, preserving `(α, β)`. -/
def diagScale {R : Type*} [Mul R] {α β : ℕ} (G : HSSGen R grp α β) (u v : I → R) :
    HSSGen R grp α β where
  diagBlock s := Matrix.of fun i j ↦ u i.1 * G.diagBlock s i j * v j.1
  subColGen s := Matrix.of fun i a ↦ u i.1 * G.subColGen s i a; subTransGen := G.subTransGen
  subRowGen s := Matrix.of fun a j ↦ G.subRowGen s a j * v j.1
  supColGen s := Matrix.of fun i b ↦ u i.1 * G.supColGen s i b; supTransGen := G.supTransGen
  supRowGen s := Matrix.of fun b j ↦ G.supRowGen s b j * v j.1

/-- Definitional expansion of `HSSGen.diagScale`. -/
theorem diagScale_def {R : Type*} [Mul R] {α β : ℕ} (G : HSSGen R grp α β) (u v : I → R) :
    G.diagScale u v = HSSGen.mk (fun s ↦ Matrix.of fun i j ↦ u i.1 * G.diagBlock s i j * v j.1)
      (fun s ↦ Matrix.of fun i a ↦ u i.1 * G.subColGen s i a) G.subTransGen
      (fun s ↦ Matrix.of fun a j ↦ G.subRowGen s a j * v j.1)
      (fun s ↦ Matrix.of fun i b ↦ u i.1 * G.supColGen s i b) G.supTransGen
      (fun s ↦ Matrix.of fun b j ↦ G.supRowGen s b j * v j.1) := rfl

/-- Over a commutative semiring, `(G.diagScale u v).toMatrix = G.toMatrix ⊙ vecMulVec u v`. -/
theorem toMatrix_diagScale_eq_hadamard {R : Type*} [CommSemiring R] {α β : ℕ}
    (G : HSSGen R grp α β) (u v : I → R) :
    (G.diagScale u v).toMatrix = G.toMatrix ⊙ vecMulVec u v := by
  ext i j; rw [hadamard_apply, vecMulVec_apply]
  rcases lt_trichotomy (grp i) (grp j) with hij | hij | hij
  · rw [(G.diagScale u v).toMatrix_apply_of_gt hij, G.toMatrix_apply_of_gt hij]
    simp only [diagScale, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [(G.diagScale u v).toMatrix_apply_eq hij, G.toMatrix_apply_eq hij]
    simp only [diagScale, Matrix.of_apply]; ring
  · rw [(G.diagScale u v).toMatrix_apply_of_lt hij, G.toMatrix_apply_of_lt hij]
    simp only [diagScale, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `(G.diagScale u v).toMatrix = diagonal u * G.toMatrix * diagonal v` for finite `I`. -/
@[simp, grind =] theorem toMatrix_diagScale {R : Type*} [CommSemiring R] [Fintype I]
    [DecidableEq I] {α β : ℕ} (G : HSSGen R grp α β) (u v : I → R) :
    (G.diagScale u v).toMatrix = diagonal u * G.toMatrix * diagonal v := by
  rw [toMatrix_diagScale_eq_hadamard, hadamard_vecMulVec_eq_diagonal_mul_diagonal]

private lemma subdiagTransAux_fromBlocks {R : Type*} [Semiring R] {α₁ α₂ : ℕ}
    (W₁ : Fin m → Matrix (Fin α₁) (Fin α₁) R) (W₂ : Fin m → Matrix (Fin α₂) (Fin α₂) R) (t d : ℕ) :
    subdiagTransAux
        (fun s ↦ (fromBlocks (W₁ s) 0 0 (W₂ s)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
        t d = (fromBlocks (subdiagTransAux W₁ t d) 0 0 (subdiagTransAux W₂ t d)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := by
  induction d with
  | zero => simp only [subdiagTransAux, fromBlocks_one, submatrix_one_equiv]
  | succ d ih =>
    simp only [subdiagTransAux]; split_ifs with h
    · rw [ih, submatrix_mul_equiv, fromBlocks_multiply]; simp
    · simp only [fromBlocks_one, submatrix_one_equiv]

private lemma supdiagTransAux_fromBlocks {R : Type*} [Semiring R] {β₁ β₂ : ℕ}
    (B₁ : Fin m → Matrix (Fin β₁) (Fin β₁) R) (B₂ : Fin m → Matrix (Fin β₂) (Fin β₂) R) (s d : ℕ) :
    supdiagTransAux
        (fun r ↦ (fromBlocks (B₁ r) 0 0 (B₂ r)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
        s d = (fromBlocks (supdiagTransAux B₁ s d) 0 0 (supdiagTransAux B₂ s d)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := by
  induction d with
  | zero => simp only [supdiagTransAux, fromBlocks_one, submatrix_one_equiv]
  | succ d ih =>
    simp only [supdiagTransAux]; split_ifs with h
    · rw [ih, submatrix_mul_equiv, fromBlocks_multiply]; simp
    · simp only [fromBlocks_one, submatrix_one_equiv]

/-- Direct-sum addition `G₁.add G₂` of block HSS generators of orders `(α₁, β₁)` and `(α₂, β₂)`. -/
def add {R : Type*} [Semiring R] {α₁ β₁ α₂ β₂ : ℕ}
    (G₁ : HSSGen R grp α₁ β₁) (G₂ : HSSGen R grp α₂ β₂) : HSSGen R grp (α₁ + α₂) (β₁ + β₂) where
  diagBlock s := G₁.diagBlock s + G₂.diagBlock s
  subColGen s := (fromCols (G₁.subColGen s) (G₂.subColGen s)).submatrix id finSumFinEquiv.symm
  subTransGen s := (fromBlocks (G₁.subTransGen s) 0 0 (G₂.subTransGen s)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm
  subRowGen s := (fromRows (G₁.subRowGen s) (G₂.subRowGen s)).submatrix finSumFinEquiv.symm id
  supColGen s := (fromCols (G₁.supColGen s) (G₂.supColGen s)).submatrix id finSumFinEquiv.symm
  supTransGen s := (fromBlocks (G₁.supTransGen s) 0 0 (G₂.supTransGen s)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm
  supRowGen s := (fromRows (G₁.supRowGen s) (G₂.supRowGen s)).submatrix finSumFinEquiv.symm id

/-- Definitional expansion of `HSSGen.add`. -/
theorem add_def {R : Type*} [Semiring R] {α₁ β₁ α₂ β₂ : ℕ}
    (G₁ : HSSGen R grp α₁ β₁) (G₂ : HSSGen R grp α₂ β₂) :
    G₁.add G₂ = HSSGen.mk (fun s ↦ G₁.diagBlock s + G₂.diagBlock s)
      (fun s ↦ (fromCols (G₁.subColGen s) (G₂.subColGen s)).submatrix id finSumFinEquiv.symm)
      (fun s ↦ (fromBlocks (G₁.subTransGen s) 0 0 (G₂.subTransGen s)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm)
      (fun s ↦ (fromRows (G₁.subRowGen s) (G₂.subRowGen s)).submatrix finSumFinEquiv.symm id)
      (fun s ↦ (fromCols (G₁.supColGen s) (G₂.supColGen s)).submatrix id finSumFinEquiv.symm)
      (fun s ↦ (fromBlocks (G₁.supTransGen s) 0 0 (G₂.supTransGen s)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm)
      (fun s ↦ (fromRows (G₁.supRowGen s) (G₂.supRowGen s)).submatrix finSumFinEquiv.symm id) := rfl

/-- Over a semiring, `G₁.add G₂` assembles to `G₁.toMatrix + G₂.toMatrix`. -/
@[simp, grind =] theorem toMatrix_add {R : Type*} [Semiring R] {α₁ β₁ α₂ β₂ : ℕ}
    (G₁ : HSSGen R grp α₁ β₁) (G₂ : HSSGen R grp α₂ β₂) :
    (G₁.add G₂).toMatrix = G₁.toMatrix + G₂.toMatrix := by
  ext i j; rw [Matrix.add_apply]
  rcases lt_trichotomy (grp i) (grp j) with hij | hij | hij
  · rw [(G₁.add G₂).toMatrix_apply_of_gt hij, G₁.toMatrix_apply_of_gt hij,
      G₂.toMatrix_apply_of_gt hij]
    have hmul : (G₁.add G₂).supColGen (grp i) *
        supdiagTrans (G₁.add G₂).supTransGen (grp i) (grp j) * (G₁.add G₂).supRowGen (grp j) =
        G₁.supColGen (grp i) * supdiagTrans G₁.supTransGen (grp i) (grp j) * G₁.supRowGen (grp j) +
        G₂.supColGen (grp i) * supdiagTrans G₂.supTransGen (grp i) (grp j) *
          G₂.supRowGen (grp j) := by
      simp only [add, supdiagTrans, supdiagTransAux_fromBlocks, submatrix_mul_equiv,
        fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, zero_add,
        fromCols_mul_fromRows, submatrix_id_id]
    exact congr_fun (congr_fun hmul ⟨i, rfl⟩) ⟨j, rfl⟩
  · rw [(G₁.add G₂).toMatrix_apply_eq hij, G₁.toMatrix_apply_eq hij, G₂.toMatrix_apply_eq hij]; rfl
  · rw [(G₁.add G₂).toMatrix_apply_of_lt hij, G₁.toMatrix_apply_of_lt hij,
      G₂.toMatrix_apply_of_lt hij]
    have hmul : (G₁.add G₂).subColGen (grp i) *
        subdiagTrans (G₁.add G₂).subTransGen (grp j) (grp i) * (G₁.add G₂).subRowGen (grp j) =
        G₁.subColGen (grp i) * subdiagTrans G₁.subTransGen (grp j) (grp i) * G₁.subRowGen (grp j) +
        G₂.subColGen (grp i) * subdiagTrans G₂.subTransGen (grp j) (grp i) *
          G₂.subRowGen (grp j) := by
      simp only [add, subdiagTrans, subdiagTransAux_fromBlocks, submatrix_mul_equiv,
        fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, zero_add,
        fromCols_mul_fromRows, submatrix_id_id]
    exact congr_fun (congr_fun hmul ⟨i, rfl⟩) ⟨j, rfl⟩

/-- Difference `G₁.sub G₂` of block HSS generators over a ring `R`. -/
def sub {R : Type*} [Ring R] {α₁ β₁ α₂ β₂ : ℕ}
    (G₁ : HSSGen R grp α₁ β₁) (G₂ : HSSGen R grp α₂ β₂) : HSSGen R grp (α₁ + α₂) (β₁ + β₂) :=
  G₁.add G₂.neg

/-- Definitional expansion of `HSSGen.sub`. -/
theorem sub_def {R : Type*} [Ring R] {α₁ β₁ α₂ β₂ : ℕ}
    (G₁ : HSSGen R grp α₁ β₁) (G₂ : HSSGen R grp α₂ β₂) : G₁.sub G₂ = G₁.add G₂.neg := rfl

/-- Over a ring, `G₁.sub G₂` assembles to `G₁.toMatrix - G₂.toMatrix`. -/
@[simp, grind =] theorem toMatrix_sub {R : Type*} [Ring R] {α₁ β₁ α₂ β₂ : ℕ}
    (G₁ : HSSGen R grp α₁ β₁) (G₂ : HSSGen R grp α₂ β₂) :
    (G₁.sub G₂).toMatrix = G₁.toMatrix - G₂.toMatrix := by
  rw [sub, toMatrix_add, toMatrix_neg, sub_eq_add_neg]

/-- Reindex off-diagonal rank parameters along `α = α'` and `β = β'`. -/
def congrRank {R : Type*} {α β α' β' : ℕ} (G : HSSGen R grp α β) (hα : α = α') (hβ : β = β') :
    HSSGen R grp α' β' := hα ▸ hβ ▸ G

/-- Definitional expansion of `HSSGen.congrRank`. -/
theorem congrRank_def {R : Type*} {α β α' β' : ℕ} (G : HSSGen R grp α β) (hα : α = α')
    (hβ : β = β') : G.congrRank hα hβ = hα ▸ hβ ▸ G := rfl

/-- Rank reindexing via `HSSGen.congrRank` preserves the assembled matrix. -/
@[simp, grind =] theorem toMatrix_congrRank {R : Type*} [Semiring R] {α β α' β' : ℕ}
    (G : HSSGen R grp α β) (hα : α = α') (hβ : β = β') :
    (G.congrRank hα hβ).toMatrix = G.toMatrix := by subst hα; subst hβ; rfl

/-- Zero-padded promotion of a block `(α, β)`-HSS generator to `α ≤ α'` and `β ≤ β'`. -/
def castRank {R : Type*} [Semiring R] {α β α' β' : ℕ} (G : HSSGen R grp α β) (hα : α ≤ α')
    (hβ : β ≤ β') : HSSGen R grp α' β' :=
  (G.add (zero R grp (α' - α) (β' - β))).congrRank (Nat.add_sub_of_le hα) (Nat.add_sub_of_le hβ)

/-- Definitional expansion of `HSSGen.castRank`. -/
theorem castRank_def {R : Type*} [Semiring R] {α β α' β' : ℕ} (G : HSSGen R grp α β) (hα : α ≤ α')
    (hβ : β ≤ β') : G.castRank hα hβ = (G.add (zero R grp (α' - α) (β' - β))).congrRank
      (Nat.add_sub_of_le hα) (Nat.add_sub_of_le hβ) := rfl

/-- Zero-padded rank promotion via `HSSGen.castRank` preserves the assembled matrix. -/
@[simp, grind =] theorem toMatrix_castRank {R : Type*} [Semiring R] {α β α' β' : ℕ}
    (G : HSSGen R grp α β) (hα : α ≤ α') (hβ : β ≤ β') :
    (G.castRank hα hβ).toMatrix = G.toMatrix := by
  rw [castRank, toMatrix_congrRank, toMatrix_add, toMatrix_zero, add_zero]

/-- Finite `k`-term sum of `(α, β)`-HSS generators into a `(k * α, k * β)`-HSS generator. -/
def finSum {R : Type*} [Semiring R] {α β : ℕ} :
    ∀ {k : ℕ}, (Fin k → HSSGen R grp α β) → HSSGen R grp (k * α) (k * β)
  | 0, _ => (zero R grp 0 0).congrRank (Nat.zero_mul α).symm (Nat.zero_mul β).symm
  | k + 1, G => ((G 0).add (finSum fun r : Fin k ↦ G r.succ)).congrRank (by ring) (by ring)

/-- Base-case expansion of `HSSGen.finSum` at `k = 0`. -/
theorem finSum_zero {R : Type*} [Semiring R] {α β : ℕ} (G : Fin 0 → HSSGen R grp α β) :
    finSum G = (zero R grp 0 0).congrRank (Nat.zero_mul α).symm (Nat.zero_mul β).symm := rfl

/-- Step expansion of `HSSGen.finSum` at `k + 1`. -/
theorem finSum_succ {R : Type*} [Semiring R] {α β k : ℕ} (G : Fin (k + 1) → HSSGen R grp α β) :
    finSum G = ((G 0).add (finSum fun r : Fin k ↦ G r.succ)).congrRank (by ring) (by ring) := rfl

/-- Over a semiring, `HSSGen.finSum G` assembles to `∑ r, (G r).toMatrix`. -/
@[simp, grind =] theorem toMatrix_finSum {R : Type*} [Semiring R] {α β k : ℕ}
    (G : Fin k → HSSGen R grp α β) : (finSum G).toMatrix = ∑ r : Fin k, (G r).toMatrix := by
  induction k with
  | zero => simp [finSum]
  | succ k ih => rw [finSum, toMatrix_congrRank, toMatrix_add, ih, Fin.sum_univ_succ]

/-- Constructive `(k * α, k * β)`-HSS generator for `G.toMatrix ⊙ ∑ r, vecMulVec (u r) (v r)`. -/
def hadamardSumOuter {R : Type*} [CommSemiring R] {α β k : ℕ} (G : HSSGen R grp α β)
    (u v : Fin k → I → R) : HSSGen R grp (k * α) (k * β) :=
  finSum fun r : Fin k ↦ G.diagScale (u r) (v r)

/-- Definitional expansion of `HSSGen.hadamardSumOuter`. -/
theorem hadamardSumOuter_def {R : Type*} [CommSemiring R] {α β k : ℕ} (G : HSSGen R grp α β)
    (u v : Fin k → I → R) :
    G.hadamardSumOuter u v = finSum fun r : Fin k ↦ G.diagScale (u r) (v r) := rfl

/-- `G.hadamardSumOuter u v` assembles to `G.toMatrix ⊙ ∑ r, vecMulVec (u r) (v r)`. -/
@[simp, grind =] theorem toMatrix_hadamardSumOuter {R : Type*} [CommSemiring R] {α β k : ℕ}
    (G : HSSGen R grp α β) (u v : Fin k → I → R) :
    (G.hadamardSumOuter u v).toMatrix = G.toMatrix ⊙ ∑ r : Fin k, vecMulVec (u r) (v r) := by
  rw [hadamardSumOuter, toMatrix_finSum]
  ext i j; simp [hadamard_apply, Matrix.sum_apply, toMatrix_diagScale_eq_hadamard, Finset.mul_sum]

end Closure
end HSSGen

/-! ### 4. Concrete Rational Non-Vacuity and Sharpness Witnesses (`Fin 4` over `ℚ`) -/

section Fin4Witnesses

/-- Canonical two-block partition `{0, 1} ⊔ {2, 3}` of `Fin 4`. -/
def hssFin4Grp (i : Fin 4) : Fin 2 := if i.val < 2 then 0 else 1

/-- Definitional expansion of `Matrix.hssFin4Grp`. -/
theorem hssFin4Grp_def : hssFin4Grp = fun i : Fin 4 ↦ if i.val < 2 then 0 else 1 := rfl

@[simp, grind =] theorem hssFin4Grp_apply (i : Fin 4) : hssFin4Grp i = if i.val < 2 then 0 else 1 :=
  rfl

/-- Explicit `(1, 1)`-HSS generator on `Fin 4` over `ℚ` with diagonal `3 • I_2` and ones off. -/
def hssFin4WitnessGen : HSSGen ℚ hssFin4Grp 1 1 where
  diagBlock _ := Matrix.of fun i j ↦ if i = j then 3 else 0
  subColGen _ := Matrix.of fun _ _ ↦ 1; subTransGen _ := 1; subRowGen _ := Matrix.of fun _ _ ↦ 1
  supColGen _ := Matrix.of fun _ _ ↦ 1; supTransGen _ := 1; supRowGen _ := Matrix.of fun _ _ ↦ 1

/-- Definitional expansion of `Matrix.hssFin4WitnessGen`. -/
theorem hssFin4WitnessGen_def :
    hssFin4WitnessGen = HSSGen.mk (fun _ ↦ Matrix.of fun i j ↦ if i = j then 3 else 0)
      (fun _ ↦ Matrix.of fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ Matrix.of fun _ _ ↦ 1)
      (fun _ ↦ Matrix.of fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ Matrix.of fun _ _ ↦ 1) := rfl

/-- Explicit rational inverse matrix of `hssFin4WitnessGen.toMatrix`. -/
def hssFin4WitnessInv : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of fun i j ↦
  if i = j then (7 : ℚ) / 15 else if hssFin4Grp i = hssFin4Grp j then (2 : ℚ) / 15 else -(1 / 5)

/-- Definitional expansion of `Matrix.hssFin4WitnessInv`. -/
theorem hssFin4WitnessInv_def : hssFin4WitnessInv = Matrix.of fun i j ↦
    if i = j then (7 : ℚ) / 15 else if hssFin4Grp i = hssFin4Grp j then (2 : ℚ) / 15
    else -(1 / 5) := rfl

@[simp, grind =] theorem hssFin4WitnessInv_apply (i j : Fin 4) : hssFin4WitnessInv i j =
    if i = j then (7 : ℚ) / 15 else if hssFin4Grp i = hssFin4Grp j then (2 : ℚ) / 15
    else -(1 / 5) := rfl

private lemma toMatrix_hssFin4WitnessGen_apply (i j : Fin 4) : hssFin4WitnessGen.toMatrix i j =
    if i = j then 3 else if hssFin4Grp i = hssFin4Grp j then 0 else 1 := by
  by_cases hij : i = j
  · subst hij; simp [-hssFin4Grp_apply, HSSGen.toMatrix_apply_eq, hssFin4WitnessGen]
  · by_cases hgrp : hssFin4Grp i = hssFin4Grp j
    · rw [hssFin4WitnessGen.toMatrix_apply_eq hgrp]
      simp [-hssFin4Grp_apply, hij, hgrp, hssFin4WitnessGen, Subtype.ext_iff]
    · rcases lt_or_gt_of_ne hgrp with hlt | hgt
      · rw [hssFin4WitnessGen.toMatrix_apply_of_gt hlt,
          supdiagTrans_of_le _ (by have := (hssFin4Grp j).isLt; omega)]
        simp [-hssFin4Grp_apply, hij, hgrp, hssFin4WitnessGen, Matrix.mul_apply]
      · rw [hssFin4WitnessGen.toMatrix_apply_of_lt hgt,
          subdiagTrans_of_le _ (by have := (hssFin4Grp i).isLt; omega)]
        simp [-hssFin4Grp_apply, hij, hgrp, hssFin4WitnessGen, Matrix.mul_apply]

private lemma toMatrix_hssFin4WitnessGen_mul_inv :
    hssFin4WitnessGen.toMatrix * hssFin4WitnessInv = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [toMatrix_hssFin4WitnessGen_apply] <;> norm_num

private lemma inv_mul_toMatrix_hssFin4WitnessGen :
    hssFin4WitnessInv * hssFin4WitnessGen.toMatrix = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [toMatrix_hssFin4WitnessGen_apply] <;> norm_num

/-- `hssFin4WitnessGen.toMatrix` is invertible in `Matrix (Fin 4) (Fin 4) ℚ`. -/
theorem isUnit_toMatrix_hssFin4WitnessGen : IsUnit hssFin4WitnessGen.toMatrix :=
  ⟨⟨hssFin4WitnessGen.toMatrix, hssFin4WitnessInv,
    toMatrix_hssFin4WitnessGen_mul_inv, inv_mul_toMatrix_hssFin4WitnessGen⟩, rfl⟩

/-- The nonsingular inverse of `hssFin4WitnessGen.toMatrix` equals `hssFin4WitnessInv`. -/
theorem toMatrix_hssFin4WitnessGen_inv : hssFin4WitnessGen.toMatrix⁻¹ = hssFin4WitnessInv :=
  Matrix.inv_eq_right_inv toMatrix_hssFin4WitnessGen_mul_inv

/-- `hssFin4WitnessGen.toMatrix` has full ambient rank `4`. -/
theorem rank_toMatrix_hssFin4WitnessGen : hssFin4WitnessGen.toMatrix.rank = 4 := by
  simpa using rank_of_isUnit hssFin4WitnessGen.toMatrix isUnit_toMatrix_hssFin4WitnessGen

private lemma one_le_rank_of_entry_ne_zero {K m n : Type*} [Field K] [Finite m] [Fintype n]
    {M : Matrix m n K} {i : m} {j : n} (hij : M i j ≠ 0) : 1 ≤ M.rank := by
  rw [le_rank_iff_exists_det_submatrix_ne_zero]
  refine ⟨⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩,
    ⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩, ?_⟩
  simp only [det_unique, submatrix_apply]; exact hij

/-- The cut-`0` subdiagonal block of `hssFin4WitnessGen.toMatrix` has exact rank `1`. -/
theorem rank_cut_subdiag_hssFin4WitnessGen :
    (hssFin4WitnessGen.toMatrix.submatrix (Subtype.val : {i // (0 : Fin 2) < hssFin4Grp i} → Fin 4)
      (Subtype.val : {j // hssFin4Grp j ≤ (0 : Fin 2)} → Fin 4)).rank = 1 :=
  le_antisymm (hssFin4WitnessGen.isHSSBlockRankLe_toMatrix 0).1 <|
    one_le_rank_of_entry_ne_zero (i := ⟨2, by decide⟩) (j := ⟨0, by decide⟩)
      (by simp [toMatrix_hssFin4WitnessGen_apply])

/-- The cut-`0` superdiagonal block of `hssFin4WitnessGen.toMatrix` has exact rank `1`. -/
theorem rank_cut_supdiag_hssFin4WitnessGen :
    (hssFin4WitnessGen.toMatrix.submatrix (Subtype.val : {i // hssFin4Grp i ≤ (0 : Fin 2)} → Fin 4)
      (Subtype.val : {j // (0 : Fin 2) < hssFin4Grp j} → Fin 4)).rank = 1 :=
  le_antisymm (hssFin4WitnessGen.isHSSBlockRankLe_toMatrix 0).2 <|
    one_le_rank_of_entry_ne_zero (i := ⟨0, by decide⟩) (j := ⟨2, by decide⟩)
      (by simp [toMatrix_hssFin4WitnessGen_apply])

/-- The cut-`0` subdiagonal block of `hssFin4WitnessGen.toMatrix⁻¹` has exact rank `1`. -/
theorem rank_inv_cut_subdiag_hssFin4WitnessGen :
    ((hssFin4WitnessGen.toMatrix⁻¹).submatrix (Subtype.val : {i // (0 : Fin 2) < hssFin4Grp i} → _)
      (Subtype.val : {j // hssFin4Grp j ≤ (0 : Fin 2)} → _)).rank = 1 :=
  (rank_cut_submatrix_inv_subdiag hssFin4Grp isUnit_toMatrix_hssFin4WitnessGen 0).trans
    rank_cut_subdiag_hssFin4WitnessGen

/-- The cut-`0` superdiagonal block of `hssFin4WitnessGen.toMatrix⁻¹` has exact rank `1`. -/
theorem rank_inv_cut_supdiag_hssFin4WitnessGen :
    ((hssFin4WitnessGen.toMatrix⁻¹).submatrix (Subtype.val : {i // hssFin4Grp i ≤ (0 : Fin 2)} → _)
      (Subtype.val : {j // (0 : Fin 2) < hssFin4Grp j} → _)).rank = 1 :=
  (rank_cut_submatrix_inv_supdiag hssFin4Grp isUnit_toMatrix_hssFin4WitnessGen 0).trans
    rank_cut_supdiag_hssFin4WitnessGen

/-- Joint non-vacuity witness on `Fin 4` over `ℚ`. -/
theorem exists_hssFin4_invertible_witness :
    ∃ G : HSSGen ℚ hssFin4Grp 1 1, IsUnit G.toMatrix ∧ G.toMatrix⁻¹ = hssFin4WitnessInv ∧
      G.toMatrix.rank = 4 ∧
      (G.toMatrix.submatrix (Subtype.val : {i // (0 : Fin 2) < hssFin4Grp i} → Fin 4)
        (Subtype.val : {j // hssFin4Grp j ≤ (0 : Fin 2)} → Fin 4)).rank = 1 ∧
      (G.toMatrix.submatrix (Subtype.val : {i // hssFin4Grp i ≤ (0 : Fin 2)} → Fin 4)
        (Subtype.val : {j // (0 : Fin 2) < hssFin4Grp j} → Fin 4)).rank = 1 ∧
      (∀ x : Fin 4 → ℚ, G.fastMulVec x = G.toMatrix *ᵥ x) ∧
      ((G.toMatrix⁻¹).submatrix (Subtype.val : {i // (0 : Fin 2) < hssFin4Grp i} → Fin 4)
        (Subtype.val : {j // hssFin4Grp j ≤ (0 : Fin 2)} → Fin 4)).rank = 1 ∧
      ((G.toMatrix⁻¹).submatrix (Subtype.val : {i // hssFin4Grp i ≤ (0 : Fin 2)} → Fin 4)
        (Subtype.val : {j // (0 : Fin 2) < hssFin4Grp j} → Fin 4)).rank = 1 ∧
      (∃ G_inv : HSSGen ℚ hssFin4Grp 1 1, G_inv.toMatrix = G.toMatrix⁻¹) :=
  ⟨hssFin4WitnessGen, isUnit_toMatrix_hssFin4WitnessGen, toMatrix_hssFin4WitnessGen_inv,
    rank_toMatrix_hssFin4WitnessGen, rank_cut_subdiag_hssFin4WitnessGen,
    rank_cut_supdiag_hssFin4WitnessGen, hssFin4WitnessGen.fastMulVec_eq_mulVec,
    rank_inv_cut_subdiag_hssFin4WitnessGen, rank_inv_cut_supdiag_hssFin4WitnessGen,
    hssFin4WitnessGen.exists_inv isUnit_toMatrix_hssFin4WitnessGen⟩

/-- Explicit `4 × 4` lower-block-unitriangular matrix over `ℚ` whose `(2, 1)` block is `I_2`. -/
def hssFin4Counterexample : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i.val = j.val + 2 then 1 else 0

/-- Definitional expansion of `Matrix.hssFin4Counterexample`. -/
theorem hssFin4Counterexample_def : hssFin4Counterexample =
    Matrix.of fun i j ↦ if i = j then 1 else if i.val = j.val + 2 then 1 else 0 := rfl

@[simp, grind =] theorem hssFin4Counterexample_apply (i j : Fin 4) :
    hssFin4Counterexample i j = if i = j then 1 else if i.val = j.val + 2 then 1 else 0 := rfl

/-- `hssFin4Counterexample` is invertible in `Matrix (Fin 4) (Fin 4) ℚ`. -/
theorem isUnit_hssFin4Counterexample : IsUnit hssFin4Counterexample := by
  let Minv : Matrix (Fin 4) (Fin 4) ℚ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i.val = j.val + 2 then -1 else 0
  refine ⟨⟨hssFin4Counterexample, Minv, ?_, ?_⟩, rfl⟩ <;>
    (ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> simp [Minv])

/-- `hssFin4Counterexample` has full ambient rank `4`. -/
theorem rank_hssFin4Counterexample : hssFin4Counterexample.rank = 4 := by
  simpa using rank_of_isUnit hssFin4Counterexample isUnit_hssFin4Counterexample

/-- The cut-`0` subdiagonal block of `hssFin4Counterexample` has rank `2`. -/
theorem rank_cut_subdiag_hssFin4Counterexample :
    (hssFin4Counterexample.submatrix (Subtype.val : {i // (0 : Fin 2) < hssFin4Grp i} → Fin 4)
      (Subtype.val : {j // hssFin4Grp j ≤ (0 : Fin 2)} → Fin 4)).rank = 2 := by
  let erow : Fin 2 ≃ {i : Fin 4 // (0 : Fin 2) < hssFin4Grp i} :=
    ⟨fun k ↦ if k = 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩, fun i ↦ if i.1 = 2 then 0 else 1,
      fun k ↦ by fin_cases k <;> decide, fun ⟨i, hi⟩ ↦ by fin_cases i <;> revert hi <;> decide⟩
  let ecol : Fin 2 ≃ {j : Fin 4 // hssFin4Grp j ≤ (0 : Fin 2)} :=
    ⟨fun k ↦ if k = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩, fun j ↦ if j.1 = 0 then 0 else 1,
      fun k ↦ by fin_cases k <;> decide, fun ⟨j, hj⟩ ↦ by fin_cases j <;> revert hj <;> decide⟩
  have hid : (hssFin4Counterexample.submatrix (Subtype.val : {i // (0 : Fin 2) < hssFin4Grp i} → _)
      (Subtype.val : {j // hssFin4Grp j ≤ (0 : Fin 2)} → _)).reindex erow.symm ecol.symm =
      (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [-hssFin4Grp_apply, erow, ecol]
  rw [← rank_reindex erow.symm ecol.symm, hid, rank_one, Fintype.card_fin]

/-- `hssFin4Counterexample` violates `IsHSSBlockRankLe hssFin4Grp 1 1`. -/
theorem not_isHSSBlockRankLe_hssFin4Counterexample :
    ¬ IsHSSBlockRankLe hssFin4Grp 1 1 hssFin4Counterexample := fun h ↦ by
  have h0 := (h 0).1; rw [rank_cut_subdiag_hssFin4Counterexample] at h0; omega

/-- **Sharpness**: `hssFin4Counterexample` admits no `(1, 1)`-HSS generator over `ℚ`. -/
theorem not_exists_hssGen_hssFin4Counterexample :
    ¬ ∃ G : HSSGen ℚ hssFin4Grp 1 1, G.toMatrix = hssFin4Counterexample :=
  mt (isHSSBlockRankLe_iff_exists_hssGen _ _ _ _).mpr not_isHSSBlockRankLe_hssFin4Counterexample
end Fin4Witnesses
end Matrix
