module

public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Matrix.MetricEquivalence

/-!
# Strict Block Schur Complements, LMI Equivalences, and Weighted Matrix Young Bounds

For finite matrices over ordered star-rings/fields (`ℝ`, `ℂ` under `ComplexOrder`, and general
ordered fields `[Field K] [PartialOrder K] [StarRing K] [AddLeftMono K]`), this module develops:

1. **Strict `2 × 2` positive-definite block Schur complement equivalences**:
   `fromBlocks A B Bᴴ D` is positive definite if and only if the Schur complement is positive
   definite (given `A.PosDef` or `D.PosDef`), in `[Invertible _]`, field, and real transpose
   forms, along with field-level `.PosSemidef` versions without `[Invertible _]`.
2. **Negative-definite and negative-semidefinite LMI equivalences**:
   exact block equivalences for `-(fromBlocks A B Bᴴ (-D))`, `-(fromBlocks (-A) B Bᴴ D)`,
   `-(fromBlocks (-Q) B Bᴴ (-D))`, `W⁻¹` and `c • 1` block-diagonal substitutions, and Loewner
   `≤ 0` forms under `MatrixOrder`.
3. **Negative-definite perturbation slack**:
   for any real matrix `M` with `(-M).PosDef`, existence of `ε > 0` with `(-(M + ε • 1)).PosDef`
   (explicitly `ε = minEig (-M) / 2` on nonempty `n` and `ε = 1` on empty `n`), plus the Loewner
   slack bound `posDef_neg_add_smul_one_of_smul_one_le`.
4. **Weighted matrix Young's inequality**:
   for `V : Matrix m m ℝ` with `V.PosDef`, completing the square on `V⁻¹` yields
   `2 * (ξ ⬝ᵥ (Γᵀ *ᵥ ftilde)) ≤ (Γ *ᵥ ξ) ⬝ᵥ (V⁻¹ *ᵥ (Γ *ᵥ ξ)) + ftilde ⬝ᵥ (V *ᵥ ftilde)`
   and its absolute-value strengthening.
5. **Non-vacuity and sharpness witnesses**:
   concrete `Fin 1 ⊕ Fin 1` and `Fin 2` witnesses for strict block Schur positivity, LMI
   negativity, slack, and Young bounds, together with semidefinite sharpness counterexamples.

## Main declarations

- `Matrix.posDef_fromBlocks_iff_of_invertible₁₁`, `Matrix.posDef_fromBlocks_iff_of_invertible₂₂`,
  `Matrix.posDef_fromBlocks_iff_of_posDef₁₁`, `Matrix.posDef_fromBlocks_iff_of_posDef₂₂`,
  `Matrix.posSemidef_fromBlocks_iff_of_posDef₁₁`, `Matrix.posSemidef_fromBlocks_iff_of_posDef₂₂`,
  `Matrix.posDef_fromBlocks_transpose_iff_of_posDef₁₁`,
  `Matrix.posDef_fromBlocks_transpose_iff_of_posDef₂₂`.
- `Matrix.posDef_neg_fromBlocks_iff_of_posDef₁₁`, `Matrix.posDef_neg_fromBlocks_iff_of_posDef₂₂`,
  `Matrix.posSemidef_neg_fromBlocks_iff_of_posDef₁₁`,
  `Matrix.posSemidef_neg_fromBlocks_iff_of_posDef₂₂`,
  `Matrix.posDef_neg_fromBlocks_neg_iff_of_posDef₁₁`,
  `Matrix.posDef_neg_fromBlocks_neg_iff_of_posDef₂₂`,
  `Matrix.posSemidef_neg_fromBlocks_neg_iff_of_posDef₁₁`,
  `Matrix.posSemidef_neg_fromBlocks_neg_iff_of_posDef₂₂`,
  `Matrix.posDef_neg_fromBlocks_inv_iff_of_posDef₂₂`,
  `Matrix.posSemidef_neg_fromBlocks_inv_iff_of_posDef₂₂`,
  `Matrix.posDef_neg_fromBlocks_neg_inv_iff_of_posDef₂₂`,
  `Matrix.posDef_neg_fromBlocks_smul_one_iff₂₂`,
  `Matrix.posSemidef_neg_fromBlocks_smul_one_iff₂₂`,
  `Matrix.posDef_neg_fromBlocks_neg_smul_one_iff₂₂`,
  `Matrix.fromBlocks_conjTranspose_le_zero_iff_of_posDef₁₁`,
  `Matrix.fromBlocks_conjTranspose_le_zero_iff_of_posDef₂₂`,
  `Matrix.posDef_neg_fromBlocks_transpose_iff_of_posDef₁₁`,
  `Matrix.posDef_neg_fromBlocks_transpose_iff_of_posDef₂₂`,
  `Matrix.posSemidef_neg_fromBlocks_transpose_iff_of_posDef₁₁`,
  `Matrix.posSemidef_neg_fromBlocks_transpose_iff_of_posDef₂₂`,
  `Matrix.posDef_neg_fromBlocks_neg_transpose_iff_of_posDef₂₂`,
  `Matrix.posDef_neg_fromBlocks_inv_transpose_iff_of_posDef₂₂`,
  `Matrix.posDef_neg_fromBlocks_neg_inv_transpose_iff_of_posDef₂₂`,
  `Matrix.posDef_neg_fromBlocks_smul_one_transpose_iff₂₂`,
  `Matrix.posDef_neg_fromBlocks_neg_smul_one_transpose_iff₂₂`.
- `Matrix.posDef_neg_add_smul_one_of_smul_one_le`, `Matrix.exists_pos_posDef_neg_add_smul_one`.
- `Matrix.PosDef.two_mul_dotProduct_le`, `Matrix.PosDef.two_mul_abs_dotProduct_le`,
  `Matrix.PosDef.two_mul_dotProduct_mulVec_le`, `Matrix.PosDef.two_mul_abs_dotProduct_mulVec_le`.
- `Matrix.blockSchur_posDef_witness`, `Matrix.blockSchur_semidef_not_posDef_counterexample`.
-/

public section

namespace Matrix

/-! ### Strict 2×2 Positive-Definite Block Schur Complement Equivalences -/

section InvertibleBlockSchur

variable {m n R : Type*} [CommRing R] [PartialOrder R] [StarRing R] [AddLeftMono R]

/-- **Strict `(1,1)` block Schur complement characterization** with explicit `[Invertible A]`:
when `A.PosDef`, `fromBlocks A B Bᴴ D` is positive definite if and only if
`D - Bᴴ * A⁻¹ * B` is positive definite. -/
theorem posDef_fromBlocks_iff_of_invertible₁₁ [Fintype m] [DecidableEq m] [Finite n]
    {A : Matrix m m R} (B : Matrix m n R) (D : Matrix n n R) (hA : A.PosDef) [Invertible A] :
    (fromBlocks A B Bᴴ D).PosDef ↔ (D - Bᴴ * A⁻¹ * B).PosDef := by
  cases nonempty_fintype n
  rw [posDef_iff_dotProduct_mulVec, posDef_iff_dotProduct_mulVec,
    IsHermitian.fromBlocks₁₁ B D hA.isHermitian]
  refine and_congr_right fun _ ↦ ⟨fun h y hy ↦ ?_, fun h w hw ↦ ?_⟩
  · have hne : -((A⁻¹ * B) *ᵥ y) ⊕ᵥ y ≠ 0 := fun h0 ↦
      hy (funext fun j ↦ by simpa using congrFun h0 (Sum.inr j))
    have hpos := h hne
    rwa [dotProduct_mulVec, schur_complement_eq₁₁ B D _ _ hA.isHermitian, neg_add_cancel,
      dotProduct_zero, zero_add, ← dotProduct_mulVec] at hpos
  · rw [dotProduct_mulVec, ← Sum.elim_comp_inl_inr w,
      schur_complement_eq₁₁ B D (w ∘ Sum.inl) (w ∘ Sum.inr) hA.isHermitian]
    by_cases hy : w ∘ Sum.inr = 0
    · have hx : w ∘ Sum.inl ≠ 0 := by
        intro hx0
        apply hw
        ext (i | j)
        · exact congrFun hx0 i
        · exact congrFun hy j
      have hterm : w ∘ Sum.inl + (A⁻¹ * B) *ᵥ (w ∘ Sum.inr) = w ∘ Sum.inl := by
        rw [hy, mulVec_zero, add_zero]
      rw [hterm, hy, star_zero, zero_vecMul, zero_dotProduct, add_zero, ← dotProduct_mulVec]
      exact hA.dotProduct_mulVec_pos hx
    · have h1 : 0 ≤ star (w ∘ Sum.inl + (A⁻¹ * B) *ᵥ (w ∘ Sum.inr)) ᵥ* A ⬝ᵥ
          (w ∘ Sum.inl + (A⁻¹ * B) *ᵥ (w ∘ Sum.inr)) := by
        rw [← dotProduct_mulVec]
        exact hA.posSemidef.dotProduct_mulVec_nonneg _
      have h2 : 0 < star (w ∘ Sum.inr) ᵥ* (D - Bᴴ * A⁻¹ * B) ⬝ᵥ (w ∘ Sum.inr) := by
        rw [← dotProduct_mulVec]
        exact h hy
      rw [add_comm]
      exact add_pos_of_pos_of_nonneg h2 h1

/-- **Strict `(2,2)` block Schur complement characterization** with explicit `[Invertible D]`:
when `D.PosDef`, `fromBlocks A B Bᴴ D` is positive definite if and only if
`A - B * D⁻¹ * Bᴴ` is positive definite. -/
theorem posDef_fromBlocks_iff_of_invertible₂₂ [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix m n R) {D : Matrix n n R} (hD : D.PosDef) [Invertible D] :
    (fromBlocks A B Bᴴ D).PosDef ↔ (A - B * D⁻¹ * Bᴴ).PosDef := by
  have hswap :
      (fromBlocks A B Bᴴ D).PosDef ↔
        ((fromBlocks A B Bᴴ D).submatrix (Equiv.sumComm n m) (Equiv.sumComm n m)).PosDef :=
    ⟨fun h ↦ h.submatrix (Equiv.sumComm n m).injective, fun h ↦ by
      simpa only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] using
        h.submatrix (Equiv.sumComm n m).symm.injective⟩
  have hsub :
      (fromBlocks A B Bᴴ D).submatrix (Equiv.sumComm n m) (Equiv.sumComm n m) =
        fromBlocks D Bᴴ (Bᴴ)ᴴ A := by
    ext (i | i) (j | j) <;> simp
  rw [hswap, hsub, posDef_fromBlocks_iff_of_invertible₁₁ Bᴴ A hD, conjTranspose_conjTranspose]

end InvertibleBlockSchur

/-! ### Field Block Schur Complements and LMI Equivalences -/

section FieldBlockSchur

section NegBlockAlg

variable {m n K : Type*} [CommRing K] [StarRing K]

private lemma neg_fromBlocks_neg_eq₁₁ {A : Matrix m m K} (B : Matrix m n K) (D : Matrix n n K) :
    -(fromBlocks (-A) B Bᴴ D) = fromBlocks A (-B) (-B)ᴴ (-D) := by
  rw [fromBlocks_neg, neg_neg, conjTranspose_neg]

private lemma neg_add_eq_sub_neg₁₁ [Fintype m] (B : Matrix m n K) (A : Matrix m m K)
    (D : Matrix n n K) : -(D + Bᴴ * A * B) = -D - (-B)ᴴ * A * (-B) := by
  simp only [conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, sub_eq_add_neg, neg_add]

private lemma neg_fromBlocks_neg_eq₂₂ (A : Matrix m m K) (B : Matrix m n K) {D : Matrix n n K} :
    -(fromBlocks A B Bᴴ (-D)) = fromBlocks (-A) (-B) (-B)ᴴ D := by
  rw [fromBlocks_neg, neg_neg, conjTranspose_neg]

private lemma neg_add_eq_sub_neg₂₂ [Fintype n] (A : Matrix m m K) (B : Matrix m n K)
    (D : Matrix n n K) : -(A + B * D * Bᴴ) = -A - (-B) * D * (-B)ᴴ := by
  simp only [conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, sub_eq_add_neg, neg_add]

end NegBlockAlg

section FieldPosDefSchur

variable {m n K : Type*} [Field K] [PartialOrder K] [StarRing K] [AddLeftMono K]

/-- **Strict `(1,1)` block Schur complement characterization** over a field without an explicit
`[Invertible A]` instance: for `A.PosDef`, `(fromBlocks A B Bᴴ D).PosDef` holds if and only if
`(D - Bᴴ * A⁻¹ * B).PosDef`. -/
private theorem posDef_fromBlocks_iff_of_posDef₁₁ [Fintype m] [DecidableEq m] [Finite n]
    {A : Matrix m m K} (hA : A.PosDef) (B : Matrix m n K) (D : Matrix n n K) :
    (fromBlocks A B Bᴴ D).PosDef ↔ (D - Bᴴ * A⁻¹ * B).PosDef := by
  let _ : Invertible A := hA.isUnit.invertible
  exact posDef_fromBlocks_iff_of_invertible₁₁ B D hA

/-- **Strict `(2,2)` block Schur complement characterization** over a field without an explicit
`[Invertible D]` instance: for `D.PosDef`, `(fromBlocks A B Bᴴ D).PosDef` holds if and only if
`(A - B * D⁻¹ * Bᴴ).PosDef`. -/
private theorem posDef_fromBlocks_iff_of_posDef₂₂ [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m m K) (B : Matrix m n K) {D : Matrix n n K} (hD : D.PosDef) :
    (fromBlocks A B Bᴴ D).PosDef ↔ (A - B * D⁻¹ * Bᴴ).PosDef := by
  let _ : Invertible D := hD.isUnit.invertible
  exact posDef_fromBlocks_iff_of_invertible₂₂ A B hD

/-- **Negative-definite LMI Schur equivalence (`(1,1)` pivot)**: for `A.PosDef`,
`(-(fromBlocks (-A) B Bᴴ D)).PosDef` if and only if `(-(D + Bᴴ * A⁻¹ * B)).PosDef`. -/
theorem posDef_neg_fromBlocks_iff_of_posDef₁₁ [Fintype m] [DecidableEq m] [Finite n]
    {A : Matrix m m K} (hA : A.PosDef) (B : Matrix m n K) (D : Matrix n n K) :
    (-(fromBlocks (-A) B Bᴴ D)).PosDef ↔ (-(D + Bᴴ * A⁻¹ * B)).PosDef := by
  rw [neg_fromBlocks_neg_eq₁₁, neg_add_eq_sub_neg₁₁]
  exact posDef_fromBlocks_iff_of_posDef₁₁ hA (-B) (-D)

/-- **Negative-definite LMI Schur equivalence (`(2,2)` pivot)**: for `D.PosDef`,
`(-(fromBlocks A B Bᴴ (-D))).PosDef` if and only if `(-(A + B * D⁻¹ * Bᴴ)).PosDef`. -/
theorem posDef_neg_fromBlocks_iff_of_posDef₂₂ [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m m K) (B : Matrix m n K) {D : Matrix n n K} (hD : D.PosDef) :
    (-(fromBlocks A B Bᴴ (-D))).PosDef ↔ (-(A + B * D⁻¹ * Bᴴ)).PosDef := by
  rw [neg_fromBlocks_neg_eq₂₂, neg_add_eq_sub_neg₂₂]
  exact posDef_fromBlocks_iff_of_posDef₂₂ (-A) (-B) hD

/-- **Negative-definite LMI equivalence with `-Q` (`(1,1)` pivot)**: for `A.PosDef`,
`(-(fromBlocks (-A) B Bᴴ (-Q))).PosDef` if and only if `(Q - Bᴴ * A⁻¹ * B).PosDef`. -/
theorem posDef_neg_fromBlocks_neg_iff_of_posDef₁₁ [Fintype m] [DecidableEq m] [Finite n]
    {A : Matrix m m K} (hA : A.PosDef) (B : Matrix m n K) (Q : Matrix n n K) :
    (-(fromBlocks (-A) B Bᴴ (-Q))).PosDef ↔ (Q - Bᴴ * A⁻¹ * B).PosDef := by
  rw [posDef_neg_fromBlocks_iff_of_posDef₁₁ hA B (-Q), neg_add_rev, neg_neg, add_comm,
    ← sub_eq_add_neg]

/-- **Negative-definite LMI equivalence with `-Q` (`(2,2)` pivot)**: for `D.PosDef`,
`(-(fromBlocks (-Q) B Bᴴ (-D))).PosDef` if and only if `(Q - B * D⁻¹ * Bᴴ).PosDef`. -/
theorem posDef_neg_fromBlocks_neg_iff_of_posDef₂₂ [Finite m] [Fintype n] [DecidableEq n]
    (Q : Matrix m m K) (B : Matrix m n K) {D : Matrix n n K} (hD : D.PosDef) :
    (-(fromBlocks (-Q) B Bᴴ (-D))).PosDef ↔ (Q - B * D⁻¹ * Bᴴ).PosDef := by
  rw [posDef_neg_fromBlocks_iff_of_posDef₂₂ (-Q) B hD, neg_add_rev, neg_neg, add_comm,
    ← sub_eq_add_neg]

/-- **Negative-definite LMI equivalence with inverse bottom-right block `-W⁻¹`**: for `W.PosDef`,
`(-(fromBlocks A B Bᴴ (-W⁻¹))).PosDef` if and only if `(-(A + B * W * Bᴴ)).PosDef`. -/
theorem posDef_neg_fromBlocks_inv_iff_of_posDef₂₂ [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m m K) (B : Matrix m n K) {W : Matrix n n K} (hW : W.PosDef) :
    (-(fromBlocks A B Bᴴ (-W⁻¹))).PosDef ↔ (-(A + B * W * Bᴴ)).PosDef := by
  let _ : Invertible W := hW.isUnit.invertible
  rw [posDef_neg_fromBlocks_iff_of_posDef₂₂ A B hW.inv, inv_inv_of_invertible]

/-- **Negative-definite LMI equivalence with `-Q` and `-W⁻¹`**: for `W.PosDef`,
`(-(fromBlocks (-Q) B Bᴴ (-W⁻¹))).PosDef` if and only if `(Q - B * W * Bᴴ).PosDef`. -/
theorem posDef_neg_fromBlocks_neg_inv_iff_of_posDef₂₂ [Finite m] [Fintype n] [DecidableEq n]
    (Q : Matrix m m K) (B : Matrix m n K) {W : Matrix n n K} (hW : W.PosDef) :
    (-(fromBlocks (-Q) B Bᴴ (-W⁻¹))).PosDef ↔ (Q - B * W * Bᴴ).PosDef := by
  let _ : Invertible W := hW.isUnit.invertible
  rw [posDef_neg_fromBlocks_neg_iff_of_posDef₂₂ Q B hW.inv, inv_inv_of_invertible]

end FieldPosDefSchur

section FieldPosSemidefSchur

variable {m n K : Type*} [Field K] [PartialOrder K] [StarRing K] [StarOrderedRing K]

/-- **Positive-semidefinite `(1,1)` block Schur complement characterization** over a star-ordered
field without an explicit `[Invertible A]` instance. -/
@[nolint unusedArguments]
theorem posSemidef_fromBlocks_iff_of_posDef₁₁ [Fintype m] [DecidableEq m]
    [Finite n] {A : Matrix m m K} (hA : A.PosDef) (B : Matrix m n K) (D : Matrix n n K) :
    (fromBlocks A B Bᴴ D).PosSemidef ↔ (D - Bᴴ * A⁻¹ * B).PosSemidef := by
  let _ : Invertible A := hA.isUnit.invertible
  exact hA.fromBlocks₁₁ B D

/-- **Positive-semidefinite `(2,2)` block Schur complement characterization** over a star-ordered
field without an explicit `[Invertible D]` instance. -/
@[nolint unusedArguments]
theorem posSemidef_fromBlocks_iff_of_posDef₂₂ [Finite m] [Fintype n]
    [DecidableEq n] (A : Matrix m m K) (B : Matrix m n K) {D : Matrix n n K} (hD : D.PosDef) :
    (fromBlocks A B Bᴴ D).PosSemidef ↔ (A - B * D⁻¹ * Bᴴ).PosSemidef := by
  let _ : Invertible D := hD.isUnit.invertible
  exact hD.fromBlocks₂₂ A B

/-- **Negative-semidefinite LMI Schur equivalence (`(1,1)` pivot)**: for `A.PosDef`,
`(-(fromBlocks (-A) B Bᴴ D)).PosSemidef` if and only if `(-(D + Bᴴ * A⁻¹ * B)).PosSemidef`. -/
theorem posSemidef_neg_fromBlocks_iff_of_posDef₁₁ [Fintype m] [DecidableEq m]
    [Finite n] {A : Matrix m m K} (hA : A.PosDef) (B : Matrix m n K) (D : Matrix n n K) :
    (-(fromBlocks (-A) B Bᴴ D)).PosSemidef ↔ (-(D + Bᴴ * A⁻¹ * B)).PosSemidef := by
  rw [neg_fromBlocks_neg_eq₁₁, neg_add_eq_sub_neg₁₁]
  exact posSemidef_fromBlocks_iff_of_posDef₁₁ hA (-B) (-D)

/-- **Negative-semidefinite LMI Schur equivalence (`(2,2)` pivot)**: for `D.PosDef`,
`(-(fromBlocks A B Bᴴ (-D))).PosSemidef` if and only if `(-(A + B * D⁻¹ * Bᴴ)).PosSemidef`. -/
theorem posSemidef_neg_fromBlocks_iff_of_posDef₂₂ [Finite m] [Fintype n]
    [DecidableEq n] (A : Matrix m m K) (B : Matrix m n K) {D : Matrix n n K} (hD : D.PosDef) :
    (-(fromBlocks A B Bᴴ (-D))).PosSemidef ↔ (-(A + B * D⁻¹ * Bᴴ)).PosSemidef := by
  rw [neg_fromBlocks_neg_eq₂₂, neg_add_eq_sub_neg₂₂]
  exact posSemidef_fromBlocks_iff_of_posDef₂₂ (-A) (-B) hD

/-- **Negative-semidefinite LMI equivalence with `-Q` (`(1,1)` pivot)**: for `A.PosDef`,
`(-(fromBlocks (-A) B Bᴴ (-Q))).PosSemidef` if and only if `(Q - Bᴴ * A⁻¹ * B).PosSemidef`. -/
theorem posSemidef_neg_fromBlocks_neg_iff_of_posDef₁₁ [Fintype m] [DecidableEq m] [Finite n]
    {A : Matrix m m K} (hA : A.PosDef) (B : Matrix m n K) (Q : Matrix n n K) :
    (-(fromBlocks (-A) B Bᴴ (-Q))).PosSemidef ↔ (Q - Bᴴ * A⁻¹ * B).PosSemidef := by
  rw [posSemidef_neg_fromBlocks_iff_of_posDef₁₁ hA B (-Q), neg_add_rev, neg_neg, add_comm,
    ← sub_eq_add_neg]

/-- **Negative-semidefinite LMI equivalence with `-Q` (`(2,2)` pivot)**: for `D.PosDef`,
`(-(fromBlocks (-Q) B Bᴴ (-D))).PosSemidef` if and only if `(Q - B * D⁻¹ * Bᴴ).PosSemidef`. -/
theorem posSemidef_neg_fromBlocks_neg_iff_of_posDef₂₂ [Finite m] [Fintype n] [DecidableEq n]
    (Q : Matrix m m K) (B : Matrix m n K) {D : Matrix n n K} (hD : D.PosDef) :
    (-(fromBlocks (-Q) B Bᴴ (-D))).PosSemidef ↔ (Q - B * D⁻¹ * Bᴴ).PosSemidef := by
  rw [posSemidef_neg_fromBlocks_iff_of_posDef₂₂ (-Q) B hD, neg_add_rev, neg_neg, add_comm,
    ← sub_eq_add_neg]

/-- **Negative-semidefinite LMI equivalence with inverse bottom-right block `-W⁻¹`**: for
`W.PosDef`, `(-(fromBlocks A B Bᴴ (-W⁻¹))).PosSemidef` iff `(-(A + B * W * Bᴴ)).PosSemidef`. -/
theorem posSemidef_neg_fromBlocks_inv_iff_of_posDef₂₂ [Finite m] [Fintype n]
    [DecidableEq n] (A : Matrix m m K) (B : Matrix m n K) {W : Matrix n n K} (hW : W.PosDef) :
    (-(fromBlocks A B Bᴴ (-W⁻¹))).PosSemidef ↔ (-(A + B * W * Bᴴ)).PosSemidef := by
  let _ : Invertible W := hW.isUnit.invertible
  rw [posSemidef_neg_fromBlocks_iff_of_posDef₂₂ A B hW.inv, inv_inv_of_invertible]

end FieldPosSemidefSchur

end FieldBlockSchur

/-! ### `RCLike` Scalar-Identity LMI Specializations and Real Transpose Forms -/

section RCLikeAndRealLMI

section RCLikeLMI

open scoped ComplexOrder MatrixOrder

variable {m n 𝕜 : Type*} [RCLike 𝕜]

private lemma inv_real_smul_one [Fintype n] [DecidableEq n] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix n n 𝕜))⁻¹ = c⁻¹ • (1 : Matrix n n 𝕜) := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) c (1 : Matrix n n 𝕜),
    RCLike.real_smul_eq_coe_smul (K := 𝕜) c⁻¹ (1 : Matrix n n 𝕜)]
  let _ : Invertible (c : 𝕜) := invertibleOfNonzero (RCLike.ofReal_ne_zero.mpr hc)
  have h1 : IsUnit (1 : Matrix n n 𝕜).det := by rw [det_one]; exact isUnit_one
  rw [Matrix.inv_smul (1 : Matrix n n 𝕜) (c : 𝕜) h1, invOf_eq_inv, inv_one, RCLike.ofReal_inv]

/-- **Negative-definite LMI equivalence with scalar block `-(c • 1)`**: for `0 < c`,
`(-(fromBlocks A B Bᴴ (-(c • 1)))).PosDef` if and only if `(-(A + c⁻¹ • (B * Bᴴ))).PosDef`. -/
theorem posDef_neg_fromBlocks_smul_one_iff₂₂ [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m m 𝕜) (B : Matrix m n 𝕜) {c : ℝ} (hc : 0 < c) :
    (-(fromBlocks A B Bᴴ (-(c • (1 : Matrix n n 𝕜))))).PosDef ↔
      (-(A + c⁻¹ • (B * Bᴴ))).PosDef := by
  rw [posDef_neg_fromBlocks_iff_of_posDef₂₂ A B (PosDef.one.smul hc), inv_real_smul_one hc.ne',
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

/-- **Negative-semidefinite LMI equivalence with scalar block `-(c • 1)`**: for `0 < c`,
`(-(fromBlocks A B Bᴴ (-(c • 1)))).PosSemidef` iff `(-(A + c⁻¹ • (B * Bᴴ))).PosSemidef`. -/
theorem posSemidef_neg_fromBlocks_smul_one_iff₂₂ [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m m 𝕜) (B : Matrix m n 𝕜) {c : ℝ} (hc : 0 < c) :
    (-(fromBlocks A B Bᴴ (-(c • (1 : Matrix n n 𝕜))))).PosSemidef ↔
      (-(A + c⁻¹ • (B * Bᴴ))).PosSemidef := by
  rw [posSemidef_neg_fromBlocks_iff_of_posDef₂₂ A B (PosDef.one.smul hc), inv_real_smul_one hc.ne',
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

/-- **Negative-definite LMI equivalence with `-Q` and `-(c • 1)`**: for `0 < c`,
`(-(fromBlocks (-Q) B Bᴴ (-(c • 1)))).PosDef` if and only if `(Q - c⁻¹ • (B * Bᴴ)).PosDef`. -/
theorem posDef_neg_fromBlocks_neg_smul_one_iff₂₂ [Finite m] [Fintype n] [DecidableEq n]
    (Q : Matrix m m 𝕜) (B : Matrix m n 𝕜) {c : ℝ} (hc : 0 < c) :
    (-(fromBlocks (-Q) B Bᴴ (-(c • (1 : Matrix n n 𝕜))))).PosDef ↔
      (Q - c⁻¹ • (B * Bᴴ)).PosDef := by
  rw [posDef_neg_fromBlocks_neg_iff_of_posDef₂₂ Q B (PosDef.one.smul hc), inv_real_smul_one hc.ne',
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

/-- **Loewner negative-semidefinite block Schur equivalence (`(1,1)` pivot)** over `[RCLike 𝕜]`:
for `A.PosDef`, `fromBlocks (-A) B Bᴴ D ≤ 0` if and only if `D + Bᴴ * A⁻¹ * B ≤ 0`. -/
theorem fromBlocks_conjTranspose_le_zero_iff_of_posDef₁₁ [Fintype m] [DecidableEq m] [Finite n]
    {A : Matrix m m 𝕜} (hA : A.PosDef) (B : Matrix m n 𝕜) (D : Matrix n n 𝕜) :
    fromBlocks (-A) B Bᴴ D ≤ 0 ↔ D + Bᴴ * A⁻¹ * B ≤ 0 := by
  rw [Matrix.le_iff, zero_sub, Matrix.le_iff, zero_sub]
  exact posSemidef_neg_fromBlocks_iff_of_posDef₁₁ hA B D

/-- **Loewner negative-semidefinite block Schur equivalence (`(2,2)` pivot)** over `[RCLike 𝕜]`:
for `D.PosDef`, `fromBlocks A B Bᴴ (-D) ≤ 0` if and only if `A + B * D⁻¹ * Bᴴ ≤ 0`. -/
theorem fromBlocks_conjTranspose_le_zero_iff_of_posDef₂₂ [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m m 𝕜) (B : Matrix m n 𝕜) {D : Matrix n n 𝕜} (hD : D.PosDef) :
    fromBlocks A B Bᴴ (-D) ≤ 0 ↔ A + B * D⁻¹ * Bᴴ ≤ 0 := by
  rw [Matrix.le_iff, zero_sub, Matrix.le_iff, zero_sub]
  exact posSemidef_neg_fromBlocks_iff_of_posDef₂₂ A B hD

end RCLikeLMI

section RealTransposeLMI

variable {m n : Type*}

/-- Real `transpose` specialization of `posDef_fromBlocks_iff_of_posDef₁₁`. -/
private theorem posDef_fromBlocks_transpose_iff_of_posDef₁₁ [Fintype m] [DecidableEq m] [Finite n]
    {A : Matrix m m ℝ} (hA : A.PosDef) (B : Matrix m n ℝ) (D : Matrix n n ℝ) :
    (fromBlocks A B Bᵀ D).PosDef ↔ (D - Bᵀ * A⁻¹ * B).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posDef_fromBlocks_iff_of_posDef₁₁ hA B D

/-- Real `transpose` specialization of `posDef_fromBlocks_iff_of_posDef₂₂`. -/
private theorem posDef_fromBlocks_transpose_iff_of_posDef₂₂ [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) {D : Matrix n n ℝ} (hD : D.PosDef) :
    (fromBlocks A B Bᵀ D).PosDef ↔ (A - B * D⁻¹ * Bᵀ).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posDef_fromBlocks_iff_of_posDef₂₂ A B hD

/-- Real `transpose` specialization of `posDef_neg_fromBlocks_iff_of_posDef₁₁`. -/
theorem posDef_neg_fromBlocks_transpose_iff_of_posDef₁₁ [Fintype m] [DecidableEq m] [Finite n]
    {A : Matrix m m ℝ} (hA : A.PosDef) (B : Matrix m n ℝ) (D : Matrix n n ℝ) :
    (-(fromBlocks (-A) B Bᵀ D)).PosDef ↔ (-(D + Bᵀ * A⁻¹ * B)).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posDef_neg_fromBlocks_iff_of_posDef₁₁ hA B D

/-- Real `transpose` specialization of `posDef_neg_fromBlocks_iff_of_posDef₂₂`. -/
theorem posDef_neg_fromBlocks_transpose_iff_of_posDef₂₂ [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) {D : Matrix n n ℝ} (hD : D.PosDef) :
    (-(fromBlocks A B Bᵀ (-D))).PosDef ↔ (-(A + B * D⁻¹ * Bᵀ)).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posDef_neg_fromBlocks_iff_of_posDef₂₂ A B hD

/-- Real `transpose` specialization of `posSemidef_neg_fromBlocks_iff_of_posDef₁₁`. -/
theorem posSemidef_neg_fromBlocks_transpose_iff_of_posDef₁₁ [Fintype m] [DecidableEq m] [Finite n]
    {A : Matrix m m ℝ} (hA : A.PosDef) (B : Matrix m n ℝ) (D : Matrix n n ℝ) :
    (-(fromBlocks (-A) B Bᵀ D)).PosSemidef ↔ (-(D + Bᵀ * A⁻¹ * B)).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_neg_fromBlocks_iff_of_posDef₁₁ hA B D

/-- Real `transpose` specialization of `posSemidef_neg_fromBlocks_iff_of_posDef₂₂`. -/
theorem posSemidef_neg_fromBlocks_transpose_iff_of_posDef₂₂ [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) {D : Matrix n n ℝ} (hD : D.PosDef) :
    (-(fromBlocks A B Bᵀ (-D))).PosSemidef ↔ (-(A + B * D⁻¹ * Bᵀ)).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_neg_fromBlocks_iff_of_posDef₂₂ A B hD

/-- Real `transpose` specialization of `posDef_neg_fromBlocks_neg_iff_of_posDef₂₂`. -/
theorem posDef_neg_fromBlocks_neg_transpose_iff_of_posDef₂₂ [Finite m] [Fintype n] [DecidableEq n]
    (Q : Matrix m m ℝ) (B : Matrix m n ℝ) {D : Matrix n n ℝ} (hD : D.PosDef) :
    (-(fromBlocks (-Q) B Bᵀ (-D))).PosDef ↔ (Q - B * D⁻¹ * Bᵀ).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posDef_neg_fromBlocks_neg_iff_of_posDef₂₂ Q B hD

/-- Real `transpose` specialization of `posDef_neg_fromBlocks_inv_iff_of_posDef₂₂`. -/
theorem posDef_neg_fromBlocks_inv_transpose_iff_of_posDef₂₂ [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) {W : Matrix n n ℝ} (hW : W.PosDef) :
    (-(fromBlocks A B Bᵀ (-W⁻¹))).PosDef ↔ (-(A + B * W * Bᵀ)).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posDef_neg_fromBlocks_inv_iff_of_posDef₂₂ A B hW

/-- Real `transpose` specialization of `posDef_neg_fromBlocks_neg_inv_iff_of_posDef₂₂`. -/
theorem posDef_neg_fromBlocks_neg_inv_transpose_iff_of_posDef₂₂ [Finite m] [Fintype n]
    [DecidableEq n] (Q : Matrix m m ℝ) (B : Matrix m n ℝ) {W : Matrix n n ℝ} (hW : W.PosDef) :
    (-(fromBlocks (-Q) B Bᵀ (-W⁻¹))).PosDef ↔ (Q - B * W * Bᵀ).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posDef_neg_fromBlocks_neg_inv_iff_of_posDef₂₂ Q B hW

/-- Real `transpose` specialization of `posDef_neg_fromBlocks_smul_one_iff₂₂`. -/
theorem posDef_neg_fromBlocks_smul_one_transpose_iff₂₂ [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) {c : ℝ} (hc : 0 < c) :
    (-(fromBlocks A B Bᵀ (-(c • (1 : Matrix n n ℝ))))).PosDef ↔
      (-(A + c⁻¹ • (B * Bᵀ))).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posDef_neg_fromBlocks_smul_one_iff₂₂ A B hc

/-- Real `transpose` specialization of `posDef_neg_fromBlocks_neg_smul_one_iff₂₂`. -/
theorem posDef_neg_fromBlocks_neg_smul_one_transpose_iff₂₂ [Finite m] [Fintype n] [DecidableEq n]
    (Q : Matrix m m ℝ) (B : Matrix m n ℝ) {c : ℝ} (hc : 0 < c) :
    (-(fromBlocks (-Q) B Bᵀ (-(c • (1 : Matrix n n ℝ))))).PosDef ↔
      (Q - c⁻¹ • (B * Bᵀ)).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posDef_neg_fromBlocks_neg_smul_one_iff₂₂ Q B hc

end RealTransposeLMI

end RCLikeAndRealLMI

/-! ### Negative-Definite Perturbation Slack -/

section NegativeDefiniteSlack

open scoped ComplexOrder MatrixOrder

/-- **Quantitative Loewner slack**: if `c • 1 ≤ -M` and `ε < c`, then `(-(M + ε • 1)).PosDef`. -/
theorem posDef_neg_add_smul_one_of_smul_one_le {𝕜 n : Type*} [RCLike 𝕜] [DecidableEq n]
    {M : Matrix n n 𝕜} {c ε : ℝ} (hc : c • (1 : Matrix n n 𝕜) ≤ -M) (hε : ε < c) :
    (-(M + ε • (1 : Matrix n n 𝕜))).PosDef := by
  have hdecomp : -(M + ε • (1 : Matrix n n 𝕜)) = (-M - c • 1) + (c - ε) • 1 := by
    rw [sub_smul, neg_add]
    abel
  rw [hdecomp]
  exact PosDef.posSemidef_add (Matrix.le_iff.mp hc) (PosDef.one.smul (sub_pos.mpr hε))

/-- **Strict negative-definite perturbation slack**: for any real matrix `M` with `(-M).PosDef`,
there exists `ε > 0` such that `(-(M + ε • 1)).PosDef` (taking `ε = minEig (-M) / 2` when `n` is
nonempty and `ε = 1` when `n` is empty). -/
theorem exists_pos_posDef_neg_add_smul_one {n : Type*} [Finite n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : (-M).PosDef) :
    ∃ ε : ℝ, 0 < ε ∧ (-(M + ε • (1 : Matrix n n ℝ))).PosDef := by
  classical
  let _ := Fintype.ofFinite n
  rcases isEmpty_or_nonempty n with hempty | hnonempty
  · exact ⟨1, one_pos, by
      have heq : -(M + (1 : ℝ) • (1 : Matrix n n ℝ)) = -M := Matrix.ext fun i ↦ isEmptyElim i
      rwa [heq]⟩
  · exact ⟨minEig (-M) / 2, half_pos (minEig_pos hM),
      posDef_neg_add_smul_one_of_smul_one_le (minEig_smul_one_le hM.isHermitian)
        (half_lt_self (minEig_pos hM))⟩

end NegativeDefiniteSlack

/-! ### Weighted Matrix Young's Inequality -/

section WeightedYoung

private lemma dotProduct_mulVec_transpose {m k : Type*} [Fintype m] [Fintype k]
    (Γ : Matrix m k ℝ) (ξ : k → ℝ) (ftilde : m → ℝ) :
    (Γ *ᵥ ξ) ⬝ᵥ ftilde = ξ ⬝ᵥ (Γᵀ *ᵥ ftilde) := by
  simp only [dotProduct, mulVec, transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Weighted matrix Young's inequality (vector form)**: for `V : Matrix m m ℝ` with `V.PosDef`
and vectors `u v : m → ℝ`, `2 * (u ⬝ᵥ v) ≤ u ⬝ᵥ (V⁻¹ *ᵥ u) + v ⬝ᵥ (V *ᵥ v)`. -/
theorem PosDef.two_mul_dotProduct_le {m : Type*} [Fintype m] [DecidableEq m]
    {V : Matrix m m ℝ} (hV : V.PosDef) (u v : m → ℝ) :
    2 * (u ⬝ᵥ v) ≤ u ⬝ᵥ (V⁻¹ *ᵥ u) + v ⬝ᵥ (V *ᵥ v) := by
  let _ : Invertible V := hV.isUnit.invertible
  have hquad : 0 ≤ (u - V *ᵥ v) ⬝ᵥ (V⁻¹ *ᵥ (u - V *ᵥ v)) := by
    simpa only [star_trivial] using hV.inv.posSemidef.dotProduct_mulVec_nonneg (u - V *ᵥ v)
  have hinv_mul : V⁻¹ *ᵥ (u - V *ᵥ v) = V⁻¹ *ᵥ u - v := by
    rw [mulVec_sub, mulVec_mulVec, Matrix.inv_mul_of_invertible, one_mulVec]
  have hcross : (V *ᵥ v) ⬝ᵥ (V⁻¹ *ᵥ u) = u ⬝ᵥ v := by
    have hV_symm : Vᵀ = V := (isHermitian_iff_isSymm.mp hV.isHermitian).eq
    rw [dotProduct_mulVec_transpose, hV_symm, mulVec_mulVec, Matrix.mul_inv_of_invertible,
      one_mulVec, dotProduct_comm]
  have hexp : (u - V *ᵥ v) ⬝ᵥ (V⁻¹ *ᵥ (u - V *ᵥ v)) =
      u ⬝ᵥ (V⁻¹ *ᵥ u) - 2 * (u ⬝ᵥ v) + v ⬝ᵥ (V *ᵥ v) := by
    rw [hinv_mul, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross,
      dotProduct_comm (V *ᵥ v) v]
    ring
  linarith

/-- **Absolute-value weighted matrix Young's inequality (vector form)**: for `V.PosDef`,
`2 * |u ⬝ᵥ v| ≤ u ⬝ᵥ (V⁻¹ *ᵥ u) + v ⬝ᵥ (V *ᵥ v)`. -/
theorem PosDef.two_mul_abs_dotProduct_le {m : Type*} [Fintype m] [DecidableEq m]
    {V : Matrix m m ℝ} (hV : V.PosDef) (u v : m → ℝ) :
    2 * |u ⬝ᵥ v| ≤ u ⬝ᵥ (V⁻¹ *ᵥ u) + v ⬝ᵥ (V *ᵥ v) := by
  have hpos := hV.two_mul_dotProduct_le u v
  have hneg := hV.two_mul_dotProduct_le (-u) v
  rw [neg_dotProduct, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg] at hneg
  have habs : |u ⬝ᵥ v| ≤ (u ⬝ᵥ (V⁻¹ *ᵥ u) + v ⬝ᵥ (V *ᵥ v)) / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-- **Weighted matrix Young's inequality**: for `V : Matrix m m ℝ` with `V.PosDef`,
`Γ : Matrix m k ℝ`, `ξ : k → ℝ`, and `ftilde : m → ℝ`,
`2 * (ξ ⬝ᵥ (Γᵀ *ᵥ ftilde)) ≤ (Γ *ᵥ ξ) ⬝ᵥ (V⁻¹ *ᵥ (Γ *ᵥ ξ)) + ftilde ⬝ᵥ (V *ᵥ ftilde)`. -/
theorem PosDef.two_mul_dotProduct_mulVec_le {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k]
    {V : Matrix m m ℝ} (hV : V.PosDef) (Γ : Matrix m k ℝ) (ξ : k → ℝ) (ftilde : m → ℝ) :
    2 * (ξ ⬝ᵥ (Γᵀ *ᵥ ftilde)) ≤
      (Γ *ᵥ ξ) ⬝ᵥ (V⁻¹ *ᵥ (Γ *ᵥ ξ)) + ftilde ⬝ᵥ (V *ᵥ ftilde) := by
  simpa only [dotProduct_mulVec_transpose] using hV.two_mul_dotProduct_le (Γ *ᵥ ξ) ftilde

/-- **Absolute-value weighted matrix Young's inequality**: for `V.PosDef`,
`2 * |ξ ⬝ᵥ (Γᵀ *ᵥ ftilde)| ≤ (Γ *ᵥ ξ) ⬝ᵥ (V⁻¹ *ᵥ (Γ *ᵥ ξ)) + ftilde ⬝ᵥ (V *ᵥ ftilde)`. -/
theorem PosDef.two_mul_abs_dotProduct_mulVec_le {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] {V : Matrix m m ℝ} (hV : V.PosDef) (Γ : Matrix m k ℝ) (ξ : k → ℝ)
    (ftilde : m → ℝ) :
    2 * |ξ ⬝ᵥ (Γᵀ *ᵥ ftilde)| ≤
      (Γ *ᵥ ξ) ⬝ᵥ (V⁻¹ *ᵥ (Γ *ᵥ ξ)) + ftilde ⬝ᵥ (V *ᵥ ftilde) := by
  simpa only [dotProduct_mulVec_transpose] using hV.two_mul_abs_dotProduct_le (Γ *ᵥ ξ) ftilde

end WeightedYoung

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma finOne_posDef_of_pos {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
  PosDef.one.smul hc

private lemma finOne_inv_smul_one {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  let _ : Invertible c := invertibleOfNonzero hc
  have h1 : IsUnit (1 : Matrix (Fin 1) (Fin 1) ℝ).det := by rw [det_one]; exact isUnit_one
  rw [Matrix.inv_smul (1 : Matrix (Fin 1) (Fin 1) ℝ) c h1, invOf_eq_inv, inv_one]

/-- Concrete `Fin 1 ⊕ Fin 1` and `Fin 2` non-vacuity witnesses for strict positive-definite block
Schur complements, negative-definite LMIs, slack perturbations, and weighted matrix Young bounds. -/
theorem blockSchur_posDef_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let D : Matrix (Fin 1) (Fin 1) ℝ := (3 : ℝ) • 1
    let A₀ : Matrix (Fin 1) (Fin 1) ℝ := (-2 : ℝ) • 1
    let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-2, -4]
    let V : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 4]
    let ξ : Fin 2 → ℝ := ![2, 1]
    let ftilde : Fin 2 → ℝ := ![1, 1]
    A.PosDef ∧ D.PosDef ∧ (D - Bᵀ * A⁻¹ * B).PosDef ∧ (A - B * D⁻¹ * Bᵀ).PosDef ∧
      (fromBlocks A B Bᵀ D).PosDef ∧
      (-(A₀ + B * D⁻¹ * Bᵀ)).PosDef ∧ (-(fromBlocks A₀ B Bᵀ (-D))).PosDef ∧
      (-M).PosDef ∧ (-(M + (1 : ℝ) • 1)).PosDef ∧
      V.PosDef ∧
      2 * (ξ ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ ftilde)) = 6 ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ξ) ⬝ᵥ
        (V⁻¹ *ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ξ)) + ftilde ⬝ᵥ (V *ᵥ ftilde) = 33 / 4 := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let D : Matrix (Fin 1) (Fin 1) ℝ := (3 : ℝ) • 1
  let A₀ : Matrix (Fin 1) (Fin 1) ℝ := (-2 : ℝ) • 1
  let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-2, -4]
  let V : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 4]
  let ξ : Fin 2 → ℝ := ![2, 1]
  let ftilde : Fin 2 → ℝ := ![1, 1]
  have hA : A.PosDef := finOne_posDef_of_pos (by norm_num)
  have hD : D.PosDef := finOne_posDef_of_pos (by norm_num)
  have hS1 : D - Bᵀ * A⁻¹ * B = (5 / 2 : ℝ) • 1 := by
    simp only [A, B, D, transpose_one, Matrix.mul_one, Matrix.one_mul,
      finOne_inv_smul_one (by norm_num : (2 : ℝ) ≠ 0), ← sub_smul]
    norm_num
  have hS2 : A - B * D⁻¹ * Bᵀ = (5 / 3 : ℝ) • 1 := by
    simp only [A, B, D, transpose_one, Matrix.mul_one, Matrix.one_mul,
      finOne_inv_smul_one (by norm_num : (3 : ℝ) ≠ 0), ← sub_smul]
    norm_num
  have hS1_pd : (D - Bᵀ * A⁻¹ * B).PosDef := hS1 ▸ finOne_posDef_of_pos (by norm_num)
  have hS2_pd : (A - B * D⁻¹ * Bᵀ).PosDef := hS2 ▸ finOne_posDef_of_pos (by norm_num)
  have hblk_pd : (fromBlocks A B Bᵀ D).PosDef :=
    (posDef_fromBlocks_transpose_iff_of_posDef₁₁ hA B D).mpr hS1_pd
  have hLMI_schur : -(A₀ + B * D⁻¹ * Bᵀ) = (5 / 3 : ℝ) • 1 := by
    simp only [A₀, B, D, transpose_one, Matrix.mul_one, Matrix.one_mul,
      finOne_inv_smul_one (by norm_num : (3 : ℝ) ≠ 0), ← add_smul, ← neg_smul]
    norm_num
  have hLMI_schur_pd : (-(A₀ + B * D⁻¹ * Bᵀ)).PosDef :=
    hLMI_schur ▸ finOne_posDef_of_pos (by norm_num)
  have hLMI_pd : (-(fromBlocks A₀ B Bᵀ (-D))).PosDef :=
    (posDef_neg_fromBlocks_transpose_iff_of_posDef₂₂ A₀ B hD).mpr hLMI_schur_pd
  have hM_pd : (-M).PosDef := by
    have hneg : -M = diagonal ![2, 4] := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [M]
    rw [hneg]
    exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hM_slack : (-(M + (1 : ℝ) • 1)).PosDef := by
    have hneg : -(M + (1 : ℝ) • 1) = diagonal ![1, 3] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [M]
    rw [hneg]
    exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hV_pd : V.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num [V]
  have hV_inv : V⁻¹ = diagonal ![2⁻¹, 4⁻¹] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [V]
  have hlhs : 2 * (ξ ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ ftilde)) = 6 := by
    simp only [transpose_one, one_mulVec, dotProduct, Fin.sum_univ_two, ξ, ftilde]
    norm_num
  have hrhs : ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ξ) ⬝ᵥ
      (V⁻¹ *ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ξ)) + ftilde ⬝ᵥ (V *ᵥ ftilde) = 33 / 4 := by
    rw [one_mulVec, hV_inv]
    simp only [dotProduct, mulVec_diagonal, Fin.sum_univ_two, V, ξ, ftilde]
    norm_num
  exact ⟨hA, hD, hS1_pd, hS2_pd, hblk_pd, hLMI_schur_pd, hLMI_pd, hM_pd, hM_slack, hV_pd,
    hlhs, hrhs⟩

/-- Concrete sharpness counterexamples on `Fin 1 ⊕ Fin 1`:
1. With `A = B = D = 1`, `A.PosDef` and `(D - Bᵀ * A⁻¹ * B).PosSemidef` hold, so
   `(fromBlocks A B Bᵀ D).PosSemidef`, yet `¬ (fromBlocks A B Bᵀ D).PosDef`.
2. With `A = 0`, `B = 0`, `D = 1`, `A.PosSemidef` and `(D - Bᵀ * A⁻¹ * B).PosDef` hold, yet
   `¬ (fromBlocks A B Bᵀ D).PosDef`, showing `A.PosDef` cannot be weakened to `A.PosSemidef`. -/
theorem blockSchur_semidef_not_posDef_counterexample :
    let I₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Z₁ : Matrix (Fin 1) (Fin 1) ℝ := 0
    I₁.PosDef ∧ (I₁ - I₁ᵀ * I₁⁻¹ * I₁).PosSemidef ∧
      (fromBlocks I₁ I₁ I₁ᵀ I₁).PosSemidef ∧ ¬ (fromBlocks I₁ I₁ I₁ᵀ I₁).PosDef ∧
      Z₁.PosSemidef ∧ (I₁ - Z₁ᵀ * Z₁⁻¹ * Z₁).PosDef ∧ ¬ (fromBlocks Z₁ Z₁ Z₁ᵀ I₁).PosDef := by
  dsimp only
  let I₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Z₁ : Matrix (Fin 1) (Fin 1) ℝ := 0
  have hI₁ : I₁.PosDef := PosDef.one
  have hS_eq : I₁ - I₁ᵀ * I₁⁻¹ * I₁ = 0 := by simp [I₁]
  have hS_psd : (I₁ - I₁ᵀ * I₁⁻¹ * I₁).PosSemidef := hS_eq ▸ PosSemidef.zero
  have hblk_psd : (fromBlocks I₁ I₁ I₁ᵀ I₁).PosSemidef :=
    (posSemidef_fromBlocks_iff_of_posDef₁₁ hI₁ I₁ I₁).mpr (by simpa [I₁] using hS_psd)
  have hblk_not_pd : ¬ (fromBlocks I₁ I₁ I₁ᵀ I₁).PosDef := by
    intro hpd
    let v : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ -1) (fun _ ↦ 1)
    have hv : v ≠ 0 := fun h0 ↦ by simpa [v] using congrFun h0 (Sum.inr 0)
    have hpos := hpd.dotProduct_mulVec_pos hv
    simp [v, I₁, dotProduct, fromBlocks_mulVec, star_trivial] at hpos
  have hZ₁_psd : Z₁.PosSemidef := PosSemidef.zero
  have hS0_pd : (I₁ - Z₁ᵀ * Z₁⁻¹ * Z₁).PosDef := by simpa [Z₁] using hI₁
  have hblk0_not_pd : ¬ (fromBlocks Z₁ Z₁ Z₁ᵀ I₁).PosDef := by
    intro hpd
    let v : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
    have hv : v ≠ 0 := fun h0 ↦ by simpa [v] using congrFun h0 (Sum.inl 0)
    have hpos := hpd.dotProduct_mulVec_pos hv
    simp [v, Z₁, I₁, dotProduct, fromBlocks_mulVec, star_trivial] at hpos
  exact ⟨hI₁, hS_psd, hblk_psd, hblk_not_pd, hZ₁_psd, hS0_pd, hblk0_not_pd⟩

end Witnesses

end Matrix
