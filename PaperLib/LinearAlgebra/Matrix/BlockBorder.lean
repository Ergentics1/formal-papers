module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Congruence
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Block-Bordered Matrices, Schur Shears, and Symmetric Lebesgue Disintegration

Algebra, spectral positivity, inverse and trace calculus, and measure-theoretic disintegration of
`2 × 2` block-bordered symmetric matrices on `m ⊕ Unit` and `Fin (m + 1)`:

1. **Block-bordered matrix algebra (`Matrix.blockBorder`)**: bordering `A₁₁ : Matrix m m R` by
   `u : m → R` and `s : R`, entry/block `@[simp, grind =]` APIs, symmetry/Hermitian criteria,
   block-vector actions, and completion of squares via `Matrix.schurComplementScalar`.
2. **Determinant, definiteness, inverse, and trace calculus**: Schur determinant factorizations,
   sharp `PosDef` and `PosSemidef` characterizations, bordered inverse `Matrix.blockBorderInv` and
   its symmetric specialization, bordered trace pairing `Matrix.trace_blockBorder_mul_inv_schur`,
   and the quadratic Schur residual `Matrix.schurQuadResidual`.
3. **Column permutation transport and `TauCeti.symmetricLebesgue` disintegration**: swapping
   coordinate `k : Fin (m + 1)` to `Fin.last m` (`Matrix.columnLastPerm`), permutation-congruence
   invariance of `TauCeti.symmetricLebesgue`, coordinate disintegration
   `TauCeti.symmetricBorderEquiv`, Lebesgue-preserving Schur shears `Matrix.schurBorderEquiv` /
   `TauCeti.schurBorderShearMeasurableEquiv`, and `TauCeti.columnSchurDisintegrationEquiv`.
4. **Non-vacuity and sharpness witnesses**: `Fin 1 ⊕ Unit` witnesses for `PosDef` and singular
   `PosSemidef`.

## Main declarations

* `Matrix.blockBorder`, `Matrix.schurComplementScalar`, `Matrix.dotProduct_blockBorder_mulVec`,
  `Matrix.dotProduct_blockBorder_mulVec_eq_add_sq`, `Matrix.det_blockBorder`,
  `Matrix.det_blockBorder_schur`, `Matrix.posDef_blockBorder_iff`,
  `Matrix.posDef_blockBorder_schur_iff`, `Matrix.posSemidef_blockBorder_iff_of_posDef`,
  `Matrix.blockBorderInv`, `Matrix.blockBorder_mul_blockBorderInv`,
  `Matrix.inv_blockBorder_schur`, `Matrix.inv_blockBorder_schur_of_isSymm`,
  `Matrix.trace_blockBorder`, `Matrix.trace_blockBorder_mul`, `Matrix.trace_blockBorder_schur`,
  `Matrix.trace_blockBorder_mul_inv_schur`, `Matrix.schurQuadResidual`,
  `Matrix.schurQuadResidual_eq_dotProduct_blockBorder`,
  `Matrix.schurQuadResidual_nonneg_of_posSemidef`, `Matrix.schurQuadResidual_pos_of_posDef`.
* `Matrix.columnLastPerm`, `TauCeti.measurePreserving_submatrix_perm_symmetricLebesgue`,
  `TauCeti.symmetricBorderEquiv`, `TauCeti.symmetricBorderMeasurableEquiv`,
  `TauCeti.measurePreserving_symmetricBorderEquiv`, `Matrix.schurBorderEquiv`,
  `Matrix.measurePreserving_schurBorderEquiv`, `TauCeti.schurBorderShearMeasurableEquiv`,
  `TauCeti.measurePreserving_schurBorderShear`, `TauCeti.columnSchurDisintegrationEquiv`,
  `TauCeti.measurePreserving_columnSchurDisintegrationEquiv`.
* `Matrix.exists_posDef_blockBorder_witness`,
  `Matrix.exists_posSemidef_not_posDef_blockBorder_witness`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix

namespace Matrix

/-! ### 1. Block-bordered matrix algebra on `m ⊕ Unit` -/

section BlockBorderBasic

variable {m R : Type*}

/-- The `(m ⊕ Unit) × (m ⊕ Unit)` block-bordered matrix `fromBlocks A₁₁ u uᵀ s`. -/
def blockBorder (A₁₁ : Matrix m m R) (u : m → R) (s : R) : Matrix (m ⊕ Unit) (m ⊕ Unit) R :=
  fromBlocks A₁₁ (replicateCol Unit u) (replicateRow Unit u) (of fun _ _ ↦ s)

/-- Definitional equation for `Matrix.blockBorder`. -/
theorem blockBorder_def (A₁₁ : Matrix m m R) (u : m → R) (s : R) :
    blockBorder A₁₁ u s =
      fromBlocks A₁₁ (replicateCol Unit u) (replicateRow Unit u) (of fun _ _ ↦ s) := rfl

@[simp, grind =] theorem blockBorder_apply_inl_inl (A₁₁ : Matrix m m R) (u : m → R) (s : R)
    (i j : m) : blockBorder A₁₁ u s (Sum.inl i) (Sum.inl j) = A₁₁ i j := rfl

@[simp, grind =] theorem blockBorder_apply_inl_inr (A₁₁ : Matrix m m R) (u : m → R) (s : R)
    (i : m) (j : Unit) : blockBorder A₁₁ u s (Sum.inl i) (Sum.inr j) = u i := rfl

@[simp, grind =] theorem blockBorder_apply_inr_inl (A₁₁ : Matrix m m R) (u : m → R) (s : R)
    (i : Unit) (j : m) : blockBorder A₁₁ u s (Sum.inr i) (Sum.inl j) = u j := rfl

@[simp, grind =] theorem blockBorder_apply_inr_inr (A₁₁ : Matrix m m R) (u : m → R) (s : R)
    (i j : Unit) : blockBorder A₁₁ u s (Sum.inr i) (Sum.inr j) = s := rfl

@[simp, grind =] theorem toBlocks₁₁_blockBorder (A₁₁ : Matrix m m R) (u : m → R) (s : R) :
    (blockBorder A₁₁ u s).toBlocks₁₁ = A₁₁ := rfl

@[simp, grind =] theorem toBlocks₁₂_blockBorder (A₁₁ : Matrix m m R) (u : m → R) (s : R) :
    (blockBorder A₁₁ u s).toBlocks₁₂ = replicateCol Unit u := rfl

@[simp, grind =] theorem toBlocks₂₁_blockBorder (A₁₁ : Matrix m m R) (u : m → R) (s : R) :
    (blockBorder A₁₁ u s).toBlocks₂₁ = replicateRow Unit u := rfl

@[simp, grind =] theorem toBlocks₂₂_blockBorder (A₁₁ : Matrix m m R) (u : m → R) (s : R) :
    (blockBorder A₁₁ u s).toBlocks₂₂ = of fun _ _ ↦ s := rfl

@[simp]
theorem blockBorder_inj {A₁₁ B₁₁ : Matrix m m R} {u v : m → R} {s t : R} :
    blockBorder A₁₁ u s = blockBorder B₁₁ v t ↔ A₁₁ = B₁₁ ∧ u = v ∧ s = t := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  · ext i j
    exact congrArg (fun M : Matrix (m ⊕ Unit) (m ⊕ Unit) R ↦ M (Sum.inl i) (Sum.inl j)) h
  · funext i
    exact congrArg (fun M : Matrix (m ⊕ Unit) (m ⊕ Unit) R ↦ M (Sum.inl i) (Sum.inr ())) h
  · exact congrArg (fun M : Matrix (m ⊕ Unit) (m ⊕ Unit) R ↦ M (Sum.inr ()) (Sum.inr ())) h

@[simp] theorem blockBorder_zero [Zero R] :
    blockBorder (0 : Matrix m m R) (0 : m → R) (0 : R) = 0 := by ext (i | i) (j | j) <;> rfl

@[simp] theorem blockBorder_add [Add R] (A₁₁ B₁₁ : Matrix m m R) (u v : m → R) (s t : R) :
    blockBorder A₁₁ u s + blockBorder B₁₁ v t = blockBorder (A₁₁ + B₁₁) (u + v) (s + t) := by
  ext (i | i) (j | j) <;> rfl

@[simp] theorem blockBorder_smul {α : Type*} [SMul α R] (c : α) (A₁₁ : Matrix m m R) (u : m → R)
    (s : R) : c • blockBorder A₁₁ u s = blockBorder (c • A₁₁) (c • u) (c • s) := by
  ext (i | i) (j | j) <;> rfl

@[simp] theorem transpose_blockBorder (A₁₁ : Matrix m m R) (u : m → R) (s : R) :
    (blockBorder A₁₁ u s)ᵀ = blockBorder A₁₁ᵀ u s := by ext (i | i) (j | j) <;> rfl

@[simp] theorem conjTranspose_blockBorder [Star R] (A₁₁ : Matrix m m R) (u : m → R) (s : R) :
    (blockBorder A₁₁ u s)ᴴ = blockBorder A₁₁ᴴ (star u) (star s) := by ext (i | i) (j | j) <;> rfl

@[simp] theorem isSymm_blockBorder_iff (A₁₁ : Matrix m m R) (u : m → R) (s : R) :
    (blockBorder A₁₁ u s).IsSymm ↔ A₁₁.IsSymm := by simp [IsSymm]

theorem isHermitian_blockBorder_iff [Star R] (A₁₁ : Matrix m m R) (u : m → R) (s : R) :
    (blockBorder A₁₁ u s).IsHermitian ↔ A₁₁.IsHermitian ∧ star u = u ∧ star s = s := by
  simp [IsHermitian]

theorem isHermitian_blockBorder_iff_of_trivialStar [Star R] [TrivialStar R]
    (A₁₁ : Matrix m m R) (u : m → R) (s : R) :
    (blockBorder A₁₁ u s).IsHermitian ↔ A₁₁.IsHermitian := by simp

/-- Any symmetric matrix on `m ⊕ Unit` is `blockBorder` of its `(1,1)` block, border vector, and
`(2,2)` scalar entry. -/
theorem eq_blockBorder_of_isSymm {M : Matrix (m ⊕ Unit) (m ⊕ Unit) R} (hM : M.IsSymm) :
    M = blockBorder M.toBlocks₁₁ (fun i ↦ M (Sum.inl i) (Sum.inr ()))
      (M (Sum.inr ()) (Sum.inr ())) := by
  ext (i | i) (j | j)
  · rfl
  · simp
  · rw [blockBorder_apply_inr_inl]; exact (hM.apply (Sum.inr ()) (Sum.inl j)).symm
  · simp

end BlockBorderBasic

section BlockBorderMulVec

variable {m R : Type*} [Fintype m]

@[simp] theorem blockBorder_mulVec [CommSemiring R] (A₁₁ : Matrix m m R) (u : m → R) (s : R)
    (x : m → R) (c : R) :
    blockBorder A₁₁ u s *ᵥ Sum.elim x (fun _ ↦ c) =
      Sum.elim (A₁₁ *ᵥ x + c • u) (fun _ ↦ u ⬝ᵥ x + c * s) := by
  ext (i | _) <;> simp [blockBorder_def, mulVec, dotProduct, mul_comm]

/-- Quadratic form of `blockBorder A₁₁ u s` evaluated on `Sum.elim x (fun _ ↦ c)`. -/
theorem dotProduct_blockBorder_mulVec [CommSemiring R] (A₁₁ : Matrix m m R) (u : m → R) (s : R)
    (x : m → R) (c : R) :
    Sum.elim x (fun _ ↦ c) ⬝ᵥ blockBorder A₁₁ u s *ᵥ Sum.elim x (fun _ ↦ c) =
      x ⬝ᵥ (A₁₁ *ᵥ x) + 2 * c * (u ⬝ᵥ x) + c ^ 2 * s := by
  rw [blockBorder_mulVec, dotProduct_block]
  have h1 : ((Sum.elim x fun _ : Unit ↦ c) ∘ Sum.inl) ⬝ᵥ (A₁₁ *ᵥ x + c • u) =
      x ⬝ᵥ (A₁₁ *ᵥ x) + c * (u ⬝ᵥ x) := by
    change x ⬝ᵥ (A₁₁ *ᵥ x + c • u) = _
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm x u]
  have h2 : ((Sum.elim x fun _ : Unit ↦ c) ∘ Sum.inr) ⬝ᵥ
      (fun _ : Unit ↦ u ⬝ᵥ x + c * s) = c * (u ⬝ᵥ x + c * s) := by simp [dotProduct]
  change ((Sum.elim x fun _ : Unit ↦ c) ∘ Sum.inl) ⬝ᵥ (A₁₁ *ᵥ x + c • u) +
    ((Sum.elim x fun _ : Unit ↦ c) ∘ Sum.inr) ⬝ᵥ (fun _ : Unit ↦ u ⬝ᵥ x + c * s) = _
  rw [h1, h2]; ring

end BlockBorderMulVec

section SchurComplementScalar

variable {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]

/-- The scalar Schur complement `s - u ⬝ᵥ (A₁₁⁻¹ *ᵥ u)` of `A₁₁` in `blockBorder A₁₁ u s`. -/
def schurComplementScalar (A₁₁ : Matrix m m R) (u : m → R) (s : R) : R := s - u ⬝ᵥ (A₁₁⁻¹ *ᵥ u)

/-- Definitional equation for `Matrix.schurComplementScalar`. -/
theorem schurComplementScalar_def (A₁₁ : Matrix m m R) (u : m → R) (s : R) :
    schurComplementScalar A₁₁ u s = s - u ⬝ᵥ (A₁₁⁻¹ *ᵥ u) := rfl

@[simp] theorem schurComplementScalar_zero (A₁₁ : Matrix m m R) (s : R) :
    schurComplementScalar A₁₁ 0 s = s := by simp [schurComplementScalar]

@[simp] theorem schurComplementScalar_add_right (A₁₁ : Matrix m m R) (u : m → R) (s t : R) :
    schurComplementScalar A₁₁ u (s + t) = schurComplementScalar A₁₁ u s + t := by
  simp only [schurComplementScalar]; ring

@[simp] theorem schurComplementScalar_sub_right (A₁₁ : Matrix m m R) (u : m → R) (s t : R) :
    schurComplementScalar A₁₁ u (s - t) = schurComplementScalar A₁₁ u s - t := by
  simp only [schurComplementScalar]; ring

theorem schurComplementScalar_add_dotProduct (A₁₁ : Matrix m m R) (u : m → R) (v : R) :
    schurComplementScalar A₁₁ u (v + u ⬝ᵥ (A₁₁⁻¹ *ᵥ u)) = v := by simp [schurComplementScalar]

/-- Block `Unit × Unit` Schur matrix `(of fun _ _ ↦ s) - row * A₁₁⁻¹ * col`. -/
theorem blockBorder_schurComplement_matrix (A₁₁ : Matrix m m R) (u : m → R) (s : R) :
    (of fun _ _ : Unit ↦ s) - replicateRow Unit u * A₁₁⁻¹ * replicateCol Unit u =
      of fun _ _ : Unit ↦ schurComplementScalar A₁₁ u s := by
  ext _ _
  rw [Matrix.sub_apply, of_apply, of_apply, Matrix.mul_assoc, ← replicateCol_mulVec,
    replicateRow_mul_replicateCol_apply, schurComplementScalar_def]

/-- **Completion of squares for a block-bordered matrix** with symmetric invertible `A₁₁`. -/
theorem dotProduct_blockBorder_mulVec_eq_add_sq {A₁₁ : Matrix m m R} (hA : A₁₁.IsSymm)
    (hdet : IsUnit A₁₁.det) (u : m → R) (s : R) (x : m → R) (c : R) :
    Sum.elim x (fun _ ↦ c) ⬝ᵥ blockBorder A₁₁ u s *ᵥ Sum.elim x (fun _ ↦ c) =
      (x + c • (A₁₁⁻¹ *ᵥ u)) ⬝ᵥ (A₁₁ *ᵥ (x + c • (A₁₁⁻¹ *ᵥ u))) +
        c ^ 2 * schurComplementScalar A₁₁ u s := by
  have hcancel : A₁₁ *ᵥ (A₁₁⁻¹ *ᵥ u) = u := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hcross : (A₁₁⁻¹ *ᵥ u) ⬝ᵥ (A₁₁ *ᵥ x) = u ⬝ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, hcancel]
  have hquad : (A₁₁⁻¹ *ᵥ u) ⬝ᵥ u = u ⬝ᵥ (A₁₁⁻¹ *ᵥ u) := dotProduct_comm _ _
  rw [dotProduct_blockBorder_mulVec, schurComplementScalar_def, mulVec_add, mulVec_smul,
    add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, smul_dotProduct, hcancel, hcross, hquad, dotProduct_comm x u]
  simp only [smul_eq_mul]; ring

/-- Schur-parametrized completion of squares for `blockBorder A₁₁ u (v + u ⬝ᵥ (A₁₁⁻¹ *ᵥ u))`. -/
theorem dotProduct_blockBorder_schur_mulVec_eq_add_sq {A₁₁ : Matrix m m R} (hA : A₁₁.IsSymm)
    (hdet : IsUnit A₁₁.det) (u : m → R) (v : R) (x : m → R) (c : R) :
    Sum.elim x (fun _ ↦ c) ⬝ᵥ
        blockBorder A₁₁ u (v + u ⬝ᵥ (A₁₁⁻¹ *ᵥ u)) *ᵥ Sum.elim x (fun _ ↦ c) =
      (x + c • (A₁₁⁻¹ *ᵥ u)) ⬝ᵥ (A₁₁ *ᵥ (x + c • (A₁₁⁻¹ *ᵥ u))) + c ^ 2 * v := by
  rw [dotProduct_blockBorder_mulVec_eq_add_sq hA hdet, schurComplementScalar_add_dotProduct]

/-- **Determinant of a block-bordered matrix**: `(blockBorder A₁₁ u s).det = A₁₁.det * schur`. -/
theorem det_blockBorder {A₁₁ : Matrix m m R} (hdet : IsUnit A₁₁.det) (u : m → R) (s : R) :
    (blockBorder A₁₁ u s).det = A₁₁.det * schurComplementScalar A₁₁ u s := by
  let _ : Invertible A₁₁ := invertibleOfIsUnitDet A₁₁ hdet
  rw [blockBorder_def, det_fromBlocks₁₁, invOf_eq_nonsing_inv, blockBorder_schurComplement_matrix,
    det_unique (of fun _ _ : Unit ↦ schurComplementScalar A₁₁ u s)]
  rfl

/-- Schur-parametrized determinant factorization:
`(blockBorder A₁₁ u (v + u ⬝ᵥ (A₁₁⁻¹ *ᵥ u))).det = A₁₁.det * v`. -/
theorem det_blockBorder_schur {A₁₁ : Matrix m m R} (hdet : IsUnit A₁₁.det) (u : m → R) (v : R) :
    (blockBorder A₁₁ u (v + u ⬝ᵥ (A₁₁⁻¹ *ᵥ u))).det = A₁₁.det * v := by
  rw [det_blockBorder hdet, schurComplementScalar_add_dotProduct]

end SchurComplementScalar

section PosDefAndPosSemidef

variable {m R : Type*} [Fintype m] [DecidableEq m]

/-- **Positive definiteness of a block-bordered matrix**: `blockBorder A₁₁ u s` is positive
definite iff `A₁₁.PosDef` and `0 < schurComplementScalar A₁₁ u s`. -/
theorem posDef_blockBorder_iff [Field R] [LinearOrder R] [IsStrictOrderedRing R] [StarRing R]
    [TrivialStar R] {A₁₁ : Matrix m m R} {u : m → R} {s : R} :
    (blockBorder A₁₁ u s).PosDef ↔ A₁₁.PosDef ∧ 0 < schurComplementScalar A₁₁ u s := by
  constructor
  · intro h
    have hA₁₁ : A₁₁.PosDef := h.submatrix Sum.inl_injective
    have hsymm : A₁₁.IsSymm := isHermitian_iff_isSymm.mp hA₁₁.isHermitian
    have hdet : IsUnit A₁₁.det := (isUnit_iff_isUnit_det A₁₁).mp hA₁₁.isUnit
    let w : m ⊕ Unit → R := Sum.elim (-(A₁₁⁻¹ *ᵥ u)) (fun _ ↦ 1)
    have hw : w ≠ 0 := fun h0 ↦ by simpa [w] using congrFun h0 (Sum.inr ())
    have hpos := h.dotProduct_mulVec_pos hw
    rw [star_trivial] at hpos
    have hsq := dotProduct_blockBorder_mulVec_eq_add_sq hsymm hdet u s (-(A₁₁⁻¹ *ᵥ u)) 1
    simp only [one_smul, neg_add_cancel, mulVec_zero, dotProduct_zero, one_pow, one_mul,
      zero_add] at hsq
    exact ⟨hA₁₁, hsq ▸ hpos⟩
  · rintro ⟨hA₁₁, hv⟩
    have hsymm : A₁₁.IsSymm := isHermitian_iff_isSymm.mp hA₁₁.isHermitian
    have hdet : IsUnit A₁₁.det := (isUnit_iff_isUnit_det A₁₁).mp hA₁₁.isUnit
    refine PosDef.of_dotProduct_mulVec_pos
      ((isHermitian_blockBorder_iff_of_trivialStar A₁₁ u s).mpr hA₁₁.isHermitian) fun w hw ↦ ?_
    rw [star_trivial]
    have hdecomp : w = Sum.elim (w ∘ Sum.inl) (fun _ ↦ w (Sum.inr ())) := by ext (i | _) <;> rfl
    rw [hdecomp, dotProduct_blockBorder_mulVec_eq_add_sq hsymm hdet]
    by_cases hc : w (Sum.inr ()) = 0
    · have hx : w ∘ Sum.inl ≠ 0 := fun hx0 ↦ hw <| by
        ext (i | _)
        · exact congrFun hx0 i
        · exact hc
      simpa [hc, star_trivial] using hA₁₁.dotProduct_mulVec_pos hx
    · have h1 : 0 ≤ (w ∘ Sum.inl + w (Sum.inr ()) • (A₁₁⁻¹ *ᵥ u)) ⬝ᵥ
          (A₁₁ *ᵥ (w ∘ Sum.inl + w (Sum.inr ()) • (A₁₁⁻¹ *ᵥ u))) := by
        simpa [star_trivial] using
          hA₁₁.posSemidef.dotProduct_mulVec_nonneg (w ∘ Sum.inl + w (Sum.inr ()) • (A₁₁⁻¹ *ᵥ u))
      exact add_pos_of_nonneg_of_pos h1 (mul_pos (sq_pos_of_ne_zero hc) hv)

/-- Schur-parametrized positive definiteness characterization:
`(blockBorder A₁₁ u (v + u ⬝ᵥ (A₁₁⁻¹ *ᵥ u))).PosDef ↔ A₁₁.PosDef ∧ 0 < v`. -/
theorem posDef_blockBorder_schur_iff [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [StarRing R] [TrivialStar R] {A₁₁ : Matrix m m R} {u : m → R} {v : R} :
    (blockBorder A₁₁ u (v + u ⬝ᵥ (A₁₁⁻¹ *ᵥ u))).PosDef ↔ A₁₁.PosDef ∧ 0 < v := by
  rw [posDef_blockBorder_iff, schurComplementScalar_add_dotProduct]

/-- When `A₁₁.PosDef`, `blockBorder A₁₁ u s` is positive semidefinite iff
`0 ≤ schurComplementScalar A₁₁ u s`. -/
theorem posSemidef_blockBorder_iff_of_posDef [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [TrivialStar R] {A₁₁ : Matrix m m R} (hA₁₁ : A₁₁.PosDef)
    (u : m → R) (s : R) :
    (blockBorder A₁₁ u s).PosSemidef ↔ 0 ≤ schurComplementScalar A₁₁ u s := by
  let _ : Invertible A₁₁ := hA₁₁.isUnit.invertible
  have hblk : blockBorder A₁₁ u s =
      fromBlocks A₁₁ (replicateCol Unit u) (replicateCol Unit u)ᴴ (of fun _ _ ↦ s) := by
    simp [blockBorder_def]
  rw [hblk, PosDef.fromBlocks₁₁ _ _ hA₁₁, conjTranspose_replicateCol, star_trivial,
    blockBorder_schurComplement_matrix]
  refine ⟨fun h ↦ by simpa using h.diag_nonneg (i := ()), fun hs ↦ ?_⟩
  refine .of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr (by ext _ _; rfl)) fun x ↦ ?_
  simpa [dotProduct, mulVec, Fintype.sum_unique, mul_assoc] using
    star_left_conjugate_nonneg hs (x ())

end PosDefAndPosSemidef

section SchurNonneg

variable {m R : Type*} [Fintype m]

/-- Generalized positive-semidefinite Schur complement bound for a possibly singular leading block
`A₁₁` admitting a symmetric outer inverse `P` with `P * A₁₁ * P = P`. -/
theorem schurComplementScalar_nonneg_of_posSemidef [Field R] [PartialOrder R] [StarRing R]
    [TrivialStar R] {A₁₁ P : Matrix m m R} {u : m → R} {s : R}
    (hM : (blockBorder A₁₁ u s).PosSemidef) (hP : P.IsHermitian) (hPAP : P * A₁₁ * P = P) :
    0 ≤ s - u ⬝ᵥ (P *ᵥ u) := by
  have hblk : blockBorder A₁₁ u s =
      fromBlocks A₁₁ (replicateCol Unit u) (replicateCol Unit u)ᴴ (of fun _ _ ↦ s) := by
    simp [blockBorder_def]
  rw [hblk] at hM
  have hdiag := (Matrix.PosSemidef.schur_complement₁₁ hM hP hPAP).diag_nonneg (i := ())
  rw [Matrix.sub_apply, of_apply, conjTranspose_replicateCol, star_trivial, Matrix.mul_assoc,
    ← replicateCol_mulVec, replicateRow_mul_replicateCol_apply] at hdiag
  exact hdiag

end SchurNonneg

section BlockBorderInverse

variable {m R : Type*} [Fintype m] [DecidableEq m]

/-- Explicit block inverse of `blockBorder A₁₁ u (v + u ⬝ᵥ (A₁₁⁻¹ *ᵥ u))` for invertible `A₁₁`
and nonzero Schur complement `v`. -/
def blockBorderInv [CommRing R] [Inv R] (A₁₁ : Matrix m m R) (u : m → R) (v : R) :
    Matrix (m ⊕ Unit) (m ⊕ Unit) R :=
  fromBlocks (A₁₁⁻¹ + v⁻¹ • vecMulVec (A₁₁⁻¹ *ᵥ u) (A₁₁ᵀ⁻¹ *ᵥ u))
    (replicateCol Unit (-(v⁻¹ • (A₁₁⁻¹ *ᵥ u))))
    (replicateRow Unit (-(v⁻¹ • (A₁₁ᵀ⁻¹ *ᵥ u)))) (of fun _ _ ↦ v⁻¹)

/-- Definitional equation for `Matrix.blockBorderInv`. -/
theorem blockBorderInv_def [CommRing R] [Inv R] (A₁₁ : Matrix m m R) (u : m → R) (v : R) :
    blockBorderInv A₁₁ u v =
      fromBlocks (A₁₁⁻¹ + v⁻¹ • vecMulVec (A₁₁⁻¹ *ᵥ u) (A₁₁ᵀ⁻¹ *ᵥ u))
        (replicateCol Unit (-(v⁻¹ • (A₁₁⁻¹ *ᵥ u))))
        (replicateRow Unit (-(v⁻¹ • (A₁₁ᵀ⁻¹ *ᵥ u)))) (of fun _ _ ↦ v⁻¹) := rfl

/-- When `A₁₁` is symmetric, `blockBorderInv A₁₁ u v` collapses to a `blockBorder`. -/
theorem blockBorderInv_eq_blockBorder_of_isSymm [CommRing R] [Inv R] {A₁₁ : Matrix m m R}
    (hA : A₁₁.IsSymm) (u : m → R) (v : R) :
    blockBorderInv A₁₁ u v =
      blockBorder (A₁₁⁻¹ + v⁻¹ • vecMulVec (A₁₁⁻¹ *ᵥ u) (A₁₁⁻¹ *ᵥ u))
        (-(v⁻¹ • (A₁₁⁻¹ *ᵥ u))) v⁻¹ := by simp [blockBorderInv_def, blockBorder_def, hA.eq]

/-- Right-inverse identity for `blockBorder` and `blockBorderInv` over any field. -/
theorem blockBorder_mul_blockBorderInv [Field R] {A₁₁ : Matrix m m R}
    (hdet : IsUnit A₁₁.det) (u : m → R) {v : R} (hv : v ≠ 0) :
    blockBorder A₁₁ u (v + u ⬝ᵥ (A₁₁⁻¹ *ᵥ u)) * blockBorderInv A₁₁ u v = 1 := by
  rw [blockBorder_def, blockBorderInv_def, fromBlocks_multiply]
  have hmul : A₁₁ * A₁₁⁻¹ = 1 := mul_nonsing_inv _ hdet
  have hAu : A₁₁ *ᵥ (A₁₁⁻¹ *ᵥ u) = u := by rw [mulVec_mulVec, hmul, one_mulVec]
  have huA : u ᵥ* A₁₁⁻¹ = A₁₁ᵀ⁻¹ *ᵥ u := by rw [← mulVec_transpose, transpose_nonsing_inv]
  have h11 : A₁₁ * (A₁₁⁻¹ + v⁻¹ • vecMulVec (A₁₁⁻¹ *ᵥ u) (A₁₁ᵀ⁻¹ *ᵥ u)) +
      replicateCol Unit u * replicateRow Unit (-(v⁻¹ • (A₁₁ᵀ⁻¹ *ᵥ u))) = 1 := by
    rw [Matrix.mul_add, hmul, Matrix.mul_smul, mul_vecMulVec, hAu,
      show -(v⁻¹ • (A₁₁ᵀ⁻¹ *ᵥ u)) = (-v⁻¹) • (A₁₁ᵀ⁻¹ *ᵥ u) by simp, replicateRow_smul,
      Matrix.mul_smul, ← vecMulVec_eq Unit, add_assoc, ← add_smul, add_neg_cancel, zero_smul,
      add_zero]
  have h12 : A₁₁ * replicateCol Unit (-(v⁻¹ • (A₁₁⁻¹ *ᵥ u))) +
      replicateCol Unit u * (of fun _ _ ↦ v⁻¹) = 0 := by
    ext i _
    rw [Matrix.add_apply, ← replicateCol_mulVec, mulVec_neg, mulVec_smul, hAu, replicateCol_apply,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_unique,
      replicateCol_apply, of_apply, Matrix.zero_apply, mul_comm (u i) v⁻¹, neg_add_cancel]
  have h21 : replicateRow Unit u * (A₁₁⁻¹ + v⁻¹ • vecMulVec (A₁₁⁻¹ *ᵥ u) (A₁₁ᵀ⁻¹ *ᵥ u)) +
      (of fun _ _ ↦ v + u ⬝ᵥ (A₁₁⁻¹ *ᵥ u)) * replicateRow Unit (-(v⁻¹ • (A₁₁ᵀ⁻¹ *ᵥ u))) = 0 := by
    ext _ j
    have hrow : (replicateRow Unit u * A₁₁⁻¹) () j = (A₁₁ᵀ⁻¹ *ᵥ u) j := by
      rw [← replicateRow_vecMul, replicateRow_apply, huA]
    have hrow2 : (replicateRow Unit u * vecMulVec (A₁₁⁻¹ *ᵥ u) (A₁₁ᵀ⁻¹ *ᵥ u)) () j =
        (u ⬝ᵥ (A₁₁⁻¹ *ᵥ u)) * (A₁₁ᵀ⁻¹ *ᵥ u) j := by
      rw [Matrix.mul_apply]
      simp only [replicateRow_apply, vecMulVec_apply, ← mul_assoc, ← Finset.sum_mul, dotProduct]
    rw [Matrix.add_apply, Matrix.mul_add, Matrix.add_apply, Matrix.mul_smul, Matrix.smul_apply,
      smul_eq_mul, hrow, hrow2, Matrix.mul_apply, Fintype.sum_unique, of_apply,
      replicateRow_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.zero_apply,
      show (v + u ⬝ᵥ (A₁₁⁻¹ *ᵥ u)) * -(v⁻¹ * (A₁₁ᵀ⁻¹ *ᵥ u) j) =
        -(v * v⁻¹) * (A₁₁ᵀ⁻¹ *ᵥ u) j - v⁻¹ * ((u ⬝ᵥ (A₁₁⁻¹ *ᵥ u)) * (A₁₁ᵀ⁻¹ *ᵥ u) j) by ring,
      mul_inv_cancel₀ hv]
    ring
  have h22 : replicateRow Unit u * replicateCol Unit (-(v⁻¹ • (A₁₁⁻¹ *ᵥ u))) +
      (of fun _ _ ↦ v + u ⬝ᵥ (A₁₁⁻¹ *ᵥ u)) * (of fun _ _ ↦ v⁻¹) = 1 := by
    ext _ _
    rw [Matrix.add_apply, replicateRow_mul_replicateCol_apply, dotProduct_neg, dotProduct_smul,
      smul_eq_mul, Matrix.mul_apply, Fintype.sum_unique, of_apply, of_apply, Matrix.one_apply_eq,
      add_mul, mul_inv_cancel₀ hv]
    ring
  rw [h11, h12, h21, h22, fromBlocks_one]

/-- Left-inverse identity for `blockBorderInv` and `blockBorder` over any field. -/
theorem blockBorderInv_mul_blockBorder [Field R] {A₁₁ : Matrix m m R}
    (hdet : IsUnit A₁₁.det) (u : m → R) {v : R} (hv : v ≠ 0) :
    blockBorderInv A₁₁ u v * blockBorder A₁₁ u (v + u ⬝ᵥ (A₁₁⁻¹ *ᵥ u)) = 1 :=
  mul_eq_one_comm.mp (blockBorder_mul_blockBorderInv hdet u hv)

/-- Explicit Schur-parametrized matrix inverse formula for `blockBorder`. -/
theorem inv_blockBorder_schur [Field R] {A₁₁ : Matrix m m R} (hdet : IsUnit A₁₁.det)
    (u : m → R) {v : R} (hv : v ≠ 0) :
    (blockBorder A₁₁ u (v + u ⬝ᵥ (A₁₁⁻¹ *ᵥ u)))⁻¹ = blockBorderInv A₁₁ u v :=
  inv_eq_right_inv (blockBorder_mul_blockBorderInv hdet u hv)

/-- Symmetric specialization of `Matrix.inv_blockBorder_schur`. -/
theorem inv_blockBorder_schur_of_isSymm [Field R] {A₁₁ : Matrix m m R} (hA : A₁₁.IsSymm)
    (hdet : IsUnit A₁₁.det) (u : m → R) {v : R} (hv : v ≠ 0) :
    (blockBorder A₁₁ u (v + u ⬝ᵥ (A₁₁⁻¹ *ᵥ u)))⁻¹ =
      blockBorder (A₁₁⁻¹ + v⁻¹ • vecMulVec (A₁₁⁻¹ *ᵥ u) (A₁₁⁻¹ *ᵥ u))
        (-(v⁻¹ • (A₁₁⁻¹ *ᵥ u))) v⁻¹ := by
  rw [inv_blockBorder_schur hdet u hv, blockBorderInv_eq_blockBorder_of_isSymm hA u v]

/-- Inverse of `blockBorder A₁₁ u s` directly in terms of `schurComplementScalar A₁₁ u s`. -/
theorem inv_blockBorder_of_isSymm [Field R] {A₁₁ : Matrix m m R} (hA : A₁₁.IsSymm)
    (hdet : IsUnit A₁₁.det) (u : m → R) {s : R} (hs : schurComplementScalar A₁₁ u s ≠ 0) :
    (blockBorder A₁₁ u s)⁻¹ =
      blockBorder
        (A₁₁⁻¹ + (schurComplementScalar A₁₁ u s)⁻¹ • vecMulVec (A₁₁⁻¹ *ᵥ u) (A₁₁⁻¹ *ᵥ u))
        (-((schurComplementScalar A₁₁ u s)⁻¹ • (A₁₁⁻¹ *ᵥ u)))
        (schurComplementScalar A₁₁ u s)⁻¹ := by
  simpa [schurComplementScalar_def] using inv_blockBorder_schur_of_isSymm hA hdet u hs

end BlockBorderInverse

section BlockBorderTrace

variable {m R : Type*} [Fintype m]

/-- Trace of a block-bordered matrix splits as `A₁₁.trace + s`. -/
@[simp] theorem trace_blockBorder [AddCommMonoid R] (A₁₁ : Matrix m m R) (u : m → R) (s : R) :
    (blockBorder A₁₁ u s).trace = A₁₁.trace + s := by
  simp [trace, diag, blockBorder_def, Fintype.sum_sum_type]

/-- Trace of a product of two block-bordered matrices. -/
theorem trace_blockBorder_mul [CommSemiring R] (A₁₁ B₁₁ : Matrix m m R) (u v : m → R) (s t : R) :
    (blockBorder A₁₁ u s * blockBorder B₁₁ v t).trace =
      (A₁₁ * B₁₁).trace + 2 * (u ⬝ᵥ v) + s * t := by
  rw [blockBorder_def, blockBorder_def, fromBlocks_multiply]
  simp only [trace, diag, fromBlocks_apply₁₁, fromBlocks_apply₂₂, Matrix.add_apply,
    Fintype.sum_sum_type, Finset.sum_add_distrib, Fintype.sum_unique]
  have h12 : ∑ i : m, (replicateCol Unit u * replicateRow Unit v) i i = u ⬝ᵥ v := by
    rw [← vecMulVec_eq Unit, ← trace_vecMulVec u v]; rfl
  have h21 : (replicateRow Unit u * replicateCol Unit v) () () = u ⬝ᵥ v :=
    replicateRow_mul_replicateCol_apply u v () ()
  rw [h12, h21]; simp only [Matrix.mul_apply, of_apply, Fintype.sum_unique]; ring

/-- Trace of a Schur-parametrized block-bordered matrix. -/
theorem trace_blockBorder_schur [DecidableEq m] [CommRing R] (A₁₁ : Matrix m m R) (u : m → R)
    (v : R) :
    (blockBorder A₁₁ u (v + u ⬝ᵥ (A₁₁⁻¹ *ᵥ u))).trace = A₁₁.trace + u ⬝ᵥ (A₁₁⁻¹ *ᵥ u) + v := by
  rw [trace_blockBorder]; ring

end BlockBorderTrace

section SchurQuadResidual

variable {m R : Type*} [Fintype m] [DecidableEq m]

/-- The quadratic Schur residual
`u ⬝ᵥ ((A₁₁⁻¹ * S₁₁ * A₁₁⁻¹) *ᵥ u) - 2 * (s₁₂ ⬝ᵥ (A₁₁⁻¹ *ᵥ u)) + s₂₂`. -/
def schurQuadResidual [CommRing R] (S₁₁ : Matrix m m R) (s₁₂ : m → R) (s₂₂ : R)
    (A₁₁ : Matrix m m R) (u : m → R) : R :=
  u ⬝ᵥ ((A₁₁⁻¹ * S₁₁ * A₁₁⁻¹) *ᵥ u) - 2 * (s₁₂ ⬝ᵥ (A₁₁⁻¹ *ᵥ u)) + s₂₂

/-- Definitional equation for `Matrix.schurQuadResidual`. -/
theorem schurQuadResidual_def [CommRing R] (S₁₁ : Matrix m m R) (s₁₂ : m → R) (s₂₂ : R)
    (A₁₁ : Matrix m m R) (u : m → R) :
    schurQuadResidual S₁₁ s₁₂ s₂₂ A₁₁ u =
      u ⬝ᵥ ((A₁₁⁻¹ * S₁₁ * A₁₁⁻¹) *ᵥ u) - 2 * (s₁₂ ⬝ᵥ (A₁₁⁻¹ *ᵥ u)) + s₂₂ := rfl

@[simp] theorem schurQuadResidual_zero_left [CommRing R] (S₁₁ : Matrix m m R) (s₁₂ : m → R)
    (s₂₂ : R) (A₁₁ : Matrix m m R) : schurQuadResidual S₁₁ s₁₂ s₂₂ A₁₁ 0 = s₂₂ := by
  simp [schurQuadResidual]

@[simp] theorem schurQuadResidual_add_right [CommRing R] (S₁₁ : Matrix m m R) (s₁₂ : m → R)
    (s₂₂ t : R) (A₁₁ : Matrix m m R) (u : m → R) :
    schurQuadResidual S₁₁ s₁₂ (s₂₂ + t) A₁₁ u = schurQuadResidual S₁₁ s₁₂ s₂₂ A₁₁ u + t := by
  simp only [schurQuadResidual]; ring

private theorem dotProduct_inv_mul_inv_mulVec [CommRing R] (S₁₁ : Matrix m m R)
    {A₁₁ : Matrix m m R} (hA : A₁₁.IsSymm) (u : m → R) :
    u ⬝ᵥ ((A₁₁⁻¹ * S₁₁ * A₁₁⁻¹) *ᵥ u) = (A₁₁⁻¹ *ᵥ u) ⬝ᵥ (S₁₁ *ᵥ (A₁₁⁻¹ *ᵥ u)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    transpose_nonsing_inv, hA.eq, ← mulVec_mulVec]

/-- Evaluating the quadratic form of `blockBorder S₁₁ s₁₂ s₂₂` at
`Sum.elim (-(A₁₁⁻¹ *ᵥ u)) (fun _ ↦ 1)` yields `schurQuadResidual S₁₁ s₁₂ s₂₂ A₁₁ u` whenever
`A₁₁.IsSymm`. -/
theorem schurQuadResidual_eq_dotProduct_blockBorder [CommRing R] (S₁₁ : Matrix m m R)
    (s₁₂ : m → R) (s₂₂ : R) {A₁₁ : Matrix m m R} (hA : A₁₁.IsSymm) (u : m → R) :
    schurQuadResidual S₁₁ s₁₂ s₂₂ A₁₁ u =
      Sum.elim (-(A₁₁⁻¹ *ᵥ u)) (fun _ ↦ 1) ⬝ᵥ
        blockBorder S₁₁ s₁₂ s₂₂ *ᵥ Sum.elim (-(A₁₁⁻¹ *ᵥ u)) (fun _ ↦ 1) := by
  rw [dotProduct_blockBorder_mulVec, schurQuadResidual_def, dotProduct_inv_mul_inv_mulVec S₁₁ hA u,
    mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_neg]
  ring

/-- Trace pairing of `blockBorder S₁₁ s₁₂ s₂₂` against the inverse of a symmetric
Schur-parametrized bordered matrix `blockBorder A₁₁ u (v + u ⬝ᵥ (A₁₁⁻¹ *ᵥ u))`. -/
theorem trace_blockBorder_mul_inv_schur [Field R] (S₁₁ : Matrix m m R) (s₁₂ : m → R) (s₂₂ : R)
    {A₁₁ : Matrix m m R} (hA : A₁₁.IsSymm) (hdet : IsUnit A₁₁.det) (u : m → R) {v : R}
    (hv : v ≠ 0) :
    (blockBorder S₁₁ s₁₂ s₂₂ * (blockBorder A₁₁ u (v + u ⬝ᵥ (A₁₁⁻¹ *ᵥ u)))⁻¹).trace =
      (S₁₁ * A₁₁⁻¹).trace + v⁻¹ * schurQuadResidual S₁₁ s₁₂ s₂₂ A₁₁ u := by
  rw [inv_blockBorder_schur_of_isSymm hA hdet u hv, trace_blockBorder_mul]
  have htr : (S₁₁ * (A₁₁⁻¹ + v⁻¹ • vecMulVec (A₁₁⁻¹ *ᵥ u) (A₁₁⁻¹ *ᵥ u))).trace =
      (S₁₁ * A₁₁⁻¹).trace + v⁻¹ * (u ⬝ᵥ ((A₁₁⁻¹ * S₁₁ * A₁₁⁻¹) *ᵥ u)) := by
    rw [Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul, mul_vecMulVec, trace_vecMulVec,
      dotProduct_comm, dotProduct_inv_mul_inv_mulVec S₁₁ hA u, smul_eq_mul]
  rw [htr, dotProduct_neg, dotProduct_smul, smul_eq_mul, schurQuadResidual_def]; ring

/-- Nonnegativity of `schurQuadResidual` when `(blockBorder S₁₁ s₁₂ s₂₂).PosSemidef` and
`A₁₁.IsSymm`. -/
theorem schurQuadResidual_nonneg_of_posSemidef [CommRing R] [PartialOrder R] [StarRing R]
    [TrivialStar R] {S₁₁ : Matrix m m R} {s₁₂ : m → R} {s₂₂ : R}
    (hS : (blockBorder S₁₁ s₁₂ s₂₂).PosSemidef) {A₁₁ : Matrix m m R} (hA : A₁₁.IsSymm)
    (u : m → R) : 0 ≤ schurQuadResidual S₁₁ s₁₂ s₂₂ A₁₁ u := by
  rw [schurQuadResidual_eq_dotProduct_blockBorder S₁₁ s₁₂ s₂₂ hA u]
  simpa [star_trivial] using hS.dotProduct_mulVec_nonneg (Sum.elim (-(A₁₁⁻¹ *ᵥ u)) (fun _ ↦ 1))

/-- Strict positivity of `schurQuadResidual` when `(blockBorder S₁₁ s₁₂ s₂₂).PosDef` and
`A₁₁.IsSymm`, for every `u` without invertibility assumptions on `A₁₁`. -/
theorem schurQuadResidual_pos_of_posDef [CommRing R] [PartialOrder R] [StarRing R]
    [TrivialStar R] [Nontrivial R] {S₁₁ : Matrix m m R} {s₁₂ : m → R} {s₂₂ : R}
    (hS : (blockBorder S₁₁ s₁₂ s₂₂).PosDef) {A₁₁ : Matrix m m R} (hA : A₁₁.IsSymm)
    (u : m → R) : 0 < schurQuadResidual S₁₁ s₁₂ s₂₂ A₁₁ u := by
  rw [schurQuadResidual_eq_dotProduct_blockBorder S₁₁ s₁₂ s₂₂ hA u]
  let w : m ⊕ Unit → R := Sum.elim (-(A₁₁⁻¹ *ᵥ u)) (fun _ ↦ 1)
  have hw : w ≠ 0 := fun h0 ↦ by simpa [w] using congrFun h0 (Sum.inr ())
  simpa [w, star_trivial] using hS.dotProduct_mulVec_pos hw

end SchurQuadResidual

/-! ### 2. Column permutation transport and `TauCeti.symmetricLebesgue` disintegration -/

section ColumnPermutation

/-- The transposition swapping coordinate `k : Fin (m + 1)` with `Fin.last m`. -/
def columnLastPerm {m : ℕ} (k : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.swap k (Fin.last m)

/-- Definitional equation for `Matrix.columnLastPerm`. -/
theorem columnLastPerm_def {m : ℕ} (k : Fin (m + 1)) :
    columnLastPerm k = Equiv.swap k (Fin.last m) := rfl

@[simp] theorem columnLastPerm_apply_self {m : ℕ} (k : Fin (m + 1)) :
    columnLastPerm k k = Fin.last m := Equiv.swap_apply_left k (Fin.last m)

@[simp] theorem columnLastPerm_apply_last {m : ℕ} (k : Fin (m + 1)) :
    columnLastPerm k (Fin.last m) = k := Equiv.swap_apply_right k (Fin.last m)

@[simp] theorem columnLastPerm_symm {m : ℕ} (k : Fin (m + 1)) :
    (columnLastPerm k).symm = columnLastPerm k := Equiv.symm_swap k (Fin.last m)

@[simp] theorem columnLastPerm_inv {m : ℕ} (k : Fin (m + 1)) :
    (columnLastPerm k)⁻¹ = columnLastPerm k := Equiv.symm_swap k (Fin.last m)

theorem columnLastPerm_involutive {m : ℕ} (k : Fin (m + 1)) :
    Function.Involutive (columnLastPerm k) := fun i ↦ Equiv.swap_apply_self k (Fin.last m) i

@[simp] theorem columnLastPerm_apply_apply {m : ℕ} (k i : Fin (m + 1)) :
    columnLastPerm k (columnLastPerm k i) = i := columnLastPerm_involutive k i

end ColumnPermutation

section SchurBorderVector

variable {m R : Type*} [Fintype m] [DecidableEq m]

/-- The Schur border shear `(u, s) ↦ (u, s - u ⬝ᵥ (A₁₁⁻¹ *ᵥ u))` on `(m → R) × R`. -/
def schurBorderEquiv [CommRing R] (A₁₁ : Matrix m m R) : (m → R) × R ≃ (m → R) × R where
  toFun p := (p.1, p.2 - p.1 ⬝ᵥ (A₁₁⁻¹ *ᵥ p.1))
  invFun p := (p.1, p.2 + p.1 ⬝ᵥ (A₁₁⁻¹ *ᵥ p.1))
  left_inv p := by simp [sub_add_cancel]
  right_inv p := by simp [add_sub_cancel_right]

@[simp] theorem schurBorderEquiv_apply [CommRing R] (A₁₁ : Matrix m m R) (u : m → R) (s : R) :
    schurBorderEquiv A₁₁ (u, s) = (u, s - u ⬝ᵥ (A₁₁⁻¹ *ᵥ u)) := rfl

@[simp] theorem schurBorderEquiv_symm_apply [CommRing R] (A₁₁ : Matrix m m R) (u : m → R) (v : R) :
    (schurBorderEquiv A₁₁).symm (u, v) = (u, v + u ⬝ᵥ (A₁₁⁻¹ *ᵥ u)) := rfl

/-- The Schur border shear preserves product Lebesgue measure on `(m → ℝ) × ℝ`. -/
theorem measurePreserving_schurBorderEquiv (A₁₁ : Matrix m m ℝ) :
    MeasurePreserving (schurBorderEquiv A₁₁) (volume.prod volume) (volume.prod volume) := by
  have hq : Measurable fun u : m → ℝ ↦ u ⬝ᵥ (A₁₁⁻¹ *ᵥ u) := by
    simp only [dotProduct, mulVec]
    exact Finset.measurable_sum _ fun i _ ↦ (continuous_apply i).measurable.mul
      (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (continuous_apply j).measurable)
  exact (MeasurePreserving.id (volume : Measure (m → ℝ))).skew_product
    (measurable_snd.sub (hq.comp measurable_fst))
    (Filter.Eventually.of_forall fun u ↦
      (measurePreserving_sub_right volume (u ⬝ᵥ (A₁₁⁻¹ *ᵥ u))).map_eq)

end SchurBorderVector

end Matrix

namespace PaperLib.LinearAlgebra.Matrix

/-- Lift of `σ.permMatrix ℝ` to `Matrix.GeneralLinearGroup (Fin p) ℝ`. -/
def permMatrixGL {p : ℕ} (σ : Equiv.Perm (Fin p)) : Matrix.GeneralLinearGroup (Fin p) ℝ where
  val := σ.permMatrix ℝ
  inv := σ⁻¹.permMatrix ℝ
  val_inv := by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  inv_val := by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

@[simp] theorem coe_permMatrixGL {p : ℕ} (σ : Equiv.Perm (Fin p)) :
    (permMatrixGL σ : Matrix (Fin p) (Fin p) ℝ) = σ.permMatrix ℝ := rfl

end PaperLib.LinearAlgebra.Matrix

namespace TauCeti

section PermCongruence

open PaperLib.LinearAlgebra.Matrix (permMatrixGL coe_permMatrixGL)

/-- Permutation congruence on the symmetric subspace as a continuous linear automorphism. -/
def symmetricPermCongruence {p : ℕ} (σ : Equiv.Perm (Fin p)) :
    selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ≃L[ℝ]
      selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) :=
  Matrix.GeneralLinearGroup.symmetricCongruence (permMatrixGL σ)

@[simp] theorem coe_symmetricPermCongruence_apply {p : ℕ} (σ : Equiv.Perm (Fin p))
    (A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    (symmetricPermCongruence σ A : Matrix (Fin p) (Fin p) ℝ) =
      (A : Matrix (Fin p) (Fin p) ℝ).submatrix σ σ := by
  rw [symmetricPermCongruence, Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply,
    coe_permMatrixGL, ← Matrix.coe_symmetricCongruenceLinearMap_apply,
    Matrix.coe_symmetricCongruenceLinearMap_permMatrix_apply]

@[simp] theorem symmetricPermCongruence_symm {p : ℕ} (σ : Equiv.Perm (Fin p)) :
    (symmetricPermCongruence σ).symm = symmetricPermCongruence σ⁻¹ := by
  have hinv : (permMatrixGL σ)⁻¹ = permMatrixGL σ⁻¹ := Units.ext rfl
  rw [symmetricPermCongruence, Matrix.GeneralLinearGroup.symmetricCongruence_symm, hinv]; rfl

/-- Simultaneous row-column permutation preserves `TauCeti.symmetricLebesgue p`. -/
theorem measurePreserving_symmetricPermCongruence {p : ℕ} (σ : Equiv.Perm (Fin p)) :
    MeasurePreserving (symmetricPermCongruence σ) (symmetricLebesgue p) (symmetricLebesgue p) := by
  refine ⟨(symmetricPermCongruence σ).continuous.measurable, ?_⟩
  have hmap := Matrix.GeneralLinearGroup.map_symmetricCongruence_symmetricLebesgue (permMatrixGL σ)
  have hdet : |(Matrix.det (permMatrixGL σ : Matrix (Fin p) (Fin p) ℝ))| = 1 := by
    rw [coe_permMatrixGL, Matrix.det_permutation]
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  rwa [hdet, ENNReal.ofReal_one, one_pow, inv_one, one_smul] at hmap

/-- `Matrix.symmetricCongruenceLinearMap (σ.permMatrix ℝ)` preserves `TauCeti.symmetricLebesgue p`.
-/
theorem measurePreserving_submatrix_perm_symmetricLebesgue {p : ℕ} (σ : Equiv.Perm (Fin p)) :
    MeasurePreserving (Matrix.symmetricCongruenceLinearMap (σ.permMatrix ℝ))
      (symmetricLebesgue p) (symmetricLebesgue p) := by
  have hfn : ⇑(Matrix.symmetricCongruenceLinearMap (σ.permMatrix ℝ)) =
      ⇑(symmetricPermCongruence σ) := by
    funext A
    exact Subtype.ext <| by
      rw [Matrix.coe_symmetricCongruenceLinearMap_permMatrix_apply,
        coe_symmetricPermCongruence_apply]
  rw [hfn]; exact measurePreserving_symmetricPermCongruence σ

end PermCongruence

section BorderDisintegration

/-- Equivalence `Fin m ⊕ Unit ≃ Fin (m + 1)` identifying `Sum.inr ()` with `Fin.last m`. -/
def finSumUnitEquiv (m : ℕ) : Fin m ⊕ Unit ≃ Fin (m + 1) where
  toFun := Sum.elim Fin.castSucc fun _ ↦ Fin.last m
  invFun := Fin.lastCases (Sum.inr ()) Sum.inl
  left_inv x := by rcases x with i | ⟨⟩ <;> simp
  right_inv i := by induction i using Fin.lastCases <;> simp

@[simp] theorem finSumUnitEquiv_inl {m : ℕ} (i : Fin m) :
    finSumUnitEquiv m (Sum.inl i) = i.castSucc := rfl

@[simp] theorem finSumUnitEquiv_inr {m : ℕ} (u : Unit) :
    finSumUnitEquiv m (Sum.inr u) = Fin.last m := rfl

@[simp] theorem finSumUnitEquiv_symm_castSucc {m : ℕ} (i : Fin m) :
    (finSumUnitEquiv m).symm i.castSucc = Sum.inl i := by simp [finSumUnitEquiv]

@[simp] theorem finSumUnitEquiv_symm_last (m : ℕ) :
    (finSumUnitEquiv m).symm (Fin.last m) = Sum.inr () := by simp [finSumUnitEquiv]

/-- Partition of `upperTriangle (m + 1)` into `upperTriangle m`, off-diagonal last column
`Fin m`, and corner `(Fin.last m, Fin.last m)`. -/
def upperTriangleEquivSum (m : ℕ) : upperTriangle m ⊕ (Fin m ⊕ Unit) ≃ upperTriangle (m + 1) where
  toFun
    | Sum.inl ⟨(i, j), hij⟩ => ⟨(i.castSucc, j.castSucc), Fin.castSucc_le_castSucc_iff.mpr hij⟩
    | Sum.inr (Sum.inl i) => ⟨(i.castSucc, Fin.last m), (Fin.castSucc_lt_last i).le⟩
    | Sum.inr (Sum.inr ()) => ⟨(Fin.last m, Fin.last m), le_rfl⟩
  invFun ij :=
    Fin.lastCases (fun h ↦ Fin.lastCases (fun _ ↦ Sum.inr (Sum.inr ()))
        (fun i' _ ↦ Sum.inr (Sum.inl i')) ij.1.1 h)
      (fun j' h ↦ Fin.lastCases (fun hbad ↦ absurd hbad (not_le.mpr (Fin.castSucc_lt_last j')))
        (fun i' hij' ↦ Sum.inl ⟨(i', j'), Fin.castSucc_le_castSucc_iff.mp hij'⟩) ij.1.1 h)
      ij.1.2 ij.2
  left_inv x := by rcases x with ⟨⟨i, j⟩, hij⟩ | (i | ⟨⟩) <;> simp
  right_inv ij := by
    rcases ij with ⟨⟨i, j⟩, hij⟩
    induction j using Fin.lastCases with
    | last => induction i using Fin.lastCases <;> simp
    | cast j' =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_le.mpr (Fin.castSucc_lt_last j'))
      | cast i' => simp

@[simp] theorem upperTriangleEquivSum_inl {m : ℕ} (ij : upperTriangle m) :
    upperTriangleEquivSum m (Sum.inl ij) =
      ⟨(ij.1.1.castSucc, ij.1.2.castSucc), Fin.castSucc_le_castSucc_iff.mpr ij.2⟩ := rfl

@[simp] theorem upperTriangleEquivSum_inr_inl {m : ℕ} (i : Fin m) :
    upperTriangleEquivSum m (Sum.inr (Sum.inl i)) =
      ⟨(i.castSucc, Fin.last m), (Fin.castSucc_lt_last i).le⟩ := rfl

@[simp] theorem upperTriangleEquivSum_inr_inr (m : ℕ) (u : Unit) :
    upperTriangleEquivSum m (Sum.inr (Sum.inr u)) = ⟨(Fin.last m, Fin.last m), le_rfl⟩ := rfl

/-- Continuous linear equivalence splitting a symmetric `(m + 1) × (m + 1)` matrix into its
leading `m × m` block, last off-diagonal column, and `(last, last)` corner entry. -/
def symmetricBorderEquiv (m : ℕ) :
    selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ≃L[ℝ]
      selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) × ((Fin m → ℝ) × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun A :=
        (⟨(A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).submatrix Fin.castSucc Fin.castSucc,
            Matrix.isHermitian_iff_isSelfAdjoint.mp <| Matrix.isHermitian_iff_isSymm.mpr <|
              (Matrix.isHermitian_iff_isSymm.mp (selfAdjoint.isHermitian_coe A)).submatrix
                Fin.castSucc⟩,
          (fun i ↦ (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i.castSucc (Fin.last m),
            (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (Fin.last m) (Fin.last m)))
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun p :=
        ⟨(Matrix.blockBorder (p.1 : Matrix (Fin m) (Fin m) ℝ) p.2.1 p.2.2).submatrix
            (finSumUnitEquiv m).symm (finSumUnitEquiv m).symm,
          Matrix.isHermitian_iff_isSelfAdjoint.mp <| Matrix.isHermitian_iff_isSymm.mpr <| by
            refine Matrix.IsSymm.submatrix ?_ _
            rw [Matrix.isSymm_blockBorder_iff]
            exact Matrix.isHermitian_iff_isSymm.mp (selfAdjoint.isHermitian_coe p.1)⟩
      left_inv A := by
        refine Subtype.ext ?_; ext i j
        induction i using Fin.lastCases with
        | last =>
          induction j using Fin.lastCases with
          | last => simp
          | cast j' => simp [selfAdjoint.coe_apply_comm A (Fin.last m) j'.castSucc]
        | cast i' => induction j using Fin.lastCases <;> simp
      right_inv p := by rcases p with ⟨A₁₁, u, s⟩; ext i j <;> simp }

@[simp] theorem symmetricBorderEquiv_apply_fst_coe {m : ℕ}
    (A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) :
    ((symmetricBorderEquiv m A).1 : Matrix (Fin m) (Fin m) ℝ) =
      (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).submatrix Fin.castSucc Fin.castSucc := rfl

@[simp] theorem symmetricBorderEquiv_apply_snd_fst {m : ℕ}
    (A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) (i : Fin m) :
    (symmetricBorderEquiv m A).2.1 i =
      (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i.castSucc (Fin.last m) := rfl

@[simp] theorem symmetricBorderEquiv_apply_snd_snd {m : ℕ}
    (A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) :
    (symmetricBorderEquiv m A).2.2 =
      (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (Fin.last m) (Fin.last m) := rfl

@[simp] theorem coe_symmetricBorderEquiv_symm {m : ℕ}
    (A₁₁ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) (u : Fin m → ℝ) (s : ℝ) :
    ((symmetricBorderEquiv m).symm (A₁₁, (u, s)) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) =
      (Matrix.blockBorder (A₁₁ : Matrix (Fin m) (Fin m) ℝ) u s).submatrix
        (finSumUnitEquiv m).symm (finSumUnitEquiv m).symm := rfl

/-- The measurable equivalence induced by `TauCeti.symmetricBorderEquiv`. -/
def symmetricBorderMeasurableEquiv (m : ℕ) :
    selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ≃ᵐ
      selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) × ((Fin m → ℝ) × ℝ) :=
  (symmetricBorderEquiv m).toHomeomorph.toMeasurableEquiv

@[simp] theorem symmetricBorderMeasurableEquiv_coe (m : ℕ) :
    (symmetricBorderMeasurableEquiv m :
        selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) →
          selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) × ((Fin m → ℝ) × ℝ)) =
      symmetricBorderEquiv m := rfl

@[simp] theorem symmetricBorderMeasurableEquiv_symm_coe (m : ℕ) :
    ((symmetricBorderMeasurableEquiv m).symm :
        selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) × ((Fin m → ℝ) × ℝ) →
          selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) =
      (symmetricBorderEquiv m).symm := rfl

/-- **Exact coordinate disintegration of `TauCeti.symmetricLebesgue`**: splitting an `(m + 1) ×
(m + 1)` symmetric matrix into its leading `m × m` block, last off-diagonal column, and corner
entry preserves `symmetricLebesgue` with unit Jacobian. -/
theorem measurePreserving_symmetricBorderEquiv (m : ℕ) :
    MeasurePreserving (symmetricBorderMeasurableEquiv m) (symmetricLebesgue (m + 1))
      ((symmetricLebesgue m).prod (volume.prod volume)) := by
  have h1 := measurePreserving_symmetricCoordinates (m + 1)
  have h2 := (volume_measurePreserving_piCongrLeft (fun _ : upperTriangle (m + 1) ↦ ℝ)
    (upperTriangleEquivSum m)).symm _
  have h3 := measurePreserving_sumPiEquivProdPi (fun _ : upperTriangle m ⊕ (Fin m ⊕ Unit) ↦
    (volume : Measure ℝ))
  have h4 := (measurePreserving_symmetricCoordinates_symm m).prod
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Unit ↦ (volume : Measure ℝ)))
  have h5 := (MeasurePreserving.id (symmetricLebesgue m)).prod
    ((MeasurePreserving.id (volume : Measure (Fin m → ℝ))).prod
      (volume_preserving_funUnique Unit ℝ))
  have hcomp :
      ⇑(symmetricBorderMeasurableEquiv m) =
        (Prod.map id (Prod.map id (MeasurableEquiv.funUnique Unit ℝ))) ∘
          (Prod.map (symmetricCoordinates m).symm
            (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Unit ↦ ℝ))) ∘
            (MeasurableEquiv.sumPiEquivProdPi (fun _ : upperTriangle m ⊕ (Fin m ⊕ Unit) ↦ ℝ)) ∘
              (MeasurableEquiv.piCongrLeft (fun _ : upperTriangle (m + 1) ↦ ℝ)
                (upperTriangleEquivSum m)).symm ∘ symmetricCoordinates (m + 1) := by
    funext A; refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ ?_)
    · ext i j; rcases le_total i j with hij | hji
      · simp [coe_symmetricCoordinates_symm_apply_of_le m _ hij, MeasurableEquiv.piCongrLeft,
          MeasurableEquiv.sumPiEquivProdPi]
      · simp [coe_symmetricCoordinates_symm_apply_of_ge m _ hji, MeasurableEquiv.piCongrLeft,
          MeasurableEquiv.sumPiEquivProdPi, selfAdjoint.coe_apply_comm]
    · funext i; simp [MeasurableEquiv.piCongrLeft, MeasurableEquiv.sumPiEquivProdPi]
    · simp [MeasurableEquiv.piCongrLeft, MeasurableEquiv.sumPiEquivProdPi,
        MeasurableEquiv.funUnique]
  rw [hcomp]; exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

/-- Continuous-linear-equivalence version of `TauCeti.measurePreserving_symmetricBorderEquiv`. -/
theorem measurePreserving_symmetricBorderEquiv_cle (m : ℕ) :
    MeasurePreserving (symmetricBorderEquiv m) (symmetricLebesgue (m + 1))
      ((symmetricLebesgue m).prod (volume.prod volume)) :=
  measurePreserving_symmetricBorderEquiv m

end BorderDisintegration

section SchurShearAndColumnDisintegration

/-- Borel measurability of the border quadratic form `(A₁₁, u, s) ↦ u ⬝ᵥ (A₁₁⁻¹ *ᵥ u)`. -/
theorem measurable_symmetricBorderQuad (m : ℕ) :
    Measurable fun p :
        selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) × ((Fin m → ℝ) × ℝ) ↦
      p.2.1 ⬝ᵥ ((p.1 : Matrix (Fin m) (Fin m) ℝ)⁻¹ *ᵥ p.2.1) := by
  have hinv : Measurable fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
      (A : Matrix (Fin m) (Fin m) ℝ)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact continuous_subtype_val.matrix_det.measurable.inv.smul
      continuous_subtype_val.matrix_adjugate.measurable
  have hu : ∀ i : Fin m, Measurable fun p :
      selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) × ((Fin m → ℝ) × ℝ) ↦ p.2.1 i :=
    fun i ↦ (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  simp only [dotProduct, Matrix.mulVec]
  exact Finset.measurable_sum _ fun i _ ↦ (hu i).mul
    (Finset.measurable_sum _ fun j _ ↦ ((hinv.comp measurable_fst).eval_matrix).mul (hu j))

/-- Full measurable Schur border shear `(A₁₁, u, s) ↦ (A₁₁, u, s - u ⬝ᵥ (A₁₁⁻¹ *ᵥ u))`. -/
def schurBorderShearMeasurableEquiv (m : ℕ) :
    (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) × ((Fin m → ℝ) × ℝ)) ≃ᵐ
      (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) × ((Fin m → ℝ) × ℝ)) where
  toFun p := (p.1, Matrix.schurBorderEquiv (p.1 : Matrix (Fin m) (Fin m) ℝ) p.2)
  invFun p := (p.1, (Matrix.schurBorderEquiv (p.1 : Matrix (Fin m) (Fin m) ℝ)).symm p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_snd.comp measurable_snd).sub (measurable_symmetricBorderQuad m)))
  measurable_invFun := measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_snd.comp measurable_snd).add (measurable_symmetricBorderQuad m)))

@[simp] theorem schurBorderShearMeasurableEquiv_apply_fst {m : ℕ}
    (p : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) × ((Fin m → ℝ) × ℝ)) :
    (schurBorderShearMeasurableEquiv m p).1 = p.1 := rfl

@[simp] theorem schurBorderShearMeasurableEquiv_apply_snd_fst {m : ℕ}
    (p : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) × ((Fin m → ℝ) × ℝ)) :
    (schurBorderShearMeasurableEquiv m p).2.1 = p.2.1 := rfl

@[simp] theorem schurBorderShearMeasurableEquiv_apply_snd_snd {m : ℕ}
    (p : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) × ((Fin m → ℝ) × ℝ)) :
    (schurBorderShearMeasurableEquiv m p).2.2 =
      Matrix.schurComplementScalar (p.1 : Matrix (Fin m) (Fin m) ℝ) p.2.1 p.2.2 := rfl

@[simp] theorem schurBorderShearMeasurableEquiv_symm_apply {m : ℕ}
    (A₁₁ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) (u : Fin m → ℝ) (v : ℝ) :
    (schurBorderShearMeasurableEquiv m).symm (A₁₁, (u, v)) =
      (A₁₁, (u, v + u ⬝ᵥ ((A₁₁ : Matrix (Fin m) (Fin m) ℝ)⁻¹ *ᵥ u))) := rfl

/-- The full Schur border shear preserves `(symmetricLebesgue m).prod (volume.prod volume)`. -/
theorem measurePreserving_schurBorderShear (m : ℕ) :
    MeasurePreserving (schurBorderShearMeasurableEquiv m)
      ((symmetricLebesgue m).prod (volume.prod volume))
      ((symmetricLebesgue m).prod (volume.prod volume)) :=
  (MeasurePreserving.id (symmetricLebesgue m)).skew_product
    (g := fun A₁₁ p ↦ Matrix.schurBorderEquiv (A₁₁ : Matrix (Fin m) (Fin m) ℝ) p)
    (measurable_snd.comp (schurBorderShearMeasurableEquiv m).measurable)
    (Filter.Eventually.of_forall fun A₁₁ ↦
      (Matrix.measurePreserving_schurBorderEquiv (A₁₁ : Matrix (Fin m) (Fin m) ℝ)).map_eq)

/-- Combined column-`k` Schur disintegration on symmetric `(m + 1) × (m + 1)` matrices. -/
def columnSchurDisintegrationEquiv {m : ℕ} (k : Fin (m + 1)) :
    selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ≃ᵐ
      selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) × ((Fin m → ℝ) × ℝ) :=
  ((symmetricPermCongruence (Matrix.columnLastPerm k)).toHomeomorph.toMeasurableEquiv.trans
    (symmetricBorderMeasurableEquiv m)).trans
    (schurBorderShearMeasurableEquiv m)

@[simp] theorem columnSchurDisintegrationEquiv_apply_fst_coe {m : ℕ} (k : Fin (m + 1))
    (A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) :
    ((columnSchurDisintegrationEquiv k A).1 : Matrix (Fin m) (Fin m) ℝ) =
      (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).submatrix
        (fun i ↦ Matrix.columnLastPerm k i.castSucc)
        (fun j ↦ Matrix.columnLastPerm k j.castSucc) := by
  ext i j; simp [columnSchurDisintegrationEquiv]

@[simp] theorem columnSchurDisintegrationEquiv_apply_snd_fst {m : ℕ} (k : Fin (m + 1))
    (A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) (i : Fin m) :
    (columnSchurDisintegrationEquiv k A).2.1 i =
      (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (Matrix.columnLastPerm k i.castSucc) k := by
  simp [columnSchurDisintegrationEquiv]

@[simp] theorem columnSchurDisintegrationEquiv_apply_snd_snd {m : ℕ} (k : Fin (m + 1))
    (A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) :
    (columnSchurDisintegrationEquiv k A).2.2 =
      Matrix.schurComplementScalar
        ((columnSchurDisintegrationEquiv k A).1 : Matrix (Fin m) (Fin m) ℝ)
        (columnSchurDisintegrationEquiv k A).2.1
        ((A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) k k) := by
  simp [columnSchurDisintegrationEquiv]

@[simp] theorem coe_columnSchurDisintegrationEquiv_symm {m : ℕ} (k : Fin (m + 1))
    (A₁₁ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) (u : Fin m → ℝ) (v : ℝ) :
    ((columnSchurDisintegrationEquiv k).symm (A₁₁, (u, v)) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) =
      (Matrix.blockBorder (A₁₁ : Matrix (Fin m) (Fin m) ℝ) u
          (v + u ⬝ᵥ ((A₁₁ : Matrix (Fin m) (Fin m) ℝ)⁻¹ *ᵥ u))).submatrix
        ((finSumUnitEquiv m).symm ∘ Matrix.columnLastPerm k)
        ((finSumUnitEquiv m).symm ∘ Matrix.columnLastPerm k) := by
  change ((symmetricPermCongruence (Matrix.columnLastPerm k)).symm
    ((symmetricBorderEquiv m).symm ((schurBorderShearMeasurableEquiv m).symm (A₁₁, (u, v)))) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) = _
  rw [schurBorderShearMeasurableEquiv_symm_apply, symmetricPermCongruence_symm,
    Matrix.columnLastPerm_inv, coe_symmetricPermCongruence_apply, coe_symmetricBorderEquiv_symm,
    Matrix.submatrix_submatrix]

/-- **Column-`k` Schur disintegration of `TauCeti.symmetricLebesgue (m + 1)`**: transporting
column `k` to the end, splitting off `(A₁₁, u, s)`, and applying the Schur shear preserves
`symmetricLebesgue`. -/
theorem measurePreserving_columnSchurDisintegrationEquiv {m : ℕ} (k : Fin (m + 1)) :
    MeasurePreserving (columnSchurDisintegrationEquiv k) (symmetricLebesgue (m + 1))
      ((symmetricLebesgue m).prod (volume.prod volume)) :=
  (measurePreserving_schurBorderShear m).comp
    ((measurePreserving_symmetricBorderEquiv m).comp
      (measurePreserving_symmetricPermCongruence (Matrix.columnLastPerm k)))

/-- Determinant of the reconstructed symmetric matrix under
`(columnSchurDisintegrationEquiv k).symm` factors as `det A₁₁ * v`. -/
theorem det_coe_columnSchurDisintegrationEquiv_symm {m : ℕ} (k : Fin (m + 1))
    (A₁₁ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ))
    (hdet : IsUnit (A₁₁ : Matrix (Fin m) (Fin m) ℝ).det) (u : Fin m → ℝ) (v : ℝ) :
    ((columnSchurDisintegrationEquiv k).symm (A₁₁, (u, v)) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).det =
      (A₁₁ : Matrix (Fin m) (Fin m) ℝ).det * v := by
  let e : Fin (m + 1) ≃ Fin m ⊕ Unit := (Matrix.columnLastPerm k).trans (finSumUnitEquiv m).symm
  rw [coe_columnSchurDisintegrationEquiv_symm]
  change (Matrix.submatrix _ e e).det = _
  rw [Matrix.det_submatrix_equiv_self e]
  exact Matrix.det_blockBorder_schur hdet u v

/-- Positive definiteness of the reconstructed symmetric matrix under
`(columnSchurDisintegrationEquiv k).symm` holds iff `A₁₁.PosDef` and `0 < v`. -/
theorem posDef_coe_columnSchurDisintegrationEquiv_symm_iff {m : ℕ} (k : Fin (m + 1))
    (A₁₁ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) (u : Fin m → ℝ) (v : ℝ) :
    ((columnSchurDisintegrationEquiv k).symm (A₁₁, (u, v)) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).PosDef ↔
      (A₁₁ : Matrix (Fin m) (Fin m) ℝ).PosDef ∧ 0 < v := by
  let e : Fin (m + 1) ≃ Fin m ⊕ Unit := (Matrix.columnLastPerm k).trans (finSumUnitEquiv m).symm
  rw [coe_columnSchurDisintegrationEquiv_symm]
  change (Matrix.submatrix _ e e).PosDef ↔ _
  have he : e ∘ e.symm = id := funext e.apply_symm_apply
  have hsub : ∀ M : Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) ℝ, (M.submatrix e e).PosDef ↔ M.PosDef :=
    fun M ↦ ⟨fun h ↦ by
        have h' := h.submatrix e.symm.injective
        rwa [Matrix.submatrix_submatrix, he, Matrix.submatrix_id_id] at h',
      fun h ↦ h.submatrix e.injective⟩
  rw [hsub]
  exact Matrix.posDef_blockBorder_schur_iff

end SchurShearAndColumnDisintegration

end TauCeti

namespace Matrix

/-! ### 3. Non-vacuity and sharpness witnesses on `Fin 1 ⊕ Unit` -/

section Witnesses

/-- **Non-vacuity positive-definite witness on `Fin 1 ⊕ Unit`**: `A₁₁ = 1`, `u = 1 / 2`, `s = 1`
gives `schurComplementScalar = 3 / 4 > 0`, `PosDef`, `det = 3 / 4`, and positive Schur residual. -/
theorem exists_posDef_blockBorder_witness :
    ∃ (A₁₁ : Matrix (Fin 1) (Fin 1) ℝ) (u : Fin 1 → ℝ) (s : ℝ),
      A₁₁.PosDef ∧ schurComplementScalar A₁₁ u s = 3 / 4 ∧ (blockBorder A₁₁ u s).PosDef ∧
        (blockBorder A₁₁ u s).det = 3 / 4 ∧ 0 < schurQuadResidual A₁₁ u s A₁₁ u := by
  let A₁₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let u : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let s : ℝ := 1
  have hA₁₁ : A₁₁.PosDef := PosDef.one
  have hschur : schurComplementScalar A₁₁ u s = 3 / 4 := by
    simp only [A₁₁, u, s, schurComplementScalar_def, inv_one, one_mulVec, dotProduct,
      Fintype.sum_unique]; norm_num
  have hpos : (blockBorder A₁₁ u s).PosDef := by
    rw [posDef_blockBorder_iff, hschur]; exact ⟨hA₁₁, by norm_num⟩
  have hdet : (blockBorder A₁₁ u s).det = 3 / 4 := by
    rw [det_blockBorder (by simp [A₁₁]), hschur]; simp [A₁₁]
  have hres : 0 < schurQuadResidual A₁₁ u s A₁₁ u :=
    schurQuadResidual_pos_of_posDef hpos (isHermitian_iff_isSymm.mp hA₁₁.isHermitian) u
  exact ⟨A₁₁, u, s, hA₁₁, hschur, hpos, hdet, hres⟩

/-- **Sharpness witness on `Fin 1 ⊕ Unit`**: `A₁₁ = 1`, `u = 1`, `s = 1` yields
`schurComplementScalar = 0`, positive semidefiniteness with zero determinant, and failure of
positive definiteness. -/
theorem exists_posSemidef_not_posDef_blockBorder_witness :
    ∃ (A₁₁ : Matrix (Fin 1) (Fin 1) ℝ) (u : Fin 1 → ℝ) (s : ℝ),
      A₁₁.PosDef ∧ schurComplementScalar A₁₁ u s = 0 ∧ (blockBorder A₁₁ u s).PosSemidef ∧
        ¬ (blockBorder A₁₁ u s).PosDef ∧ (blockBorder A₁₁ u s).det = 0 := by
  let A₁₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let u : Fin 1 → ℝ := fun _ ↦ 1
  let s : ℝ := 1
  have hA₁₁ : A₁₁.PosDef := PosDef.one
  have hschur : schurComplementScalar A₁₁ u s = 0 := by
    simp [A₁₁, u, s, schurComplementScalar_def, dotProduct]
  have hpsd : (blockBorder A₁₁ u s).PosSemidef := by
    rw [posSemidef_blockBorder_iff_of_posDef hA₁₁, hschur]
  have hnotpd : ¬ (blockBorder A₁₁ u s).PosDef := by
    rw [posDef_blockBorder_iff, hschur]; norm_num
  have hdet : (blockBorder A₁₁ u s).det = 0 := by
    rw [det_blockBorder (by simp [A₁₁]), hschur, mul_zero]
  exact ⟨A₁₁, u, s, hA₁₁, hschur, hpsd, hnotpd, hdet⟩

end Witnesses

end Matrix
