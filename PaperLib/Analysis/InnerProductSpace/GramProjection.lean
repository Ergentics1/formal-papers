module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Gram-Matrix Orthogonal Projections and Bordered Gram Schur Complements

This module develops finite-dimensional Gram-matrix formulas for orthogonal projections and
bordered Gram Schur complements over real inner product spaces, together with monotone subspace
projection calculus, one-step normal augmentation, and linear-isometric transfer:

1. **Gram projection vectors and bordered Gram matrices (`Matrix`)**:
   `Matrix.gramCrossVec`, `Matrix.gramProjCoeff`, and `Matrix.realBorderedGram`, with block-entry
   API, identification `Matrix.realBorderedGram_eq_gram_elim` with
   `Matrix.gram ℝ (Sum.elim (fun _ ↦ z) v)`, and symmetry (`Matrix.isSymm_gram`,
   `Matrix.isSymm_realBorderedGram`).
2. **Normal equations and quadratic-form projection norms (`Matrix` / `Submodule`)**:
   for a finite linearly independent family `v : ι → H`, invertibility and positive determinant of
   `Matrix.gram ℝ v`, explicit projection coordinates `Submodule.starProjection_span_range_eq_sum`,
   quadratic-form norm identities (`Submodule.norm_starProjection_span_range_sq`,
   `Submodule.norm_sub_starProjection_span_range_sq`), and Bessel-type membership characterization
   (`Matrix.gram_quadForm_le_norm_sq`, `Matrix.gram_quadForm_eq_norm_sq_iff`).
3. **Bordered Gram Schur complements (`Matrix`)**:
   determinant factorization `Matrix.det_realBorderedGram` and
   `Matrix.det_realBorderedGram_eq_det_mul_norm_sub_sq`, span-membership singularity equivalences
   (`Matrix.det_realBorderedGram_eq_zero_iff`, `Matrix.not_isUnit_realBorderedGram_iff`,
   `Matrix.isUnit_realBorderedGram_iff`), and the top-left inverse entry formulas
   `Matrix.inv_realBorderedGram_inl_inl` and `Matrix.inv_realBorderedGram_inl_inl_eq_sub`.
4. **Subspace projection monotonicity, normal augmentation, and isometric transfer (`Submodule`)**:
   Pythagorean difference and monotonicity (`Submodule.norm_starProjection_sq_sub_eq`,
   `Submodule.norm_starProjection_sq_mono`, `Submodule.norm_starProjection_sq_eq_iff_of_le`,
   `Submodule.norm_starProjection_sq_lt_iff_of_le`,
   `Submodule.norm_starProjection_sq_eq_iff_inf_orthogonal_eq_zero`,
   `Submodule.norm_starProjection_sq_eq_norm_sq_of_mem_of_le`), orthogonal direct sums
   (`Submodule.norm_starProjection_sup_sq_of_le_orthogonal`,
   `Submodule.starProjection_sub_of_le_orthogonal`), one-step rank-one augmentation
   (`Submodule.sup_span_singleton_eq_sup_span_sub_starProjection`,
   `Submodule.norm_starProjection_span_singleton_sq`,
   `Submodule.norm_starProjection_sup_span_singleton_sq`,
   `Submodule.norm_sub_starProjection_sq_ge_of_mem_orthogonal`,
   `Submodule.norm_sub_starProjection_sq_eq_iff_of_mem_orthogonal`), and linear-isometric transfer
   (`Submodule.starProjection_map_linearIsometryEquiv`,
   `Submodule.norm_starProjection_map_linearIsometryEquiv`).

## Main declarations

* `Submodule.instModuleFiniteSpanRange`, `Submodule.instHasOrthogonalProjectionSupSpanSingleton`
* `Matrix.gramCrossVec`, `Matrix.gramCrossVec_def`, `Matrix.gramCrossVec_apply`,
  `Matrix.gramProjCoeff`, `Matrix.gramProjCoeff_def`, `Matrix.gramProjCoeff_apply`,
  `Matrix.realBorderedGram`, `Matrix.realBorderedGram_def`, `Matrix.realBorderedGram_eq_gram_elim`,
  `Matrix.isSymm_realBorderedGram`, `Matrix.posSemidef_realBorderedGram`
* `Matrix.gram_mul_inv_of_linearIndependent`, `Matrix.inv_mul_gram_of_linearIndependent`,
  `Matrix.inv_gram_isSymm_of_linearIndependent`, `Matrix.gram_mulVec_gramProjCoeff`,
  `Submodule.starProjection_span_range_eq_sum`, `Submodule.norm_starProjection_span_range_sq`,
  `Submodule.norm_sub_starProjection_span_range_sq`, `Matrix.gram_quadForm_le_norm_sq`,
  `Matrix.gram_quadForm_eq_norm_sq_iff`
* `Matrix.det_realBorderedGram`, `Matrix.det_realBorderedGram_eq_det_mul_norm_sub_sq`,
  `Matrix.det_realBorderedGram_eq_zero_iff`, `Matrix.not_isUnit_realBorderedGram_iff`,
  `Matrix.isUnit_realBorderedGram_iff`, `Matrix.inv_realBorderedGram_inl_inl`,
  `Matrix.inv_realBorderedGram_inl_inl_eq_sub`
* `Submodule.norm_starProjection_sq_sub_eq`, `Submodule.norm_starProjection_sq_mono`,
  `Submodule.norm_starProjection_sq_eq_iff_of_le`,
  `Submodule.norm_starProjection_sq_lt_iff_of_le`, `Submodule.starProjection_inf_orthogonal_eq_sub`,
  `Submodule.norm_starProjection_sq_eq_iff_inf_orthogonal_eq_zero`,
  `Submodule.norm_starProjection_sq_eq_norm_sq_of_mem_of_le`,
  `Submodule.starProjection_sup_of_le_orthogonal`,
  `Submodule.norm_starProjection_sup_sq_of_le_orthogonal`,
  `Submodule.starProjection_sub_of_le_orthogonal`,
  `Submodule.sup_span_singleton_eq_sup_span_sub_starProjection`,
  `Submodule.norm_starProjection_span_singleton_sq`,
  `Submodule.norm_starProjection_sup_span_singleton_sq`,
  `Submodule.norm_sub_starProjection_sq_ge_of_mem_orthogonal`,
  `Submodule.norm_sub_starProjection_sq_eq_iff_of_mem_orthogonal`,
  `Submodule.starProjection_map_linearIsometryEquiv`,
  `Submodule.norm_starProjection_map_linearIsometryEquiv`
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

/-! ### Auxiliary finite-span projection instance -/

namespace Submodule

/-- The submodule spanned by the range of a finitely indexed family is `R`-finite. Over `ℝ`,
this yields completeness and `HasOrthogonalProjection` automatically. -/
scoped instance instModuleFiniteSpanRange {R M ι : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Finite ι] (v : ι → M) : Module.Finite R (Submodule.span R (Set.range v)) :=
  Module.Finite.span_of_finite R (Set.finite_range v)

end Submodule

open scoped Submodule

/-! ### 1. Gram cross-product vectors, projection coefficients, and bordered Gram matrices -/

namespace Matrix

section GramDefs

variable {H ι : Type*}

/-- The cross-inner-product vector `b(v, z) ∈ ℝ^ι` with entries `b(v, z) i = ⟪z, v i⟫_ℝ`. -/
def gramCrossVec [Inner ℝ H] (v : ι → H) (z : H) : ι → ℝ :=
  fun i ↦ ⟪z, v i⟫_ℝ

/-- Definitional equation for `Matrix.gramCrossVec`. -/
theorem gramCrossVec_def [Inner ℝ H] (v : ι → H) (z : H) :
    gramCrossVec v z = fun i ↦ ⟪z, v i⟫_ℝ := by
  rfl

/-- Entrywise evaluation of `Matrix.gramCrossVec`. -/
@[simp, grind =]
theorem gramCrossVec_apply [Inner ℝ H] (v : ι → H) (z : H) (i : ι) :
    gramCrossVec v z i = ⟪z, v i⟫_ℝ := by
  rfl

/-- The Gram projection coefficient vector `a(v, z) = (Matrix.gram ℝ v)⁻¹ *ᵥ gramCrossVec v z`. -/
def gramProjCoeff [Inner ℝ H] [Fintype ι] [DecidableEq ι] (v : ι → H) (z : H) : ι → ℝ :=
  (Matrix.gram ℝ v)⁻¹ *ᵥ gramCrossVec v z

/-- Definitional equation for `Matrix.gramProjCoeff`. -/
theorem gramProjCoeff_def [Inner ℝ H] [Fintype ι] [DecidableEq ι] (v : ι → H) (z : H) :
    gramProjCoeff v z = (Matrix.gram ℝ v)⁻¹ *ᵥ gramCrossVec v z := by
  rfl

/-- Entrywise evaluation of `Matrix.gramProjCoeff`. -/
@[simp, grind =]
theorem gramProjCoeff_apply [Inner ℝ H] [Fintype ι] [DecidableEq ι]
    (v : ι → H) (z : H) (i : ι) :
    gramProjCoeff v z i = ((Matrix.gram ℝ v)⁻¹ *ᵥ gramCrossVec v z) i := by
  rfl

/-- The bordered Gram matrix of `z : H` and `v : ι → H` on `Unit ⊕ ι`, with `(1,1)` block
`⟪z, z⟫_ℝ`, off-diagonal blocks `⟪z, v ·⟫_ℝ`, and `(2,2)` block `Matrix.gram ℝ v`. -/
def realBorderedGram [Inner ℝ H] (z : H) (v : ι → H) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ ⟪z, z⟫_ℝ) (Matrix.of fun _ j ↦ ⟪z, v j⟫_ℝ)
    (Matrix.of fun i _ ↦ ⟪z, v i⟫_ℝ) (Matrix.gram ℝ v)

/-- Definitional equation for `Matrix.realBorderedGram`. -/
theorem realBorderedGram_def [Inner ℝ H] (z : H) (v : ι → H) :
    realBorderedGram z v = Matrix.fromBlocks (Matrix.of fun _ _ ↦ ⟪z, z⟫_ℝ)
      (Matrix.of fun _ j ↦ ⟪z, v j⟫_ℝ) (Matrix.of fun i _ ↦ ⟪z, v i⟫_ℝ) (Matrix.gram ℝ v) := by
  rfl

/-- Bottom-right block of `Matrix.realBorderedGram` is `Matrix.gram ℝ v`. -/
@[simp, grind =]
theorem realBorderedGram_toBlocks₂₂ [Inner ℝ H] (z : H) (v : ι → H) :
    (realBorderedGram z v).toBlocks₂₂ = Matrix.gram ℝ v := by
  rw [realBorderedGram_def]
  exact Matrix.toBlocks_fromBlocks₂₂ _ _ _ _

section SemiInnerProduct

variable [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

@[simp, grind =]
theorem gramCrossVec_zero_right (v : ι → H) : gramCrossVec v (0 : H) = 0 := by
  ext i; simp

@[simp, grind =]
theorem gramCrossVec_zero_left (z : H) : gramCrossVec (0 : ι → H) z = 0 := by
  ext i; simp

/-- Additivity of `Matrix.gramCrossVec` in the target vector `z`. -/
theorem gramCrossVec_add_right (v : ι → H) (z₁ z₂ : H) :
    gramCrossVec v (z₁ + z₂) = gramCrossVec v z₁ + gramCrossVec v z₂ := by
  ext i; simp [inner_add_left]

/-- Subtraction of `Matrix.gramCrossVec` in the target vector `z`. -/
theorem gramCrossVec_sub_right (v : ι → H) (z₁ z₂ : H) :
    gramCrossVec v (z₁ - z₂) = gramCrossVec v z₁ - gramCrossVec v z₂ := by
  ext i; simp [inner_sub_left]

/-- Negation of `Matrix.gramCrossVec` in the target vector `z`. -/
theorem gramCrossVec_neg_right (v : ι → H) (z : H) :
    gramCrossVec v (-z) = -gramCrossVec v z := by
  ext i; simp

/-- Homogeneity of `Matrix.gramCrossVec` in the target vector `z`. -/
theorem gramCrossVec_smul_right (v : ι → H) (c : ℝ) (z : H) :
    gramCrossVec v (c • z) = c • gramCrossVec v z := by
  ext i; simp [inner_smul_left]

section ProjCoeffLinear

variable [Fintype ι] [DecidableEq ι]

@[simp, grind =]
theorem gramProjCoeff_zero_right (v : ι → H) : gramProjCoeff v (0 : H) = 0 := by
  simp [gramProjCoeff_def]

/-- Additivity of `Matrix.gramProjCoeff` in the target vector `z`. -/
theorem gramProjCoeff_add_right (v : ι → H) (z₁ z₂ : H) :
    gramProjCoeff v (z₁ + z₂) = gramProjCoeff v z₁ + gramProjCoeff v z₂ := by
  simp [gramProjCoeff_def, gramCrossVec_add_right, Matrix.mulVec_add]

/-- Homogeneity of `Matrix.gramProjCoeff` in the target vector `z`. -/
theorem gramProjCoeff_smul_right (v : ι → H) (c : ℝ) (z : H) :
    gramProjCoeff v (c • z) = c • gramProjCoeff v z := by
  simp [gramProjCoeff_def, gramCrossVec_smul_right, Matrix.mulVec_smul]

end ProjCoeffLinear

@[simp, grind =]
theorem realBorderedGram_apply_inl_inl (z : H) (v : ι → H) (a b : Unit) :
    realBorderedGram z v (Sum.inl a) (Sum.inl b) = ‖z‖ ^ 2 := by
  simp [realBorderedGram_def]

@[simp, grind =]
theorem realBorderedGram_apply_inl_inr (z : H) (v : ι → H) (a : Unit) (j : ι) :
    realBorderedGram z v (Sum.inl a) (Sum.inr j) = ⟪z, v j⟫_ℝ := by
  rfl

@[simp, grind =]
theorem realBorderedGram_apply_inr_inl (z : H) (v : ι → H) (i : ι) (b : Unit) :
    realBorderedGram z v (Sum.inr i) (Sum.inl b) = ⟪z, v i⟫_ℝ := by
  rfl

@[simp, grind =]
theorem realBorderedGram_apply_inr_inr (z : H) (v : ι → H) (i j : ι) :
    realBorderedGram z v (Sum.inr i) (Sum.inr j) = ⟪v i, v j⟫_ℝ := by
  rfl

/-- The bordered Gram matrix of `z` and `v` equals `Matrix.gram ℝ (Sum.elim (fun _ ↦ z) v)`. -/
theorem realBorderedGram_eq_gram_elim (z : H) (v : ι → H) :
    realBorderedGram z v = Matrix.gram ℝ (Sum.elim (fun _ ↦ z) v) := by
  ext (_ | i) (_ | j) <;> simp [real_inner_comm]

private lemma isSymm_gram (v : ι → H) : (Matrix.gram ℝ v).IsSymm :=
  (isHermitian_gram ℝ v).isSymm

/-- The bordered Gram matrix `Matrix.realBorderedGram z v` is symmetric. -/
theorem isSymm_realBorderedGram (z : H) (v : ι → H) : (realBorderedGram z v).IsSymm := by
  rw [realBorderedGram_eq_gram_elim]
  exact isSymm_gram _

/-- The bordered Gram matrix is positive semidefinite. -/
theorem posSemidef_realBorderedGram (z : H) (v : ι → H) :
    (realBorderedGram z v).PosSemidef := by
  rw [realBorderedGram_eq_gram_elim]
  exact posSemidef_gram ℝ _

end SemiInnerProduct

end GramDefs

/-! ### 2. Invertibility, normal equations, and projection norms for independent families -/

section LinearIndependentGram

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι] [DecidableEq ι]

private lemma det_gram_pos_of_linearIndependent {v : ι → H} (hv : LinearIndependent ℝ v) :
    0 < (Matrix.gram ℝ v).det :=
  (posDef_gram_of_linearIndependent hv).det_pos

private lemma isUnit_det_gram_of_linearIndependent {v : ι → H} (hv : LinearIndependent ℝ v) :
    IsUnit (Matrix.gram ℝ v).det :=
  (det_gram_pos_of_linearIndependent hv).ne'.isUnit

private lemma isUnit_gram_of_linearIndependent {v : ι → H} (hv : LinearIndependent ℝ v) :
    IsUnit (Matrix.gram ℝ v) :=
  (posDef_gram_of_linearIndependent hv).isUnit

/-- Right inverse identity `Matrix.gram ℝ v * (Matrix.gram ℝ v)⁻¹ = 1` for a linearly independent
finite family `v`. -/
theorem gram_mul_inv_of_linearIndependent {v : ι → H} (hv : LinearIndependent ℝ v) :
    Matrix.gram ℝ v * (Matrix.gram ℝ v)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_gram_of_linearIndependent hv)

/-- Left inverse identity `(Matrix.gram ℝ v)⁻¹ * Matrix.gram ℝ v = 1` for a linearly independent
finite family `v`. -/
theorem inv_mul_gram_of_linearIndependent {v : ι → H} (hv : LinearIndependent ℝ v) :
    (Matrix.gram ℝ v)⁻¹ * Matrix.gram ℝ v = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_gram_of_linearIndependent hv)

/-- For a linearly independent finite family `v`, the inverse Gram matrix `(Matrix.gram ℝ v)⁻¹` is
symmetric. -/
theorem inv_gram_isSymm_of_linearIndependent {v : ι → H} (hv : LinearIndependent ℝ v) :
    (Matrix.gram ℝ v)⁻¹.IsSymm :=
  (posDef_gram_of_linearIndependent hv).inv.isHermitian.isSymm

/-- Normal equation satisfied by `Matrix.gramProjCoeff v z` when `v` is linearly independent:
`(Matrix.gram ℝ v) *ᵥ gramProjCoeff v z = gramCrossVec v z`. -/
theorem gram_mulVec_gramProjCoeff {v : ι → H} (hv : LinearIndependent ℝ v) (z : H) :
    (Matrix.gram ℝ v) *ᵥ gramProjCoeff v z = gramCrossVec v z := by
  rw [gramProjCoeff_def, Matrix.mulVec_mulVec, gram_mul_inv_of_linearIndependent hv,
    Matrix.one_mulVec]

end LinearIndependentGram

end Matrix

namespace Submodule

section SpanProjection

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι] [DecidableEq ι]

/-- Explicit Gram-coordinate formula for the orthogonal projection onto
`Submodule.span ℝ (Set.range v)` when `v : ι → H` is linearly independent:
`(Submodule.span ℝ (Set.range v)).starProjection z = ∑ i, Matrix.gramProjCoeff v z i • v i`. -/
theorem starProjection_span_range_eq_sum {v : ι → H} (hv : LinearIndependent ℝ v) (z : H) :
    (Submodule.span ℝ (Set.range v)).starProjection z =
      ∑ i, Matrix.gramProjCoeff v z i • v i := by
  let a := Matrix.gramProjCoeff v z
  let p : H := ∑ i, a i • v i
  refine (Submodule.span ℝ (Set.range v)).eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) ?_
  intro w hw
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hu hwu ↦ by rw [inner_add_right, hu, hwu, add_zero])
    (fun _ _ _ hu ↦ by rw [inner_smul_right, hu, mul_zero]) hw
  rintro _ ⟨j, rfl⟩
  have hnorm : ((Matrix.gram ℝ v) *ᵥ a) j = Matrix.gramCrossVec v z j :=
    Matrix.gram_mulVec_gramProjCoeff hv z ▸ rfl
  have hinner : ⟪p, v j⟫_ℝ = ((Matrix.gram ℝ v) *ᵥ a) j := by
    simp only [p, sum_inner, inner_smul_left, RCLike.conj_to_real, Matrix.mulVec, dotProduct,
      Matrix.gram_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm (v i) (v j), mul_comm]
  rw [inner_sub_left, hinner, hnorm, Matrix.gramCrossVec_apply, sub_self]

/-- Quadratic-form formula for the squared norm of the orthogonal projection onto
`Submodule.span ℝ (Set.range v)`:
`‖(Submodule.span ℝ (Set.range v)).starProjection z‖ ^ 2 = b ⬝ᵥ G⁻¹ *ᵥ b`. -/
theorem norm_starProjection_span_range_sq {v : ι → H} (hv : LinearIndependent ℝ v) (z : H) :
    ‖(Submodule.span ℝ (Set.range v)).starProjection z‖ ^ 2 =
      Matrix.gramCrossVec v z ⬝ᵥ (Matrix.gram ℝ v)⁻¹ *ᵥ Matrix.gramCrossVec v z := by
  let V := Submodule.span ℝ (Set.range v)
  have hproj_inner : ⟪V.starProjection z, V.starProjection z⟫_ℝ = ⟪z, V.starProjection z⟫_ℝ := by
    have h0 : ⟪z - V.starProjection z, V.starProjection z⟫_ℝ = 0 :=
      V.starProjection_inner_eq_zero z _ (V.starProjection_apply_mem z)
    rw [inner_sub_left, sub_eq_zero] at h0
    exact h0.symm
  rw [← real_inner_self_eq_norm_sq, hproj_inner, starProjection_span_range_eq_sum hv z, inner_sum]
  simp only [inner_smul_right, dotProduct, Matrix.gramProjCoeff_def, Matrix.gramCrossVec_apply,
    mul_comm]

/-- Quadratic-form formula for the squared residual distance to `Submodule.span ℝ (Set.range v)`:
`‖z - (Submodule.span ℝ (Set.range v)).starProjection z‖ ^ 2 = ‖z‖ ^ 2 - b ⬝ᵥ G⁻¹ *ᵥ b`. -/
theorem norm_sub_starProjection_span_range_sq {v : ι → H} (hv : LinearIndependent ℝ v) (z : H) :
    ‖z - (Submodule.span ℝ (Set.range v)).starProjection z‖ ^ 2 =
      ‖z‖ ^ 2 - Matrix.gramCrossVec v z ⬝ᵥ (Matrix.gram ℝ v)⁻¹ *ᵥ Matrix.gramCrossVec v z := by
  let V := Submodule.span ℝ (Set.range v)
  have hpy := V.norm_sq_eq_add_norm_sq_starProjection z
  rw [V.starProjection_orthogonal_val z, norm_starProjection_span_range_sq hv z] at hpy
  linarith

end SpanProjection

end Submodule

namespace Matrix

section GramQuadForm

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι] [DecidableEq ι]

/-- Bessel-type quadratic-form inequality for a linearly independent finite family `v`:
`gramCrossVec v z ⬝ᵥ (Matrix.gram ℝ v)⁻¹ *ᵥ gramCrossVec v z ≤ ‖z‖ ^ 2`. -/
theorem gram_quadForm_le_norm_sq {v : ι → H} (hv : LinearIndependent ℝ v) (z : H) :
    gramCrossVec v z ⬝ᵥ (Matrix.gram ℝ v)⁻¹ *ᵥ gramCrossVec v z ≤ ‖z‖ ^ 2 := by
  have h := Submodule.norm_sub_starProjection_span_range_sq hv z
  have hnn : 0 ≤ ‖z - (Submodule.span ℝ (Set.range v)).starProjection z‖ ^ 2 := sq_nonneg _
  linarith

/-- Equality holds in `Matrix.gram_quadForm_le_norm_sq` if and only if
`z ∈ Submodule.span ℝ (Set.range v)`. -/
theorem gram_quadForm_eq_norm_sq_iff {v : ι → H} (hv : LinearIndependent ℝ v) (z : H) :
    gramCrossVec v z ⬝ᵥ (Matrix.gram ℝ v)⁻¹ *ᵥ gramCrossVec v z = ‖z‖ ^ 2 ↔
      z ∈ Submodule.span ℝ (Set.range v) := by
  rw [eq_comm, ← sub_eq_zero, ← Submodule.norm_sub_starProjection_span_range_sq hv z,
    sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]

/-! ### 3. Bordered Gram Schur complement determinant and inverse formulas -/

private lemma realBorderedGram_schur_entry {v : ι → H} (z : H) (a b : Unit) :
    (((Matrix.of fun (_ _ : Unit) ↦ ⟪z, z⟫_ℝ) : Matrix Unit Unit ℝ) -
      (Matrix.of fun (_ : Unit) j ↦ ⟪z, v j⟫_ℝ) * (Matrix.gram ℝ v)⁻¹ *
        (Matrix.of fun i (_ : Unit) ↦ ⟪z, v i⟫_ℝ)) a b =
      ‖z‖ ^ 2 - gramCrossVec v z ⬝ᵥ (Matrix.gram ℝ v)⁻¹ *ᵥ gramCrossVec v z := by
  simp only [Matrix.sub_apply, Matrix.of_apply, real_inner_self_eq_norm_sq, Matrix.mul_apply,
    dotProduct, Matrix.mulVec, gramCrossVec_apply]
  congr 1
  calc
    ∑ x : ι, (∑ y : ι, ⟪z, v y⟫_ℝ * (Matrix.gram ℝ v)⁻¹ y x) * ⟪z, v x⟫_ℝ
      = ∑ x : ι, ∑ y : ι, ⟪z, v y⟫_ℝ * ((Matrix.gram ℝ v)⁻¹ y x * ⟪z, v x⟫_ℝ) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun y _ ↦ mul_assoc _ _ _
    _ = ∑ y : ι, ⟪z, v y⟫_ℝ * ∑ x : ι, (Matrix.gram ℝ v)⁻¹ y x * ⟪z, v x⟫_ℝ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm

/-- Schur-complement determinant formula for the bordered Gram matrix `Matrix.realBorderedGram z v`
when `v` is linearly independent:
`(realBorderedGram z v).det = (Matrix.gram ℝ v).det * (‖z‖ ^ 2 - b ⬝ᵥ G⁻¹ *ᵥ b)`. -/
theorem det_realBorderedGram {v : ι → H} (hv : LinearIndependent ℝ v) (z : H) :
    (realBorderedGram z v).det = (Matrix.gram ℝ v).det *
      (‖z‖ ^ 2 - gramCrossVec v z ⬝ᵥ (Matrix.gram ℝ v)⁻¹ *ᵥ gramCrossVec v z) := by
  have hG : IsUnit (Matrix.gram ℝ v) := isUnit_gram_of_linearIndependent hv
  cases hG.nonempty_invertible
  rw [realBorderedGram_def, Matrix.det_fromBlocks₂₂]
  congr 1
  rw [Matrix.det_unique, Matrix.invOf_eq_nonsing_inv, realBorderedGram_schur_entry]

/-- Bordered Gram determinant in terms of the squared projection residual:
`(realBorderedGram z v).det = (Matrix.gram ℝ v).det * ‖z - P_V z‖ ^ 2`. -/
theorem det_realBorderedGram_eq_det_mul_norm_sub_sq {v : ι → H}
    (hv : LinearIndependent ℝ v) (z : H) :
    (realBorderedGram z v).det =
      (Matrix.gram ℝ v).det * ‖z - (Submodule.span ℝ (Set.range v)).starProjection z‖ ^ 2 := by
  rw [det_realBorderedGram hv z, Submodule.norm_sub_starProjection_span_range_sq hv z]

/-- The bordered Gram matrix `Matrix.realBorderedGram z v` has zero determinant if and only if
`z ∈ Submodule.span ℝ (Set.range v)`. -/
theorem det_realBorderedGram_eq_zero_iff {v : ι → H} (hv : LinearIndependent ℝ v) (z : H) :
    (realBorderedGram z v).det = 0 ↔ z ∈ Submodule.span ℝ (Set.range v) := by
  rw [det_realBorderedGram_eq_det_mul_norm_sub_sq hv z, mul_eq_zero,
    or_iff_right (det_gram_pos_of_linearIndependent hv).ne', sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]

/-- The bordered Gram matrix `Matrix.realBorderedGram z v` is singular
(`¬ IsUnit (realBorderedGram z v)`) if and only if `z ∈ Submodule.span ℝ (Set.range v)`. -/
theorem not_isUnit_realBorderedGram_iff {v : ι → H} (hv : LinearIndependent ℝ v) (z : H) :
    ¬ IsUnit (realBorderedGram z v) ↔ z ∈ Submodule.span ℝ (Set.range v) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    det_realBorderedGram_eq_zero_iff hv z]

/-- The bordered Gram matrix `Matrix.realBorderedGram z v` is invertible if and only if
`z ∉ Submodule.span ℝ (Set.range v)`. -/
theorem isUnit_realBorderedGram_iff {v : ι → H} (hv : LinearIndependent ℝ v) (z : H) :
    IsUnit (realBorderedGram z v) ↔ z ∉ Submodule.span ℝ (Set.range v) :=
  (not_isUnit_realBorderedGram_iff hv z).not_right

/-- When `v` is linearly independent and `z ∉ Submodule.span ℝ (Set.range v)`, the top-left entry
of `(realBorderedGram z v)⁻¹` equals
`(‖z - (Submodule.span ℝ (Set.range v)).starProjection z‖ ^ 2)⁻¹`. -/
theorem inv_realBorderedGram_inl_inl {v : ι → H} (hv : LinearIndependent ℝ v) {z : H}
    (hz : z ∉ Submodule.span ℝ (Set.range v)) :
    (realBorderedGram z v)⁻¹ (Sum.inl ()) (Sum.inl ()) =
      (‖z - (Submodule.span ℝ (Set.range v)).starProjection z‖ ^ 2)⁻¹ := by
  let s : ℝ := ‖z‖ ^ 2 - gramCrossVec v z ⬝ᵥ (Matrix.gram ℝ v)⁻¹ *ᵥ gramCrossVec v z
  have hs_eq : s = ‖z - (Submodule.span ℝ (Set.range v)).starProjection z‖ ^ 2 := by
    rw [Submodule.norm_sub_starProjection_span_range_sq hv z]
  have hs_ne : s ≠ 0 := by
    rw [hs_eq]
    intro h0
    apply hz
    rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm,
      Submodule.starProjection_eq_self_iff] at h0
    exact h0
  have hG : IsUnit (Matrix.gram ℝ v) := isUnit_gram_of_linearIndependent hv
  cases hG.nonempty_invertible
  let S : Matrix Unit Unit ℝ :=
    (Matrix.of fun (_ _ : Unit) ↦ ⟪z, z⟫_ℝ) -
      (Matrix.of fun (_ : Unit) j ↦ ⟪z, v j⟫_ℝ) * ⅟(Matrix.gram ℝ v) *
        (Matrix.of fun i (_ : Unit) ↦ ⟪z, v i⟫_ℝ)
  have hS_eq : S = Matrix.of fun (_ _ : Unit) ↦ s := by
    ext a b
    simpa only [S, Matrix.invOf_eq_nonsing_inv, Matrix.of_apply] using
      realBorderedGram_schur_entry z a b
  have hS_unit : IsUnit S := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique, hS_eq, Matrix.of_apply]
    exact hs_ne.isUnit
  cases hS_unit.nonempty_invertible
  have hB_unit : IsUnit (Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ ⟪z, z⟫_ℝ)
      (Matrix.of fun (_ : Unit) j ↦ ⟪z, v j⟫_ℝ)
      (Matrix.of fun i (_ : Unit) ↦ ⟪z, v i⟫_ℝ) (Matrix.gram ℝ v)) :=
    realBorderedGram_def z v ▸ (isUnit_realBorderedGram_iff hv z).2 hz
  cases hB_unit.nonempty_invertible
  have hS_inv : ⅟S = Matrix.of fun (_ _ : Unit) ↦ s⁻¹ := by
    refine invOf_eq_right_inv ?_
    ext a b
    simp [hS_eq, Matrix.mul_apply, mul_inv_cancel₀ hs_ne]
  rw [realBorderedGram_def, ← Matrix.invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₂₂_eq]
  change (⅟S) () () = _
  rw [hS_inv, Matrix.of_apply, hs_eq]

/-- When `v` is linearly independent and `z ∉ Submodule.span ℝ (Set.range v)`, the top-left entry
of `(realBorderedGram z v)⁻¹` equals `(‖z‖ ^ 2 - b ⬝ᵥ G⁻¹ *ᵥ b)⁻¹`. -/
theorem inv_realBorderedGram_inl_inl_eq_sub {v : ι → H} (hv : LinearIndependent ℝ v) {z : H}
    (hz : z ∉ Submodule.span ℝ (Set.range v)) :
    (realBorderedGram z v)⁻¹ (Sum.inl ()) (Sum.inl ()) =
      (‖z‖ ^ 2 - gramCrossVec v z ⬝ᵥ (Matrix.gram ℝ v)⁻¹ *ᵥ gramCrossVec v z)⁻¹ := by
  rw [inv_realBorderedGram_inl_inl hv hz, Submodule.norm_sub_starProjection_span_range_sq hv z]

end GramQuadForm

end Matrix

/-! ### 4. Subspace projection monotonicity, normal augmentation, and isometric transfer -/

namespace Submodule

section MonotonicityAndOrthogonalSum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For nested subspaces `V₁ ≤ V₂` admitting orthogonal projections, the squared norm difference
`‖V₂.starProjection z‖ ^ 2 - ‖V₁.starProjection z‖ ^ 2` equals
`‖V₂.starProjection z - V₁.starProjection z‖ ^ 2`. -/
theorem norm_starProjection_sq_sub_eq {V₁ V₂ : Submodule ℝ H}
    [V₁.HasOrthogonalProjection] [V₂.HasOrthogonalProjection] (h : V₁ ≤ V₂) (z : H) :
    ‖V₂.starProjection z‖ ^ 2 - ‖V₁.starProjection z‖ ^ 2 =
      ‖V₂.starProjection z - V₁.starProjection z‖ ^ 2 := by
  have hproj : V₁.starProjection (V₂.starProjection z) = V₁.starProjection z := by
    have hc := congrArg (fun f : H →L[ℝ] H ↦ f z) (starProjection_comp_starProjection_of_le h)
    simpa only [ContinuousLinearMap.comp_apply] using hc
  have horth : ⟪V₁.starProjection z, V₂.starProjection z - V₁.starProjection z⟫_ℝ = 0 := by
    have hmem : V₂.starProjection z - V₁.starProjection z ∈ V₁ᗮ := by
      rw [← hproj]
      exact V₁.sub_starProjection_mem_orthogonal (V₂.starProjection z)
    exact hmem _ (V₁.starProjection_apply_mem z)
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (V₁.starProjection z) (V₂.starProjection z - V₁.starProjection z) horth
  rw [add_sub_cancel] at hpy
  nlinarith [sq (‖V₂.starProjection z‖), sq (‖V₁.starProjection z‖),
    sq (‖V₂.starProjection z - V₁.starProjection z‖)]

/-- Monotonicity of orthogonal projection norms under subspace inclusion `V₁ ≤ V₂`:
`‖V₁.starProjection z‖ ^ 2 ≤ ‖V₂.starProjection z‖ ^ 2`. -/
theorem norm_starProjection_sq_mono {V₁ V₂ : Submodule ℝ H}
    [V₁.HasOrthogonalProjection] [V₂.HasOrthogonalProjection] (h : V₁ ≤ V₂) (z : H) :
    ‖V₁.starProjection z‖ ^ 2 ≤ ‖V₂.starProjection z‖ ^ 2 := by
  rw [← sub_nonneg, norm_starProjection_sq_sub_eq h z]
  exact sq_nonneg _

/-- Stabilization criterion for nested orthogonal projections `V₁ ≤ V₂`:
`‖V₁.starProjection z‖ ^ 2 = ‖V₂.starProjection z‖ ^ 2` if and only if `V₂.starProjection z ∈ V₁`.
-/
theorem norm_starProjection_sq_eq_iff_of_le {V₁ V₂ : Submodule ℝ H}
    [V₁.HasOrthogonalProjection] [V₂.HasOrthogonalProjection] (h : V₁ ≤ V₂) (z : H) :
    ‖V₁.starProjection z‖ ^ 2 = ‖V₂.starProjection z‖ ^ 2 ↔ V₂.starProjection z ∈ V₁ := by
  have hproj : V₁.starProjection (V₂.starProjection z) = V₁.starProjection z := by
    have hc := congrArg (fun f : H →L[ℝ] H ↦ f z) (starProjection_comp_starProjection_of_le h)
    simpa only [ContinuousLinearMap.comp_apply] using hc
  rw [eq_comm, ← sub_eq_zero, norm_starProjection_sq_sub_eq h z, sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero, eq_comm, ← hproj, V₁.starProjection_eq_self_iff]

/-- Strict increase criterion for nested orthogonal projections `V₁ ≤ V₂`:
`‖V₁.starProjection z‖ ^ 2 < ‖V₂.starProjection z‖ ^ 2` if and only if `V₂.starProjection z ∉ V₁`.
-/
theorem norm_starProjection_sq_lt_iff_of_le {V₁ V₂ : Submodule ℝ H}
    [V₁.HasOrthogonalProjection] [V₂.HasOrthogonalProjection] (h : V₁ ≤ V₂) (z : H) :
    ‖V₁.starProjection z‖ ^ 2 < ‖V₂.starProjection z‖ ^ 2 ↔ V₂.starProjection z ∉ V₁ :=
  (norm_starProjection_sq_mono h z).lt_iff_ne.trans (norm_starProjection_sq_eq_iff_of_le h z).not

/-- For nested subspaces `V₁ ≤ V₂`, the orthogonal projection onto the relative orthogonal
complement `V₂ ⊓ V₁ᗮ` equals `V₂.starProjection z - V₁.starProjection z`. -/
theorem starProjection_inf_orthogonal_eq_sub {V₁ V₂ : Submodule ℝ H}
    [V₁.HasOrthogonalProjection] [V₂.HasOrthogonalProjection]
    [(V₂ ⊓ V₁ᗮ).HasOrthogonalProjection] (h : V₁ ≤ V₂) (z : H) :
    (V₂ ⊓ V₁ᗮ).starProjection z = V₂.starProjection z - V₁.starProjection z := by
  have hproj : V₁.starProjection (V₂.starProjection z) = V₁.starProjection z := by
    have hc := congrArg (fun f : H →L[ℝ] H ↦ f z) (starProjection_comp_starProjection_of_le h)
    simpa only [ContinuousLinearMap.comp_apply] using hc
  refine (V₂ ⊓ V₁ᗮ).eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · refine ⟨V₂.sub_mem (V₂.starProjection_apply_mem z) (h (V₁.starProjection_apply_mem z)), ?_⟩
    rw [← hproj]
    exact V₁.sub_starProjection_mem_orthogonal (V₂.starProjection z)
  · intro w hw
    have hsplit : z - (V₂.starProjection z - V₁.starProjection z) =
        (z - V₂.starProjection z) + V₁.starProjection z := by abel
    rw [hsplit, inner_add_left, V₂.starProjection_inner_eq_zero z w hw.1, zero_add]
    exact hw.2 (V₁.starProjection z) (V₁.starProjection_apply_mem z)

/-- For nested subspaces `V₁ ≤ V₂` with `(V₂ ⊓ V₁ᗮ).HasOrthogonalProjection`,
`‖V₁.starProjection z‖ ^ 2 = ‖V₂.starProjection z‖ ^ 2` if and only if
`(V₂ ⊓ V₁ᗮ).starProjection z = 0`. -/
theorem norm_starProjection_sq_eq_iff_inf_orthogonal_eq_zero {V₁ V₂ : Submodule ℝ H}
    [V₁.HasOrthogonalProjection] [V₂.HasOrthogonalProjection]
    [(V₂ ⊓ V₁ᗮ).HasOrthogonalProjection] (h : V₁ ≤ V₂) (z : H) :
    ‖V₁.starProjection z‖ ^ 2 = ‖V₂.starProjection z‖ ^ 2 ↔ (V₂ ⊓ V₁ᗮ).starProjection z = 0 := by
  rw [eq_comm, ← sub_eq_zero, norm_starProjection_sq_sub_eq h z, sq_eq_zero_iff, norm_eq_zero,
    starProjection_inf_orthogonal_eq_sub h z]

/-- If `z ∈ V₁` and `V₁ ≤ V₂`, then `‖V₂.starProjection z‖ ^ 2 = ‖z‖ ^ 2`. -/
theorem norm_starProjection_sq_eq_norm_sq_of_mem_of_le {V₁ V₂ : Submodule ℝ H}
    [V₂.HasOrthogonalProjection] {z : H} (hz : z ∈ V₁) (h : V₁ ≤ V₂) :
    ‖V₂.starProjection z‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [V₂.starProjection_eq_self_iff.2 (h hz)]

private lemma sub_add_starProjection_mem_orthogonal_of_le {V N : Submodule ℝ H}
    [V.HasOrthogonalProjection] [N.HasOrthogonalProjection] (hN : N ≤ Vᗮ) (z : H) :
    z - (V.starProjection z + N.starProjection z) ∈ (V ⊔ N)ᗮ := by
  rw [mem_orthogonal]
  intro w hw
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.mp hw
  have h1 : ⟪u, z - V.starProjection z⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact V.starProjection_inner_eq_zero z u hu
  have h2 : ⟪v, z - N.starProjection z⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact N.starProjection_inner_eq_zero z v hv
  have h3 : ⟪u, N.starProjection z⟫_ℝ = 0 :=
    hN (N.starProjection_apply_mem z) u hu
  have h4 : ⟪v, V.starProjection z⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact hN hv (V.starProjection z) (V.starProjection_apply_mem z)
  have hd1 : z - (V.starProjection z + N.starProjection z) =
      (z - V.starProjection z) - N.starProjection z := by abel
  have hd2 : z - (V.starProjection z + N.starProjection z) =
      (z - N.starProjection z) - V.starProjection z := by abel
  rw [inner_add_left, hd1, inner_sub_right, h1, h3, sub_zero, zero_add,
    ← hd1, hd2, inner_sub_right, h2, h4, sub_zero]

/-- When `N ≤ Vᗮ`, the orthogonal projection onto `V ⊔ N` splits as the sum of the orthogonal
projections onto `V` and `N`. -/
theorem starProjection_sup_of_le_orthogonal {V N : Submodule ℝ H}
    [V.HasOrthogonalProjection] [N.HasOrthogonalProjection] [(V ⊔ N).HasOrthogonalProjection]
    (hN : N ≤ Vᗮ) (z : H) :
    (V ⊔ N).starProjection z = V.starProjection z + N.starProjection z :=
  (V ⊔ N).eq_starProjection_of_mem_orthogonal
    (add_mem_sup (V.starProjection_apply_mem z) (N.starProjection_apply_mem z))
    (sub_add_starProjection_mem_orthogonal_of_le hN z)

/-- When `N ≤ Vᗮ`, squared norms of orthogonal projections onto `V ⊔ N` split orthogonally:
`‖(V ⊔ N).starProjection z‖ ^ 2 = ‖V.starProjection z‖ ^ 2 + ‖N.starProjection z‖ ^ 2`. -/
theorem norm_starProjection_sup_sq_of_le_orthogonal {V N : Submodule ℝ H}
    [V.HasOrthogonalProjection] [N.HasOrthogonalProjection] [(V ⊔ N).HasOrthogonalProjection]
    (hN : N ≤ Vᗮ) (z : H) :
    ‖(V ⊔ N).starProjection z‖ ^ 2 = ‖V.starProjection z‖ ^ 2 + ‖N.starProjection z‖ ^ 2 := by
  have horth : ⟪V.starProjection z, N.starProjection z⟫_ℝ = 0 :=
    hN (N.starProjection_apply_mem z) (V.starProjection z) (V.starProjection_apply_mem z)
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (V.starProjection z) (N.starProjection z) horth
  rw [starProjection_sup_of_le_orthogonal hN z]
  nlinarith [sq (‖V.starProjection z + N.starProjection z‖), sq (‖V.starProjection z‖),
    sq (‖N.starProjection z‖)]

/-- When `N ≤ Vᗮ`, projecting `z - V.starProjection z` onto `N` equals `N.starProjection z`. -/
theorem starProjection_sub_of_le_orthogonal {V N : Submodule ℝ H}
    [V.HasOrthogonalProjection] [N.HasOrthogonalProjection] (hN : N ≤ Vᗮ) (z : H) :
    N.starProjection (z - V.starProjection z) = N.starProjection z := by
  have hV_mem : V.starProjection z ∈ Nᗮ :=
    orthogonal_le hN (V.le_orthogonal_orthogonal (V.starProjection_apply_mem z))
  rw [map_sub, (N.starProjection_apply_eq_zero_iff).2 hV_mem, sub_zero]

/-! ### One-step normal augmentation -/

/-- Orthogonalizing `w` against `V` preserves the augmented span:
`V ⊔ (ℝ ∙ w) = V ⊔ (ℝ ∙ (w - V.starProjection w))`. -/
theorem sup_span_singleton_eq_sup_span_sub_starProjection
    (V : Submodule ℝ H) [V.HasOrthogonalProjection] (w : H) :
    V ⊔ (ℝ ∙ w) = V ⊔ (ℝ ∙ (w - V.starProjection w)) := by
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
  · rw [span_singleton_le_iff_mem]
    have hmem : V.starProjection w + (w - V.starProjection w) ∈
        V ⊔ (ℝ ∙ (w - V.starProjection w)) :=
      add_mem (mem_sup_left (V.starProjection_apply_mem w))
        (mem_sup_right (mem_span_singleton_self _))
    rwa [add_sub_cancel] at hmem
  · rw [span_singleton_le_iff_mem]
    exact sub_mem (mem_sup_right (mem_span_singleton_self w))
      (mem_sup_left (V.starProjection_apply_mem w))

end MonotonicityAndOrthogonalSum

section SupSpanSingleton

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Augmenting a subspace admitting an orthogonal projection by a singleton span also admits an
orthogonal projection. -/
scoped instance instHasOrthogonalProjectionSupSpanSingleton
    (V : Submodule 𝕜 H) [V.HasOrthogonalProjection] (w : H) :
    (V ⊔ (𝕜 ∙ w)).HasOrthogonalProjection := by
  set u : H := w - V.starProjection w
  have huV : u ∈ Vᗮ := V.sub_starProjection_mem_orthogonal w
  have hsup : V ⊔ (𝕜 ∙ w) = V ⊔ (𝕜 ∙ u) := by
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
    · rw [span_singleton_le_iff_mem]
      have hmem : V.starProjection w + u ∈ V ⊔ (𝕜 ∙ u) :=
        add_mem (mem_sup_left (V.starProjection_apply_mem w))
          (mem_sup_right (mem_span_singleton_self _))
      rwa [add_sub_cancel] at hmem
    · rw [span_singleton_le_iff_mem]
      exact sub_mem (mem_sup_right (mem_span_singleton_self w))
        (mem_sup_left (V.starProjection_apply_mem w))
  rw [hsup]
  refine ⟨fun z ↦ ⟨V.starProjection z + (𝕜 ∙ u).starProjection z,
    add_mem_sup (V.starProjection_apply_mem z) ((𝕜 ∙ u).starProjection_apply_mem z), ?_⟩⟩
  rw [← inf_orthogonal, Submodule.mem_inf]
  refine ⟨?_, ?_⟩
  · rw [mem_orthogonal']
    intro m hm
    have h1 : ⟪z - V.starProjection z, m⟫_𝕜 = 0 := V.starProjection_inner_eq_zero z m hm
    have h2 : ⟪(𝕜 ∙ u).starProjection z, m⟫_𝕜 = 0 := by
      obtain ⟨c, hc⟩ := mem_span_singleton.mp ((𝕜 ∙ u).starProjection_apply_mem z)
      rw [← hc, inner_smul_left, (mem_orthogonal' V u).mp huV m hm, mul_zero]
    rw [sub_add_eq_sub_sub, inner_sub_left, h1, h2, sub_zero]
  · rw [mem_orthogonal_singleton_iff_inner_left]
    have h1 : ⟪z - (𝕜 ∙ u).starProjection z, u⟫_𝕜 = 0 :=
      (𝕜 ∙ u).starProjection_inner_eq_zero z u (mem_span_singleton_self u)
    have h2 : ⟪V.starProjection z, u⟫_𝕜 = 0 := by
      rw [inner_eq_zero_symm]
      exact (mem_orthogonal' V u).mp huV _ (V.starProjection_apply_mem z)
    rw [show z - (V.starProjection z + (𝕜 ∙ u).starProjection z) =
        (z - (𝕜 ∙ u).starProjection z) - V.starProjection z by abel,
      inner_sub_left, h1, h2, sub_zero]

end SupSpanSingleton

section OneStepAugmentationReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Rank-one orthogonal projection squared norm formula, holding for every `u z : H` (including
`u = 0` under totalized division by zero):
`‖(ℝ ∙ u).starProjection z‖ ^ 2 = ⟪z, u⟫_ℝ ^ 2 / ‖u‖ ^ 2`. -/
theorem norm_starProjection_span_singleton_sq (u z : H) :
    ‖(ℝ ∙ u).starProjection z‖ ^ 2 = ⟪z, u⟫_ℝ ^ 2 / ‖u‖ ^ 2 := by
  by_cases hu : u = 0
  · simp [hu, span_zero_singleton]
  · have hu_norm : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
    rw [starProjection_singleton ℝ z, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow,
      real_inner_comm]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    field_simp [hu_norm]

/-- One-step normal augmentation formula for the squared orthogonal projection norm:
`‖(V ⊔ (ℝ ∙ w)).starProjection z‖ ^ 2 =`
`‖V.starProjection z‖ ^ 2 + ‖(ℝ ∙ (w - V.starProjection w)).starProjection z‖ ^ 2`. -/
theorem norm_starProjection_sup_span_singleton_sq
    (V : Submodule ℝ H) [V.HasOrthogonalProjection] (w z : H) :
    ‖(V ⊔ (ℝ ∙ w)).starProjection z‖ ^ 2 =
      ‖V.starProjection z‖ ^ 2 + ‖(ℝ ∙ (w - V.starProjection w)).starProjection z‖ ^ 2 := by
  have hle : ℝ ∙ (w - V.starProjection w) ≤ Vᗮ :=
    (span_singleton_le_iff_mem _ _).2 (V.sub_starProjection_mem_orthogonal w)
  have heq := sup_span_singleton_eq_sup_span_sub_starProjection V w
  have : (V ⊔ (ℝ ∙ (w - V.starProjection w))).HasOrthogonalProjection :=
    heq ▸ V.instHasOrthogonalProjectionSupSpanSingleton w
  simpa only [← heq] using norm_starProjection_sup_sq_of_le_orthogonal hle z

/-- Bessel-type lower bound on the squared residual norm along any vector `u ∈ Vᗮ`:
`⟪z, u⟫_ℝ ^ 2 / ‖u‖ ^ 2 ≤ ‖z - V.starProjection z‖ ^ 2`. -/
theorem norm_sub_starProjection_sq_ge_of_mem_orthogonal
    (V : Submodule ℝ H) [V.HasOrthogonalProjection] {u : H} (hu : u ∈ Vᗮ) (z : H) :
    ⟪z, u⟫_ℝ ^ 2 / ‖u‖ ^ 2 ≤ ‖z - V.starProjection z‖ ^ 2 := by
  have hinner : ⟪z - V.starProjection z, u⟫_ℝ = ⟪z, u⟫_ℝ := by
    rw [inner_sub_left, hu (V.starProjection z) (V.starProjection_apply_mem z), sub_zero]
  rw [← hinner, ← norm_starProjection_span_singleton_sq u (z - V.starProjection z)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((ℝ ∙ u).norm_starProjection_apply_le (z - V.starProjection z)) 2

/-- Equality holds in `Submodule.norm_sub_starProjection_sq_ge_of_mem_orthogonal` if and only if
`z - V.starProjection z ∈ ℝ ∙ u` (holding for all `u ∈ Vᗮ`, including both `u ≠ 0` and the
degenerate case `u = 0` where both sides vanish iff `z ∈ V`). -/
theorem norm_sub_starProjection_sq_eq_iff_of_mem_orthogonal
    (V : Submodule ℝ H) [V.HasOrthogonalProjection] {u : H} (hu : u ∈ Vᗮ) (z : H) :
    ⟪z, u⟫_ℝ ^ 2 / ‖u‖ ^ 2 = ‖z - V.starProjection z‖ ^ 2 ↔
      z - V.starProjection z ∈ ℝ ∙ u := by
  have hinner : ⟪z - V.starProjection z, u⟫_ℝ = ⟪z, u⟫_ℝ := by
    rw [inner_sub_left, hu (V.starProjection z) (V.starProjection_apply_mem z), sub_zero]
  rw [← hinner, ← norm_starProjection_span_singleton_sq u (z - V.starProjection z),
    sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), (ℝ ∙ u).mem_iff_norm_starProjection]

end OneStepAugmentationReal

/-! ### Linear-isometric equivalence transfer -/

section IsometricTransfer

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Orthogonal projection commutes with a linear isometric equivalence `e : H₁ ≃ₗᵢ[ℝ] H₂`:
`(V.map e.toLinearEquiv.toLinearMap).starProjection (e z) = e (V.starProjection z)`. -/
theorem starProjection_map_linearIsometryEquiv
    (V : Submodule ℝ H₁) [V.HasOrthogonalProjection] (e : H₁ ≃ₗᵢ[ℝ] H₂)
    [(V.map e.toLinearEquiv.toLinearMap).HasOrthogonalProjection] (z : H₁) :
    (V.map e.toLinearEquiv.toLinearMap).starProjection (e z) = e (V.starProjection z) :=
  (e.toLinearIsometry.map_starProjection' V z).symm

/-- Linear isometric equivalence preserves the norm of orthogonal projections:
`‖(V.map e.toLinearEquiv.toLinearMap).starProjection (e z)‖ = ‖V.starProjection z‖`. -/
theorem norm_starProjection_map_linearIsometryEquiv
    (V : Submodule ℝ H₁) [V.HasOrthogonalProjection] (e : H₁ ≃ₗᵢ[ℝ] H₂)
    [(V.map e.toLinearEquiv.toLinearMap).HasOrthogonalProjection] (z : H₁) :
    ‖(V.map e.toLinearEquiv.toLinearMap).starProjection (e z)‖ = ‖V.starProjection z‖ := by
  rw [starProjection_map_linearIsometryEquiv V e z, e.norm_map]

end IsometricTransfer

end Submodule
