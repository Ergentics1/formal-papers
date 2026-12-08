module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Analysis.InnerProductSpace.Projection.Trace
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius

/-!
# Operator Projection Grassmannians, Hilbert–Schmidt Norms, and Tilt-Trace Identities

On a finite-dimensional real inner product space `E`, Allard's varifold theory models unoriented
tangent `k`-planes via their orthogonal projections inside the Banach `⋆`-algebra `E →L[ℝ] E`.
This module develops the operator-theoretic and topological foundations of the rank-`k` projection
Grassmannian `MeasureTheory.projectionGrassmannian E k` and the squared Hilbert–Schmidt norm
`ContinuousLinearMap.hilbertSchmidtNormSq`:

1. The complementary endomorphism `ContinuousLinearMap.orthCompl` (`I_E - P`) and the squared
   Hilbert–Schmidt norm `ContinuousLinearMap.hilbertSchmidtNormSq` (`tr (A† ∘ A)`), bridged
   directly to `TauCeti.UnitarilyInvariantSeminorm.frobenius` via
   `LinearMap.trace_adjoint_comp_self_eq_sum_norm_apply_sq`, together with orthonormal-basis sums,
   definiteness, and operator-norm / pointwise Cauchy–Schwarz bounds.
2. The rank-`k` orthogonal projection Grassmannian `MeasureTheory.projectionGrassmannian E k`
   consisting of self-adjoint idempotent continuous linear endomorphisms of trace `k`, its
   compactness and Borel measurability in `E →L[ℝ] E`, operator and Hilbert–Schmidt norm formulas,
   and exact nonemptiness range `k ≤ Module.finrank ℝ E`.
3. The explicit bijection `MeasureTheory.submoduleEquivProjectionGrassmannian E k` between
   `k`-dimensional linear subspaces `{W : Submodule ℝ E // Module.finrank ℝ W = k}` and
   `MeasureTheory.projectionGrassmannian E k` sending `W ↦ W.starProjection` with inverse
   `P ↦ LinearMap.range P.toLinearMap`.
4. Orthogonal complementation `P₀.orthCompl ∈ projectionGrassmannian E (Module.finrank ℝ E - k)` and
   Allard's tilt-trace identities relating `(P - P₀).hilbertSchmidtNormSq`,
   `LinearMap.trace ℝ E (P.comp P₀.orthCompl).toLinearMap`,
   `(k : ℝ) - LinearMap.trace ℝ E (P.comp P₀).toLinearMap`, and
   `(P.comp P₀.orthCompl).hilbertSchmidtNormSq`, together with concrete planar witnesses on
   `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `ContinuousLinearMap.orthCompl`: complementary continuous linear endomorphism `I_E - P`.
- `ContinuousLinearMap.hilbertSchmidtNormSq`: squared Hilbert–Schmidt norm
  `LinearMap.trace ℝ E (A.adjoint.comp A).toLinearMap`.
- `ContinuousLinearMap.hilbertSchmidtNormSq_eq_frobenius_sq`,
  `ContinuousLinearMap.hilbertSchmidtNormSq_eq_sum_norm_sq`,
  `ContinuousLinearMap.hilbertSchmidtNormSq_eq_zero_iff`,
  `ContinuousLinearMap.norm_apply_sq_le_hilbertSchmidtNormSq_mul_norm_sq`,
  `ContinuousLinearMap.norm_sq_le_hilbertSchmidtNormSq`: Frobenius bridge, basis expansion,
  definiteness, and Cauchy–Schwarz bounds.
- `MeasureTheory.projectionGrassmannian`: rank-`k` orthogonal projection Grassmannian in
  `E →L[ℝ] E`.
- `MeasureTheory.isClosed_projectionGrassmannian`,
  `MeasureTheory.isBounded_projectionGrassmannian`,
  `MeasureTheory.isCompact_projectionGrassmannian`,
  `MeasureTheory.measurableSet_projectionGrassmannian`,
  `MeasureTheory.nonempty_projectionGrassmannian_iff`: topological, Borel, and dimension properties
  of `projectionGrassmannian E k`.
- `MeasureTheory.submoduleEquivProjectionGrassmannian`: explicit equivalence
  `{W : Submodule ℝ E // Module.finrank ℝ W = k} ≃ projectionGrassmannian E k`.
- `MeasureTheory.orthCompl_mem_projectionGrassmannian`,
  `MeasureTheory.sub_hilbertSchmidtNormSq_eq_two_mul_trace_comp_orthCompl`,
  `MeasureTheory.sub_hilbertSchmidtNormSq_eq_two_mul_sub_trace`,
  `MeasureTheory.comp_orthCompl_hilbertSchmidtNormSq`: complement Grassmannian membership and
  Allard's tilt-trace identities.
- `MeasureTheory.planarHorizontalProj_mem_projectionGrassmannian`,
  `MeasureTheory.not_mem_projectionGrassmannian_id_fin_two`,
  `MeasureTheory.exists_mem_and_notMem_projectionGrassmannian_fin_two`: planar witnesses on
  `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

open Set Module Topology
open scoped InnerProductSpace

/-! ### Complementary Continuous Linear Endomorphisms -/

namespace ContinuousLinearMap

section OrthCompl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The complementary continuous linear endomorphism `I_E - P` of `P : E →L[ℝ] E`. When `P` is the
orthogonal projection onto a closed subspace `W`, `P.orthCompl` is the orthogonal projection onto
`Wᗮ`. -/
def orthCompl (P : E →L[ℝ] E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - P

/-- Definitional unfolding of `ContinuousLinearMap.orthCompl`. -/
theorem orthCompl_def (P : E →L[ℝ] E) : P.orthCompl = ContinuousLinearMap.id ℝ E - P := rfl

/-- Rewrites `P.orthCompl` in ring notation as `1 - P`. -/
theorem orthCompl_eq_one_sub (P : E →L[ℝ] E) : P.orthCompl = 1 - P := rfl

/-- Pointwise evaluation of `P.orthCompl`: `P.orthCompl v = v - P v`. -/
@[simp, grind =]
theorem orthCompl_apply (P : E →L[ℝ] E) (v : E) : P.orthCompl v = v - P v := rfl

/-- Underlying linear map of `P.orthCompl`: `LinearMap.id - P.toLinearMap`. -/
@[simp, grind =]
theorem toLinearMap_orthCompl (P : E →L[ℝ] E) :
    P.orthCompl.toLinearMap = LinearMap.id - P.toLinearMap := rfl

/-- The complementary endomorphism of `0` is `ContinuousLinearMap.id ℝ E`. -/
@[simp, grind =]
theorem orthCompl_zero : (0 : E →L[ℝ] E).orthCompl = ContinuousLinearMap.id ℝ E := by
  ext; simp

/-- The complementary endomorphism of `ContinuousLinearMap.id ℝ E` is `0`. -/
@[simp, grind =]
theorem orthCompl_id : (ContinuousLinearMap.id ℝ E).orthCompl = 0 := by
  ext; simp

/-- `ContinuousLinearMap.orthCompl` is an involution: `P.orthCompl.orthCompl = P`. -/
@[simp, grind =]
theorem orthCompl_orthCompl (P : E →L[ℝ] E) : P.orthCompl.orthCompl = P := by
  ext; simp

/-- `P` and `P.orthCompl` sum to the identity operator `ContinuousLinearMap.id ℝ E`. -/
@[simp, grind =]
theorem add_orthCompl (P : E →L[ℝ] E) : P + P.orthCompl = ContinuousLinearMap.id ℝ E := by
  ext; simp

/-- `P.orthCompl` and `P` sum to the identity operator `ContinuousLinearMap.id ℝ E`. -/
@[simp, grind =]
theorem orthCompl_add (P : E →L[ℝ] E) : P.orthCompl + P = ContinuousLinearMap.id ℝ E := by
  ext; simp

/-- Composing an idempotent endomorphism `P` on the right with `P.orthCompl` gives `0`. -/
theorem comp_orthCompl_of_isIdempotentElem {P : E →L[ℝ] E} (hP : IsIdempotentElem P) :
    P.comp P.orthCompl = 0 :=
  hP.mul_one_sub_self

/-- Composing an idempotent endomorphism `P` on the left with `P.orthCompl` gives `0`. -/
theorem orthCompl_comp_of_isIdempotentElem {P : E →L[ℝ] E} (hP : IsIdempotentElem P) :
    P.orthCompl.comp P = 0 :=
  hP.one_sub_mul_self

/-- If `P` is idempotent, then `P.orthCompl` is idempotent. -/
theorem isIdempotentElem_orthCompl {P : E →L[ℝ] E} (hP : IsIdempotentElem P) :
    IsIdempotentElem P.orthCompl :=
  hP.one_sub

/-- `P.orthCompl` is idempotent if and only if `P` is idempotent. -/
@[simp]
theorem isIdempotentElem_orthCompl_iff {P : E →L[ℝ] E} :
    IsIdempotentElem P.orthCompl ↔ IsIdempotentElem P :=
  ⟨fun h ↦ P.orthCompl_orthCompl ▸ isIdempotentElem_orthCompl h, isIdempotentElem_orthCompl⟩

end OrthCompl

section OrthComplInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a subspace `W` admitting an orthogonal projection, `W.starProjection.orthCompl` equals
`Wᗮ.starProjection`. -/
@[simp]
theorem starProjection_orthCompl (W : Submodule ℝ E) [W.HasOrthogonalProjection] :
    W.starProjection.orthCompl = Wᗮ.starProjection :=
  (Submodule.starProjection_orthogonal W).symm

/-- The adjoint of `P.orthCompl` is `P.adjoint.orthCompl`. -/
@[simp]
theorem adjoint_orthCompl [CompleteSpace E] (P : E →L[ℝ] E) :
    P.orthCompl.adjoint = P.adjoint.orthCompl := by
  rw [orthCompl_eq_one_sub, orthCompl_eq_one_sub, map_sub, adjoint_one]

/-- If `P` is self-adjoint, then `P.orthCompl` is self-adjoint. -/
theorem isSelfAdjoint_orthCompl [CompleteSpace E] {P : E →L[ℝ] E} (hP : IsSelfAdjoint P) :
    IsSelfAdjoint P.orthCompl :=
  (IsSelfAdjoint.one _).sub hP

/-- `P.orthCompl` is self-adjoint if and only if `P` is self-adjoint. -/
@[simp]
theorem isSelfAdjoint_orthCompl_iff [CompleteSpace E] {P : E →L[ℝ] E} :
    IsSelfAdjoint P.orthCompl ↔ IsSelfAdjoint P :=
  ⟨fun h ↦ P.orthCompl_orthCompl ▸ isSelfAdjoint_orthCompl h, isSelfAdjoint_orthCompl⟩

/-- The trace of `P.orthCompl` on a finite-dimensional real inner product space `E` equals
`Module.finrank ℝ E - LinearMap.trace ℝ E P.toLinearMap`. -/
theorem trace_orthCompl [FiniteDimensional ℝ E] (P : E →L[ℝ] E) :
    LinearMap.trace ℝ E P.orthCompl.toLinearMap =
      Module.finrank ℝ E - LinearMap.trace ℝ E P.toLinearMap := by
  rw [toLinearMap_orthCompl, map_sub, LinearMap.trace_id]

end OrthComplInner

/-! ### Squared Hilbert–Schmidt Norm and Frobenius Bridge -/

section HilbertSchmidtNormSq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The squared Hilbert–Schmidt norm (or squared Frobenius norm)
`‖A‖_HS^2 = tr (A† ∘ A)` of a continuous linear endomorphism `A : E →L[ℝ] E` on a
finite-dimensional real inner product space `E`. -/
noncomputable def hilbertSchmidtNormSq (A : E →L[ℝ] E) : ℝ :=
  LinearMap.trace ℝ E (A.adjoint.comp A).toLinearMap

/-- Definitional unfolding of `ContinuousLinearMap.hilbertSchmidtNormSq`. -/
theorem hilbertSchmidtNormSq_def (A : E →L[ℝ] E) :
    A.hilbertSchmidtNormSq = LinearMap.trace ℝ E (A.adjoint.comp A).toLinearMap := rfl

private lemma toLinearMap_adjoint_eq (A : E →L[ℝ] E) :
    A.adjoint.toLinearMap = LinearMap.adjoint A.toLinearMap := by
  refine (LinearMap.eq_adjoint_iff A.adjoint.toLinearMap A.toLinearMap).mpr fun x y ↦ ?_
  exact A.adjoint_inner_left y x

/-- Orthonormal basis expansion of the squared Hilbert–Schmidt norm:
`A.hilbertSchmidtNormSq = ∑ i, ‖A (b i)‖ ^ 2` for every orthonormal basis `b` of `E`. -/
theorem hilbertSchmidtNormSq_eq_sum_norm_sq {ι : Type*} [Fintype ι] (A : E →L[ℝ] E)
    (b : OrthonormalBasis ι ℝ E) :
    A.hilbertSchmidtNormSq = ∑ i, ‖A (b i)‖ ^ 2 := by
  rw [hilbertSchmidtNormSq_def, ContinuousLinearMap.toLinearMap_comp, toLinearMap_adjoint_eq]
  exact A.toLinearMap.trace_adjoint_comp_self_eq_sum_norm_apply_sq b

/-- Explicit bridge to `TauCeti`'s unitarily invariant Frobenius seminorm:
`A.hilbertSchmidtNormSq` equals the square of
`TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ E E A.toLinearMap`. -/
theorem hilbertSchmidtNormSq_eq_frobenius_sq (A : E →L[ℝ] E) :
    A.hilbertSchmidtNormSq =
      TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ E E A.toLinearMap ^ 2 := by
  rw [A.hilbertSchmidtNormSq_eq_sum_norm_sq (stdOrthonormalBasis ℝ E),
    TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply (stdOrthonormalBasis ℝ E)]
  rfl

/-- The squared Hilbert–Schmidt norm of `0` is `0`. -/
@[simp, grind =]
theorem hilbertSchmidtNormSq_zero : (0 : E →L[ℝ] E).hilbertSchmidtNormSq = 0 := by
  simp [hilbertSchmidtNormSq_def]

/-- Negation preserves the squared Hilbert–Schmidt norm. -/
@[simp, grind =]
theorem hilbertSchmidtNormSq_neg (A : E →L[ℝ] E) :
    (-A).hilbertSchmidtNormSq = A.hilbertSchmidtNormSq := by
  simp [hilbertSchmidtNormSq_def]

/-- Scaling an endomorphism by `c : ℝ` multiplies its squared Hilbert–Schmidt norm by `c ^ 2`. -/
@[simp, grind =]
theorem hilbertSchmidtNormSq_smul (c : ℝ) (A : E →L[ℝ] E) :
    (c • A).hilbertSchmidtNormSq = c ^ 2 * A.hilbertSchmidtNormSq := by
  rw [hilbertSchmidtNormSq_def, hilbertSchmidtNormSq_def, map_smulₛₗ, starRingEnd_apply,
    star_trivial, smul_comp, comp_smul, smul_smul, ← sq, toLinearMap_smul, map_smul, smul_eq_mul]

/-- Taking the adjoint preserves the squared Hilbert–Schmidt norm. -/
@[simp, grind =]
theorem hilbertSchmidtNormSq_adjoint (A : E →L[ℝ] E) :
    A.adjoint.hilbertSchmidtNormSq = A.hilbertSchmidtNormSq := by
  rw [hilbertSchmidtNormSq_def, hilbertSchmidtNormSq_def, adjoint_adjoint, toLinearMap_comp,
    toLinearMap_comp, LinearMap.trace_comp_comm']

/-- The squared Hilbert–Schmidt norm of `ContinuousLinearMap.id ℝ E` equals
`Module.finrank ℝ E`. -/
@[simp]
theorem hilbertSchmidtNormSq_id :
    (ContinuousLinearMap.id ℝ E).hilbertSchmidtNormSq = Module.finrank ℝ E := by
  rw [hilbertSchmidtNormSq_def, adjoint_id, id_comp, coe_id, LinearMap.trace_id]

/-- Symmetry of squared Hilbert–Schmidt distance: `(A - B).hilbertSchmidtNormSq =
(B - A).hilbertSchmidtNormSq`. -/
theorem sub_hilbertSchmidtNormSq_comm (A B : E →L[ℝ] E) :
    (A - B).hilbertSchmidtNormSq = (B - A).hilbertSchmidtNormSq := by
  rw [← neg_sub B A, hilbertSchmidtNormSq_neg]

/-- Nonnegativity of the squared Hilbert–Schmidt norm. -/
theorem hilbertSchmidtNormSq_nonneg (A : E →L[ℝ] E) : 0 ≤ A.hilbertSchmidtNormSq := by
  rw [A.hilbertSchmidtNormSq_eq_sum_norm_sq (stdOrthonormalBasis ℝ E)]
  positivity

/-- Definiteness of the squared Hilbert–Schmidt norm: `A.hilbertSchmidtNormSq = 0 ↔ A = 0`. -/
@[simp, grind =]
theorem hilbertSchmidtNormSq_eq_zero_iff {A : E →L[ℝ] E} :
    A.hilbertSchmidtNormSq = 0 ↔ A = 0 := by
  let b := stdOrthonormalBasis ℝ E
  rw [A.hilbertSchmidtNormSq_eq_sum_norm_sq b,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h ↦ ContinuousLinearMap.coe_inj.mp (b.toBasis.ext fun i ↦ ?_),
    fun h _ _ ↦ by simp [h]⟩
  simpa using sq_eq_zero_iff.mp (h i (Finset.mem_univ i))

/-- Strict positivity of the squared Hilbert–Schmidt norm for nonzero endomorphisms. -/
theorem hilbertSchmidtNormSq_pos_iff {A : E →L[ℝ] E} :
    0 < A.hilbertSchmidtNormSq ↔ A ≠ 0 :=
  ⟨fun h h0 ↦ by simp [h0] at h,
    fun h ↦ lt_of_le_of_ne A.hilbertSchmidtNormSq_nonneg
      (Ne.symm (hilbertSchmidtNormSq_eq_zero_iff.not.mpr h))⟩

/-- Pointwise Cauchy–Schwarz bound: `‖A v‖ ^ 2 ≤ A.hilbertSchmidtNormSq * ‖v‖ ^ 2` for every
`v : E`. -/
theorem norm_apply_sq_le_hilbertSchmidtNormSq_mul_norm_sq (A : E →L[ℝ] E) (v : E) :
    ‖A v‖ ^ 2 ≤ A.hilbertSchmidtNormSq * ‖v‖ ^ 2 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    let u : Unit → E := fun _ ↦ ‖v‖⁻¹ • v
    have hu : Orthonormal ℝ u :=
      ⟨fun _ ↦ norm_smul_inv_norm hv, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
    have hle := A.toLinearMap.sum_sq_norm_apply_orthonormal_le (stdOrthonormalBasis ℝ E) hu
    simp only [Fintype.sum_unique, ContinuousLinearMap.coe_coe,
      ← A.hilbertSchmidtNormSq_eq_sum_norm_sq (stdOrthonormalBasis ℝ E)] at hle
    have hAu : ‖A (u default)‖ ^ 2 = ‖v‖⁻¹ ^ 2 * ‖A v‖ ^ 2 := by
      simp [u, map_smul, norm_smul, mul_pow]
    rw [hAu] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖v‖)
    calc ‖A v‖ ^ 2 = (‖v‖⁻¹ ^ 2 * ‖A v‖ ^ 2) * ‖v‖ ^ 2 := by field_simp
      _ ≤ A.hilbertSchmidtNormSq * ‖v‖ ^ 2 := hmul

/-- Operator-norm bound: the squared operator norm `‖A‖ ^ 2` is bounded above by
`A.hilbertSchmidtNormSq`. -/
theorem norm_sq_le_hilbertSchmidtNormSq (A : E →L[ℝ] E) :
    ‖A‖ ^ 2 ≤ A.hilbertSchmidtNormSq := by
  have hbound : ‖A‖ ≤ √A.hilbertSchmidtNormSq := by
    refine A.opNorm_le_bound (Real.sqrt_nonneg _) fun v ↦ ?_
    calc ‖A v‖ = √(‖A v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg (A v))).symm
      _ ≤ √(A.hilbertSchmidtNormSq * ‖v‖ ^ 2) :=
          Real.sqrt_le_sqrt (A.norm_apply_sq_le_hilbertSchmidtNormSq_mul_norm_sq v)
      _ = √A.hilbertSchmidtNormSq * ‖v‖ := by
          rw [Real.sqrt_mul A.hilbertSchmidtNormSq_nonneg, Real.sqrt_sq (norm_nonneg v)]
  calc ‖A‖ ^ 2 ≤ √A.hilbertSchmidtNormSq ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg A) hbound 2
    _ = A.hilbertSchmidtNormSq := Real.sq_sqrt A.hilbertSchmidtNormSq_nonneg

end HilbertSchmidtNormSq

end ContinuousLinearMap

/-! ### Projection Grassmannian, Subspace Equivalence, and Allard's Tilt-Trace Identities -/

namespace MeasureTheory

section ProjectionGrassmannian

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The rank-`k` operator projection Grassmannian `Gr_k(E) ⊆ E →L[ℝ] E` on a finite-dimensional
real inner product space `E`, consisting of all continuous linear endomorphisms `P` that are
self-adjoint (`IsSelfAdjoint P`), idempotent (`IsIdempotentElem P`), and have trace `k`. -/
def projectionGrassmannian (k : ℕ) : Set (E →L[ℝ] E) :=
  {P | IsSelfAdjoint P ∧ IsIdempotentElem P ∧ LinearMap.trace ℝ E P.toLinearMap = k}

variable {E} {k : ℕ} {P P₀ : E →L[ℝ] E}

variable (E k) in
/-- Definitional unfolding of `MeasureTheory.projectionGrassmannian`. -/
theorem projectionGrassmannian_def :
    projectionGrassmannian E k =
      {P : E →L[ℝ] E |
        IsSelfAdjoint P ∧ IsIdempotentElem P ∧ LinearMap.trace ℝ E P.toLinearMap = k} := rfl

/-- Membership characterization for `MeasureTheory.projectionGrassmannian E k`. -/
@[simp, grind =]
theorem mem_projectionGrassmannian_iff :
    P ∈ projectionGrassmannian E k ↔
      IsSelfAdjoint P ∧ IsIdempotentElem P ∧ LinearMap.trace ℝ E P.toLinearMap = k := Iff.rfl

/-- Every operator in `projectionGrassmannian E k` is self-adjoint. -/
theorem isSelfAdjoint_of_mem_projectionGrassmannian (hP : P ∈ projectionGrassmannian E k) :
    IsSelfAdjoint P := hP.1

/-- Every operator in `projectionGrassmannian E k` is idempotent. -/
theorem isIdempotentElem_of_mem_projectionGrassmannian (hP : P ∈ projectionGrassmannian E k) :
    IsIdempotentElem P := hP.2.1

/-- Every operator in `projectionGrassmannian E k` has trace `k`. -/
theorem trace_of_mem_projectionGrassmannian (hP : P ∈ projectionGrassmannian E k) :
    LinearMap.trace ℝ E P.toLinearMap = k := hP.2.2

/-- Every operator in `projectionGrassmannian E k` is a star projection. -/
theorem isStarProjection_of_mem_projectionGrassmannian (hP : P ∈ projectionGrassmannian E k) :
    IsStarProjection P :=
  ⟨hP.2.1, hP.1⟩

/-- Every operator in `projectionGrassmannian E k` has squared Hilbert–Schmidt norm equal to `k`. -/
theorem hilbertSchmidtNormSq_of_mem_projectionGrassmannian (hP : P ∈ projectionGrassmannian E k) :
    P.hilbertSchmidtNormSq = k := by
  have hcomp : P.adjoint.comp P = P := by
    rw [hP.1.adjoint_eq]
    exact hP.2.1.eq
  rw [ContinuousLinearMap.hilbertSchmidtNormSq_def, hcomp, hP.2.2]

/-- The orthogonal projection `W.starProjection` of any subspace `W : Submodule ℝ E` lies in
`projectionGrassmannian E (Module.finrank ℝ W)`. -/
theorem starProjection_mem_projectionGrassmannian (W : Submodule ℝ E) :
    W.starProjection ∈ projectionGrassmannian E (Module.finrank ℝ W) :=
  ⟨isSelfAdjoint_starProjection W, W.isIdempotentElem_starProjection, W.trace_starProjection⟩

/-- `W.starProjection` lies in `projectionGrassmannian E k` if and only if
`Module.finrank ℝ W = k`. -/
theorem starProjection_mem_projectionGrassmannian_iff {W : Submodule ℝ E} :
    W.starProjection ∈ projectionGrassmannian E k ↔ Module.finrank ℝ W = k := by
  simp only [mem_projectionGrassmannian_iff, isSelfAdjoint_starProjection,
    Submodule.isIdempotentElem_starProjection, Submodule.trace_starProjection, true_and,
    Nat.cast_inj]

/-- Every operator `P ∈ projectionGrassmannian E k` coincides with the orthogonal projection onto
its range `LinearMap.range P.toLinearMap`. -/
theorem starProjection_range_eq_self_of_mem_projectionGrassmannian
    (hP : P ∈ projectionGrassmannian E k) :
    (LinearMap.range P.toLinearMap).starProjection = P := by
  ext v
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (LinearMap.mem_range_self _ v) ?_
  rintro _ ⟨w, rfl⟩
  change ⟪v - P v, P w⟫_ℝ = 0
  have hPPw : P (P w) = P w := congr($(hP.2.1.eq) w)
  rw [inner_sub_left, ← P.adjoint_inner_right v (P w), hP.1.adjoint_eq, hPPw, sub_self]

/-- For every `P ∈ projectionGrassmannian E k`, the range `LinearMap.range P.toLinearMap` has
dimension `k`. -/
theorem finrank_range_of_mem_projectionGrassmannian (hP : P ∈ projectionGrassmannian E k) :
    Module.finrank ℝ (LinearMap.range P.toLinearMap) = k := by
  apply Nat.cast_injective (R := ℝ)
  rw [← Submodule.trace_starProjection (LinearMap.range P.toLinearMap),
    starProjection_range_eq_self_of_mem_projectionGrassmannian hP, hP.2.2]

variable (E k) in
/-- Explicit equivalence between `k`-dimensional linear subspaces of `E` and the operator
projection Grassmannian `projectionGrassmannian E k`, sending `W ↦ W.starProjection` with inverse
`P ↦ LinearMap.range P.toLinearMap`. -/
noncomputable def submoduleEquivProjectionGrassmannian :
    {W : Submodule ℝ E // Module.finrank ℝ W = k} ≃ projectionGrassmannian E k where
  toFun W := ⟨W.1.starProjection, starProjection_mem_projectionGrassmannian_iff.mpr W.2⟩
  invFun P := ⟨LinearMap.range P.1.toLinearMap, finrank_range_of_mem_projectionGrassmannian P.2⟩
  left_inv W := Subtype.ext (Submodule.range_starProjection W.1)
  right_inv P := Subtype.ext (starProjection_range_eq_self_of_mem_projectionGrassmannian P.2)

/-- The underlying operator of `submoduleEquivProjectionGrassmannian E k W` is
`W.1.starProjection`. -/
@[simp, grind =]
theorem coe_submoduleEquivProjectionGrassmannian_apply
    (W : {W : Submodule ℝ E // Module.finrank ℝ W = k}) :
    ((submoduleEquivProjectionGrassmannian E k W : projectionGrassmannian E k) : E →L[ℝ] E) =
      W.1.starProjection := rfl

/-- The underlying subspace of `(submoduleEquivProjectionGrassmannian E k).symm P` is the range of
`P`. -/
@[simp, grind =]
theorem coe_submoduleEquivProjectionGrassmannian_symm_apply (P : projectionGrassmannian E k) :
    ((submoduleEquivProjectionGrassmannian E k).symm P : Submodule ℝ E) =
      LinearMap.range P.1.toLinearMap := rfl

/-- Every operator in `projectionGrassmannian E k` has operator norm at most `1`. -/
theorem norm_le_one_of_mem_projectionGrassmannian (hP : P ∈ projectionGrassmannian E k) :
    ‖P‖ ≤ 1 := by
  rw [← starProjection_range_eq_self_of_mem_projectionGrassmannian hP]
  exact (LinearMap.range P.toLinearMap).starProjection_norm_le

/-- Every operator in `projectionGrassmannian E k` with `1 ≤ k` has operator norm equal to `1`. -/
theorem norm_eq_one_of_mem_projectionGrassmannian (hP : P ∈ projectionGrassmannian E k)
    (hk : 1 ≤ k) : ‖P‖ = 1 := by
  have hne : LinearMap.range P.toLinearMap ≠ ⊥ := by
    intro hbot
    have hdim := finrank_range_of_mem_projectionGrassmannian hP
    rw [hbot, finrank_bot] at hdim
    omega
  rw [← starProjection_range_eq_self_of_mem_projectionGrassmannian hP]
  exact (LinearMap.range P.toLinearMap).norm_starProjection hne

/-- Rank-zero endpoint: `projectionGrassmannian E 0 = {0}`. -/
@[simp]
theorem projectionGrassmannian_zero : projectionGrassmannian E 0 = {0} := by
  ext P
  refine ⟨fun hP ↦ ?_, ?_⟩
  · have h0 := hilbertSchmidtNormSq_of_mem_projectionGrassmannian hP
    rw [Nat.cast_zero, ContinuousLinearMap.hilbertSchmidtNormSq_eq_zero_iff] at h0
    exact h0
  · rintro rfl
    exact ⟨IsSelfAdjoint.zero _, IsIdempotentElem.zero, by simp⟩

/-- Top-rank endpoint: `projectionGrassmannian E (Module.finrank ℝ E) = {id}`. -/
theorem projectionGrassmannian_finrank :
    projectionGrassmannian E (Module.finrank ℝ E) = {ContinuousLinearMap.id ℝ E} := by
  ext P
  refine ⟨fun hP ↦ ?_, ?_⟩
  · have htop : LinearMap.range P.toLinearMap = ⊤ :=
      Submodule.eq_top_of_finrank_eq (finrank_range_of_mem_projectionGrassmannian hP)
    rw [mem_singleton_iff, ← starProjection_range_eq_self_of_mem_projectionGrassmannian hP]
    ext v
    simp [Submodule.starProjection_eq_self_iff, htop]
  · rintro rfl
    simpa [Submodule.starProjection_top] using
      starProjection_mem_projectionGrassmannian (⊤ : Submodule ℝ E)

/-- `projectionGrassmannian E k` is a closed subset of `E →L[ℝ] E`. -/
theorem isClosed_projectionGrassmannian : IsClosed (projectionGrassmannian E k) := by
  let trL : (E →L[ℝ] E) →ₗ[ℝ] ℝ :=
    (LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)
  have htr_cont : Continuous trL := trL.continuous_of_finiteDimensional
  have heq : projectionGrassmannian E k =
      {P : E →L[ℝ] E | P.adjoint = P} ∩
        ({P : E →L[ℝ] E | P * P = P} ∩ {P : E →L[ℝ] E | trL P = k}) := by
    ext P
    simp [projectionGrassmannian, IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint,
      IsIdempotentElem, trL]
  rw [heq]
  exact (isClosed_eq ContinuousLinearMap.adjoint.continuous continuous_id).inter
    ((isClosed_eq (continuous_id.mul continuous_id) continuous_id).inter
      (isClosed_eq htr_cont continuous_const))

/-- `projectionGrassmannian E k` is bounded in operator norm (`⊆ closedBall 0 1`). -/
theorem isBounded_projectionGrassmannian :
    Bornology.IsBounded (projectionGrassmannian E k) := by
  refine (Metric.isBounded_closedBall (x := (0 : E →L[ℝ] E)) (r := 1)).subset fun P hP ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_one_of_mem_projectionGrassmannian hP

/-- `projectionGrassmannian E k` is a compact subset of `E →L[ℝ] E`. -/
theorem isCompact_projectionGrassmannian : IsCompact (projectionGrassmannian E k) :=
  Metric.isCompact_of_isClosed_isBounded
    isClosed_projectionGrassmannian isBounded_projectionGrassmannian

/-- `projectionGrassmannian E k` is Borel measurable in `E →L[ℝ] E`. -/
theorem measurableSet_projectionGrassmannian [MeasurableSpace (E →L[ℝ] E)]
    [BorelSpace (E →L[ℝ] E)] : MeasurableSet (projectionGrassmannian E k) :=
  isClosed_projectionGrassmannian.measurableSet

/-- Exact dimension criterion for nonemptiness: `projectionGrassmannian E k` is nonempty if and
only if `k ≤ Module.finrank ℝ E`. -/
@[simp]
theorem nonempty_projectionGrassmannian_iff :
    (projectionGrassmannian E k).Nonempty ↔ k ≤ Module.finrank ℝ E := by
  refine ⟨fun ⟨P, hP⟩ ↦ ?_, fun hk ↦ ?_⟩
  · rw [← finrank_range_of_mem_projectionGrassmannian hP]
    exact Submodule.finrank_le _
  · let b := stdOrthonormalBasis ℝ E
    let v : Fin k → E := fun i ↦ b (Fin.castLE hk i)
    have hv : LinearIndependent ℝ v :=
      b.toBasis.linearIndependent.comp _ (Fin.castLE_injective hk)
    let W : Submodule ℝ E := Submodule.span ℝ (range v)
    have hW : Module.finrank ℝ W = k := by
      rw [finrank_span_eq_card hv, Fintype.card_fin]
    exact ⟨W.starProjection, starProjection_mem_projectionGrassmannian_iff.mpr hW⟩

/-- `projectionGrassmannian E k` is empty if and only if `Module.finrank ℝ E < k`. -/
@[simp]
theorem projectionGrassmannian_eq_empty_iff :
    projectionGrassmannian E k = ∅ ↔ Module.finrank ℝ E < k := by
  rw [← not_nonempty_iff_eq_empty, nonempty_projectionGrassmannian_iff, not_le]

/-- Every operator in `projectionGrassmannian E k` forces `k ≤ Module.finrank ℝ E`. -/
theorem le_finrank_of_mem_projectionGrassmannian (hP : P ∈ projectionGrassmannian E k) :
    k ≤ Module.finrank ℝ E :=
  nonempty_projectionGrassmannian_iff.mp ⟨P, hP⟩

/-! ### Complement Membership and Allard's Tilt-Trace Identities -/

/-- Orthogonal complementation maps `projectionGrassmannian E k` into
`projectionGrassmannian E (Module.finrank ℝ E - k)`. -/
theorem orthCompl_mem_projectionGrassmannian (hP₀ : P₀ ∈ projectionGrassmannian E k) :
    P₀.orthCompl ∈ projectionGrassmannian E (Module.finrank ℝ E - k) := by
  have hk : k ≤ Module.finrank ℝ E := le_finrank_of_mem_projectionGrassmannian hP₀
  refine ⟨ContinuousLinearMap.isSelfAdjoint_orthCompl hP₀.1,
    ContinuousLinearMap.isIdempotentElem_orthCompl hP₀.2.1, ?_⟩
  rw [ContinuousLinearMap.trace_orthCompl, hP₀.2.2, Nat.cast_sub hk]

/-- Allard's tilt-trace identity (product form): for `P, P₀ ∈ projectionGrassmannian E k`,
`(P - P₀).hilbertSchmidtNormSq = 2 * ((k : ℝ) - LinearMap.trace ℝ E (P.comp P₀).toLinearMap)`. -/
theorem sub_hilbertSchmidtNormSq_eq_two_mul_sub_trace
    (hP : P ∈ projectionGrassmannian E k) (hP₀ : P₀ ∈ projectionGrassmannian E k) :
    (P - P₀).hilbertSchmidtNormSq =
      2 * ((k : ℝ) - LinearMap.trace ℝ E (P.comp P₀).toLinearMap) := by
  have hadj : (P - P₀).adjoint = P - P₀ := by
    rw [map_sub, hP.1.adjoint_eq, hP₀.1.adjoint_eq]
  have hsq : (P - P₀).comp (P - P₀) = P - P.comp P₀ - P₀.comp P + P₀ := by
    change (P - P₀) * (P - P₀) = P - P * P₀ - P₀ * P + P₀
    rw [mul_sub, sub_mul, sub_mul, hP.2.1.eq, hP₀.2.1.eq]
    abel
  have hcomm : LinearMap.trace ℝ E (P₀.comp P).toLinearMap =
      LinearMap.trace ℝ E (P.comp P₀).toLinearMap := by
    rw [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.trace_comp_comm']
  rw [ContinuousLinearMap.hilbertSchmidtNormSq_def, hadj, hsq]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_sub, map_add,
    map_sub, hcomm, hP.2.2, hP₀.2.2]
  ring

/-- Allard's tilt-trace identity (orthogonal-complement form): for
`P, P₀ ∈ projectionGrassmannian E k`,
`(P - P₀).hilbertSchmidtNormSq = 2 * LinearMap.trace ℝ E (P.comp P₀.orthCompl).toLinearMap`. -/
theorem sub_hilbertSchmidtNormSq_eq_two_mul_trace_comp_orthCompl
    (hP : P ∈ projectionGrassmannian E k) (hP₀ : P₀ ∈ projectionGrassmannian E k) :
    (P - P₀).hilbertSchmidtNormSq =
      2 * LinearMap.trace ℝ E (P.comp P₀.orthCompl).toLinearMap := by
  have htr : LinearMap.trace ℝ E (P.comp P₀.orthCompl).toLinearMap =
      (k : ℝ) - LinearMap.trace ℝ E (P.comp P₀).toLinearMap := by
    rw [ContinuousLinearMap.orthCompl_def, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.toLinearMap_sub, map_sub, hP.2.2]
  rw [htr, sub_hilbertSchmidtNormSq_eq_two_mul_sub_trace hP hP₀]

/-- Cross-projection Hilbert–Schmidt identity for Allard's Caccioppoli tilt inequality: for
`P, P₀ ∈ projectionGrassmannian E k`,
`(P.comp P₀.orthCompl).hilbertSchmidtNormSq = 2⁻¹ * (P - P₀).hilbertSchmidtNormSq`. -/
theorem comp_orthCompl_hilbertSchmidtNormSq
    (hP : P ∈ projectionGrassmannian E k) (hP₀ : P₀ ∈ projectionGrassmannian E k) :
    (P.comp P₀.orthCompl).hilbertSchmidtNormSq = 2⁻¹ * (P - P₀).hilbertSchmidtNormSq := by
  have hQ_sa : IsSelfAdjoint P₀.orthCompl := ContinuousLinearMap.isSelfAdjoint_orthCompl hP₀.1
  have hQ_id : IsIdempotentElem P₀.orthCompl :=
    ContinuousLinearMap.isIdempotentElem_orthCompl hP₀.2.1
  have hprod : (P.comp P₀.orthCompl).adjoint.comp (P.comp P₀.orthCompl) =
      P₀.orthCompl.comp (P.comp P₀.orthCompl) := by
    rw [ContinuousLinearMap.adjoint_comp, hQ_sa.adjoint_eq, hP.1.adjoint_eq]
    change (P₀.orthCompl * P) * (P * P₀.orthCompl) = P₀.orthCompl * (P * P₀.orthCompl)
    rw [mul_assoc, ← mul_assoc P P P₀.orthCompl, hP.2.1.eq]
  have hQ_comp : P₀.orthCompl.comp P₀.orthCompl = P₀.orthCompl := hQ_id.eq
  have htr : LinearMap.trace ℝ E (P₀.orthCompl.comp (P.comp P₀.orthCompl)).toLinearMap =
      LinearMap.trace ℝ E (P.comp P₀.orthCompl).toLinearMap := by
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_comp_comm',
      ← ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.comp_assoc, hQ_comp]
  rw [ContinuousLinearMap.hilbertSchmidtNormSq_def, hprod, htr,
    sub_hilbertSchmidtNormSq_eq_two_mul_trace_comp_orthCompl hP hP₀]
  ring

/-- Pointwise cross-projection bound for Allard's Caccioppoli test field: for
`P, P₀ ∈ projectionGrassmannian E k` and every `v : E`,
`‖P (P₀.orthCompl v)‖ ^ 2 ≤ 2⁻¹ * (P - P₀).hilbertSchmidtNormSq * ‖P₀.orthCompl v‖ ^ 2`. -/
theorem norm_apply_orthCompl_sq_le
    (hP : P ∈ projectionGrassmannian E k) (hP₀ : P₀ ∈ projectionGrassmannian E k) (v : E) :
    ‖P (P₀.orthCompl v)‖ ^ 2 ≤ 2⁻¹ * (P - P₀).hilbertSchmidtNormSq * ‖P₀.orthCompl v‖ ^ 2 := by
  have hQ_id : IsIdempotentElem P₀.orthCompl :=
    ContinuousLinearMap.isIdempotentElem_orthCompl hP₀.2.1
  have hw : P (P₀.orthCompl v) = (P.comp P₀.orthCompl) (P₀.orthCompl v) := by
    have hww : P₀.orthCompl (P₀.orthCompl v) = P₀.orthCompl v := congr($hQ_id.eq v)
    rw [ContinuousLinearMap.comp_apply, hww]
  rw [hw, ← comp_orthCompl_hilbertSchmidtNormSq hP hP₀]
  exact (P.comp P₀.orthCompl).norm_apply_sq_le_hilbertSchmidtNormSq_mul_norm_sq (P₀.orthCompl v)

end ProjectionGrassmannian

/-! ### Planar Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarWitnesses

/-- Orthogonal projection onto the first coordinate axis in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarHorizontalProj :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ℝ ∙ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).starProjection

/-- Orthogonal projection onto the second coordinate axis in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarVerticalProj :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ℝ ∙ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).starProjection

/-- Positive witness: `planarHorizontalProj` belongs to
`projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1`. -/
theorem planarHorizontalProj_mem_projectionGrassmannian :
    planarHorizontalProj ∈ projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1 := by
  have hne : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0 := by
    intro h0
    have h1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 0 := by simp [h0]
    simp at h1
  rw [planarHorizontalProj, starProjection_mem_projectionGrassmannian_iff]
  exact finrank_span_singleton hne

/-- Positive witness: `planarVerticalProj` belongs to
`projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1`, and its squared Hilbert–Schmidt tilt from
`planarHorizontalProj` equals `2`. -/
theorem planarVerticalProj_mem_and_tilt_eq_two :
    planarVerticalProj ∈ projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1 ∧
      (planarHorizontalProj - planarVerticalProj).hilbertSchmidtNormSq = 2 := by
  have hne₁ : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ≠ 0 := by
    intro h0
    have h1 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 0 := by simp [h0]
    simp at h1
  have hmem : planarVerticalProj ∈ projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [planarVerticalProj, starProjection_mem_projectionGrassmannian_iff]
    exact finrank_span_singleton hne₁
  refine ⟨hmem, ?_⟩
  have horth : (ℝ ∙ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) ⟂
      (ℝ ∙ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) := by
    rw [Submodule.isOrtho_span]
    rintro _ ⟨rfl⟩ _ ⟨rfl⟩
    simp [EuclideanSpace.inner_single_right]
  have hcomp : planarHorizontalProj.comp planarVerticalProj = 0 :=
    horth.starProjection_comp_starProjection
  rw [sub_hilbertSchmidtNormSq_eq_two_mul_sub_trace
    planarHorizontalProj_mem_projectionGrassmannian hmem, hcomp]
  simp

/-- Negative witness: the identity operator on `EuclideanSpace ℝ (Fin 2)` is self-adjoint and
idempotent (of trace `2`), hence does not belong to
`projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1`. -/
theorem not_mem_projectionGrassmannian_id_fin_two :
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) ∉
      projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [mem_projectionGrassmannian_iff]
  rintro ⟨_, _, htr⟩
  rw [ContinuousLinearMap.coe_id, LinearMap.trace_id, finrank_euclideanSpace_fin] at htr
  norm_num at htr

/-- Negative witness: `(2 : ℝ) • id` on `EuclideanSpace ℝ (Fin 2)` is self-adjoint (`IsSelfAdjoint`)
but not idempotent, so it belongs to `projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) k` for no
`k : ℕ`. -/
theorem not_mem_projectionGrassmannian_two_smul_id_fin_two (k : ℕ) :
    (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) ∉
      projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) k := by
  rintro ⟨_, hidem, _⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have h := congr($hidem.eq e₀)
  have he₀ : e₀ 0 = 1 := by simp [e₀]
  have hval := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  simp [he₀] at hval

/-- Combined positive and negative witnesses for `projectionGrassmannian` on the nontrivial carrier
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_mem_and_notMem_projectionGrassmannian_fin_two :
    (∃ P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      P ∈ projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1) ∧
    (∃ Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      Q ∉ projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1) :=
  ⟨⟨planarHorizontalProj, planarHorizontalProj_mem_projectionGrassmannian⟩,
    ⟨ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)),
      not_mem_projectionGrassmannian_id_fin_two⟩⟩

end PlanarWitnesses

end MeasureTheory

end
