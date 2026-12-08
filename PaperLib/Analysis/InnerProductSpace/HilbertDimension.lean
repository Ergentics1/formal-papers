module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Hilbert Dimension of Hilbert Spaces

This module develops the Hilbert dimension `InnerProductSpace.hilbertDim 𝕜 E` (re-exporting
`TauCeti.hilbertDim 𝕜 E`) of a complete inner product space `E` over `𝕜` (`[RCLike 𝕜]`) as the
cardinality of a Hilbert basis, proves its invariance across all Hilbert bases via bipartite
countable-fiber double counting, establishes monotonicity under continuous linear maps with dense
range or trivial kernel, proves additivity for orthogonal decompositions `K ⊕ Kᗮ = E`, identifies
`hilbertDim` with `Module.finrank` in the finite-dimensional regime, and classifies Hilbert spaces
up to linear isometric equivalence by their Hilbert dimension.

## Main declarations

- Definition (`InnerProductSpace`): `InnerProductSpace.hilbertDim`,
  `InnerProductSpace.hilbertDim_def`.
- Basis-cardinal invariance (`HilbertBasis`): `HilbertBasis.card_eq_hilbertDim`,
  `HilbertBasis.card_eq_hilbertDim'`.
- Operator monotonicity and topological invariance (`ContinuousLinearMap`,
  `ContinuousLinearEquiv`, `LinearIsometryEquiv`):
  `ContinuousLinearMap.hilbertDim_le_of_denseRange`,
  `ContinuousLinearMap.hilbertDim_le_of_denseRange'`,
  `ContinuousLinearMap.hilbertDim_le_of_injective`,
  `ContinuousLinearMap.hilbertDim_le_of_injective'`,
  `ContinuousLinearEquiv.hilbertDim_eq`, `ContinuousLinearEquiv.hilbertDim_eq'`,
  `LinearIsometryEquiv.hilbertDim_eq'`.
- Subspaces and orthogonal decompositions (`Submodule`): `Submodule.hilbertDim_add_orthogonal`.
- Finite-dimensional identification and isometric classification (`InnerProductSpace`):
  `InnerProductSpace.hilbertDim_eq_finrank`,
  `InnerProductSpace.finiteDimensional_of_hilbertDim_lt_aleph0`,
  `InnerProductSpace.hilbertDim_lt_aleph0_iff_finiteDimensional`,
  `InnerProductSpace.exists_linearIsometryEquiv_of_hilbertDim_eq`,
  `InnerProductSpace.exists_linearIsometryEquiv_of_hilbertDim_eq'`,
  `InnerProductSpace.nonempty_linearIsometryEquiv_iff_hilbertDim_eq`.
- Concrete witnesses (`InnerProductSpace`):
  `InnerProductSpace.hilbertDim_euclideanSpace_fin_two`,
  `InnerProductSpace.hilbertDim_lp_nat_complex`.
-/

@[expose] public noncomputable section

open Cardinal Set Submodule
open scoped InnerProductSpace lp

namespace InnerProductSpace

/-! ### Definition of Hilbert dimension -/

section Definition

universe u

variable (𝕜 : Type*) (E : Type u) [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- The Hilbert dimension of a complete inner product space `E` over `𝕜`, defined as the
cardinality of a chosen Hilbert basis of `E` (re-exporting `TauCeti.hilbertDim`). -/
abbrev hilbertDim : Cardinal.{u} :=
  TauCeti.hilbertDim 𝕜 E

/-- Definitional equation for `InnerProductSpace.hilbertDim`. -/
theorem hilbertDim_def :
    hilbertDim 𝕜 E = Cardinal.mk (exists_hilbertBasis 𝕜 E).choose :=
  (exists_hilbertBasis 𝕜 E).choose_spec.choose.hilbertDim_eq

end Definition

end InnerProductSpace

/-! ### Bipartite countable-fiber comparison and invariance -/

section Comparison

universe u v w w₁ w₂

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {F : Type v} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

private lemma lift_mk_le_of_countable_cover {α : Type w₁} {β : Type w₂} [Infinite α]
    (R : α → β → Prop) (hcov : ∀ b : β, ∃ a : α, R a b)
    (hcnt : ∀ a : α, {b : β | R a b}.Countable) :
    Cardinal.lift.{w₁} (Cardinal.mk β) ≤ Cardinal.lift.{w₂} (Cardinal.mk α) := by
  have huniv : (Set.univ : Set β) = ⋃ a : α, {b : β | R a b} := by
    ext b
    simpa using hcov b
  calc
    Cardinal.lift.{w₁} (Cardinal.mk β)
      = Cardinal.lift.{w₁} (Cardinal.mk (⋃ a : α, {b : β | R a b})) := by
        rw [← Cardinal.mk_univ, huniv]
    _ ≤ Cardinal.lift.{w₂} (Cardinal.mk α) *
          ⨆ a : α, Cardinal.lift.{w₁} (Cardinal.mk {b : β | R a b}) :=
        Cardinal.mk_iUnion_le_lift _
    _ ≤ Cardinal.lift.{w₂} (Cardinal.mk α) * Cardinal.aleph0 := by
        gcongr
        refine ciSup_le fun a ↦ ?_
        simpa only [Cardinal.lift_aleph0] using
          Cardinal.lift_le.{w₁}.mpr (Cardinal.le_aleph0_iff_set_countable.mpr (hcnt a))
    _ = Cardinal.lift.{w₂} (Cardinal.mk α) := by
        rw [← Cardinal.lift_aleph0.{w₂}, ← Cardinal.lift_mul, Cardinal.mk_mul_aleph0_eq]

private lemma countable_inner_basis_ne_zero {ι : Type w} (b : HilbertBasis ι 𝕜 E) (y : E) :
    {i : ι | ⟪b i, y⟫_𝕜 ≠ 0}.Countable := by
  refine (b.summable_inner_mul_inner y y).countable_support.mono fun i hi ↦ ?_
  simp only [Set.mem_ofPred_eq] at hi
  simp only [Function.mem_support, ne_eq, mul_eq_zero]
  exact fun h ↦ hi (h.elim inner_eq_zero_symm.mp id)

private lemma basis_card_le_of_denseRange {ι : Type w₁} {κ : Type w₂}
    (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F)
    {T : E →L[𝕜] F} (hT : DenseRange T) :
    Cardinal.lift.{w₁} (Cardinal.mk κ) ≤ Cardinal.lift.{w₂} (Cardinal.mk ι) := by
  rcases finite_or_infinite ι with hfin | hinf
  · have : Fintype ι := Fintype.ofFinite ι
    have hfinE : FiniteDimensional 𝕜 E :=
      Module.Finite.of_basis b.toOrthonormalBasis.toBasis
    have hclosed : IsClosed ((LinearMap.range (T : E →ₗ[𝕜] F) : Submodule 𝕜 F) : Set F) :=
      Submodule.isClosed_of_finiteDimensional _
    have hrange : LinearMap.range (T : E →ₗ[𝕜] F) = ⊤ := by
      rw [← hclosed.submodule_topologicalClosure_eq]
      exact Submodule.dense_iff_topologicalClosure_eq_top.mp hT
    have hsurj : Function.Surjective (T : E →ₗ[𝕜] F) := LinearMap.range_eq_top.mp hrange
    have hfinF : FiniteDimensional 𝕜 F := Module.Finite.of_surjective (T : E →ₗ[𝕜] F) hsurj
    have hle : Module.finrank 𝕜 F ≤ Module.finrank 𝕜 E :=
      LinearMap.finrank_le_finrank_of_surjective hsurj
    have hfinκ : Finite κ := c.orthonormal.linearIndependent.finite
    have : Fintype κ := Fintype.ofFinite κ
    have hcardE : Fintype.card ι = Module.finrank 𝕜 E :=
      (Module.finrank_eq_card_basis b.toOrthonormalBasis.toBasis).symm
    have hcardF : Fintype.card κ = Module.finrank 𝕜 F :=
      (Module.finrank_eq_card_basis c.toOrthonormalBasis.toBasis).symm
    rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Cardinal.lift_natCast, Cardinal.lift_natCast,
      Nat.cast_le, hcardF, hcardE]
    exact hle
  · refine lift_mk_le_of_countable_cover (fun i j ↦ ⟪c j, T (b i)⟫_𝕜 ≠ 0) ?_ ?_
    · intro j
      by_contra! hall
      have hinner : ∀ x : E, ⟪c j, T x⟫_𝕜 = 0 := by
        intro x
        have hsum : HasSum (fun i : ι ↦ ⟪b i, x⟫_𝕜 * ⟪c j, T (b i)⟫_𝕜) ⟪c j, T x⟫_𝕜 := by
          simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul,
            inner_smul_right, smul_eq_mul, b.repr_apply_apply] using
            ((innerSL 𝕜 (c j)).comp T).hasSum (b.hasSum_repr x)
        have hzero : HasSum (fun _ : ι ↦ (0 : 𝕜)) ⟪c j, T x⟫_𝕜 := by
          simpa only [hall, mul_zero] using hsum
        exact hzero.unique hasSum_zero
      have hvanish : ∀ y : F, ⟪c j, y⟫_𝕜 = 0 := fun y ↦
        congrFun (hT.equalizer (innerSL 𝕜 (c j)).continuous continuous_const (funext hinner)) y
      have hc0 : c j = 0 := inner_self_eq_zero.mp (hvanish (c j))
      have hnorm : ‖c j‖ = 1 := c.orthonormal.1 j
      simp [hc0] at hnorm
    · intro i
      exact countable_inner_basis_ne_zero c (T (b i))

variable [CompleteSpace E] [CompleteSpace F]

private lemma basis_card_le_of_injective {ι : Type w₁} {κ : Type w₂}
    (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F)
    {T : E →L[𝕜] F} (hT : Function.Injective T) :
    Cardinal.lift.{w₂} (Cardinal.mk ι) ≤ Cardinal.lift.{w₁} (Cardinal.mk κ) := by
  rcases finite_or_infinite κ with hfin | hinf
  · have : Fintype κ := Fintype.ofFinite κ
    have hfinF : FiniteDimensional 𝕜 F :=
      Module.Finite.of_basis c.toOrthonormalBasis.toBasis
    have hfinE : FiniteDimensional 𝕜 E :=
      FiniteDimensional.of_injective (T : E →ₗ[𝕜] F) hT
    have hle : Module.finrank 𝕜 E ≤ Module.finrank 𝕜 F :=
      LinearMap.finrank_le_finrank_of_injective hT
    have hfinι : Finite ι := b.orthonormal.linearIndependent.finite
    have : Fintype ι := Fintype.ofFinite ι
    have hcardF : Fintype.card κ = Module.finrank 𝕜 F :=
      (Module.finrank_eq_card_basis c.toOrthonormalBasis.toBasis).symm
    have hcardE : Fintype.card ι = Module.finrank 𝕜 E :=
      (Module.finrank_eq_card_basis b.toOrthonormalBasis.toBasis).symm
    rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Cardinal.lift_natCast, Cardinal.lift_natCast,
      Nat.cast_le, hcardE, hcardF]
    exact hle
  · refine lift_mk_le_of_countable_cover (fun j i ↦ ⟪c j, T (b i)⟫_𝕜 ≠ 0) ?_ ?_
    · intro i
      by_contra! hall
      have hTi : T (b i) = 0 := by
        apply c.repr.injective
        exact lp.ext (funext fun j ↦ by simp [c.repr_apply_apply, hall j])
      have hbi : b i = 0 := hT (hTi.trans (map_zero T).symm)
      have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i
      simp [hbi] at hnorm
    · intro j
      have heq : {i : ι | ⟪c j, T (b i)⟫_𝕜 ≠ 0} =
          {i : ι | ⟪b i, ContinuousLinearMap.adjoint T (c j)⟫_𝕜 ≠ 0} := by
        ext i
        simp only [Set.mem_ofPred_eq, ne_eq]
        rw [← ContinuousLinearMap.adjoint_inner_left, inner_eq_zero_symm]
      rw [heq]
      exact countable_inner_basis_ne_zero b (ContinuousLinearMap.adjoint T (c j))

/-- A continuous linear map with dense range cannot increase Hilbert dimension. -/
theorem ContinuousLinearMap.hilbertDim_le_of_denseRange {T : E →L[𝕜] F} (hT : DenseRange T) :
    Cardinal.lift.{u} (InnerProductSpace.hilbertDim 𝕜 F) ≤
      Cardinal.lift.{v} (InnerProductSpace.hilbertDim 𝕜 E) := by
  rw [InnerProductSpace.hilbertDim_def, InnerProductSpace.hilbertDim_def]
  exact basis_card_le_of_denseRange (exists_hilbertBasis 𝕜 E).choose_spec.choose
    (exists_hilbertBasis 𝕜 F).choose_spec.choose hT

/-- Same-universe specialization of `ContinuousLinearMap.hilbertDim_le_of_denseRange`. -/
theorem ContinuousLinearMap.hilbertDim_le_of_denseRange' {F' : Type u} [NormedAddCommGroup F']
    [InnerProductSpace 𝕜 F'] [CompleteSpace F'] {T : E →L[𝕜] F'} (hT : DenseRange T) :
    InnerProductSpace.hilbertDim 𝕜 F' ≤ InnerProductSpace.hilbertDim 𝕜 E :=
  Cardinal.lift_le.mp (ContinuousLinearMap.hilbertDim_le_of_denseRange hT)

/-- An injective continuous linear map cannot decrease Hilbert dimension. -/
theorem ContinuousLinearMap.hilbertDim_le_of_injective {T : E →L[𝕜] F}
    (hT : Function.Injective T) :
    Cardinal.lift.{v} (InnerProductSpace.hilbertDim 𝕜 E) ≤
      Cardinal.lift.{u} (InnerProductSpace.hilbertDim 𝕜 F) := by
  rw [InnerProductSpace.hilbertDim_def, InnerProductSpace.hilbertDim_def]
  exact basis_card_le_of_injective (exists_hilbertBasis 𝕜 E).choose_spec.choose
    (exists_hilbertBasis 𝕜 F).choose_spec.choose hT

/-- Same-universe specialization of `ContinuousLinearMap.hilbertDim_le_of_injective`. -/
theorem ContinuousLinearMap.hilbertDim_le_of_injective' {F' : Type u} [NormedAddCommGroup F']
    [InnerProductSpace 𝕜 F'] [CompleteSpace F'] {T : E →L[𝕜] F'}
    (hT : Function.Injective T) :
    InnerProductSpace.hilbertDim 𝕜 E ≤ InnerProductSpace.hilbertDim 𝕜 F' :=
  Cardinal.lift_le.mp (ContinuousLinearMap.hilbertDim_le_of_injective hT)

/-- Any Hilbert basis of `E` has cardinality equal to `InnerProductSpace.hilbertDim 𝕜 E`
(up to universe lifting). -/
theorem HilbertBasis.card_eq_hilbertDim {ι : Type w} (b : HilbertBasis ι 𝕜 E) :
    Cardinal.lift.{u} (Cardinal.mk ι) =
      Cardinal.lift.{w} (InnerProductSpace.hilbertDim 𝕜 E) :=
  b.lift_hilbertDim_eq.symm

/-- Same-universe specialization of `HilbertBasis.card_eq_hilbertDim`. -/
theorem HilbertBasis.card_eq_hilbertDim' {ι : Type u} (b : HilbertBasis ι 𝕜 E) :
    Cardinal.mk ι = InnerProductSpace.hilbertDim 𝕜 E :=
  Cardinal.lift_inj.mp b.card_eq_hilbertDim

/-- Topologically isomorphic Hilbert spaces have the same Hilbert dimension. -/
theorem ContinuousLinearEquiv.hilbertDim_eq (e : E ≃L[𝕜] F) :
    Cardinal.lift.{v} (InnerProductSpace.hilbertDim 𝕜 E) =
      Cardinal.lift.{u} (InnerProductSpace.hilbertDim 𝕜 F) :=
  le_antisymm
    ((e : E →L[𝕜] F).hilbertDim_le_of_injective e.injective)
    ((e : E →L[𝕜] F).hilbertDim_le_of_denseRange e.surjective.denseRange)

/-- Same-universe specialization of `ContinuousLinearEquiv.hilbertDim_eq`. -/
theorem ContinuousLinearEquiv.hilbertDim_eq' {F' : Type u} [NormedAddCommGroup F']
    [InnerProductSpace 𝕜 F'] [CompleteSpace F'] (e : E ≃L[𝕜] F') :
    InnerProductSpace.hilbertDim 𝕜 E = InnerProductSpace.hilbertDim 𝕜 F' :=
  Cardinal.lift_inj.mp e.hilbertDim_eq

/-- Same-universe specialization of `LinearIsometryEquiv.lift_hilbertDim_eq`. -/
theorem LinearIsometryEquiv.hilbertDim_eq' {F' : Type u} [NormedAddCommGroup F']
    [InnerProductSpace 𝕜 F'] [CompleteSpace F'] (e : E ≃ₗᵢ[𝕜] F') :
    InnerProductSpace.hilbertDim 𝕜 E = InnerProductSpace.hilbertDim 𝕜 F' :=
  e.hilbertDim_eq

end Comparison

/-! ### Subspaces and orthogonal decompositions -/

section Subspaces

universe u

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

local instance instCompleteSpaceOfHasOrthogonalProjection
    (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] : CompleteSpace K := by
  have hKclosed : IsClosed (K : Set E) := by
    have heq : (K : Set E) = (Kᗮᗮ : Set E) := congrArg SetLike.coe K.orthogonal_orthogonal.symm
    rw [heq]
    exact Kᗮ.isClosed_orthogonal
  exact completeSpace_coe_iff_isComplete.mpr hKclosed.isComplete

/-- For any subspace `K` admitting an orthogonal projection in a Hilbert space `E`, the Hilbert
dimensions of `K` and `Kᗮ` sum to the Hilbert dimension of `E`. -/
theorem Submodule.hilbertDim_add_orthogonal (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] :
    InnerProductSpace.hilbertDim 𝕜 K + InnerProductSpace.hilbertDim 𝕜 Kᗮ =
      InnerProductSpace.hilbertDim 𝕜 E := by
  let w₁ := (exists_hilbertBasis 𝕜 K).choose
  let b₁ : HilbertBasis w₁ 𝕜 K := (exists_hilbertBasis 𝕜 K).choose_spec.choose
  let w₂ := (exists_hilbertBasis 𝕜 Kᗮ).choose
  let b₂ : HilbertBasis w₂ 𝕜 Kᗮ := (exists_hilbertBasis 𝕜 Kᗮ).choose_spec.choose
  let v : w₁ ⊕ w₂ → E := Sum.elim (fun i ↦ (b₁ i : E)) (fun j ↦ (b₂ j : E))
  have hv_ortho : Orthonormal 𝕜 v := by
    refine ⟨?_, ?_⟩
    · rintro (i | j)
      · exact b₁.orthonormal.1 i
      · exact b₂.orthonormal.1 j
    · rintro (i₁ | j₁) (i₂ | j₂) hne
      · have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg Sum.inl h)
        exact b₁.orthonormal.2 hi
      · exact K.inner_right_of_mem_orthogonal (b₁ i₁).2 (b₂ j₂).2
      · exact K.inner_left_of_mem_orthogonal (b₁ i₂).2 (b₂ j₁).2
      · have hj : j₁ ≠ j₂ := fun h ↦ hne (congrArg Sum.inr h)
        exact b₂.orthonormal.2 hj
  have hv_orth_bot : (Submodule.span 𝕜 (Set.range v))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_orthogonal] at hx
    have hxK : x ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      exact inner_eq_zero_symm.mp (b₁.inner_eq_zero_of_forall_inner_eq_zero
        (fun i ↦ inner_eq_zero_symm.mp
          (hx (v (Sum.inl i)) (Submodule.subset_span ⟨Sum.inl i, rfl⟩))) hy)
    have hxKperp : x ∈ Kᗮᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      exact inner_eq_zero_symm.mp (b₂.inner_eq_zero_of_forall_inner_eq_zero
        (fun j ↦ inner_eq_zero_symm.mp
          (hx (v (Sum.inr j)) (Submodule.subset_span ⟨Sum.inr j, rfl⟩))) hz)
    rw [Submodule.mem_bot]
    exact inner_self_eq_zero.mp (hxKperp x hxK)
  let b : HilbertBasis (w₁ ⊕ w₂) 𝕜 E := HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_orth_bot
  calc
    InnerProductSpace.hilbertDim 𝕜 K + InnerProductSpace.hilbertDim 𝕜 Kᗮ
      = Cardinal.mk w₁ + Cardinal.mk w₂ := by
        rw [InnerProductSpace.hilbertDim_def, InnerProductSpace.hilbertDim_def]
    _ = Cardinal.mk (w₁ ⊕ w₂) := by simp
    _ = InnerProductSpace.hilbertDim 𝕜 E := b.card_eq_hilbertDim'

end Subspaces

/-! ### Finite-dimensional identification, isometric classification, and witnesses -/

namespace InnerProductSpace

section FiniteAndClassification

universe u v

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
variable {F : Type v} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- On a finite-dimensional inner product space, the Hilbert dimension coincides with the
algebraic dimension `Module.finrank`. -/
theorem hilbertDim_eq_finrank [FiniteDimensional 𝕜 E] :
    hilbertDim 𝕜 E = Module.finrank 𝕜 E :=
  TauCeti.hilbertDim_eq_finrank

/-- A Hilbert space whose Hilbert dimension is strictly less than `ℵ₀` is finite-dimensional. -/
theorem finiteDimensional_of_hilbertDim_lt_aleph0 (h : hilbertDim 𝕜 E < Cardinal.aleph0) :
    FiniteDimensional 𝕜 E :=
  TauCeti.hilbertDim_lt_aleph0_iff.mp h

/-- A Hilbert space is finite-dimensional if and only if its Hilbert dimension is strictly less
than `ℵ₀`. -/
theorem hilbertDim_lt_aleph0_iff_finiteDimensional :
    hilbertDim 𝕜 E < Cardinal.aleph0 ↔ FiniteDimensional 𝕜 E :=
  TauCeti.hilbertDim_lt_aleph0_iff

/-- Two Hilbert spaces over `𝕜` with equal (universe-lifted) Hilbert dimension are linearly
isometrically equivalent. -/
theorem exists_linearIsometryEquiv_of_hilbertDim_eq
    (h : Cardinal.lift.{v} (hilbertDim 𝕜 E) = Cardinal.lift.{u} (hilbertDim 𝕜 F)) :
    Nonempty (E ≃ₗᵢ[𝕜] F) :=
  TauCeti.nonempty_linearIsometryEquiv_iff_lift_hilbertDim_eq.mpr h

/-- Same-universe specialization of
`InnerProductSpace.exists_linearIsometryEquiv_of_hilbertDim_eq`. -/
theorem exists_linearIsometryEquiv_of_hilbertDim_eq' {F' : Type u} [NormedAddCommGroup F']
    [InnerProductSpace 𝕜 F'] [CompleteSpace F'] (h : hilbertDim 𝕜 E = hilbertDim 𝕜 F') :
    Nonempty (E ≃ₗᵢ[𝕜] F') :=
  exists_linearIsometryEquiv_of_hilbertDim_eq (congrArg Cardinal.lift.{u} h)

/-- Two Hilbert spaces over `𝕜` are linearly isometrically equivalent if and only if their
(universe-lifted) Hilbert dimensions coincide. -/
theorem nonempty_linearIsometryEquiv_iff_hilbertDim_eq :
    Nonempty (E ≃ₗᵢ[𝕜] F) ↔
      Cardinal.lift.{v} (hilbertDim 𝕜 E) = Cardinal.lift.{u} (hilbertDim 𝕜 F) :=
  TauCeti.nonempty_linearIsometryEquiv_iff_lift_hilbertDim_eq

/-- Concrete finite-dimensional witness: `EuclideanSpace ℂ (Fin 2)` has Hilbert dimension `2`. -/
theorem hilbertDim_euclideanSpace_fin_two :
    hilbertDim ℂ (EuclideanSpace ℂ (Fin 2)) = 2 := by
  rw [hilbertDim_eq_finrank, finrank_euclideanSpace_fin]
  norm_num

/-- Concrete separable infinite-dimensional witness: `ℓ²(ℕ, ℂ)` has Hilbert dimension `ℵ₀`. -/
theorem hilbertDim_lp_nat_complex :
    hilbertDim ℂ (lp (fun _ : ℕ ↦ ℂ) 2) = Cardinal.aleph0 := by
  let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := ⟨LinearIsometryEquiv.refl ℂ _⟩
  rw [← b.card_eq_hilbertDim', Cardinal.mk_nat]

end FiniteAndClassification

end InnerProductSpace
