module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import TauCeti.Analysis.Semigroups.Dissipative.Basic
public import TauCeti.Analysis.Semigroups.Generator.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.PSeries
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.Analysis.Normed.Operator.LinearPMap.SmulSub
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generator.Closed
import TauCeti.LinearAlgebra.Complex.Conjugation

/-!
# Adjoint Dissipativity Generation Criterion and Finite-Dimensional Invariant Subspaces

This module develops two foundational results for strongly continuous one-parameter semigroups:
1. **Adjoint dissipativity criterion**: a closed, densely defined, dissipative operator
   `A : H →ₗ.[ℝ] H` on a real Hilbert space with dissipative adjoint `A†` is m-dissipative
   (`HilbertSemigroups.isMDissipative_of_isDissipative_adjoint`) and generates a contraction
   semigroup (`HilbertSemigroups.exists_contractionSemigroup_of_isClosed_isDissipative_adjoint`),
   with converse (`HilbertSemigroups.adjoint_isMDissipative_of_isMDissipative`) and base/sharpness
   witnesses (`0`, `-id`, `id`, `0|_⊥`, and `-id` on finitely supported `ℓ²` data).
2. **Finite-dimensional invariant subspaces and complex eigenpairs**: every finite-dimensional
   `S`-invariant subspace `M` satisfies `M ≤ S.domain` and `S.generator`-invariance
   (`HilbertSemigroups.submodule_le_domain_of_finiteDimensional`,
   `HilbertSemigroups.invariantRestriction`), yielding a complex eigenpair `(σ, τ, x, y)`
   (`HilbertSemigroups.exists_complex_eigenpair_of_invariant_submodule`), witnessed by
   planar rotation on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace LinearPMap NNReal TensorProduct Topology
open TauCeti.Semigroups

namespace HilbertSemigroups

/-! ### Section 1: Adjoint Dissipativity Generation Criterion -/

section AdjointGeneration

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A vector `y : H` lies in `(A.smulSub c).rangeᗮ` for a densely defined operator
`A : H →ₗ.[ℝ] H` if and only if `y ∈ A†.domain` and `A† ⟨y, hy⟩ = c • y`. -/
theorem mem_orthogonal_range_smulSub_iff {A : H →ₗ.[ℝ] H}
    (hdense : Dense (A.domain : Set H)) (c : ℝ) (y : H) :
    y ∈ (A.smulSub c).rangeᗮ ↔ ∃ hy : y ∈ A†.domain, A† ⟨y, hy⟩ = c • y := by
  constructor
  · intro hy
    have hortho : ∀ x : A.domain, ⟪y, c • (x : H) - A x⟫_ℝ = 0 := fun x ↦
      (Submodule.mem_orthogonal' _ y).mp hy _ (LinearMap.mem_range.mpr ⟨x, A.smulSub_apply c x⟩)
    simpa only [starRingEnd_apply, star_trivial] using
      LinearPMap.exists_adjoint_apply_eq_of_inner_smul_sub_eq_zero hdense hortho
  · rintro ⟨hy, hAy⟩; rw [Submodule.mem_orthogonal']; rintro _ ⟨x, rfl⟩
    rw [A.smulSub_apply, inner_sub_right, inner_smul_right,
      ← (LinearPMap.adjoint_isFormalAdjoint hdense) ⟨y, hy⟩ x, hAy, inner_smul_left,
      starRingEnd_apply, star_trivial, sub_self]

/-- For a densely defined operator `A : H →ₗ.[ℝ] H` whose adjoint `A†` is dissipative, the
shifted range `λ • I - A` is dense in `H` for every `λ > 0`. -/
theorem denseRange_smul_sub_of_isDissipative_adjoint {A : H →ₗ.[ℝ] H}
    (hdense : Dense (A.domain : Set H)) (hA_adj : IsDissipative A†)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    DenseRange (fun x : A.domain ↦ lambda • (x : H) - A x) := by
  rw [DenseRange, ← A.coe_range_smulSub lambda, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨hy_dom, hAy⟩ := (mem_orthogonal_range_smulSub_iff hdense lambda y).mp hy
  have hnonpos : ⟪A† ⟨y, hy_dom⟩, y⟫_ℝ ≤ 0 :=
    (isDissipative_iff_real_inner_nonpos A†).mp hA_adj ⟨y, hy_dom⟩
  rw [hAy, real_inner_smul_left, real_inner_self_eq_norm_sq] at hnonpos
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hnonpos hlambda) (sq_nonneg _)))

/-- A closed, densely defined, dissipative operator `A : H →ₗ.[ℝ] H` whose adjoint `A†` is
dissipative has surjective shift `λ • I - A` for every `λ > 0`. -/
theorem smul_sub_surjective_of_isClosed_isDissipative_adjoint {A : H →ₗ.[ℝ] H}
    (hclosed : A.IsClosed) (hdense : Dense (A.domain : Set H))
    (hA : IsDissipative A) (hA_adj : IsDissipative A†) {lambda : ℝ} (hlambda : 0 < lambda) :
    Function.Surjective (fun x : A.domain ↦ lambda • (x : H) - A x) := by
  have hcl := LinearPMap.isClosed_range_smul_sub_of_norm_le hclosed hlambda (hA lambda hlambda)
  have hdn := denseRange_smul_sub_of_isDissipative_adjoint hdense hA_adj hlambda
  intro y
  have hrange : Set.range (fun x : A.domain ↦ lambda • (x : H) - A x) = Set.univ := by
    rw [← hcl.closure_eq, hdn.closure_range]
  rw [← Set.mem_range, hrange]; exact Set.mem_univ y

/-- **Adjoint dissipativity criterion for m-dissipativity**: a closed, densely defined, dissipative
operator `A : H →ₗ.[ℝ] H` on a real Hilbert space whose adjoint `A†` is also dissipative is
m-dissipative. -/
theorem isMDissipative_of_isDissipative_adjoint {A : H →ₗ.[ℝ] H}
    (hclosed : A.IsClosed) (hdense : Dense (A.domain : Set H))
    (hA : IsDissipative A) (hA_adj : IsDissipative A†) : IsMDissipative A :=
  hA.isMDissipative one_pos
    (smul_sub_surjective_of_isClosed_isDissipative_adjoint hclosed hdense hA hA_adj one_pos)

/-- **Adjoint dissipativity generation theorem**: a closed, densely defined, dissipative operator
`A : H →ₗ.[ℝ] H` on a real Hilbert space whose adjoint `A†` is dissipative generates a strongly
continuous contraction semigroup on `H`. -/
theorem exists_contractionSemigroup_of_isClosed_isDissipative_adjoint {A : H →ₗ.[ℝ] H}
    (hclosed : A.IsClosed) (hdense : Dense (A.domain : Set H))
    (hA : IsDissipative A) (hA_adj : IsDissipative A†) :
    ∃ S : ContractionSemigroup H, S.toStronglyContinuousSemigroup.generator = A :=
  (isMDissipative_of_isDissipative_adjoint hclosed hdense hA hA_adj
    ).exists_contractionSemigroup_generator_eq hdense

private theorem clm_adjoint_resolvent_smul_sub_adjoint {A : H →ₗ.[ℝ] H}
    (hdense : Dense (A.domain : Set H)) (hA : IsMDissipative A)
    {lambda : ℝ} (hlambda : 0 < lambda) (y : A†.domain) :
    ContinuousLinearMap.adjoint (A.resolvent lambda) (lambda • (y : H) - A† y) = (y : H) := by
  have hmem := hA.mem_resolventSet hlambda
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_sub_left, real_inner_smul_left]
  let rz : A.domain := ⟨A.resolvent lambda z, LinearPMap.resolvent_mem_domain hmem z⟩
  rw [LinearPMap.adjoint_isFormalAdjoint hdense y rz, ← real_inner_smul_right, ← inner_sub_right]
  congr 1; exact LinearPMap.smul_sub_apply_resolvent hmem z

/-- Every densely defined m-dissipative operator `A : H →ₗ.[ℝ] H` has a dissipative Hilbert-space
adjoint `A†`. -/
theorem adjoint_isDissipative_of_isMDissipative {A : H →ₗ.[ℝ] H}
    (hdense : Dense (A.domain : Set H)) (hA : IsMDissipative A) : IsDissipative A† := by
  intro lambda hlambda y
  have hnorm : ‖ContinuousLinearMap.adjoint (A.resolvent lambda)‖ ≤ lambda⁻¹ := by
    rw [LinearIsometryEquiv.norm_map]; exact hA.norm_resolvent_le hlambda
  have hle : ‖(y : H)‖ ≤ lambda⁻¹ * ‖lambda • (y : H) - A† y‖ := by
    calc ‖(y : H)‖
        = ‖ContinuousLinearMap.adjoint (A.resolvent lambda) (lambda • (y : H) - A† y)‖ := by
          rw [clm_adjoint_resolvent_smul_sub_adjoint hdense hA hlambda y]
      _ ≤ ‖ContinuousLinearMap.adjoint (A.resolvent lambda)‖ * ‖lambda • (y : H) - A† y‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ lambda⁻¹ * ‖lambda • (y : H) - A† y‖ := by gcongr
  calc lambda * ‖(y : H)‖ ≤ lambda * (lambda⁻¹ * ‖lambda • (y : H) - A† y‖) := by gcongr
    _ = ‖lambda • (y : H) - A† y‖ := by rw [← mul_assoc, mul_inv_cancel₀ hlambda.ne', one_mul]

/-- Every densely defined m-dissipative operator `A : H →ₗ.[ℝ] H` has an m-dissipative
Hilbert-space adjoint `A†`. -/
theorem adjoint_isMDissipative_of_isMDissipative {A : H →ₗ.[ℝ] H}
    (hdense : Dense (A.domain : Set H)) (hA : IsMDissipative A) : IsMDissipative A† := by
  refine (adjoint_isDissipative_of_isMDissipative hdense hA).isMDissipative one_pos fun z ↦ ?_
  have hmem := hA.mem_resolventSet one_pos
  let w : H := ContinuousLinearMap.adjoint (A.resolvent 1) z
  have hpair : ∀ x : A.domain, ⟪(1 : ℝ) • w - z, (x : H)⟫_ℝ = ⟪w, A x⟫_ℝ := by
    intro x
    have hlin : A.resolvent 1 (x : H) - A.resolvent 1 (A x) = (x : H) := by
      simpa only [one_smul, map_sub] using LinearPMap.resolvent_smul_sub_apply hmem x
    have hres_diff : A.resolvent 1 (x : H) - (x : H) = A.resolvent 1 (A x) :=
      sub_eq_iff_eq_add'.mpr (eq_add_of_sub_eq hlin)
    rw [one_smul, inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left, ← inner_sub_right, hres_diff]
  have hw : w ∈ A†.domain := LinearPMap.mem_adjoint_domain_of_exists w ⟨(1 : ℝ) • w - z, hpair⟩
  refine ⟨⟨w, hw⟩, ?_⟩
  change (1 : ℝ) • w - A† ⟨w, hw⟩ = z
  rw [LinearPMap.adjoint_apply_eq hdense ⟨w, hw⟩ hpair, sub_sub_cancel]

/-- On a real Hilbert space, a closed, densely defined operator `A : H →ₗ.[ℝ] H` is m-dissipative
if and only if both `A` and its adjoint `A†` are dissipative. -/
theorem isMDissipative_iff_isDissipative_adjoint {A : H →ₗ.[ℝ] H}
    (hclosed : A.IsClosed) (hdense : Dense (A.domain : Set H)) :
    IsMDissipative A ↔ IsDissipative A ∧ IsDissipative A† :=
  ⟨fun h ↦ ⟨h.isDissipative, adjoint_isDissipative_of_isMDissipative hdense h⟩,
    fun ⟨hA, hA_adj⟩ ↦ isMDissipative_of_isDissipative_adjoint hclosed hdense hA hA_adj⟩

/-- Characterization of contraction semigroup generators on a real Hilbert space: `A : H →ₗ.[ℝ] H`
generates a strongly continuous contraction semigroup if and only if `A` is closed, densely
defined, dissipative, and has dissipative adjoint `A†`. -/
theorem exists_contractionSemigroup_generator_eq_iff_adjoint (A : H →ₗ.[ℝ] H) :
    (∃ S : ContractionSemigroup H, S.toStronglyContinuousSemigroup.generator = A) ↔
      A.IsClosed ∧ Dense (A.domain : Set H) ∧ IsDissipative A ∧ IsDissipative A† := by
  constructor
  · rintro ⟨S, rfl⟩
    have hdense : Dense (S.toStronglyContinuousSemigroup.generator.domain : Set H) := by
      rw [S.toStronglyContinuousSemigroup.generator_domain]
      exact S.toStronglyContinuousSemigroup.dense_domain
    exact ⟨S.toStronglyContinuousSemigroup.isClosed_generator, hdense, S.isDissipative_generator,
      adjoint_isDissipative_of_isMDissipative hdense S.isMDissipative_generator⟩
  · rintro ⟨hclosed, hdense, hA, hA_adj⟩
    exact exists_contractionSemigroup_of_isClosed_isDissipative_adjoint
      hclosed hdense hA hA_adj

omit [CompleteSpace H] in
private theorem isClosed_toPMap_top (B : H →L[ℝ] H) :
    ((B : H →ₗ[ℝ] H).toPMap ⊤).IsClosed := by
  rw [LinearPMap.IsClosed]
  have hgraph : (((B : H →ₗ[ℝ] H).toPMap ⊤).graph : Set (H × H)) = {p : H × H | B p.1 = p.2} := by
    ext p; rw [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, hx1, hx2⟩ ↦ (hx2.symm.trans (congrArg B hx1)).symm,
      fun hp ↦ ⟨⟨p.1, Submodule.mem_top⟩, rfl, hp⟩⟩
  rw [hgraph]; exact isClosed_eq (B.continuous.comp continuous_fst) continuous_snd

/-- Every bounded dissipative operator `B : H →L[ℝ] H` on a real Hilbert space satisfies all
hypotheses of the adjoint dissipativity criterion and is m-dissipative on `⊤`. -/
theorem isMDissipative_ofBounded_of_real_inner_nonpos (B : H →L[ℝ] H)
    (hB : ∀ x : H, ⟪B x, x⟫_ℝ ≤ 0) : IsMDissipative ((B : H →ₗ[ℝ] H).toPMap ⊤) := by
  let A : H →ₗ.[ℝ] H := (B : H →ₗ[ℝ] H).toPMap ⊤
  have hA : IsDissipative A := (isDissipative_iff_real_inner_nonpos A).mpr fun x ↦ hB (x : H)
  have hadj_eq : A† = (ContinuousLinearMap.adjoint B : H →ₗ[ℝ] H).toPMap ⊤ :=
    ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense B (p := ⊤) dense_univ
  have hA_adj : IsDissipative A† := by
    rw [hadj_eq, isDissipative_iff_real_inner_nonpos]; intro y
    change ⟪ContinuousLinearMap.adjoint B (y : H), (y : H)⟫_ℝ ≤ 0
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]; exact hB (y : H)
  exact isMDissipative_of_isDissipative_adjoint (isClosed_toPMap_top B) dense_univ hA hA_adj

end AdjointGeneration

/-! ### Section 2: Base Cases and Hypothesis-Sharpness Counterexamples -/

section AdjointSharpness

/-- The zero operator `0 : H →ₗ.[ℝ] H` on a real Hilbert space satisfies all four hypotheses of
the adjoint dissipativity criterion and is m-dissipative. -/
theorem zero_isMDissipative_via_adjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    (0 : H →ₗ.[ℝ] H).IsClosed ∧ Dense ((0 : H →ₗ.[ℝ] H).domain : Set H) ∧
      IsDissipative (0 : H →ₗ.[ℝ] H)† ∧ IsMDissipative (0 : H →ₗ.[ℝ] H) := by
  have hclosed : (0 : H →ₗ.[ℝ] H).IsClosed := by
    rw [LinearPMap.IsClosed]
    have hgraph : ((0 : H →ₗ.[ℝ] H).graph : Set (H × H)) = {p : H × H | p.2 = 0} := by
      ext p; rw [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, _, hx2⟩ ↦ hx2.symm, fun hp ↦ ⟨⟨p.1, Submodule.mem_top⟩, rfl, hp.symm⟩⟩
    rw [hgraph]; exact isClosed_eq continuous_snd continuous_const
  have hadj : IsDissipative (0 : H →ₗ.[ℝ] H)† := by
    rw [isDissipative_iff_real_inner_nonpos]; intro y
    rw [LinearPMap.adjoint_apply_eq dense_univ y (x₀ := (0 : H)) fun _ ↦ by simp, inner_zero_left]
  exact ⟨hclosed, dense_univ, hadj,
    isMDissipative_of_isDissipative_adjoint hclosed dense_univ isDissipative_zero hadj⟩

/-- On any real Hilbert space, `-id` satisfies all hypotheses of the adjoint dissipativity
criterion and is m-dissipative. -/
theorem neg_id_isMDissipative_via_adjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    IsMDissipative (((-ContinuousLinearMap.id ℝ H : H →L[ℝ] H) : H →ₗ[ℝ] H).toPMap ⊤) :=
  isMDissipative_ofBounded_of_real_inner_nonpos (-ContinuousLinearMap.id ℝ H) fun x ↦ by
    simp [inner_neg_left]

/-- On any nontrivial real Hilbert space `H`, the identity operator `id` is closed and densely
defined, yet both `id` and `id†` fail dissipativity and `id` is not m-dissipative. -/
theorem id_not_isDissipative_adjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    let A : H →ₗ.[ℝ] H := ((ContinuousLinearMap.id ℝ H : H →L[ℝ] H) : H →ₗ[ℝ] H).toPMap ⊤
    A.IsClosed ∧ Dense (A.domain : Set H) ∧ ¬ IsDissipative A ∧ ¬ IsDissipative A† ∧
      ¬ IsMDissipative A := by
  intro A; obtain ⟨x, hx0⟩ := exists_ne (0 : H)
  have hnotA : ¬ IsDissipative A := by
    rw [isDissipative_iff_real_inner_nonpos]; push Not
    exact ⟨⟨x, Submodule.mem_top⟩, by simpa [A] using real_inner_self_pos.mpr hx0⟩
  have hadj_eq : A† = A := by
    rw [ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense _ dense_univ,
      ContinuousLinearMap.adjoint_id]
  exact ⟨isClosed_toPMap_top (ContinuousLinearMap.id ℝ H), dense_univ, hnotA,
    by rwa [hadj_eq], fun hM ↦ hnotA hM.isDissipative⟩

/-- Sharpness of dense domain: on any nontrivial real Hilbert space `H`, restricting `0` to `⊥`
yields a closed, dissipative operator that is neither densely defined nor m-dissipative, and whose
adjoint linear relation `A.graph.adjoint` equals `⊤` (so it is multi-valued and not the graph of
any single-valued linear operator). -/
theorem bot_zero_not_dense_not_isMDissipative {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    let A : H →ₗ.[ℝ] H := (0 : H →ₗ.[ℝ] H).domRestrict ⊥
    A.IsClosed ∧ IsDissipative A ∧ ¬ Dense (A.domain : Set H) ∧ ¬ IsMDissipative A ∧
      A.graph.adjoint = ⊤ ∧ ¬ ∃ B : H →ₗ.[ℝ] H, B.graph = A.graph.adjoint := by
  intro A; obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  have hgraph : (A.graph : Set (H × H)) = {(0, 0)} := by
    ext p; rw [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨u, hu1, hu2⟩ ↦ ?_, fun hp ↦ ⟨0, by simp [hp], by simp [hp]⟩⟩
    have hu0 : (u : H) = 0 := by simpa [A] using u.2
    have h0 : u = (0 : A.domain) := Subtype.ext hu0
    exact Prod.ext (hu1.symm.trans hu0) (hu2.symm.trans (by rw [h0, LinearPMap.map_zero]))
  have hclosed : A.IsClosed := by
    rw [LinearPMap.IsClosed, hgraph]; exact isClosed_singleton
  have hA : IsDissipative A := IsDissipative.of_le isDissipative_zero LinearPMap.domRestrict_le
  have hnotDense : ¬ Dense (A.domain : Set H) := by
    rw [show A.domain = ⊥ by simp [A]]; intro hd
    have hmem : x₀ ∈ closure ((⊥ : Submodule ℝ H) : Set H) := hd x₀
    rw [Submodule.bot_coe, closure_singleton] at hmem; exact hx₀ hmem
  have hnotM : ¬ IsMDissipative A := by
    rintro ⟨-, lambda, -, hsurj⟩; obtain ⟨u, hu⟩ := hsurj x₀
    have h0 : u = (0 : A.domain) := Subtype.ext (by simpa [A] using u.2)
    rw [h0] at hu; dsimp only at hu
    rw [ZeroMemClass.coe_zero, LinearPMap.map_zero, smul_zero, sub_zero] at hu; exact hx₀ hu.symm
  have hadjTop : A.graph.adjoint = ⊤ := by
    rw [eq_top_iff]; intro p _
    rw [Submodule.mem_adjoint_iff]; intro a b hab
    have hp0 : (a, b) = (0, 0) := by
      rw [← Set.mem_singleton_iff, ← hgraph]; exact hab
    rcases Prod.mk.inj hp0 with ⟨rfl, rfl⟩
    simp
  have hnotOp : ¬ ∃ B : H →ₗ.[ℝ] H, B.graph = A.graph.adjoint := by
    rintro ⟨B, hB⟩
    have hmem : (0, x₀) ∈ B.graph := by rw [hB, hadjTop]; trivial
    rcases (LinearPMap.mem_graph_iff B).mp hmem with ⟨u, hu1, hu2⟩
    have h0 : u = (0 : B.domain) := Subtype.ext hu1
    rw [h0, LinearPMap.map_zero] at hu2
    exact hx₀ hu2.symm
  exact ⟨hclosed, hA, hnotDense, hnotM, hadjTop, hnotOp⟩

private def finSuppL2 : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) where
  carrier := {x | ∃ N : ℕ, ∀ n ≥ N, x n = 0}
  add_mem' := by
    rintro x y ⟨Nx, hx⟩ ⟨Ny, hy⟩
    refine ⟨max Nx Ny, fun n hn ↦ ?_⟩
    rw [lp.coeFn_add, Pi.add_apply, hx n (le_trans (le_max_left _ _) hn),
      hy n (le_trans (le_max_right _ _) hn), add_zero]
  zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
  smul_mem' := by
    rintro c x ⟨N, hx⟩
    exact ⟨N, fun n hn ↦ by rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hx n hn, mul_zero]⟩

private theorem dense_finSuppL2 : Dense (finSuppL2 : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro z hz; ext n
  have hsin : lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) ∈ finSuppL2 :=
    ⟨n + 1, fun m hm ↦ by rw [lp.coeFn_single, Pi.single_eq_of_ne (by omega)]⟩
  simpa only [lp.inner_single_right, RCLike.inner_apply, conj_trivial, one_mul,
    lp.coeFn_zero, Pi.zero_apply] using (Submodule.mem_orthogonal' _ z).mp hz _ hsin

private def invSuccL2 : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n : ℕ ↦ (n + 1 : ℝ)⁻¹, memℓp_gen <| by
    have hs : Summable fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ := by
      simpa only [one_div] using Real.summable_one_div_nat_pow.mpr one_lt_two
    exact ((summable_nat_add_iff 1).mpr hs).congr fun n ↦ by simp [inv_pow]⟩

/-- Sharpness of closedness: restricting `-id` on `ℓ²(ℕ, ℝ)` to the finitely supported sequences
yields a densely defined, dissipative operator whose adjoint is `-id` (hence dissipative), yet
the operator is neither closed nor m-dissipative. -/
theorem finSuppNegId_not_isClosed_not_isMDissipative :
    ∃ A : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) 2,
      Dense (A.domain : Set (lp (fun _ : ℕ ↦ ℝ) 2)) ∧ IsDissipative A ∧ IsDissipative A† ∧
        ¬ A.IsClosed ∧ ¬ IsMDissipative A := by
  let S2 := lp (fun _ : ℕ ↦ ℝ) 2
  let A : S2 →ₗ.[ℝ] S2 :=
    ((-ContinuousLinearMap.id ℝ S2 : S2 →L[ℝ] S2) : S2 →ₗ[ℝ] S2).toPMap finSuppL2
  have hA : IsDissipative A := (isDissipative_iff_real_inner_nonpos A).mpr fun x ↦ by
    change ⟪-(x : S2), (x : S2)⟫_ℝ ≤ 0
    rw [inner_neg_left, neg_nonpos]
    exact real_inner_self_nonneg
  have hA_adj : IsDissipative A† := by
    have hadj : A† = (ContinuousLinearMap.adjoint (-ContinuousLinearMap.id ℝ S2) :
        S2 →ₗ[ℝ] S2).toPMap ⊤ :=
      ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense _ dense_finSuppL2
    rw [hadj, isDissipative_iff_real_inner_nonpos]; intro y
    change ⟪ContinuousLinearMap.adjoint (-ContinuousLinearMap.id ℝ S2) (y : S2), (y : S2)⟫_ℝ ≤ 0
    rw [ContinuousLinearMap.adjoint_inner_left]; simp [inner_neg_right]
  have hinvNotMem : invSuccL2 ∉ finSuppL2 := by
    rintro ⟨N, hN⟩; have h0 : (N + 1 : ℝ)⁻¹ = 0 := hN N le_rfl
    exact (by positivity : (0 : ℝ) < N + 1).ne' (inv_eq_zero.mp h0)
  have hnotClosed : ¬ A.IsClosed := by
    intro hclosed; rw [LinearPMap.IsClosed] at hclosed
    let f : S2 → S2 × S2 := fun x ↦ (x, -x)
    have hpre : f ⁻¹' (A.graph : Set (S2 × S2)) = (finSuppL2 : Set S2) := by
      ext x; rw [Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe, LinearPMap.mem_graph_iff]
      exact ⟨fun ⟨u, hu1, _⟩ ↦ by change (u : S2) = x at hu1; rw [← hu1]; exact u.2,
        fun hx ↦ ⟨⟨x, hx⟩, rfl, rfl⟩⟩
    have hcl : IsClosed (finSuppL2 : Set S2) :=
      hpre ▸ hclosed.preimage (continuous_id.prodMk continuous_neg)
    have htop : finSuppL2 = ⊤ :=
      Submodule.dense_iff_topologicalClosure_eq_top.mp dense_finSuppL2 |>.symm.trans
        hcl.submodule_topologicalClosure_eq |>.symm
    exact hinvNotMem (htop.ge trivial)
  have hnotM : ¬ IsMDissipative A := by
    rintro ⟨-, lambda, -, hsurj⟩; obtain ⟨x, hx⟩ := hsurj invSuccL2
    have hinv_eq : (lambda + 1) • (x : S2) = invSuccL2 := by
      change lambda • (x : S2) - (-(x : S2)) = invSuccL2 at hx
      rw [sub_neg_eq_add] at hx; rw [add_smul, one_smul]; exact hx
    exact hinvNotMem (hinv_eq ▸ finSuppL2.smul_mem (lambda + 1) x.2)
  exact ⟨A, dense_finSuppL2, hA, hA_adj, hnotClosed, hnotM⟩

end AdjointSharpness

/-! ### Section 3: Finite-Dimensional Semigroup-Invariant Subspaces and Complex Eigenpairs -/

section LinearEigenpairs

/-- **Real-imaginary complex eigenpairs for finite-dimensional real linear endomorphisms**:
every `T : M →ₗ[ℝ] M` on a nontrivial finite-dimensional real vector space `M` admits
`(σ, τ) : ℝ × ℝ` and vectors `x, y : M` with `x ≠ 0 ∨ y ≠ 0` satisfying `T x = σ x - τ y` and
`T y = τ x + σ y`. -/
theorem exists_complex_eigenpair_of_linearMap {M : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] [Nontrivial M] (T : M →ₗ[ℝ] M) :
    ∃ (σ τ : ℝ) (x y : M), (x ≠ 0 ∨ y ≠ 0) ∧ T x = σ • x - τ • y ∧ T y = τ • x + σ • y := by
  let bc : Module.Basis (Fin (Module.finrank ℝ M)) ℂ (ℂ ⊗[ℝ] M) :=
    (Module.finBasis ℝ M).baseChange ℂ
  have hfin : FiniteDimensional ℂ (ℂ ⊗[ℝ] M) := bc.finiteDimensional_of_finite
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  have hnontriv : Nontrivial (ℂ ⊗[ℝ] M) := ⟨⟨1 ⊗ₜ[ℝ] m₀, 0, fun h0 ↦
    hm₀ (by simpa [TauCeti.realPart_one_tmul] using congrArg (TauCeti.realPart M) h0)⟩⟩
  obtain ⟨μ, hμ⟩ :=
    @Module.End.exists_eigenvalue ℂ (ℂ ⊗[ℝ] M) _ _ _ _ hfin hnontriv (T.baseChange ℂ)
  obtain ⟨u, hu_eig, hu_ne⟩ := hμ.exists_hasEigenvector
  have hTu : T.baseChange ℂ u = μ • u := Module.End.mem_genEigenspace_one.mp hu_eig
  let x : M := TauCeti.realPart M u
  let y : M := TauCeti.imaginaryPart M u
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra hboth; push Not at hboth
    exact hu_ne (by
      rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart M u,
        show TauCeti.realPart M u = 0 from hboth.1,
        show TauCeti.imaginaryPart M u = 0 from hboth.2]; simp)
  refine ⟨μ.re, μ.im, x, y, hxy, ?_, ?_⟩
  · rw [show x = TauCeti.realPart M u from rfl, ← TauCeti.realPart_baseChange T u, hTu,
      TauCeti.realPart_smul M μ u]
  · rw [show y = TauCeti.imaginaryPart M u from rfl, ← TauCeti.imaginaryPart_baseChange T u, hTu,
      TauCeti.imaginaryPart_smul M μ u, add_comm]

/-- Every real-linear endomorphism `T` on a nontrivial finite-dimensional real vector space `M`
admits a nonzero `T`-invariant subspace `W` of dimension at most `2`. -/
theorem exists_invariant_subspace_finrank_le_two {M : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] [Nontrivial M] (T : M →ₗ[ℝ] M) :
    ∃ W : Submodule ℝ M, W ≠ ⊥ ∧ Module.finrank ℝ W ≤ 2 ∧ ∀ w ∈ W, T w ∈ W := by
  classical
  obtain ⟨σ, τ, x, y, hxy, hx, hy⟩ := exists_complex_eigenpair_of_linearMap T
  let W : Submodule ℝ M := Submodule.span ℝ {x, y}
  have hne : W ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    exact hxy.elim (fun hx0 ↦ ⟨x, Submodule.subset_span (by simp), hx0⟩)
      (fun hy0 ↦ ⟨y, Submodule.subset_span (by simp), hy0⟩)
  have hdim : Module.finrank ℝ W ≤ 2 :=
    (finrank_span_le_card ({x, y} : Set M)).trans
      (by simpa using (Finset.card_le_two : ({x, y} : Finset M).card ≤ 2))
  refine ⟨W, hne, hdim, fun w hw ↦ Submodule.span_induction ?_ ?_ ?_ ?_ hw⟩
  · rintro z (rfl | rfl)
    · rw [hx]; exact W.sub_mem (W.smul_mem σ (Submodule.subset_span (by simp)))
        (W.smul_mem τ (Submodule.subset_span (by simp)))
    · rw [hy]; exact W.add_mem (W.smul_mem τ (Submodule.subset_span (by simp)))
        (W.smul_mem σ (Submodule.subset_span (by simp)))
  · simp
  · intro u v _ _ hu hv; rw [map_add]; exact W.add_mem hu hv
  · intro c u _ hu; rw [map_smul]; exact W.smul_mem c hu

end LinearEigenpairs

section FiniteDimInvariant

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
private theorem realOperator_mem_of_invariant (S : StronglyContinuousSemigroup X)
    (M : Submodule ℝ X) (hinv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M, S.realOperator t x ∈ M)
    (s : ℝ) {x : X} (hx : x ∈ M) : S.realOperator s x ∈ M := by
  rcases le_total 0 s with hs | hs
  · exact hinv s hs x hx
  · rw [S.realOperator_of_nonpos_apply hs]; exact hx

private theorem integrableOn_realOperator_Ioc (S : StronglyContinuousSemigroup X)
    (x : X) (t : ℝ) : IntegrableOn (fun s ↦ S.realOperator s x) (Set.Ioc 0 t) volume := by
  rcases le_or_gt t 0 with ht | ht
  · rw [Set.Ioc_eq_empty (not_lt.2 ht)]; exact integrableOn_empty
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
      ((S.continuous_realOperator_apply x).intervalIntegrable 0 t)

private theorem average_orbit_mem_of_invariant (S : StronglyContinuousSemigroup X)
    (M : Submodule ℝ X) [FiniteDimensional ℝ M]
    (hinv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M, S.realOperator t x ∈ M)
    {t : ℝ} (ht : 0 < t) {x : X} (hx : x ∈ M) :
    (1 / t) • ∫ s in Set.Ioc 0 t, S.realOperator s x ∈ M := by
  have hvol_ne_zero : volume (Set.Ioc (0 : ℝ) t) ≠ 0 := by
    rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_ne_zero_iff]; exact ht
  have hvol_toReal : (volume (Set.Ioc (0 : ℝ) t)).toReal = t := by
    rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht.le]
  rw [show (1 / t) • ∫ s in Set.Ioc 0 t, S.realOperator s x =
      ⨍ s in Set.Ioc 0 t, S.realOperator s x ∂volume by
    rw [MeasureTheory.setAverage_eq, Measure.real_def, hvol_toReal, one_div]]
  exact M.convex.set_average_mem M.isClosed_of_finiteDimensional hvol_ne_zero measure_Ioc_lt_top.ne
    (Eventually.of_forall fun s ↦ realOperator_mem_of_invariant S M hinv s hx)
    (integrableOn_realOperator_Ioc S x t)

private def avgOp (S : StronglyContinuousSemigroup X) (M : Submodule ℝ X)
    [FiniteDimensional ℝ M] (hinv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M, S.realOperator t x ∈ M)
    (t : ℝ) (ht : 0 < t) : M →ₗ[ℝ] M where
  toFun x := ⟨(1 / t) • ∫ s in Set.Ioc 0 t, S.realOperator s (x : X),
    average_orbit_mem_of_invariant S M hinv ht x.2⟩
  map_add' x y := Subtype.ext <| by
    have hfun : (fun s ↦ S.realOperator s ((x + y : M) : X)) =
        fun s ↦ S.realOperator s (x : X) + S.realOperator s (y : X) :=
      funext fun s ↦ by rw [Submodule.coe_add, map_add]
    change (1 / t) • ∫ s in Set.Ioc 0 t, S.realOperator s ((x + y : M) : X) = _
    rw [hfun, integral_add (integrableOn_realOperator_Ioc S (x : X) t)
      (integrableOn_realOperator_Ioc S (y : X) t), smul_add]; rfl
  map_smul' c x := Subtype.ext <| by
    have hfun : (fun s ↦ S.realOperator s ((c • x : M) : X)) =
        fun s ↦ c • S.realOperator s (x : X) :=
      funext fun s ↦ by rw [Submodule.coe_smul, map_smul]
    change (1 / t) • ∫ s in Set.Ioc 0 t, S.realOperator s ((c • x : M) : X) = _
    rw [hfun, integral_smul, smul_comm]; rfl

private theorem exists_pos_surjective_avgOp (S : StronglyContinuousSemigroup X)
    (M : Submodule ℝ X) [FiniteDimensional ℝ M]
    (hinv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M, S.realOperator t x ∈ M) :
    ∃ (t₀ : ℝ) (ht₀ : 0 < t₀), Function.Surjective (avgOp S M hinv t₀ ht₀) := by
  let b := Module.finBasis ℝ M
  let avgL : ℝ → M →ₗ[ℝ] M := fun t ↦ if ht : 0 < t then avgOp S M hinv t ht else LinearMap.id
  have htend : ∀ x : M, Tendsto (fun t ↦ avgL t x) (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := fun x ↦ by
    rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    refine (S.tendsto_average_orbit_zero (x : X)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); simp [avgL, ht, avgOp]
  have hmat : Tendsto (fun t ↦ LinearMap.toMatrix b b (avgL t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    change Tendsto (fun t i j ↦ LinearMap.toMatrix b b (avgL t) i j)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds fun i j ↦ (1 : Matrix _ _ ℝ) i j)
    rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
    have hlim := ((LinearMap.continuous_of_finiteDimensional
      ((Finsupp.lapply i).comp b.repr.toLinearMap : M →ₗ[ℝ] ℝ)).continuousAt.tendsto).comp
      (htend (b j))
    have hid : ((Finsupp.lapply i).comp b.repr.toLinearMap) (b j) =
        (1 : Matrix (Fin (Module.finrank ℝ M)) (Fin (Module.finrank ℝ M)) ℝ) i j := by
      simp [Matrix.one_apply, b.repr_self, Finsupp.single_apply, eq_comm]
    rw [hid] at hlim; exact hlim.congr fun t ↦ by simp [LinearMap.toMatrix_apply]
  have hdet : Tendsto (fun t ↦ (LinearMap.toMatrix b b (avgL t)).det)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hcont : Continuous (Matrix.det :
        Matrix (Fin (Module.finrank ℝ M)) (Fin (Module.finrank ℝ M)) ℝ → ℝ) :=
      Continuous.matrix_det continuous_id
    simpa only [Function.comp_def, Matrix.det_one] using hcont.continuousAt.tendsto.comp hmat
  obtain ⟨t₀, ht₀_det, ht₀_mem⟩ :=
    ((hdet.eventually_ne one_ne_zero).and self_mem_nhdsWithin).exists
  have ht₀ : 0 < t₀ := ht₀_mem
  have hdet_op : (avgOp S M hinv t₀ ht₀).det ≠ 0 := by
    rw [← LinearMap.det_toMatrix b]
    rwa [show LinearMap.toMatrix b b (avgOp S M hinv t₀ ht₀) =
      LinearMap.toMatrix b b (avgL t₀) by simp [avgL, ht₀]]
  exact ⟨t₀, ht₀, (LinearMap.equivOfDetNeZero (avgOp S M hinv t₀ ht₀) hdet_op).surjective⟩

/-- **Domain inclusion for finite-dimensional invariant subspaces**: every finite-dimensional
subspace `M` of a real Banach space `X` invariant under a strongly continuous semigroup `S` is
contained in the generator domain `S.domain`. -/
theorem submodule_le_domain_of_finiteDimensional (S : StronglyContinuousSemigroup X)
    (M : Submodule ℝ X) [FiniteDimensional ℝ M]
    (hinv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M, S.realOperator t x ∈ M) : M ≤ S.domain := by
  obtain ⟨t₀, ht₀, hsurj⟩ := exists_pos_surjective_avgOp S M hinv
  intro x hx; obtain ⟨y, hy⟩ := hsurj ⟨x, hx⟩
  rw [show x = (1 / t₀) • ∫ s in Set.Ioc 0 t₀, S.realOperator s (y : X) by
    simpa [avgOp] using congrArg Subtype.val hy.symm]
  exact S.domain.smul_mem (1 / t₀) (S.integral_orbit_mem_domain (y : X) t₀)

/-- **Generator invariance on finite-dimensional semigroup-invariant subspaces**: for every
`x : M`, `S.generator x` belongs to `M`. -/
theorem generator_mem_of_finiteDimensional (S : StronglyContinuousSemigroup X)
    (M : Submodule ℝ X) [FiniteDimensional ℝ M]
    (hinv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M, S.realOperator t x ∈ M) (x : M) :
    S.generator ⟨(x : X), S.generator_domain.symm ▸
      submodule_le_domain_of_finiteDimensional S M hinv x.2⟩ ∈ M := by
  have hxdom : (x : X) ∈ S.domain := submodule_le_domain_of_finiteDimensional S M hinv x.2
  refine M.isClosed_of_finiteDimensional.mem_of_tendsto (S.generator_tendsto ⟨(x : X), hxdom⟩) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact M.smul_mem (1 / t) (M.sub_mem (hinv t ht.le (x : X) x.2) x.2)

/-- The `ℝ`-linear endomorphism of a finite-dimensional `S`-invariant subspace `M` obtained by
restricting `S.generator` to `M`. -/
def invariantRestriction (S : StronglyContinuousSemigroup X) (M : Submodule ℝ X)
    [FiniteDimensional ℝ M] (hinv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M, S.realOperator t x ∈ M) :
    M →ₗ[ℝ] M where
  toFun x := ⟨S.generator ⟨(x : X), S.generator_domain.symm ▸
    submodule_le_domain_of_finiteDimensional S M hinv x.2⟩,
    generator_mem_of_finiteDimensional S M hinv x⟩
  map_add' x y := Subtype.ext <| by
    let d : M → S.generator.domain := fun z ↦ ⟨(z : X), S.generator_domain.symm ▸
      submodule_le_domain_of_finiteDimensional S M hinv z.2⟩
    have hsum : d (x + y) = d x + d y := Subtype.ext rfl
    change S.generator (d (x + y)) = S.generator (d x) + S.generator (d y)
    rw [hsum, LinearPMap.map_add]
  map_smul' c x := Subtype.ext <| by
    let d : M → S.generator.domain := fun z ↦ ⟨(z : X), S.generator_domain.symm ▸
      submodule_le_domain_of_finiteDimensional S M hinv z.2⟩
    have hsm : d (c • x) = c • d x := Subtype.ext rfl
    change S.generator (d (c • x)) = c • S.generator (d x)
    rw [hsm, LinearPMap.map_smul]

/-- Evaluating `invariantRestriction S M hinv` in `X` agrees with applying `S.generator`. -/
@[simp]
theorem invariantRestriction_apply (S : StronglyContinuousSemigroup X) (M : Submodule ℝ X)
    [FiniteDimensional ℝ M] (hinv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M, S.realOperator t x ∈ M) (x : M) :
    ((invariantRestriction S M hinv x : M) : X) =
      S.generator ⟨(x : X), S.generator_domain.symm ▸
        submodule_le_domain_of_finiteDimensional S M hinv x.2⟩ := by
  rw [invariantRestriction]; rfl

/-- **Complex eigenpairs on finite-dimensional semigroup-invariant subspaces**: if `M` is a
nontrivial finite-dimensional `S`-invariant subspace, `invariantRestriction S M hinv` admits a
real-imaginary complex eigenpair `(σ, τ, x, y)` with `x ≠ 0 ∨ y ≠ 0`. -/
theorem exists_complex_eigenpair_of_invariant_submodule (S : StronglyContinuousSemigroup X)
    (M : Submodule ℝ X) [FiniteDimensional ℝ M] [Nontrivial M]
    (hinv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M, S.realOperator t x ∈ M) :
    ∃ (σ τ : ℝ) (x y : M), (x ≠ 0 ∨ y ≠ 0) ∧
      invariantRestriction S M hinv x = σ • x - τ • y ∧
      invariantRestriction S M hinv y = τ • x + σ • y :=
  exists_complex_eigenpair_of_linearMap (invariantRestriction S M hinv)

/-- Ambient-space formulation of `exists_complex_eigenpair_of_invariant_submodule` in terms of
`S.generator`. -/
theorem exists_generator_complex_eigenpair_of_invariant_submodule
    (S : StronglyContinuousSemigroup X) (M : Submodule ℝ X) [FiniteDimensional ℝ M] [Nontrivial M]
    (hinv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M, S.realOperator t x ∈ M) :
    ∃ (σ τ : ℝ) (x y : M), (x ≠ 0 ∨ y ≠ 0) ∧
      S.generator ⟨(x : X), S.generator_domain.symm ▸
        submodule_le_domain_of_finiteDimensional S M hinv x.2⟩ = σ • (x : X) - τ • (y : X) ∧
      S.generator ⟨(y : X), S.generator_domain.symm ▸
        submodule_le_domain_of_finiteDimensional S M hinv y.2⟩ = τ • (x : X) + σ • (y : X) := by
  obtain ⟨σ, τ, x, y, hxy, hx, hy⟩ := exists_complex_eigenpair_of_invariant_submodule S M hinv
  exact ⟨σ, τ, x, y, hxy,
    by simpa only [invariantRestriction_apply, Submodule.coe_sub, Submodule.coe_smul] using
      congrArg Subtype.val hx,
    by simpa only [invariantRestriction_apply, Submodule.coe_add, Submodule.coe_smul] using
      congrArg Subtype.val hy⟩

end FiniteDimInvariant

/-! ### Section 4: Planar Rotation Witness -/

section FiniteDimWitnesses

/-- The bounded linear `90°` counterclockwise rotation generator `(x₀, x₁) ↦ (-x₁, x₀)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def rotationCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![-x 1, x 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

/-- Coordinate formula for `rotationCLM`. -/
@[simp]
theorem rotationCLM_apply (x : EuclideanSpace ℝ (Fin 2)) :
    rotationCLM x = WithLp.toLp 2 ![-x 1, x 0] := by
  rw [rotationCLM]; rfl

/-- The planar `90°` rotation `rotationCLM` has no real eigenvalue, showing that the imaginary
part `τ` in `exists_complex_eigenpair_of_invariant_submodule` cannot be dropped. -/
theorem rotationCLM_no_real_eigenvalue (σ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (hx : rotationCLM x = σ • x) : x = 0 := by
  have h0 : -x 1 = σ * x 0 := by
    simpa [rotationCLM_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hx
  have h1 : x 0 = σ * x 1 := by
    simpa [rotationCLM_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hx
  have hsq : (1 + σ ^ 2) * x 1 = 0 := by
    rw [show (1 + σ ^ 2) * x 1 = x 1 + σ * (σ * x 1) by ring, ← h1, ← neg_neg (x 1), h0]
    exact neg_add_cancel _
  have hx1 : x 1 = 0 := (mul_eq_zero.mp hsq).resolve_left (by positivity)
  have hx0 : x 0 = 0 := by rw [h1, hx1, mul_zero]
  ext i
  fin_cases i
  · exact hx0
  · exact hx1

/-- On `EuclideanSpace ℝ (Fin 2)`, the rotation semigroup `S(t) = exp(t · rotationCLM)` leaves
`⊤` invariant and exhibits the complex eigenpair `(σ, τ) = (0, -1)` on `(e₀, e₁)`. -/
theorem rotationSemigroup_complex_eigenpair :
    let S := StronglyContinuousSemigroup.ofBounded rotationCLM
    let e₀ : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :=
      ⟨WithLp.toLp 2 ![1, 0], Submodule.mem_top⟩
    let e₁ : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :=
      ⟨WithLp.toLp 2 ![0, 1], Submodule.mem_top⟩
    let hinv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
        S.realOperator t x ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :=
      fun _ _ _ _ ↦ Submodule.mem_top
    (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) ≤ S.domain ∧
      invariantRestriction S ⊤ hinv e₀ = (0 : ℝ) • e₀ - (-1 : ℝ) • e₁ ∧
      invariantRestriction S ⊤ hinv e₁ = (-1 : ℝ) • e₀ + (0 : ℝ) • e₁ := by
  intro S e₀ e₁ hinv
  have hgen : ∀ v : EuclideanSpace ℝ (Fin 2), ∀ hv, S.generator ⟨v, hv⟩ = rotationCLM v := by
    intro v hv
    have hmem : (v, S.generator ⟨v, hv⟩) ∈ ((rotationCLM : _ →ₗ[ℝ] _).toPMap ⊤).graph := by
      rw [← StronglyContinuousSemigroup.ofBounded_generator rotationCLM]
      exact (LinearPMap.mem_graph_iff _).mpr ⟨⟨v, hv⟩, rfl, rfl⟩
    rcases (LinearPMap.mem_graph_iff _).mp hmem with ⟨u, hu1, hu2⟩
    change rotationCLM (u : EuclideanSpace ℝ (Fin 2)) = S.generator ⟨v, hv⟩ at hu2
    rw [← hu2, hu1]
  refine ⟨submodule_le_domain_of_finiteDimensional S ⊤ hinv, ?_, ?_⟩
  · apply Subtype.ext
    rw [invariantRestriction_apply, hgen, Submodule.coe_sub, Submodule.coe_smul,
      Submodule.coe_smul, zero_smul, neg_smul, one_smul, zero_sub, neg_neg]
    ext i; fin_cases i <;> simp [e₀, e₁]
  · apply Subtype.ext
    rw [invariantRestriction_apply, hgen, Submodule.coe_add, Submodule.coe_smul,
      Submodule.coe_smul, zero_smul, neg_smul, one_smul, add_zero]
    ext i; fin_cases i <;> simp [e₀, e₁]

end FiniteDimWitnesses

end HilbertSemigroups

end
