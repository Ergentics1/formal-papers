module

public import PaperLib.Analysis.LocallyConvex.BanachDisk
public import PaperLib.Analysis.LocallyConvex.Bornological
public import PaperLib.Analysis.LocallyConvex.SemiReflexive
public import Mathlib.Analysis.Normed.Module.DoubleDual

import PaperLib.Analysis.LocallyConvex.OpenMapping.Ptak
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.LocallyConvex.Bipolar
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Local Completeness, Reflexivity, and `ℓ¹`-Disk Extensions

Classical locally convex completeness hierarchies (`LocallyConvex.IsQuasiComplete`,
`LocallyConvex.IsSeqComplete` from `SemiReflexive`, `LocallyConvex.IsVonNComplete`,
`LocallyConvex.IsLocallyComplete`), semi-reflexivity (`LocallyConvex.IsSemiReflexive` from
`SemiReflexive`) and reflexivity (`LocallyConvex.evalStrongDual`, `LocallyConvex.IsReflexiveLCS`,
`LocallyConvex.IsReflexiveLCS.barrelledSpace`), the Kriegl–Michor–Bonet local completeness
equivalence `LocallyConvex.isLocallyComplete_iff_convenientSpace`, weak-null disk compactness,
dense `ℓ¹` disk operators (`LocallyConvex.finitelySupportedLpOne`, `LocallyConvex.diskLpOneSubCLM`,
`LocallyConvex.diskLpOneCLM`), and separation witnesses on `EuclideanSpace ℝ (Fin 2)` and
`finitelySupportedLp2`.

## Main declarations

- `LocallyConvex.IsQuasiComplete`, `LocallyConvex.isQuasiComplete_def`,
  `LocallyConvex.isQuasiComplete_iff`, `LocallyConvex.isQuasiComplete_iff_quasiCompleteSpace`,
  `QuasiCompleteSpace.toIsQuasiComplete`, `LocallyConvex.isSeqComplete_def`,
  `CompleteSpace.toIsSeqComplete`, `LocallyConvex.IsQuasiComplete.isSeqComplete`,
  `LocallyConvex.IsSeqComplete.convenientSpace`, `LocallyConvex.IsQuasiComplete.convenientSpace`,
  `LocallyConvex.IsVonNComplete`, `LocallyConvex.isVonNComplete_def`,
  `LocallyConvex.isVonNComplete_iff`, `LocallyConvex.IsQuasiComplete.isVonNComplete`:
  quasi-, sequential, and von Neumann precompact completeness.
- `LocallyConvex.evalStrongDual`, `LocallyConvex.isSemiReflexive_def`,
  `LocallyConvex.IsReflexiveLCS`, `LocallyConvex.IsSemiReflexive.isQuasiComplete`,
  `LocallyConvex.IsReflexiveLCS.barrelledSpace`: canonical evaluation into the strong bidual,
  semi-reflexivity bridges, reflexivity, and barrelledness of reflexive locally convex spaces.
- `LocallyConvex.IsLocallyComplete`, `LocallyConvex.isLocallyComplete_def`,
  `LocallyConvex.isLocallyComplete_iff`, `LocallyConvex.IsVonNComplete.isLocallyComplete`,
  `DiskSpan.normedSpaceOfBalanced`, `ConvenientSpace.completeSpace_diskSpan`,
  `ConvenientSpace.diskSpan_complete_and_normedSpace`, `IsBarrel.isBornivorous_of_convenientSpace`,
  `ConvenientSpace.isCompact_toWeakSpace_closedAbsConvexHull_range`,
  `LocallyConvex.isLocallyComplete_iff_convenientSpace`: local completeness, `RCLike` Banach-disk
  spans, weak-null hull compactness, and equivalence with `ConvenientSpace`.
- `LocallyConvex.finitelySupportedLpOne`, `LocallyConvex.dense_finitelySupportedLpOne`,
  `LocallyConvex.diskLpOneSubCLM`, `LocallyConvex.diskLpOneCLM`: finitely supported `ℓ¹`
  subspaces, density, canonical disk operators, and unique extensions.
- `LocallyConvex.localCompleteness_euclideanSpace_fin_two`,
  `LocallyConvex.not_isLocallyComplete_finitelySupportedLp2`,
  `LocallyConvex.finitelySupportedLpOne_nat_witness`: `[Nontrivial]` positive and negative
  witnesses.
-/

@[expose] public section

open Bornology Filter Function Set Topology
open scoped ComplexOrder NNReal Pointwise ZeroAtInfty

namespace LocallyConvex

section GroupCompleteness
variable (𝕜 E : Type*) [SeminormedRing 𝕜] [AddGroup E] [SMul 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- A topological additive group `E` with a `𝕜`-action is **quasi-complete** if every closed
von Neumann bounded subset is complete for `IsTopologicalAddGroup.rightUniformSpace E`. -/
class IsQuasiComplete : Prop where
  isComplete_of_isClosed_of_isVonNBounded : ∀ ⦃s : Set E⦄, IsClosed s → IsVonNBounded 𝕜 s →
    @IsComplete E (IsTopologicalAddGroup.rightUniformSpace E) s

/-- Definitional unfolding of `IsQuasiComplete`. -/
theorem isQuasiComplete_def : IsQuasiComplete 𝕜 E = (∀ ⦃s : Set E⦄, IsClosed s →
    IsVonNBounded 𝕜 s → @IsComplete E (IsTopologicalAddGroup.rightUniformSpace E) s) :=
  propext ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsQuasiComplete`. -/
@[simp, grind =] theorem isQuasiComplete_iff : IsQuasiComplete 𝕜 E ↔ (∀ ⦃s : Set E⦄, IsClosed s →
    IsVonNBounded 𝕜 s → @IsComplete E (IsTopologicalAddGroup.rightUniformSpace E) s) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- A topological additive group `E` with a `𝕜`-action is **von Neumann precompactly complete**
(`IsVonNComplete`) if every totally bounded von Neumann bounded subset has compact closure. -/
class IsVonNComplete : Prop where
  isCompact_closure_of_totallyBounded_of_isVonNBounded :
    ∀ ⦃s : Set E⦄, @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) s →
      IsVonNBounded 𝕜 s → IsCompact (closure s)

/-- Definitional unfolding of `IsVonNComplete`. -/
theorem isVonNComplete_def : IsVonNComplete 𝕜 E = (∀ ⦃s : Set E⦄,
    @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) s →
      IsVonNBounded 𝕜 s → IsCompact (closure s)) := propext ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsVonNComplete`. -/
@[simp, grind =] theorem isVonNComplete_iff : IsVonNComplete 𝕜 E ↔ (∀ ⦃s : Set E⦄,
    @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) s →
      IsVonNBounded 𝕜 s → IsCompact (closure s)) := ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

end GroupCompleteness

section UniformBridges
variable {𝕜 E : Type*} [SeminormedRing 𝕜] [AddGroup E] [SMul 𝕜 E]
  [UniformSpace E] [IsUniformAddGroup E]

/-- On a uniform additive group, `IsQuasiComplete` coincides with `QuasiCompleteSpace`. -/
theorem isQuasiComplete_iff_quasiCompleteSpace : IsQuasiComplete 𝕜 E ↔ QuasiCompleteSpace 𝕜 E := by
  rw [isQuasiComplete_iff, IsUniformAddGroup.rightUniformSpace_eq]
  exact ⟨fun h ↦ ⟨fun _ hs hc ↦ h hc hs⟩, fun h _ hc hs ↦ h.quasiComplete hs hc⟩

/-- Characterization of `IsVonNComplete` using the given uniformity on a uniform additive group. -/
theorem isVonNComplete_iff_of_uniformSpace : IsVonNComplete 𝕜 E ↔
    ∀ ⦃s : Set E⦄, TotallyBounded s → IsVonNBounded 𝕜 s → IsCompact (closure s) := by
  rw [isVonNComplete_iff, IsUniformAddGroup.rightUniformSpace_eq]

end UniformBridges

end LocallyConvex

namespace QuasiCompleteSpace
open LocallyConvex

/-- Every `QuasiCompleteSpace` uniform additive group is `IsQuasiComplete`. -/
instance toIsQuasiComplete {𝕜 E : Type*} [SeminormedRing 𝕜] [AddGroup E] [SMul 𝕜 E]
    [UniformSpace E] [IsUniformAddGroup E] [QuasiCompleteSpace 𝕜 E] : IsQuasiComplete 𝕜 E :=
  isQuasiComplete_iff_quasiCompleteSpace.mpr inferInstance

end QuasiCompleteSpace

namespace LocallyConvex

section SeqComplete
variable (E : Type*) [UniformSpace E]

/-- Definitional unfolding of `IsSeqComplete`. -/
theorem isSeqComplete_def :
    IsSeqComplete E = (∀ u : ℕ → E, CauchySeq u → ∃ x : E, Tendsto u atTop (𝓝 x)) :=
  propext (isSeqComplete_iff E)

end SeqComplete

end LocallyConvex

namespace CompleteSpace
open LocallyConvex

/-- Every complete uniform space is sequentially complete. -/
instance toIsSeqComplete (E : Type*) [UniformSpace E] [CompleteSpace E] : IsSeqComplete E where
  cauchySeq_tendsto _ hu := cauchySeq_tendsto_of_complete hu

end CompleteSpace

namespace LocallyConvex

section CompletenessRelations
variable {𝕜 E : Type*}

/-- Every quasi-complete uniform vector space is sequentially complete. -/
theorem IsQuasiComplete.isSeqComplete [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E] [h : IsQuasiComplete 𝕜 E] :
    IsSeqComplete E := by
  refine ⟨fun u hu ↦ ?_⟩
  have htb : TotallyBounded (closure (range u)) := hu.totallyBounded_range.closure
  obtain ⟨x, _, hx⟩ := (isQuasiComplete_iff_quasiCompleteSpace.mp h).quasiComplete
    (htb.isVonNBounded 𝕜) isClosed_closure _ hu
    (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall fun n ↦
      subset_closure (mem_range_self n))))
  exact ⟨x, hx⟩

/-- Every sequentially complete real uniform TVS is a `ConvenientSpace`. -/
theorem IsSeqComplete.convenientSpace [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℝ E] [h : IsSeqComplete E] : ConvenientSpace E :=
  ConvenientSpace.of_seqComplete h.cauchySeq_tendsto

/-- Every quasi-complete real TVS is a `ConvenientSpace`. -/
theorem IsQuasiComplete.convenientSpace [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [ContinuousSMul ℝ E] [h : IsQuasiComplete 𝕜 E] : ConvenientSpace E := by
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have _ : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have _ : IsSeqComplete E := h.isSeqComplete
  exact IsSeqComplete.convenientSpace

/-- Every quasi-complete TVS is von Neumann precompactly complete (`IsVonNComplete`). -/
theorem IsQuasiComplete.isVonNComplete [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [h : IsQuasiComplete 𝕜 E] : IsVonNComplete 𝕜 E := by
  refine ⟨fun s hs _ ↦ ?_⟩
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have _ : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have htb : TotallyBounded (closure s) := TotallyBounded.closure hs
  exact htb.isCompact_of_isComplete
    (h.isComplete_of_isClosed_of_isVonNBounded isClosed_closure (htb.isVonNBounded 𝕜))

end CompletenessRelations

section DualityDefs
variable (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [ContinuousSMul 𝕜 E]

/-- Canonical evaluation map `E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)`. -/
def evalStrongDual : E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) :=
  ContinuousLinearMap.applyₗ 𝕜 (.id 𝕜)

/-- Definitional unfolding of `evalStrongDual`. -/
theorem evalStrongDual_def : evalStrongDual 𝕜 E = ContinuousLinearMap.applyₗ 𝕜 (.id 𝕜) := rfl

/-- Pointwise evaluation of `evalStrongDual 𝕜 E`. -/
@[simp, grind =] theorem evalStrongDual_apply (x : E) (φ : StrongDual 𝕜 E) :
    evalStrongDual 𝕜 E x φ = φ x := rfl

/-- A TVS `E` over `𝕜` is **reflexive** (`IsReflexiveLCS`) if `evalStrongDual 𝕜 E` is a
topological linear isomorphism onto `StrongDual 𝕜 (StrongDual 𝕜 E)`. -/
class IsReflexiveLCS : Prop where
  exists_continuousLinearEquiv_evalStrongDual :
    ∃ e : E ≃L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E), ∀ x : E, e x = evalStrongDual 𝕜 E x

/-- Definitional unfolding of `IsReflexiveLCS`. -/
theorem isReflexiveLCS_def : IsReflexiveLCS 𝕜 E =
    (∃ e : E ≃L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E), ∀ x : E, e x = evalStrongDual 𝕜 E x) :=
  propext ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsReflexiveLCS`. -/
@[simp, grind =] theorem isReflexiveLCS_iff : IsReflexiveLCS 𝕜 E ↔
    ∃ e : E ≃L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E), ∀ x : E, e x = evalStrongDual 𝕜 E x :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

end DualityDefs

section ReflexivityBasics
variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [ContinuousSMul 𝕜 E]

/-- On a space with separating continuous dual, `evalStrongDual 𝕜 E` is injective. -/
theorem evalStrongDual_injective [SeparatingDual 𝕜 E] : Injective (evalStrongDual 𝕜 E) :=
  fun _ _ hxy ↦ SeparatingDual.eq_iff_forall_dual_eq.mpr fun φ ↦ congr_arg (fun Φ ↦ Φ φ) hxy

/-- Characterization of `IsReflexiveLCS` via bijectivity, continuity, and openness. -/
theorem isReflexiveLCS_iff_bijective_continuous_isOpenMap :
    IsReflexiveLCS 𝕜 E ↔ Bijective (evalStrongDual 𝕜 E) ∧
      Continuous (evalStrongDual 𝕜 E) ∧ IsOpenMap (evalStrongDual 𝕜 E) := by
  constructor
  · rintro ⟨⟨e, he⟩⟩; have heq : ⇑e = evalStrongDual 𝕜 E := funext he
    exact ⟨heq ▸ e.bijective, heq ▸ e.continuous, heq ▸ e.toHomeomorph.isOpenMap⟩
  · rintro ⟨hbij, hcont, hopen⟩
    let eₗ := LinearEquiv.ofBijective (evalStrongDual 𝕜 E) hbij
    let eₜ := eₗ.toEquiv.toHomeomorphOfContinuousOpen hcont hopen
    exact ⟨⟨{ eₗ with continuous_toFun := hcont, continuous_invFun := eₜ.continuous_invFun },
      fun _ ↦ rfl⟩⟩

/-- Every reflexive LCS is Hausdorff (`T2Space`). -/
theorem IsReflexiveLCS.t2Space [h : IsReflexiveLCS 𝕜 E] : T2Space E :=
  let ⟨e, _⟩ := h.1; e.toHomeomorph.isEmbedding.t2Space

/-- Canonical isomorphism `E ≃L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)` witnessing reflexivity. -/
noncomputable def IsReflexiveLCS.evalEquiv [h : IsReflexiveLCS 𝕜 E] :
    E ≃L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) := Classical.choose h.1

/-- Application of `IsReflexiveLCS.evalEquiv` agrees with `evalStrongDual 𝕜 E`. -/
@[simp, grind =] theorem IsReflexiveLCS.evalEquiv_apply [h : IsReflexiveLCS 𝕜 E] (x : E) :
    IsReflexiveLCS.evalEquiv (𝕜 := 𝕜) x = evalStrongDual 𝕜 E x := Classical.choose_spec h.1 x

/-- In a reflexive LCS, `evalStrongDual 𝕜 E` is continuous. -/
theorem IsReflexiveLCS.continuous_evalStrongDual [IsReflexiveLCS 𝕜 E] :
    Continuous (evalStrongDual 𝕜 E) :=
  (funext fun x ↦ (IsReflexiveLCS.evalEquiv_apply x).symm :
    ⇑(evalStrongDual 𝕜 E) = ⇑(IsReflexiveLCS.evalEquiv (𝕜 := 𝕜) (E := E))) ▸
    (IsReflexiveLCS.evalEquiv (𝕜 := 𝕜) (E := E)).continuous

end ReflexivityBasics

section SemiReflexiveAndNormed
variable {𝕜 E : Type*} [RCLike 𝕜]

private noncomputable def strongDualEquivStrongDualB (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] : StrongDual 𝕜 E ≃L[𝕜] StrongDualB 𝕜 E where
  toLinearEquiv := toStrongDualB 𝕜 E
  continuous_toFun := continuous_of_continuousAt_zero (toStrongDualB 𝕜 E).toLinearMap <| by
    rw [ContinuousAt, map_zero, (StrongDualB.withSeminorms 𝕜 E).tendsto_nhds _ 0]
    intro B ε hε
    have hmem := (ContinuousLinearMap.hasBasis_nhds_zero (𝕜₁ := 𝕜) (𝕜₂ := 𝕜)
      (σ := RingHom.id 𝕜) (E := E) (F := 𝕜)).mem_of_mem
      (i := (B.1, Metric.closedBall (0 : 𝕜) (ε / 2)))
      ⟨B.2, Metric.closedBall_mem_nhds (0 : 𝕜) (half_pos hε)⟩
    refine Filter.mem_of_superset hmem fun φ hφ ↦ ?_
    simp only [mem_ofPred_eq, sub_zero, StrongDualB.seminormFamily_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    exact ((boundedPolarSeminorm_le_iff B.2 (half_pos hε).le).mpr fun x hx ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hφ x hx).trans_lt (half_lt_self hε)
  continuous_invFun := continuous_of_continuousAt_zero (toStrongDualB 𝕜 E).symm.toLinearMap <| by
    rw [ContinuousAt, map_zero,
      (ContinuousLinearMap.hasBasis_nhds_zero (𝕜₁ := 𝕜) (𝕜₂ := 𝕜)
        (σ := RingHom.id 𝕜) (E := E) (F := 𝕜)).tendsto_right_iff]
    rintro ⟨B, U⟩ ⟨hB, hU⟩
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
    have hnhds : {φ : StrongDualB 𝕜 E | StrongDualB.seminormFamily 𝕜 E ⟨B, hB⟩ φ < ε} ∈
        𝓝 (0 : StrongDualB 𝕜 E) :=
      (isOpen_lt ((StrongDualB.withSeminorms 𝕜 E).continuous_seminorm ⟨B, hB⟩)
        continuous_const).mem_nhds (by rw [mem_ofPred_eq, map_zero]; exact hε)
    refine Filter.mem_of_superset hnhds fun φ hφ x hx ↦ hεU (Metric.mem_ball.mpr ?_)
    rw [dist_zero_right]
    rw [mem_ofPred_eq, StrongDualB.seminormFamily_apply] at hφ
    exact (norm_apply_le_boundedPolarSeminorm hB _ hx).trans_lt hφ

private lemma isSemiReflexive_iff_surjective_evalStrongDual [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [ContinuousSMul 𝕜 E] :
    IsSemiReflexive 𝕜 E ↔ Surjective (evalStrongDual 𝕜 E) := by
  rw [isSemiReflexive_iff]
  let e := strongDualEquivStrongDualB 𝕜 E
  have he : ∀ ψ, e ψ = toStrongDualB 𝕜 E ψ := fun _ ↦ rfl
  have hes : ∀ φ, e.symm φ = (toStrongDualB 𝕜 E).symm φ := fun _ ↦ rfl
  refine ⟨fun h Φ ↦ ?_, fun h Ψ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h (Φ.comp e.symm.toContinuousLinearMap)
    exact ⟨x, ContinuousLinearMap.ext fun ψ ↦ by
      simpa [he, hes] using DFunLike.congr_fun hx (e ψ)⟩
  · obtain ⟨x, hx⟩ := h (Ψ.comp e.toContinuousLinearMap)
    exact ⟨x, ContinuousLinearMap.ext fun φ ↦ by
      simpa [he, hes] using DFunLike.congr_fun hx (e.symm φ)⟩

/-- Definitional unfolding of `IsSemiReflexive` in terms of `evalStrongDual`. -/
theorem isSemiReflexive_def (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [ContinuousSMul 𝕜 E] :
    IsSemiReflexive 𝕜 E = Surjective (evalStrongDual 𝕜 E) :=
  propext isSemiReflexive_iff_surjective_evalStrongDual

/-- Every reflexive LCS over `[RCLike 𝕜]` is semi-reflexive. -/
instance IsReflexiveLCS.toIsSemiReflexive [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [ContinuousSMul 𝕜 E] [h : IsReflexiveLCS 𝕜 E] : IsSemiReflexive 𝕜 E :=
  isSemiReflexive_iff_surjective_evalStrongDual.mpr <|
    let ⟨e, he⟩ := h.1; fun Φ ↦ ⟨e.symm Φ, by rw [← he, e.apply_symm_apply]⟩

/-- Over `[RCLike 𝕜]`, every `T1Space` locally convex TVS has a separating continuous `𝕜`-dual. -/
theorem separatingDual_of_locallyConvex_t1 [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [T1Space E] : SeparatingDual 𝕜 E := by
  have _ : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨g, hg⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hx
  exact ⟨g.extendRCLike, fun h0 ↦ hg (by simpa using congr_arg RCLike.re h0)⟩

/-- On a normed space over `[RCLike 𝕜]`, `IsReflexiveLCS 𝕜 E` coincides with surjectivity of
`NormedSpace.inclusionInDoubleDual 𝕜 E`. -/
theorem isReflexiveLCS_iff_surjective_inclusionInDoubleDual [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] :
    IsReflexiveLCS 𝕜 E ↔ Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E) :=
  ⟨fun _ ↦ (isSemiReflexive_iff_surjective_inclusionInDoubleDual 𝕜 E).mp
      IsReflexiveLCS.toIsSemiReflexive,
    fun h ↦ ⟨⟨(LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi 𝕜) h
      ).toContinuousLinearEquiv, fun _ ↦ rfl⟩⟩⟩

section SemiReflexiveProps
variable [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]
  [T2Space E]

/-- In a Hausdorff locally convex semi-reflexive space, `evalStrongDual 𝕜 E` is bijective. -/
theorem IsSemiReflexive.bijective_evalStrongDual [h : IsSemiReflexive 𝕜 E] :
    Bijective (evalStrongDual 𝕜 E) :=
  have _ : SeparatingDual 𝕜 E := separatingDual_of_locallyConvex_t1 (E := E)
  ⟨evalStrongDual_injective, isSemiReflexive_iff_surjective_evalStrongDual.mp h⟩

/-- In a Hausdorff locally convex semi-reflexive space over `[RCLike 𝕜]`,
`closedAbsConvexHull 𝕜 (insert 0 S)` is weakly compact for every bounded set `S`. -/
theorem IsSemiReflexive.isCompact_toWeakSpace_closedAbsConvexHull [h : IsSemiReflexive 𝕜 E]
    {S : Set E} (hS : IsVonNBounded 𝕜 S) :
    IsCompact (toWeakSpace 𝕜 E '' closedAbsConvexHull 𝕜 (insert (0 : E) S)) := by
  have _ : SeparatingDual 𝕜 E := separatingDual_of_locallyConvex_t1 (E := E)
  let e := LinearEquiv.ofBijective (evalStrongDual 𝕜 E) h.bijective_evalStrongDual
  let wHomeo : WeakSpace 𝕜 E ≃ₜ WeakDual 𝕜 (StrongDual 𝕜 E) :=
    { toFun := fun x ↦ StrongDual.toWeakDual (e ((toWeakSpace 𝕜 E).symm x))
      invFun := fun Φ ↦ toWeakSpace 𝕜 E (e.symm Φ.toStrongDual)
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp
      continuous_toFun := WeakBilin.continuous_of_continuous_eval _ fun φ ↦ by
        change Continuous fun x : WeakBilin (topDualPairing 𝕜 E).flip ↦
          (topDualPairing 𝕜 E).flip x φ
        exact WeakBilin.eval_continuous (topDualPairing 𝕜 E).flip φ
      continuous_invFun := WeakBilin.continuous_of_continuous_eval _ fun φ ↦ by
        have heq : (fun Φ : WeakDual 𝕜 (StrongDual 𝕜 E) ↦ ((topDualPairing 𝕜 E).flip
            (toWeakSpace 𝕜 E (e.symm Φ.toStrongDual))) φ) = fun Φ ↦ Φ φ := by
          ext Φ; exact congr_arg (fun Ψ : StrongDual 𝕜 (StrongDual 𝕜 E) ↦ Ψ φ)
            (e.apply_symm_apply Φ.toStrongDual)
        change Continuous (fun Φ : WeakDual 𝕜 (StrongDual 𝕜 E) ↦
          ((topDualPairing 𝕜 E).flip (toWeakSpace 𝕜 E (e.symm Φ.toStrongDual))) φ)
        rw [heq]; exact WeakDual.eval_continuous φ }
  have hU_nhds : StrongDual.polar 𝕜 S ∈ 𝓝 (0 : StrongDual 𝕜 E) := by
    have hmem := (ContinuousLinearMap.hasBasis_nhds_zero (𝕜₁ := 𝕜) (𝕜₂ := 𝕜)
      (σ := RingHom.id 𝕜) (E := E) (F := 𝕜)).mem_of_mem
      (i := (S, Metric.closedBall (0 : 𝕜) 1)) ⟨hS, Metric.closedBall_mem_nhds (0 : 𝕜) one_pos⟩
    convert hmem using 1; ext φ; simp [StrongDual.mem_polar_iff, Metric.mem_closedBall]
  have himg : wHomeo.symm '' WeakDual.polar 𝕜 (StrongDual.polar 𝕜 S) =
      toWeakSpace 𝕜 E '' closedAbsConvexHull 𝕜 (insert (0 : E) S) := by
    ext z; simp only [mem_image, WeakDual.polar, mem_preimage, StrongDual.mem_polar_iff]
    refine ⟨fun ⟨Φ, hΦ, h⟩ ↦ h ▸ ⟨e.symm Φ.toStrongDual, ?_, rfl⟩,
      fun ⟨x, hx, h⟩ ↦ h ▸ ⟨StrongDual.toWeakDual (e x), fun φ hφ ↦ ?_, ?_⟩⟩
    · rw [← StrongDual.bipolar_eq_closedAbsConvexHull 𝕜 S]; intro φ hφ
      exact (congr_arg (fun Ψ : StrongDual 𝕜 (StrongDual 𝕜 E) ↦ Ψ φ)
        (e.apply_symm_apply Φ.toStrongDual)) ▸ hΦ φ hφ
    · rw [← StrongDual.bipolar_eq_closedAbsConvexHull 𝕜 S] at hx; simpa [e] using hx φ hφ
    · dsimp only [wHomeo]; exact congr_arg (toWeakSpace 𝕜 E) (e.symm_apply_apply x)
  exact himg ▸ (WeakDual.isCompact_polar_of_mem_nhds hU_nhds).image wHomeo.symm.continuous

/-- Every Hausdorff locally convex semi-reflexive space over `[RCLike 𝕜]` is quasi-complete. -/
theorem IsSemiReflexive.isQuasiComplete [IsSemiReflexive 𝕜 E] : IsQuasiComplete 𝕜 E := by
  have _ : SeparatingDual 𝕜 E := separatingDual_of_locallyConvex_t1 (E := E)
  have _ : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have _ : LocallyConvexSpace 𝕜 E := LocallyConvexSpace.of_real
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have _ : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  refine ⟨fun s hs_cl hs_bdd ℱ hℱ_cau hℱ_le ↦ ?_⟩
  have _ : ℱ.NeBot := hℱ_cau.1
  have _ : (Filter.map (toWeakSpace 𝕜 E) ℱ).NeBot := hℱ_cau.1.map _
  have hK_weak := IsSemiReflexive.isCompact_toWeakSpace_closedAbsConvexHull (𝕜 := 𝕜) hs_bdd
  have hle_K : Filter.map (toWeakSpace 𝕜 E) ℱ ≤ 𝓟 (toWeakSpace 𝕜 E ''
      closedAbsConvexHull 𝕜 (insert 0 s)) :=
    (Filter.map_mono (hℱ_le.trans (Filter.principal_mono.mpr
      ((subset_insert 0 s).trans subset_closedAbsConvexHull)))).trans (by rw [Filter.map_principal])
  obtain ⟨_, ⟨x, _, rfl⟩, hw_cl⟩ := hK_weak.exists_clusterPt hle_K
  have hℱ_nhds : ℱ ≤ 𝓝 x := fun U hU ↦ by
    rw [← map_add_left_nhds_zero x, Filter.mem_map] at hU
    obtain ⟨V, ⟨hV_nhds, hV_cl, hV_abs⟩, hVU⟩ := (nhds_hasBasis_absConvex_closed 𝕜 E).mem_iff.mp hU
    obtain ⟨F, hF, hFV⟩ := (cauchy_iff.mp hℱ_cau).2 _
      (uniformity_eq_comap_nhds_zero E ▸ Filter.preimage_mem_comap hV_nhds)
    refine Filter.mem_of_superset hF fun y hy ↦ ?_
    have hyx : y - x ∈ V → y ∈ U := fun h ↦ by simpa [add_sub_cancel] using hVU h
    refine hyx ?_
    let S_y : Set E := {z : E | z - y ∈ V}
    have hS_conv : Convex ℝ S_y := fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ by
      change a • z₁ + b • z₂ - y ∈ V
      rw [show a • z₁ + b • z₂ - y = a • (z₁ - y) + b • (z₂ - y) by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]]
      exact (hV_abs.2.lift ℝ) hz₁ hz₂ ha hb hab
    have hS_cl : IsClosed S_y := hV_cl.preimage (continuous_sub_right y)
    have hS_weak_cl : IsClosed (toWeakSpace 𝕜 E '' S_y) := by
      have hc := hS_conv.toWeakSpace_closure 𝕜 (s := S_y)
      rw [hS_cl.closure_eq] at hc; exact hc ▸ isClosed_closure
    have hmem_map : toWeakSpace 𝕜 E '' S_y ∈ Filter.map (toWeakSpace 𝕜 E) ℱ :=
      Filter.mem_of_superset (image_mem_map hF) (image_mono fun z hz ↦ hFV (mk_mem_prod hy hz))
    obtain ⟨z, hzV, hzx⟩ := hS_weak_cl.closure_subset
      (mem_closure_iff_clusterPt.mpr (hw_cl.mono (le_principal_iff.mpr hmem_map)))
    have hneg : -(x - y) ∈ V := by
      rw [← neg_one_smul 𝕜]
      exact hV_abs.1.smul_mem (by simp) (((toWeakSpace 𝕜 E).injective hzx.symm) ▸ hzV)
    simpa [neg_sub] using hneg
  exact ⟨x, hs_cl.mem_of_tendsto hℱ_nhds (le_principal_iff.mp hℱ_le), hℱ_nhds⟩

end SemiReflexiveProps

end SemiReflexiveAndNormed

section LocallyCompleteDef
variable (𝕜 E : Type*) [SeminormedRing 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]
  [TopologicalSpace E]

/-- A topological module `E` over `𝕜` is **locally complete** (`IsLocallyComplete`) if for every
null sequence `u : ℕ → E`, `closedAbsConvexHull 𝕜 (Set.range u)` is compact in `E`. -/
class IsLocallyComplete : Prop where
  isCompact_closedAbsConvexHull_range_of_tendsto_zero :
    ∀ u : ℕ → E, Tendsto u atTop (𝓝 0) → IsCompact (closedAbsConvexHull 𝕜 (range u))

/-- Definitional unfolding of `IsLocallyComplete`. -/
theorem isLocallyComplete_def : IsLocallyComplete 𝕜 E =
    (∀ u : ℕ → E, Tendsto u atTop (𝓝 0) → IsCompact (closedAbsConvexHull 𝕜 (range u))) :=
  propext ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsLocallyComplete`. -/
@[simp, grind =] theorem isLocallyComplete_iff : IsLocallyComplete 𝕜 E ↔
    ∀ u : ℕ → E, Tendsto u atTop (𝓝 0) → IsCompact (closedAbsConvexHull 𝕜 (range u)) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

end LocallyCompleteDef

section VonNCompleteToLocallyComplete
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E]

omit [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [LocallyConvexSpace ℝ E] in
private lemma totallyBounded_balancedHull {s : Set E}
    (hs : @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) s) :
    @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) (balancedHull 𝕜 s) := by
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have _ : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have hs_tb : TotallyBounded s := hs
  rw [totallyBounded_iff_subset_finite_iUnion_nhds_zero] at hs ⊢; intro W hW
  obtain ⟨W₀, hW₀_open, hW₀_mem, hW₀_add⟩ := exists_open_nhds_zero_add_subset hW
  obtain ⟨W₁, ⟨hW₁_nhds, hW₁_bal⟩, hW₁_sub⟩ :=
    (nhds_basis_balanced 𝕜 E).mem_iff.mp (hW₀_open.mem_nhds hW₀_mem)
  have hW₂_nhds : (2 : 𝕜)⁻¹ • W₁ ∈ 𝓝 (0 : E) :=
    (set_smul_mem_nhds_zero_iff (inv_ne_zero (by norm_num : (2 : 𝕜) ≠ 0))).mpr hW₁_nhds
  obtain ⟨r₀, _, hr₀⟩ := ((hs_tb.isVonNBounded 𝕜) hW₁_nhds).exists_pos
  let r : ℝ := max r₀ 1; have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbal_sub : ∀ c : 𝕜, ‖c‖ < r⁻¹ → ∀ x ∈ s, c • x ∈ W₁ := fun c hc x hx ↦ by
    obtain ⟨w, hw, hxw⟩ := hr₀ (r : 𝕜) (by simp [r, abs_of_pos hr_pos]) hx
    have hcw : (c * (r : 𝕜)) • w ∈ W₁ := hW₁_bal.smul_mem (by
      rw [norm_mul, RCLike.norm_ofReal, abs_of_pos hr_pos]
      exact (mul_lt_mul_of_pos_right hc hr_pos).le.trans_eq (inv_mul_cancel₀ hr_pos.ne')) hw
    have hmul : c • x = (c * (r : 𝕜)) • w := by dsimp only at hxw; rw [← hxw, smul_smul]
    exact hmul ▸ hcw
  obtain ⟨C, hC_cov⟩ := (isCompact_closedBall (0 : 𝕜) 1).elim_finite_subcover
    (fun c : 𝕜 ↦ Metric.ball c r⁻¹) (fun _ ↦ Metric.isOpen_ball)
    (fun c _ ↦ mem_iUnion.mpr ⟨c, Metric.mem_ball_self (inv_pos.mpr hr_pos)⟩)
  obtain ⟨F, hF_fin, hF_cov⟩ := hs ((2 : 𝕜)⁻¹ • W₁) hW₂_nhds
  refine ⟨image2 (fun (c : 𝕜) (y : E) ↦ c • y) C F, C.finite_toSet.image2 _ hF_fin, ?_⟩
  intro z hz; obtain ⟨a, ha, x, hx, rfl⟩ := mem_balancedHull_iff.mp hz
  obtain ⟨c, hcC, hac⟩ := mem_iUnion₂.mp (hC_cov (by simpa [Metric.mem_closedBall] using ha))
  obtain ⟨y, hyF, ⟨w, hw, hyxw⟩⟩ := mem_iUnion₂.mp (hF_cov hx)
  refine mem_iUnion₂.mpr ⟨c • y, mem_image2_of_mem hcC hyF, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hac; rw [mem_vadd_set_iff_neg_vadd_mem]
  rw [show -(c • y) +ᵥ a • x = (a - c) • x + c • (-y +ᵥ x) by
    simp [vadd_eq_add, sub_smul, smul_add, smul_neg]; abel]
  have hc_le2 : ‖c‖ ≤ 2 := by
    have hr1 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_right _ _)
    calc ‖c‖ = ‖a - (a - c)‖ := by ring_nf
      _ ≤ ‖a‖ + ‖a - c‖ := norm_sub_le _ _
      _ ≤ 1 + r⁻¹ := add_le_add ha hac.le
      _ ≤ 2 := by linarith
  obtain ⟨w₀, hw₀, rfl⟩ := hw
  have hcw : c • (-y +ᵥ x) ∈ W₁ := by
    dsimp only at hyxw
    rw [← hyxw, vadd_eq_add, vadd_eq_add, neg_add_cancel_left, smul_smul]
    exact hW₁_bal.smul_mem
      (by rw [norm_mul, norm_inv, show ‖(2 : 𝕜)‖ = 2 by norm_num]; linarith) hw₀
  exact (add_subset_add hW₁_sub hW₁_sub).trans hW₀_add (add_mem_add (hbal_sub (a - c) hac x hx) hcw)

/-- Every von Neumann precompactly complete locally convex space over `[RCLike 𝕜]` is locally
complete. -/
theorem IsVonNComplete.isLocallyComplete [h : IsVonNComplete 𝕜 E] : IsLocallyComplete 𝕜 E := by
  have _ : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  refine ⟨fun u hu ↦ ?_⟩
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have _ : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have htb_range : TotallyBounded (range u) :=
    hu.isCompact_insert_range.totallyBounded.subset (subset_insert 0 (range u))
  have hconv_eq : convexHull 𝕜 (balancedHull 𝕜 (range u)) =
      convexHull ℝ (balancedHull 𝕜 (range u)) := le_antisymm
    (convexHull_min (subset_convexHull ℝ _)
      (convex_RCLike_iff_convex_real.mpr (convex_convexHull ℝ _)))
    (convexHull_min (subset_convexHull 𝕜 _)
      (convex_RCLike_iff_convex_real.mp (convex_convexHull 𝕜 _)))
  have htb_abs : TotallyBounded (absConvexHull 𝕜 (range u)) := by
    rw [absConvexHull_eq_convexHull_balancedHull, hconv_eq]
    exact (totallyBounded_balancedHull htb_range).convexHull
  rw [closedAbsConvexHull_eq_closure_absConvexHull]
  exact h.isCompact_closure_of_totallyBounded_of_isVonNBounded htb_abs
    (hu.isVonNBounded_range 𝕜).absConvexHull

end VonNCompleteToLocallyComplete
end LocallyConvex

section DiskSpanRCLike
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E]

namespace LocallyConvex
/-- A `𝕜`-absolutely convex, `𝕜`-bounded set containing `0` is an `IsBoundedDisk`. -/
theorem isBoundedDisk_of_absConvex [TopologicalSpace E] {B : Set E} (h0 : (0 : E) ∈ B)
    (habs : AbsConvex 𝕜 B) (hbdd : IsVonNBounded 𝕜 B) : IsBoundedDisk B where
  zero_mem := h0
  balanced := by
    rintro r hr _ ⟨x, hx, rfl⟩; dsimp only
    have hr' : ‖(r : 𝕜)‖ ≤ 1 := by rwa [RCLike.norm_ofReal, ← Real.norm_eq_abs]
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]; exact habs.1.smul_mem hr' hx
  convex := habs.2.lift ℝ
  isVonNBounded := hbdd.restrict_scalars ℝ

/-- A closed `𝕜`-absolutely convex, `𝕜`-bounded set containing `0` is an `IsClosedBoundedDisk`. -/
theorem isClosedBoundedDisk_of_absConvex [TopologicalSpace E] {B : Set E} (h0 : (0 : E) ∈ B)
    (habs : AbsConvex 𝕜 B) (hbdd : IsVonNBounded 𝕜 B) (hclosed : IsClosed B) :
    IsClosedBoundedDisk B :=
  { toIsBoundedDisk := isBoundedDisk_of_absConvex h0 habs hbdd, isClosed := hclosed }
end LocallyConvex

namespace DiskSpan
/-- If `B` is `𝕜`-balanced, `Submodule.span ℝ B` is closed under `𝕜`-scalar multiplication. -/
theorem smul_mem_span_real_of_balanced {B : Set E} (hbal : Balanced 𝕜 B) (c : 𝕜) {x : E}
    (hx : x ∈ Submodule.span ℝ B) : c • x ∈ Submodule.span ℝ B := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    have hunit : ((‖c‖⁻¹ : ℝ) • c) • y ∈ B := hbal.smul_mem (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg c)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)]) hy
    have heq : c • y = ‖c‖ • (((‖c‖⁻¹ : ℝ) • c) • y) := by
      have h1 : (‖c‖ : 𝕜) * (‖c‖ : 𝕜)⁻¹ = 1 :=
        mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr hc)
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, RCLike.real_smul_eq_coe_mul]
      push_cast; rw [← mul_assoc, h1, one_mul]
    exact heq ▸ (Submodule.span ℝ B).smul_mem ‖c‖ (Submodule.subset_span hunit)
  | zero => simp
  | add _ _ _ _ ihy ihz => rw [smul_add]; exact (Submodule.span ℝ B).add_mem ihy ihz
  | smul a _ _ ihy => rw [smul_comm]; exact (Submodule.span ℝ B).smul_mem a ihy

/-- The `𝕜`-module structure on `DiskSpan B` when `B` is `𝕜`-balanced. -/
@[instance_reducible] noncomputable def moduleOfBalanced (B : Set E) (hbal : Balanced 𝕜 B) :
    Module 𝕜 (DiskSpan B) where
  smul c x := DiskSpan.ofMem B (smul_mem_span_real_of_balanced hbal c x.coe_mem)
  one_smul x := DiskSpan.ext (one_smul 𝕜 (x : E))
  mul_smul c₁ c₂ x := DiskSpan.ext (mul_smul c₁ c₂ (x : E))
  smul_zero c := DiskSpan.ext (smul_zero c)
  smul_add c x y := DiskSpan.ext (smul_add c (x : E) (y : E))
  add_smul c₁ c₂ x := DiskSpan.ext (add_smul c₁ c₂ (x : E))
  zero_smul x := DiskSpan.ext (zero_smul 𝕜 (x : E))

/-- The `𝕜`-scalar action from `DiskSpan.moduleOfBalanced` commutes with ambient coercion. -/
theorem coe_smulOfBalanced (B : Set E) (hbal : Balanced 𝕜 B) (c : 𝕜) (x : DiskSpan B) :
    ((@SMul.smul 𝕜 _ (moduleOfBalanced B hbal).toSMul c x : DiskSpan B) : E) = c • (x : E) := rfl

/-- Compatibility of `DiskSpan.moduleOfBalanced` with the `ℝ`-module structure on `DiskSpan B`. -/
theorem isScalarTowerOfBalanced (B : Set E) (hbal : Balanced 𝕜 B) :
    let _ := moduleOfBalanced B hbal; IsScalarTower ℝ 𝕜 (DiskSpan B) :=
  let _ := moduleOfBalanced B hbal; ⟨fun r c x ↦ DiskSpan.ext (smul_assoc r c (x : E))⟩

/-- Normed `𝕜`-vector space structure on `DiskSpan B` for a `𝕜`-balanced bounded disk `B`. -/
@[instance_reducible] noncomputable def normedSpaceOfBalanced [TopologicalSpace E] (B : Set E)
    [IsBoundedDisk B] (hbal : Balanced 𝕜 B) : NormedSpace 𝕜 (DiskSpan B) :=
  let _ := moduleOfBalanced B hbal
  { moduleOfBalanced B hbal with
    norm_smul_le := fun c x ↦ by
      change ‖DiskSpan.ofMem B (smul_mem_span_real_of_balanced hbal c x.coe_mem)‖ ≤ ‖c‖ * ‖x‖
      rw [DiskSpan.norm_def, DiskSpan.coe_ofMem, DiskSpan.norm_def]
      exact (gauge_smul hbal c (x : E)).le }

/-- Compatibility of `DiskSpan.normedSpaceOfBalanced` scalar action with ambient coercion. -/
theorem coe_smulOfNormedSpace [TopologicalSpace E] (B : Set E) [IsBoundedDisk B]
    (hbal : Balanced 𝕜 B) (c : 𝕜) (x : DiskSpan B) :
    let _ := normedSpaceOfBalanced B hbal; ((c • x : DiskSpan B) : E) = c • (x : E) := rfl
end DiskSpan

section ConvenientDiskSpan
variable [TopologicalSpace E]
namespace ConvenientSpace
open LocallyConvex

/-- In a `ConvenientSpace`, every closed `𝕜`-absolutely convex bounded set `B`
containing `0` has complete `DiskSpan B`. -/
theorem completeSpace_diskSpan [ConvenientSpace E] {B : Set E}
    (h0 : (0 : E) ∈ B) (habs : AbsConvex 𝕜 B) (hbdd : IsVonNBounded 𝕜 B) (hclosed : IsClosed B) :
    let _ : IsBoundedDisk B := isBoundedDisk_of_absConvex h0 habs hbdd
    CompleteSpace (DiskSpan B) := by
  let _ : IsClosedBoundedDisk B := isClosedBoundedDisk_of_absConvex h0 habs hbdd hclosed
  exact (ConvenientSpace.isBanachDisk_of_isClosedBoundedDisk ‹IsClosedBoundedDisk B›).completeSpace

/-- In a `ConvenientSpace`, every closed `𝕜`-absolutely convex bounded set `B`
containing `0` has complete `DiskSpan B` and admits a compatible `NormedSpace 𝕜` structure. -/
theorem diskSpan_complete_and_normedSpace [ConvenientSpace E]
    {B : Set E} (h0 : (0 : E) ∈ B) (habs : AbsConvex 𝕜 B) (hbdd : IsVonNBounded 𝕜 B)
    (hclosed : IsClosed B) :
    let _ : IsBoundedDisk B := isBoundedDisk_of_absConvex h0 habs hbdd
    ∃ hns : NormedSpace 𝕜 (DiskSpan B),
      (∀ (c : 𝕜) (x : DiskSpan B),
        ((@SMul.smul 𝕜 _ hns.toModule.toSMul c x : DiskSpan B) : E) = c • (x : E)) ∧
      CompleteSpace (DiskSpan B) := by
  let _ : IsBoundedDisk B := isBoundedDisk_of_absConvex h0 habs hbdd
  exact ⟨DiskSpan.normedSpaceOfBalanced B habs.1,
    fun c x ↦ DiskSpan.coe_smulOfBalanced B habs.1 c x,
    ConvenientSpace.completeSpace_diskSpan h0 habs hbdd hclosed⟩
end ConvenientSpace

namespace LocallyConvex
/-- `𝕜`-linear continuous inclusion `DiskSpan B →L[𝕜] E` for a `𝕜`-balanced bounded disk `B`. -/
noncomputable def diskSpanInclusionRCLike [IsTopologicalAddGroup E] (B : Set E) [IsBoundedDisk B]
    (hbal : Balanced 𝕜 B) :
    let _ := DiskSpan.normedSpaceOfBalanced B hbal; DiskSpan B →L[𝕜] E :=
  let _ := DiskSpan.normedSpaceOfBalanced B hbal
  { toFun := fun x ↦ (x : E), map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl, cont := (diskSpanInclusion B).continuous }

/-- Pointwise evaluation of `diskSpanInclusionRCLike` as ambient coercion. -/
@[simp, grind =] theorem diskSpanInclusionRCLike_apply [IsTopologicalAddGroup E] (B : Set E)
    [IsBoundedDisk B] (hbal : Balanced 𝕜 B) (x : DiskSpan B) :
    diskSpanInclusionRCLike B hbal x = (x : E) := rfl
end LocallyConvex
end ConvenientDiskSpan

section BarrelledOfReflexive
variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E]
namespace IsBarrel
open LocallyConvex

/-- In a `T1Space` convenient locally convex space over `[RCLike 𝕜]`, every barrel is
`𝕜`-bornivorous. -/
theorem isBornivorous_of_convenientSpace [T1Space E] [ConvenientSpace E]
    {T : Set E} (hT : IsBarrel 𝕜 T) : IsBornivorous 𝕜 T := by
  have _ : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  intro S hS
  let B : Set E := closedAbsConvexHull 𝕜 (insert 0 S)
  have hB0 : (0 : E) ∈ B := subset_closedAbsConvexHull (mem_insert 0 S)
  have hB_abs : AbsConvex 𝕜 B := absConvex_convexClosedHull
  have hB_bdd : IsVonNBounded 𝕜 B := (hS.insert 0).closedAbsConvexHull
  let _ : IsClosedBoundedDisk B :=
    isClosedBoundedDisk_of_absConvex hB0 hB_abs hB_bdd isClosed_closedAbsConvexHull
  have _ : CompleteSpace (DiskSpan B) :=
    ConvenientSpace.completeSpace_diskSpan hB0 hB_abs hB_bdd isClosed_closedAbsConvexHull
  have hpre_barrel : IsBarrel ℝ ((diskSpanInclusion B) ⁻¹' T) := by
    refine ⟨hT.isClosed.preimage (diskSpanInclusion B).continuous, fun x ↦ ?_,
      ?_, (hT.convex.lift ℝ).linear_preimage (diskSpanInclusion B).toLinearMap⟩
    · obtain ⟨R, hR, hRx⟩ := (hT.absorbent (x : E)).exists_pos
      refine Absorbs.of_norm ⟨R, fun c hc z hz ↦ ?_⟩
      have hne : c ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hR hc)
      rw [mem_singleton_iff.mp hz, mem_smul_set_iff_inv_smul_mem₀ hne]
      have hmem := hRx c hc (mem_singleton (x : E))
      rwa [mem_smul_set_iff_inv_smul_mem₀ hne] at hmem
    · rintro r hr _ ⟨y, hy, rfl⟩; dsimp only
      have hr' : ‖(r : 𝕜)‖ ≤ 1 := by simpa [RCLike.norm_ofReal, Real.norm_eq_abs] using hr
      have hmem := hT.balanced.smul_mem hr' hy
      rwa [← RCLike.real_smul_eq_coe_smul (K := 𝕜)] at hmem
  obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp
    (barrelledSpace_iff_forall_isBarrel_mem_nhds.mp inferInstance _ hpre_barrel)
  refine Absorbs.of_norm ⟨(ε / 2)⁻¹, fun c hc x hx ↦ ?_⟩
  have hε2_pos : 0 < ε / 2 := by positivity
  have hxB : x ∈ B := subset_closedAbsConvexHull (mem_insert_of_mem 0 hx)
  let bx : DiskSpan B := DiskSpan.ofMem B (Submodule.subset_span hxB)
  have hbx_norm : ‖(ε / 2) • bx‖ < ε := by
    rw [norm_smul, Real.norm_of_nonneg hε2_pos.le]
    nlinarith [DiskSpan.norm_le_one_of_mem (x := bx) (by simpa [bx] using hxB)]
  have hmem_T : (ε / 2) • x ∈ T :=
    hε_sub (by rw [Metric.mem_ball, dist_zero_right]; exact hbx_norm)
  rw [mem_smul_set_iff_inv_smul_mem₀ (norm_pos_iff.mp (lt_of_lt_of_le (inv_pos.mpr hε2_pos) hc))]
  have hbal_coeff : ‖c⁻¹ * (((ε / 2 : ℝ) : 𝕜)⁻¹)‖ ≤ 1 := by
    rw [norm_mul, norm_inv, norm_inv, RCLike.norm_ofReal, abs_of_pos hε2_pos, ← mul_inv,
      inv_le_one_iff₀]
    exact Or.inr ((inv_le_iff_one_le_mul₀ hε2_pos).mp hc)
  have heq : c⁻¹ • x = (c⁻¹ * (((ε / 2 : ℝ) : 𝕜)⁻¹)) • ((ε / 2) • x) := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast hε2_pos.ne'), mul_one]
  exact heq ▸ hT.balanced.smul_mem hbal_coeff hmem_T
end IsBarrel

namespace LocallyConvex
/-- **Reflexive locally convex spaces are barrelled**: every reflexive LCS over `[RCLike 𝕜]` is a
`BarrelledSpace 𝕜 E`. -/
theorem IsReflexiveLCS.barrelledSpace [IsReflexiveLCS 𝕜 E] : BarrelledSpace 𝕜 E := by
  have _ : T2Space E := IsReflexiveLCS.t2Space (𝕜 := 𝕜)
  have _ : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have _ : IsQuasiComplete 𝕜 E := IsSemiReflexive.isQuasiComplete
  have _ : ConvenientSpace E := IsQuasiComplete.convenientSpace (𝕜 := 𝕜)
  rw [barrelledSpace_iff_forall_isBarrel_mem_nhds]; intro T hT
  have hT_born : IsBornivorous 𝕜 T := hT.isBornivorous_of_convenientSpace
  have hpol_bdd : IsVonNBounded 𝕜 (StrongDual.polar 𝕜 T) := by
    rw [(ContinuousLinearMap.hasBasis_nhds_zero (𝕜₁ := 𝕜) (E := E) (F := 𝕜)).isVonNBounded_iff]
    rintro ⟨S, U⟩ ⟨hS, hU⟩; obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨r, hr_pos, hr⟩ := (hT_born S hS).exists_pos
    refine Absorbs.of_norm ⟨max (2 * r / δ) 1, fun c hc ↦ ?_⟩
    have hc_pos : 0 < ‖c‖ := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hc
    rintro φ hφ; rw [mem_smul_set_iff_inv_smul_mem₀ (norm_pos_iff.mp hc_pos)]; intro x hx
    obtain ⟨t, ht, hxt⟩ := hr (r : 𝕜) (by simp [abs_of_pos hr_pos]) hx
    have hφx : ‖φ x‖ ≤ r := by
      have hx_eq : x = (r : 𝕜) • t := hxt.symm
      rw [hx_eq, map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hr_pos]
      exact mul_le_of_le_one_right hr_pos.le (hφ t ht)
    refine hδU (Metric.mem_ball.mpr ?_)
    rw [dist_zero_right, smul_apply, smul_eq_mul, norm_mul, norm_inv]
    have h1' : 2 * r ≤ ‖c‖ * δ := (div_le_iff₀ hδ).mp ((le_max_left _ _).trans hc)
    have hlt : ‖c‖⁻¹ * r < δ := by rw [inv_mul_lt_iff₀ hc_pos]; linarith
    exact (mul_le_mul_of_nonneg_left hφx (inv_nonneg.mpr hc_pos.le)).trans_lt hlt
  let W : Set (StrongDual 𝕜 (StrongDual 𝕜 E)) :=
    {Φ | ∀ φ ∈ StrongDual.polar 𝕜 T, Φ φ ∈ Metric.closedBall (0 : 𝕜) 1}
  have hW_nhds : W ∈ 𝓝 (0 : StrongDual 𝕜 (StrongDual 𝕜 E)) :=
    (ContinuousLinearMap.hasBasis_nhds_zero (𝕜₁ := 𝕜) (E := StrongDual 𝕜 E)
      (F := 𝕜)).mem_of_mem (i := (StrongDual.polar 𝕜 T, Metric.closedBall (0 : 𝕜) 1))
      ⟨hpol_bdd, Metric.closedBall_mem_nhds (0 : 𝕜) one_pos⟩
  have hpre : evalStrongDual 𝕜 E ⁻¹' W ∈ 𝓝 (0 : E) :=
    (IsReflexiveLCS.continuous_evalStrongDual (𝕜 := 𝕜) (E := E)).continuousAt
      (by simpa using hW_nhds)
  have heq : evalStrongDual 𝕜 E ⁻¹' W = T := by
    ext x; simp only [W, mem_preimage, mem_ofPred_eq, evalStrongDual_apply, Metric.mem_closedBall,
      dist_zero_right]
    have hbip := hT.absConvex.bipolar_eq_closure hT.nonempty; rw [hT.isClosed.closure_eq] at hbip
    have hmem : x ∈ (topDualPairing 𝕜 E).polar (StrongDual.polar 𝕜 T) ↔ x ∈ T := by rw [hbip]
    simpa [LinearMap.polar_mem_iff] using hmem
  rwa [heq] at hpre
end LocallyConvex
end BarrelledOfReflexive
end DiskSpanRCLike

namespace LocallyConvex

/-- The `𝕜`-submodule of finitely supported sequences in `lp (fun _ : α ↦ 𝕜) 1`. -/
def finitelySupportedLpOne (𝕜 α : Type*) [NormedRing 𝕜] :
    Submodule 𝕜 (lp (fun _ : α ↦ 𝕜) 1) where
  carrier := {x | (Function.support (x : α → 𝕜)).Finite}
  zero_mem' := by change (Function.support (0 : α → 𝕜)).Finite; simp
  add_mem' {x y} hx hy := (hx.union hy).subset (Function.support_add (x : α → 𝕜) (y : α → 𝕜))
  smul_mem' c {x} hx := hx.subset (Function.support_const_smul_subset c (x : α → 𝕜))

/-- Membership characterization for `finitelySupportedLpOne 𝕜 α`. -/
@[simp, grind =] theorem mem_finitelySupportedLpOne_iff {𝕜 α : Type*} [NormedRing 𝕜]
    {x : lp (fun _ : α ↦ 𝕜) 1} :
    x ∈ finitelySupportedLpOne 𝕜 α ↔ (Function.support (x : α → 𝕜)).Finite := Iff.rfl

/-- Coordinate vectors `lp.single 1 a c` belong to `finitelySupportedLpOne 𝕜 α`. -/
theorem single_mem_finitelySupportedLpOne {𝕜 α : Type*} [NormedRing 𝕜] [DecidableEq α]
    (a : α) (c : 𝕜) : lp.single 1 a c ∈ finitelySupportedLpOne 𝕜 α := by
  rw [mem_finitelySupportedLpOne_iff]
  exact (Set.finite_singleton a).subset fun k hk ↦ by
    rw [Set.mem_singleton_iff]; by_contra hka
    exact hk (by simp [lp.single_apply, Pi.single_eq_of_ne hka])

/-- `finitelySupportedLpOne 𝕜 α` is dense in `lp (fun _ : α ↦ 𝕜) 1`. -/
theorem dense_finitelySupportedLpOne (𝕜 α : Type*) [NormedRing 𝕜] :
    Dense (finitelySupportedLpOne 𝕜 α : Set (lp (fun _ : α ↦ 𝕜) 1)) := by
  classical
  intro y
  refine mem_closure_of_tendsto (lp.hasSum_single (E := fun _ : α ↦ 𝕜) ENNReal.one_ne_top y)
    (Eventually.of_forall fun s ↦ ?_)
  exact (finitelySupportedLpOne 𝕜 α).sum_mem fun i _ ↦ single_mem_finitelySupportedLpOne i (y i)

section FamilyLpOneOperators
variable {𝕜 E α : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E]

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] in
private lemma finset_sum_mem_smul_of_absConvex {ι : Type*} {s : Finset ι} {V : Set E}
    (hV0 : (0 : E) ∈ V) (hV_abs : AbsConvex 𝕜 V) {f : ι → E} {w : ι → ℝ} {R : ℝ}
    (hR : 0 < R) (hw0 : ∀ i ∈ s, 0 ≤ w i) (hmem : ∀ i ∈ s, f i ∈ w i • V)
    (hsum : ∑ i ∈ s, w i ≤ R) : ∑ i ∈ s, f i ∈ R • V := by
  classical
  let W : ℝ := ∑ i ∈ s, w i
  rcases (Finset.sum_nonneg hw0).eq_or_lt with hW_eq | hW_pos
  · have hf0 : ∀ i ∈ s, f i = 0 := fun i hi ↦ by
      have hwi : w i = 0 := le_antisymm
        ((Finset.single_le_sum hw0 hi).trans hW_eq.symm.le) (hw0 i hi)
      obtain ⟨_, _, hfi⟩ := hmem i hi; dsimp only at hfi; rw [← hfi, hwi, zero_smul]
    rw [Finset.sum_eq_zero hf0]; exact ⟨0, hV0, smul_zero R⟩
  · choose v hvV hfv using fun i : s ↦ hmem i.1 i.2
    have hconv : W⁻¹ • ∑ i ∈ s, f i ∈ V := by
      have heq : W⁻¹ • ∑ i ∈ s, f i = ∑ i ∈ s.attach, (w i.1 / W) • v i := by
        rw [Finset.smul_sum, ← Finset.sum_attach]
        exact Finset.sum_congr rfl fun i _ ↦ by
          dsimp only at hfv; rw [← hfv i, smul_smul, div_eq_inv_mul]
      rw [heq]
      refine (hV_abs.2.lift ℝ).sum_mem (fun i _ ↦ div_nonneg (hw0 i.1 i.2) hW_pos.le) ?_
        (fun i _ ↦ hvV i)
      rw [← Finset.sum_div, Finset.sum_attach s w]; change W / W = 1; exact div_self hW_pos.ne'
    have hbal : (W / R) • (W⁻¹ • ∑ i ∈ s, f i) ∈ V := by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      refine hV_abs.1.smul_mem ?_ hconv
      rw [RCLike.norm_ofReal, abs_of_nonneg (div_nonneg hW_pos.le hR.le), div_le_one hR]
      exact hsum
    refine ⟨(W / R) • (W⁻¹ • ∑ i ∈ s, f i), hbal, ?_⟩
    have hW_ne : W ≠ 0 := hW_pos.ne'
    calc R • ((W / R) • (W⁻¹ • ∑ i ∈ s, f i))
        = (R * ((W / R) * W⁻¹)) • ∑ i ∈ s, f i := by rw [smul_smul, smul_smul, mul_assoc]
      _ = ∑ i ∈ s, f i := by
          rw [show R * ((W / R) * W⁻¹) = 1 by field_simp [hR.ne', hW_ne], one_smul]

private noncomputable def lpOneToFinsupp (x : finitelySupportedLpOne 𝕜 α) : α →₀ 𝕜 :=
  Finsupp.ofSupportFinite (x.1 : α → 𝕜) x.2

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] in
private lemma lpOneFamilySubLinear_mem_smul (v : α → E) {B : Set E} (hB0 : (0 : E) ∈ B)
    (hB_abs : AbsConvex 𝕜 B) (hvB : range v ⊆ B) (x : finitelySupportedLpOne 𝕜 α) :
    Finsupp.linearCombination 𝕜 v (lpOneToFinsupp x) ∈ ‖x‖ • B := by
  rcases (norm_nonneg x).eq_or_lt with hx0 | hx_pos
  · have hx_eq : x = 0 := norm_eq_zero.mp hx0.symm
    have h0 : lpOneToFinsupp (0 : finitelySupportedLpOne 𝕜 α) = 0 := by ext a; rfl
    rw [hx_eq, h0, map_zero, norm_zero, zero_smul_set ⟨0, hB0⟩]; exact mem_singleton 0
  · rw [Finsupp.linearCombination_apply]
    have hnorm_sum : ∑ a ∈ (lpOneToFinsupp x).support, ‖x.1 a‖ ≤ ‖x‖ := by
      have hn : ‖x‖ = ∑ a ∈ (lpOneToFinsupp x).support, ‖x.1 a‖ := by
        change ‖x.1‖ = _; rw [← (lp.hasSum_norm_one x.1).tsum_eq]
        exact tsum_eq_sum fun a ha ↦ by
          have ha0 : (lpOneToFinsupp x) a = 0 := Finsupp.notMem_support_iff.mp ha
          change x.1 a = 0 at ha0; simp [ha0]
      exact hn.symm.le
    refine finset_sum_mem_smul_of_absConvex hB0 hB_abs hx_pos (fun _ _ ↦ norm_nonneg _)
      (fun a _ ↦ ?_) hnorm_sum
    rcases eq_or_ne (x.1 a) 0 with h0 | hne
    · have h0' : (lpOneToFinsupp x) a = 0 := h0
      exact ⟨0, hB0, by dsimp only; rw [h0', zero_smul, h0, norm_zero, zero_smul]⟩
    · have hnorm : ‖x.1 a‖ ≠ 0 := norm_ne_zero_iff.mpr hne
      refine ⟨((‖x.1 a‖⁻¹ : ℝ) • x.1 a) • v a, hB_abs.1.smul_mem ?_ (hvB (mem_range_self a)), ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hnorm]
      · dsimp only; have h1 : (‖x.1 a‖ : 𝕜) * (‖x.1 a‖ : 𝕜)⁻¹ = 1 :=
          mul_inv_cancel₀ (by exact_mod_cast hnorm)
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, RCLike.real_smul_eq_coe_mul]
        push_cast; rw [← mul_assoc, h1, one_mul]; rfl

/-- Canonical continuous `𝕜`-linear operator `finitelySupportedLpOne 𝕜 α →L[𝕜] E` sending
`lp.single 1 a 1` to `v a`, for any bounded family `v : α → E`. -/
noncomputable def lpOneFamilySubCLM (v : α → E) (hv : IsVonNBounded 𝕜 (range v)) :
    finitelySupportedLpOne 𝕜 α →L[𝕜] E :=
  let L : finitelySupportedLpOne 𝕜 α →ₗ[𝕜] E :=
    { toFun := fun x ↦ Finsupp.linearCombination 𝕜 v (Finsupp.ofSupportFinite (x.1 : α → 𝕜) x.2)
      map_add' := fun x y ↦ by
        have h : Finsupp.ofSupportFinite ((x + y).1 : α → 𝕜) (x + y).2 =
            Finsupp.ofSupportFinite (x.1 : α → 𝕜) x.2 +
              Finsupp.ofSupportFinite (y.1 : α → 𝕜) y.2 := by ext a; rfl
        rw [h, map_add]
      map_smul' := fun c x ↦ by
        have h : Finsupp.ofSupportFinite ((c • x).1 : α → 𝕜) (c • x).2 =
            c • Finsupp.ofSupportFinite (x.1 : α → 𝕜) x.2 := by ext a; rfl
        rw [h, map_smul]; rfl }
  { toLinearMap := L
    cont := by
      have _ : LocallyConvexSpace 𝕜 E := LocallyConvexSpace.of_real
      refine continuous_of_continuousAt_zero L ?_; rw [continuousAt_def, map_zero]; intro U hU
      obtain ⟨B, ⟨hB_nhds, hB_abs⟩, hBU⟩ := (nhds_hasBasis_absConvex 𝕜 E).mem_iff.mp hU
      obtain ⟨r, hr_pos, hr⟩ := (hv hB_nhds).exists_pos
      have hr_mem : range v ⊆ (r : 𝕜) • B := hr (r : 𝕜) (by simp [abs_of_pos hr_pos])
      refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 (inv_pos.mpr hr_pos)) fun x hx ↦ hBU ?_
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hrB0 : (0 : E) ∈ (r : 𝕜) • B := ⟨0, mem_of_mem_nhds hB_nhds, smul_zero _⟩
      have hrB_abs : AbsConvex 𝕜 ((r : 𝕜) • B) := ⟨hB_abs.1.smul _, hB_abs.2.smul _⟩
      obtain ⟨w, ⟨b, hb, rfl⟩, hxw⟩ := lpOneFamilySubLinear_mem_smul v hrB0 hrB_abs hr_mem x
      dsimp only at hxw; change Finsupp.linearCombination 𝕜 v (lpOneToFinsupp x) ∈ B
      rw [← hxw, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul]
      refine hB_abs.1.smul_mem ?_ hb
      rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x),
        abs_of_pos hr_pos]
      exact ((mul_lt_mul_of_pos_right hx hr_pos).trans_eq (inv_mul_cancel₀ hr_pos.ne')).le }

/-- Pointwise `tsum` formula for `lpOneFamilySubCLM`. -/
theorem lpOneFamilySubCLM_apply (v : α → E) (hv : IsVonNBounded 𝕜 (range v))
    (x : finitelySupportedLpOne 𝕜 α) :
    lpOneFamilySubCLM v hv x = ∑' a : α, x.1 a • v a := by
  change Finsupp.linearCombination 𝕜 v (lpOneToFinsupp x) = _
  rw [Finsupp.linearCombination_apply]
  exact (tsum_eq_sum fun a ha ↦ by
    have ha0 : (lpOneToFinsupp x) a = 0 := Finsupp.notMem_support_iff.mp ha
    simp [ha0]).symm

/-- Action of `lpOneFamilySubCLM` on coordinate vectors. -/
theorem lpOneFamilySubCLM_single (v : α → E) (hv : IsVonNBounded 𝕜 (range v))
    [DecidableEq α] (a : α) (c : 𝕜) :
    lpOneFamilySubCLM v hv ⟨lp.single 1 a c, single_mem_finitelySupportedLpOne a c⟩ = c • v a := by
  rw [lpOneFamilySubCLM_apply, tsum_eq_single a]
  · change (lp.single 1 a c : α → 𝕜) a • v a = c • v a; simp [lp.single_apply]
  · intro b hb; change (lp.single 1 a c : α → 𝕜) b • v b = 0
    simp [lp.single_apply, Pi.single_eq_of_ne hb]

section Extension
variable [T2Space E] [ConvenientSpace E]

/-- Existence and closed-hull bound for the `ℓ¹` continuous extension of a bounded family. -/
theorem exists_lpOneFamilyCLM (v : α → E) (hv : IsVonNBounded 𝕜 (range v)) :
    ∃ T : lp (fun _ : α ↦ 𝕜) 1 →L[𝕜] E,
      (∀ x : finitelySupportedLpOne 𝕜 α, T (x : lp (fun _ : α ↦ 𝕜) 1) =
        lpOneFamilySubCLM v hv x) ∧
      ∀ y : lp (fun _ : α ↦ 𝕜) 1, ‖y‖ ≤ 1 →
        T y ∈ closedAbsConvexHull 𝕜 (insert (0 : E) (range v)) := by
  have _ : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  let B : Set E := closedAbsConvexHull 𝕜 (insert (0 : E) (range v))
  have hB0 : (0 : E) ∈ B := subset_closedAbsConvexHull (mem_insert 0 (range v))
  have hB_abs : AbsConvex 𝕜 B := absConvex_convexClosedHull
  have hB_bdd : IsVonNBounded 𝕜 B := (hv.insert 0).closedAbsConvexHull
  let _ : IsBoundedDisk B := isBoundedDisk_of_absConvex hB0 hB_abs hB_bdd
  let _ := DiskSpan.normedSpaceOfBalanced B hB_abs.1
  have _ : CompleteSpace (DiskSpan B) :=
    ConvenientSpace.completeSpace_diskSpan hB0 hB_abs hB_bdd isClosed_closedAbsConvexHull
  have hvB : range v ⊆ B := (subset_insert (0 : E) (range v)).trans subset_closedAbsConvexHull
  have hmem_span : ∀ x : finitelySupportedLpOne 𝕜 α,
      lpOneFamilySubCLM v hv x ∈ Submodule.span ℝ B := fun x ↦ by
    obtain ⟨b, hb, hbx⟩ := lpOneFamilySubLinear_mem_smul v hB0 hB_abs hvB x
    dsimp only at hbx; change Finsupp.linearCombination 𝕜 v (lpOneToFinsupp x) ∈ Submodule.span ℝ B
    rw [← hbx]; exact (Submodule.span ℝ B).smul_mem ‖x‖ (Submodule.subset_span hb)
  let fB : finitelySupportedLpOne 𝕜 α →L[𝕜] DiskSpan B :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ DiskSpan.ofMem B (hmem_span x)
        map_add' := fun x y ↦ DiskSpan.ext (map_add (lpOneFamilySubCLM v hv) x y)
        map_smul' := fun c x ↦ DiskSpan.ext (by
          rw [RingHom.id_apply, DiskSpan.coe_smulOfNormedSpace, DiskSpan.coe_ofMem,
            DiskSpan.coe_ofMem, map_smul]) }
      1 fun x ↦ by
        rw [one_mul]; refine DiskSpan.norm_le_of_mem_smul (norm_nonneg x) ?_
        change Finsupp.linearCombination 𝕜 v (lpOneToFinsupp x) ∈ ‖x‖ • B
        exact lpOneFamilySubLinear_mem_smul v hB0 hB_abs hvB x
  let FB := fB.extend (finitelySupportedLpOne 𝕜 α).subtypeL
  have hdense : DenseRange (finitelySupportedLpOne 𝕜 α).subtypeL :=
    (dense_finitelySupportedLpOne 𝕜 α).denseRange_val
  have hFB_norm : ‖FB‖ ≤ 1 := by
    have he : ∀ x : finitelySupportedLpOne 𝕜 α,
        ‖x‖ ≤ ((1 : ℝ≥0) : ℝ) * ‖(finitelySupportedLpOne 𝕜 α).subtypeL x‖ := fun x ↦ by simp
    exact (ContinuousLinearMap.opNorm_extend_le fB hdense he).trans
      (by simpa using LinearMap.mkContinuous_norm_le _ zero_le_one _)
  refine ⟨(diskSpanInclusionRCLike B hB_abs.1).comp FB, fun x ↦ ?_, fun y hy ↦ ?_⟩
  · have heq := ContinuousLinearMap.extend_eq fB hdense
      isUniformEmbedding_subtype_val.isUniformInducing x
    change ((FB ((finitelySupportedLpOne 𝕜 α).subtypeL x) : DiskSpan B) : E) = _
    rw [heq]; rfl
  · have hnorm : ‖FB y‖ ≤ 1 := (FB.le_opNorm y).trans
      ((mul_le_mul hFB_norm hy (norm_nonneg y) zero_le_one).trans_eq (one_mul 1))
    exact (DiskSpan.norm_le_one_iff_mem isClosed_closedAbsConvexHull (FB y)).mp hnorm

/-- Unique continuous `𝕜`-linear extension `lp (fun _ : α ↦ 𝕜) 1 →L[𝕜] E` sending
`lp.single 1 a 1` to `v a`, for any bounded family `v : α → E` in a Hausdorff convenient LCS. -/
noncomputable def lpOneFamilyCLM (v : α → E) (hv : IsVonNBounded 𝕜 (range v)) :
    lp (fun _ : α ↦ 𝕜) 1 →L[𝕜] E := Classical.choose (exists_lpOneFamilyCLM v hv)

/-- `lpOneFamilyCLM` agrees with `lpOneFamilySubCLM` on `finitelySupportedLpOne 𝕜 α`. -/
@[simp, grind =] theorem lpOneFamilyCLM_coe (v : α → E) (hv : IsVonNBounded 𝕜 (range v))
    (x : finitelySupportedLpOne 𝕜 α) :
    lpOneFamilyCLM v hv (x : lp (fun _ : α ↦ 𝕜) 1) = lpOneFamilySubCLM v hv x :=
  (Classical.choose_spec (exists_lpOneFamilyCLM v hv)).1 x

/-- Action of `lpOneFamilyCLM` on coordinate vectors. -/
@[simp, grind =] theorem lpOneFamilyCLM_single (v : α → E) (hv : IsVonNBounded 𝕜 (range v))
    [DecidableEq α] (a : α) (c : 𝕜) : lpOneFamilyCLM v hv (lp.single 1 a c) = c • v a := by
  let x : finitelySupportedLpOne 𝕜 α := ⟨lp.single 1 a c, single_mem_finitelySupportedLpOne a c⟩
  change lpOneFamilyCLM v hv (x : lp (fun _ : α ↦ 𝕜) 1) = c • v a
  rw [lpOneFamilyCLM_coe, lpOneFamilySubCLM_single]

/-- Uniqueness of `lpOneFamilyCLM` among continuous linear maps extending `lpOneFamilySubCLM`. -/
theorem lpOneFamilyCLM_unique (v : α → E) (hv : IsVonNBounded 𝕜 (range v))
    {g : lp (fun _ : α ↦ 𝕜) 1 →L[𝕜] E}
    (hg : ∀ x : finitelySupportedLpOne 𝕜 α,
      g (x : lp (fun _ : α ↦ 𝕜) 1) = lpOneFamilySubCLM v hv x) : g = lpOneFamilyCLM v hv :=
  DFunLike.ext' (Continuous.ext_on (dense_finitelySupportedLpOne 𝕜 α) g.continuous
    (lpOneFamilyCLM v hv).continuous fun x hx ↦
      (hg ⟨x, hx⟩).trans (lpOneFamilyCLM_coe v hv ⟨x, hx⟩).symm)

/-- Unconditional series representation of `lpOneFamilyCLM v hv y`. -/
theorem lpOneFamilyCLM_hasSum (v : α → E) (hv : IsVonNBounded 𝕜 (range v))
    (y : lp (fun _ : α ↦ 𝕜) 1) : HasSum (fun a : α ↦ y a • v a) (lpOneFamilyCLM v hv y) := by
  classical
  simpa only [Function.comp_def, lpOneFamilyCLM_single] using
    (lp.hasSum_single (E := fun _ : α ↦ 𝕜) ENNReal.one_ne_top y).mapL (lpOneFamilyCLM v hv)

/-- `lpOneFamilyCLM` maps the closed unit ball of `ℓ¹` into
`closedAbsConvexHull 𝕜 (insert 0 (range v))`. -/
theorem lpOneFamilyCLM_mem_closedAbsConvexHull (v : α → E) (hv : IsVonNBounded 𝕜 (range v))
    {y : lp (fun _ : α ↦ 𝕜) 1} (hy : ‖y‖ ≤ 1) :
    lpOneFamilyCLM v hv y ∈ closedAbsConvexHull 𝕜 (insert (0 : E) (range v)) :=
  (Classical.choose_spec (exists_lpOneFamilyCLM v hv)).2 y hy
end Extension
end FamilyLpOneOperators

section DiskLpOneAPI
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E]

/-- Canonical continuous `𝕜`-linear operator `finitelySupportedLpOne 𝕜 A →L[𝕜] E` sending
`lp.single 1 a 1` to `(a : E)`, for any von Neumann bounded subset `A ⊆ E`. -/
noncomputable def diskLpOneSubCLM (A : Set E) (hA : IsVonNBounded 𝕜 A) :
    finitelySupportedLpOne 𝕜 A →L[𝕜] E :=
  lpOneFamilySubCLM (Subtype.val : A → E) (hA.subset fun _ ⟨x, h⟩ ↦ h ▸ x.2)

/-- Evaluation of `diskLpOneSubCLM` as a finite-support series. -/
theorem diskLpOneSubCLM_apply (A : Set E) (hA : IsVonNBounded 𝕜 A)
    (x : finitelySupportedLpOne 𝕜 A) : diskLpOneSubCLM A hA x = ∑' a : A, x.1 a • (a : E) :=
  lpOneFamilySubCLM_apply (Subtype.val : A → E) _ x

/-- Action of `diskLpOneSubCLM` on coordinate vectors `e_a`. -/
theorem diskLpOneSubCLM_single (A : Set E) (hA : IsVonNBounded 𝕜 A) [DecidableEq A]
    (a : A) (c : 𝕜) :
    diskLpOneSubCLM A hA ⟨lp.single 1 a c, single_mem_finitelySupportedLpOne a c⟩ = c • (a : E) :=
  lpOneFamilySubCLM_single (Subtype.val : A → E) _ a c

section Extension
variable [T2Space E] [ConvenientSpace E]
/-- Unique continuous `𝕜`-linear extension `lp (fun _ : A ↦ 𝕜) 1 →L[𝕜] E` of `diskLpOneSubCLM`,
for any von Neumann bounded subset `A ⊆ E` of a Hausdorff convenient LCS. -/
noncomputable def diskLpOneCLM (A : Set E) (hA : IsVonNBounded 𝕜 A) :
    lp (fun _ : A ↦ 𝕜) 1 →L[𝕜] E :=
  lpOneFamilyCLM (Subtype.val : A → E) (hA.subset fun _ ⟨x, h⟩ ↦ h ▸ x.2)

/-- `diskLpOneCLM` agrees with `diskLpOneSubCLM` on `finitelySupportedLpOne 𝕜 A`. -/
@[simp, grind =] theorem diskLpOneCLM_coe (A : Set E) (hA : IsVonNBounded 𝕜 A)
    (x : finitelySupportedLpOne 𝕜 A) :
    diskLpOneCLM A hA (x : lp (fun _ : A ↦ 𝕜) 1) = diskLpOneSubCLM A hA x :=
  lpOneFamilyCLM_coe (Subtype.val : A → E) _ x

/-- Action of `diskLpOneCLM` on coordinate vectors `e_a`. -/
@[simp, grind =] theorem diskLpOneCLM_single (A : Set E) (hA : IsVonNBounded 𝕜 A)
    [DecidableEq A] (a : A) (c : 𝕜) : diskLpOneCLM A hA (lp.single 1 a c) = c • (a : E) :=
  lpOneFamilyCLM_single (Subtype.val : A → E) _ a c

/-- Uniqueness of `diskLpOneCLM` among continuous linear maps extending `diskLpOneSubCLM`. -/
theorem diskLpOneCLM_unique (A : Set E) (hA : IsVonNBounded 𝕜 A)
    {g : lp (fun _ : A ↦ 𝕜) 1 →L[𝕜] E}
    (hg : ∀ x : finitelySupportedLpOne 𝕜 A,
      g (x : lp (fun _ : A ↦ 𝕜) 1) = diskLpOneSubCLM A hA x) : g = diskLpOneCLM A hA :=
  lpOneFamilyCLM_unique (Subtype.val : A → E) _ hg

/-- `diskLpOneCLM` maps the closed unit ball of `lp (fun _ : A ↦ 𝕜) 1` into
`closedAbsConvexHull 𝕜 (insert 0 A)`. -/
theorem diskLpOneCLM_mem_closedAbsConvexHull (A : Set E) (hA : IsVonNBounded 𝕜 A)
    {y : lp (fun _ : A ↦ 𝕜) 1} (hy : ‖y‖ ≤ 1) :
    diskLpOneCLM A hA y ∈ closedAbsConvexHull 𝕜 (insert (0 : E) A) := by
  have hsub : insert (0 : E) (range (Subtype.val : A → E)) ⊆ insert 0 A :=
    insert_subset_insert (fun _ ⟨x, h⟩ ↦ h ▸ x.2)
  exact (closedAbsConvexHull 𝕜).monotone hsub
    (lpOneFamilyCLM_mem_closedAbsConvexHull (Subtype.val : A → E) _ hy)
end Extension
end DiskLpOneAPI

private lemma closedAbsConvexHull_range_eq_insert_zero {𝕜 E : Type*} [SeminormedRing 𝕜]
    [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] (u : ℕ → E) :
    closedAbsConvexHull 𝕜 (insert (0 : E) (range u)) = closedAbsConvexHull 𝕜 (range u) :=
  le_antisymm
    (closedAbsConvexHull_min (insert_subset (absConvexHull_subset_closedAbsConvexHull
      zero_mem_absConvexHull) subset_closedAbsConvexHull)
      absConvex_convexClosedHull isClosed_closedAbsConvexHull)
    ((closedAbsConvexHull 𝕜).monotone (subset_insert 0 (range u)))
end LocallyConvex

section LocalCompletenessEquivalence
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] [T2Space E]

namespace LocallyConvex
private lemma isCompact_lpOne_closedBall_image {F : Type*} [TopologicalSpace F]
    (f : lp (fun _ : ℕ ↦ 𝕜) 1 → F)
    (hf : ContinuousOn (fun Λ : WeakDual 𝕜 C₀(ℕ, 𝕜) ↦
      f ((ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ).symm Λ.toStrongDual))
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1)) :
    IsCompact (f '' Metric.closedBall (0 : lp (fun _ : ℕ ↦ 𝕜) 1) 1) := by
  let D := ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ
  let e : WeakDual 𝕜 C₀(ℕ, 𝕜) → lp (fun _ : ℕ ↦ 𝕜) 1 := fun Λ ↦ D.symm Λ.toStrongDual
  have himg_K₀ : e '' (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1) =
      Metric.closedBall (0 : lp (fun _ : ℕ ↦ 𝕜) 1) 1 := by
    ext y; simp only [mem_image, mem_preimage, Metric.mem_closedBall, dist_zero_right, e]
    refine ⟨fun ⟨Λ, hΛ, h⟩ ↦ h ▸ ?_, fun hy ↦ ⟨StrongDual.toWeakDual (D y), ?_, by simp [D]⟩⟩
    · rw [LinearIsometryEquiv.norm_map]; exact hΛ
    · simpa [D] using hy
  rw [← himg_K₀, ← image_comp]
  exact (WeakDual.isCompact_closedBall 0 1).image_of_continuousOn hf

private lemma absConvexHull_range_subset_lpOne_image (u : ℕ → E) (hu : IsVonNBounded 𝕜 (range u))
    [ConvenientSpace E] :
    absConvexHull 𝕜 (range u) ⊆
      lpOneFamilyCLM u hu '' Metric.closedBall (0 : lp (fun _ : ℕ ↦ 𝕜) 1) 1 := by
  refine absConvexHull_min ?_ ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨lp.single 1 n (1 : 𝕜), by rw [Metric.mem_closedBall, dist_zero_right,
      lp.norm_single (by simp), norm_one], by simp⟩
  · rintro c hc _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨c • y, ?_, map_smul (lpOneFamilyCLM u hu) c y⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢; rw [norm_smul]
    exact (mul_le_mul hc hy (norm_nonneg y) zero_le_one).trans_eq (one_mul 1)
  · exact convex_RCLike_iff_convex_real.mpr ((convex_closedBall (0 : lp (fun _ : ℕ ↦ 𝕜) 1) 1
      ).linear_image ((lpOneFamilyCLM u hu).toLinearMap.restrictScalars ℝ))

end LocallyConvex

namespace ConvenientSpace
open LocallyConvex

/-- **Weak-null hull compactness**: in a Hausdorff convenient locally convex space over
`[RCLike 𝕜]`, for every weakly null sequence `u : ℕ → E`, `closedAbsConvexHull 𝕜 (Set.range u)`
is weakly compact. -/
theorem isCompact_toWeakSpace_closedAbsConvexHull_range [ConvenientSpace E]
    {u : ℕ → E} (hu : Tendsto (toWeakSpace 𝕜 E ∘ u) atTop (𝓝 0)) :
    IsCompact (toWeakSpace 𝕜 E '' closedAbsConvexHull 𝕜 (range u)) := by
  have _ : SeparatingDual 𝕜 E := separatingDual_of_locallyConvex_t1 (E := E)
  have _ : T2Space (WeakSpace 𝕜 E) := inferInstance
  have _ : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have hu_bdd : IsVonNBounded 𝕜 (range u) :=
    isVonNBounded_iff_isVonNBounded_toWeakSpace.mpr
      (by simpa [range_comp] using hu.isVonNBounded_range 𝕜)
  let T := lpOneFamilyCLM u hu_bdd
  let Tw : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] WeakSpace 𝕜 E := (toWeakSpaceCLM 𝕜 E).comp T
  let e : WeakDual 𝕜 C₀(ℕ, 𝕜) → lp (fun _ : ℕ ↦ 𝕜) 1 :=
    fun Λ ↦ (ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ).symm Λ.toStrongDual
  have hcont : Continuous (Tw ∘ e) := by
    refine WeakBilin.continuous_of_continuous_eval _ fun φ ↦ ?_
    have hφ_lim : Tendsto (fun n : ℕ ↦ φ (u n)) cofinite (𝓝 0) := by
      rw [Nat.cofinite_eq_atTop]
      have hlim := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu φ
      change Tendsto (fun n ↦ φ (u n)) atTop (𝓝 (φ (0 : E))) at hlim
      rwa [map_zero] at hlim
    let gφ := ZeroAtInftyContinuousMap.mkOfDiscrete (fun n ↦ φ (u n)) hφ_lim
    have heq : (fun Λ : WeakDual 𝕜 C₀(ℕ, 𝕜) ↦ φ ((toWeakSpace 𝕜 E).symm (Tw (e Λ)))) =
        fun Λ ↦ Λ gφ := by
      ext Λ
      have hhas' : HasSum (fun n ↦ (e Λ n) * gφ n) (φ (T (e Λ))) := by
        simpa [gφ, map_smul, smul_eq_mul, mul_comm] using
          (lpOneFamilyCLM_hasSum u hu_bdd (e Λ)).mapL φ
      have hdual : HasSum (fun n ↦ (e Λ n) * gφ n) (Λ gφ) := by
        have hsum := ZeroAtInftyContinuousMap.hasSum_apply_single_one_mul Λ.toStrongDual gφ
        change HasSum (fun n ↦ Λ.toStrongDual (ZeroAtInftyContinuousMap.single n 1) * gφ n)
          (Λ gφ) at hsum
        simpa only [ZeroAtInftyContinuousMap.dualEquiv_symm_apply, e] using hsum
      exact hhas'.unique hdual
    change Continuous (fun Λ : WeakDual 𝕜 C₀(ℕ, 𝕜) ↦ φ ((toWeakSpace 𝕜 E).symm (Tw (e Λ))))
    rw [heq]; exact WeakDual.eval_continuous gφ
  have hcpt_img : IsCompact (toWeakSpace 𝕜 E '' (T '' Metric.closedBall 0 1)) := by
    rw [← image_comp]; exact isCompact_lpOne_closedBall_image Tw hcont.continuousOn
  have hcl_eq : toWeakSpace 𝕜 E '' closedAbsConvexHull 𝕜 (range u) =
      toWeakSpace 𝕜 E '' (T '' Metric.closedBall 0 1) := by
    refine Subset.antisymm ?_ (image_mono ?_)
    · rw [closedAbsConvexHull_eq_closure_absConvexHull,
        (convex_absConvexHull.lift ℝ).toWeakSpace_closure 𝕜]
      exact closure_minimal (image_mono (absConvexHull_range_subset_lpOne_image u hu_bdd))
        hcpt_img.isClosed
    · rintro _ ⟨y, hy, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right] at hy
      rw [← closedAbsConvexHull_range_eq_insert_zero]
      exact lpOneFamilyCLM_mem_closedAbsConvexHull u hu_bdd hy
  exact hcl_eq ▸ hcpt_img

/-- Every Hausdorff locally convex `ConvenientSpace` over `[RCLike 𝕜]` is locally complete. -/
theorem isLocallyComplete [ConvenientSpace E] : IsLocallyComplete 𝕜 E := by
  have _ : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have _ : LocallyConvexSpace 𝕜 E := LocallyConvexSpace.of_real
  refine ⟨fun u hu ↦ ?_⟩
  have hu_bdd : IsVonNBounded 𝕜 (range u) := hu.isVonNBounded_range 𝕜
  let T := lpOneFamilyCLM u hu_bdd
  let e : WeakDual 𝕜 C₀(ℕ, 𝕜) → lp (fun _ : ℕ ↦ 𝕜) 1 :=
    fun Λ ↦ (ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ).symm Λ.toStrongDual
  let K₀ : Set (WeakDual 𝕜 C₀(ℕ, 𝕜)) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1
  have hcontOn : ContinuousOn (T ∘ e) K₀ := by
    intro Λ₀ hΛ₀ U hU; change U ∈ 𝓝 (T (e Λ₀)) at hU
    rw [← map_add_left_nhds_zero (T (e Λ₀)), Filter.mem_map] at hU
    obtain ⟨V, ⟨hV_nhds, hV_cl, hV_abs⟩, hVU⟩ := (nhds_hasBasis_absConvex_closed 𝕜 E).mem_iff.mp hU
    have hV4_nhds : (4 : 𝕜)⁻¹ • V ∈ 𝓝 (0 : E) :=
      (set_smul_mem_nhds_zero_iff (inv_ne_zero (by norm_num : (4 : 𝕜) ≠ 0))).mpr hV_nhds
    obtain ⟨N, hN⟩ := (hu.eventually hV4_nhds).exists_forall_of_atTop
    choose rn hrn_pos hrn using fun n : ℕ ↦
      ((absorbent_nhds_zero (𝕜 := 𝕜) hV_nhds) (u n)).exists_pos
    let r : ℝ := 1 + ∑ n ∈ Finset.range N, rn n
    have hr_pos : 0 < r := by
      have : 0 ≤ ∑ n ∈ Finset.range N, rn n := Finset.sum_nonneg fun n _ ↦ (hrn_pos n).le
      linarith
    have hr_mem : ∀ n < N, u n ∈ (r : 𝕜) • V := fun n hn ↦ by
      have hrn_le : rn n ≤ r := by
        have hle := Finset.single_le_sum (fun k _ ↦ (hrn_pos k).le) (Finset.mem_range.mpr hn)
        linarith
      obtain ⟨v, hvV, huv⟩ := hrn n (rn n) (by simp [abs_of_pos (hrn_pos n)]) rfl
      refine ⟨((rn n : ℝ) / r : 𝕜) • v, hV_abs.1.smul_mem ?_ hvV, ?_⟩
      · rw [norm_div, RCLike.norm_ofReal, RCLike.norm_ofReal,
          abs_of_nonneg (hrn_pos n).le, abs_of_pos hr_pos, div_le_one hr_pos]; exact hrn_le
      · dsimp only; have hc : (r : 𝕜) * ((rn n : 𝕜) / (r : 𝕜)) = (rn n : 𝕜) := by
          field_simp [show (r : 𝕜) ≠ 0 by exact_mod_cast hr_pos.ne']
        rw [smul_smul, hc]; exact huv
    let δ : ℝ := (2 * ((N : ℝ) + 1) * r)⁻¹; have hδ_pos : 0 < δ := by positivity
    let M : Set (WeakDual 𝕜 C₀(ℕ, 𝕜)) :=
      ⋂ n ∈ Finset.range N, {Λ | ‖(Λ - Λ₀) (ZeroAtInftyContinuousMap.single n (1 : 𝕜))‖ < δ}
    have hM_open : IsOpen M := isOpen_biInter_finset fun n _ ↦
      isOpen_lt ((WeakDual.eval_continuous (ZeroAtInftyContinuousMap.single n (1 : 𝕜))).sub
        continuous_const).norm continuous_const
    have hΛ₀M : Λ₀ ∈ M := mem_iInter₂.mpr fun n _ ↦ by
      have h0 : (Λ₀ - Λ₀) (ZeroAtInftyContinuousMap.single n (1 : 𝕜)) = 0 := by rw [sub_self]; rfl
      rw [mem_ofPred_eq, h0, norm_zero]; exact hδ_pos
    refine mem_nhdsWithin.mpr ⟨M, hM_open, hΛ₀M, fun Λ ⟨hΛM, hΛK₀⟩ ↦ ?_⟩
    change T (e Λ) ∈ U
    have hdiff_mem : T (e Λ - e Λ₀) ∈ V := by
      let a : lp (fun _ : ℕ ↦ 𝕜) 1 := e Λ - e Λ₀
      have ha_norm : ‖a‖ ≤ 2 := by
        have h1 : ‖e Λ‖ ≤ 1 := by
          change ‖(ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ).symm Λ.toStrongDual‖ ≤ 1
          rw [LinearIsometryEquiv.norm_map]
          simpa [K₀, Metric.mem_closedBall, dist_zero_right] using hΛK₀
        have h2 : ‖e Λ₀‖ ≤ 1 := by
          change ‖(ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ).symm Λ₀.toStrongDual‖ ≤ 1
          rw [LinearIsometryEquiv.norm_map]
          simpa [K₀, Metric.mem_closedBall, dist_zero_right] using hΛ₀
        linarith [norm_sub_le (e Λ) (e Λ₀)]
      refine hV_cl.mem_of_tendsto (lpOneFamilyCLM_hasSum u hu_bdd a).tendsto_sum_nat ?_
      filter_upwards [eventually_ge_atTop N] with m hm
      rw [← Finset.sum_range_add_sum_Ico (fun n ↦ a n • u n) hm]
      have hV0 : (0 : E) ∈ V := mem_of_mem_nhds hV_nhds
      have hpart1 : ∑ n ∈ Finset.range N, a n • u n ∈ (1 / 2 : ℝ) • V := by
        refine finset_sum_mem_smul_of_absConvex hV0 hV_abs (by positivity)
          (w := fun _ ↦ δ * r) (fun _ _ ↦ mul_nonneg hδ_pos.le hr_pos.le) (fun n hn ↦ ?_) ?_
        · have han : ‖a n‖ < δ := by
            have ha_eq : a n = (Λ - Λ₀) (ZeroAtInftyContinuousMap.single n (1 : 𝕜)) := by
              dsimp only [a, e]; rw [lp.coeFn_sub, Pi.sub_apply,
                ZeroAtInftyContinuousMap.dualEquiv_symm_apply,
                ZeroAtInftyContinuousMap.dualEquiv_symm_apply]; rfl
            simpa [ha_eq] using mem_iInter₂.mp hΛM n hn
          obtain ⟨v, hvV, huv⟩ := hr_mem n (Finset.mem_range.mp hn)
          refine ⟨((a n * (r : 𝕜)) / ((δ * r : ℝ) : 𝕜)) • v, hV_abs.1.smul_mem ?_ hvV, ?_⟩
          · rw [norm_div, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
              abs_of_pos hr_pos, abs_of_pos (mul_pos hδ_pos hr_pos),
              div_le_one (mul_pos hδ_pos hr_pos)]
            exact mul_le_mul_of_nonneg_right han.le hr_pos.le
          · dsimp only at huv ⊢
            have hne : ((δ * r : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast (mul_pos hδ_pos hr_pos).ne'
            have hc : ((δ * r : ℝ) : 𝕜) * (a n * (r : 𝕜) / ((δ * r : ℝ) : 𝕜)) =
                a n * (r : 𝕜) := by field_simp [hne]
            rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, hc, ← smul_smul, huv]
        · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, δ]
          calc (N : ℝ) * ((2 * ((N : ℝ) + 1) * r)⁻¹ * r) = (N : ℝ) / (2 * ((N : ℝ) + 1)) := by
                field_simp [hr_pos.ne']
            _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
      have hpart2 : ∑ n ∈ Finset.Ico N m, a n • u n ∈ (1 / 2 : ℝ) • V := by
        refine finset_sum_mem_smul_of_absConvex hV0 hV_abs (by positivity)
          (w := fun n ↦ ‖a n‖ * (1 / 4 : ℝ))
          (fun n _ ↦ mul_nonneg (norm_nonneg (a n)) (by positivity)) (fun n hn ↦ ?_) ?_
        · obtain ⟨v, hvV, huv⟩ := hN n (Finset.mem_Ico.mp hn).1
          rcases eq_or_ne (a n) 0 with h0 | hne
          · exact ⟨0, hV0, by simp [h0]⟩
          · refine ⟨((‖a n‖⁻¹ : ℝ) • a n) • v, hV_abs.1.smul_mem ?_ hvV, ?_⟩
            · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
                inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
            · dsimp only at huv ⊢
              have hne' : (‖a n‖ : 𝕜) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hne
              have hc : (((‖a n‖ * (1 / 4 : ℝ) : ℝ) : 𝕜) * ((‖a n‖⁻¹ : ℝ) : 𝕜) * a n) =
                  a n * (4 : 𝕜)⁻¹ := by push_cast; field_simp [hne']
              rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, RCLike.real_smul_eq_coe_mul,
                ← mul_assoc, hc, ← smul_smul, huv]
        · calc ∑ n ∈ Finset.Ico N m, ‖a n‖ * (1 / 4 : ℝ)
              = (∑ n ∈ Finset.Ico N m, ‖a n‖) * (1 / 4 : ℝ) := (Finset.sum_mul ..).symm
            _ ≤ ‖a‖ * (1 / 4 : ℝ) := by
                gcongr; rw [← (lp.hasSum_norm_one a).tsum_eq]
                exact (lp.hasSum_norm_one a).summable.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
            _ ≤ 2 * (1 / 4 : ℝ) := by gcongr
            _ = 1 / 2 := by norm_num
      obtain ⟨v₁, hv₁, h1⟩ := hpart1; obtain ⟨v₂, hv₂, h2⟩ := hpart2; rw [← h1, ← h2]
      exact (hV_abs.2.lift ℝ) hv₁ hv₂ (by positivity) (by positivity) (by norm_num)
    rw [show T (e Λ) = T (e Λ₀) + T (e Λ - e Λ₀) by rw [map_sub, add_sub_cancel]]
    exact hVU hdiff_mem
  have hcpt_img := isCompact_lpOne_closedBall_image T hcontOn
  have heq_hull : closedAbsConvexHull 𝕜 (range u) = T '' Metric.closedBall 0 1 := by
    refine Subset.antisymm (closedAbsConvexHull_min
      (subset_absConvexHull.trans (absConvexHull_range_subset_lpOne_image u hu_bdd))
      ⟨?_, convex_RCLike_iff_convex_real.mpr ((convex_closedBall (0 : lp (fun _ : ℕ ↦ 𝕜) 1) 1
          ).linear_image (T.toLinearMap.restrictScalars ℝ))⟩ hcpt_img.isClosed) ?_
    · rintro c hc _ ⟨y, hy, rfl⟩; rcases hy with ⟨z, hz, rfl⟩
      refine ⟨c • z, ?_, map_smul T c z⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢; rw [norm_smul]
      exact (mul_le_mul hc hz (norm_nonneg z) zero_le_one).trans_eq (one_mul 1)
    · rintro _ ⟨y, hy, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right] at hy
      rw [← closedAbsConvexHull_range_eq_insert_zero]
      exact lpOneFamilyCLM_mem_closedAbsConvexHull u hu_bdd hy
  exact heq_hull ▸ hcpt_img

end ConvenientSpace

namespace LocallyConvex

/-- Every Hausdorff locally convex space over `[RCLike 𝕜]` that is locally complete is a
`ConvenientSpace`. -/
theorem IsLocallyComplete.convenientSpace [h : IsLocallyComplete 𝕜 E] : ConvenientSpace E := by
  have _ : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have _ : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  rw [convenientSpace_iff_forall_isMackeyCauchySeq_tendsto]; intro u hu
  obtain ⟨B, hB, μ, hμ, hmem⟩ := hu
  have hu_cauchy : CauchySeq u := by
    rw [cauchySeq_iff]; intro W hW; rw [uniformity_eq_comap_nhds_zero] at hW
    obtain ⟨U, hU, hUW⟩ := Filter.mem_comap.mp hW
    obtain ⟨r, hr_pos, hr⟩ := (hB.isVonNBounded hU).exists_pos
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hμ r⁻¹ (inv_pos.mpr hr_pos)
    refine ⟨N, fun m hm n hn ↦ hUW ?_⟩
    obtain ⟨b, hbB, hmn⟩ := hmem n m
    have hμ_lt : |μ (min n m)| < r⁻¹ := by
      simpa [Real.dist_eq] using hN (min n m) (le_min hn hm)
    have hdiff : u n - u m = μ (min n m) • b := hmn.symm
    rcases eq_or_ne (μ (min n m)) 0 with h0 | hne
    · change u n - u m ∈ U; rw [hdiff, h0, zero_smul]; exact mem_of_mem_nhds hU
    · have hle : r ≤ ‖(μ (min n m))⁻¹‖ := by
        rw [Real.norm_eq_abs, abs_inv]; exact ((lt_inv_comm₀ (abs_pos.mpr hne) hr_pos).mp hμ_lt).le
      have hsub := hr (μ (min n m))⁻¹ hle hbB
      rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hne), inv_inv] at hsub
      change u n - u m ∈ U; rw [hdiff]; exact hsub
  have hM : ∀ k : ℕ, ∃ M : ℕ, ∀ m ≥ M, |μ m| ≤ (1 / 4 : ℝ) ^ k := fun k ↦ by
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hμ ((1 / 4 : ℝ) ^ k) (by positivity)
    exact ⟨M, fun m hm ↦ by simpa [Real.dist_eq] using (hM m hm).le⟩
  let M : ℕ → ℕ := fun k ↦ Classical.choose (hM k)
  let n : ℕ → ℕ := Nat.rec (M 0) (fun k nk ↦ max (nk + 1) (M (k + 1)))
  have hn_strict : StrictMono n :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hn_bound : ∀ k : ℕ, |μ (n k)| ≤ (1 / 4 : ℝ) ^ k := fun k ↦ by
    cases k with
    | zero => exact Classical.choose_spec (hM 0) (M 0) le_rfl
    | succ k => exact Classical.choose_spec (hM (k + 1)) _ (le_max_right _ _)
  let v : ℕ → E := fun k ↦ ((2 : ℝ) ^ k) • (u (n (k + 1)) - u (n k))
  have hv_mem : ∀ k, ∃ b ∈ B, v k = ((2 : ℝ) ^ k * μ (n k)) • b := fun k ↦ by
    obtain ⟨b, hbB, hnb⟩ := hmem (n (k + 1)) (n k)
    rw [min_eq_right (hn_strict (Nat.lt_succ_self k)).le] at hnb
    exact ⟨b, hbB, by simp [v, ← hnb, smul_smul]⟩
  choose b hbB hvb using hv_mem
  have hv_lim : Tendsto v atTop (𝓝 0) := by
    have hcoeff : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k * μ (n k)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      calc (2 : ℝ) ^ k * |μ (n k)| ≤ (2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left (hn_bound k) (by positivity)
        _ = (1 / 2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    have hveq : v = (fun k ↦ (2 : ℝ) ^ k * μ (n k)) • b := funext hvb
    rw [hveq]; exact hB.isVonNBounded.smul_tendsto_zero (Eventually.of_forall hbB) hcoeff
  let K : Set E := closedAbsConvexHull 𝕜 (range v)
  have hK_cpt : IsCompact K := h.1 v hv_lim
  have hK0 : (0 : E) ∈ K := absConvexHull_subset_closedAbsConvexHull zero_mem_absConvexHull
  have hK_abs : AbsConvex 𝕜 K := absConvex_convexClosedHull
  let w : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  have hsub_mem : ∀ m : ℕ, u (n m) ∈ (fun z ↦ u (n 0) + z) '' ((2 : ℝ) • K) := fun m ↦ by
    refine ⟨u (n m) - u (n 0), ?_, add_sub_cancel _ _⟩
    have htel : u (n m) - u (n 0) = ∑ k ∈ Finset.range m, w k • v k := by
      have hterm : ∀ k, w k • v k = u (n (k + 1)) - u (n k) := fun k ↦ by simp [w, v, smul_smul]
      simp_rw [hterm]; exact (Finset.sum_range_sub (fun k ↦ u (n k)) m).symm
    rw [htel]
    exact finset_sum_mem_smul_of_absConvex hK0 hK_abs zero_lt_two
      (fun _ _ ↦ by dsimp only [w]; positivity)
      (fun k _ ↦ ⟨v k, subset_closedAbsConvexHull (mem_range_self k), rfl⟩)
      (sum_geometric_two_le m)
  have hC_cpt : IsCompact ((fun z ↦ u (n 0) + z) '' ((2 : ℝ) • K)) :=
    (hK_cpt.smul (2 : ℝ)).image (continuous_const_add _)
  obtain ⟨x, _, hx_cl⟩ := hC_cpt.exists_clusterPt (f := Filter.map (u ∘ n) atTop)
    (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall hsub_mem)))
  exact ⟨x, le_nhds_of_cauchy_adhp hu_cauchy (hx_cl.mono (Filter.map_mono hn_strict.tendsto_atTop))⟩

/-- **Kriegl–Michor–Bonet Local Completeness Equivalence**: in a Hausdorff locally convex space
over `[RCLike 𝕜]`, local completeness (`IsLocallyComplete 𝕜 E`) is equivalent to
`ConvenientSpace E`. -/
theorem isLocallyComplete_iff_convenientSpace : IsLocallyComplete 𝕜 E ↔ ConvenientSpace E :=
  ⟨fun _ ↦ IsLocallyComplete.convenientSpace (𝕜 := 𝕜), fun _ ↦ ConvenientSpace.isLocallyComplete⟩

end LocallyConvex
end LocalCompletenessEquivalence

namespace LocallyConvex

/-- Positive `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)` for completeness, local
completeness, reflexivity, barrelledness, and `diskLpOneCLM`. -/
theorem localCompleteness_euclideanSpace_fin_two :
    let _ : ConvenientSpace (EuclideanSpace ℝ (Fin 2)) := CompleteSpace.convenientSpace
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ ConvenientSpace (EuclideanSpace ℝ (Fin 2)) ∧
      IsLocallyComplete ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      IsQuasiComplete ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      IsSeqComplete (EuclideanSpace ℝ (Fin 2)) ∧ IsVonNComplete ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      IsSemiReflexive ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      IsReflexiveLCS ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      BarrelledSpace ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ A : Set (EuclideanSpace ℝ (Fin 2)), ∃ hA : IsVonNBounded ℝ A,
        A.Nonempty ∧ (∀ a : A,
          diskLpOneCLM A hA (lp.single 1 a (1 : ℝ)) = (a : EuclideanSpace ℝ (Fin 2))) := by
  classical
  let _ : ConvenientSpace (EuclideanSpace ℝ (Fin 2)) := CompleteSpace.convenientSpace
  have hrefl : IsReflexiveLCS ℝ (EuclideanSpace ℝ (Fin 2)) :=
    isReflexiveLCS_iff_surjective_inclusionInDoubleDual.mpr
      TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
  have hsemi : IsSemiReflexive ℝ (EuclideanSpace ℝ (Fin 2)) := IsReflexiveLCS.toIsSemiReflexive
  have hquasi : IsQuasiComplete ℝ (EuclideanSpace ℝ (Fin 2)) := inferInstance
  have hvonn : IsVonNComplete ℝ (EuclideanSpace ℝ (Fin 2)) := hquasi.isVonNComplete
  have hloc : IsLocallyComplete ℝ (EuclideanSpace ℝ (Fin 2)) :=
    isLocallyComplete_iff_convenientSpace.mpr CompleteSpace.convenientSpace
  refine ⟨inferInstance, CompleteSpace.convenientSpace, hloc, hquasi, inferInstance, hvonn,
    hsemi, hrefl, inferInstance, Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
    NormedSpace.isVonNBounded_closedBall ℝ _ 1, ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
    fun a ↦ ?_⟩
  rw [diskLpOneCLM_single, one_smul]

/-- Negative `[Nontrivial]` witnesses on `finitelySupportedLp2`: it is Hausdorff and locally
convex, yet fails `IsLocallyComplete`, `IsSeqComplete`, `IsQuasiComplete`, `IsVonNComplete`,
`IsSemiReflexive`, and `IsReflexiveLCS`. -/
theorem not_isLocallyComplete_finitelySupportedLp2 :
    Nontrivial finitelySupportedLp2 ∧ T2Space finitelySupportedLp2 ∧
      LocallyConvexSpace ℝ finitelySupportedLp2 ∧ ¬ IsLocallyComplete ℝ finitelySupportedLp2 ∧
      ¬ IsSeqComplete finitelySupportedLp2 ∧ ¬ IsQuasiComplete ℝ finitelySupportedLp2 ∧
      ¬ IsVonNComplete ℝ finitelySupportedLp2 ∧ ¬ IsSemiReflexive ℝ finitelySupportedLp2 ∧
      ¬ IsReflexiveLCS ℝ finitelySupportedLp2 := by
  obtain ⟨hnontriv, ht2, hlc, hnotconv⟩ := not_convenientSpace_finitelySupportedLp2
  exact ⟨hnontriv, ht2, hlc,
    fun h ↦ hnotconv (isLocallyComplete_iff_convenientSpace.mp h),
    fun h ↦ hnotconv IsSeqComplete.convenientSpace,
    fun h ↦ hnotconv (IsQuasiComplete.convenientSpace (𝕜 := ℝ)),
    fun h ↦ hnotconv (isLocallyComplete_iff_convenientSpace.mp
      (IsVonNComplete.isLocallyComplete (h := h))),
    fun h ↦ hnotconv (IsQuasiComplete.convenientSpace (𝕜 := ℝ)
      (h := IsSemiReflexive.isQuasiComplete)),
    fun h ↦ hnotconv (IsQuasiComplete.convenientSpace (𝕜 := ℝ)
      (h := @IsSemiReflexive.isQuasiComplete ℝ _ _ _ _ _ _ _ _ _ _ _
        IsReflexiveLCS.toIsSemiReflexive))⟩

/-- `finitelySupportedLpOne ℝ ℕ` is a nontrivial dense proper subspace of `lp (fun _ : ℕ ↦ ℝ) 1`. -/
theorem finitelySupportedLpOne_nat_witness :
    Nontrivial (finitelySupportedLpOne ℝ ℕ) ∧
      Dense (finitelySupportedLpOne ℝ ℕ : Set (lp (fun _ : ℕ ↦ ℝ) 1)) ∧
      (finitelySupportedLpOne ℝ ℕ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) ≠ ⊤ := by
  refine ⟨⟨0, ⟨lp.single 1 0 1, single_mem_finitelySupportedLpOne 0 1⟩, fun h ↦ by
    simpa using congr_arg (fun z : finitelySupportedLpOne ℝ ℕ ↦ (z.1 : ℕ → ℝ) 0) h⟩,
    dense_finitelySupportedLpOne ℝ ℕ, fun htop ↦ ?_⟩
  let g : lp (fun _ : ℕ ↦ ℝ) 1 :=
    ⟨fun n ↦ (1 / 2 : ℝ) ^ n, Memℓp.of_norm_le_geometric (C := 1) (r := (1 / 2 : ℝ))
      (by positivity) (by norm_num) (fun n ↦ by simp) one_ne_zero⟩
  have hg_mem : g ∈ finitelySupportedLpOne ℝ ℕ := htop ▸ Submodule.mem_top
  rw [mem_finitelySupportedLpOne_iff] at hg_mem
  have hsupp : Function.support (g : ℕ → ℝ) = univ :=
    Set.eq_univ_of_forall fun n ↦ ne_of_gt (by positivity)
  rw [hsupp] at hg_mem; exact Set.infinite_univ hg_mem

end LocallyConvex
